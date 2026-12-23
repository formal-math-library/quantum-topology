import Canon.Lemmas.OblomkovRozansky.RationalWeights
import Canon.MatrixFactorization.Equivariant.Category
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Restriction to an invariant closed subset

An invariant closed set of points of a space with an action of `G × B^ℓ × T_sc` is again such a
space, with the restrictions of the regular functions. Restriction of cochains is onto, so an
equivariant factorization restricts, functorially and up to homotopy, and a map between
restrictions gives a map out of the cochains of the whole space.

## Main results

* `MatrixFactorization.BorelSpace.restrictSpace` and `restrictCochains`, with
  `restrictCochains_surjective` and `restrictCochains_eq_zero_iff`.
* `MatrixFactorization.EquivariantFactorization.restrictFunctor` and
  `restrictHomotopyFunctor`.
* `MatrixFactorization.EquivariantFactorization.restrictedComp`, with `restrictedComp_total`,
  `restrictedComp_mul` and `restrictedComp_intertwinesUpTo`.
-/

noncomputable section

open CategoryTheory

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace

variable (S : BorelSpace G R₀ n ℓ) (Z : SubMulAction (EquivGroup G n ℓ) S.Point)

/-- Restriction of functions to the points of `Z`, as a map of algebras. -/
def restrictFunctions : (S.Point → ℂ) →ₐ[ℂ] (Z → ℂ) :=
  AlgHom.mk' { toFun := fun a z => a z.1, map_one' := rfl, map_mul' := fun _ _ => rfl,
               map_zero' := rfl, map_add' := fun _ _ => rfl } fun _ _ => rfl

/-- The invariant subset `Z` is closed: it has each point at which the regular functions vanish
that vanish on `Z`. -/
def IsClosedLocus : Prop :=
  ∀ z, (∀ a ∈ S.ring, (∀ y ∈ Z, a y = 0) → a z = 0) → z ∈ Z

/-- The closure of an invariant subset: the points at which the regular functions vanish that vanish
on it. -/
def closureLocus : SubMulAction (EquivGroup G n ℓ) S.Point where
  carrier := {z | ∀ a ∈ S.ring, (∀ y ∈ Z, a y = 0) → a z = 0}
  smul_mem' h _ hz a ha h0 := hz (fun z => a (h • z))
    (section_mem_of_mem_prodRing (S.regular_smul a ha) h) fun _ hy => h0 _ (Z.smul_mem h hy)

instance : Fact (S.IsClosedLocus (S.closureLocus Z)) :=
  ⟨fun _ hz a ha h0 => hz a ha fun _ hy => hy a ha h0⟩

variable {S Z} in
/-- The common zeros of regular functions are closed. -/
theorem isClosedLocus_of_zeros {T : Set (S.Point → ℂ)} (hT : T ⊆ S.ring)
    (hZ : ∀ z, z ∈ Z ↔ ∀ a ∈ T, a z = 0) : S.IsClosedLocus Z :=
  fun z h => (hZ z).2 fun a ha => h a (hT ha) fun y hy => (hZ y).1 hy a ha

variable [hZ : Fact (S.IsClosedLocus Z)]

/-- The invariant closed subset `Z` as a space, with the restrictions of the regular functions. -/
@[reducible]
def restrictSpace : BorelSpace G R₀ n ℓ where
  Point := Z
  ring := S.ring.map (S.restrictFunctions Z)
  variety := S.variety.restrict Subtype.val_injective (fun _ => Iff.rfl) fun z h =>
    ⟨⟨z, hZ.out z fun a ha h0 => h a ha fun y => h0 y y.2⟩, rfl⟩
  regular_inv := S.regular_inv
  regular_smul := by
    rintro a ⟨b, hb, rfl⟩
    have key : ∀ f ∈ prodRing (equivGroupRing R₀ n ℓ) S.ring,
        (fun p : EquivGroup G n ℓ × Z => f (p.1, p.2.1)) ∈
          prodRing (equivGroupRing R₀ n ℓ) (S.ring.map (S.restrictFunctions Z)) := by
      intro f hf
      induction hf using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
        · exact fst_mem_prodRing hc
        · exact snd_mem_prodRing (show (fun z : Z => c z.1) ∈ S.ring.map (S.restrictFunctions Z) from
            ⟨c, hc, rfl⟩)
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
    exact key _ (S.regular_smul b hb)

variable {W W' W'' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup W''] [Module ℂ W'']

/-- Restriction of forms to the points of `Z`. -/
def restrictForm : (Finset (Root n ℓ) → S.Point → W) →ₗ[ℂ] Finset (Root n ℓ) → Z → W where
  toFun m := fun T z => m T z.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction of a field of operators to the points of `Z`. -/
def restrictField (f : S.Field W W') : (S.restrictSpace Z).Field W W' :=
  fun T z => f T z.1

variable {S Z}

omit hZ in
theorem restrictForm_apply (m : Finset (Root n ℓ) → S.Point → W) (T : Finset (Root n ℓ)) (z : Z) :
    S.restrictForm Z m T z = m T z.1 :=
  rfl

theorem comp_coe_mem_regularMaps {f : S.Point → W} (hf : f ∈ regularMaps S.ring W) :
    (fun z : Z => f z.1) ∈ regularMaps (S.restrictSpace Z).ring W :=
  comp_mem_regularMaps (fun z : Z => z.1) (fun a ha => show (fun z : Z => a z.1) ∈ S.ring.map (S.restrictFunctions Z) from ⟨a, ha, rfl⟩) hf

/-- Every regular map on `Z` is the restriction of one on the whole space. -/
theorem exists_comp_coe_eq {g : Z → W} (hg : g ∈ regularMaps (S.restrictSpace Z).ring W) :
    ∃ f ∈ regularMaps S.ring W, (fun z : Z => f z.1) = g := by
  refine regularMaps_induction (P := fun g => ∃ f ∈ regularMaps S.ring W,
    (fun z : Z => f z.1) = g) hg (fun a ha v => ?_) ?_
  · obtain ⟨b, hb, rfl⟩ := ha
    exact ⟨_, smul_vec_mem_regularMaps hb v, rfl⟩
  · rintro _ _ ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
    exact ⟨f + f', add_mem hf hf', rfl⟩

theorem restrictForm_mem_cochains {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    S.restrictForm Z m ∈ (S.restrictSpace Z).cochains W :=
  fun T => comp_coe_mem_regularMaps (hm T)

/-- Every cochain on `Z` is the restriction of one on the whole space. -/
theorem exists_restrictForm_eq {m : Finset (Root n ℓ) → Z → W}
    (hm : m ∈ (S.restrictSpace Z).cochains W) :
    ∃ x ∈ S.cochains W, S.restrictForm Z x = m := by
  choose f hf hfm using fun T => exists_comp_coe_eq (hm T)
  exact ⟨f, hf, funext hfm⟩

variable (S Z) in
/-- Restriction of cochains to `Z`. -/
def restrictCochains (W : Type*) [AddCommGroup W] [Module ℂ W] :
    S.cochains W →ₗ[ℂ] (S.restrictSpace Z).cochains W :=
  (S.restrictForm Z ∘ₗ (S.cochains W).subtype).codRestrict _
    fun m => restrictForm_mem_cochains m.2

theorem restrictCochains_surjective :
    Function.Surjective (S.restrictCochains Z W) := fun m => by
  obtain ⟨x, hx, e⟩ := exists_restrictForm_eq m.2
  exact ⟨⟨x, hx⟩, Subtype.ext e⟩

/-- The kernel of restriction: the cochains whose coefficients vanish on `Z`. -/
theorem restrictCochains_eq_zero_iff (m : S.cochains W) :
    S.restrictCochains Z W m = 0 ↔ ∀ T, ∀ z ∈ Z, m.1 T z = 0 :=
  ⟨fun h T z hz => congrFun (congrFun (congrArg Subtype.val h) T) ⟨z, hz⟩,
    fun h => Subtype.ext (funext fun T => funext fun z => h T z.1 z.2)⟩

variable {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'}
  {σ'' : W'' →ₗ[ℂ] W''}

/-- Restriction commutes with the roots. -/
theorem lie_comp_coe (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) :
    (S.restrictSpace Z).lie ρ a (fun z => f z.1) = fun z : Z => S.lie ρ a f z.1 :=
  curveDeriv_linearMap (LinearMap.funLeft ℂ W ((↑) : Z → S.Point)) (curve_mem hρ a hf)

omit hZ in
/-- Restriction is multiplicative. -/
theorem restrictForm_mul (B : W →ₗ[ℂ] W' →ₗ[ℂ] W'') (σ : W →ₗ[ℂ] W)
    (x : Finset (Root n ℓ) → S.Point → W) (y : Finset (Root n ℓ) → S.Point → W') :
    S.restrictForm Z (Forms.mul B σ x y) =
      Forms.mul B σ (S.restrictForm Z x) (S.restrictForm Z y) :=
  rfl

omit hZ in
theorem restrictForm_totalSign (σ : W →ₗ[ℂ] W) (m : Finset (Root n ℓ) → S.Point → W) :
    S.restrictForm Z (Forms.totalSign σ m) = Forms.totalSign σ (S.restrictForm Z m) :=
  rfl

omit hZ in
theorem restrictForm_single (A : Finset (Root n ℓ)) (f : S.Point → W) :
    S.restrictForm Z (Forms.single A f) = Forms.single A fun z : Z => f z.1 := by
  funext T z
  by_cases h : T = A
  · subst h; simp [restrictForm_apply, Forms.single_apply_self]
  · simp [restrictForm_apply, Forms.single_apply_ne h]

omit hZ in
theorem restrictForm_ext (a : Root n ℓ) (m : Finset (Root n ℓ) → S.Point → W) :
    S.restrictForm Z (Forms.ext a m) = Forms.ext a (S.restrictForm Z m) := by
  rw [Forms.ext, restrictForm_mul, restrictForm_single]
  rfl

omit hZ in
theorem restrictForm_int (a : Root n ℓ) (m : Finset (Root n ℓ) → S.Point → W) :
    S.restrictForm Z (Forms.int a m) = Forms.int a (S.restrictForm Z m) :=
  rfl

/-- Restriction commutes with the Chevalley–Eilenberg differential. -/
theorem restrictForm_ceOn (hρ : IsRationalRep R₀ ρ) (K : Finset (Fin ℓ))
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    S.restrictForm Z (S.ceOn ρ K m) = (S.restrictSpace Z).ceOn ρ K (S.restrictForm Z m) := by
  have hlie : ∀ a, (S.restrictSpace Z).lieForm ρ a (S.restrictForm Z m) =
      S.restrictForm Z (S.lieForm ρ a m) := fun a => funext fun T => lie_comp_coe hρ a (hm T)
  have hbr : ∀ a, (S.restrictSpace Z).bracketForm a (S.restrictForm Z m) =
      S.restrictForm Z (S.bracketForm a m) := fun a => by
    simp only [bracketForm, map_sum, restrictForm_ext, restrictForm_int]
  simp only [ceOn, map_sum, map_sub, restrictForm_ext, hlie, hbr]

theorem restrictForm_ce (hρ : IsRationalRep R₀ ρ) {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.cochains W) :
    S.restrictForm Z (S.ce ρ m) = (S.restrictSpace Z).ce ρ (S.restrictForm Z m) :=
  restrictForm_ceOn hρ _ hm

/-- Restriction commutes with fields. -/
theorem restrictForm_act (f : S.Field W W') (m : Finset (Root n ℓ) → S.Point → W) :
    S.restrictForm Z (S.act σ σ' f m) =
      (S.restrictSpace Z).act σ σ' (S.restrictField Z f) (S.restrictForm Z m) :=
  rfl

theorem restrictField_compField (g : S.Field W' W'') (f : S.Field W W') :
    S.restrictField Z (S.compField σ' σ'' g f) =
      (S.restrictSpace Z).compField σ' σ'' (S.restrictField Z g) (S.restrictField Z f) :=
  rfl

theorem restrictField_idField :
    S.restrictField Z (S.idField W) = (S.restrictSpace Z).idField W :=
  restrictForm_single ∅ _

theorem IsHomogeneous.restrict {p : ℤ} {f : S.Field W W'} (hf : S.IsHomogeneous ρ σ ρ' σ' p f) :
    (S.restrictSpace Z).IsHomogeneous ρ σ ρ' σ' p (S.restrictField Z f) where
  regular T w := comp_coe_mem_regularMaps (hf.regular T w)
  parity T z w := hf.parity T z.1 w
  equivariant s T z w := hf.equivariant s T z.1 w

/-- Restriction commutes with the total operator. -/
theorem restrictForm_totalOp (hρ : IsRationalRep R₀ ρ) (d : S.Field W W)
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    S.restrictForm Z (S.totalOp ρ σ d m) =
      (S.restrictSpace Z).totalOp ρ σ (S.restrictField Z d) (S.restrictForm Z m) := by
  rw [totalOp, totalOp, map_add, restrictForm_ce hρ hm, restrictForm_act]

theorem restrictForm_potentialMul (F : S.Point → ℂ) (m : Finset (Root n ℓ) → S.Point → W) :
    S.restrictForm Z (S.potentialMul F m) =
      (S.restrictSpace Z).potentialMul (fun z => F z.1) (S.restrictForm Z m) :=
  rfl

/-- A homogeneous field acts linearly over the scalar forms, with the sign of its degree. -/
theorem IsHomogeneous.act_mul {p : ℤ} {f : S.Field W W'} (hf : S.IsHomogeneous ρ σ ρ' σ' p f)
    (hσ : ∀ w, σ (σ w) = w) (a : Finset (Root n ℓ) → S.Point → ℂ)
    (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' f (Forms.mul (LinearMap.lsmul ℂ W) LinearMap.id a m) =
      Forms.mul (LinearMap.lsmul ℂ W') LinearMap.id
        (fun T z => ((-1 : ℂ) ^ p) ^ T.card * a T z) (S.act σ σ' f m) := by
  let B₁ : (W →ₗ[ℂ] W') →ₗ[ℂ] ℂ →ₗ[ℂ] W →ₗ[ℂ] W' :=
    (LinearMap.lsmul ℂ (W →ₗ[ℂ] W')).flip
  rw [act, act, ← Forms.mul_assoc' B₁ LinearMap.id (LinearMap.lsmul ℂ W)
      (LinearMap.id : (W →ₗ[ℂ] W') →ₗ[ℂ] W →ₗ[ℂ] W') (conjParity σ σ') LinearMap.id
      (conjParity σ σ') (fun L c w => by simp [B₁]) (fun L c => by simp [B₁]) f a m,
    ← Forms.mul_assoc' (LinearMap.lsmul ℂ (W →ₗ[ℂ] W')) LinearMap.id
      (LinearMap.id : (W →ₗ[ℂ] W') →ₗ[ℂ] W →ₗ[ℂ] W') (LinearMap.lsmul ℂ W') LinearMap.id
      (conjParity σ σ') (conjParity σ σ') (fun c L w => by simp) (fun c L => by simp) _ f m]
  congr 1
  conv_lhs => rw [← Forms.sum_single f, ← Forms.sum_single a]
  conv_rhs => rw [← Forms.sum_single f, ← Forms.sum_single (fun T z => ((-1 : ℂ) ^ p) ^ T.card *
    a T z)]
  simp only [Forms.sum_mul, Forms.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun A _ => ?_
  rw [Forms.mul_single, Forms.mul_single]
  by_cases hd : Disjoint A C
  · rw [if_pos hd, if_pos hd.symm, Finset.union_comm C A]
    congr 1
    funext z
    simp only [B₁, hf.conjParity_pow hσ, Forms.id_pow, LinearMap.flip_apply,
      LinearMap.lsmul_apply, smul_smul, Forms.shuffle_comm hd, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      zpow_natCast, mul_pow, ← pow_mul]
    congr 1
    ring_nf
    rw [mul_comm (A.card * C.card) 2, pow_mul (-1 : ℂ), neg_one_sq, one_pow, mul_one]
  · rw [if_neg hd, if_neg fun h => hd h.symm]

/-- Restriction commutes with the torus. -/
theorem restrictForm_formsAction (s : ScaledTorus n ℓ) (m : Finset (Root n ℓ) → S.Point → W) :
    S.restrictForm Z (formsAction S ρ s m) =
      formsAction (S.restrictSpace Z) ρ s (S.restrictForm Z m) :=
  rfl

/-- A homogeneous field on forms intertwines the torus up to its weight. -/
theorem IsHomogeneous.formsAction_act {p : ℤ} {f : S.Field W W'}
    (hf : S.IsHomogeneous ρ σ ρ' σ' p f) (hσ : ∀ w, σ (σ w) = w) (s : ScaledTorus n ℓ)
    (m : Finset (Root n ℓ) → S.Point → W) :
    formsAction S ρ' s (S.act σ σ' f m) =
      ((s.2.2 : ℂ) ^ p)⁻¹ • S.act σ σ' f (formsAction S ρ s m) := by
  funext T z
  simp only [formsAction_apply, Pi.smul_apply, mapRep_apply, act, Forms.mul, map_sum,
    Finset.smul_sum, LinearMap.id_apply, hf.conjParity_pow hσ, LinearMap.smul_apply, map_smul,
    smul_smul]
  refine Finset.sum_congr rfl fun U hU => ?_
  have h : f U z (ρ (torusIncl G n ℓ s) (m (T \ U) ((torusIncl G n ℓ s)⁻¹ • z))) =
      ((monomialWeight G U ((1 : G), s) : ℂ) * (s.2.2 : ℂ) ^ p) •
        ρ' (torusIncl G n ℓ s)
          (f U ((torusIncl G n ℓ s)⁻¹ • z) (m (T \ U) ((torusIncl G n ℓ s)⁻¹ • z))) := by
    have e := hf.equivariant ((1 : G), s) U ((torusIncl G n ℓ s)⁻¹ • z)
      (m (T \ U) ((torusIncl G n ℓ s)⁻¹ • z))
    have hs : strongIncl G n ℓ ((1 : G), s) = torusIncl G n ℓ s := rfl
    rw [hs, smul_inv_smul] at e
    exact e
  rw [h, smul_smul]
  congr 1
  have hT : monomialWeight G T = monomialWeight G U * monomialWeight G (T \ U) := by
    rw [← monomialWeight_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hU)]
  rw [hT, MonoidHom.mul_apply, Units.val_mul]
  field_simp [zpow_ne_zero p s.2.2.ne_zero]

/-- A homogeneous field on forms has the parity of its degree. -/
theorem IsHomogeneous.totalSign_act {p : ℤ} {f : S.Field W W'}
    (hf : S.IsHomogeneous ρ σ ρ' σ' p f) (hσ : ∀ w, σ (σ w) = w)
    (m : Finset (Root n ℓ) → S.Point → W) :
    Forms.totalSign σ' (S.act σ σ' f m) =
      (-1 : ℂ) ^ p • S.act σ σ' f (Forms.totalSign σ m) := by
  funext T z
  simp only [Forms.totalSign, Pi.smul_apply, act, Forms.mul, map_sum, Finset.smul_sum,
    LinearMap.id_apply, hf.conjParity_pow hσ, LinearMap.smul_apply, map_smul, hf.parity,
    smul_smul]
  refine Finset.sum_congr rfl fun U hU => ?_
  congr 1
  rw [← Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hU),
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, pow_add]
  ring_nf
  simp [mul_comm U.card 2, pow_mul]

end BorelSpace

namespace EquivariantFactorization

open BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ}
  (Z : SubMulAction (EquivGroup G n ℓ) S.Point) [Fact (S.IsClosedLocus Z)]

/-- The restriction of an equivariant factorization to an invariant subset. -/
@[reducible]
def restrict (X : MixedFactorization S F) :
    MixedFactorization (S.restrictSpace Z) (fun z => F z.1) where
  carrier := X.carrier
  rep := X.rep
  rational := X.rational
  sign := X.sign
  sign_sign := X.sign_sign
  sign_rep := X.sign_rep
  diff := S.restrictField Z X.diff
  homogeneous := X.homogeneous.restrict
  filtered := by
    obtain ⟨N, Φ, h0, hN, ha, hr, hs, hd⟩ := X.filtered
    exact ⟨N, Φ, h0, hN, ha, hr, hs, fun T hT z => hd T hT z.1⟩
  total_total m hm := by
    obtain ⟨x, hx, rfl⟩ := exists_restrictForm_eq hm
    rw [← restrictForm_totalOp X.rational X.diff hx,
      ← restrictForm_totalOp X.rational X.diff (X.total_mem_cochains hx), X.total_total x hx,
      restrictForm_potentialMul]

variable {Z} {X Y : MixedFactorization S F}

/-- Restriction is a chain map. -/
theorem restrictForm_total {m : Finset (Root n ℓ) → S.Point → X.carrier}
    (hm : m ∈ S.cochains X.carrier) :
    S.restrictForm Z (X.total m) = (X.restrict Z).total (S.restrictForm Z m) :=
  restrictForm_totalOp X.rational X.diff hm

variable (Z) in
/-- The restriction of a map. -/
def restrictHom (f : X ⟶ Y) : X.restrict Z ⟶ Y.restrict Z where
  field := S.restrictField Z f.field
  homogeneous := f.homogeneous.restrict
  comm m hm := by
    obtain ⟨x, hx, rfl⟩ := exists_restrictForm_eq hm
    rw [← restrictForm_total hx, ← restrictForm_act, f.comm x hx,
      restrictForm_total (act_mem_cochains f.homogeneous.regular hx), restrictForm_act]

variable (Z) in
/-- Restriction to an invariant subset. -/
def restrictFunctor :
    MixedFactorization S F ⥤
      MixedFactorization (S.restrictSpace Z) (fun z => F z.1) where
  obj X := X.restrict Z
  map f := restrictHom Z f
  map_id _ := Hom.ext restrictField_idField
  map_comp _ _ := Hom.ext (restrictField_compField _ _)

/-- Homotopic maps have homotopic restrictions. -/
theorem homotopic_restrictHom {f g : X ⟶ Y} (h : homotopic f g) :
    homotopic (restrictHom Z f) (restrictHom Z g) := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨S.restrictField Z k, hk.restrict, fun m hm => ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_restrictForm_eq hm
  show (S.restrictSpace Z).act X.sign Y.sign (S.restrictField Z (f.field - g.field)) _ = _
  rw [← restrictForm_act, e x hx,
    map_add, restrictForm_total (act_mem_cochains hk.regular hx), restrictForm_act,
    restrictForm_act, restrictForm_total hx]

variable (Z) in
/-- Restriction to an invariant subset, on maps up to homotopy. -/
def restrictHomotopyFunctor :
    LargeHomotopyCategory S F (split := false) ⥤
      LargeHomotopyCategory (S.restrictSpace Z) (fun z => F z.1) (split := false) :=
  CategoryTheory.Quotient.lift _ (restrictFunctor Z ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (homotopic_restrictHom h)

/-- The cochains of `X`, restricted to `Z` and followed by a map of the restrictions. -/
def restrictedComp (k : X.restrict Z ⟶ Y.restrict Z) :
    S.cochains X.carrier →ₗ[ℂ] (S.restrictSpace Z).cochains Y.carrier where
  toFun m := ⟨(S.restrictSpace Z).act X.sign Y.sign k.field (S.restrictForm Z m.1),
    act_mem_cochains k.homogeneous.regular (restrictForm_mem_cochains m.2)⟩
  map_add' m m' := Subtype.ext (by simp only [Submodule.coe_add, map_add, act_add])
  map_smul' c m := Subtype.ext (by simp only [SetLike.val_smul, map_smul, act_smul]; rfl)

theorem coe_restrictedComp (k : X.restrict Z ⟶ Y.restrict Z) (m : S.cochains X.carrier) :
    (restrictedComp k m).1 =
      (S.restrictSpace Z).act X.sign Y.sign k.field (S.restrictForm Z m.1) :=
  rfl

/-- The composite commutes with the total operators. -/
theorem restrictedComp_total (k : X.restrict Z ⟶ Y.restrict Z) (m : S.cochains X.carrier) :
    (restrictedComp k ⟨X.total m.1, X.total_mem_cochains m.2⟩).1 =
      (Y.restrict Z).total (restrictedComp k m).1 := by
  rw [coe_restrictedComp, restrictForm_total m.2, coe_restrictedComp]
  exact k.comm _ (restrictForm_mem_cochains m.2)

/-- The composite is linear along restriction of the scalar forms. -/
theorem restrictedComp_mul (k : X.restrict Z ⟶ Y.restrict Z)
    {a : Finset (Root n ℓ) → S.Point → ℂ} (ha : a ∈ S.cochains ℂ) (m : S.cochains X.carrier) :
    (restrictedComp k ⟨Forms.mul (LinearMap.lsmul ℂ X.carrier) LinearMap.id a m.1,
        mul_mem_cochains _ _ ha m.2⟩).1 =
      Forms.mul (LinearMap.lsmul ℂ Y.carrier) LinearMap.id (S.restrictForm Z a)
        (restrictedComp k m).1 := by
  rw [coe_restrictedComp, restrictForm_mul, k.homogeneous.act_mul X.sign_sign, coe_restrictedComp]
  congr 1
  funext T z
  simp

/-- The composite commutes with the torus and the parity. -/
theorem restrictedComp_intertwinesUpTo (k : X.restrict Z ⟶ Y.restrict Z) :
    IntertwinesUpTo
      (signedAction (cochainAction S X.rep) (cochainSign S X.sign)
        (cochainSign_mul_self X.sign_sign) (commute_cochainSign X.sign_rep))
      (signedAction (cochainAction (S.restrictSpace Z) Y.rep)
        (cochainSign (S.restrictSpace Z) Y.sign)
        (cochainSign_mul_self Y.sign_sign) (commute_cochainSign Y.sign_rep))
      1 (restrictedComp k) := by
  rintro ⟨s, u⟩ m
  have hs : ∀ x, formsAction (S.restrictSpace Z) Y.rep s
      ((S.restrictSpace Z).act X.sign Y.sign k.field x) =
        (S.restrictSpace Z).act X.sign Y.sign k.field
          (formsAction (S.restrictSpace Z) X.rep s x) := fun x => by
    simpa using k.homogeneous.formsAction_act X.sign_sign s x
  have hσ : ∀ x, Forms.totalSign Y.sign ((S.restrictSpace Z).act X.sign Y.sign k.field x) =
      (S.restrictSpace Z).act X.sign Y.sign k.field (Forms.totalSign X.sign x) := fun x => by
    simpa using k.homogeneous.totalSign_act X.sign_sign x
  refine Subtype.ext ?_
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa [signedAction_one_right, cochainAction, restrictAction, coe_restrictedComp,
      restrictForm_formsAction] using hs (S.restrictForm Z m.1)
  · simp [signedAction_neg_one, cochainAction, restrictAction, coe_restrictedComp, cochainSign,
      restrictForm_formsAction, restrictForm_totalSign, hσ, hs]

end EquivariantFactorization

end MatrixFactorization
