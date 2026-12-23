import Canon.MatrixFactorization.Equivariant.Square

/-!
# Fields of operators and their action on cochains

A linear map of cochains over the algebra of forms and functions is a form whose values are
fields of linear maps: to a set `T` of roots and a point `z` it gives a linear map `W → W'`.
Fields act on cochains and compose by the product of forms.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- Conjugation of linear maps by the parities: the sign of the parity of a linear map. -/
def conjParity {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') : (W →ₗ[ℂ] W') →ₗ[ℂ] (W →ₗ[ℂ] W') where
  toFun f := σ'.comp (f.comp σ)
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

@[simp] theorem conjParity_apply {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (f : W →ₗ[ℂ] W') (w : W) :
    conjParity σ σ' f w = σ' (f (σ w)) :=
  rfl

theorem monomialWeight_union {A B : Finset (Root n ℓ)} (h : Disjoint A B) :
    monomialWeight G (A ∪ B) = monomialWeight G A * monomialWeight G B :=
  Finset.prod_union h

@[simp] theorem monomialWeight_empty : monomialWeight (n := n) (ℓ := ℓ) G ∅ = 1 :=
  Finset.prod_empty

namespace BorelSpace

variable (S : BorelSpace G R₀ n ℓ)

/-- The fields of operators from `W` to `W'`. -/
abbrev Field (W W' : Type*) [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] :=
  Finset (Root n ℓ) → S.Point → (W →ₗ[ℂ] W')

variable {W W' W'' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup W''] [Module ℂ W'']

/-- The map of cochains given by a field of operators. -/
def act (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (f : S.Field W W')
    (m : Finset (Root n ℓ) → S.Point → W) : Finset (Root n ℓ) → S.Point → W' :=
  Forms.mul (LinearMap.id : (W →ₗ[ℂ] W') →ₗ[ℂ] W →ₗ[ℂ] W') (conjParity σ σ') f m

/-- The composite of two fields of operators. -/
def compField (σ' : W' →ₗ[ℂ] W') (σ'' : W'' →ₗ[ℂ] W'') (g : S.Field W' W'') (f : S.Field W W') :
    S.Field W W'' :=
  Forms.mul (LinearMap.llcomp ℂ W W' W'') (conjParity σ' σ'') g f

/-- The identity field. -/
def idField (W : Type*) [AddCommGroup W] [Module ℂ W] : S.Field W W :=
  Forms.single ∅ fun _ => LinearMap.id

/-- A homogeneous field of degree `p`: its columns are regular, it has parity `p` with every
generator odd, and it is equivariant of weight `t ^ p` for `G × T^ℓ × T_sc`, where a map `f` has
weight `χ` if `f (s z) (ρ s w) = χ s • ρ' s (f z w)`.  Without generators it is the same as a map
`ℂ[𝒵] ⊗ W → ℂ[𝒵] ⊗ W'` of parity `p` and weight `t ^ p` that is linear over the functions, and for
parity involutions it is always the same as a map of cochains of parity `p` and weight `t ^ p` that
is linear over the forms; differentials have `p = 1`, maps of factorizations `p = 0`, homotopies
`p = -1`.

See more: oblomkov-rozansky-knot-homology-sheaves p.46 (degree `t` and `T_sc`-invariance); oblomkov-rozansky-knot-homology-sheaves p.45 (`T`-equivariant maps over functions, odd for `D`)
Convention: the condition on one map, given on `W`, equations aside (`D`: `p = 1`; `Ψ`: 0; homotopy: −1, as `D h + h D` is invariant); `σ`, `σ'`: any linear maps, in use parity involutions; `p`: parity and `T_sc`-degree; `t` is `μ`; an odd generator has its weight in `𝔫*` times `μ⁻¹`, so `d_ce` has `t`. -/
structure IsHomogeneous (ρ : Representation ℂ (EquivGroup G n ℓ) W) (σ : W →ₗ[ℂ] W)
    (ρ' : Representation ℂ (EquivGroup G n ℓ) W') (σ' : W' →ₗ[ℂ] W') (p : ℤ)
    (f : S.Field W W') : Prop where
  regular : ∀ T w, (fun z => f T z w) ∈ regularMaps S.ring W'
  parity : ∀ T z w, σ' (f T z w) = (-1 : ℂ) ^ (p + T.card) • f T z (σ w)
  equivariant : ∀ (s : StrongGroup G n ℓ) T z w,
    f T (strongIncl G n ℓ s • z) (ρ (strongIncl G n ℓ s) w) =
      ((monomialWeight G T s : ℂ) * (s.2.2.2 : ℂ) ^ p) • ρ' (strongIncl G n ℓ s) (f T z w)

variable {S} {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {ρ'' : Representation ℂ (EquivGroup G n ℓ) W''}
  {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {σ'' : W'' →ₗ[ℂ] W''}

theorem act_add (f : S.Field W W') (m m' : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' f (m + m') = S.act σ σ' f m + S.act σ σ' f m' :=
  Forms.mul_add _ _ _ _ _

theorem act_smul (f : S.Field W W') (c : ℂ) (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' f (c • m) = c • S.act σ σ' f m :=
  Forms.mul_smul_const _ _ _ _ _

theorem act_neg (f : S.Field W W') (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' f (-m) = -S.act σ σ' f m :=
  Forms.mul_neg _ _ _ _

theorem act_sub (f : S.Field W W') (m m' : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' f (m - m') = S.act σ σ' f m - S.act σ σ' f m' :=
  Forms.mul_sub _ _ _ _ _

@[simp] theorem act_zero (f : S.Field W W') : S.act σ σ' f 0 = 0 :=
  Forms.mul_zero _ _ _

theorem add_act (f g : S.Field W W') (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' (f + g) m = S.act σ σ' f m + S.act σ σ' g m :=
  Forms.add_mul _ _ _ _ _

theorem sub_act (f g : S.Field W W') (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' (f - g) m = S.act σ σ' f m - S.act σ σ' g m :=
  Forms.sub_mul _ _ _ _ _

theorem neg_act (f : S.Field W W') (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' (-f) m = -S.act σ σ' f m :=
  Forms.neg_mul _ _ _ _

@[simp] theorem zero_act (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' (0 : S.Field W W') m = 0 :=
  Forms.zero_mul _ _ _

/-- Composition of fields is composition of maps of cochains. -/
theorem act_compField (hσ' : ∀ w, σ' (σ' w) = w) (g : S.Field W' W'') (f : S.Field W W')
    (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ'' (S.compField σ' σ'' g f) m = S.act σ' σ'' g (S.act σ σ' f m) :=
  Forms.mul_assoc' _ _ _ _ _ _ _ (fun _ _ _ => rfl)
    (fun a b => LinearMap.ext fun w => by simp [hσ']) _ _ _

theorem compField_assoc {W₀ : Type*} [AddCommGroup W₀] [Module ℂ W₀] {σ₀ : W →ₗ[ℂ] W}
    (hσ' : ∀ w, σ' (σ' w) = w) {σ₃ : W'' →ₗ[ℂ] W''} (h : S.Field W' W'') (g : S.Field W W')
    (f : S.Field W₀ W) :
    S.compField σ₀ σ₃ (S.compField σ' σ₃ h g) f = S.compField σ' σ₃ h (S.compField σ₀ σ' g f) :=
  Forms.mul_assoc' _ _ _ _ _ _ _ (fun _ _ _ => rfl)
    (fun a b => LinearMap.ext fun w => by simp [hσ']) _ _ _

theorem compField_id (f : S.Field W W') : S.compField σ σ' f (S.idField W) = f := by
  rw [compField, idField, Forms.mul_single_empty]
  rfl

theorem conjParity_pow_id (hσ : ∀ w, σ (σ w) = w) (k : ℕ) :
    (conjParity σ σ ^ k) LinearMap.id = LinearMap.id := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    ext w
    simp [hσ]

theorem id_compField (hσ' : ∀ w, σ' (σ' w) = w) (f : S.Field W W') :
    S.compField σ' σ' (S.idField W') f = f := by
  rw [compField, idField, Forms.single_empty_mul]
  funext T z
  ext w
  simp [conjParity_pow_id hσ']

theorem act_idField (hσ : ∀ w, σ (σ w) = w) (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ (S.idField W) m = m := by
  rw [act, idField, Forms.single_empty_mul]
  funext T z
  simp [conjParity_pow_id hσ]

theorem isHomogeneous_idField : S.IsHomogeneous ρ σ ρ σ 0 (S.idField W) where
  regular T w := by
    by_cases h : T = ∅
    · simpa [h, idField, Forms.single_apply_self] using const_mem_regularMaps (R := S.ring) w
    · simp only [idField, Forms.single_apply_ne h]
      exact Submodule.zero_mem _
  parity T z w := by
    by_cases h : T = ∅
    · simp [h, idField, Forms.single_apply_self]
    · simp [idField, Forms.single_apply_ne h]
  equivariant s T z w := by
    by_cases h : T = ∅
    · simp [h, idField, Forms.single_apply_self]
    · simp [idField, Forms.single_apply_ne h]

theorem isHomogeneous_zero (p : ℤ) : S.IsHomogeneous ρ σ ρ' σ' p 0 where
  regular T w := Submodule.zero_mem _
  parity T z w := by simp
  equivariant s T z w := by simp

theorem IsHomogeneous.add {p : ℤ} {f g : S.Field W W'} (hf : S.IsHomogeneous ρ σ ρ' σ' p f)
    (hg : S.IsHomogeneous ρ σ ρ' σ' p g) : S.IsHomogeneous ρ σ ρ' σ' p (f + g) where
  regular T w := add_mem (hf.regular T w) (hg.regular T w)
  parity T z w := by simp [hf.parity, hg.parity]
  equivariant s T z w := by simp [hf.equivariant, hg.equivariant]

theorem IsHomogeneous.neg {p : ℤ} {f : S.Field W W'} (hf : S.IsHomogeneous ρ σ ρ' σ' p f) :
    S.IsHomogeneous ρ σ ρ' σ' p (-f) where
  regular T w := Submodule.neg_mem _ (hf.regular T w)
  parity T z w := by simp [hf.parity]
  equivariant s T z w := by simp [hf.equivariant]

/-- A field with regular columns applied to a regular map gives a regular map. -/
theorem apply_mem_regularMaps {L : S.Point → W →ₗ[ℂ] W'}
    (hL : ∀ w, (fun z => L z w) ∈ regularMaps S.ring W') {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) : (fun z => L z (f z)) ∈ regularMaps S.ring W' := by
  refine regularMaps_induction (P := fun f => (fun z => L z (f z)) ∈ regularMaps S.ring W') hf
    (fun a ha v => ?_) (fun f g hf hg => by simpa [Pi.add_def] using add_mem hf hg)
  simpa using smul_mem_regularMaps ha (hL v)

theorem conjParity_pow_regular {L : S.Point → W →ₗ[ℂ] W'}
    (hL : ∀ w, (fun z => L z w) ∈ regularMaps S.ring W') (k : ℕ) :
    ∀ w, (fun z => (conjParity σ σ' ^ k) (L z) w) ∈ regularMaps S.ring W' := by
  induction k with
  | zero => simpa using hL
  | succ k ih =>
    intro w
    simpa [pow_succ'] using linearMap_comp_mem_regularMaps σ' (ih (σ w))

theorem act_mem_cochains {f : S.Field W W'} (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps S.ring W')
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    S.act σ σ' f m ∈ S.cochains W' := fun T => by
  have : S.act σ σ' f m T = ∑ U ∈ T.powerset, Forms.shuffle U (T \ U) • fun z =>
      ((conjParity σ σ' ^ (T \ U).card) (f U z)) (m (T \ U) z) := by
    funext z
    rw [Finset.sum_apply]
    rfl
  rw [this]
  exact Submodule.sum_mem _ fun U _ => Submodule.smul_mem _ _
    (apply_mem_regularMaps (conjParity_pow_regular (hf U) _) (hm _))

theorem IsHomogeneous.conjParity_pow {p : ℤ} {f : S.Field W W'}
    (hf : S.IsHomogeneous ρ σ ρ' σ' p f) (hσ : ∀ w, σ (σ w) = w) (T : Finset (Root n ℓ))
    (z : S.Point) (k : ℕ) :
    (conjParity σ σ' ^ k) (f T z) = ((-1 : ℂ) ^ (p + T.card)) ^ k • f T z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul]
    ext w
    simp [hf.parity, hσ, pow_succ, smul_smul]

theorem compField_apply (g : S.Field W' W'') (f : S.Field W W') (T : Finset (Root n ℓ))
    (z : S.Point) (w : W) :
    S.compField σ' σ'' g f T z w = ∑ U ∈ T.powerset, Forms.shuffle U (T \ U) •
      ((conjParity σ' σ'' ^ (T \ U).card) (g U z)) (f (T \ U) z w) := by
  simp [compField, Forms.mul, LinearMap.sum_apply]

theorem IsHomogeneous.comp {p q : ℤ} {g : S.Field W' W''} {f : S.Field W W'}
    (hg : S.IsHomogeneous ρ' σ' ρ'' σ'' p g) (hf : S.IsHomogeneous ρ σ ρ' σ' q f)
    (hσ' : ∀ w, σ' (σ' w) = w) :
    S.IsHomogeneous ρ σ ρ'' σ'' (p + q) (S.compField σ' σ'' g f) where
  regular T w := by
    simp only [compField_apply]
    rw [show (fun z => ∑ U ∈ T.powerset, Forms.shuffle U (T \ U) •
        ((conjParity σ' σ'' ^ (T \ U).card) (g U z)) (f (T \ U) z w)) =
      ∑ U ∈ T.powerset, Forms.shuffle U (T \ U) • fun z =>
        ((conjParity σ' σ'' ^ (T \ U).card) (g U z)) (f (T \ U) z w) from
      funext fun z => by rw [Finset.sum_apply]; rfl]
    exact Submodule.sum_mem _ fun U _ => Submodule.smul_mem _ _
      (apply_mem_regularMaps (conjParity_pow_regular (hg.regular U) _) (hf.regular _ w))
  parity T z w := by
    simp only [compField_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hcard : U.card + (T \ U).card = T.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hU)]
    simp only [hg.conjParity_pow hσ', LinearMap.smul_apply, map_smul, hg.parity, hf.parity,
      smul_smul]
    congr 1
    have h1 : (-1 : ℂ) ≠ 0 := by norm_num
    rw [← hcard, Nat.cast_add]
    simp only [zpow_add₀ h1, zpow_natCast]
    ring
  equivariant s T z w := by
    simp only [compField_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    simp only [hg.conjParity_pow hσ', LinearMap.smul_apply, map_smul, hf.equivariant,
      hg.equivariant, smul_smul]
    congr 1
    have hT : monomialWeight G T = monomialWeight G U * monomialWeight G (T \ U) := by
      rw [← monomialWeight_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hU)]
    rw [hT, MonoidHom.mul_apply, Units.val_mul, zpow_add₀ (Units.ne_zero _)]
    ring

end BorelSpace

end MatrixFactorization
