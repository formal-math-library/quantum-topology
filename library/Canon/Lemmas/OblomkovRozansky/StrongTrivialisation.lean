/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.ScalarForms
import Canon.MatrixFactorization.Equivariant.Strict

/-!
# Trivialising the strongly acting group of an equivariant factorization

Suppose a space with an action of `G × B^ℓ × T_sc` has an equivariant regular map `γ` to `G`, on
which the `k`-th copy of `B` acts on the right through a homomorphism `j : B → G`, as `g₁` on the
spaces of Oblomkov and Rozansky.  Then every equivariant factorization is isomorphic to one on
whose representation `G` acts trivially, by the field `w ↦ ρ (γ z)⁻¹ w` (`trivialiseIso`).  The
homogeneous fields between representations with trivial `G` are those with `G`-invariant
coefficients (`IsHomogeneous.mem_leftInvariants`, `isHomogeneous_of_leftInvariant`), so that they
live over the invariant functions.
-/

noncomputable section

open CategoryTheory

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace Forms

variable {I : Type*} [LinearOrder I] {Z : Type*} {V V' V'' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V''] [Module ℂ V'']

/-- A family of linear maps applied to the values of a form. -/
def applyMap (L : Z → V →ₗ[ℂ] V') (m : Finset I → Z → V) : Finset I → Z → V' :=
  fun S z => L z (m S z)

omit [LinearOrder I] in
theorem applyMap_add (L : Z → V →ₗ[ℂ] V') (m m' : Finset I → Z → V) :
    applyMap L (m + m') = applyMap L m + applyMap L m' := by
  funext S z
  simp [applyMap]

omit [LinearOrder I] in
theorem applyMap_sub (L : Z → V →ₗ[ℂ] V') (m m' : Finset I → Z → V) :
    applyMap L (m - m') = applyMap L m - applyMap L m' := by
  funext S z
  simp [applyMap]

omit [LinearOrder I] in
theorem applyMap_sum {α : Type*} (L : Z → V →ₗ[ℂ] V') (s : Finset α)
    (m : α → Finset I → Z → V) : applyMap L (∑ i ∈ s, m i) = ∑ i ∈ s, applyMap L (m i) :=
  map_sum (AddMonoidHom.mk' (applyMap L) (applyMap_add L)) m s

theorem applyMap_ext (L : Z → V →ₗ[ℂ] V') (a : I) (m : Finset I → Z → V) :
    applyMap L (ext a m) = ext a (applyMap L m) := by
  funext S z
  simp only [applyMap, ext_apply]
  split_ifs <;> simp

theorem applyMap_int (L : Z → V →ₗ[ℂ] V') (a : I) (m : Finset I → Z → V) :
    applyMap L (int a m) = int a (applyMap L m) := by
  funext S z
  simp only [applyMap, int]
  split_ifs <;> simp

end Forms

namespace BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
  [Module ℂ W'] {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'}

theorem applyMap_mem_cochains {L : S.Point → W →ₗ[ℂ] W'}
    (hL : ∀ w, (fun z => L z w) ∈ regularMaps S.ring W') {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.cochains W) : Forms.applyMap L m ∈ S.cochains W' := fun T =>
  apply_mem_regularMaps hL (hm T)

/-- An equivariant even family of linear maps commutes with the Chevalley–Eilenberg
differential. -/
theorem ceOn_applyMap (hρ : IsRationalRep R₀ ρ) {L : S.Point → W →ₗ[ℂ] W'}
    (hL : ∀ (a : Root n ℓ) t z w, L (rootSubgroup (G := G) a t • z)
      (ρ (rootSubgroup (G := G) a t) w) = ρ' (rootSubgroup (G := G) a t) (L z w))
    (K : Finset (Fin ℓ)) {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    S.ceOn ρ' K (Forms.applyMap L m) = Forms.applyMap L (S.ceOn ρ K m) := by
  have hlie : ∀ a, S.lieForm ρ' a (Forms.applyMap L m) = Forms.applyMap L (S.lieForm ρ a m) :=
    fun a => funext fun T => lie_pointwise hρ a (hL a) (hm T)
  rw [ceOn, ceOn, Forms.applyMap_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [bracketForm, Forms.applyMap_sub, Forms.applyMap_ext, Forms.applyMap_sum,
    Forms.applyMap_int, hlie]

/-- An even family of linear maps is conjugation invariant. -/
theorem conjParity_pow_eq_self (hσ : ∀ w, σ (σ w) = w) {L : W →ₗ[ℂ] W'}
    (hL : ∀ w, σ' (L w) = L (σ w)) (k : ℕ) : (conjParity σ σ' ^ k) L = L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    ext w
    simp [hL, hσ]

/-- An even field of degree zero acts pointwise. -/
theorem act_single_empty_even (hσ : ∀ w, σ (σ w) = w) {L : S.Point → W →ₗ[ℂ] W'}
    (hL : ∀ z w, σ' (L z w) = L z (σ w)) (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' (Forms.single ∅ L) m = Forms.applyMap L m := by
  rw [act, Forms.single_empty_mul]
  funext T z
  simp [conjParity_pow_eq_self hσ (hL z), Forms.applyMap]

variable (S) in
/-- The regular functions invariant under `G`. -/
def leftInvariants : Subalgebra ℂ (S.Point → ℂ) where
  carrier := {a | a ∈ S.ring ∧ ∀ (g : G) z, a (((g, 1, 1) : EquivGroup G n ℓ) • z) = a z}
  mul_mem' ha hb := ⟨S.ring.mul_mem ha.1 hb.1, fun g z => by simp [ha.2, hb.2]⟩
  add_mem' ha hb := ⟨S.ring.add_mem ha.1 hb.1, fun g z => by simp [ha.2, hb.2]⟩
  algebraMap_mem' c := ⟨S.ring.algebraMap_mem c, fun g z => rfl⟩

theorem mem_leftInvariants {a : S.Point → ℂ} :
    a ∈ S.leftInvariants ↔
      a ∈ S.ring ∧ ∀ (g : G) z, a (((g, 1, 1) : EquivGroup G n ℓ) • z) = a z :=
  Iff.rfl

theorem strongIncl_left (g : G) :
    strongIncl G n ℓ (g, 1, 1) = ((g, 1, 1) : EquivGroup G n ℓ) :=
  Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDiag) rfl)

theorem monomialWeight_left (T : Finset (Root n ℓ)) (g : G) :
    monomialWeight G T (g, 1, 1) = 1 := by
  simp [monomialWeight, MonoidHom.finsetProd_apply, rootWeight]

/-- Homogeneous fields between representations with trivial `G` have invariant coefficients. -/
theorem IsHomogeneous.mem_leftInvariants {p : ℤ} {f : S.Field W W'}
    (hf : S.IsHomogeneous ρ σ ρ' σ' p f) (hρ : ∀ g w, ρ ((g, 1, 1) : EquivGroup G n ℓ) w = w)
    (hρ' : ∀ g w, ρ' ((g, 1, 1) : EquivGroup G n ℓ) w = w) (T : Finset (Root n ℓ)) (w : W) :
    (fun z => f T z w) ∈ regularMaps S.leftInvariants W' := by
  refine mem_regularMaps_of_dual (hf.regular T w) fun φ => ⟨?_, fun g z => ?_⟩
  · exact regularMaps_complex.1 (linearMap_comp_mem_regularMaps φ (hf.regular T w))
  · have h := hf.equivariant (g, 1, 1) T z w
    rw [strongIncl_left, hρ, hρ', monomialWeight_left] at h
    simp [h]

/-- A field with invariant coefficients between representations with trivial `G` is homogeneous
when it is equivariant for the torus. -/
theorem isHomogeneous_of_leftInvariant {p : ℤ} {f : S.Field W W'}
    (hρ : ∀ g w, ρ ((g, 1, 1) : EquivGroup G n ℓ) w = w)
    (hρ' : ∀ g w, ρ' ((g, 1, 1) : EquivGroup G n ℓ) w = w)
    (hreg : ∀ T w, (fun z => f T z w) ∈ regularMaps S.leftInvariants W')
    (hpar : ∀ T z w, σ' (f T z w) = (-1 : ℂ) ^ (p + T.card) • f T z (σ w))
    (htorus : ∀ (t : (Fin ℓ → Fin n → ℂˣ) × (ℂˣ × ℂˣ)) T z w,
      f T (strongIncl G n ℓ (1, t) • z) (ρ (strongIncl G n ℓ (1, t)) w) =
        ((monomialWeight G T (1, t) : ℂ) * (t.2.2 : ℂ) ^ p) •
          ρ' (strongIncl G n ℓ (1, t)) (f T z w)) :
    S.IsHomogeneous ρ σ ρ' σ' p f where
  regular T w := by
    refine regularMaps_induction (P := fun f => f ∈ regularMaps S.ring W') (hreg T w)
      (fun a ha v => smul_vec_mem_regularMaps ha.1 v) fun _ _ h h' => add_mem h h'
  parity := hpar
  equivariant := fun ⟨g, t⟩ T z w => by
    have hs : ((g, t) : StrongGroup G n ℓ) = (g, 1, 1) * (1, t) :=
      Prod.ext (mul_one g).symm (Prod.ext (one_mul t.1).symm (one_mul t.2).symm)
    have hinv : ∀ z, f T (((g, 1, 1) : EquivGroup G n ℓ) • z) = f T z := fun z => by
      ext v
      exact regularMaps_induction
        (P := fun a => a (((g, 1, 1) : EquivGroup G n ℓ) • z) = a z) (hreg T v)
        (fun a ha u => by simp [ha.2]) fun a b ha hb => by simp [ha, hb]
    rw [hs, map_mul, map_mul, map_mul, map_mul, strongIncl_left, SemigroupAction.mul_smul,
      monomialWeight_left, one_mul, Module.End.mul_apply, Module.End.mul_apply, hρ, hρ', hinv,
      htorus t T z w]
    simp

end BorelSpace

namespace EquivariantFactorization

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} {X Y : MixedFactorization S F}

/-- A map of factorizations given pointwise by even equivariant linear maps. -/
def homOfPointwise (L : S.Point → X.carrier →ₗ[ℂ] Y.carrier)
    (hreg : ∀ w, (fun z => L z w) ∈ regularMaps S.ring Y.carrier)
    (heven : ∀ z w, Y.sign (L z w) = L z (X.sign w))
    (hequiv : ∀ (s : StrongGroup G n ℓ) z w,
      L (strongIncl G n ℓ s • z) (X.rep (strongIncl G n ℓ s) w) =
        Y.rep (strongIncl G n ℓ s) (L z w))
    (hcomm : ∀ m ∈ S.cochains X.carrier,
      Forms.applyMap L (X.total m) = Y.total (Forms.applyMap L m)) : X ⟶ Y where
  field := Forms.single ∅ L
  homogeneous :=
    { regular := fun T w => by
        by_cases h : T = ∅
        · subst h
          simpa [Forms.single_apply_self] using hreg w
        · simp only [Forms.single_apply_ne h]
          exact Submodule.zero_mem _
      parity := fun T z w => by
        by_cases h : T = ∅
        · subst h
          simp [Forms.single_apply_self, heven]
        · simp [Forms.single_apply_ne h]
      equivariant := fun s T z w => by
        by_cases h : T = ∅
        · subst h
          simp [Forms.single_apply_self, hequiv]
        · simp [Forms.single_apply_ne h] }
  comm m hm := by
    rw [BorelSpace.act_single_empty_even X.sign_sign heven,
      BorelSpace.act_single_empty_even X.sign_sign heven, hcomm m hm]

/-- Pointwise inverse families give inverse maps. -/
theorem homOfPointwise_comp {L : S.Point → X.carrier →ₗ[ℂ] Y.carrier}
    {L' : S.Point → Y.carrier →ₗ[ℂ] X.carrier} {h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄'}
    (h : ∀ z w, L' z (L z w) = w) :
    homOfPointwise L h₁ h₂ h₃ h₄ ≫ homOfPointwise L' h₁' h₂' h₃' h₄' = 𝟙 X := by
  refine Hom.ext ?_
  rw [comp_field, id_field]
  show Forms.mul _ _ (Forms.single ∅ L') (Forms.single ∅ L) = _
  rw [Forms.mul_single, if_pos (Finset.disjoint_empty_left _)]
  simp only [Finset.empty_union, Finset.card_empty, pow_zero, Forms.shuffle_empty_left, one_smul]
  refine congrArg (Forms.single ∅) (funext fun z => LinearMap.ext fun w => ?_)
  simpa using h z w

end EquivariantFactorization

/-- An equivariant regular map from a space to `G`, a copy of `B` acting on its right. -/
structure StrongSection (S : BorelSpace G R₀ n ℓ) where
  /-- The copy of `B` acting on the right. -/
  copy : Fin ℓ
  /-- The homomorphism by which it acts. -/
  right : borelSubgroup n →* G
  /-- The map. -/
  toFun : S.Point → G
  equivariant : ∀ (h : EquivGroup G n ℓ) z, toFun (h • z) = h.1 * toFun z * (right (h.2.1 copy))⁻¹
  regular : ∀ a ∈ R₀, (fun z => a (toFun z)) ∈ S.ring
  right_regular : ∀ a ∈ R₀, (fun h : EquivGroup G n ℓ => a (right (h.2.1 copy))) ∈
    equivGroupRing R₀ n ℓ

namespace StrongSection

variable {S : BorelSpace G R₀ n ℓ} (γ : StrongSection S)

/-- The endomorphism `(g, b, s) ↦ (j b_k, b, s)` of the group, which forgets `G`. -/
def forget : EquivGroup G n ℓ →* EquivGroup G n ℓ where
  toFun h := (γ.right (h.2.1 γ.copy), h.2)
  map_one' := Prod.ext (map_one γ.right) rfl
  map_mul' _ _ := Prod.ext (map_mul γ.right _ _) rfl

theorem forget_left (g : G) : γ.forget ((g, 1, 1) : EquivGroup G n ℓ) = 1 :=
  Prod.ext (map_one γ.right) rfl

/-- The element `(γ z)⁻¹` of the group. -/
def frameInv (z : S.Point) : EquivGroup G n ℓ := ((γ.toFun z)⁻¹, 1, 1)

/-- The element `γ z` of the group. -/
def frame (z : S.Point) : EquivGroup G n ℓ := (γ.toFun z, 1, 1)

theorem frameInv_mul_frame (z : S.Point) : γ.frameInv z * γ.frame z = 1 :=
  Prod.ext (inv_mul_cancel _) (mul_one _)

theorem frame_mul_frameInv (z : S.Point) : γ.frame z * γ.frameInv z = 1 :=
  Prod.ext (mul_inv_cancel _) (mul_one _)

theorem frameInv_smul (h : EquivGroup G n ℓ) (z : S.Point) :
    γ.frameInv (h • z) * h = γ.forget h * γ.frameInv z :=
  Prod.ext (by simp [frameInv, forget, γ.equivariant, mul_assoc])
    ((one_mul _).trans (mul_one _).symm)

theorem frame_smul (h : EquivGroup G n ℓ) (z : S.Point) :
    γ.frame (h • z) * γ.forget h = h * γ.frame z :=
  Prod.ext (by simp [frame, forget, γ.equivariant])
    ((one_mul _).trans (mul_one _).symm)

/-- Functions on the group restricted along a regular map to `G` are regular. -/
theorem comp_left_mem {φ : S.Point → G} (hφ : ∀ a ∈ R₀, (fun z => a (φ z)) ∈ S.ring)
    {f : EquivGroup G n ℓ → ℂ} (hf : f ∈ equivGroupRing R₀ n ℓ) :
    (fun z => f (φ z, 1, 1)) ∈ S.ring := by
  have hc : ∀ c : ℂ, (fun _ : S.Point => c) ∈ S.ring := fun c => S.ring.algebraMap_mem c
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨b, hb, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
    · exact hφ b hb
    · exact hc _
    · simpa using hc 1
    · rcases hx with rfl | rfl | rfl | rfl <;> simpa using hc 1
  | algebraMap c => exact S.ring.algebraMap_mem c
  | add x y _ _ hx hy => exact S.ring.add_mem hx hy
  | mul x y _ _ hx hy => exact S.ring.mul_mem hx hy

theorem comp_forget_mem {f : EquivGroup G n ℓ → ℂ} (hf : f ∈ equivGroupRing R₀ n ℓ) :
    (fun h => f (γ.forget h)) ∈ equivGroupRing R₀ n ℓ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨b, hb, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
    · exact γ.right_regular b hb
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨p, rfl⟩))
    · rcases hx with rfl | rfl | rfl | rfl <;>
        exact Algebra.subset_adjoin (Or.inr (by simp [forget]))
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n ℓ) W}

theorem frame_mem_regularMaps (hρ : IsRationalRep R₀ ρ) (w : W) :
    (fun z => ρ (γ.frame z) w) ∈ regularMaps S.ring W :=
  comp_mem_regularMaps (R' := S.ring) γ.frame (fun _ hf => comp_left_mem γ.regular hf) (hρ w)

theorem frameInv_mem_regularMaps (hρ : IsRationalRep R₀ ρ) (w : W) :
    (fun z => ρ (γ.frameInv z) w) ∈ regularMaps S.ring W :=
  comp_mem_regularMaps (R' := S.ring) γ.frameInv
    (fun _ hf => comp_left_mem
      (fun a ha => γ.regular (fun g => a g⁻¹) (S.regular_inv a ha)) hf) (hρ w)

theorem isRationalRep_forget (hρ : IsRationalRep R₀ ρ) :
    IsRationalRep R₀ (ρ.comp γ.forget : Representation ℂ (EquivGroup G n ℓ) W) := fun w =>
  comp_mem_regularMaps (R' := equivGroupRing R₀ n ℓ) γ.forget
    (fun _ hf => γ.comp_forget_mem hf) (hρ w)

variable {F : S.Point → ℂ} (X : MixedFactorization S F)

/-- The family `z ↦ ρ (γ z)⁻¹`. -/
def toTrivial (z : S.Point) : X.carrier →ₗ[ℂ] X.carrier := X.rep (γ.frameInv z)

/-- The family `z ↦ ρ (γ z)`. -/
def ofTrivial (z : S.Point) : X.carrier →ₗ[ℂ] X.carrier := X.rep (γ.frame z)

theorem toTrivial_ofTrivial (z : S.Point) (w : X.carrier) :
    γ.toTrivial X z (γ.ofTrivial X z w) = w := by
  rw [toTrivial, ofTrivial, ← Module.End.mul_apply, ← map_mul, frameInv_mul_frame, map_one,
    Module.End.one_apply]

theorem ofTrivial_toTrivial (z : S.Point) (w : X.carrier) :
    γ.ofTrivial X z (γ.toTrivial X z w) = w := by
  rw [toTrivial, ofTrivial, ← Module.End.mul_apply, ← map_mul, frame_mul_frameInv, map_one,
    Module.End.one_apply]

theorem toTrivial_smul (h : EquivGroup G n ℓ) (z : S.Point) (w : X.carrier) :
    γ.toTrivial X (h • z) (X.rep h w) = X.rep (γ.forget h) (γ.toTrivial X z w) := by
  simp only [toTrivial, ← Module.End.mul_apply, ← map_mul, frameInv_smul]

theorem ofTrivial_smul (h : EquivGroup G n ℓ) (z : S.Point) (w : X.carrier) :
    γ.ofTrivial X (h • z) (X.rep (γ.forget h) w) = X.rep h (γ.ofTrivial X z w) := by
  simp only [ofTrivial, ← Module.End.mul_apply, ← map_mul, frame_smul]

/-- The field of the trivialised factorization. -/
def trivialField : S.Field X.carrier X.carrier := fun T z =>
  (γ.toTrivial X z).comp ((X.diff T z).comp (γ.ofTrivial X z))

/-- The trivialised field is the conjugate of the field. -/
theorem act_trivialField (m : Finset (Root n ℓ) → S.Point → X.carrier) :
    S.act X.sign X.sign (γ.trivialField X) (Forms.applyMap (γ.toTrivial X) m) =
      Forms.applyMap (γ.toTrivial X) (S.act X.sign X.sign X.diff m) := by
  have hpow : ∀ k z (d : X.carrier →ₗ[ℂ] X.carrier), (conjParity X.sign X.sign ^ k)
      ((γ.toTrivial X z).comp (d.comp (γ.ofTrivial X z))) =
      (γ.toTrivial X z).comp (((conjParity X.sign X.sign ^ k) d).comp (γ.ofTrivial X z)) := by
    intro k z d
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply]
      ext w
      simp [toTrivial, ofTrivial, X.sign_rep]
  funext T z
  simp only [BorelSpace.act, Forms.mul, Forms.applyMap, map_sum, map_smul]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp [trivialField, hpow, ofTrivial_toTrivial]

/-- The total operator after the trivialisation. -/
theorem totalOp_applyMap {m : Finset (Root n ℓ) → S.Point → X.carrier}
    (hm : m ∈ S.cochains X.carrier) :
    S.totalOp (X.rep.comp γ.forget) X.sign (γ.trivialField X)
        (Forms.applyMap (γ.toTrivial X) m) =
      Forms.applyMap (γ.toTrivial X) (X.total m) := by
  rw [BorelSpace.totalOp, EquivariantFactorization.total, BorelSpace.totalOp,
    Forms.applyMap_add, act_trivialField, BorelSpace.ce, BorelSpace.ce,
    BorelSpace.ceOn_applyMap X.rational (fun a t z w => γ.toTrivial_smul X _ z w) _ hm]

theorem applyMap_toTrivial_ofTrivial (m : Finset (Root n ℓ) → S.Point → X.carrier) :
    Forms.applyMap (γ.toTrivial X) (Forms.applyMap (γ.ofTrivial X) m) = m :=
  funext fun T => funext fun z => γ.toTrivial_ofTrivial X z (m T z)

theorem applyMap_ofTrivial_toTrivial (m : Finset (Root n ℓ) → S.Point → X.carrier) :
    Forms.applyMap (γ.ofTrivial X) (Forms.applyMap (γ.toTrivial X) m) = m :=
  funext fun T => funext fun z => γ.ofTrivial_toTrivial X z (m T z)

/-- The factorization with `G` acting trivially on the representation. -/
def trivialise : MixedFactorization S F where
  carrier := X.carrier
  rep := X.rep.comp γ.forget
  rational := γ.isRationalRep_forget X.rational
  sign := X.sign
  sign_sign := X.sign_sign
  sign_rep h w := X.sign_rep _ w
  diff := γ.trivialField X
  homogeneous :=
    { regular := fun T w => BorelSpace.apply_mem_regularMaps
        (γ.frameInv_mem_regularMaps X.rational)
        (BorelSpace.apply_mem_regularMaps (X.homogeneous.regular T)
          (γ.frame_mem_regularMaps X.rational w))
      parity := fun T z w => by
        simp [trivialField, toTrivial, ofTrivial, X.sign_rep, X.homogeneous.parity]
      equivariant := fun s T z w => by
        show γ.toTrivial X _ (X.diff T _ (γ.ofTrivial X _ (X.rep (γ.forget _) w))) =
          _ • X.rep (γ.forget _) (γ.toTrivial X z (X.diff T z (γ.ofTrivial X z w)))
        rw [γ.ofTrivial_smul, X.homogeneous.equivariant, map_smul, γ.toTrivial_smul] }
  filtered := by
    obtain ⟨N, Φ, h0, hN, hanti, hrep, hsign, hdiff⟩ := X.filtered
    exact ⟨N, Φ, h0, hN, hanti, fun k h w hw => hrep k _ w hw, hsign,
      fun T hT z k w hw => hrep (k + 1) _ _ (hdiff T hT z k _ (hrep k _ w hw))⟩
  total_total m hm := by
    have hm' : Forms.applyMap (γ.ofTrivial X) m ∈ S.cochains X.carrier :=
      BorelSpace.applyMap_mem_cochains (γ.frame_mem_regularMaps X.rational) hm
    conv_lhs => rw [← γ.applyMap_toTrivial_ofTrivial X m]
    rw [γ.totalOp_applyMap X hm', γ.totalOp_applyMap X (X.total_mem_cochains hm'),
      EquivariantFactorization.total, X.total_total _ hm']
    funext T z
    simp [BorelSpace.potentialMul, Forms.applyMap, toTrivial_ofTrivial]

/-- `G` acts trivially on the trivialised factorization. -/
theorem trivialise_rep_left (g : G) (w : X.carrier) :
    (γ.trivialise X).rep ((g, 1, 1) : EquivGroup G n ℓ) w = w := by
  show X.rep (γ.forget _) w = w
  rw [forget_left, map_one, Module.End.one_apply]

/-- Every equivariant factorization is isomorphic to one with trivial `G`. -/
def trivialiseIso : X ≅ γ.trivialise X where
  hom := EquivariantFactorization.homOfPointwise (X := X) (Y := γ.trivialise X) (γ.toTrivial X)
    (fun w => γ.frameInv_mem_regularMaps X.rational w) (fun _ w => X.sign_rep _ w)
    (fun _ z w => γ.toTrivial_smul X _ z w) fun _ hm => (γ.totalOp_applyMap X hm).symm
  inv := EquivariantFactorization.homOfPointwise (X := γ.trivialise X) (Y := X) (γ.ofTrivial X)
    (fun w => γ.frame_mem_regularMaps X.rational w) (fun _ w => X.sign_rep _ w)
    (fun _ z w => γ.ofTrivial_smul X _ z w) fun m hm => by
      have h := γ.totalOp_applyMap X
        (BorelSpace.applyMap_mem_cochains (L := γ.ofTrivial X)
          (γ.frame_mem_regularMaps X.rational) hm)
      rw [γ.applyMap_toTrivial_ofTrivial X m] at h
      exact (congrArg (Forms.applyMap (γ.ofTrivial X)) h).trans
        (γ.applyMap_ofTrivial_toTrivial X _)
  hom_inv_id := EquivariantFactorization.homOfPointwise_comp (γ.ofTrivial_toTrivial X)
  inv_hom_id := EquivariantFactorization.homOfPointwise_comp (γ.toTrivial_ofTrivial X)

end StrongSection

end MatrixFactorization
