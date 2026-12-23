import Canon.Lemmas.CategoryTheory.Triangulated.CoefficientsAbove
import Canon.Lemmas.RingTheory.Derivation.DualNumbers
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AlgebraBaseChange
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.ValueBaseChange

/-!
# Families whose values are those of the structure sheaf

Let `e` be an exact functor on the sheaves on a prestack that preserves coproducts and compactness.
Suppose that its values at families over dual numbers are flat over these.  Then finite values at an
affine family over a smooth algebra are projective, and if they are those of the structure sheaf at
one point over a field, then they are so at every point over a field where the function 1 does not
vanish.  This holds degree by degree, from above.

## Main results

* `SatakeTheory.MainEquivalence.AffineFamily.IsBaseChange.hasNoPositiveValues`
* `SatakeTheory.MainEquivalence.AffineFamily.finite_and_projective_of_dualNumber`
* `SatakeTheory.MainEquivalence.AffineFamily.isUnitalFrom_of_dualNumber`
* `SatakeTheory.MainEquivalence.AffineFamily.IsBaseChange.isUnitalFrom_of_isField`
-/

universe u

open CategoryTheory Limits DerivedGeometry SatakeTheory.CoarseFunctor DerivedGeometry.Prestack
  TensorProduct
open scoped DualNumber

/-- The rank at a point over a field. -/
theorem Module.finrank_tensor_eq {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Projective R M] (K : Type*) [Field K] [Algebra R K] :
    Module.finrank K (K ⊗[R] M) = Module.rankAtStalk M (⊥ : PrimeSpectrum R) := by
  have : Module.Free K (K ⊗[R] M) := Module.Free.of_divisionRing _ _
  have h := Module.rankAtStalk_baseChange (R := R) (M := M) (⊥ : PrimeSpectrum K)
  rw [Module.rankAtStalk_eq_finrank_of_free] at h
  exact h.trans (Module.rankAtStalk_eq_of_le_of_finite_of_flat M bot_le).symm

namespace SatakeTheory.MainEquivalence.AffineFamily

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {R : Type u} [CommRing R]
  [Algebra k R] (F : AffineFamily Y R) {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] (e : StableHomotopy (isStableCategory_qcoh Y) ⥤ D)
  [e.Additive]

/-- The values at connective sheaves have no positive degrees. -/
def HasNoPositiveValues : Prop :=
  ∀ M : StableHomotopy (isStableCategory_qcoh F.base),
    (∀ i : ℤ, 0 < i → Subsingleton (unitObject F.base ⟶ M⟦i⟧)) →
      ∀ i : ℤ, 0 < i → Subsingleton (e.obj (unitObject Y) ⟶ (e.obj (F.push.obj M))⟦i⟧)

/-- In the degrees `≥ n` the values are those of the structure sheaf. -/
def IsUnitalFrom (n : ℤ) : Prop :=
  (∀ i ≥ n, i ≠ 0 → Subsingleton (F.Value e i)) ∧ Function.Bijective fun r : R => r • F.one e

variable {F e} in
theorem isUnital_iff_forall : F.IsUnital e ↔ ∀ n ≤ 0, F.IsUnitalFrom e n :=
  ⟨fun h _ _ => ⟨fun i _ => h.1 i, h.2⟩, fun h =>
    ⟨fun i hi => (h (min i 0) (min_le_right i 0)).1 i (min_le_left i 0) hi, (h 0 le_rfl).2⟩⟩

variable {F e} in
theorem IsUnitalFrom.mono {m n : ℤ} (h : F.IsUnitalFrom e m) (hmn : m ≤ n) : F.IsUnitalFrom e n :=
  ⟨fun i hi => h.1 i (hmn.trans hi), h.2⟩

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [e.Additive] in
variable {F e} in
/-- Base change keeps the vanishing of positive values. -/
theorem IsBaseChange.hasNoPositiveValues (hF : F.HasNoPositiveValues e) {R' : Type u} [CommRing R']
    [Algebra k R'] [Algebra R R'] {F' : AffineFamily Y R'} (h : F.IsBaseChange F') :
    F'.HasNoPositiveValues e := by
  intro M hM i hi
  obtain ⟨g, ⟨α⟩, -⟩ := h
  have := (factorsFiniteSums_unitObject F'.isStronglyInitial_point F'.proj_point).1
  have := isLeftAdjoint_hoPull F.isStronglyInitial_point F.proj_point g
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh F.base)
    (hD := isStableCategory_qcoh F'.base) (preservesSmallColimits_underlyingPullback_field g)
  let P := Adjunction.ofIsLeftAdjoint (hoPull g)
  let ρ : (hoPull g).rightAdjoint ⋙ F.push ≅ F'.push :=
    ((F.adj.comp P).ofNatIsoLeft α).rightAdjointUniq F'.adj
  have h := hF ((hoPull g).rightAdjoint.obj M) (fun i hi =>
    Triangulated.subsingleton_hom_rightAdjoint P (eqToIso (hoPull_obj_unitObject g)) (hM i hi)) i hi
  exact @Equiv.subsingleton _ _ ((shiftFunctor D i).mapIso (e.mapIso (ρ.app M))).symm.homToEquiv h

variable [HasZeroObject D] [Pretriangulated D] [e.CommShift ℤ] [e.IsTriangulated]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) e]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F.push]
  (hy : Triangulated.CompactThick.factorsFiniteSums.{u} D (e.obj (unitObject Y)))

include hy

variable {F} in
/-- **Base change of the values, degree by degree.** -/
theorem IsBaseChange.exists_linearEquiv_of_flat (hup : F.HasNoPositiveValues e) {R' : Type u}
    [CommRing R'] [Algebra k R'] [Algebra R R'] {F' : AffineFamily Y R'} (h : F.IsBaseChange F')
    {n : ℤ} (hn : n ≤ 0) (hF : ∀ i > n, Module.Flat R (F.Value e i)) :
    ∃ (θ : ∀ i ≥ n, R' ⊗[R] F.Value e i ≃ₗ[R'] F'.Value e i) (u : R'ˣ),
      θ 0 hn (1 ⊗ₜ F.one e) = u • F'.one e := by
  obtain ⟨_, hO⟩ := factorsFiniteSums_unitObject F.isStronglyInitial_point F.proj_point
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh F.base) (isCocomplete_qcoh F.base)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_qcoh F.base) (preservesSmallColimits_underlyingPullback_field F.map)
  let := F.adj.rightAdjointCommShift ℤ
  have := F.adj.commShift_of_leftAdjoint ℤ
  have := F.adj.isTriangulated_rightAdjoint
  have := F.adj.right_adjoint_additive
  exact h.exists_linearEquiv_of_bijective e (S := (· ≥ n)) hn fun i hi M hM _ =>
    Triangulated.bijective_valueMap_of_flat hO
      (fun i => subsingleton_unitObject_shift F.isStronglyInitial_point F.proj_point)
      F.functions.bijective (fun i => Function.bijective_id) hy
      (fun M hM => hup M fun i hi => hM i hi.ne') hF hM hi

section DualNumbers

variable [Algebra.Smooth k R] (hup : F.HasNoPositiveValues e) {n : ℤ}
  (hfin : ∀ i ≥ n, i ≤ 0 → Module.Finite R (F.Value e i))
  (hlift : ∀ {A : Type u} [CommRing A] [Algebra k A] [IsLocalRing A] [Module.Finite k A]
    (G : AffineFamily Y A[ε]), G.HasNoPositiveValues e → ∀ (i : ℤ) (a : G.Value e i),
      (ε : A[ε]) • a = 0 → ∃ b, (ε : A[ε]) • b = a)

include hup hfin hlift

/-- Finite values are projective, if those over dual numbers are flat over these. -/
theorem finite_and_projective_of_dualNumber {i : ℤ} (hi : i ≥ n) :
    Module.Finite R (F.Value e i) ∧ Module.Projective R (F.Value e i) := by
  have key (j : ℕ) : ∀ i ≥ n, 0 < i + j →
      Module.Finite R (F.Value e i) ∧ Module.Projective R (F.Value e i) := by
    induction j with
    | zero =>
      intro i _ hi
      have : Subsingleton (F.Value e i) := hup _ (fun j hj =>
        subsingleton_unitObject_shift F.isStronglyInitial_point F.proj_point hj.ne') i
          (by simpa using hi)
      exact ⟨inferInstance, inferInstance⟩
    | succ j ih =>
      intro i hi hj
      obtain hi₀ | hi₀ := le_or_gt i 0
      · have := hfin i hi hi₀
        refine ⟨this, Module.projective_of_dualNumber (k := k) fun A _ _ _ _ _ _ x hx => ?_⟩
        obtain ⟨G, hG⟩ := F.exists_isBaseChange_algebraMap A[ε]
        obtain ⟨θ, -⟩ := hG.exists_linearEquiv_of_flat e hy hup hi₀ fun l hl =>
          have := (ih l (hi.trans hl.le) (by push_cast at hj; omega)).2
          inferInstance
        obtain ⟨b, hb⟩ := hlift G (hG.hasNoPositiveValues hup) i (θ i le_rfl x)
          (by rw [← map_smul, hx, map_zero])
        exact ⟨(θ i le_rfl).symm b, by rw [← map_smul, hb, LinearEquiv.symm_apply_apply]⟩
      · exact ih i hi (by omega)
  exact key (1 - i).toNat i hi (by omega)

/-- A family without values in degree `n` has none at its points. -/
theorem isUnitalFrom_of_subsingleton_value (hn : n < 0) (h₀ : Subsingleton (F.Value e n))
    {K : Type u} [CommRing K] [Algebra k K] [Algebra R K] {F' : AffineFamily Y K}
    (h : F.IsBaseChange F') (h' : F'.IsUnitalFrom e (n + 1)) : F'.IsUnitalFrom e n := by
  obtain ⟨θ, -⟩ := h.exists_linearEquiv_of_flat e hy hup hn.le fun i hi =>
    have := (F.finite_and_projective_of_dualNumber e hy hup hfin hlift hi.le).2
    inferInstance
  refine ⟨fun i hi hi₀ => ?_, h'.2⟩
  obtain rfl | hi := hi.eq_or_lt'
  · exact (θ i le_rfl).symm.toEquiv.subsingleton
  · exact h'.1 i hi hi₀

variable [IsDomain R]

/-- **Members of a family.** -/
theorem isUnitalFrom_of_dualNumber (hn : n ≤ 0) {K₁ K₂ : Type u} [CommRing K₁] [Algebra k K₁]
    [Algebra R K₁] (hK₁ : IsField K₁) [CommRing K₂] [Algebra k K₂] [Algebra R K₂] (hK₂ : IsField K₂)
    {F₁ : AffineFamily Y K₁} {F₂ : AffineFamily Y K₂} (h₁ : F.IsBaseChange F₁)
    (h₂ : F.IsBaseChange F₂) (hone : F₂.one e = 0 → Subsingleton (F₂.Value e 0))
    (h : F₁.IsUnitalFrom e n) : F₂.IsUnitalFrom e n := by
  let := hK₁.toField
  let := hK₂.toField
  have hp (i : ℤ) (hi : i ≥ n) := F.finite_and_projective_of_dualNumber e hy hup hfin hlift hi
  have hflat (i : ℤ) (hi : i > n) : Module.Flat R (F.Value e i) :=
    have := (hp i hi.le).2
    inferInstance
  obtain ⟨θ₁, u₁, hθ₁⟩ := h₁.exists_linearEquiv_of_flat e hy hup hn hflat
  obtain ⟨θ₂, u₂, hθ₂⟩ := h₂.exists_linearEquiv_of_flat e hy hup hn hflat
  have hr (i : ℤ) (hi : i ≥ n) :
      Module.finrank K₂ (F₂.Value e i) = Module.finrank K₁ (F₁.Value e i) := by
    obtain ⟨_, _⟩ := hp i hi
    rw [← (θ₁ i hi).finrank_eq, ← (θ₂ i hi).finrank_eq, Module.finrank_tensor_eq,
      Module.finrank_tensor_eq]
  have h0 : F₁.one e ≠ 0 := fun h0 => one_ne_zero (h.2.1 (a₁ := 1) (a₂ := 0) (by simp [h0]))
  have hr₁ : Module.finrank K₂ (F₂.Value e 0) = 1 :=
    (hr 0 hn).trans (finrank_eq_one (F₁.one e) h0 fun w => h.2.2 w)
  have h₂0 : F₂.one e ≠ 0 := fun h => by
    have := hone h
    exact zero_ne_one (Module.finrank_zero_of_subsingleton.symm.trans hr₁)
  refine ⟨fun i hi hi₀ => ?_, fun a b hab => smul_left_injective _ h₂0 hab,
    fun w => exists_smul_eq_of_finrank_eq_one hr₁ h₂0 w⟩
  have := h.1 i hi hi₀
  have : Module.Finite K₂ (F₂.Value e i) :=
    have := (hp i hi).1
    Module.Finite.equiv (θ₂ i hi)
  exact Module.finrank_zero_iff.1 ((hr i hi).trans (Module.finrank_zero_of_subsingleton))

end DualNumbers

variable {F} in
/-- Over fields the values may be computed after base change. -/
theorem IsBaseChange.isUnitalFrom_of_isField (hR : IsField R) {R' : Type u} [CommRing R']
    [Algebra k R'] [Algebra R R'] (hR' : IsField R') {F' : AffineFamily Y R'}
    (h : F.IsBaseChange F') {n : ℤ} (hF' : F'.IsUnitalFrom e n) : F.IsUnitalFrom e n := by
  let := hR.toField
  let := hR'.toField
  obtain ⟨θ, u, hθ⟩ := h.exists_linearEquiv e hy fun i => inferInstance
  have hr (i : ℤ) : Module.finrank R (F.Value e i) = Module.finrank R' (F'.Value e i) := by
    rw [← (θ i).finrank_eq, Module.finrank_baseChange]
  have h0' : F'.one e ≠ 0 := fun h0 => one_ne_zero (hF'.2.1 (a₁ := 1) (a₂ := 0) (by simp [h0]))
  have h0 : F.one e ≠ 0 := fun h => h0' <| (smul_eq_zero_iff_eq u).1 <| by
    rw [← hθ, h, TensorProduct.tmul_zero, map_zero]
  have h1 : Module.finrank R (F.Value e 0) = 1 :=
    (hr 0).trans (finrank_eq_one (F'.one e) h0' fun w => hF'.2.2 w)
  refine ⟨fun i hi hi₀ => ?_, fun a b hab => smul_left_injective _ h0 hab,
    fun w => exists_smul_eq_of_finrank_eq_one h1 h0 w⟩
  have := hF'.1 i hi hi₀
  have := (θ i).toEquiv.subsingleton
  exact (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right R R').1 this

end SatakeTheory.MainEquivalence.AffineFamily
