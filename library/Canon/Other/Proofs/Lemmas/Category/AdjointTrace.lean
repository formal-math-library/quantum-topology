import Canon.Other.Proofs.Lemmas.Category.Rigidity.DualBases
import Canon.Other.Proofs.Lemmas.Category.HomTrace

/-!
# Adjoint maps of Hom spaces have the same trace

In a pivotal category with a finite splitting family of non-zero dimensions, two linear
endomorphisms of `Hom(X, W)` and `Hom(W, X)` which are adjoint for the pairing by the categorical
trace have the same trace.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon

universe w v u

/-- If every vector is the sum of `e j` with the coefficients `φ j`, the trace of an endomorphism
is the sum of the coefficients `φ j` of the images of `e j`. -/
theorem trace_eq_sum_of_reconstruction {K M J : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] [Fintype J] (φ : J → M →ₗ[K] K) (e : J → M)
    (h : ∀ x, ∑ j, φ j x • e j = x) (R : M →ₗ[K] M) :
    LinearMap.trace K M R = ∑ j, φ j (R (e j)) := by
  have hR : R = ∑ j, (φ j).smulRight (R (e j)) := LinearMap.ext fun x => by
    conv_lhs => rw [← h x]
    simp [LinearMap.sum_apply]
  conv_lhs => rw [hR]
  simp [map_sum, LinearMap.trace_smulRight]

namespace IsSplittingFamily

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasScalarEnd_o k (𝟙_ C)]
  [RightRigidCategory C] [PivotalCategory C] [∀ X Y : C, Module.Finite k (X ⟶ Y)]
  {ι : Type w} [Fintype ι] {s : ι → C}

/-- Endomorphisms of `Hom(X, W)` and `Hom(W, X)` that are adjoint for the pairing
`(f, g) ↦ catTrace (f ≫ g)` have the same trace. -/
theorem trace_eq_trace_of_adjoint (h : IsSplittingFamily k s) (hd : ∀ i, qdim k (s i) ≠ 0)
    {X W : C} (R : (X ⟶ W) →ₗ[k] (X ⟶ W)) (L : (W ⟶ X) →ₗ[k] (W ⟶ X))
    (hRL : ∀ f g, catTrace (R f ≫ g) = catTrace (f ≫ L g)) :
    LinearMap.trace k _ R = LinearMap.trace k _ L := by
  classical
  let c : ∀ i, (s i ⟶ s i) →ₗ[k] k := fun i =>
    { toFun := fun m => (h.exists_smul i m).choose
      map_add' := fun m m' => smul_left_injective k (h.id_ne_zero i) <| by
        simp only [add_smul]
        rw [← (h.exists_smul i (m + m')).choose_spec, ← (h.exists_smul i m).choose_spec,
          ← (h.exists_smul i m').choose_spec]
      map_smul' := fun r m => smul_left_injective k (h.id_ne_zero i) <| by
        simp only [RingHom.id_apply, smul_eq_mul, ← smul_smul]
        rw [← (h.exists_smul i (r • m)).choose_spec, ← (h.exists_smul i m).choose_spec] }
  have hc : ∀ i m, c i m • 𝟙 (s i) = m := fun i m => (h.exists_smul i m).choose_spec.symm
  have htr : ∀ i m, c i m * qdim k (s i) = endScalar k (catTrace m) := fun i m => by
    conv_rhs => rw [← hc i m, catTrace_smul, endScalar_smul, catTrace_id]
    rfl
  let J := Σ i, Fin (finrank k (s i ⟶ X)) × Fin (finrank k (s i ⟶ W))
  let eX : J → (X ⟶ W) := fun j => h.proj X j.1 j.2.1 ≫ h.incl W j.1 j.2.2
  let eW : J → (W ⟶ X) := fun j => h.proj W j.1 j.2.2 ≫ h.incl X j.1 j.2.1
  let φ : J → (X ⟶ W) →ₗ[k] k := fun j => c j.1 ∘ₗ
    Linear.leftComp k _ (h.incl X j.1 j.2.1) ∘ₗ Linear.rightComp k _ (h.proj W j.1 j.2.2)
  let χ : J → (W ⟶ X) →ₗ[k] k := fun j => c j.1 ∘ₗ
    Linear.leftComp k _ (h.incl W j.1 j.2.2) ∘ₗ Linear.rightComp k _ (h.proj X j.1 j.2.1)
  have key : ∀ j, φ j (R (eX j)) * qdim k (s j.1) = endScalar k (catTrace (R (eX j) ≫ eW j)) :=
    fun j => by
    change c j.1 _ * _ = _
    rw [htr]
    congr 1
    change catTrace (h.incl X j.1 j.2.1 ≫ R (eX j) ≫ h.proj W j.1 j.2.2) = _
    rw [catTrace_comp_comm, Category.assoc]
  have key' : ∀ j, χ j (L (eW j)) * qdim k (s j.1) = endScalar k (catTrace (eX j ≫ L (eW j))) :=
    fun j => by
    change c j.1 _ * _ = _
    rw [htr]
    congr 1
    change catTrace (h.incl W j.1 j.2.2 ≫ L (eW j) ≫ h.proj X j.1 j.2.1) = _
    rw [catTrace_comp_comm, catTrace_comp_comm (eX j), Category.assoc]
  have hX : ∀ f, ∑ j, φ j f • eX j = f := fun f => by
    conv_rhs => rw [← Category.id_comp f, ← h.total X]
    simp only [J, Fintype.sum_sigma, Fintype.sum_prod_type, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [Category.assoc, h.eq_sum_incl (h.incl X i a ≫ f)]
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    conv_rhs => rw [← hc i ((h.incl X i a ≫ f) ≫ h.proj W i b)]
    simp [φ, eX]
  have hW : ∀ g, ∑ j, χ j g • eW j = g := fun g => by
    conv_rhs => rw [← Category.id_comp g, ← h.total W]
    simp only [J, Fintype.sum_sigma, Fintype.sum_prod_type, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun b _ => ?_)
    conv_rhs => rw [Category.assoc, h.eq_sum_incl (h.incl W i b ≫ g)]
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [← hc i ((h.incl W i b ≫ g) ≫ h.proj X i a)]
    simp [χ, eW]
  rw [trace_eq_sum_of_reconstruction φ eX hX, trace_eq_sum_of_reconstruction χ eW hW]
  exact Finset.sum_congr rfl fun j _ => mul_right_cancel₀ (hd j.1)
    ((key j).trans (by rw [hRL, key']))

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasScalarEnd_o k (𝟙_ C)]
  [RightRigidCategory C] [PivotalCategory C] in
/-- The trace of an endomorphism of the morphisms from a member, through dual bases. -/
theorem trace_eq_sum_incl_proj (h : IsSplittingFamily k s) {i : ι} [HasScalarEnd_o k (s i)] {A : C}
    (R : (s i ⟶ A) →ₗ[k] (s i ⟶ A)) :
    LinearMap.trace k _ R = ∑ b, endScalar k (R (h.incl A i b) ≫ h.proj A i b) := by
  let φ : Fin (finrank k (s i ⟶ A)) → (s i ⟶ A) →ₗ[k] k := fun b =>
    { toFun := fun f => endScalar k (f ≫ h.proj A i b)
      map_add' := fun f g => by rw [Preadditive.add_comp, endScalar_add]
      map_smul' := fun r f => by simp [endScalar_smul] }
  refine trace_eq_sum_of_reconstruction φ (h.incl A i) (fun f => ?_) R
  conv_rhs => rw [h.eq_sum_incl f]
  refine Finset.sum_congr rfl fun b _ => ?_
  change endScalar k (f ≫ h.proj A i b) • h.incl A i b = _
  conv_rhs => rw [← endScalar_smul_id (k := k) (f ≫ h.proj A i b)]
  rw [Linear.smul_comp, Category.id_comp]

/-- Composition with an endomorphism on the morphisms into and out of an object has the same
trace on either side. -/
theorem trace_leftComp_eq_trace_rightComp (h : IsSplittingFamily k s)
    (hd : ∀ i, qdim k (s i) ≠ 0) {X W : C} (g : X ⟶ X) :
    LinearMap.trace k _ (Linear.leftComp k W g) =
      LinearMap.trace k _ (Linear.rightComp k W g) :=
  h.trace_eq_trace_of_adjoint hd _ _ fun f f' => by
    change catTrace ((g ≫ f) ≫ f') = catTrace (f ≫ f' ≫ g)
    rw [Category.assoc, catTrace_comp_comm g, Category.assoc]

end IsSplittingFamily

end Canon
