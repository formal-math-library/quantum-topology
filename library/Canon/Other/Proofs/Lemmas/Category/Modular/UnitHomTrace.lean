import Canon.Other.Proofs.Lemmas.Category.HomTrace
import Canon.Other.Proofs.Lemmas.Category.Modular.Orthogonality
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily

/-!
# The trace on morphisms out of the unit in a modular category

For an invertible S-matrix the loops of all simple colours, weighted by their dimensions, project
onto the unit. So `dim` times the trace of an endomorphism on the morphisms out of the unit is the
weighted sum of its traces inside the double braidings with the simple objects.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)]

/-- `dim` times the trace of `g` on the morphisms out of the unit is the weighted sum of the
traces of `g` inside the double braidings with the simple objects. -/
theorem sphericalDim_mul_trace_rightComp (hS : IsUnit (sMatrix k C)) {X : C} (g : X ⟶ X) :
    sphericalDim k C * LinearMap.trace k (𝟙_ C ⟶ X) (Linear.rightComp k (𝟙_ C) g) =
      ∑ i : SimpleClass C, qdim k i.rep *
        endScalar k (catTrace (i.rep ◁ g ≫ ((β_ i.rep X).hom ≫ (β_ X i.rep).hom))) := by
  classical
  have := simple_unit k (C := C)
  have hfam := isSplittingFamily_simpleRep (C := C) k
  let L : ∀ Y : C, (Y ⟶ Y) → k := fun Y h => ∑ i : SimpleClass C, qdim k i.rep *
    endScalar k (catTrace (((β_ i.rep Y).hom ≫ (β_ Y i.rep).hom) ≫ i.rep ◁ h))
  let R : ∀ Y : C, (Y ⟶ Y) → k := fun Y h =>
    sphericalDim k C * LinearMap.trace k (𝟙_ C ⟶ Y) (Linear.rightComp k (𝟙_ C) h)
  have Lcomm : ∀ (Y Z : C) (f : Y ⟶ Z) (h : Z ⟶ Y), L Y (f ≫ h) = L Z (h ≫ f) := fun Y Z f h =>
    Finset.sum_congr rfl fun i _ => by
      have hn := monodromy_naturality (𝟙 i.rep) f
      simp only [id_tensorHom] at hn
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← reassoc_of% hn,
        catTrace_comp_comm, MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc]
  have Ladd : ∀ (Y : C) {n : ℕ} (h : Fin n → (Y ⟶ Y)), L Y (∑ a, h a) = ∑ a, L Y (h a) :=
    fun Y n h => by
      simp only [L]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, whiskerLeft_sum, Preadditive.comp_sum, catTrace_sum, endScalar_sum]
  have Rcomm : ∀ (Y Z : C) (f : Y ⟶ Z) (h : Z ⟶ Y), R Y (f ≫ h) = R Z (h ≫ f) :=
    fun Y Z f h => by
      have e1 : Linear.rightComp k (𝟙_ C) (f ≫ h) =
          Linear.rightComp k (𝟙_ C) h ∘ₗ Linear.rightComp k (𝟙_ C) f :=
        LinearMap.ext fun φ => by simp
      have e2 : Linear.rightComp k (𝟙_ C) (h ≫ f) =
          Linear.rightComp k (𝟙_ C) f ∘ₗ Linear.rightComp k (𝟙_ C) h :=
        LinearMap.ext fun φ => by simp
      simp only [R, e1, e2]
      rw [LinearMap.trace_comp_comm']
  have Radd : ∀ (Y : C) {n : ℕ} (h : Fin n → (Y ⟶ Y)), R Y (∑ a, h a) = ∑ a, R Y (h a) :=
    fun Y n h => by
      have e : Linear.rightComp k (𝟙_ C) (∑ a, h a) = ∑ a, Linear.rightComp k (𝟙_ C) (h a) :=
        LinearMap.ext fun φ => by simp [Preadditive.comp_sum, LinearMap.sum_apply]
      simp only [R, e, map_sum, Finset.mul_sum]
  have key : ∀ (j : SimpleClass C) (c : k), L j.rep (c • 𝟙 j.rep) = R j.rep (c • 𝟙 j.rep) := by
    intro j c
    have hL : L j.rep (c • 𝟙 j.rep) = c * ∑ i, sMatrix k C j i * qdim k i.rep := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.comp_smul,
        Category.comp_id, catTrace_smul, endScalar_smul, sMatrix_comm, sMatrix, Matrix.of_apply,
        hopfLinkScalar]
      ring
    have hlin : Linear.rightComp k (𝟙_ C) (c • 𝟙 j.rep) = c • LinearMap.id :=
      LinearMap.ext fun f => by simp
    have hdim : (Module.finrank k (𝟙_ C ⟶ j.rep) : k) =
        if j = unitClass k C then 1 else 0 := by
      rw [← HomFinrank.finrank_hom_congr (nonempty_unitClass_iso (k := k)).some (Iso.refl j.rep),
        ← multiplicity_eq_finrank_hom, multiplicity_simple, SimpleClass.mk_rep]
      split_ifs <;> simp
    rw [hL, sum_sMatrix_mul_qdim hS, ← sphericalDim_eq_globalDim]
    simp only [R, hlin, map_smul, LinearMap.trace_id, hdim, smul_eq_mul]
    split_ifs <;> ring
  obtain ⟨n, idx, u, v, huv⟩ := hfam.exists_sum_eq_id X
  suffices h : R X g = L X g by
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [catTrace_comp_comm]
  have hg : g = ∑ a, (g ≫ u a) ≫ v a := by
    simp only [Category.assoc, ← Preadditive.comp_sum, huv, Category.comp_id]
  rw [hg, Radd, Ladd]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨c, hc⟩ := hfam.exists_smul (idx a) (v a ≫ g ≫ u a)
  rw [Rcomm, Lcomm, hc, key]

end Canon
