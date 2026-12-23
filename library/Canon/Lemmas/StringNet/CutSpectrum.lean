import Canon.Lemmas.CombinatorialMap.FaceSetReduction
import Canon.Lemmas.StringNet.ClosedFunctional
import Canon.Lemmas.StringNet.CycleSpectrum
import Canon.Lemmas.StringNet.EdgeErasureLift
import Canon.Lemmas.StringNet.EdgeNetBijective
import Canon.Lemmas.StringNet.EdgeNetLoops
import Canon.Lemmas.StringNet.EdgeSupport
import Canon.Lemmas.StringNet.TransitionConnect
import Canon.Lemmas.StringNet.VertexNetLoop
import Canon.Lemmas.StringNet.VertexNetSurjective
import Canon.Lemmas.StringNet.VertexSupport

/-!
# The spectrum of a string net of the sphere across a cut

A cut of a cell decomposition of the sphere into two connected sets of faces is reduced to the
cut of a cycle between two faces by erasing edges and vertices inside one side, and these moves
do not change the spectrum. So the normalised Schmidt spectrum of a functional that removes loops
depends only on the number of edges between the two sides.

## Main results

* `StringNet.cutSpectrumSum_eq_sum`: the spectrum across any cut.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory CombinatorialMapB
open scoped ComplexConjugate

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)
  {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W)}
  (hB : ∀ W i j, B W i ≫ dagger (B W j) = if i = j then 𝟙 (𝟙_ C) else 0)
  {r : SimpleClass C → ℂ} (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim ℂ i.out)
  (hreal : ∀ i, conj (r i) = r i) (hdual : ∀ a, r (SimpleClass.dual ℂ a) = r a)

/-- The spectrum across a cut is a given number for every choice of a functional that removes
loops. -/
def HasCutSum (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))
    (r : SimpleClass C → ℂ) (f₀ : ℝ → ℝ) (T : ℝ) {D V E F : Type} [Finite D]
    (M : CombinatorialMapB D V E F) (R : Set F) : Prop :=
  ∀ (o : Orientation M) (base : F → D) (hbase : ∀ f, M.face (base f) = f)
    (φ : space ℂ C M o base →ₗ[ℂ] ℂ), φ ≠ 0 →
    (∀ (p : V) (X : C), φ ∘ₗ loops ℂ M o base (loopAt p X) =
      PivotalCategoryB.scalarDim ℂ X • φ) →
    cutSpectrumSum B r f₀ hbase φ R = T

include hU hB hdual in
/-- One functional decides the spectrum across a cut. -/
theorem hasCutSum_iff {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F}
    (hM : M.HasGenus 0) {o : Orientation M} {base : F → D} (hbase : ∀ f, M.face (base f) = f)
    {φ : space ℂ C M o base →ₗ[ℂ] ℂ} (h0 : φ ≠ 0)
    (hφ : ∀ (p : V) (X : C),
      φ ∘ₗ loops ℂ M o base (loopAt p X) = PivotalCategoryB.scalarDim ℂ X • φ)
    {f₀ : ℝ → ℝ} (hf₀ : f₀ 0 = 0) (T : ℝ) (R : Set F) :
    HasCutSum B r f₀ T M R ↔ cutSpectrumSum B r f₀ hbase φ R = T :=
  ⟨fun h => h o base hbase φ h0 hφ, fun h _ _ hbase' _ h0' hφ' =>
    (cutSpectrumSum_eq hU hB hdual hM hbase' hbase h0' h0 hφ' hφ hf₀ R).trans h⟩

include hU hB hr hreal hdual in
/-- **The spectrum of a functional that removes loops across a cut of the sphere with `n` edges
between the two sides**: for each word of `n` labels with a morphism from the unit, the product
of the dimensions divided by the power `n - 1` of the dimension of the category, as often as the
dimension of the space of these morphisms. -/
theorem cutSpectrumSum_eq_sum [Fintype (SimpleClass C)] {D V E F : Type} [Finite D]
    {M : CombinatorialMapB D V E F} {R : Set F} {n : ℕ} (hc : M.IsFaceCut R n)
    {o : Orientation M} {base : F → D} (hbase : ∀ f, M.face (base f) = f)
    {φ : space ℂ C M o base →ₗ[ℂ] ℂ} (h0 : φ ≠ 0)
    (hφ : ∀ (p : V) (X : C),
      φ ∘ₗ loops ℂ M o base (loopAt p X) = PivotalCategoryB.scalarDim ℂ X • φ)
    {f₀ : ℝ → ℝ} (hf₀ : f₀ 0 = 0) :
    cutSpectrumSum B r f₀ hbase φ R =
      ∑ q : Fin n → SimpleClass C,
        (Module.finrank ℂ (𝟙_ C ⟶ listObj (fun j => (q j).out) (List.finRange n)) : ℝ) *
          f₀ ((∏ j, (PivotalCategoryB.scalarDim ℂ (q j).out).re) /
            (∑ a : SimpleClass C, (PivotalCategoryB.scalarDim ℂ a.out).re ^ 2) ^ (n - 1)) := by
  generalize hT : (∑ q : Fin n → SimpleClass C,
        (Module.finrank ℂ (𝟙_ C ⟶ listObj (fun j => (q j).out) (List.finRange n)) : ℝ) *
          f₀ ((∏ j, (PivotalCategoryB.scalarDim ℂ (q j).out).re) /
            (∑ a : SimpleClass C, (PivotalCategoryB.scalarDim ℂ a.out).re ^ 2) ^ (n - 1))) = T
  have key : HasCutSum B r f₀ T M R := by
    refine IsFaceCut.induction (n := n)
      (P := fun {D V E F} _ M R => HasCutSum B r f₀ T M R) ?_ ?_ ?_ hc
    · intro D V E F D' V' E' F' _ _ M M' ι d R R' h hR hR' hcM hcM'
      obtain ⟨⟨o⟩, -⟩ := nonempty_orientation_and_firstSides M
      obtain ⟨-, ⟨⟨b', hb'⟩⟩⟩ := nonempty_orientation_and_firstSides M'
      have hc := eraseCompatible_split_merged h hb' o
      have hbaseM := hc.face_base
      obtain ⟨h, ho, hd, hd', hbase', hbase⟩ := hc
      obtain ⟨φ', h0', hφ'⟩ := exists_ne_zero_forall_comp_loops (C := C)
        (o := restrictOrientation h o) hcM'.hasGenus hbase'
      let T' := eraseEdgeNet ℂ C h ho hd hd' hbase hbase'
      have h0 : φ' ∘ₗ T' ≠ 0 := fun e => h0' (LinearMap.ext fun y => by
        obtain ⟨x, rfl⟩ := (bijective_eraseEdgeNet ℂ C h ho hd hd' hbase hbase').2 y
        exact LinearMap.congr_fun e x)
      have hφ : ∀ (p : V) (X : C), (φ' ∘ₗ T') ∘ₗ loops ℂ M o _ (loopAt p X) =
          PivotalCategoryB.scalarDim ℂ X • (φ' ∘ₗ T') := fun p X => by
        obtain ⟨p', rfl⟩ := h.vertEquiv.surjective p
        rw [LinearMap.comp_assoc, eraseEdgeNet_comp_loops_loopAt, ← LinearMap.comp_assoc, hφ',
          LinearMap.smul_comp]
      rw [hasCutSum_iff hU hB hdual hcM.hasGenus hbaseM h0 hφ hf₀,
        hasCutSum_iff hU hB hdual hcM'.hasGenus hbase' h0' hφ' hf₀,
        cutSpectrumSum_eraseEdgeNet hB h ho hd hd' hbase hbase' hU hr hreal hbaseM hR hR' φ' hf₀]
    · intro D V E F D' V' E' F' _ _ M M' ι d R R' h hR hR' hcM hcM'
      obtain ⟨⟨o'⟩, ⟨⟨base', hbase'⟩⟩⟩ := nonempty_orientation_and_firstSides M'
      have ho := liftOrientation_apply h o'
      have hbase := liftBase_face h hbase'
      have hbaseM := face_liftBase h hbase'
      obtain ⟨φ', h0', hφ'⟩ := exists_ne_zero_forall_comp_loops (C := C) (o := o')
        hcM'.hasGenus hbase'
      let T' := eraseVertexNetOfCompatible (C := C) ℂ h ho hbase hbase'
      have h0 : φ' ∘ₗ T' ≠ 0 := fun e => h0' (LinearMap.ext fun y => by
        obtain ⟨x, rfl⟩ := eraseVertexNetOfCompatible_surjective ℂ h ho hbase hbase' y
        exact LinearMap.congr_fun e x)
      have hφ : ∀ (p : V) (X : C),
          (φ' ∘ₗ T') ∘ₗ loops ℂ M (liftOrientation h o') _ (loopAt p X) =
            PivotalCategoryB.scalarDim ℂ X • (φ' ∘ₗ T') := fun p X => by
        by_cases hp : p = M.vert d
        · subst hp
          rw [LinearMap.comp_assoc, eraseVertexNetOfCompatible_comp_loops_loopAt_vert ℂ h ho
            hbase hbase' IsFusion.unit_end, LinearMap.comp_smul]
        · obtain ⟨p', rfl⟩ : p ∈ Set.range h.vertMap := by rw [h.range_vertMap]; exact hp
          rw [LinearMap.comp_assoc, eraseVertexNetOfCompatible_comp_loops_loopAt_vertMap,
            ← LinearMap.comp_assoc, hφ', LinearMap.smul_comp]
      rw [hasCutSum_iff hU hB hdual hcM.hasGenus hbaseM h0 hφ hf₀,
        hasCutSum_iff hU hB hdual hcM'.hasGenus hbase' h0' hφ' hf₀,
        cutSpectrumSum_eraseVertexNetOfCompatible hU hB hr hreal h ho hbase hbase' hbaseM hR hR'
          φ' hf₀]
    · intro D V E F _ M f g hfg hall _ hv hE _ hcM o base hbase φ h0 hφ
      classical
      have : Finite F := Finite.of_surjective _ M.face_surjective
      let _ := Fintype.ofFinite F
      rw [cutSpectrumSum_def, schmidtSum_sideAmplitude_cycle B hB hbase φ r hreal hr hU hv hfg
        hall h0 hφ hE (by have := hcM.two_le; omega) hf₀]
      exact hT
  exact key o base hbase φ h0 hφ

end StringNet
