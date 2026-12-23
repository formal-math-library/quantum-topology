/-
Fields and covectors of a three-manifold read in positive coordinates.
-/
import Canon.Lemmas.Manifold.PositiveCoordinates
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.SingularHomology.OppositeModification

/-!
# Fields read in positive coordinates

A vector field `v` and a covector field `A` read in positive coordinates `L` are the maps
`q ↦ L q (v q)` and `q ↦ A q ∘ (L q)⁻¹`, continuous when `v` and `A` are, and a change of
coordinates has positive determinant.  A field without zeros which agrees with another one
outside a set gives a modification of its reading.

## Main definitions

* `Sutured.Outer.readField`, `Sutured.Outer.readCovector`: the readings.
* `Sutured.Outer.IsFieldModification`: a field without zeros which agrees with another outside a
  set.
-/

open Module Set Filter Bundle
open scoped Manifold Topology

noncomputable section

namespace Sutured.Outer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The vector field `v` read in the coordinates `L`. -/
def readField (L : ∀ q : M, TangentSpace I q →L[ℝ] Fin 3 → ℝ) (v : ∀ q : M, TangentSpace I q)
    (q : M) : Fin 3 → ℝ :=
  L q (v q)

/-- The covector field `A` read in the coordinates `L`. -/
def readCovector {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ∀ q : M, TangentSpace I q →L[ℝ] Fin 3 → ℝ) (A : ∀ q : M, TangentSpace I q →L[ℝ] F)
    (q : M) : (Fin 3 → ℝ) →L[ℝ] F :=
  (A q).comp (L q).inverse

variable {hE : finrank ℝ E = 3} {o : Manifold.Orientation I M} {W : Set M}
  {L L' : ∀ q : M, TangentSpace I q →L[ℝ] Fin 3 → ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- The reading of a continuous field is continuous. -/
theorem continuousOn_readField (hL : Manifold.IsPositiveCoordinates hE o W L)
    {v : ∀ q : M, TangentSpace I q}
    (hv : ContinuousOn (fun q => (⟨q, v q⟩ : TangentBundle I M)) W) :
    ContinuousOn (readField L v) W :=
  Manifold.continuousOn_apply_field hL.2.1 subset_rfl hv

/-- The reading of a continuous covector field is continuous. -/
theorem continuousOn_readCovector (hL : Manifold.IsPositiveCoordinates hE o W L)
    {A : ∀ q : M, TangentSpace I q →L[ℝ] F}
    (hA : ContinuousOn (fun p : TangentBundle I M => A p.1 p.2) (TotalSpace.proj ⁻¹' W)) :
    ContinuousOn (readCovector L A) W :=
  hL.continuousOn_read hA

omit [FiniteDimensional ℝ E] in
/-- A covector read in coordinates takes the same values on the vectors read in them. -/
theorem readCovector_apply (hL : Manifold.IsPositiveCoordinates hE o W L)
    {A : ∀ q : M, TangentSpace I q →L[ℝ] F} {q : M} (hq : q ∈ W) (v : TangentSpace I q) :
    readCovector L A q (L q v) = A q v :=
  congrArg (A q) ((hL.2.2 q hq).isInvertible.inverse_apply_eq.2 rfl)

omit [FiniteDimensional ℝ E] in
/-- Positive coordinates send only zero to zero. -/
theorem readField_eq_zero_iff (hL : Manifold.IsPositiveCoordinates hE o W L)
    {v : ∀ q : M, TangentSpace I q} {q : M} (hq : q ∈ W) : readField L v q = 0 ↔ v q = 0 := by
  obtain ⟨φ, hφ⟩ := (hL.2.2 q hq).isInvertible
  show L q (v q) = 0 ↔ _
  rw [← hφ]
  exact φ.map_eq_zero_iff

omit [FiniteDimensional ℝ E] in
/-- A change of positive coordinates has positive determinant. -/
theorem det_readCovector_pos (hL : Manifold.IsPositiveCoordinates hE o W L)
    (hL' : Manifold.IsPositiveCoordinates hE o W L') {q : M} (hq : q ∈ W) :
    0 < (readCovector L L' q).det :=
  (hL.2.2 q hq).det_comp_inverse_pos (hL'.2.2 q hq)

/-- The field `u` is continuous without zeros and agrees with `w` outside `G`. -/
def IsFieldModification (G : Set M) (w u : ∀ q : M, TangentSpace I q) : Prop :=
  Continuous (fun q => (⟨q, u q⟩ : TangentBundle I M)) ∧ (∀ q, u q ≠ 0) ∧ ∀ q ∉ G, u q = w q

omit [FiniteDimensional ℝ E] in
/-- A modification in a set is one in any larger set. -/
theorem IsFieldModification.mono {G G' : Set M} {w u : ∀ q : M, TangentSpace I q}
    (h : IsFieldModification G w u) (hG : G ⊆ G') : IsFieldModification G' w u :=
  ⟨h.1, h.2.1, fun q hq => h.2.2 q fun h' => hq (hG h')⟩

omit [FiniteDimensional ℝ E] in
/-- A modification of a field gives one of its reading. -/
theorem IsFieldModification.isModificationOn (hL : Manifold.IsPositiveCoordinates hE o W L)
    {G : Set M} {w u : ∀ q : M, TangentSpace I q} (h : IsFieldModification G w u) :
    AlgebraicTopology.IsModificationOn W G (readField L w) (readField L u) :=
  ⟨continuousOn_readField hL h.1.continuousOn,
    fun q hq => (readField_eq_zero_iff hL hq).not.2 (h.2.1 q),
    fun q _ hq => congrArg (L q) (h.2.2 q hq)⟩

end Sutured.Outer
