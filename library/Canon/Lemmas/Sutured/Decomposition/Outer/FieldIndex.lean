/-
The index of opposite points of vector fields, in positive coordinates.
-/
import Canon.Lemmas.Sutured.Decomposition.Outer.Coordinates

/-!
# The index of the opposite points of vector fields

For a function `ψ`, a field `ν` and a covector field `ℓ` with `ℓ ν` and `ℓ w` positive, a
modification `u` of `w` has on a level an index of points opposite to `ν`, read in positive
coordinates.  Near a closed set it does not depend on the coordinates and is unchanged by motions
of the data.

## Main definitions

* `Sutured.Outer.fieldIndex`: the index, read in coordinates.
* `Sutured.Outer.IsFieldData`: positive data.

## Main results

* `Sutured.Outer.exists_nhd_fieldIndex_change`: change of coordinates.
* `Sutured.Outer.exists_nhd_fieldIndex_move`: motion of the data.
* `Sutured.Outer.exists_nhd_fieldIndex_shrink`: shrinking the domain.
-/

open Module Set Filter Bundle AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace Sutured.Outer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]

/-- The index of the points of the level `ψ = 0` in `W` at which `u` is opposite to `ν`, read in
the coordinates `L`. -/
def fieldIndex (hE : finrank ℝ E = 3) (o : Manifold.Orientation I M)
    (L : ∀ q : M, TangentSpace I q →L[ℝ] Fin 3 → ℝ) (W : Set M) (ψ : M → ℝ)
    (ν : ∀ q : M, TangentSpace I q) (ℓ : ∀ q : M, TangentSpace I q →L[ℝ] ℝ)
    (u : ∀ q : M, TangentSpace I q) : ℤ :=
  oppositeIndex hE o W ψ (readField L ν) (readField L u) (readCovector L ℓ)

/-- Continuous data on the open set `V` with `ℓ ν` and `ℓ w` positive. -/
def IsFieldData (V : Set M) (w : ∀ q : M, TangentSpace I q) (ψ : M → ℝ)
    (ν : ∀ q : M, TangentSpace I q) (ℓ : ∀ q : M, TangentSpace I q →L[ℝ] ℝ) : Prop :=
  IsOpen V ∧ ContinuousOn ψ V ∧ ContinuousOn (fun q => (⟨q, ν q⟩ : TangentBundle I M)) V ∧
    ContinuousOn (fun p : TangentBundle I M => ℓ p.1 p.2) (TotalSpace.proj ⁻¹' V) ∧
    ∀ q ∈ V, 0 < ℓ q (ν q) ∧ 0 < ℓ q (w q)

variable {hE : finrank ℝ E = 3} {o : Manifold.Orientation I M} {C V W : Set M}
  {L L' : ∀ q : M, TangentSpace I q →L[ℝ] Fin 3 → ℝ} {w : ∀ q : M, TangentSpace I q}
  {ψ : M → ℝ} {ν : ∀ q : M, TangentSpace I q} {ℓ : ∀ q : M, TangentSpace I q →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Data restrict to open subsets. -/
theorem IsFieldData.mono (h : IsFieldData V w ψ ν ℓ) {V' : Set M} (hV' : IsOpen V')
    (hsub : V' ⊆ V) : IsFieldData V' w ψ ν ℓ :=
  ⟨hV', h.2.1.mono hsub, h.2.2.1.mono hsub, h.2.2.2.1.mono (preimage_mono hsub),
    fun q hq => h.2.2.2.2 q (hsub hq)⟩

omit [T2Space M] in
/-- Read in positive coordinates, data are positive. -/
theorem IsFieldData.isPositiveData (h : IsFieldData V w ψ ν ℓ)
    (hL : Manifold.IsPositiveCoordinates hE o V L) :
    IsPositiveData V (readField L w) ψ (readField L ν) (readCovector L ℓ) :=
  ⟨h.1, h.2.1, continuousOn_readField hL h.2.2.1, continuousOn_readCovector hL h.2.2.2.1,
    fun q hq => by
      rw [readField, readField, readCovector_apply hL hq, readCovector_apply hL hq]
      exact h.2.2.2.2 q hq⟩

variable [LocallyCompactSpace M]

/-- **Change of coordinates.**  If the level meets `C` in the closure of `W` only in `p`, the
index near `C` does not depend on the coordinates. -/
theorem exists_nhd_fieldIndex_change (hC : IsClosed C) (h : IsFieldData V w ψ ν ℓ)
    (hL : Manifold.IsPositiveCoordinates hE o V L) (hL' : Manifold.IsPositiveCoordinates hE o V L')
    (hW : IsOpen W) (hcl : IsCompact (closure W)) (hclV : closure W ⊆ V)
    (hclI : ∀ q ∈ closure W, I.IsInteriorPoint q) {p : M} (hp : p ∈ W)
    (hlevel : ∀ q ∈ C, q ∈ closure W → ψ q = 0 → q = p) :
    ∃ G₀ : Set M, IsOpen G₀ ∧ C ⊆ G₀ ∧ ∀ u, IsFieldModification G₀ w u →
      fieldIndex hE o L' W ψ ν ℓ u = fieldIndex hE o L W ψ ν ℓ u := by
  have hA : ∀ q ∈ V, ∀ v, readCovector L L' q (L q v) = L' q v := fun q hq v =>
    readCovector_apply hL hq v
  have hsurj : ∀ q ∈ V, ∀ v, ∃ z, L q z = v := fun q hq v => by
    obtain ⟨P, -, hP⟩ := hL.2.2 q hq
    exact ⟨P v, hP v⟩
  obtain ⟨G₀, hG₀, hCG, hu⟩ := exists_nhd_oppositeIndex_eq_linear (I := I) hE o hC
    (h.isPositiveData hL) hW hcl hclV hclI hp hlevel (readCovector L L')
    (continuousOn_readCovector hL hL'.2.1) (fun q hq => det_readCovector_pos hL hL' hq)
    (w' := readField L' w) (ν' := readField L' ν) (ℓ' := readCovector L' ℓ)
    (fun q hq => (hA q hq _).symm) (fun q hq => (hA q hq _).symm) fun q hq v => by
      obtain ⟨z, rfl⟩ := hsurj q hq v
      rw [hA q hq, readCovector_apply hL' hq, readCovector_apply hL hq]
  refine ⟨G₀, hG₀, hCG, fun u hmod => ?_⟩
  have h1 := (hu _ (hmod.isModificationOn hL)).2
  have hWV : W ⊆ V := subset_closure.trans hclV
  refine Eq.trans ?_ h1
  have e : EqOn (readField L' u) (fun q => readCovector L L' q (readField L u q)) W :=
    fun q hq => (hA q (hWV hq) _).symm
  have hdom : oppositeDomain W (readField L' u) (readCovector L' ℓ) =
      oppositeDomain W (fun q => readCovector L L' q (readField L u q)) (readCovector L' ℓ) := by
    ext q
    simp only [oppositeDomain, mem_inter_iff, mem_ofPred_eq]
    exact and_congr_right fun hq => by rw [e hq]
  rw [fieldIndex, oppositeIndex, oppositeIndex, hdom]
  exact zeroIndexOn_congr hE o fun q hq => by simp only [oppositeMap, e hq.1]

/-- **Motion of the data.**  Let the level move arbitrarily and `ν` and `ℓ` along segments, with
`ℓ ν` and `ℓ w` positive.  If the points of `C` on the moving level in the closure of `W` stay in
`W`, the ends have the same index near `C`. -/
theorem exists_nhd_fieldIndex_move (hC : IsClosed C) (hL : Manifold.IsPositiveCoordinates hE o V L)
    {Ψ : ℝ × M → ℝ} (hΨ : ContinuousOn Ψ (univ ×ˢ V))
    {ν₀ ν₁ : ∀ q : M, TangentSpace I q} {ℓ₀ ℓ₁ : ∀ q : M, TangentSpace I q →L[ℝ] ℝ}
    (hν₀ : ContinuousOn (fun q => (⟨q, ν₀ q⟩ : TangentBundle I M)) V)
    (hν₁ : ContinuousOn (fun q => (⟨q, ν₁ q⟩ : TangentBundle I M)) V)
    (hℓ₀ : ContinuousOn (fun p : TangentBundle I M => ℓ₀ p.1 p.2) (TotalSpace.proj ⁻¹' V))
    (hℓ₁ : ContinuousOn (fun p : TangentBundle I M => ℓ₁ p.1 p.2) (TotalSpace.proj ⁻¹' V))
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ W,
      0 < ((1 - s) • ℓ₀ q + s • ℓ₁ q) ((1 - s) • ν₀ q + s • ν₁ q) ∧
        0 < ((1 - s) • ℓ₀ q + s • ℓ₁ q) (w q))
    (hW : IsOpen W) (hcl : IsCompact (closure W)) (hclV : closure W ⊆ V)
    (hclI : ∀ q ∈ closure W, I.IsInteriorPoint q)
    (hlevel : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ C, q ∈ closure W → Ψ (s, q) = 0 → q ∈ W) :
    ∃ G₀ : Set M, IsOpen G₀ ∧ C ⊆ G₀ ∧ ∀ u, IsFieldModification G₀ w u →
      fieldIndex hE o L W (fun q => Ψ (0, q)) ν₀ ℓ₀ u =
        fieldIndex hE o L W (fun q => Ψ (1, q)) ν₁ ℓ₁ u := by
  have hWV : W ⊆ V := subset_closure.trans hclV
  have hm : ∀ {Y : Type} [TopologicalSpace Y] {F : M → Y}, ContinuousOn F V →
      ContinuousOn (fun p : ℝ × M => F p.2) (univ ×ˢ V) := fun hF =>
    hF.comp continuousOn_snd fun p hp => hp.2
  obtain ⟨G₀, hG₀, hCG, hu⟩ := exists_nhd_oppositeIndex_eq (I := I) (w := readField L w) (W := W)
    (V := V) hE o hC (Ψ := Ψ)
    (N := fun p => (1 - p.1) • readField L ν₀ p.2 + p.1 • readField L ν₁ p.2)
    (L := fun p => (1 - p.1) • readCovector L ℓ₀ p.2 + p.1 • readCovector L ℓ₁ p.2) hΨ
    (((continuousOn_const.sub continuousOn_fst).smul (hm (continuousOn_readField hL hν₀))).add
      (continuousOn_fst.smul (hm (continuousOn_readField hL hν₁))))
    (((continuousOn_const.sub continuousOn_fst).smul (hm (continuousOn_readCovector hL hℓ₀))).add
      (continuousOn_fst.smul (hm (continuousOn_readCovector hL hℓ₁))))
    (fun s hs q hq => by
      have h := hpos s hs q hq
      have hr : ∀ z, ((1 - s) • readCovector L ℓ₀ q + s • readCovector L ℓ₁ q) (L q z) =
          ((1 - s) • ℓ₀ q + s • ℓ₁ q) z := fun z => by
        show (1 - s) * readCovector L ℓ₀ q (L q z) + s * readCovector L ℓ₁ q (L q z) = _
        rw [readCovector_apply hL (hWV hq), readCovector_apply hL (hWV hq)]
        rfl
      refine ⟨?_, by rw [readField, hr]; exact h.2⟩
      simp only [readField, ← map_smul, ← map_add, hr]
      exact h.1)
    hW hcl hclV hclI hlevel
  refine ⟨G₀, hG₀, hCG, fun u hmod => ?_⟩
  simpa [fieldIndex] using hu _ (hmod.isModificationOn hL)

/-- **Shrinking.**  If the points of `C` on the level in the closure of `W` lie in `W'`, the
index near `C` on `W` is that on `W'`. -/
theorem exists_nhd_fieldIndex_shrink (hC : IsClosed C) (h : IsFieldData V w ψ ν ℓ)
    (hL : Manifold.IsPositiveCoordinates hE o V L)
    (hW : IsOpen W) (hcl : IsCompact (closure W)) (hclV : closure W ⊆ V)
    (hclI : ∀ q ∈ closure W, I.IsInteriorPoint q) {W' : Set M} (hW' : IsOpen W')
    (hlevel : ∀ q ∈ C, q ∈ closure W → ψ q = 0 → q ∈ W') (hsub : W' ⊆ W) :
    ∃ G₀ : Set M, IsOpen G₀ ∧ C ⊆ G₀ ∧ ∀ u, IsFieldModification G₀ w u →
      fieldIndex hE o L W ψ ν ℓ u = fieldIndex hE o L W' ψ ν ℓ u := by
  obtain ⟨G₀, hG₀, hCG, hu⟩ := exists_nhd_oppositeIndex_eq_subset (I := I) hE o hC
    (h.isPositiveData hL) hW hcl hclV hclI hW' hlevel hsub
  exact ⟨G₀, hG₀, hCG, fun u hmod => hu _ (hmod.isModificationOn hL)⟩

end Sutured.Outer
