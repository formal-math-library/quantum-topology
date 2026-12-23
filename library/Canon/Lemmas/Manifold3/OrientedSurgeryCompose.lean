/-
Composition of oriented surgeries: a surgery along the new cores is a surgery along the old link.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryDual

/-!
# Composition of surgeries

A surgery along a tube `T` of a link `L` in a 3-manifold `Y` is described by gluing data in the
new manifold `M`: an open embedding `e` of the complement of `L` and maps `h i` of `ℝ × ℂ` which
parametrize the new solid tori, glued by integral matrices of determinant one.  The cores of the
new solid tori form a link `K` in `M` with tube `h`.  A second surgery, along this tube, removes
the new solid tori again and glues others in, so its result is a surgery along the tube `T` of the
first link: the complement of `K` in `M` is the complement of `L` in `Y`, and the matrices of
the two gluings are multiplied.  This file builds the composed data for the bare maps, with no
reference to a definition of surgery.

## Main results

* `Manifold3.SurgeryData.exists_compose`: the composed data.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold3.SurgeryData

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {p q : Fin n → ℤ}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {e : L.complement → M} {h : Fin n → ℝ × ℂ → M} {r s : Fin n → ℤ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]

/-- **Composition of surgeries: the data.**  Let `e`, `h`, `r`, `s` be the data of a surgery with
coefficients `p i / q i` along the tube `T` of a link `L` in `Y`, in a 3-manifold `M`, let `K` be
the link of the cores of the new solid tori and `T'` its tube formed by the maps `h i`.  If
`e'`, `h'`, `r'`, `s'` are the data of a surgery with coefficients `a i / b i` along `T'`, in a
manifold `P`, then `P` carries the data of a surgery along the tube `T` of the first link: the
embedding is `e'` after `e`, the solid tori are those of the second surgery, and the matrices of
the two gluings are multiplied, so that the coefficients are
`(p i a i + r i b i) / (q i a i + s i b i)`. -/
theorem exists_compose [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ M] [IsManifold I' ∞ P]
    {oY : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓡 3) M}
    {oP : Manifold.Orientation I' P}
    (he : Topology.IsOpenEmbedding e) (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (heo : ∃ oU : Manifold.Orientation (𝓡 3) L.complement,
      oU.Preserves oY Subtype.val ∧ oU.Preserves oM e)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    {K : Knot.Link (𝓡 3) M n} (hr : range e = (K.complement : Set M)) {T' : Knot.Tube K}
    (hT' : ∀ i x, T' i x = h i x) {a b r' s' : Fin n → ℤ} {e' : K.complement → P}
    {h' : Fin n → ℝ × ℂ → P} (he' : Topology.IsOpenEmbedding e')
    (hes' : ContMDiff (𝓡 3) I' ∞ e')
    (heo' : ∃ oU' : Manifold.Orientation (𝓡 3) K.complement,
      oU'.Preserves oM Subtype.val ∧ oU'.Preserves oP e')
    (hcov' : (range e' ∪ ⋃ i, range (h' i)) = univ)
    (hglue' : ∀ (i : Fin n) (m : K.complement) (t u θ : ℝ),
      (m : M) = T' i ((b i : ℝ) * θ + (s' i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((a i : ℝ) * θ + (r' i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e' m = h' i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    ∃ e'' : L.complement → P, Topology.IsOpenEmbedding e'' ∧ ContMDiff (𝓡 3) I' ∞ e'' ∧
      (∃ oU : Manifold.Orientation (𝓡 3) L.complement,
        oU.Preserves oY Subtype.val ∧ oU.Preserves oP e'') ∧
      (range e'' ∪ ⋃ i, range (h' i)) = univ ∧
      ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
        (y : Y) = T i (((q i * a i + s i * b i : ℤ) : ℝ) * θ +
            ((q i * r' i + s i * s' i : ℤ) : ℝ) * t,
          Complex.exp ((u : ℂ) + ((((p i * a i + r i * b i : ℤ) : ℝ) * θ +
            ((p i * r' i + r i * s' i : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
        e'' y = h' i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  obtain ⟨oU, hU, hUe⟩ := heo
  obtain ⟨oU', hU', hUe'⟩ := heo'
  have hΦs := contMDiff_complementHomeomorph he.isEmbedding hr hes
  refine ⟨e' ∘ complementHomeomorph he.isEmbedding hr,
    he'.comp (complementHomeomorph he.isEmbedding hr).isOpenEmbedding, hes'.comp hΦs,
    ⟨oU, hU, fun y => ?_⟩, ?_, fun i y t u θ hy => ?_⟩
  · have hΦ : oU.PreservesAt oU' (complementHomeomorph he.isEmbedding hr) y := by
      rw [Manifold.Orientation.eq_restrictOpens_of_preserves hU']
      obtain ⟨A, hA, hAo⟩ := hUe y
      have hd := mfderiv_complementHomeomorph he.isEmbedding hr hes y
      exact ⟨A, fun v => (hA v).trans (congrArg (fun D => D v) hd.symm), hAo⟩
    exact Manifold.Orientation.PreservesAt.comp (hUe' _) hΦ
      ((hes' _).mdifferentiableAt (by simp)) ((hΦs y).mdifferentiableAt (by simp))
  · rw [(complementHomeomorph he.isEmbedding hr).surjective.range_comp]
    exact hcov'
  · refine hglue' i (complementHomeomorph he.isEmbedding hr y) t u θ ?_
    rw [coe_complementHomeomorph, hT']
    refine hglue i y _ u _ ?_
    rw [hy]
    have h1 : ((q i * a i + s i * b i : ℤ) : ℝ) * θ + ((q i * r' i + s i * s' i : ℤ) : ℝ) * t =
        (q i : ℝ) * ((a i : ℝ) * θ + (r' i : ℝ) * t) +
          (s i : ℝ) * ((b i : ℝ) * θ + (s' i : ℝ) * t) := by
      push_cast
      ring
    have h2 : ((p i * a i + r i * b i : ℤ) : ℝ) * θ + ((p i * r' i + r i * s' i : ℤ) : ℝ) * t =
        (p i : ℝ) * ((a i : ℝ) * θ + (r' i : ℝ) * t) +
          (r i : ℝ) * ((b i : ℝ) * θ + (s' i : ℝ) * t) := by
      push_cast
      ring
    rw [h1, h2]

end Manifold3.SurgeryData
