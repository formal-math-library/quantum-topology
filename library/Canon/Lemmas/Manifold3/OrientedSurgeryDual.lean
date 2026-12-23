/-
The dual of an oriented surgery: surgery along the new cores gives the old manifold back.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Knot.TubePreserves

/-!
# The dual surgery

A surgery along a tube `T` of a link `L` in a 3-manifold `Y` is described by gluing data in the
new manifold `M`: an open embedding `e` of the complement of `L` and maps `h i` of `ℝ × ℂ` which
parametrize the new solid tori, with `h i (t, exp (u + θ i))` the image under `e` of
`T i (q i θ + s i t, exp (u + (p i θ + r i t) i))`, where `s i p i - q i r i = 1`.

The cores of the new solid tori form a link `K` in `M` with tube `h`, and the roles of the two
manifolds can be exchanged: the inverse of `e` embeds the complement of `K` into `Y`, the old
solid tori `T i` fill the rest of `Y`, and the gluing rule holds with the inverse matrix.  So `Y`
is the result of the surgery on `K` along `h` with coefficients `s i / -q i`.  This file builds
these dual data for the bare maps, with no reference to a definition of surgery.

## Main results

* `Manifold3.SurgeryData.range_eq_complement`: the image of `e` is the complement of the new
  cores.
* `Manifold3.SurgeryData.dualMap`: the inverse of `e` on the complement of the new cores.
* `Manifold3.SurgeryData.dualMap_glue`: the gluing rule of the dual surgery.
* `Manifold3.SurgeryData.exists_dual`: the dual data.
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

/-- The image of the complement of the link in the new manifold is the complement of the cores
of the new solid tori: the complement of any link `K` whose components are the curves
`t ↦ h i (t, 0)`. -/
theorem range_eq_complement (he : Topology.IsInducing e) (hh : ∀ i, Continuous (h i))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    {K : Knot.Link (𝓡 3) M n} (hK : ∀ i t, K i t = h i (t, 0)) :
    range e = (K.complement : Set M) := by
  ext m
  change m ∈ range e ↔ m ∈ K.complement
  rw [Knot.Link.mem_complement]
  constructor
  · rintro hm i t rfl
    rw [hK] at hm
    exact core_notMem_range he hh hglue i t hm
  · intro hm
    have hm' : m ∈ range e ∪ ⋃ i, range (h i) := hcov ▸ mem_univ m
    rcases hm' with hm' | hm'
    · exact hm'
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hm'
      by_cases hw : w = 0
      · subst hw
        exact absurd (hK i t) (hm i t)
      · exact apply_mem_range hglue i t hw

/-- The homeomorphism from the complement of the link `L` onto the complement of a link `K` of
the new manifold whose complement is the image of `e`: the map `e` with restricted target. -/
def complementHomeomorph (he : Topology.IsEmbedding e) {K : Knot.Link (𝓡 3) M n}
    (hr : range e = (K.complement : Set M)) : L.complement ≃ₜ K.complement :=
  he.toHomeomorph.trans (Homeomorph.setCongr hr)

/-- The point of the new manifold underlying a value of the homeomorphism of complements. -/
theorem coe_complementHomeomorph (he : Topology.IsEmbedding e) {K : Knot.Link (𝓡 3) M n}
    (hr : range e = (K.complement : Set M)) (y : L.complement) :
    ((complementHomeomorph he hr y : K.complement) : M) = e y := rfl

/-- The inverse of `e`, as a map of the complement of the dual link `K` into the old manifold:
the embedding of the complement for the dual surgery. -/
def dualMap (he : Topology.IsEmbedding e) {K : Knot.Link (𝓡 3) M n}
    (hr : range e = (K.complement : Set M)) (m : K.complement) : Y :=
  ((complementHomeomorph he hr).symm m : L.complement)

/-- The dual map undoes `e`. -/
theorem dualMap_apply (he : Topology.IsEmbedding e) {K : Knot.Link (𝓡 3) M n}
    (hr : range e = (K.complement : Set M)) (y : L.complement) :
    dualMap he hr (complementHomeomorph he hr y) = y := by
  unfold dualMap
  rw [Homeomorph.symm_apply_apply]

/-- The dual map undoes `e`: a point of the complement of the dual link which is the image of
`y` goes to `y`. -/
theorem dualMap_eq (he : Topology.IsEmbedding e) {K : Knot.Link (𝓡 3) M n}
    (hr : range e = (K.complement : Set M)) {m : K.complement} {y : L.complement}
    (hm : (m : M) = e y) : dualMap he hr m = y := by
  have h1 : m = complementHomeomorph he hr y := Subtype.ext hm
  rw [h1, dualMap_apply]

/-- The dual map is an open embedding. -/
theorem isOpenEmbedding_dualMap (he : Topology.IsEmbedding e) {K : Knot.Link (𝓡 3) M n}
    (hr : range e = (K.complement : Set M)) : Topology.IsOpenEmbedding (dualMap he hr) :=
  L.complement.isOpen.isOpenEmbedding_subtypeVal.comp
    (complementHomeomorph he hr).symm.isOpenEmbedding

/-- The image of the dual map and the solid tori of the old tube cover the old manifold. -/
theorem range_dualMap_union (he : Topology.IsEmbedding e) {K : Knot.Link (𝓡 3) M n}
    (hr : range e = (K.complement : Set M)) :
    (range (dualMap he hr) ∪ ⋃ i, range (T i)) = univ := by
  ext y
  simp only [mem_union, mem_range, mem_iUnion, mem_univ, iff_true]
  by_cases hy : y ∈ L.complement
  · exact Or.inl ⟨complementHomeomorph he hr ⟨y, hy⟩, dualMap_apply he hr ⟨y, hy⟩⟩
  · right
    rw [Knot.Link.mem_complement] at hy
    push Not at hy
    obtain ⟨i, t, ht⟩ := hy
    exact ⟨i, (t, 0), by rw [T.core]; exact ht⟩

/-- **The gluing rule of the dual surgery.**  If the `i`-th new solid torus `h i` is glued by
the matrix with entries `p i`, `q i`, `r i`, `s i` of determinant one, then the old solid torus
`T i` is glued to the complement of the new cores, along the tube `T'` formed by the maps `h i`,
by the inverse matrix, with entries `s i`, `-q i`, `-r i`, `p i`: the dual surgery has
coefficient `s i / -q i`. -/
theorem dualMap_glue (he : Topology.IsEmbedding e) {K : Knot.Link (𝓡 3) M n}
    (hr : range e = (K.complement : Set M)) {T' : Knot.Tube K} (hT' : ∀ i x, T' i x = h i x)
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (i : Fin n) (m : K.complement) (t u θ : ℝ)
    (hm : (m : M) = T' i (((-q) i : ℝ) * θ + (p i : ℝ) * t,
      Complex.exp ((u : ℂ) + (((s i : ℝ) * θ + ((-r) i : ℝ) * t : ℝ) : ℂ) * Complex.I))) :
    dualMap he hr m = T i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  rw [hT', apply_exp hglue i] at hm
  rw [dualMap_eq he hr hm, coe_gluePoint]
  have hd : (s i : ℝ) * (p i : ℝ) - (q i : ℝ) * (r i : ℝ) = 1 := by exact_mod_cast hdet i
  have h1 : (q i : ℝ) * ((s i : ℝ) * θ + ((-r) i : ℝ) * t) +
      (s i : ℝ) * (((-q) i : ℝ) * θ + (p i : ℝ) * t) = t := by
    simp only [Pi.neg_apply, Int.cast_neg]
    linear_combination t * hd
  have h2 : (p i : ℝ) * ((s i : ℝ) * θ + ((-r) i : ℝ) * t) +
      (r i : ℝ) * (((-q) i : ℝ) * θ + (p i : ℝ) * t) = θ := by
    simp only [Pi.neg_apply, Int.cast_neg]
    linear_combination θ * hd
  rw [h1, h2]

/-- The homeomorphism of complements is smooth when `e` is. -/
theorem contMDiff_complementHomeomorph (he : Topology.IsEmbedding e) {K : Knot.Link (𝓡 3) M n}
    (hr : range e = (K.complement : Set M)) (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (complementHomeomorph he hr) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact hes

/-- The differential of the homeomorphism of complements is the differential of `e`. -/
theorem mfderiv_complementHomeomorph (he : Topology.IsEmbedding e) {K : Knot.Link (𝓡 3) M n}
    (hr : range e = (K.complement : Set M)) (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (y : L.complement) :
    mfderiv (𝓡 3) (𝓡 3) (complementHomeomorph he hr) y = mfderiv (𝓡 3) (𝓡 3) e y := by
  have hΦ : MDifferentiableAt (𝓡 3) (𝓡 3) (complementHomeomorph he hr) y :=
    (contMDiff_complementHomeomorph he hr hes).mdifferentiableAt (by simp)
  have hv : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : K.complement → M)
      (complementHomeomorph he hr y) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hc := mfderiv_comp y hv hΦ
  rw [Manifold.mfderiv_opens_subtype_val] at hc
  have h1 : (Subtype.val : K.complement → M) ∘ complementHomeomorph he hr = e := rfl
  rw [h1] at hc
  rw [hc]
  rfl

/-- The dual map is smooth, when `e` is smooth with invertible differentials. -/
theorem contMDiff_dualMap (he : Topology.IsEmbedding e) {K : Knot.Link (𝓡 3) M n}
    (hr : range e = (K.complement : Set M)) (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (hbe : ∀ y, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) e y)) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (dualMap he hr) := by
  intro m
  obtain ⟨y, rfl⟩ := (complementHomeomorph he hr).surjective m
  refine Manifold.contMDiffAt_of_comp_eventuallyEq (f := complementHomeomorph he hr)
    (f' := Subtype.val) (by simp) (contMDiff_complementHomeomorph he hr hes y) ?_
    (contMDiff_subtype_val y) (Eventually.of_forall fun z => dualMap_apply he hr z)
  rw [mfderiv_complementHomeomorph he hr hes y]
  exact hbe y

/-- The dual map preserves orientation: it carries the orientation of the new manifold,
restricted to the complement of the dual link, to the orientation of the old manifold. -/
theorem dualMap_preserves [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ M]
    {oY : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓡 3) M}
    (he : Topology.IsEmbedding e) {K : Knot.Link (𝓡 3) M n}
    (hr : range e = (K.complement : Set M)) (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (heo : ∃ oU : Manifold.Orientation (𝓡 3) L.complement,
      oU.Preserves oY Subtype.val ∧ oU.Preserves oM e) :
    (oM.restrictOpens K.complement).Preserves oY (dualMap he hr) := by
  obtain ⟨oU, hU, hUe⟩ := heo
  have hbe : ∀ y, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) e y) := fun y =>
    bijective_mfderiv_of_preservesAt (hUe y)
  intro m
  obtain ⟨y, rfl⟩ := (complementHomeomorph he hr).surjective m
  have hΦ : oU.PreservesAt (oM.restrictOpens K.complement) (complementHomeomorph he hr) y := by
    obtain ⟨A, hA, hAo⟩ := hUe y
    have hd := mfderiv_complementHomeomorph he hr hes y
    exact ⟨A, fun v => (hA v).trans (congrArg (fun D => D v) hd.symm), hAo⟩
  have hcomp : dualMap he hr ∘ complementHomeomorph he hr = Subtype.val :=
    funext (dualMap_apply he hr)
  refine Manifold.Orientation.PreservesAt.of_comp_right hΦ ?_
    ((contMDiff_dualMap he hr hes hbe).mdifferentiableAt (by simp))
    ((contMDiff_complementHomeomorph he hr hes).mdifferentiableAt (by simp))
  rw [hcomp]
  exact hU y

/-- **Dual surgery: the data.**  Let `e`, `h`, `r`, `s` be the data of a surgery with
coefficients `p i / q i` along the tube `T` of a link `L` in `Y`, in a Hausdorff 3-manifold `M`.
Then the cores of the new solid tori form a link `K` in `M`, the maps `h i` form a tube `T'` of
`K`, and the inverse `e'` of `e` on the complement of `K`, together with the solid tori `T i` of
the old tube, are the data of a surgery along `T'` which gives `Y` back: `e'` is a smooth open
embedding which preserves orientation, its image and the old solid tori cover `Y`, and the gluing
rule holds with the inverse matrix, whose entries are `s i`, `-q i`, `-r i`, `p i`. -/
theorem exists_dual [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ M]
    {oY : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓡 3) M}
    (he : Topology.IsOpenEmbedding e) (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (heo : ∃ oU : Manifold.Orientation (𝓡 3) L.complement,
      oU.Preserves oY Subtype.val ∧ oU.Preserves oM e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    ∃ (K : Knot.Link (𝓡 3) M n) (T' : Knot.Tube K) (e' : K.complement → Y),
      (∀ i x, T' i x = h i x) ∧ Topology.IsOpenEmbedding e' ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ e' ∧
      (∃ oU' : Manifold.Orientation (𝓡 3) K.complement,
        oU'.Preserves oM Subtype.val ∧ oU'.Preserves oY e') ∧
      (range e' ∪ ⋃ i, range (T i)) = univ ∧
      (∀ (m : K.complement) (y : L.complement), (m : M) = e y → e' m = y) ∧
      ∀ (i : Fin n) (m : K.complement) (t u θ : ℝ),
        (m : M) = T' i (((-q) i : ℝ) * θ + (p i : ℝ) * t,
          Complex.exp ((u : ℂ) + (((s i : ℝ) * θ + ((-r) i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
        e' m = T i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  obtain ⟨K, T', hT'⟩ := exists_tube he.isEmbedding hhs hbh hdet hglue
  have hK : ∀ i t, K i t = h i (t, 0) := fun i t => by rw [← T'.core, hT']
  have hr := range_eq_complement he.isInducing (fun i => (hhs i).continuous) hcov hglue hK
  obtain ⟨oU, hU, hUe⟩ := heo
  exact ⟨K, T', dualMap he.isEmbedding hr, hT', isOpenEmbedding_dualMap he.isEmbedding hr,
    contMDiff_dualMap he.isEmbedding hr hes fun y => bijective_mfderiv_of_preservesAt (hUe y),
    ⟨oM.restrictOpens K.complement, Manifold.Orientation.restrictOpens_preserves oM _,
      dualMap_preserves he.isEmbedding hr hes ⟨oU, hU, hUe⟩⟩,
    range_dualMap_union he.isEmbedding hr, fun m y hm => dualMap_eq he.isEmbedding hr hm,
    dualMap_glue he.isEmbedding hr hT' hdet hglue⟩

end Manifold3.SurgeryData
