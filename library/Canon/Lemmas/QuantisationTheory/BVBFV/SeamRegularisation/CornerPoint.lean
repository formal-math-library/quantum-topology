/-
Pairs of points of a collar with squashed heights.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashRest

/-!
# Squashed pairs of the collar

Two points of a seam, two heights and a width give a pair of points of the collar, the heights
squashed by the width.  The pull-back of a form regular along the seam is smooth wherever this
pair is off the diagonal of the seam: at distinct points of the seam, and where one of the
heights exceeds the width.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.collarPoint`: the pair.
* `QuantisationTheory.BVBFV.SeamRegularisation.heightDomain`: the heights and widths in the collar.
* `QuantisationTheory.BVBFV.SeamRegularisation.offCorner`: where the pair is off the diagonal.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.isSmoothFormOn_pullback_collarPoint`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {k q : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M]

/-- The pair of points of the collar over two points of the seam with two squashed heights. -/
def collarPoint (B : S × ℝ → M) (z : (S × S) × (ℝ × ℝ × ℝ)) : M × M :=
  (B (z.1.1, signedSquash z.2.2.2 z.2.1), B (z.1.2, signedSquash z.2.2.2 z.2.2.1))

/-- Heights below `δ` and positive widths below an eighth of it. -/
def heightDomain (δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {h | |h.1| < δ ∧ |h.2.1| < δ ∧ h.2.2 ∈ Ioo 0 (δ / 8)}

/-- Pairs of seam points, heights and widths whose squashed pair is off the seam diagonal. -/
def offCorner (S : Type*) (δ : ℝ) : Set ((S × S) × (ℝ × ℝ × ℝ)) :=
  {z | z.2 ∈ heightDomain δ ∧ (z.1.1 ≠ z.1.2 ∨ z.2.2.2 < |z.2.1| ∨ z.2.2.2 < |z.2.2.1|)}

theorem isOpen_heightDomain (δ : ℝ) : IsOpen (heightDomain δ) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_const).inter
      (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)))

omit [ChartedSpace (EuclideanSpace ℝ (Fin k)) S] in
theorem isOpen_offCorner [T2Space S] (δ : ℝ) : IsOpen (offCorner S δ) := by
  refine ((isOpen_heightDomain δ).preimage continuous_snd).inter ?_
  exact (isClosed_diagonal.isOpen_compl.preimage continuous_fst).union
    ((isOpen_lt
      ((continuous_snd.comp continuous_snd).comp continuous_snd)
      (continuous_fst.comp continuous_snd).abs).union
    (isOpen_lt ((continuous_snd.comp continuous_snd).comp continuous_snd)
      ((continuous_fst.comp continuous_snd).comp continuous_snd).abs))

variable {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ : ℝ}
  (h : IsSeamCollar (k := k) seam V B p t δ)

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
include h in
/-- The pair is in the collar over the two seam points at the squashed heights. -/
theorem IsSeamCollar.collarPoint_coordinates {z : (S × S) × (ℝ × ℝ × ℝ)}
    (hz : z.2 ∈ heightDomain δ) :
    ((collarPoint B z).1 ∈ V ∧ p (collarPoint B z).1 = z.1.1 ∧
      t (collarPoint B z).1 = signedSquash z.2.2.2 z.2.1) ∧
    (collarPoint B z).2 ∈ V ∧ p (collarPoint B z).2 = z.1.2 ∧
      t (collarPoint B z).2 = signedSquash z.2.2.2 z.2.2.1 :=
  ⟨h.param_mem (z.1.1, _) ⟨trivial,
    abs_lt.1 (abs_signedSquash_lt hz.2.2.1 (by linarith [hz.2.2.2]) hz.1)⟩,
  h.param_mem (z.1.2, _) ⟨trivial,
    abs_lt.1 (abs_signedSquash_lt hz.2.2.1 (by linarith [hz.2.2.2]) hz.2.1)⟩⟩

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
include h in
/-- The pair depends smoothly on seam points, heights and width. -/
theorem IsSeamCollar.contMDiffAt_collarPoint {z : (S × S) × (ℝ × ℝ × ℝ)}
    (hz : z.2 ∈ heightDomain δ) :
    ContMDiffAt (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
      ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) ∞ (collarPoint B) z := by
  have hsq : ∀ {g : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g →
      ContMDiffAt (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ) ∞
        (fun y : (S × S) × (ℝ × ℝ × ℝ) => signedSquash y.2.2.2 (g y.2)) z := fun {g} hg => by
    have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => signedSquash y.2.2 (g y)) z.2 :=
      (contDiffOn_signedSquash.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (z.2.2.2, g z.2) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hz.2.2.1, trivial⟩))).comp z.2
        (f := fun y : ℝ × ℝ × ℝ => (y.2.2, g y)) (contDiffAt_snd.snd.prodMk hg.contDiffAt)
    exact h1.contMDiffAt.comp z contMDiffAt_snd
  have hB : ∀ q ∈ (univ : Set S) ×ˢ Ioo (-δ) δ,
      ContMDiffAt ((𝓡 k).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) ∞ B q := fun q hq =>
    h.contMDiffOn_param.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hq)
  refine ContMDiffAt.prodMk ?_ ?_
  · exact (hB _ ⟨trivial, abs_lt.1 (abs_signedSquash_lt hz.2.2.1 (by linarith [hz.2.2.2])
      hz.1)⟩).comp z ((contMDiffAt_fst.comp z contMDiffAt_fst).prodMk (hsq (g := fun y => y.1) contDiff_fst))
  · exact (hB _ ⟨trivial, abs_lt.1 (abs_signedSquash_lt hz.2.2.1 (by linarith [hz.2.2.2])
      hz.2.1)⟩).comp z ((contMDiffAt_snd.comp z contMDiffAt_fst).prodMk
        (hsq (g := fun y => y.2.1) contDiff_snd.fst))

variable [IsManifold (𝓡 k) ∞ S] [T2Space S]
  {R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ}
  {R' : (x : M × M) →
    TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] [IsManifold (𝓡 k) ∞ S] [T2Space S] in
include h in
/-- A pair with a height above the width is off the seam in that point. -/
theorem IsSeamCollar.collarPoint_notMem_range {z : (S × S) × (ℝ × ℝ × ℝ)}
    (hz : z.2 ∈ heightDomain δ) :
    (z.2.2.2 < |z.2.1| → (collarPoint B z).1 ∉ range seam) ∧
      (z.2.2.2 < |z.2.2.1| → (collarPoint B z).2 ∉ range seam) := by
  have ht : ∀ s, t (seam s) = 0 := fun s => h.param_zero s ▸
    (h.param_mem (s, 0) ⟨trivial, by linarith [h.pos], h.pos⟩).2.2
  obtain ⟨⟨-, -, h1⟩, -, -, h2⟩ := h.collarPoint_coordinates hz
  constructor <;> intro hlt <;> rintro ⟨s, hs⟩
  · rw [← hs, ht, signedSquash_of_le_abs hz.2.2.1 hlt.le] at h1
    rw [← h1, abs_zero] at hlt
    linarith [hz.2.2.1]
  · rw [← hs, ht, signedSquash_of_le_abs hz.2.2.1 hlt.le] at h2
    rw [← h2, abs_zero] at hlt
    linarith [hz.2.2.1]

omit [T2Space S] in
include h in
/-- **Off the diagonal of the seam the pull-back is smooth**, with differential the pull-back of
the differential. -/
theorem IsSeamCollar.isSmoothFormOn_pullback_collarPoint [CompactSpace S] [T2Space M]
    (hR : IsSeamRegular seam t R R') :
    Manifold.IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (offCorner S δ)
        (Manifold.pullback _ _ (collarPoint B) R) ∧
      ∀ z ∈ offCorner S δ,
        Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
          (Manifold.pullback _ _ (collarPoint B) R) z =
          Manifold.pullback _ _ (collarPoint B) R' z := by
  set J := ((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)
  suffices hloc : ∀ z ∈ offCorner S δ, ∃ O, IsOpen O ∧ z ∈ O ∧
      Manifold.IsSmoothFormOn J O (Manifold.pullback _ _ (collarPoint B) R) ∧
      ∀ z' ∈ O, Manifold.extDeriv J (Manifold.pullback _ _ (collarPoint B) R) z' =
        Manifold.pullback J _ (collarPoint B) R' z' from
    ⟨fun z hz => let ⟨_, _, hzO, hs, _⟩ := hloc z hz; hs z hzO,
      fun z hz => let ⟨_, _, hzO, _, hd⟩ := hloc z hz; hd z hzO⟩
  intro z hz
  obtain ⟨hzD, hz'⟩ := hz
  have hD : IsOpen {y : (S × S) × (ℝ × ℝ × ℝ) | y.2 ∈ heightDomain δ} :=
    (isOpen_heightDomain δ).preimage continuous_snd
  refine hR.exists_nhds_pullback h (f := collarPoint B) (a := fun y => y.2.1)
    (b := fun y => y.2.2.1) (w := fun y => y.2.2.2) hD (fun y hy => h.contMDiffAt_collarPoint hy)
    (fun y _ => (contDiff_fst.contMDiff.comp contMDiff_snd) y)
    (fun y _ => (contDiff_snd.fst.contMDiff.comp contMDiff_snd) y)
    (fun y _ => (contDiff_snd.snd.contMDiff.comp contMDiff_snd) y) (fun y hy => hy.2.2.1) hzD
    (fun _ => eventually_of_mem (hD.mem_nhds hzD) fun y hy =>
      (h.collarPoint_coordinates hy).1.2.2)
    (fun _ => eventually_of_mem (hD.mem_nhds hzD) fun y hy =>
      (h.collarPoint_coordinates hy).2.2.2) fun h₁ h₂ he => ?_
  obtain hs | hlt | hlt := hz'
  · obtain ⟨⟨-, e₁, -⟩, -, e₂, -⟩ := h.collarPoint_coordinates hzD
    exact hs (e₁.symm.trans ((congrArg p he).trans e₂))
  · exact (h.collarPoint_notMem_range hzD).1 hlt h₁
  · exact (h.collarPoint_notMem_range hzD).2 hlt h₂

end QuantisationTheory.BVBFV.SeamRegularisation
