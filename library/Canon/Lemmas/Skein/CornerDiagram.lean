/-
Disjoint corner arcs around a cycle of boundary punctures as one stated tangle.
-/
import Canon.Skein.ReducedStated.BoundaryElement
import Canon.Lemmas.QuantumTrace.BadArc.CornerBand
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.TangleStack

/-!
# The corner arcs around a cycle of punctures

Let `ψ j`, `j` modulo `n`, be orientation-preserving charts at boundary punctures, cutting off
pairwise disjoint sectors, such that the edges that leave the punctures are distinct and the edge
leaving the puncture of `ψ j` arrives at that of the next chart.  For changes of heights `f j` in
the order `o⁺` the corner arcs of the charts, moved to the heights `f j`, form one boundary
tangle, and its isotopy class does not depend on the `f j`.

## Main definitions and statements

* `Skein.diagramBand ψ f j`: the band of the `j`-th arc; `Skein.diagramBand_image`,
  `Skein.bandEnds_diagramBand`: its points and its two ends.
* `Skein.isTangleParam_diagramBand`: the bands form a boundary tangle.
* `Skein.diagramTangle`, `Skein.isBoundaryDiagram_diagramTangle`: the tangle, with the same state
  at all ends, is a boundary diagram.
* `Skein.StatedSkein.mk_diagramTangle_eq`: its class does not depend on the heights.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open PuncturedHalfPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {n : ℕ} {ψ : Fin n → EuclideanHalfSpace 2 → S}
  {f g : Fin n → ℝ → ℝ}

omit [IsManifold I ∞ S] [FiniteDimensional ℝ E] in
/-- Rectangles that are boundary tangles one at a time, with disjoint images and with different
heights at two ends of different rectangles over one component of the end locus, form a boundary
tangle. -/
theorem isTangleParam_of_singles {X : Set S} {a : Fin n → ℝ × ℝ → S × ℝ}
    (ha : ∀ j, IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a j))
    (hd : ∀ i j, ∀ p ∈ bandRect, ∀ q ∈ bandRect, a i p = a j q → i = j)
    (hh : ∀ i j, i ≠ j → ∀ p ∈ bandRect, ∀ q ∈ bandRect, (p.1 = 0 ∨ p.1 = 1) →
      (q.1 = 0 ∨ q.1 = 1) → connectedComponentIn X (a i p).1 = connectedComponentIn X (a j q).1 →
      (a i p).2 ≠ (a j q).2) :
    IsTangleParam I X (fun i : Fin 0 => i.elim0) a := by
  refine ⟨⟨isBandFamily_fin_zero _ _, fun j => (ha j).1.2.1 0, fun j => (ha j).1.2.2.1 0,
    fun i j p hp q hq e => ?_, fun j => (ha j).1.2.2.2.2.1 0, ?_⟩, fun j => (ha j).2.1 0,
    fun j => (ha j).2.2.1 0, ?_⟩
  · obtain rfl := hd i j p hp q hq e
    exact ⟨rfl, ((ha i).1.2.2.2.1 0 0 p hp q hq e).2⟩
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · rw [bandSystemSet, bandSet_fin_zero, empty_union]
    intro p hp q hq hpb hqb hcc hht
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hq
    by_cases hij : i = j
    · subst hij
      exact (ha i).2.2.2 _ (Or.inr (mem_iUnion.2 ⟨0, x, hx, rfl⟩)) _
        (Or.inr (mem_iUnion.2 ⟨0, y, hy, rfl⟩)) hpb hqb hcc hht
    · exact absurd hht (hh i j hij x hx y hy (((ha i).1.2.2.2.2.1 0 x hx).1 hpb)
        (((ha j).1.2.2.2.2.1 0 y hy).1 hqb) hcc)

/-- The band of the `j`-th corner arc: the vertical ribbon over the image under `ψ j` of the arc
of parabola, with its heights moved by `f j`. -/
def diagramBand (ψ : Fin n → EuclideanHalfSpace 2 → S) (f : Fin n → ℝ → ℝ) (j : Fin n) :
    ℝ × ℝ → S × ℝ :=
  Prod.map id (f j) ∘ verticalBand (fun t => ψ j (arch (fun t => 2 * t - 1) t)) (fun t => t) (1 / 4)

omit [FiniteDimensional ℝ E] in
/-- The band of one corner arc, moved by a change of heights, is a boundary tangle. -/
theorem isTangleParam_diagramBand_single (hψ : ∀ j, IsOrientedCorner o (ψ j))
    (hf : ∀ j, IsHeightChange (f j)) (j : Fin n) :
    IsTangleParam I (I.boundary S) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => diagramBand ψ f j) := by
  have h := TangleStack.isTangleParam_push (hψ j).isTangleParam_arch (hf j).1 (hf j).2
  have e : (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ × ℝ → S × ℝ) =
      fun i => Prod.map (id : S → S) (f j) ∘ i.elim0 := funext fun i => i.elim0
  rw [e]
  exact h

omit [FiniteDimensional ℝ E] in
/-- The points of the band are the image of the standard corner arc. -/
theorem diagramBand_image (hψ : ∀ j, IsOrientedCorner o (ψ j)) (f : Fin n → ℝ → ℝ) (j : Fin n) :
    diagramBand ψ f j '' bandRect = Prod.map (ψ j) (f j) '' cornerArc := by
  have h := arcTangle_arch_bands (hψ j).isTangleParam_arch () ()
  rw [arcTangle_bands] at h
  rw [diagramBand, image_comp, h, image_image]
  rfl

/-- The arc of parabola lies in the closed sector. -/
theorem arch_mem_cornerSector {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arch (fun t => 2 * t - 1) t ∈ cornerSector := by
  refine ⟨arch_ne_zero t, ?_⟩
  rw [arch_val_zero, arch_val_one, max_eq_left (mul_nonneg ht.1 (by linarith [ht.2]))]
  nlinarith

/-- The arc of parabola starts at `(0, -1)`. -/
theorem arch_zero_eq_start :
    arch (fun t => 2 * t - 1) 0 = (⟨!₂[0, -1], by simp⟩ : EuclideanHalfSpace 2) :=
  ext_val (by rw [arch_val_zero]; simp) (by rw [arch_val_one]; simp)

/-- The arc of parabola ends at `(0, 1)`. -/
theorem arch_one_eq_stop :
    arch (fun t => 2 * t - 1) 1 = (⟨!₂[0, 1], by simp⟩ : EuclideanHalfSpace 2) :=
  ext_val (by rw [arch_val_zero]; simp) (by rw [arch_val_one]; norm_num)

omit [FiniteDimensional ℝ E] in
/-- **Disjoint corner arcs around a cycle of punctures form a boundary tangle**, for heights in
the order `o⁺`. -/
theorem isTangleParam_diagramBand (hψ : ∀ j, IsOrientedCorner o (ψ j))
    (hdisj : Pairwise fun i j => Disjoint (ψ i '' cornerSector) (ψ j '' cornerSector))
    (hinj : Function.Injective fun j => leavingEdge I (ψ j))
    (hcyc : ∀ j, leavingEdge I (ψ j) = arrivingEdge I (ψ (finRotate n j)))
    (hf : ∀ j, IsHeightChange (f j))
    (hord : ∀ j, f j (1 / 4) < f (finRotate n j) (3 / 4)) :
    IsTangleParam I (I.boundary S) (fun i : Fin 0 => i.elim0) (diagramBand ψ f) := by
  refine isTangleParam_of_singles (isTangleParam_diagramBand_single hψ hf) ?_ ?_
  · intro i j p hp q hq e
    by_contra hij
    exact disjoint_left.1 (hdisj hij) ⟨_, arch_mem_cornerSector hp.1, rfl⟩
      ⟨_, arch_mem_cornerSector hq.1, (congrArg Prod.fst e).symm⟩
  · rintro i j hij ⟨t, s⟩ ⟨-, hs⟩ ⟨t', s'⟩ ⟨-, hs'⟩ ht ht' hcc hht
    simp only at ht ht'
    -- an arriving end lies over the edge that leaves the previous puncture
    have harr : ∀ k, arrivingEdge I (ψ k) = leavingEdge I (ψ ((finRotate n).symm k)) := fun k => by
      rw [hcyc, Equiv.apply_symm_apply]
    have hlow : ∀ k, ∀ s ∈ Icc (-1 : ℝ) 1, f k (0 + 1 / 4 * s) ≤ f k (1 / 4) := fun k s hs =>
      (strictMono_of_deriv_pos (hf k).2).monotone (by linarith [hs.2])
    have hhigh : ∀ k, ∀ s ∈ Icc (-1 : ℝ) 1, f k (3 / 4) ≤ f k (1 + 1 / 4 * s) := fun k s hs =>
      (strictMono_of_deriv_pos (hf k).2).monotone (by linarith [hs.1])
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
      simp only [diagramBand, Function.comp_apply, verticalBand, Prod.map_fst, Prod.map_snd, id,
        arch_zero_eq_start, arch_one_eq_stop] at hcc hht
    · exact hij (hinj hcc)
    · rw [show connectedComponentIn (I.boundary S) (ψ j ⟨!₂[0, 1], by simp⟩) =
        leavingEdge I (ψ ((finRotate n).symm j)) from harr j] at hcc
      have hji : finRotate n i = j := by rw [hinj hcc, Equiv.apply_symm_apply]
      have := hord i
      rw [hji] at this
      linarith [hlow i s hs, hhigh j s' hs']
    · rw [show connectedComponentIn (I.boundary S) (ψ i ⟨!₂[0, 1], by simp⟩) =
        leavingEdge I (ψ ((finRotate n).symm i)) from harr i] at hcc
      have hji : finRotate n j = i := by rw [← hinj hcc, Equiv.apply_symm_apply]
      have := hord j
      rw [hji] at this
      linarith [hlow j s' hs', hhigh i s hs]
    · refine hij ((finRotate n).symm.injective (hinj ?_))
      exact (harr i).symm.trans (hcc.trans (harr j))

omit [TopologicalSpace S] in
/-- The ends of the bands, all with the label `ε`. -/
theorem bandEnds_diagramBand (ψ : Fin n → EuclideanHalfSpace 2 → S) (f : Fin n → ℝ → ℝ)
    {L : Type*} (ε : L) :
    bandEnds (diagramBand ψ f) (fun _ _ => ε) =
      fun l => {p | l = ε ∧ ∃ j, p ∈ Prod.map (ψ j) (f j) '' (cornerStart ∪ cornerEnd)} := by
  funext l
  ext p
  constructor
  · rintro ⟨j, s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
    · refine ⟨hl.symm, j, (arch (fun t => 2 * t - 1) 0, 0 + 1 / 4 * s), Or.inl ⟨?_, ?_, ?_⟩, rfl⟩
      · simp [arch_val_zero]
      · simp [arch_val_one]
      · rw [abs_le]
        constructor <;> linarith [hs.1, hs.2]
    · refine ⟨hl.symm, j, (arch (fun t => 2 * t - 1) 1, 1 + 1 / 4 * s), Or.inr ⟨?_, ?_, ?_⟩, rfl⟩
      · simp [arch_val_zero]
      · simp [arch_val_one]
        norm_num
      · rw [abs_le]
        constructor <;> linarith [hs.1, hs.2]
  · rintro ⟨rfl, j, q, ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩, rfl⟩
    · rw [abs_le] at h2
      refine ⟨j, 4 * q.2, ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inl ⟨rfl, ?_⟩⟩
      have hq : q.1 = arch (fun t => 2 * t - 1) 0 :=
        ext_val (by rw [h0, arch_val_zero]; simp) (by rw [h1, arch_val_one]; simp)
      refine Prod.ext ?_ ?_
      · change ψ j (arch (fun t => 2 * t - 1) 0) = ψ j q.1
        rw [hq]
      · change f j (0 + 1 / 4 * (4 * q.2)) = f j q.2
        congr 1
        ring
    · rw [abs_le] at h2
      refine ⟨j, 4 * (q.2 - 1), ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inr ⟨rfl, ?_⟩⟩
      have hq : q.1 = arch (fun t => 2 * t - 1) 1 :=
        ext_val (by rw [h0, arch_val_zero]; simp) (by rw [h1, arch_val_one]; norm_num)
      refine Prod.ext ?_ ?_
      · change ψ j (arch (fun t => 2 * t - 1) 1) = ψ j q.1
        rw [hq]
      · change f j (1 + 1 / 4 * (4 * (q.2 - 1))) = f j q.2
        congr 1
        ring

/-- The stated tangle of the bands, with the state `ε` at every end. -/
def diagramTangle
    (h : IsTangleParam I (I.boundary S) (fun i : Fin 0 => i.elim0) (diagramBand ψ f)) (ε : ℤˣ) :
    StatedTangle I (I.boundary S) ℤˣ :=
  ⟨(bandSystemSet (fun i : Fin 0 => i.elim0) (diagramBand ψ f),
    bandEnds (diagramBand ψ f) (fun _ _ => ε)),
    ⟨0, n, fun i => i.elim0, diagramBand ψ f, fun _ _ => ε, h, rfl, rfl⟩⟩

omit [FiniteDimensional ℝ E] in
/-- The bands of the tangle. -/
theorem diagramTangle_bands (hψ : ∀ j, IsOrientedCorner o (ψ j))
    (h : IsTangleParam I (I.boundary S) (fun i : Fin 0 => i.elim0) (diagramBand ψ f)) (ε : ℤˣ) :
    (diagramTangle h ε).1.1 = ⋃ j, Prod.map (ψ j) (f j) '' cornerArc := by
  change bandSystemSet _ _ = _
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet]
  exact iUnion_congr fun j => diagramBand_image hψ f j

omit [FiniteDimensional ℝ E] in
/-- **The tangle of the corner arcs is a boundary diagram.** -/
theorem isBoundaryDiagram_diagramTangle (hn : 0 < n) (hψ : ∀ j, IsOrientedCorner o (ψ j))
    (hdisj : Pairwise fun i j => Disjoint (ψ i '' cornerSector) (ψ j '' cornerSector))
    (hinj : Function.Injective fun j => leavingEdge I (ψ j))
    (hcyc : ∀ j, leavingEdge I (ψ j) = arrivingEdge I (ψ (finRotate n j)))
    (hf : ∀ j, IsHeightChange (f j))
    (hord : ∀ j, f j (1 / 4) < f (finRotate n j) (3 / 4)) (ε : ℤˣ) :
    (diagramTangle (isTangleParam_diagramBand hψ hdisj hinj hcyc hf hord) ε).IsBoundaryDiagram o
      (⋃ j, leavingEdge I (ψ j)) ε :=
  ⟨n, hn, ψ, f, fun j => ⟨(hψ j).1, (hψ j).2.1, (hψ j).2.2.1, (hψ j).2.2.2.1⟩, hdisj, hinj, hcyc,
    rfl, hf, hord, diagramTangle_bands hψ _ ε, bandEnds_diagramBand ψ f ε⟩

/-- **The class of the corner arcs does not depend on the heights**, as long as these are in
the order `o⁺`: the convex combinations of two changes of heights in this order are again in
this order. -/
theorem StatedSkein.mk_diagramTangle_eq (hψ : ∀ j, IsOrientedCorner o (ψ j))
    (hdisj : Pairwise fun i j => Disjoint (ψ i '' cornerSector) (ψ j '' cornerSector))
    (hinj : Function.Injective fun j => leavingEdge I (ψ j))
    (hcyc : ∀ j, leavingEdge I (ψ j) = arrivingEdge I (ψ (finRotate n j)))
    (hf : ∀ j, IsHeightChange (f j)) (hford : ∀ j, f j (1 / 4) < f (finRotate n j) (3 / 4))
    (hg : ∀ j, IsHeightChange (g j)) (hgord : ∀ j, g j (1 / 4) < g (finRotate n j) (3 / 4))
    (R : Type*) [CommRing R] (r : Rˣ) (ε : ℤˣ) :
    StatedSkein.mk o R r
        (diagramTangle (isTangleParam_diagramBand hψ hdisj hinj hcyc hf hford) ε) =
      StatedSkein.mk o R r
        (diagramTangle (isTangleParam_diagramBand hψ hdisj hinj hcyc hg hgord) ε) := by
  let F : ℝ → Fin n → ℝ → ℝ := fun u j x => (1 - u) * f j x + u * g j x
  have hF : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, IsHeightChange (F u j) := by
    intro u hu j
    refine ⟨(contDiff_const.mul (hf j).1).add (contDiff_const.mul (hg j).1), fun x => ?_⟩
    have d1 := ((hf j).1.differentiable (by simp) x).hasDerivAt.const_mul (1 - u)
    have d2 := ((hg j).1.differentiable (by simp) x).hasDerivAt.const_mul u
    rw [show deriv (F u j) x = (1 - u) * deriv (f j) x + u * deriv (g j) x from (d1.add d2).deriv]
    rcases eq_or_lt_of_le hu.1 with rfl | h
    · simpa using (hf j).2 x
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) ((hf j).2 x).le)
        (mul_pos h ((hg j).2 x))
  have hFord : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, F u j (1 / 4) < F u (finRotate n j) (3 / 4) := by
    intro u hu j
    rcases eq_or_lt_of_le hu.1 with rfl | h
    · simpa [F] using hford j
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hford j).le (by linarith [hu.2]))
        (mul_lt_mul_of_pos_left (hgord j) h)
  have e0 : F 0 = f := funext fun j => funext fun x => by simp [F]
  have e1 : F 1 = g := funext fun j => funext fun x => by simp [F]
  refine StatedSkein.mk_eq_of_isotopic ⟨0, n, fun _ i => i.elim0, fun u => diagramBand ψ (F u),
    fun _ _ => ε, ⟨fun i => i.elim0, fun j => ?_⟩,
    fun u hu => isTangleParam_diagramBand hψ hdisj hinj hcyc (hF u hu) (hFord u hu), ?_, ?_⟩
  · have hH : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 j q.2 :=
      ((contDiff_const.sub contDiff_fst).mul ((hf j).1.comp contDiff_snd)).add
        (contDiff_fst.mul ((hg j).1.comp contDiff_snd))
    exact (TangleStack.isSmoothBandDeformation_push (Hf := fun u => F u j)
      (TangleStack.isSmoothBandDeformation_const (hψ j).isTangleParam_arch.1) hH).2 0
  · change (_, _) = (bandSystemSet _ (diagramBand ψ (F 0)), bandEnds (diagramBand ψ (F 0)) _)
    rw [e0]
  · change (_, _) = (bandSystemSet _ (diagramBand ψ (F 1)), bandEnds (diagramBand ψ (F 1)) _)
    rw [e1]

end Skein
