/-
The steps and ends of the glued paths of the seamed trees, for common labels.
-/
import Canon.Bordism.Bend
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.TreeLabels
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.TreeSpine

/-!
# The glued paths for labels of the trees

Let the parts of a glued tree have their paths increasing at every step but the last.  As the
vertices of the second part come before those of the first, the steps of the paths through the
seam then go up except at the end of each part: on both trees alike.  A map of the circles of the
two trees carries the ends of the paths, which are at the marks, to each other.

## Main results

* `gluedPath_lt_iff`: the direction of a step.
* `leftTree_label_inputs`, `rightTree_label_inputs`: the paths as `exists_tree_labels` takes them.
* `circleMap_apply_of_point`, `circleMap_treePaths`: the ends.
-/

open Set Function Manifold CategoryTheory BordismB Oriented Oriented.CobBicat DefectTQFT
open BordismPresentation.Model PlanarDomain ShortProofs.TuraevViro TuraevViro TriangulationB
open AbstractSimplicialComplex

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

/-- **The direction of a step through a seam**: up, but at the last step of either part. -/
theorem gluedPath_lt_iff {n nA nR N : ℕ} {gA : Fin nA → Fin n} {gR : Fin nR → Fin n}
    (hgA : StrictMono gA) (hgR : StrictMono gR) (hlt : ∀ x y, gR y < gA x) (hN : 0 < N)
    {vA : Fin (N + 1) → Fin nA} {vR : Fin (N + 1) → Fin nR}
    (hA : ∀ d : Fin N, vA d.castSucc < vA d.succ ↔ (d : ℕ) + 1 ≠ N)
    (hR : ∀ d : Fin N, vR d.castSucc < vR d.succ ↔ (d : ℕ) + 1 ≠ N) (c : Fin (N + N + 1)) :
    gluedPath gA gR vA vR c.castSucc < gluedPath gA gR vA vR c.succ ↔
      (c : ℕ) + 1 ≠ N ∧ (c : ℕ) + 1 ≠ N + N + 1 := by
  rcases lt_trichotomy (c : ℕ) N with hc | hc | hc
  · rw [gluedPath_of_le (d := (⟨c, hc⟩ : Fin N).castSucc) rfl,
      gluedPath_of_le (d := (⟨c, hc⟩ : Fin N).succ) rfl, hgR.lt_iff_lt, hR]
    exact ⟨fun h => ⟨h, by omega⟩, And.left⟩
  · rw [gluedPath_of_le (d := Fin.last N) (by simpa using hc),
      gluedPath_of_lt (d := 0) (by simpa using hc)]
    exact iff_of_true (hlt _ _) ⟨by omega, by omega⟩
  · have := c.isLt
    rw [gluedPath_of_lt (d := (⟨(c : ℕ) - N - 1, by omega⟩ : Fin N).castSucc) (by simp; omega),
      gluedPath_of_lt (d := (⟨(c : ℕ) - N - 1, by omega⟩ : Fin N).succ) (by simp; omega),
      hgA.lt_iff_lt, hA]
    refine ⟨fun h => ⟨by omega, ?_⟩, fun h => ?_⟩
    · simp only at h
      omega
    · simp only
      omega

section Parts

variable {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ι : BordismB.carrier m → ℂ} {N : ℕ}
  {T₁ : TriangulationB m.carrier} {T₂ : TriangulationB (cylinder circle).carrier}
  {R : TriangulationB m.carrier} {vR : Fin 2 → Fin (N + 1) → Fin R.numVertices}
  {vP : Fin 2 → Fin (N + 1) → Fin T₁.numVertices} {vI : Fin (N + 1) → Fin T₂.numVertices}

/-- **The paths of the left tree for the labels**: the directions of their steps, and the second
is off the third after the start. -/
theorem leftTree_label_inputs {X XA Y : Type*} [TopologicalSpace X] [TopologicalSpace XA]
    [TopologicalSpace Y] {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    {C : TriangulationB X} {A : TriangulationB XA} {e : m.carrier ⊕ (cylinder circle).carrier ≃ₜ XA}
    {i₁ : Fin T₁.numVertices → Fin A.numVertices} {i₂ : Fin T₂.numVertices → Fin A.numVertices}
    (hA : IsSumTriangulation A T₁ T₂ e i₁ i₂) {T : TriangulationB Y}
    {a : Fin T.numVertices → Fin A.numVertices} {b : Fin T.numVertices → Fin R.numVertices}
    {jA : XA → X} {jR : m.carrier → X} {jT : PrismSpace d Y → X}
    {gA : Fin A.numVertices → Fin C.numVertices} {gR : Fin R.numVertices → Fin C.numVertices}
    (h : IsPrismGlued C A R T a b jA jR jT gA gR) (hR : IsPantsPaths ι R vR)
    (hRup : ∀ i (d : Fin N), vR i d.castSucc < vR i d.succ ↔ (d : ℕ) + 1 ≠ N)
    (hPup : ∀ i (d : Fin N), vP i d.castSucc < vP i d.succ ↔ (d : ℕ) + 1 ≠ N)
    (hIup : ∀ d : Fin N, vI d.castSucc < vI d.succ ↔ (d : ℕ) + 1 ≠ N)
    {v : Fin 3 → Fin (N + N + 1 + 1) → Fin C.numVertices}
    (hv : v = ![gluedPath gA gR (i₁ ∘ vP 1) (vR 1), gluedPath gA gR (i₁ ∘ vP 0) (vR 1),
      gluedPath gA gR (i₂ ∘ vI) (vR 0)]) :
    (∀ l (c : Fin (N + N + 1)),
      v l c.castSucc < v l c.succ ↔ (c : ℕ) + 1 ≠ N ∧ (c : ℕ) + 1 ≠ N + N + 1) ∧
      ∀ c : Fin (N + N), v 1 c.castSucc.succ ∉ range (v 2) := by
  subst hv
  have key := fun {vA : Fin (N + 1) → Fin A.numVertices} (hvA) i =>
    gluedPath_lt_iff (vA := vA) (vR := vR i) h.strictMono_left h.strictMono_right h.lt hR.pos
      hvA (hRup i)
  refine ⟨fun l c => ?_, fun c ⟨c', e⟩ => ?_⟩
  · fin_cases l
    exacts [key (fun d => hA.strictMono_left.lt_iff_lt.trans (hPup 1 d)) 1 c,
      key (fun d => hA.strictMono_left.lt_iff_lt.trans (hPup 0 d)) 1 c,
      key (fun d => hA.strictMono_right.lt_iff_lt.trans (hIup d)) 0 c]
  · refine gluedPath_ne h.strictMono_left.injective h.strictMono_right.injective
      (fun x y => (h.lt x y).ne) (fun d d' hd _ e' => ?_) (fun d d' _ _ e' => ?_) e.symm
    · have := (hR.apart d' d e'.symm).2
      simp [this] at hd
    · exact hA.ne _ _ e'

/-- **The paths of the right tree for the labels**: the directions of their steps, the first is
off the third after the start and the second runs with the third up to the branch after the
seam. -/
theorem rightTree_label_inputs {X XA Y : Type*} [TopologicalSpace X] [TopologicalSpace XA]
    [TopologicalSpace Y] {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    {C : TriangulationB X} {A : TriangulationB XA} {e : (cylinder circle).carrier ⊕ m.carrier ≃ₜ XA}
    {i₁ : Fin T₂.numVertices → Fin A.numVertices} {i₂ : Fin T₁.numVertices → Fin A.numVertices}
    (hA : IsSumTriangulation A T₂ T₁ e i₁ i₂) {T : TriangulationB Y}
    {a : Fin T.numVertices → Fin A.numVertices} {b : Fin T.numVertices → Fin R.numVertices}
    {jA : XA → X} {jR : m.carrier → X} {jT : PrismSpace d Y → X}
    {gA : Fin A.numVertices → Fin C.numVertices} {gR : Fin R.numVertices → Fin C.numVertices}
    (h : IsPrismGlued C A R T a b jA jR jT gA gR) (hR : IsPantsPaths ι R vR)
    (hP : IsPantsPaths ι T₁ vP)
    (hRup : ∀ i (d : Fin N), vR i d.castSucc < vR i d.succ ↔ (d : ℕ) + 1 ≠ N)
    (hPup : ∀ i (d : Fin N), vP i d.castSucc < vP i d.succ ↔ (d : ℕ) + 1 ≠ N)
    (hIup : ∀ d : Fin N, vI d.castSucc < vI d.succ ↔ (d : ℕ) + 1 ≠ N)
    {w : Fin 3 → Fin (N + N + 1 + 1) → Fin C.numVertices}
    (hw : w = ![gluedPath gA gR (i₁ ∘ vI) (vR 1), gluedPath gA gR (i₂ ∘ vP 1) (vR 0),
      gluedPath gA gR (i₂ ∘ vP 0) (vR 0)]) :
    (∀ l (c : Fin (N + N + 1)),
      w l c.castSucc < w l c.succ ↔ (c : ℕ) + 1 ≠ N ∧ (c : ℕ) + 1 ≠ N + N + 1) ∧
      (∀ c : Fin (N + N), w 0 c.castSucc.succ ∉ range (w 2)) ∧ w 0 0 = w 2 0 ∧
      (∀ c : Fin (N + N + 1 + 1), (c : ℕ) ≤ N + 1 → w 1 c = w 2 c) ∧
      ∀ c : Fin (N + N), N + 1 ≤ (c : ℕ) → w 1 c.castSucc.succ ∉ range (w 2) := by
  subst hw
  have key := fun {vA : Fin (N + 1) → Fin A.numVertices} (hvA) i =>
    gluedPath_lt_iff (vA := vA) (vR := vR i) h.strictMono_left h.strictMono_right h.lt hR.pos
      hvA (hRup i)
  have hne := fun {vA vA' : Fin (N + 1) → Fin A.numVertices}
      {vR₁ vR₂ : Fin (N + 1) → Fin R.numVertices} {c c'} hd hd' =>
    gluedPath_ne (vA := vA) (vA' := vA') (vR := vR₁) (vR' := vR₂) (c := c) (c' := c')
      h.strictMono_left.injective h.strictMono_right.injective (fun x y => (h.lt x y).ne) hd hd'
  refine ⟨fun l c => ?_, fun c ⟨c', e⟩ => ?_, ?_, fun c hc => ?_, fun c hc ⟨c', e⟩ => ?_⟩
  · fin_cases l
    exacts [key (fun d => hA.strictMono_left.lt_iff_lt.trans (hIup d)) 1 c,
      key (fun d => hA.strictMono_right.lt_iff_lt.trans (hPup 1 d)) 0 c,
      key (fun d => hA.strictMono_right.lt_iff_lt.trans (hPup 0 d)) 0 c]
  · refine hne (fun d d' hd _ e' => ?_) (fun d d' _ _ e' => ?_) e.symm
    · have := (hR.apart d' d e'.symm).2
      simp [this] at hd
    · exact hA.ne _ _ e'
  · show gluedPath gA gR (i₁ ∘ vI) (vR 1) 0 = gluedPath gA gR (i₂ ∘ vP 0) (vR 0) 0
    rw [gluedPath_of_le (d := 0) rfl, gluedPath_of_le (d := 0) rfl, hR.start_eq]
  · exact gluedPath_shared (congrArg i₂ hP.start_eq) hc
  · refine hne (fun d _ hd _ => ?_) (fun d d' hd _ e' => ?_) e.symm
    · have := d.isLt
      simp only [Fin.val_succ, Fin.val_castSucc] at hd
      omega
    · have := (hP.apart d' d (hA.strictMono_right.injective e').symm).2
      simp [this] at hd
      omega

end Parts

/-- A map of the circles carries a vertex at a point of the circles to that at the point. -/
theorem circleMap_apply_of_point {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type}
    {p : ι → N.carrier} {S S₂ : BordismB (ClosedOrientedManifold.empty 1) N}
    {T : SurfaceTriangulation reversed S p} {T₂ : SurfaceTriangulation reversed S₂ p}
    {φ : Fin T.triangulation.numVertices → Fin T₂.triangulation.numVertices}
    (hφ : SurfaceTriangulation.IsCircleMap T T₂ φ) {y : N.carrier}
    {v : Fin T.triangulation.numVertices} {w : Fin T₂.triangulation.numVertices}
    (hv : ∃ hy : Pi.single v (1 : ℝ) ∈ T.triangulation.complex.stdRealization,
      T.triangulation.toHomeomorph ⟨_, hy⟩ = S.outCollar (⟨0, le_rfl⟩, y))
    (hw : ∃ hy : Pi.single w (1 : ℝ) ∈ T₂.triangulation.complex.stdRealization,
      T₂.triangulation.toHomeomorph ⟨_, hy⟩ = S₂.outCollar (⟨0, le_rfl⟩, y)) :
    φ v = w := by
  classical
  have e := SurfaceTriangulation.IsCirclePoint.unique
    (hφ.2 ⟨Pi.single v 1, single_mem_stdSimplex ℝ v⟩ y hv)
    (show T₂.IsCirclePoint ⟨Pi.single w 1, single_mem_stdSimplex ℝ w⟩ y from hw)
  have hm : (stdSimplex.map φ ⟨Pi.single v 1, single_mem_stdSimplex ℝ v⟩ :
      Fin T₂.triangulation.numVertices → ℝ) = Pi.single (φ v) 1 := affineImage_single φ _ _
  have e' : (Pi.single (φ v) 1 : Fin T₂.triangulation.numVertices → ℝ) = Pi.single w 1 :=
    hm.symm.trans (congrArg DFunLike.coe e)
  by_contra hne
  have := congrFun e' w
  simp [Ne.symm hne] at this

variable {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ιL : BordismB.carrier (seamedLeft m) → ℂ} {ιR : BordismB.carrier (seamedRight m) → ℂ}
  {reversed : Bool} {κ : Type}
  {p : κ → (circle.sum ((circle.sum circle).sum circle).reverse).carrier} {L : ℕ}

/-- **The ends of the paths of the two trees correspond** on the circles. -/
theorem circleMap_treePaths {T : SurfaceTriangulation reversed (seamedLeft m).bendIn p}
    {T₂ : SurfaceTriangulation reversed (seamedRight m).bendIn p}
    {φ : Fin T.triangulation.numVertices → Fin T₂.triangulation.numVertices}
    (hφ : SurfaceTriangulation.IsCircleMap T T₂ φ)
    {v : Fin 3 → Fin (L + 1) → Fin T.triangulation.numVertices}
    {w : Fin 3 → Fin (L + 1) → Fin T₂.triangulation.numVertices}
    {α : Fin 3 → ℝ → (seamedLeft m).carrier} {β : Fin 3 → ℝ → (seamedRight m).carrier}
    (hαv : ∀ l,
      IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph (v l) (α l))
    (hβw : ∀ l,
      IsPathCurve (L := T₂.triangulation.complex) T₂.triangulation.toHomeomorph (w l) (β l))
    (hα : ∀ l, IsLowerArc ιL leftCentres (fun _ => 1 / 144)
      ((seamedLeft m).outCollar (halfLineMk 0, (1 : Circle))) (leftMark m l) (α l))
    (hβ : ∀ l, IsLowerArc ιR rightCentres (fun _ => 1 / 144)
      ((seamedRight m).outCollar (halfLineMk 0, (1 : Circle))) (rightMark m l) (β l)) :
    (∀ l, φ (v l 0) = w l 0) ∧ ∀ l, φ (v l (Fin.last L)) = w l (Fin.last L) := by
  have h0 : halfLineMk 0 = (⟨0, le_rfl⟩ : EuclideanHalfSpace 1) :=
    Subtype.ext (by ext i; simp [halfLineMk])
  refine ⟨fun l => ?_, fun l => ?_⟩
  · obtain ⟨hy, e⟩ := (hαv l).apply_zero
    obtain ⟨hy', e'⟩ := (hβw l).apply_zero
    refine circleMap_apply_of_point hφ (y := Sum.inl (1 : Circle))
      ⟨hy, e.symm.trans ((hα l).left.trans ?_)⟩ ⟨hy', e'.symm.trans ((hβ l).left.trans ?_)⟩ <;>
      · rw [h0]
        rfl
  · obtain ⟨hy, e⟩ := (hαv l).apply_one
    obtain ⟨hy', e'⟩ := (hβw l).apply_one
    refine circleMap_apply_of_point hφ (y := Sum.inr (![Sum.inl (Sum.inl (1 : Circle)),
        Sum.inl (Sum.inr (1 : Circle)), Sum.inr (1 : Circle)] l))
      ⟨hy, e.symm.trans ((hα l).right.trans ?_)⟩ ⟨hy', e'.symm.trans ((hβ l).right.trans ?_)⟩
    all_goals
      simp only [leftMark, rightMark, h0]
      fin_cases l <;> rfl

end ShortProofs.TuraevViroExtended
