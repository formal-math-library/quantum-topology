/-
Tests of crossing sequences: a diagonal of the square crosses the other one once.
-/
import Canon.MarkedSurface.SnakeGraph.Crossing
import Canon.MarkedSurface.SnakeGraph.Crossing.Sanity.Witnesses.DigonLoopCrossings
import Canon.MarkedSurface.SnakeGraph.Witnesses.CutSquarePaths
import Canon.MarkedSurface.SnakeGraph.Witnesses.WindingArc
import Canon.MarkedSurface.TaggedArc.Witnesses.Folded
import Canon.Lemmas.MarkedSurface.SnakeGraph.CrossingSequence
import Canon.Lemmas.MarkedSurface.SnakeGraph.LabelMatrix
import Canon.Lemmas.MarkedSurface.SnakeGraph.Transversal

/-!
# The horizontal diagonal across the vertical one

In the square cut along its vertical diagonal the horizontal diagonal runs from the left triangle
into the right one through the side on the diagonal, and no representative stays in one triangle.
Its crossing sequences are this path and its reverse, and its crossing monomial is the variable of
the vertical diagonal. Without punctures consecutive crossed arcs differ. An arc winding three
times round an annulus crosses five times, each arc of the triangulation more than once. A loop of
the punctured digon crosses the radius of a self-folded triangle inside that triangle.
-/

noncomputable section

namespace MarkedSurface.CrossingTest

open Set Manifold SquareModel Surface Surface.IdealTriangulation CutSquare
open Surface.MarkedSquare (toDisc squareHomeomorph sqA sqB ofDisc)
open scoped Manifold

/-- The cutting times. -/
def times : Fin 3 → ℝ := fun i => ((i : ℕ) : ℝ) / 2

/-- The two lifts to the triangles. -/
def lift : Fin 2 → ℝ → Fin 3 → ℝ :=
  ![fun s => ![s, s, 1 - 2 * s], fun s => ![1 - s, 2 * s - 1, 1 - s]]

/-- The horizontal curve passes through both triangles. -/
theorem passesThrough_across : across.PassesThrough horizontal times lift := by
  refine ⟨horizontal_spec.1, ?_, by simp [times], by simp [times], ?_, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> norm_num [times]
  · intro j
    refine Continuous.continuousOn (continuous_pi fun i => ?_)
    fin_cases j <;> fin_cases i <;> simp [lift] <;> fun_prop
  · intro j s hs
    obtain ⟨hs0, hs1⟩ : times j.castSucc < s ∧ s < times j.succ := hs
    have hpos : ∀ i, 0 < lift j s i := fun i => by
      fin_cases j <;> fin_cases i <;> norm_num [times] at hs0 hs1 <;> simp [lift] <;> linarith
    have hsum : lift j s 0 + lift j s 1 + lift j s 2 = 1 := by
      fin_cases j <;> simp [lift] <;> ring
    have hx : lift j s ∈ idealTriangle := mem_idealTriangle_iff.2
      ⟨fun i => (hpos i).le, hsum, fun i h => by
        have h0 := hpos 0
        have h1 := hpos 1
        have h2 := hpos 2
        fin_cases i <;> simp at h <;> linarith⟩
    refine ⟨hx, hpos, ?_⟩
    have hIcc : s ∈ Icc (0 : ℝ) 1 := by
      fin_cases j <;> norm_num [times] at hs0 hs1 <;> constructor <;> linarith
    show toDisc (squareMap ((![1, 0] : Fin 2 → Fin 2) j) (toSimplex ⟨lift j s, hx⟩)) = _
    rw [horizontal, projIcc_of_mem _ hIcc]
    refine congrArg toDisc (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;>
      fin_cases j <;> simp [squareMap, lift, unitInterval.coe_symm_eq] <;> ring
  · intro j
    fin_cases j
    simp [CrossingPath.OnSide, across, lift, times, show (2 + 2 : Fin 3) = 1 from rfl,
      show (2 + 1 : Fin 3) = 0 from rfl]
    norm_num

/-- The horizontal diagonal runs along the path through both triangles. -/
theorem follows_across : across.Follows (diameterArc 0) :=
  have ⟨_, hrep, hinj, h0, h1⟩ := horizontal_spec
  ⟨horizontal, times, lift, passesThrough_across, hrep, hinj.mono Ico_subset_Icc_self,
    hinj.mono Ioc_subset_Icc_self, h0, h1⟩

/-- A path without crossings follows no representative of the horizontal diagonal: each triangle
misses one of its ends. -/
theorem not_follows_zero :
    ∀ c : CrossingPath realisation.triangulation.side 0, ¬ c.Follows (diameterArc 0) := by
  rintro c ⟨g, t, h, ⟨hg, ht, ht0, ht1, hh, hface, -⟩, hrep, -, -, hg0, hg1⟩
  set f : Fin 2 := c.face 0
  have e0 : t (0 : Fin 1).castSucc = 0 := ht0
  have e1 : t (0 : Fin 1).succ = 1 := ht1
  -- the closed triangle `f` holds the whole curve
  have hsub : g '' Icc 0 1 ⊆ toDisc '' range (squareMap f) := by
    have hcl : IsClosed (toDisc '' range (squareMap f)) :=
      ((isCompact_range (continuous_squareMap f)).image
        Surface.MarkedSquare.continuous_toDisc).isClosed
    have hopen : g '' Ioo 0 1 ⊆ toDisc '' range (squareMap f) := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨hx, -, he⟩ := hface 0 s (by rwa [e0, e1])
      exact ⟨_, ⟨toSimplex ⟨h 0 s, hx⟩, rfl⟩, he⟩
    refine (image_mono (closure_Ioo (zero_ne_one (α := ℝ))).symm.subset).trans ?_
    refine Subset.trans ?_ (closure_minimal hopen hcl)
    exact (hg.mono (closure_Ioo (zero_ne_one (α := ℝ))).subset).image_closure
  -- and it contains both ends of the diagonal
  have hends : (g '' Icc 0 1) ∩ ↑marked = diameter 0 ∩ ↑marked := by
    obtain ⟨hC, he⟩ := hrep
    exact congrArg Arc.ends he
  have hmem : ∀ y : Disc, y ∈ marked → y.val 1 = 0 → y ∈ toDisc '' range (squareMap f) :=
    fun y hy h0 => hsub ((hends.symm ▸ ⟨h0, hy⟩ : y ∈ (g '' Icc 0 1) ∩ ↑marked)).1
  have hne : ∀ y : Disc, ∀ u v : unitInterval, toDisc (u, v) = y → y ∈ marked → y.val 1 = 0 →
      ∃ x, squareMap f x = (u, v) := fun y u v huv hy h0 => by
    obtain ⟨_, ⟨x, rfl⟩, hp⟩ := hmem y hy h0
    exact ⟨x, squareHomeomorph.injective (hp.trans huv.symm)⟩
  have hm : ∀ u v : unitInterval, (u, v) ∈ squareCorners → toDisc (u, v) ∈ marked :=
    fun u v huv => by
      rw [← Finset.mem_coe, coe_marked]
      exact (Surface.MarkedSquare.toDisc_mem_marks_iff _).2 huv
  have hW : toDisc ((0 : unitInterval), 1) ∈ marked ∧ (toDisc ((0 : unitInterval), 1)).val 1 = 0 ∧
      toDisc ((1 : unitInterval), 0) ∈ marked ∧ (toDisc ((1 : unitInterval), 0)).val 1 = 0 :=
    ⟨hm _ _ ⟨Or.inl rfl, Or.inr rfl⟩,
      by simp [Surface.MarkedSquare.toDisc_val_one, sqB, DiscSquare.discY],
      hm _ _ ⟨Or.inr rfl, Or.inl rfl⟩,
      by simp [Surface.MarkedSquare.toDisc_val_one, sqB, DiscSquare.discY]⟩
  have hf : f = 0 ∨ f = 1 := by omega
  rcases hf with e | e
  · obtain ⟨x, hx⟩ := hne _ 0 1 rfl hW.1 hW.2.1
    rw [e] at hx
    have hu := congrArg (fun p : Sq => (p.1 : ℝ)) hx
    have hv := congrArg (fun p : Sq => (p.2 : ℝ)) hx
    simp [squareMap] at hu hv
    obtain ⟨h0, h1, h2, -⟩ := stdSimplex_coords x
    linarith
  · obtain ⟨x, hx⟩ := hne _ 1 0 rfl hW.2.2.1 hW.2.2.2
    rw [e] at hx
    have hu := congrArg (fun p : Sq => (p.1 : ℝ)) hx
    have hv := congrArg (fun p : Sq => (p.2 : ℝ)) hx
    simp [squareMap] at hu hv
    obtain ⟨h0, h1, h2, -⟩ := stdSimplex_coords x
    linarith

/-- The path through both triangles is a crossing sequence of the horizontal diagonal. -/
theorem isCrossingSequence_across : across.IsCrossingSequence (diameterArc 0) := by
  refine ⟨follows_across, fun d c hc => Nat.one_le_iff_ne_zero.2 fun h => ?_⟩
  subst h
  exact not_follows_zero c hc

/-- All crossing sequences of the horizontal diagonal have one crossing. -/
theorem length_eq_one : ∀ (d : ℕ) (c : CrossingPath realisation.triangulation.side d),
    c.IsCrossingSequence (diameterArc 0) → d = 1 := by
  intro d c hc
  refine le_antisymm (hc.2 1 across follows_across) (Nat.one_le_iff_ne_zero.2 fun h => ?_)
  subst h
  exact not_follows_zero c hc.1

/-- The bow into the right triangle follows the path inside it, so the vertical diagonal has a
crossing sequence without crossings. -/
theorem isCrossingSequence_inside : inside.IsCrossingSequence (diameterArc 1) := by
  obtain ⟨hg, hrep, hinj, h0, h1⟩ := bendCurve_spec (fun s => s ^ 2 - s) (by fun_prop)
    (by norm_num) (by norm_num) fun s h h' => ⟨by nlinarith, by nlinarith⟩
  refine ⟨⟨bendCurve fun s => s ^ 2 - s, ![0, 1], fun _ s => ![1 - s, s - s ^ 2, s ^ 2],
    ⟨hg, ?_, by simp, by simp, fun j => ?_, fun j s hs => ?_, finZeroElim⟩, hrep,
    hinj.mono Ico_subset_Icc_self, hinj.mono Ioc_subset_Icc_self, h0, h1⟩, fun _ _ _ => by simp⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    simp
  · refine Continuous.continuousOn (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    obtain ⟨hs0, hs1⟩ : (0 : ℝ) < s ∧ s < 1 := by simpa using hs
    have hpos : ∀ i, 0 < (![1 - s, s - s ^ 2, s ^ 2] : Fin 3 → ℝ) i := fun i => by
      fin_cases i <;> simp <;> nlinarith
    have hx : (![1 - s, s - s ^ 2, s ^ 2] : Fin 3 → ℝ) ∈ idealTriangle := mem_idealTriangle_iff.2
      ⟨fun i => (hpos i).le, by simp, fun i h => by
        have := hpos 0
        have := hpos 1
        have := hpos 2
        fin_cases i <;> simp at h <;>
          first | nlinarith | (rcases h with h | h <;> linarith)⟩
    refine ⟨hx, hpos, ?_⟩
    show toDisc (squareMap 0 (toSimplex ⟨_, hx⟩)) = _
    rw [bendCurve, bend, projIcc_of_mem _ (⟨hs0.le, hs1.le⟩ : s ∈ Icc (0 : ℝ) 1),
      projIcc_of_mem _ (⟨by nlinarith, by nlinarith⟩ : s + (s ^ 2 - s) ∈ Icc (0 : ℝ) 1)]
    refine congrArg toDisc (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;>
      simp [squareMap]

/-- A curve isotopic to the vertical diagonal crosses it once, following the path through both
triangles. -/
theorem follows_down : down.Follows (diameterArc 1) := by
  obtain ⟨hg, hrep, hinj, h0, h1⟩ :=
    bendCurve_spec (fun s => (s - 1 / 2) * (s * (1 - s))) (by fun_prop) (by norm_num)
      (by norm_num) fun s h h' => ⟨by nlinarith [mul_pos h (sub_pos.2 h')],
        by nlinarith [mul_pos h (sub_pos.2 h')]⟩
  let e : ℝ → ℝ := fun s => (s - 1 / 2) * (s * (1 - s))
  let T : Fin 3 → ℝ := fun i => ((i : ℕ) : ℝ) / 2
  let L : Fin 2 → ℝ → Fin 3 → ℝ :=
    ![fun s => ![1 - s, -e s, s + e s], fun s => ![1 - s - e s, s, e s]]
  refine ⟨bendCurve e, T, L, ⟨hg, ?_, by simp [T], by simp [T], fun j => ?_, fun j s hs => ?_,
    fun j => ?_⟩, hrep, hinj.mono Ico_subset_Icc_self, hinj.mono Ioc_subset_Icc_self, h0, h1⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> norm_num [T]
  · refine Continuous.continuousOn (continuous_pi fun i => ?_)
    fin_cases j <;> fin_cases i <;> simp [L, e] <;> fun_prop
  · obtain ⟨hs0, hs1⟩ : T j.castSucc < s ∧ s < T j.succ := hs
    have hs' : 0 < s ∧ s < 1 := by
      fin_cases j <;> norm_num [T] at hs0 hs1 <;> constructor <;> linarith
    have hm := mul_pos hs'.1 (sub_pos.2 hs'.2)
    have hsum : L j s 0 + L j s 1 + L j s 2 = 1 := by
      fin_cases j <;> simp [L] <;> ring
    have hpos : ∀ i, 0 < L j s i := fun i => by
      fin_cases j <;> fin_cases i <;> norm_num [T] at hs0 hs1 <;> simp [L, e] <;> nlinarith
    have hx : L j s ∈ idealTriangle := mem_idealTriangle_iff.2
      ⟨fun i => (hpos i).le, hsum, fun i h => by
        have := hpos 0
        have := hpos 1
        have := hpos 2
        fin_cases i <;> simp at h <;> linarith⟩
    refine ⟨hx, hpos, ?_⟩
    have hv : s + e s ∈ Icc (0 : ℝ) 1 := by
      constructor <;> simp only [e] <;> nlinarith
    show toDisc (squareMap ((![0, 1] : Fin 2 → Fin 2) j) (toSimplex ⟨L j s, hx⟩)) = _
    rw [bendCurve, bend, projIcc_of_mem _ (⟨hs'.1.le, hs'.2.le⟩ : s ∈ Icc (0 : ℝ) 1),
      projIcc_of_mem _ hv]
    refine congrArg toDisc (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;>
      fin_cases j <;> simp [squareMap, L]
  · fin_cases j
    simp [CrossingPath.OnSide, down, L, T, e, show (2 + 2 : Fin 3) = 1 from rfl,
      show (2 + 1 : Fin 3) = 0 from rfl]
    norm_num

/-- This path is no crossing sequence of the vertical diagonal, though a representative runs along
it: another representative stays in one triangle. -/
theorem not_isCrossingSequence_down :
    down.Follows (diameterArc 1) ∧ ¬ down.IsCrossingSequence (diameterArc 1) :=
  ⟨follows_down, fun h => absurd (h.2 0 inside isCrossingSequence_inside.1) (by omega)⟩

/-- So an arc may run along a path that is no crossing sequence of it. -/
theorem exists_follows_not_isCrossingSequence :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (ι : Type)
      (T : ι → Arc (𝓡∂ 2) M) (R : Realisation o T) (d : ℕ)
      (c : CrossingPath R.triangulation.side d) (γ : Arc (𝓡∂ 2) M),
      c.Follows γ ∧ ¬ c.IsCrossingSequence γ :=
  ⟨_, _, _, inferInstance, _, _, _, _, realisation, 1, down, diameterArc 1,
    not_isCrossingSequence_down⟩

/-- The crossings of an arc are the fewest among its own representatives: the vertical diagonal has
a crossing sequence without crossings, the horizontal one a crossing sequence with one. -/
theorem isCrossingSequence_diagonals :
    inside.IsCrossingSequence (diameterArc 1) ∧ across.IsCrossingSequence (diameterArc 0) :=
  ⟨isCrossingSequence_inside, isCrossingSequence_across⟩

/-- Two arcs may have crossing sequences of different lengths. -/
theorem exists_isCrossingSequence_lengths :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (ι : Type)
      (T : ι → Arc (𝓡∂ 2) M) (R : Realisation o T) (c : CrossingPath R.triangulation.side 0)
      (c' : CrossingPath R.triangulation.side 1) (γ γ' : Arc (𝓡∂ 2) M),
      c.IsCrossingSequence γ ∧ c'.IsCrossingSequence γ' :=
  ⟨_, _, _, inferInstance, _, _, _, _, realisation, inside, across, diameterArc 1, diameterArc 0,
    isCrossingSequence_diagonals⟩

/-- A representative may cross more often than the crossing sequence of its arc does. -/
theorem exists_longer_follows :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (ι : Type)
      (T : ι → Arc (𝓡∂ 2) M) (R : Realisation o T) (c : CrossingPath R.triangulation.side 0)
      (c' : CrossingPath R.triangulation.side 1) (γ : Arc (𝓡∂ 2) M),
      c.IsCrossingSequence γ ∧ c'.Follows γ :=
  ⟨_, _, _, inferInstance, _, _, _, _, realisation, inside, down, diameterArc 1,
    isCrossingSequence_inside, follows_down⟩

/-- A path may join two triangles through differently numbered sides. -/
theorem exists_follows_between_triangles :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) 1 S) (_ : T2Space S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (ι : Type)
      (T : ι → Arc (𝓡∂ 2) M) (R : Realisation o T) (c : CrossingPath R.triangulation.side 1)
      (γ : Arc (𝓡∂ 2) M),
      c.Follows γ ∧ c.face 0 ≠ c.face 1 ∧ c.exit 0 ≠ c.entry 0 :=
  ⟨_, _, _, inferInstance, inferInstance, _, _, _, _, realisation, across, diameterArc 0,
    follows_across, show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 3) ≠ 2 by decide⟩

/-- An arc that leaves a triangle does not run along that triangle alone, even one it ends in. -/
theorem exists_last_triangle_not_follows :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (ι : Type)
      (T : ι → Arc (𝓡∂ 2) M) (R : Realisation o T) (c : CrossingPath R.triangulation.side 0)
      (c' : CrossingPath R.triangulation.side 1) (γ : Arc (𝓡∂ 2) M),
      c'.Follows γ ∧ c.face 0 = c'.face 1 ∧ ¬ c.Follows γ :=
  ⟨_, _, _, inferInstance, _, _, _, _, realisation, inside, across, diameterArc 0, follows_across,
    rfl, not_follows_zero inside⟩

/-- A path without crossings does not serve every arc. -/
theorem exists_follows_other_arc :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (ι : Type)
      (T : ι → Arc (𝓡∂ 2) M) (R : Realisation o T) (c : CrossingPath R.triangulation.side 0)
      (γ γ' : Arc (𝓡∂ 2) M), c.Follows γ' ∧ ¬ c.Follows γ :=
  ⟨_, _, _, inferInstance, _, _, _, _, realisation, inside, diameterArc 0, diameterArc 1,
    isCrossingSequence_inside.1, not_follows_zero inside⟩

/-- The midpoint of the side from the vertex `0` to the vertex `1` is on that side and not on the
other two. -/
theorem onSide_midpoint : CrossingPath.OnSide 0 ![1 / 2, 1 / 2, 0] := by
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num

/-- The midpoint is on no other side. -/
theorem not_onSide_midpoint : ¬ CrossingPath.OnSide 1 ![1 / 2, 1 / 2, 0] := fun h => by
  simpa [show (1 + 2 : Fin 3) = 0 from rfl] using h.1

/-- A curve that comes to the inner side of a self-folded triangle and turns back does not cross it.
Here the second half of a circle about the puncture is run through there and back. -/
theorem exists_turned_not_passesThrough :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (ι : Type)
      (T : ι → Arc (𝓡∂ 2) M) (R : Realisation o T) (c : CrossingPath R.triangulation.side 1)
      (g : ℝ → S) (h : Fin 2 → ℝ → Fin 3 → ℝ),
      c.face 0 = c.face 1 ∧ c.PassesThrough g times h ∧
        ¬ c.PassesThrough (fun s => g (max s (1 - s))) times ![fun s => h 1 (1 - s), h 1] := by
  let c : CrossingPath FoldedModel.realisation.triangulation.side 1 :=
    { exists_triangulation := FoldedModel.realisation.triangulation.exists_side_eq
      face := fun _ => (0 : Fin 1)
      exit := ![2]
      entry := ![1]
      label := ![0]
      side_exit := fun j => by fin_cases j; rfl
      side_entry := fun j => by fin_cases j; rfl
      exit_ne_entry := fun j => by fin_cases j; simp; decide
      entry_ne_exit := fun j j' h => by fin_cases j; fin_cases j'; simp at h }
  let g : ℝ → Disc := fun s => point (Real.cos (2 * Real.pi * s) / 2)
    (-Real.sin (2 * Real.pi * s) / 2) (by nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * s)])
  let h : Fin 2 → ℝ → Fin 3 → ℝ :=
    ![fun s => ![1 / 4 + s / 2, 1 / 4 - s / 2, 1 / 2],
      fun s => ![s / 2 - 1 / 4, 3 / 4 - s / 2, 1 / 2]]
  refine ⟨Disc, _, _, inferInstance, _, _, _, _, FoldedModel.realisation, c, g, h, rfl,
    ⟨?_, ?_, by simp [times], by simp [times], fun j => ?_, fun j s hs => ?_, fun j => ?_⟩,
    fun h' => ?_⟩
  · refine Continuous.continuousOn (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _)
    fin_cases i <;> simp <;> fun_prop
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> norm_num [times]
  · refine Continuous.continuousOn (continuous_pi fun i => ?_)
    fin_cases j <;> fin_cases i <;> simp [h] <;> fun_prop
  · obtain ⟨hs0, hs1⟩ : times j.castSucc < s ∧ s < times j.succ := hs
    have hpos : ∀ i, 0 < h j s i := fun i => by
      fin_cases j <;> fin_cases i <;> norm_num [times] at hs0 hs1 <;> simp [h] <;> linarith
    have hx : h j s ∈ idealTriangle := mem_idealTriangle_iff.2
      ⟨fun i => (hpos i).le, by fin_cases j <;> simp [h] <;> ring, fun i e => by
        have h0 := hpos 0
        have h1 := hpos 1
        have h2 := hpos 2
        fin_cases j <;> fin_cases i <;> simp [h] at e h0 h1 h2 <;> linarith⟩
    have hr : h j s 0 + h j s 1 = 1 / 2 := by fin_cases j <;> simp [h] <;> ring
    have ha : FoldedDisc.ang (h j s) = -(2 * Real.pi * s) + (j : ℕ) * (2 * Real.pi) := by
      rw [FoldedDisc.ang, hr]
      fin_cases j <;> simp [h] <;> ring
    refine ⟨hx, hpos, ext_coords (x := FoldedDisc.toDisc (toSimplex ⟨h j s, hx⟩)) ?_ ?_⟩
    · show (h j s 0 + h j s 1) * Real.cos (FoldedDisc.ang (h j s)) = Real.cos (2 * Real.pi * s) / 2
      rw [hr, ha, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
      ring
    · show (h j s 0 + h j s 1) * Real.sin (FoldedDisc.ang (h j s)) = -Real.sin (2 * Real.pi * s) / 2
      rw [hr, ha, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
      ring
  · fin_cases j
    simp [CrossingPath.OnSide, c, h, times, show (2 + 2 : Fin 3) = 1 from rfl,
      show (2 + 1 : Fin 3) = 0 from rfl]
    norm_num
  · have := (h'.2.2.2.2.2.2 0).1.1
    simp [c, h, times, show (2 + 2 : Fin 3) = 1 from rfl] at this
    norm_num at this

/-- A crossing sequence read backwards is a crossing sequence: the direction of the arc is not
part of the arc. -/
theorem isCrossingSequence_reverse {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}
    {R : Realisation o T} {d : ℕ} (c c' : CrossingPath R.triangulation.side d)
    (hface : ∀ i, c'.face i = c.face i.rev) (hexit : ∀ j, c'.exit j = c.entry j.rev)
    (hentry : ∀ j, c'.entry j = c.exit j.rev) {γ : Arc (𝓡∂ 2) M}
    (hc : c.IsCrossingSequence γ) : c'.IsCrossingSequence γ := by
  refine ⟨?_, hc.2⟩
  obtain ⟨g, t, h, ⟨hg, ht, ht0, ht1, hh, hin, hon⟩, hrep, hi, hi', hg0, hg1⟩ := hc.1
  have hflip : ∀ x ∈ Icc (0 : ℝ) 1, 1 - x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have e1 : ∀ j : Fin (d + 1), j.rev.castSucc = j.succ.rev := fun j => Fin.ext (by simp)
  have e2 : ∀ j : Fin (d + 1), j.rev.succ = j.castSucc.rev := fun j => Fin.ext (by simp; omega)
  refine ⟨fun s => g (1 - s), fun i => 1 - t i.rev, fun j s => h j.rev (1 - s),
    ⟨hg.comp (by fun_prop) hflip, fun i j hij => ?_, ?_, ?_, fun j => ?_, fun j s hs => ?_,
      fun j => ?_⟩, ?_, ?_, ?_, by simpa using hg1, by simpa using hg0⟩
  · have := ht (Fin.rev_lt_rev.2 hij)
    simp only
    linarith
  · simp [ht1]
  · simp [ht0]
  · refine (hh j.rev).comp (by fun_prop) fun s hs => ?_
    rw [e1, e2]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · rw [hface]
    refine hin j.rev (1 - s) ?_
    rw [e1, e2]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · obtain ⟨ha, hb⟩ := hon j.rev
    have a1 : j.castSucc.rev = j.rev.succ := Fin.ext (by simp; omega)
    have a2 : j.succ.rev = j.rev.castSucc := Fin.ext (by simp)
    have a3 : (j.castSucc.succ : Fin (d + 2)).rev = j.rev.succ.castSucc := Fin.ext (by simp; omega)
    have a4 : (j.succ.castSucc : Fin (d + 2)).rev = j.rev.castSucc.succ := Fin.ext (by simp; omega)
    simp only [hexit, hentry, a1, a2, a3, a4, sub_sub_cancel]
    exact ⟨hb, ha⟩
  · convert hrep using 1
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, hflip s hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨1 - s, hflip s hs, by simp⟩
  · intro a ha b hb e
    have := hi' (by constructor <;> linarith [ha.1, ha.2] : 1 - a ∈ Ioc (0 : ℝ) 1)
      (by constructor <;> linarith [hb.1, hb.2] : 1 - b ∈ Ioc (0 : ℝ) 1) e
    linarith
  · intro a ha b hb e
    have := hi (by constructor <;> linarith [ha.1, ha.2] : 1 - a ∈ Ico (0 : ℝ) 1)
      (by constructor <;> linarith [hb.1, hb.2] : 1 - b ∈ Ico (0 : ℝ) 1) e
    linarith

/-- The crossing sequences of the horizontal diagonal are the path from left to right and the one
from right to left; each crosses the vertical diagonal alone, so the crossing monomial is the
variable of that diagonal. -/
theorem isCrossingSequence_horizontal_iff :
    ∀ (c : CrossingPath realisation.triangulation.side 1),
      c.IsCrossingSequence (diameterArc 0) ↔
        (c.face = across.face ∧ c.exit = across.exit ∧ c.entry = across.entry) ∨
          (c.face = down.face ∧ c.exit = down.exit ∧ c.entry = down.entry) := by
  intro c
  have key : ∀ (f g : Fin 2) (i j : Fin 3) (l : Fin 1), CutSquare.side f i = Sum.inl l →
      CutSquare.side g j = Sum.inl l → (f, i) ≠ (g, j) →
        (f = 1 ∧ g = 0 ∧ i = 0 ∧ j = 2) ∨ (f = 0 ∧ g = 1 ∧ i = 2 ∧ j = 0) := by
    decide
  constructor
  · intro _
    rcases key _ _ _ _ _ (c.side_exit 0) (c.side_entry 0) (c.exit_ne_entry 0) with
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨funext fun i => by fin_cases i <;> [exact h1; exact h2],
        funext fun j => by fin_cases j; exact h3, funext fun j => by fin_cases j; exact h4⟩
    · exact Or.inr ⟨funext fun i => by fin_cases i <;> [exact h1; exact h2],
        funext fun j => by fin_cases j; exact h3, funext fun j => by fin_cases j; exact h4⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · have e : c = across := by
        obtain ⟨_, _, _, _, l, _, _, _, _⟩ := c
        subst h1 h2 h3
        obtain rfl : l = across.label := funext fun j => Subsingleton.elim (α := Fin 1) _ _
        rfl
      exact e ▸ isCrossingSequence_across
    · refine isCrossingSequence_reverse across c ?_ ?_ ?_ isCrossingSequence_across <;>
        intro i <;> simp only [h1, h2, h3] <;> fin_cases i <;> rfl

/-- Without punctures two consecutive crossings of a path are on different arcs. -/
theorem label_ne_of_boundary {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} [DecidableEq ι] [Fintype ι]
    {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) {d : ℕ}
    (c : CrossingPath R.triangulation.side d) (j j' : Fin d) (hj : (j : ℕ) + 1 = j') :
    c.label j ≠ c.label j' := by
  intro hl
  refine R.not_isFolded_of_boundary hbd (c.label j) ?_
  have e : j'.castSucc = j.succ := Fin.ext (by simp; omega)
  have h1 := c.side_entry j
  have h2 := c.side_exit j'
  rw [e, ← hl] at h2
  rcases (show ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 by decide) _ _
    (c.entry_ne_exit j j' hj) with h | h
  · exact ⟨(c.face j.succ, c.entry j), by rw [mem_foldedCorners]; exact ⟨h1, h ▸ h2⟩⟩
  · exact ⟨(c.face j.succ, c.exit j'), by rw [mem_foldedCorners]; exact ⟨h2, h ▸ h1⟩⟩

/-- Every arc outside a triangulation has a crossing sequence, and each has a crossing. -/
theorem exists_crossing {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} [Finite ι]
    {T : ι → Arc (𝓡∂ 2) M} (R : Realisation o T) (γ : Arc (𝓡∂ 2) M) (hγ : γ ∉ range T) :
    (∃ (d : ℕ) (c : CrossingPath R.triangulation.side d), c.IsCrossingSequence γ) ∧
      ∀ (d : ℕ) (c : CrossingPath R.triangulation.side d), c.IsCrossingSequence γ → 1 ≤ d :=
  ⟨exists_isCrossingSequence hγ, fun _ _ h => h.one_le hγ⟩

/-- The arc winding three times round the annulus crosses its two arcs five times, in turn, and
no representative crosses fewer times: an arc may be crossed again and again. -/
theorem isCrossingSequence_winding :
    WindingArc.path.IsCrossingSequence WindingArc.arc ∧
      ∀ (d : ℕ) (c : CrossingPath AnnulusModel.realisation.triangulation.side d),
        c.IsCrossingSequence WindingArc.arc → d = 5 :=
  ⟨WindingArc.isCrossingSequence, fun _ _ h =>
    le_antisymm (h.2 5 _ WindingArc.follows) (WindingArc.five_le h.1)⟩

/-- **The crossed arcs belong to the arc**: the two triangles of the annulus have both arcs in
common, but the winding arc runs along no path that crosses them in the other order. -/
theorem label_winding : ∀ c : CrossingPath AnnulusModel.realisation.triangulation.side 5,
    c.Follows WindingArc.arc → c.label = ![0, 1, 0, 1, 0] :=
  fun _ h => WindingArc.label_eq h

/-- The six triangles of the winding arc, joined through the other arc each time. -/
def otherPath : CrossingPath AnnulusModel.realisation.triangulation.side 5 where
  exists_triangulation := AnnulusModel.realisation.triangulation.exists_side_eq
  face := WindingArc.path.face
  exit := ![2, 2, 2, 2, 2]
  entry := ![0, 1, 0, 1, 0]
  label := ![1, 0, 1, 0, 1]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> decide
  entry_ne_exit j j' _ := by fin_cases j <;> fin_cases j' <;> decide

/-- The triangles do not determine the path: an arc need not run along every path through the same
triangles. -/
theorem exists_same_triangles_not_follows :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (ι : Type)
      (T : ι → Arc (𝓡∂ 2) M) (R : Realisation o T) (d : ℕ)
      (c c' : CrossingPath R.triangulation.side d) (γ : Arc (𝓡∂ 2) M),
      c.face = c'.face ∧ c.Follows γ ∧ ¬ c'.Follows γ :=
  ⟨_, _, _, inferInstance, _, _, _, _, AnnulusModel.realisation, 5, WindingArc.path, otherPath,
    WindingArc.arc, rfl, WindingArc.follows, fun h =>
      absurd (congrFun (label_winding otherPath h) 0) (show (1 : Fin 2) ≠ 0 by decide)⟩

/-- A curve determines the sides through which it passes. -/
theorem sides_eq_of_passesThrough : ∀ {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type} {T : ι → Arc (𝓡∂ 2) M}
    {R : Realisation o T} {d : ℕ} (c c' : CrossingPath R.triangulation.side d) (g : ℝ → S)
    (t : Fin (d + 2) → ℝ) (h h' : Fin (d + 1) → ℝ → Fin 3 → ℝ), c.PassesThrough g t h →
      c'.PassesThrough g t h' → c.exit = c'.exit ∧ c.entry = c'.entry := by
  intro S _ _ _ o M ι T R d c c' g t h h' ⟨_, ht, _, _, hh, hf, hs⟩ ⟨_, _, _, _, hh', hf', hs'⟩
  have key : ∀ j, EqOn (h j) (h' j) (Icc (t j.castSucc) (t j.succ)) := fun j => by
    refine EqOn.of_subset_closure (s := Ioo (t j.castSucc) (t j.succ)) (fun s hs => ?_) (hh j)
      (hh' j) Ioo_subset_Icc_self (closure_Ioo (ht Fin.castSucc_lt_succ).ne).ge
    obtain ⟨hx, hp, e⟩ := hf j s hs
    obtain ⟨hx', hp', e'⟩ := hf' j s hs
    rcases R.triangulation.faceMap_eq_faceMap_iff.1 (Subtype.ext (e.trans e'.symm)) with
      ⟨-, h⟩ | ⟨k, l, -, -, hk, -⟩
    · exact congrArg Subtype.val h
    · exact absurd hk (hp _).ne'
  have side : ∀ (k l : Fin 3) (x : Fin 3 → ℝ), CrossingPath.OnSide k x →
      CrossingPath.OnSide l x → k = l := by
    rintro k l x ⟨z, p, q⟩ ⟨z', p', q'⟩
    fin_cases k <;> fin_cases l <;> simp at z p q z' p' q' ⊢ <;> linarith
  constructor <;> funext j
  · have e := key j.castSucc (right_mem_Icc.2 (ht Fin.castSucc_lt_succ).le)
    exact side _ _ _ (hs j).1 (e ▸ (hs' j).1)
  · have e := key j.succ (left_mem_Icc.2 (ht Fin.castSucc_lt_succ).le)
    exact side _ _ _ (hs j).2 (e ▸ (hs' j).2)

/-- The crossed arcs alternate, and the crossing monomial of the winding arc is `x₀³ x₁²`. -/
theorem winding_monomial {A : Type*} [CommMonoid A] (x : Fin 2 → A) :
    WindingArc.path.label = ![0, 1, 0, 1, 0] ∧
      ∏ j, x (WindingArc.path.label j) = x 0 ^ 3 * x 1 ^ 2 := by
  refine ⟨rfl, ?_⟩
  simp only [show WindingArc.path.label = ![0, 1, 0, 1, 0] from rfl, Fin.prod_univ_five]
  simp [pow_succ]
  ac_rfl

/-- **Loops have crossings too**, and an arc crosses the radius of a self-folded triangle inside
that triangle: a loop of the punctured digon does both. -/
theorem exists_loop_isCrossingSequence :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (ι : Type)
      (T : ι → Arc (𝓡∂ 2) M) (R : Realisation o T) (d : ℕ)
      (c : CrossingPath R.triangulation.side d) (γ : Arc (𝓡∂ 2) M) (x : S),
      γ.ends = {x} ∧ c.IsCrossingSequence γ ∧ ∃ j : Fin d, c.face j.castSucc = c.face j.succ :=
  have ⟨d, c, h⟩ := DigonModel.exists_isCrossingSequence_eastLoop
  have ⟨j, _, hj⟩ := DigonModel.exists_label_eq_zero h.1
  ⟨_, _, _, inferInstance, _, _, _, _, DigonModel.realisation, d, c, DigonModel.eastLoop,
    SquareModel.east, DigonModel.ends_eastLoop, h, j, hj⟩

/-- Between two crossings a curve meets no side of a triangle: it crosses the arcs of the
triangulation only at the times of the crossings. -/
theorem notMem_side_of_passesThrough : ∀ {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type} {T : ι → Arc (𝓡∂ 2) M}
    {R : Realisation o T} {d : ℕ} (c : CrossingPath R.triangulation.side d) (g : ℝ → S)
    (t : Fin (d + 2) → ℝ) (h : Fin (d + 1) → ℝ → Fin 3 → ℝ), c.PassesThrough g t h →
    ∀ (j : Fin (d + 1)), ∀ s ∈ Ioo (t j.castSucc) (t j.succ), ∀ (f : Fin R.faceCount)
      (x : idealTriangle) (i : Fin 3), x.1 i = 0 → (R.triangulation.faceMap f x).1 ≠ g s :=
  fun _ _ _ _ hc _ _ hs f _ _ hx => hc.faceMap_ne hs f hx

/-- A curve that passes from one triangle into the next is at some time on the side between
them. -/
theorem exists_mem_side_of_passesThrough : ∀ {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type} {T : ι → Arc (𝓡∂ 2) M}
    {R : Realisation o T} {d : ℕ} (c : CrossingPath R.triangulation.side d) (g : ℝ → S)
    (t : Fin (d + 2) → ℝ) (h : Fin (d + 1) → ℝ → Fin 3 → ℝ), c.PassesThrough g t h → ∀ j : Fin d,
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ x y : idealTriangle, x.1 (c.exit j + 2) = 0 ∧
      y.1 (c.entry j + 2) = 0 ∧ (R.triangulation.faceMap (c.face j.castSucc) x).1 = g s ∧
      (R.triangulation.faceMap (c.face j.succ) y).1 = g s :=
  fun _ _ _ _ hc j => hc.exists_faceMap_eq j

/-- A corner is on none of the open sides. -/
theorem not_onSide_corner : ∀ k i : Fin 3, ¬ CrossingPath.OnSide k (Pi.single i 1) := by
  rintro k i ⟨h0, h1, h2⟩
  fin_cases k <;> fin_cases i <;> simp at h0 h1 h2

/-- An arc of the triangulation passes through no path: it runs along a side. -/
theorem exists_side_not_passesThrough :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (ι : Type)
      (T : ι → Arc (𝓡∂ 2) M) (R : Realisation o T) (f : Fin R.faceCount) (g : ℝ → S),
      ContinuousOn g (Icc 0 1) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, ∃ hx : ![1 - s, 0, s] ∈ idealTriangle,
          (R.triangulation.faceMap f ⟨_, hx⟩).1 = g s) ∧
        ∀ (d : ℕ) (c : CrossingPath R.triangulation.side d) (t : Fin (d + 2) → ℝ)
          (h : Fin (d + 1) → ℝ → Fin 3 → ℝ), ¬ c.PassesThrough g t h := by
  obtain ⟨hg, -⟩ := bendCurve_spec (fun _ => 0) (by fun_prop) rfl rfl fun s h h' => by simp [h, h']
  have key (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : ∃ hx : ![1 - s, 0, s] ∈ idealTriangle,
      (realisation.triangulation.faceMap (0 : Fin 2) ⟨_, hx⟩).1 = bendCurve (fun _ => 0) s := by
    have hx : (![1 - s, 0, s] : Fin 3 → ℝ) ∈ idealTriangle := by
      refine mem_idealTriangle_iff.2 ⟨fun i => ?_, by simp, fun i e => ?_⟩
      · fin_cases i <;> simp <;> linarith [hs.1, hs.2]
      · fin_cases i <;> simp at e <;> linarith [hs.1, hs.2]
    refine ⟨hx, ?_⟩
    show toDisc (squareMap 0 (toSimplex ⟨_, hx⟩)) = _
    rw [bendCurve, bend, projIcc_of_mem _ (⟨hs.1.le, hs.2.le⟩ : s ∈ Icc (0 : ℝ) 1)]
    refine congrArg toDisc (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;>
      simp [squareMap, projIcc_of_mem _ (⟨hs.1.le, hs.2.le⟩ : s ∈ Icc (0 : ℝ) 1)]
  refine ⟨_, _, _, inferInstance, _, _, _, _, realisation, (0 : Fin 2), bendCurve fun _ => 0, hg,
    key, fun d c t h hc => ?_⟩
  obtain ⟨s, hs⟩ := exists_between (hc.2.1 (Fin.castSucc_lt_succ (i := (0 : Fin (d + 1)))))
  obtain ⟨hx, e⟩ := key s ⟨hc.2.2.1.ge.trans_lt hs.1,
    hs.2.trans_le (hc.2.2.2.1 ▸ hc.2.1.monotone (Fin.le_last _))⟩
  exact hc.faceMap_ne hs _ (i := 1) rfl e

/-- A curve that passes from one triangle into the next does not jump: with another value at the
time of the crossing it passes no longer. -/
theorem exists_jump_not_passesThrough :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (ι : Type)
      (T : ι → Arc (𝓡∂ 2) M) (R : Realisation o T) (c : CrossingPath R.triangulation.side 1)
      (g : ℝ → S) (t : Fin 3 → ℝ) (h : Fin 2 → ℝ → Fin 3 → ℝ) (x : S),
      c.PassesThrough g t h ∧ ¬ c.PassesThrough (Function.update g (t 1) x) t h := by
  refine ⟨_, _, _, inferInstance, _, _, _, _, realisation, across, horizontal, times, lift,
    horizontal 0, passesThrough_across, fun h => ?_⟩
  obtain ⟨hg, -, hinj, -⟩ := horizontal_spec
  have ht : times 1 = 1 / 2 := by norm_num [times]
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have e : EqOn (Function.update horizontal (times 1) (horizontal 0)) horizontal
      (Icc 0 (1 / 2)) := by
    refine EqOn.of_subset_closure (s := Ico 0 (1 / 2)) (fun s hs => ?_) (h.1.mono hsub)
      (hg.mono hsub) Ico_subset_Icc_self (closure_Ico (by norm_num)).ge
    rw [Function.update_of_ne (ht ▸ hs.2.ne)]
  have := e (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2))
  rw [ht, Function.update_self] at this
  have := hinj (by norm_num) (by norm_num) this
  norm_num at this

/-- What is left of a curve after it has left a triangle for good does not pass through that
triangle: the second half of the horizontal diagonal passes through no two triangles. -/
theorem exists_half_not_passesThrough :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (ι : Type)
      (T : ι → Arc (𝓡∂ 2) M) (R : Realisation o T) (c : CrossingPath R.triangulation.side 1)
      (g : ℝ → S) (h : Fin 2 → ℝ → Fin 3 → ℝ), c.PassesThrough g ![0, 1 / 2, 1] h ∧
        ∀ (t : Fin 3 → ℝ) (h' : Fin 2 → ℝ → Fin 3 → ℝ),
          ¬ c.PassesThrough (fun s => g ((1 + s) / 2)) t h' := by
  have e : times = ![0, 1 / 2, 1] := by
    ext i
    fin_cases i <;> norm_num [times]
  refine ⟨_, _, _, inferInstance, _, _, _, _, realisation, across, horizontal, lift,
    e ▸ passesThrough_across, fun t h' h => ?_⟩
  obtain ⟨s, hs⟩ := exists_between (h.2.1 (Fin.castSucc_lt_succ (i := (0 : Fin 2))))
  have h0 : 0 < s := h.2.2.1.ge.trans_lt hs.1
  have h1 : s < 1 := hs.2.trans (h.2.2.2.1 ▸ h.2.1 (by decide))
  obtain ⟨hx, hp, e1⟩ := h.2.2.2.2.2.1 0 s hs
  obtain ⟨hy, hq, e2⟩ := passesThrough_across.2.2.2.2.2.1 1 ((1 + s) / 2)
    ⟨by norm_num [times]; linarith, by norm_num [times]; linarith⟩
  rcases realisation.triangulation.faceMap_eq_faceMap_iff.1 (Subtype.ext (e1.trans e2.symm)) with
    ⟨h, -⟩ | ⟨k, l, -, -, hk, -⟩
  · exact absurd h (by decide : (1 : Fin 2) ≠ 0)
  · exact absurd hk (hp _).ne'

end MarkedSurface.CrossingTest

end
