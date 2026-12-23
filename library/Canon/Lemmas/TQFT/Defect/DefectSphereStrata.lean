/-
The strata of the cylinder over the sphere with two points and two edges.
-/
import Canon.Lemmas.TQFT.Defect.DefectSphere

/-!
# The strata of the cylinder over the sphere

* `DefectSphere.strataOfDim_cylinder_one`, `..._two`, `..._three`: two lines, two walls and two
  bulk strata.
* `DefectSphere.isFolding_line`, `DefectSphere.isSourceTarget_wall`: the incidences between them.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped Manifold OnePoint

noncomputable section

namespace OrientedStratified

namespace Stratification

theorem strataOfDim_eq_pair {X : Type*} [TopologicalSpace X] {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ}
    {S : Stratification C n X} {j : ℕ} {A B U V : Set X} (hS : S.stratum j = A ∪ B)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) (hA : A ⊆ U) (hB : B ⊆ V)
    (hA' : IsPreconnected A) (hB' : IsPreconnected B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    S.strataOfDim j = {A, B} := by
  have key : ∀ x ∈ A ∪ B, (x ∈ A → connectedComponentIn (S.stratum j) x = A) ∧
      (x ∈ B → connectedComponentIn (S.stratum j) x = B) := by
    intro x hx
    have hsub : connectedComponentIn (S.stratum j) x ⊆ A ∪ B :=
      hS ▸ connectedComponentIn_subset _ _
    have hxc := mem_connectedComponentIn (hS.symm ▸ hx : x ∈ S.stratum j)
    refine ⟨fun hxA => Subset.antisymm (fun y hy => ?_)
      (hA'.subset_connectedComponentIn hxA (hS ▸ subset_union_left)), fun hxB =>
      Subset.antisymm (fun y hy => ?_)
      (hB'.subset_connectedComponentIn hxB (hS ▸ subset_union_right))⟩
    · have := isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV
        (hsub.trans (union_subset_union hA hB)) ⟨x, hxc, hA hxA⟩ hy
      exact (hsub hy).resolve_right fun h => hUV.le_bot ⟨this, hB h⟩
    · have := isPreconnected_connectedComponentIn.subset_right_of_subset_union hU hV hUV
        (hsub.trans (union_subset_union hA hB)) ⟨x, hxc, hB hxB⟩ hy
      exact (hsub hy).resolve_left fun h => hUV.le_bot ⟨hA h, this⟩
  refine Set.ext fun T => ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [hS] at hx
    exact hx.imp (key x hx |>.1) (key x hx |>.2)
  · rintro (rfl | rfl)
    · obtain ⟨x, hx⟩ := hAne
      exact ⟨x, hS.symm ▸ Or.inl hx, ((key x (.inl hx)).1 hx).symm⟩
    · obtain ⟨x, hx⟩ := hBne
      exact ⟨x, hS.symm ▸ Or.inr hx, ((key x (.inr hx)).2 hx).symm⟩

end Stratification

theorem Cylinder.strataOfDim_succ {n : ℕ} (M : Mfd n) (j : ℕ) :
    (Cylinder.strat M).strataOfDim (j + 1) =
      (fun T => T ×ˢ (univ : Set unitInterval)) '' M.strat.strataOfDim j := by
  refine Subset.antisymm ?_ (image_subset_iff.2 fun T hT => Cylinder.prod_mem_strataOfDim M hT)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨i, hi, hpi⟩ := (Cylinder.mem_stratum_iff M _ _).1 hp
  obtain rfl := Nat.succ_injective hi
  refine ⟨connectedComponentIn (M.strat.stratum j) p.1, ⟨p.1, hpi, rfl⟩, ?_⟩
  exact Stratification.eq_of_mem_strataOfDim (Cylinder.prod_mem_strataOfDim M ⟨p.1, hpi, rfl⟩)
    (Stratification.mem_strataOfDim hp)
    (show p ∈ connectedComponentIn (M.strat.stratum j) p.1 ×ˢ univ from
      ⟨mem_connectedComponentIn hpi, trivial⟩) (mem_connectedComponentIn hp)

namespace DefectSphere

open PlanePiece Stratification

variable (c c' a b : ℤˣ)

/-- The edge along the positive (`true`) or negative (`false`) real axis. -/
def edge : Bool → Set (OnePoint ℂ)
  | true => (↑) '' {z : ℂ | z.im = 0 ∧ 0 < z.re}
  | false => (↑) '' {z : ℂ | z.im = 0 ∧ z.re < 0}

/-- The northern (`true`) or southern (`false`) hemisphere. -/
def hemisphere : Bool → Set (OnePoint ℂ)
  | true => (↑) '' {z : ℂ | 0 < z.im}
  | false => (↑) '' {z : ℂ | z.im < 0}

/-- The point at `0` (`true`) or at `∞` (`false`). -/
def pole : Bool → Set (OnePoint ℂ)
  | true => {((0 : ℂ) : OnePoint ℂ)}
  | false => {∞}

theorem infty_mem_stratum_zero : ∞ ∈ (strat c c' a b).stratum 0 := by
  have := (stratum_incl c c' a b true 0 0).2 (mem_zero_iff.2 rfl)
  simpa [incl, flipFun_zero] using this

theorem coe_mem_stratum (j : ℕ) (z : ℂ) :
    (z : OnePoint ℂ) ∈ (strat c c' a b).stratum j ↔ z ∈ stratumOf PlanePiece.skeleton j :=
  stratum_incl c c' a b false j z

theorem stratum_succ (j : ℕ) :
    (strat c c' a b).stratum (j + 1) = (↑) '' stratumOf PlanePiece.skeleton (j + 1) := by
  ext w
  induction w using OnePoint.rec with
  | infty =>
    refine iff_of_false (fun h => absurd ((strat c c' a b).stratum_unique h
      (infty_mem_stratum_zero c c' a b)) (by omega)) ?_
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  | coe z =>
    rw [coe_mem_stratum, OnePoint.coe_injective.mem_set_image]

theorem strataOfDim_zero : (strat c c' a b).strataOfDim 0 = {pole true, pole false} := by
  let U : Set (OnePoint ℂ) := (↑) '' Metric.ball (0 : ℂ) 1
  let V : Set (OnePoint ℂ) := incl true '' Metric.ball (0 : ℂ) 1
  refine strataOfDim_eq_pair (U := U) (V := V) ?_ (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)
    ((isOpenEmbedding_incl true).isOpenMap _ Metric.isOpen_ball) ?_
    (singleton_subset_iff.2 ⟨0, by simp, rfl⟩) (singleton_subset_iff.2 ⟨0, by simp, flipFun_zero⟩)
    isPreconnected_singleton isPreconnected_singleton (singleton_nonempty _) (singleton_nonempty _)
  · ext w
    induction w using OnePoint.rec with
    | infty => exact iff_of_true (infty_mem_stratum_zero c c' a b) (Or.inr rfl)
    | coe z =>
      refine (coe_mem_stratum c c' a b 0 z).trans (mem_zero_iff.trans ⟨fun h => .inl (h ▸ rfl), ?_⟩)
      rintro (h | h)
      · exact OnePoint.coe_injective h
      · exact absurd h (OnePoint.coe_ne_infty z)
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    rw [mem_ball_zero_iff] at hz hw
    by_cases hw0 : w = 0
    · rw [hw0] at hwz
      exact OnePoint.coe_ne_infty z (hwz.symm.trans flipFun_zero)
    · have h : w⁻¹ = z := OnePoint.coe_injective ((flipFun_coe hw0).symm.trans hwz)
      rw [← h, norm_inv] at hz
      nlinarith [mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0), norm_pos_iff.2 hw0,
        inv_pos.2 (norm_pos_iff.2 hw0)]

theorem strataOfDim_one : (strat c c' a b).strataOfDim 1 = {edge true, edge false} := by
  refine strataOfDim_eq_pair (U := (↑) '' {z : ℂ | 0 < z.re}) (V := (↑) '' {z : ℂ | z.re < 0}) ?_
    (OnePoint.isOpen_image_coe.2 (isOpen_lt continuous_const Complex.continuous_re))
    (OnePoint.isOpen_image_coe.2 (isOpen_lt Complex.continuous_re continuous_const)) ?_
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz.2, rfl⟩)
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz.2, rfl⟩) ?_ ?_
    ⟨_, (1 : ℂ), by simp, rfl⟩ ⟨_, (-1 : ℂ), by simp, rfl⟩
  · rw [show (strat c c' a b).stratum 1 = _ from stratum_succ c c' a b 0]
    refine Eq.trans (congrArg _ (Set.ext fun z => ?_)) (image_union _ _ _)
    refine mem_one_iff.trans ⟨fun h => (lt_or_gt_of_ne h.2).elim (fun h' => .inr ⟨h.1, h'⟩)
      fun h' => .inl ⟨h.1, h'⟩, ?_⟩
    rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    exacts [⟨h, h'.ne'⟩, ⟨h, h'.ne⟩]
  · refine disjoint_image_of_injective OnePoint.coe_injective (disjoint_left.2 fun z h h' => ?_)
    exact lt_asymm (show (0 : ℝ) < z.re from h) h'
  all_goals
    refine IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn
    refine Convex.isPreconnected ?_
  · exact Convex.inter (fun z hz w hw s t _ _ _ => by
      show ((s • z + t • w : ℂ)).im = 0
      simp [show z.im = 0 from hz, show w.im = 0 from hw]) (convex_halfSpace_re_gt 0)
  · exact Convex.inter (fun z hz w hw s t _ _ _ => by
      show ((s • z + t • w : ℂ)).im = 0
      simp [show z.im = 0 from hz, show w.im = 0 from hw]) (convex_halfSpace_re_lt 0)

theorem strataOfDim_two :
    (strat c c' a b).strataOfDim 2 = {hemisphere true, hemisphere false} := by
  refine strataOfDim_eq_pair (U := hemisphere true) (V := hemisphere false) ?_
    (OnePoint.isOpen_image_coe.2 (isOpen_lt continuous_const Complex.continuous_im))
    (OnePoint.isOpen_image_coe.2 (isOpen_lt Complex.continuous_im continuous_const)) ?_
    Subset.rfl Subset.rfl ((convex_halfSpace_im_gt 0).isPreconnected.image _
      OnePoint.continuous_coe.continuousOn) ((convex_halfSpace_im_lt 0).isPreconnected.image _
      OnePoint.continuous_coe.continuousOn)
    ⟨_, Complex.I, by simp, rfl⟩ ⟨_, -Complex.I, by simp, rfl⟩
  · rw [show (strat c c' a b).stratum 2 = _ from stratum_succ c c' a b 1]
    refine Eq.trans (congrArg _ (Set.ext fun z => ?_)) (image_union _ _ _)
    refine mem_two_iff.trans ⟨fun h => (lt_or_gt_of_ne h).symm, ?_⟩
    rintro (h | h)
    exacts [ne_of_gt h, ne_of_lt h]
  · refine disjoint_image_of_injective OnePoint.coe_injective (disjoint_left.2 fun z h h' => ?_)
    exact lt_asymm (show (0 : ℝ) < z.im from h) h'

/-- The wall over an edge. -/
def wall (k : Bool) : Set (OnePoint ℂ × unitInterval) := edge k ×ˢ univ

/-- The bulk stratum over a hemisphere. -/
def bulk (k : Bool) : Set (OnePoint ℂ × unitInterval) := hemisphere k ×ˢ univ

/-- The line over a point. -/
def line (k : Bool) : Set (OnePoint ℂ × unitInterval) := pole k ×ˢ univ

theorem strataOfDim_cylinder_one :
    (Bord.cylinder (sphere c c' a b)).strat.strataOfDim 1 = {line true, line false} := by
  show (Cylinder.strat (sphere c c' a b).toMfd).strataOfDim (0 + 1) = _
  rw [Cylinder.strataOfDim_succ]
  erw [strataOfDim_zero c c' a b]
  exact image_pair _ _ _

theorem strataOfDim_cylinder_two :
    (Bord.cylinder (sphere c c' a b)).strat.strataOfDim 2 = {wall true, wall false} := by
  show (Cylinder.strat (sphere c c' a b).toMfd).strataOfDim (1 + 1) = _
  rw [Cylinder.strataOfDim_succ]
  erw [strataOfDim_one c c' a b]
  exact image_pair _ _ _

theorem strataOfDim_cylinder_three :
    (Bord.cylinder (sphere c c' a b)).strat.strataOfDim 3 = {bulk true, bulk false} := by
  show (Cylinder.strat (sphere c c' a b).toMfd).strataOfDim (2 + 1) = _
  rw [Cylinder.strataOfDim_succ]
  erw [strataOfDim_two c c' a b]
  exact image_pair _ _ _

theorem slabIncl_fst (i k : Bool) (p : ℂ × (Ici 0 : Set ℝ)) :
    (slabIncl c c' a b i k p).1 = incl k p.1 := by
  cases i <;> rfl

theorem incl_mem_edge (k : Bool) {z : ℂ} (α : Fin 2) (hz : z.im = 0)
    (hα : if α = 0 then 0 < z.re else z.re < 0) : incl k z ∈ edge (α = 0 : Bool) := by
  have hz0 : z ≠ 0 := fun h => by
    subst h
    split_ifs at hα <;> simp at hα
  cases k
  · fin_cases α <;> exact ⟨z, ⟨hz, by simpa using hα⟩, rfl⟩
  · show flipFun (z : OnePoint ℂ) ∈ _
    rw [flipFun_coe hz0]
    have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
    fin_cases α <;>
      refine ⟨z⁻¹, ⟨inv_im_eq_zero_iff.2 hz, ?_⟩, rfl⟩
    · simpa [Complex.inv_re, hn] using hα
    · simpa [Complex.inv_re, div_neg_iff, hn, hn.le.not_gt] using hα

theorem sheet_coords_iff {v : Fin 3 → ℝ} (α : Fin 2) (h : OnPage α v) :
    (if α = 0 then 0 < v 0 else v 0 < 0) ∧ v 1 = 0 := by
  fin_cases α
  · simpa using onPage_two_zero.1 h
  · simpa using onPage_two_one.1 h

theorem exists_starChart_pole (k : Bool) :
    ∃ e : OpenPartialHomeomorph (OnePoint ℂ × unitInterval) (SignedModel (halfSpace 3)),
      (Bord.cylinder (sphere c c' a b)).strat.IsStarChart (slabSigns c c' a b false k).1
        (slabSigns c c' a b false k).2 (slabIncl c c' a b false k slabBase) e ∧
      e.source = range (slabIncl c c' a b false k) ∧
      ∀ p, coords e (slabIncl c c' a b false k p) = ![p.1.re, p.1.im, (p.2 : ℝ)] := by
  have hne : Nonempty (ℂ × (Ici 0 : Set ℝ)) := ⟨slabBase⟩
  have hstar : (slab c c' a b false k).IsStarChart (slabSigns c c' a b false k).1
      (slabSigns c c' a b false k).2 slabBase slabChart := by
    cases k
    · exact isStarChart_slab c a b
    · simpa [slab, piece, slabSigns] using isStarChart_slab c' (-a) (-b)
  refine ⟨moveChart (isOpenEmbedding_slabIncl c c' a b false k) slabChart,
    hstar.transfer _ (isOrientedIsoAt_slabIncl c c' a b false k), Set.ext fun y => ?_, fun p => ?_⟩
  · exact (mem_moveChart_source _).trans
      ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, ⟨⟨trivial, trivial⟩, trivial⟩, hx⟩⟩
  · rw [coords, moveChart_apply]
    exact coords_slabChart p

theorem isFolding_line (k : Bool) :
    (Bord.cylinder (sphere c c' a b)).strat.IsFolding (line (!k))
      (.inr (loopWord (slabSigns c c' a b false k).1 (slabSigns c c' a b false k).2
        fun α => wall (α = 0 : Bool))) := by
  obtain ⟨e, he, hsrc, hco⟩ := exists_starChart_pole c c' a b k
  refine ⟨by
      rw [strataOfDim_cylinder_one]
      cases k
      · exact Or.inl rfl
      · exact Or.inr rfl, slabIncl c c' a b false k slabBase,
    ?_, 2, _, _, e, he, .inr ⟨two_ne_zero, _, fun α => ?_, rfl, ?_⟩⟩
  · refine ⟨?_, trivial⟩
    rw [slabIncl_fst]
    cases k
    · rfl
    · exact flipFun_zero
  · rw [strataOfDim_cylinder_two]
    fin_cases α
    · exact Or.inl rfl
    · exact Or.inr rfl
  · filter_upwards [e.open_source.mem_nhds he.mem_source] with y hy α hα
    rw [hsrc] at hy
    obtain ⟨p, rfl⟩ := hy
    erw [hco] at hα
    obtain ⟨h0, h1⟩ := sheet_coords_iff α hα
    refine ⟨?_, trivial⟩
    rw [slabIncl_fst]
    exact incl_mem_edge k α (by simpa using h1) (by simpa using h0)

theorem isSourceTarget_wall (k : Bool) :
    (Bord.cylinder (sphere c c' a b)).strat.IsSourceTarget
      (if k then a else b) (wall k) (bulk true) (bulk false) := by
  obtain ⟨e, he, hsrc, hco⟩ := exists_starChart_pole c c' a b false
  let p : ℂ × (Ici 0 : Set ℝ) := (if k then 1 else -1, halfLineZero)
  let y := slabIncl c c' a b false false p
  let m : ℤ := if k then 0 else 1
  have hy : y ∈ e.source := hsrc.symm ▸ mem_range_self p
  have hym : Book.OnPageAt 2 m (coords e y) := by
    erw [hco]
    have h := Book.onPageAt_polar (p := 2) two_pos m one_pos (0 : ℝ)
    have : Book.polar 1 (Book.pageAt 2 m) 0 = ![p.1.re, p.1.im, (p.2 : ℝ)] := by
      cases k <;>
        simp [p, m, Book.polar, Book.pageAt, halfLineZero]
    rwa [this] at h
  obtain ⟨e', he', hco'⟩ := he.exists_wallChart two_pos m hy hym
  have hyT : y ∈ wall k := by
    refine ⟨?_, trivial⟩
    rw [slabIncl_fst]
    have := incl_mem_edge false (if k then 0 else 1 : Fin 2) (z := p.1) (by cases k <;> simp [p])
      (by cases k <;> simp [p])
    cases k <;> simpa using this
  have hT : wall k ∈ (Bord.cylinder (sphere c c' a b)).strat.strataOfDim 2 := by
    rw [strataOfDim_cylinder_two]
    cases k
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hB : ∀ j, bulk j ∈ (Bord.cylinder (sphere c c' a b)).strat.strataOfDim 3 := fun j => by
    rw [strataOfDim_cylinder_three]
    cases j
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hside : ∀ᶠ z in 𝓝 y, (coords e' z 0 < 0 → z ∈ bulk k) ∧
      (0 < coords e' z 0 → z ∈ bulk (!k)) := by
    filter_upwards [e.open_source.mem_nhds hy] with z hz
    rw [hsrc] at hz
    obtain ⟨q, rfl⟩ := hz
    erw [hco', hco, Book.toWall_apply_zero]
    constructor <;> intro h <;> refine ⟨?_, trivial⟩ <;> rw [slabIncl_fst] <;>
      cases k <;>
      simp [m, Book.pageAt, Book.rot] at h <;>
      exact ⟨q.1, by simpa using h, rfl⟩
  have hst : (Bord.cylinder (sphere c c' a b)).strat.IsSourceTarget
      ((slabSigns c c' a b false false).1 (Book.index two_pos m)) (wall k) (bulk k) (bulk (!k)) :=
    ⟨hT, hB _, hB _, y, hyT, e', he', hside⟩
  cases k
  · have hi : Book.index two_pos m = (1 : Fin 2) := by decide
    rw [hi] at hst
    exact isSourceTarget_neg_iff.1 hst
  · have hi : Book.index two_pos m = (0 : Fin 2) := by decide
    rw [hi] at hst
    exact hst

end DefectSphere

end OrientedStratified
