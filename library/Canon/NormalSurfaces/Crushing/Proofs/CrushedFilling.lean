/-
A gluing with signs as a filling of its cores.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.Extension
import Canon.Lemmas.NormalSurfaces.Crushing.CornerCaps
import Canon.Lemmas.Topology.ConvexCuts
import Canon.NormalSurfaces.BallJoins.Proofs.Union

/-!
# A gluing with signs as a filling

The space of a gluing with signs is filled from the cores of its tetrahedra by one handle along
each edge and one cap at each vertex.

## Main definitions

* `NormalSurfaces.EdgeColumn.part`: the points of a column with parameters in a given set.
* `NormalSurfaces.crushedFilling`: the filling.

## Main results

* `NormalSurfaces.isConeOn_crushedFilling`: the regions are cones on their rims.
* `NormalSurfaces.iUnion_strip_crushedFilling`, `NormalSurfaces.horizontal_crushedFilling`: the
  strips and the horizontal part read in the tetrahedra.
-/

open Function Metric Set Topology TetrahedralGluing
open scoped unitInterval

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {μ : τ → ZMod 2} {hμ : IsSigning g μ}

/-- The points of a column whose parameters lie in a set. -/
def EdgeColumn.part (i : EdgeColumn hμ) (S : Set Wedge) : Set g.space :=
  {z | ∃ j < i.length, ∃ p ∈ S, i.point j p = z}

/-- The parameters at the distance of the core. -/
def outerWedge : Set Wedge := {p | (p.1 : ℝ) = 1}

/-- The parameters at an end. -/
def endWedge (b : Bool) : Set Wedge := {p | (p.2.2 : ℝ) = if b then 1 else -1}

variable [Finite τ]

omit [Finite τ] in
/-- A point of a column lies in a core exactly at full distance from the edge. -/
theorem EdgeColumn.point_mem_crushedRegion (i : EdgeColumn hμ) (j : ℕ) (p : Wedge) :
    i.point j p ∈ crushedRegion g ↔ p ∈ outerWedge := by
  obtain ⟨h0, h2, h1, h3, hsum⟩ := wedgePoint_bounds (i.label j).1.2 p
  rw [EdgeColumn.point, labelPoint, mk_mem_crushedRegion_iff, mem_crushedCore_iff]
  constructor
  · intro h
    have := h.2 _ _ ((i.label j).1.2.injective.ne (show (0 : Fin 4) ≠ 2 by decide))
    exact le_antisymm p.1.2.2 (by linarith)
  · intro (h : (p.1 : ℝ) = 1)
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · obtain ⟨c, rfl⟩ := (i.label j).1.2.surjective a
      rcases (by decide : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) c
        with rfl | rfl | rfl | rfl
      exacts [by linarith, h1.2, by linarith, h3.2]
    · obtain ⟨c, rfl⟩ := (i.label j).1.2.surjective a
      obtain ⟨d, rfl⟩ := (i.label j).1.2.surjective b
      have hcd : c ≠ d := fun e => hab (congrArg _ e)
      have hn : ∀ c, 0 ≤ (wedgePoint (i.label j).1.2 p : Fin 4 → ℝ) ((i.label j).1.2 c) :=
        fun c => (wedgePoint _ p).2.1 _
      rcases (by decide : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) c
        with rfl | rfl | rfl | rfl <;>
      rcases (by decide : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) d
        with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hcd
          | linarith [hn 0, hn 2, h1.1, h3.1]

omit [Finite τ] in
/-- The long coordinates reach `3/4` only at the ends. -/
theorem EdgeColumn.mem_endWedge_of_three_quarters_le (i : EdgeColumn hμ) (j : ℕ) (p : Wedge)
    {a : Fin 4} (ha : 3 / 4 ≤ ((labelPoint (i.label j).1 p).2 : Fin 4 → ℝ) a) :
    (p ∈ endWedge false ∨ p ∈ endWedge true) ∧
      ((labelPoint (i.label j).1 p).2 : Fin 4 → ℝ) a = 3 / 4 := by
  obtain ⟨h0, h2, h1, h3, -⟩ := wedgePoint_bounds (i.label j).1.2 p
  obtain ⟨c, rfl⟩ := (i.label j).1.2.surjective a
  simp only [labelPoint] at ha ⊢
  rcases (by decide : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) c
    with rfl | rfl | rfl | rfl
  · exact absurd ha (by linarith)
  · refine ⟨.inl ?_, le_antisymm h1.2 ha⟩
    have e := le_antisymm h1.2 ha
    rw [wedgePoint_apply_one] at e
    show (p.2.2 : ℝ) = -1
    nlinarith [p.1.2.1]
  · exact absurd ha (by linarith)
  · refine ⟨.inr ?_, le_antisymm h3.2 ha⟩
    have e := le_antisymm h3.2 ha
    rw [wedgePoint_apply_three] at e
    show (p.2.2 : ℝ) = 1
    nlinarith [p.1.2.1]

omit [Finite τ] in
/-- An end of a column lies on a rim. -/
theorem EdgeColumn.exists_point_mem_capRim (i : EdgeColumn hμ) (j : ℕ) {p : Wedge} {b : Bool}
    (hp : p ∈ endWedge b) :
    ∃ v : {v : g.EndPair // g.tail v = v}, i.point j p ∈ capRim g v.1 := by
  have key : ∀ a, ((labelPoint (i.label j).1 p).2 : Fin 4 → ℝ) a = 3 / 4 →
      ∃ v : {v : g.EndPair // g.tail v = v}, i.point j p ∈ capRim g v.1 := fun a ha =>
    ⟨⟨g.endPair ((i.label j).1.1, a, a), rfl⟩, _, a, _, rfl, ha, rfl⟩
  change (p.2.2 : ℝ) = _ at hp
  cases b
  · refine key ((i.label j).1.2 1) ?_
    simp only [labelPoint, wedgePoint_apply_one, hp, Bool.false_eq_true, if_false]
    ring
  · refine key ((i.label j).1.2 3) ?_
    simp only [labelPoint, wedgePoint_apply_three, hp, if_true]
    ring

omit [Finite τ] in
/-- The distance from the axis of the cylinder. -/
theorem norm_sectorPoint_fst (k j : ℕ) (p : Wedge) : ‖(sectorPoint k j p).1‖ = (p.1 : ℝ) := by
  simp only [sectorPoint, norm_smul, Circle.norm_coe, Real.norm_of_nonneg p.1.2.1, mul_one]

omit [Finite τ] in
/-- A point of the cylinder of a parameter is in the unit ball of the cylinder. -/
theorem sectorPoint_mem_closedBall (k j : ℕ) (p : Wedge) :
    sectorPoint k j p ∈ closedBall (0 : ℂ × ℝ) 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, norm_sectorPoint_fst]
  exact ⟨p.1.2.2, abs_le.2 p.2.2.2⟩

omit [Finite τ] in
/-- Maps of the sectors with the kernel of the cylinder embed the cylinder. -/
theorem exists_embedding_of_sectors {X : Type*} [TopologicalSpace X] [T2Space X] {k : ℕ}
    (hk : 0 < k) (pt : Fin k → Wedge → X) (hc : ∀ j, Continuous (pt j))
    (hiff : ∀ (j j' : Fin k) (p q : Wedge),
      pt j p = pt j' q ↔ sectorPoint k j p = sectorPoint k j' q) :
    ∃ φ : closedBall (0 : ℂ × ℝ) 1 → X, IsEmbedding φ ∧
      ∀ z x, φ z = x ↔ ∃ j p, sectorPoint k (j : Fin k) p = (z : ℂ × ℝ) ∧ pt j p = x := by
  let f : (Σ _ : Fin k, Wedge) → closedBall (0 : ℂ × ℝ) 1 := fun q =>
    ⟨_, sectorPoint_mem_closedBall k q.1 q.2⟩
  have hf : Continuous f := (continuous_sigma fun j : Fin k =>
    continuous_sectorPoint k j).subtype_mk _
  have hsurj : Surjective f := fun z => by
    have hz := mem_closedBall_zero_iff.1 z.2
    rw [Prod.norm_def, max_le_iff] at hz
    obtain ⟨j, hj, p, hp⟩ := exists_sectorPoint_eq hk hz.1 (abs_le.1 hz.2)
    exact ⟨⟨⟨j, hj⟩, p⟩, Subtype.ext hp⟩
  have hpt : ∀ q q', f q = f q' ↔ pt q.1 q.2 = pt q'.1 q'.2 := fun q q' =>
    Subtype.ext_iff.trans (hiff q.1 q'.1 q.2 q'.2).symm
  let φ : closedBall (0 : ℂ × ℝ) 1 → X := fun z => pt (surjInv hsurj z).1 (surjInv hsurj z).2
  have hφf : ∀ q, φ (f q) = pt q.1 q.2 := fun q => (hpt _ q).1 (surjInv_eq hsurj (f q))
  have hφ : Continuous φ := (hf.isClosedMap.isQuotientMap hf hsurj).continuous_iff.2
    ((continuous_sigma hc).congr fun q => (hφf q).symm)
  have hinj : Injective φ := fun z w h => by
    rw [← surjInv_eq hsurj z, ← surjInv_eq hsurj w]
    exact (hpt _ _).2 h
  refine ⟨φ, (hφ.isClosedEmbedding hinj).isEmbedding, fun z x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨q, rfl⟩ := hsurj z
    exact ⟨q.1, q.2, rfl, (hφf q).symm.trans hx⟩
  · rintro ⟨j, p, hp, rfl⟩
    rw [← hφf ⟨j, p⟩]
    exact congrArg φ (Subtype.ext hp.symm)

/-- **A column is embedded as the cylinder.** -/
theorem EdgeColumn.exists_chart (i : EdgeColumn hμ) :
    ∃ φ : closedBall (0 : ℂ × ℝ) 1 → g.space, IsEmbedding φ ∧
      ∀ z x, φ z = x ↔ ∃ j < i.length, ∃ p, sectorPoint i.length j p = (z : ℂ × ℝ) ∧
        i.point j p = x := by
  have := g.t2Space_space
  obtain ⟨φ, hφ, hval⟩ := exists_embedding_of_sectors i.length_pos (fun j p => i.point j p)
    (fun j => continuous_quot_mk.comp
      ((continuous_tetrahedronMk _).comp (continuous_wedgePoint _)))
    fun j j' p q => (i.point_eq_point_iff i j.2 j'.2).trans (and_iff_right rfl)
  exact ⟨φ, hφ, fun z x => (hval z x).trans
    ⟨fun ⟨j, p, h⟩ => ⟨j, j.2, p, h⟩, fun ⟨j, hj, p, h⟩ => ⟨⟨j, hj⟩, p, h⟩⟩⟩

/-- **A column is a ball; its sphere is the strip and the two ends.** -/
theorem EdgeColumn.isBallPair_part (i : EdgeColumn hμ) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (i.part univ)
      (i.part outerWedge ∪ i.part (endWedge false) ∪ i.part (endWedge true)) := by
  obtain ⟨φ, hφ, hval⟩ := i.exists_chart
  have hfr : frontier (closedBall (0 : ℂ × ℝ) 1) = sphere 0 1 := frontier_closedBall _ one_ne_zero
  have h := isBallPair_image_of_isEmbedding hφ (BallCut.isBallPair_convex
    (E := EuclideanSpace ℝ (Fin 3)) (K := closedBall (0 : ℂ × ℝ) 1) (T := sphere (0 : ℂ × ℝ) 1)
    (by simp [Complex.finrank_real_complex]) (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩ Subset.rfl
    fun x _ => by rw [hfr])
  convert h using 1
  · ext x
    constructor
    · rintro ⟨j, hj, p, -, rfl⟩
      exact ⟨⟨_, sectorPoint_mem_closedBall _ j p⟩, Subtype.coe_prop _,
        (hval _ _).2 ⟨j, hj, p, rfl, rfl⟩⟩
    · rintro ⟨z, -, rfl⟩
      obtain ⟨j, hj, p, -, e⟩ := (hval z _).1 rfl
      exact ⟨j, hj, p, trivial, e⟩
  · have hn : ∀ (j : ℕ) (p : Wedge), ‖sectorPoint i.length j p‖ = max (p.1 : ℝ) |(p.2.2 : ℝ)| :=
      fun j p => by rw [Prod.norm_def, norm_sectorPoint_fst]; rfl
    have key : ∀ (j : ℕ) (p : Wedge), p ∈ outerWedge ∪ endWedge false ∪ endWedge true ↔
        sectorPoint i.length j p ∈ sphere (0 : ℂ × ℝ) 1 := fun j p => by
      rw [mem_sphere_zero_iff_norm, hn]
      simp only [mem_union, outerWedge, endWedge, mem_ofPred_eq, Bool.false_eq_true, if_false,
        if_true]
      refine ⟨?_, fun h => ?_⟩
      · rintro ((h | h) | h) <;> rw [h]
        · exact max_eq_left (abs_le.2 p.2.2.2)
        · rw [abs_neg, abs_one]; exact max_eq_right p.1.2.2
        · rw [abs_one]; exact max_eq_right p.1.2.2
      · rcases max_choice (p.1 : ℝ) |(p.2.2 : ℝ)| with e | e <;> rw [e] at h
        · exact .inl (.inl h)
        · rcases (abs_eq zero_le_one).1 h with h | h
          exacts [.inr h, .inl (.inr h)]
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, p, hp, rfl⟩ : ∃ j < i.length, ∃ p ∈ outerWedge ∪ endWedge false ∪ endWedge
          true,
          i.point j p = x := by
        rcases hx with (⟨j, hj, p, hp, e⟩ | ⟨j, hj, p, hp, e⟩) | ⟨j, hj, p, hp, e⟩
        exacts [⟨j, hj, p, .inl (.inl hp), e⟩, ⟨j, hj, p, .inl (.inr hp), e⟩,
          ⟨j, hj, p, .inr hp, e⟩]
      exact ⟨⟨_, sectorPoint_mem_closedBall _ j p⟩, (key j p).1 hp,
        (hval _ _).2 ⟨j, hj, p, rfl, rfl⟩⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨j, hj, p, hp, e⟩ := (hval z _).1 rfl
      rw [mem_preimage, ← hp, ← key] at hz
      rcases hz with (hz | hz) | hz
      exacts [.inl (.inl ⟨j, hj, p, hz, e⟩), .inl (.inr ⟨j, hj, p, hz, e⟩), .inr ⟨j, hj, p, hz, e⟩]

/-- **An end of a column is a disc with its circle on the strip.** -/
theorem EdgeColumn.isBallPair_end (i : EdgeColumn hμ) (b : Bool) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2)) (i.part (endWedge b)) (i.part outerWedge) := by
  obtain ⟨φ, hφ, hval⟩ := i.exists_chart
  let l : ℝ := if b then 1 else -1
  have hmem : ∀ z : closedBall (0 : ℂ) 1, ((z : ℂ), l) ∈ closedBall (0 : ℂ × ℝ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact ⟨mem_closedBall_zero_iff.1 z.2, by cases b <;> simp [l]⟩
  let ψ : closedBall (0 : ℂ) 1 → g.space := fun z => φ ⟨_, hmem z⟩
  have hemb : IsEmbedding ψ := hφ.comp <| by
    have hc : Continuous fun z : closedBall (0 : ℂ) 1 => (⟨_, hmem z⟩ : closedBall (0 : ℂ × ℝ) 1) :=
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    refine (hc.isClosedEmbedding fun z w h => ?_).isEmbedding
    exact Subtype.ext (congrArg Prod.fst (congrArg Subtype.val h))
  have h0 : BallCut.IsBallPair ℂ (range ψ) (ψ '' {z | ‖(z : ℂ)‖ = 1}) :=
    isBallPair_of_isEmbedding hemb rfl rfl
  have hl : ∀ p : Wedge, p ∈ endWedge b ↔ (p.2.2 : ℝ) = l := fun p => Iff.rfl
  have hA : i.part (endWedge b) = range ψ := by
    ext x
    constructor
    · rintro ⟨j, hj, p, hp, rfl⟩
      refine ⟨⟨(sectorPoint i.length j p).1, ?_⟩, (hval _ _).2 ⟨j, hj, p, ?_, rfl⟩⟩
      · have := sectorPoint_mem_closedBall i.length j p
        rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at this
        exact mem_closedBall_zero_iff.2 this.1
      · exact Prod.ext rfl ((hl p).1 hp)
    · rintro ⟨z, rfl⟩
      obtain ⟨j, hj, p, hp, e⟩ := (hval ⟨_, hmem z⟩ _).1 rfl
      exact ⟨j, hj, p, (hl p).2 (congrArg Prod.snd hp), e⟩
  obtain ⟨a, ha⟩ := isBallPair_congr_model Complex.orthonormalBasisOneI.repr h0
  rw [hA]
  refine ⟨a, fun x => Iff.trans ?_ (ha x)⟩
  obtain ⟨x, z, rfl⟩ := x
  obtain ⟨j, hj, p, hp, e⟩ := (hval ⟨_, hmem z⟩ _).1 rfl
  have h1 : ‖(z : ℂ)‖ = (p.1 : ℝ) := by
    have h := congrArg (fun w : ℂ × ℝ => ‖w.1‖) hp
    simp only [norm_sectorPoint_fst] at h
    exact h.symm
  constructor
  · rintro ⟨j', hj', q, hq, e'⟩
    refine ⟨z, ?_, rfl⟩
    have hr := (eq_of_sectorPoint_eq i.length_pos hj' hj
      ((i.point_eq_point_iff i hj' hj).1 (e'.trans e.symm)).2).2.1
    exact h1.trans ((congrArg Subtype.val hr).symm.trans hq)
  · rintro ⟨w, hw, hwz⟩
    obtain rfl := hemb.injective hwz
    exact ⟨j, hj, p, h1.symm.trans hw, e⟩

/-- A point with no coordinate above `3/4` lies in a core or in a column. -/
theorem mem_crushedRegion_or_part {t : τ} {y : stdSimplex ℝ (Fin 4)}
    (h : ∀ a, (y : Fin 4 → ℝ) a ≤ 3 / 4) :
    Quot.mk g.Glued ⟨t, y⟩ ∈ crushedRegion g ∪ ⋃ i : EdgeColumn hμ, i.part univ := by
  by_cases h2 : ∀ a b, a ≠ b → 1 / 16 ≤ (y : Fin 4 → ℝ) a + (y : Fin 4 → ℝ) b
  · exact .inl (mk_mem_crushedRegion_iff.2 (mem_crushedCore_iff.2 ⟨h, h2⟩))
  push Not at h2
  obtain ⟨a, b, hab, hs⟩ := h2
  obtain ⟨c, d, hac, had, hbc, hbd, hcd, -⟩ := exists_others a b hab
  have h4 := add_four_eq_one y hab hac had hbc hbd hcd
  obtain ⟨i, j, hj, p, hp⟩ := exists_columnPoint hμ t y hcd (h c) (h d) (by linarith)
  exact .inr (mem_iUnion.2 ⟨i, j, hj, p, trivial, by rw [EdgeColumn.point, hp]⟩)

/-- A cap meets the cores and columns in its rim. -/
theorem cornerCap_inter_body (v : g.EndPair) :
    cornerCap g v ∩ (crushedRegion g ∪ ⋃ i : EdgeColumn hμ, i.part univ) = capRim g v := by
  ext x
  constructor
  · rintro ⟨h, hb⟩
    rcases hb with hb | hb
    · obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep x
      obtain ⟨a, ha, hv⟩ := mk_mem_cornerCap_iff.1 h
      exact mk_mem_capRim_iff.2
        ⟨a, ((mem_crushedCore_iff.1 (mk_mem_crushedRegion_iff.1 hb)).1 a).antisymm ha, hv⟩
    · obtain ⟨i, j, hj, p, -, rfl⟩ := mem_iUnion.1 hb
      obtain ⟨a, ha, hv⟩ := mk_mem_cornerCap_iff.1 h
      exact mk_mem_capRim_iff.2 ⟨a, (i.mem_endWedge_of_three_quarters_le j p ha).2, hv⟩
  · intro h
    refine ⟨capRim_subset_cornerCap _ h, ?_⟩
    obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep x
    obtain ⟨a, ha, -⟩ := mk_mem_capRim_iff.1 h
    refine mem_crushedRegion_or_part fun b => ?_
    rcases eq_or_ne b a with rfl | hb
    · exact ha.le
    · have h2 := Finset.sum_le_univ_sum_of_nonneg (f := (y : Fin 4 → ℝ)) (s := {a, b}) y.2.1
      have h3 : ∑ c, (y : Fin 4 → ℝ) c = 1 := y.2.2
      rw [Finset.sum_pair hb.symm, h3, ha] at h2
      linarith

variable (hμ) in
/-- **The space of a gluing with signs as a filling of its cores, by the edge columns and the
vertex caps.** -/
noncomputable def crushedFilling :
    Filling g.space (EdgeColumn hμ) {v : g.EndPair // g.tail v = v} where
  core := crushedRegion g
  strip i := i.part outerWedge
  handle i := i.part univ
  endDisc i b := i.part (endWedge b)
  region v := cornerCap g v.1
  isCompact_core := by
    refine isCompact_iUnion fun t => IsCompact.image ?_
      (continuous_quot_mk.comp (continuous_tetrahedronMk t))
    refine IsClosed.isCompact ?_
    have hc : ∀ s : CoreSide, Continuous fun y : stdSimplex ℝ (Fin 4) =>
        crushedForm s (y : Fin 4 → ℝ) := fun s =>
      (show Continuous (crushedForm s) by rcases s with a | a | P <;> unfold crushedForm <;>
        fun_prop).comp continuous_subtype_val
    rw [crushedCore, ofPred_forall]
    exact isClosed_iInter fun s => isClosed_le continuous_const (hc s)
  handle_ball i := i.isBallPair_part
  handle_inter_core i := by
    ext x
    constructor
    · rintro ⟨⟨j, hj, p, -, rfl⟩, h⟩
      exact ⟨j, hj, p, (i.point_mem_crushedRegion j p).1 h, rfl⟩
    · rintro ⟨j, hj, p, hp, rfl⟩
      exact ⟨⟨j, hj, p, trivial, rfl⟩, (i.point_mem_crushedRegion j p).2 hp⟩
  disjoint_handle i i' hii := disjoint_left.2 fun x ⟨j, hj, p, _, hx⟩ ⟨j', hj', p', _, hx'⟩ =>
    hii ((i.point_eq_point_iff i' hj hj').1 (hx.trans hx'.symm)).1
  endDisc_subset i b := fun x ⟨j, hj, p, _, hx⟩ => ⟨j, hj, p, trivial, hx⟩
  endDisc_disc i b := i.isBallPair_end b
  disjoint_endDisc i := disjoint_left.2 fun x ⟨j, hj, p, hp, hx⟩ ⟨j', hj', p', hp', hx'⟩ => by
    have h := congrArg Subtype.val (eq_of_sectorPoint_eq i.length_pos hj hj'
      ((i.point_eq_point_iff i hj hj').1 (hx.trans hx'.symm)).2).1
    rw [show (p.2.2 : ℝ) = -1 from hp, show (p'.2.2 : ℝ) = 1 from hp'] at h
    norm_num at h
  handle_inter_region i v := by
    rintro x ⟨⟨j, hj, p, -, rfl⟩, h⟩
    obtain ⟨a, ha, -⟩ := mk_mem_cornerCap_iff.1 h
    exact (i.mem_endWedge_of_three_quarters_le j p ha).1.imp
      (fun h => ⟨j, hj, p, h, rfl⟩) fun h => ⟨j, hj, p, h, rfl⟩
  endDisc_subset_region i b := by
    rintro x ⟨j, hj, p, hp, rfl⟩
    obtain ⟨v, hv⟩ := i.exists_point_mem_capRim j hp
    exact mem_iUnion.2 ⟨v, capRim_subset_cornerCap _ hv⟩
  isClosed_region v := isClosed_cornerCap v.1
  disjoint_region v w hvw := disjoint_cornerCap fun e => hvw (Subtype.ext e)
  isConnected_rim v := by
    rw [cornerCap_inter_body]
    exact isConnected_capRim v.2
  cover := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep x
    by_cases h : ∀ a, (y : Fin 4 → ℝ) a ≤ 3 / 4
    · exact .inl (mem_crushedRegion_or_part h)
    · push Not at h
      obtain ⟨a, ha⟩ := h
      exact .inr (mem_iUnion.2 ⟨⟨g.endPair (t, a, a), rfl⟩, t, a, y, rfl, ha.le, rfl⟩)

/-- The rims of the caps. -/
theorem rim_crushedFilling (v : {v : g.EndPair // g.tail v = v}) :
    (crushedFilling hμ).rim v = capRim g v.1 :=
  cornerCap_inter_body v.1

/-- **The regions are cones on their rims.** -/
theorem isConeOn_crushedFilling (v : {v : g.EndPair // g.tail v = v}) :
    IsConeOn ((crushedFilling hμ).region v) ((crushedFilling hμ).rim v) := by
  rw [rim_crushedFilling]
  exact isConeOn_cornerCap v.1

/-- The horizontal part of the cores: some coordinate is `3/4`. -/
theorem horizontal_crushedFilling :
    (crushedFilling hμ).horizontal = {x | ∃ t, ∃ y ∈ crushedCore,
      Quot.mk g.Glued ⟨t, y⟩ = x ∧ ∃ a, (y : Fin 4 → ℝ) a = 3 / 4} := by
  ext x
  constructor
  · rintro ⟨hc, hr⟩
    obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep x
    obtain ⟨v, hv⟩ := mem_iUnion.1 hr
    obtain ⟨a, ha, -⟩ := mk_mem_cornerCap_iff.1 hv
    have hy := mk_mem_crushedRegion_iff.1 hc
    exact ⟨t, y, hy, rfl, a, ((mem_crushedCore_iff.1 hy).1 a).antisymm ha⟩
  · rintro ⟨t, y, hy, rfl, a, ha⟩
    exact ⟨mk_mem_crushedRegion_iff.2 hy,
      mem_iUnion.2 ⟨⟨g.endPair (t, a, a), rfl⟩, t, a, y, rfl, ha.ge, rfl⟩⟩

/-- The strips are where two coordinates of a core add up to `1/16`. -/
theorem iUnion_strip_crushedFilling :
    ⋃ i, (crushedFilling hμ).strip i = {x | ∃ t, ∃ y ∈ crushedCore,
      Quot.mk g.Glued ⟨t, y⟩ = x ∧
        ∃ a b, a ≠ b ∧ (y : Fin 4 → ℝ) a + (y : Fin 4 → ℝ) b = 1 / 16} := by
  ext x
  constructor
  · intro h
    obtain ⟨i, j, hj, p, hp, rfl⟩ := mem_iUnion.1 h
    refine ⟨_, _, mk_mem_crushedRegion_iff.1 ((i.point_mem_crushedRegion j p).2 hp), rfl,
      _, _, (i.label j).1.2.injective.ne (show (0 : Fin 4) ≠ 2 by decide),
      (wedgePoint_bounds _ p).2.2.2.2.trans ?_⟩
    rw [show (p.1 : ℝ) = 1 from hp]
  · rintro ⟨t, y, hy, rfl, a, b, hab, hs⟩
    obtain ⟨h1, -⟩ := mem_crushedCore_iff.1 hy
    obtain ⟨c, d, hac, had, hbc, hbd, hcd, -⟩ := exists_others a b hab
    have h4 := add_four_eq_one y hab hac had hbc hbd hcd
    obtain ⟨i, j, hj, p, hp⟩ := exists_columnPoint hμ t y hcd (h1 c) (h1 d) (by linarith)
    have e : i.point j p = Quot.mk g.Glued ⟨t, y⟩ := by rw [EdgeColumn.point, hp]
    exact mem_iUnion.2 ⟨i, j, hj, p,
      (i.point_mem_crushedRegion j p).1 (e ▸ mk_mem_crushedRegion_iff.2 hy), e⟩

end NormalSurfaces
