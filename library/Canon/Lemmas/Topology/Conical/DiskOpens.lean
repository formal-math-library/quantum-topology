/-
Disks in a conically smooth stratified space.
-/
import Canon.Lemmas.Topology.Conical.Components
import Canon.Lemmas.Topology.Conical.Generation.Tubes
import Canon.Lemmas.Topology.EuclideanOpenBox

/-!
# Disks in a conically smooth stratified space

The points covered by charts with links of rank less than `r` form an open subspace, and these
subspaces exhaust the space.  A point outside one of them in a chart with link of rank `r` lies on
its cone-locus, and with it the whole cone-locus lies outside: a translation along the cone-locus
keeps the strata, so it takes small charts to charts.  Charts with cone-locus outside the subspace
of their rank have small boxes about each such point, and disks are the finite disjoint unions of
their ranges.

## Main definitions

* `Topology.ConicallySmoothStratifiedSpace.rankPart X r`, `IsMinimalChart`, `diskOpens`.

## Main results

* `Topology.ConicallySmoothStratifiedSpace.mem_rankPart_locus`.
* `Topology.ConicallySmoothStratifiedSpace.exists_isMinimalChart`.
* `Topology.ConicallySmoothStratifiedSpace.IsMinimalChart.exists_box`.
-/

open Set Filter TopologicalSpace OpenPartialHomeomorph
open scoped NNReal

noncomputable section

namespace Topology.ConicallySmoothStratifiedSpace

open Conical

variable (X : ConicallySmoothStratifiedSpace)

/-- The points covered by charts with links of rank less than `r`. -/
def rankPart (r : ℕ∞) : Opens X.carrier :=
  ⟨⋃ φ ∈ {φ | φ ∈ X.charts ∧ φ.str.1 < r}, range φ.map,
    isOpen_biUnion fun _ hφ => (X.str.isOpenEmbedding_map hφ.1).isOpen_range⟩

theorem mem_rankPart {r : ℕ∞} {x : X.carrier} :
    x ∈ X.rankPart r ↔ ∃ φ ∈ X.charts, φ.str.1 < r ∧ x ∈ range φ.map := by
  show x ∈ (⋃ φ ∈ {φ | φ ∈ X.charts ∧ φ.str.1 < r}, range φ.map) ↔ _
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq, and_assoc]

theorem rankPart_zero : X.rankPart 0 = ⊥ :=
  Opens.ext (eq_empty_of_forall_notMem fun _ h =>
    let ⟨_, _, hr, _⟩ := X.mem_rankPart.1 h; not_lt_bot hr)

theorem rankPart_mono : Monotone X.rankPart := fun _ _ h x hx =>
  let ⟨φ, hφ, hr, hx⟩ := X.mem_rankPart.1 hx
  X.mem_rankPart.2 ⟨φ, hφ, hr.trans_le h, hx⟩

/-- Each chart lies in a part of finite rank. -/
theorem exists_range_subset_rankPart {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace}
    (hφ : φ ∈ X.charts) : ∃ n : ℕ, range φ.map ⊆ X.rankPart n := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt (X.str.rank_lt_of_mem hφ))
  exact ⟨n + 1, fun x hx =>
    X.mem_rankPart.2 ⟨φ, hφ, hn ▸ Nat.cast_lt.2 n.lt_succ_self, hx⟩⟩

/-- Finitely many parts of the space, each in a part of finite rank, lie in one of these. -/
theorem exists_forall_subset_rankPart {ι : Type*} {s : Set ι} (hs : s.Finite)
    {U : ι → Set X.carrier} (h : ∀ i ∈ s, ∃ n : ℕ, U i ⊆ X.rankPart n) :
    ∃ n : ℕ, ∀ i ∈ s, U i ⊆ X.rankPart n := by
  choose! n hn using h
  obtain ⟨m, hm⟩ := (hs.image n).bddAbove
  exact ⟨m, fun i hi => (hn i hi).trans
    (X.rankPart_mono (Nat.cast_le.2 (hm (mem_image_of_mem n hi))))⟩

theorem exists_finite_subset_rankPart {P : Set X.carrier} (hP : P.Finite) :
    ∃ n : ℕ, P ⊆ X.rankPart n := by
  obtain ⟨n, hn⟩ := X.exists_forall_subset_rankPart hP (U := fun x => {x}) fun x _ => by
    obtain ⟨φ, hφ, hx⟩ := X.str.exists_mem_range_map x
    exact (X.exists_range_subset_rankPart hφ).imp fun _ h => singleton_subset_iff.2 (h hx)
  exact ⟨n, fun x hx => singleton_subset_iff.1 (hn x hx)⟩

/-- A chart whose cone-locus avoids the points covered by charts with links of smaller rank. -/
def IsMinimalChart (φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace) : Prop :=
  φ ∈ X.charts ∧ ∀ p, φ.map (p, OpenCone.apex) ∉ X.rankPart φ.str.1

/-- The finite disjoint unions of ranges of minimal charts. -/
def diskOpens : Set (Opens X.carrier) :=
  {U | ∃ s : Finset (Opens X.carrier),
    (∀ c ∈ s, ∃ φ, X.IsMinimalChart φ ∧ (c : Set X.carrier) = range φ.map) ∧
    (s : Set (Opens X.carrier)).PairwiseDisjoint id ∧ s.sup id = U}

theorem exists_le_rankPart {U : Opens X.carrier} (hU : U ∈ X.diskOpens) :
    ∃ n : ℕ, U ≤ X.rankPart n := by
  obtain ⟨s, hs, -, rfl⟩ := hU
  obtain ⟨n, hn⟩ := X.exists_forall_subset_rankPart s.finite_toSet (U := fun c => (c : Set X.carrier))
    fun c hc => by
      obtain ⟨φ, hφ, h⟩ := hs c hc
      exact h ▸ X.exists_range_subset_rankPart hφ.1
  exact ⟨n, Finset.sup_le fun c hc => hn c hc⟩

variable {X} {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} {r : ℕ∞}

/-- A point of a chart lies on the cone-locus of a chart with link of rank at most as large, and
of smaller rank if it is off the cone-locus. -/
theorem exists_locus_chart_le (hφ : φ ∈ X.charts)
    (z : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :
    ∃ τ ∈ X.charts, τ.str.1 ≤ φ.str.1 ∧ (z.2 ≠ OpenCone.apex → τ.str.1 < φ.str.1) ∧
      ∃ q, τ.map (q, OpenCone.apex) = φ.map z := by
  obtain ⟨p, c⟩ := z
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, y, ht, rfl⟩
  · exact ⟨φ, hφ, le_rfl, fun h => absurd rfl h, p, rfl⟩
  obtain ⟨η, hη, v, rfl⟩ := φ.str.exists_locus_chart y
  obtain ⟨τ, hτ, hr, hq⟩ := X.str.exists_chart_off_locus hφ p ht hη v
  have hlt := φ.str.rank_lt_of_mem hη
  exact ⟨τ, hτ, hr.trans_le hlt.le, fun _ => hr.trans_lt hlt, hq⟩

/-- Outside the part of rank `r`, a chart with link of rank at most `r` has only its cone-locus. -/
theorem snd_eq_apex_of_notMem_rankPart (hφ : φ ∈ X.charts) (hr : φ.str.1 ≤ r)
    {z : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier} (hz : φ.map z ∉ X.rankPart r) :
    z.2 = OpenCone.apex := by
  by_contra h
  obtain ⟨τ, hτ, -, hlt, q, hq⟩ := exists_locus_chart_le hφ z
  exact hz (X.mem_rankPart.2 ⟨τ, hτ, (hlt h).trans_le hr, hq ▸ mem_range_self _⟩)

/-- A translation along the cone-locus takes small charts to charts, so the cone-locus of a chart
meets the part of rank `r` only if it lies in it. -/
theorem mem_rankPart_locus (hφ : φ ∈ X.charts) {p : EuclideanSpace ℝ (Fin φ.dim)}
    (h : φ.map (p, OpenCone.apex) ∈ X.rankPart r) (p' : EuclideanSpace ℝ (Fin φ.dim)) :
    φ.map (p', OpenCone.apex) ∈ X.rankPart r := by
  obtain ⟨ψ, hψ, hr, z, hz⟩ := X.mem_rankPart.1 h
  obtain ⟨τ₀, hτ₀, hτ₀r, -, q, hq⟩ := exists_locus_chart_le hψ z
  obtain ⟨τ, hτ, hτr, hτ0, hτsub, -⟩ := X.str.exists_chart_shrink hτ₀ q
    (X.str.isOpenEmbedding_map hφ).isOpen_range (by rw [hq, hz]; exact mem_range_self _)
  choose g hg using fun w => (hτsub (mem_range_self w)).1
  have hg0 : g (0, OpenCone.apex) = (p, OpenCone.apex) :=
    (X.str.isOpenEmbedding_map hφ).injective ((hg _).trans (hτ0.trans (hq.trans hz)))
  have := X.str.compactSpace_link hφ
  let ρ := (Homeomorph.addRight (p' - p)).toOpenPartialHomeomorph
  have hs : ρ.source = univ := rfl
  obtain ⟨hσ, hσs⟩ := φ.str.isSmoothOpenEmbedding_base_shrink ρ hs
    (contDiff_id.add contDiff_const)
    (contDiff_id.add (contDiff_const (c := -(p' - p)))).contDiffOn one_pos
  have hφ' := X.str.comp_mem_charts hφ φ.dim φ.str (X.str.compactSpace_link hφ)
    (X.str.rank_lt_of_mem hφ) _ ((X.str.isStratifiedOpenEmbedding_map hφ).comp hσs) hσ
  have hφg : φ.map ∘ g = τ.map := funext hg
  have hgs := X.str.transition hτ hφ g hφg
  have hs' : IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin τ.dim)) τ.link) X.toStratifiedSpace.strat
      ((φ.map ∘ fun w => (ρ w.1, shrink 1 w.2)) ∘ g) := by
    obtain ⟨-, F, hF, hFi⟩ := X.str.isStratifiedOpenEmbedding_map hτ
    obtain ⟨he, G, hG, -⟩ := (X.str.isStratifiedOpenEmbedding_map hφ).comp hσs
    obtain ⟨-, G₀, hG₀, -⟩ := X.str.isStratifiedOpenEmbedding_map hφ
    obtain ⟨-, S, hS, -⟩ := hσs
    refine ⟨he.comp hgs.1, ⟨⟨_, (he.comp hgs.1).continuous⟩, F.base, fun w => ?_⟩, rfl, hFi⟩
    have hstrat : ∀ y : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier,
        StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link (ρ y.1, shrink 1 y.2) =
          StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link y := fun y => by
      show φ.link.openConeStrat (shrink 1 y.2) = φ.link.openConeStrat y.2
      rcases OpenCone.eq_apex_or_eq_mk y.2 with e | ⟨t, x, ht, e⟩
      · rw [e, shrink_apex]
      · rw [e]
        show (if Real.toNNReal (1 / (1 + OpenCone.radius (OpenCone.mk t x))) * t = 0
          then _ else _) = if t = 0 then _ else _
        rw [if_neg (mul_ne_zero (Real.toNNReal_pos.2 (by positivity)).ne' ht.ne'), if_neg ht.ne']
    show X.toStratifiedSpace.strat (φ.map (ρ (g w).1, shrink 1 (g w).2)) = _
    rw [← hG₀, G₀.comm, hstrat, ← G₀.comm, hG₀, hg, ← hF, F.comm]
  refine X.mem_rankPart.2 ⟨_, X.str.comp_mem_charts hφ' τ.dim τ.str (X.str.compactSpace_link hτ)
    (X.str.rank_lt_of_mem hτ) g hs' hgs, ?_, (0, OpenCone.apex), ?_⟩
  · exact (hτr.trans_le hτ₀r).trans_lt hr
  · show φ.map (ρ (g (0, OpenCone.apex)).1, shrink 1 (g (0, OpenCone.apex)).2) = _
    simp [hg0, ρ, shrink_apex]

/-- A point in a step of the filtration and outside the previous one has minimal charts inside
every neighbourhood. -/
theorem exists_isMinimalChart (htop : r ≠ ⊤) {x : X.carrier} (h₁ : x ∈ X.rankPart (r + 1))
    (h₀ : x ∉ X.rankPart r) {N : Set X.carrier} (hN : IsOpen N) (hxN : x ∈ N) :
    ∃ φ, X.IsMinimalChart φ ∧ φ.str.1 = r ∧ x ∈ range φ.map ∧ range φ.map ⊆ N := by
  obtain ⟨ψ, hψ, hr, ⟨p, c⟩, rfl⟩ := X.mem_rankPart.1 h₁
  have hψr : ψ.str.1 = r := le_antisymm ((ENat.lt_add_one_iff htop).1 hr)
    (not_lt.1 fun h => h₀ (X.mem_rankPart.2 ⟨ψ, hψ, h, mem_range_self _⟩))
  obtain rfl : c = OpenCone.apex := snd_eq_apex_of_notMem_rankPart hψ hψr.le h₀
  obtain ⟨τ, hτ, hτr, hτ0, hsub, hloc⟩ := X.str.exists_chart_shrink hψ p hN hxN
  refine ⟨τ, ⟨hτ, fun q hq => ?_⟩, hτr.trans hψr, ⟨_, hτ0⟩, hsub.trans inter_subset_left⟩
  obtain ⟨q', hq'⟩ := hloc q
  rw [hq', hτr, hψr] at hq
  exact h₀ (mem_rankPart_locus hψ hq p)

/-- The box in a minimal chart over a non-empty open box of the cone-locus, of given radius, is
the range of a minimal chart. -/
theorem IsMinimalChart.exists_box (hφ : X.IsMinimalChart φ) {a b : Fin φ.dim → ℝ}
    (h : ∀ i, a i < b i) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ, X.IsMinimalChart τ ∧ range τ.map =
      φ.map '' (EuclideanSpace.openBox a b ×ˢ {c | (OpenCone.radius c : ℝ) < ε}) := by
  have := X.str.compactSpace_link hφ.1
  obtain ⟨ρ, hs, ht, hρ, hρ'⟩ := EuclideanSpace.exists_openPartialHomeomorph_openBox h
  refine ⟨_, ⟨base_shrink_mem_charts hφ.1 ρ hs ⟨hρ.contDiffOn, hρ'⟩ hε, fun p => ?_⟩, ?_⟩
  · show φ.map (ρ p, shrink ε OpenCone.apex) ∉ X.rankPart φ.str.1
    rw [shrink_apex]
    exact hφ.2 _
  show range (φ.map ∘ Prod.map ρ (shrink ε)) = _
  rw [range_comp, range_prodMap]
  congr 2
  · rw [← ht, ← ρ.image_source_eq_target, hs, image_univ]
  · exact subset_antisymm (range_subset_iff.2 (radius_shrink_lt hε))
      fun c hc => ⟨expand ε c, shrink_expand hc⟩

end Topology.ConicallySmoothStratifiedSpace

end
