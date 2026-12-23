import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Segment
import Mathlib.Data.Set.Finite.Lattice

/-!
# Networks of segments

A network in a compact part of a surface without boundary consists of finitely many segments,
two of which meet in finitely many points, that contain the frontier of that part and whose
complement in it consists of cells: copies of the plane with frontier on the segments.

Segments are subdivided at finitely many points, and the pieces outside a given open set kept.

## Main definitions

* `Canon.ChartSegment.carriers`: the points of a set of segments;
* `Canon.IsSegmentNetwork`: the networks.

## Main results

* `Canon.exists_segments_outside`: the subdivision.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

namespace ChartSegment

/-- The points of a set of segments. -/
def carriers (G : Set (ChartSegment X)) : Set X := ⋃ s ∈ G, s.carrier

theorem mem_carriers {G : Set (ChartSegment X)} {x : X} :
    x ∈ carriers G ↔ ∃ s ∈ G, x ∈ s.carrier := by
  simp [carriers]

theorem carrier_subset_carriers {G : Set (ChartSegment X)} {s : ChartSegment X} (hs : s ∈ G) :
    s.carrier ⊆ carriers G :=
  fun _ hx => mem_carriers.2 ⟨s, hs, hx⟩

theorem carriers_mono {G G' : Set (ChartSegment X)} (h : G ⊆ G') : carriers G ⊆ carriers G' :=
  biUnion_subset_biUnion_left h

theorem isCompact_carriers {G : Set (ChartSegment X)} (hG : G.Finite) : IsCompact (carriers G) :=
  hG.isCompact_biUnion fun s _ => s.isCompact_carrier

/-- The part of a segment between two parameters. -/
def sub (s : ChartSegment X) (a b : ℝ) (h : a ≠ b) : ChartSegment X where
  chart := s.chart
  isLocalDiffeomorph := s.isLocalDiffeomorph
  injective_chart := s.injective_chart
  start := s.start + a • s.dir
  dir := (b - a) • s.dir
  dir_ne_zero := smul_ne_zero (sub_ne_zero.2 h.symm) s.dir_ne_zero

theorem point_sub (s : ChartSegment X) {a b : ℝ} (h : a ≠ b) (r : ℝ) :
    (s.sub a b h).point r = s.point (a + r * (b - a)) := by
  simp only [point, sub, smul_smul, add_smul, add_assoc]

theorem carrier_sub (s : ChartSegment X) {a b : ℝ} (h : a < b) :
    (s.sub a b h.ne).carrier = s.point '' Icc a b := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩, (s.point_sub h.ne r).symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(t - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 ht.1) (sub_pos.2 h).le,
      (div_le_one (sub_pos.2 h)).2 (sub_le_sub_right ht.2 a)⟩, ?_⟩
    rw [s.point_sub, div_mul_cancel₀ _ (sub_pos.2 h).ne', add_sub_cancel]

end ChartSegment

/-- A network in the part `M` of a surface: finitely many segments, meeting in finitely many
points, that contain the frontier of `M` and the points of `P` in `M`, and cut `M` into cells. -/
structure IsSegmentNetwork (G : Set (ChartSegment X)) (P M : Set X) : Prop where
  finite : G.Finite
  finite_inter : ∀ s ∈ G, ∀ t ∈ G, s ≠ t → (s.carrier ∩ t.carrier).Finite
  isCompact : IsCompact M
  frontier_subset : frontier M ⊆ ChartSegment.carriers G
  inter_subset : P ∩ M ⊆ ChartSegment.carriers G
  exists_cell : ∀ x ∈ M \ ChartSegment.carriers G, ∃ ψ : ℝ × ℝ → X,
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ ∧ Injective ψ ∧ x ∈ range ψ ∧
    range ψ ⊆ interior M ∧ Disjoint (range ψ) (ChartSegment.carriers G) ∧
    closure (range ψ) \ range ψ ⊆ ChartSegment.carriers G

/-- The empty network. -/
theorem isSegmentNetwork_empty (P : Set X) : IsSegmentNetwork (∅ : Set (ChartSegment X)) P ∅ where
  finite := finite_empty
  finite_inter := by simp
  isCompact := isCompact_empty
  frontier_subset := by simp
  inter_subset := by simp
  exists_cell := by simp

/-- Segments meeting only in a finite set `E` are subdivided at `E`; the pieces outside an open
set `O` whose frontier meets them in `E` only cover the segments off `O` and its frontier, and
each runs between two points of `E` avoiding `E` inside. -/
theorem exists_segments_outside [T2Space X] {L : Set (ChartSegment X)} (hL : L.Finite) {E O : Set X}
    (hE : E.Finite) (hO : IsOpen O) (hend : ∀ s ∈ L, s.point 0 ∈ E ∧ s.point 1 ∈ E)
    (hmeet : ∀ s ∈ L, ∀ t ∈ L, s ≠ t → s.carrier ∩ t.carrier ⊆ E)
    (hfr : ∀ s ∈ L, s.carrier ∩ frontier O ⊆ E) :
    ∃ G : Set (ChartSegment X), G.Finite ∧ (∀ p ∈ G, ∃ s ∈ L, p.carrier ⊆ s.carrier) ∧
      (∀ p ∈ G, Disjoint p.carrier O) ∧
      (∀ p ∈ G, ∀ q ∈ G, p ≠ q → p.carrier ∩ q.carrier ⊆ E) ∧
      ChartSegment.carriers L \ O ⊆ ChartSegment.carriers G ∪ frontier O ∧
      ∀ p ∈ G, p.point 0 ∈ E ∧ p.point 1 ∈ E ∧ Disjoint (p.point '' Ioo 0 1) E := by
  classical
  set F : ChartSegment X → Set ℝ := fun s => Icc 0 1 ∩ s.point ⁻¹' E
  have hF : ∀ s, (F s).Finite := fun s =>
    (hE.preimage s.injective_point.injOn).subset inter_subset_right
  have hF01 : ∀ s ∈ L, (0 : ℝ) ∈ F s ∧ (1 : ℝ) ∈ F s := fun s hs =>
    ⟨⟨left_mem_Icc.2 zero_le_one, (hend s hs).1⟩, ⟨right_mem_Icc.2 zero_le_one, (hend s hs).2⟩⟩
  set G : Set (ChartSegment X) := {p | ∃ s ∈ L, ∃ a ∈ F s, ∃ b ∈ F s, ∃ h : a < b,
    Disjoint (Ioo a b) (F s) ∧ p = s.sub a b h.ne ∧ Disjoint (s.point '' Ioo a b) O}
  have hcl : ∀ {s : ChartSegment X} {a b : ℝ}, a < b → Disjoint (s.point '' Ioo a b) O →
      Disjoint (s.point '' Icc a b) O := fun {s a b} hab h => by
    refine Disjoint.mono_left ?_ (h.closure_left hO)
    rw [← closure_Ioo hab.ne]
    exact image_closure_subset_closure_image s.contMDiff_point.continuous
  refine ⟨G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsub : G ⊆ ⋃ s ∈ L, (fun p : ℝ × ℝ => if h : p.1 < p.2 then s.sub p.1 p.2 h.ne else s) ''
        (F s ×ˢ F s) := by
      rintro p ⟨s, hs, a, ha, b, hb, hab, -, rfl, -⟩
      exact mem_iUnion₂.2 ⟨s, hs, (a, b), ⟨ha, hb⟩, dif_pos hab⟩
    exact (hL.biUnion fun s _ => ((hF s).prod (hF s)).image _).subset hsub
  · rintro p ⟨s, hs, a, ha, b, hb, hab, -, rfl, -⟩
    refine ⟨s, hs, ?_⟩
    rw [s.carrier_sub hab]
    exact image_mono (Icc_subset_Icc ha.1.1 hb.1.2)
  · rintro p ⟨s, hs, a, ha, b, hb, hab, -, rfl, hdis⟩
    rw [s.carrier_sub hab]
    exact hcl hab hdis
  · rintro p ⟨s, hs, a, ha, b, hb, hab, hF₁, rfl, -⟩
      q ⟨s', hs', a', ha', b', hb', hab', hF₂, rfl, -⟩ hne x ⟨hx, hx'⟩
    rw [s.carrier_sub hab] at hx
    rw [s'.carrier_sub hab'] at hx'
    by_contra hxE
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨t', ht', he⟩ := hx'
    by_cases hss : s = s'
    swap
    · exact hxE (hmeet s hs s' hs' hss ⟨⟨t, Icc_subset_Icc ha.1.1 hb.1.2 ht, rfl⟩,
        ⟨t', Icc_subset_Icc ha'.1.1 hb'.1.2 ht', he⟩⟩)
    subst hss
    obtain rfl := s.injective_point he
    have h1 : t' ∈ Ioo a b := ⟨ht.1.lt_of_ne (fun h => hxE (h ▸ ha.2)),
      ht.2.lt_of_ne (fun h => hxE (h.symm ▸ hb.2))⟩
    have h2 : t' ∈ Ioo a' b' := ⟨ht'.1.lt_of_ne (fun h => hxE (h ▸ ha'.2)),
      ht'.2.lt_of_ne (fun h => hxE (h.symm ▸ hb'.2))⟩
    have e1 : a = a' := le_antisymm
      (le_of_not_gt fun h => disjoint_left.1 hF₂ ⟨h, h1.1.trans h2.2⟩ ha)
      (le_of_not_gt fun h => disjoint_left.1 hF₁ ⟨h, h2.1.trans h1.2⟩ ha')
    have e2 : b = b' := le_antisymm
      (le_of_not_gt fun h => disjoint_left.1 hF₁ ⟨h1.1.trans h2.2, h⟩ hb')
      (le_of_not_gt fun h => disjoint_left.1 hF₂ ⟨h2.1.trans h1.2, h⟩ hb)
    subst e1 e2
    exact hne rfl
  · rintro x ⟨hx, hxO⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := ChartSegment.mem_carriers.1 hx
    -- an interval between consecutive marks that contains the parameter
    obtain ⟨a, ha, b, hb, hab, hab', htab⟩ : ∃ a ∈ F s, ∃ b ∈ F s, a < b ∧
        Disjoint (Ioo a b) (F s) ∧ t ∈ Icc a b := by
      set Fs := (hF s).toFinset
      have hmem : ∀ r, r ∈ Fs ↔ r ∈ F s := fun r => (hF s).mem_toFinset
      obtain ⟨u, hu, htu, hut⟩ : ∃ u, (u ≤ t ∧ u < 1) ∧ (∃ r ∈ F s, r ≤ u) ∧
          (t ≤ u ∨ ∀ r ∈ F s, ¬(u < r ∧ r < t)) := by
        rcases ht.2.lt_or_eq with h | rfl
        · exact ⟨t, ⟨le_rfl, h⟩, ⟨0, (hF01 s hs).1, ht.1⟩, .inl le_rfl⟩
        · have hne : (Fs.filter (· < 1)).Nonempty :=
            ⟨0, Finset.mem_filter.2 ⟨(hmem 0).2 (hF01 s hs).1, zero_lt_one⟩⟩
          obtain ⟨hu, hu'⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hne)
          exact ⟨_, ⟨hu'.le, hu'⟩, ⟨_, (hmem _).1 hu, le_rfl⟩, .inr fun r hr h =>
            not_le.2 h.1 (Finset.le_max' _ r (Finset.mem_filter.2 ⟨(hmem r).2 hr, h.2⟩))⟩
      obtain ⟨r₀, hr₀, hr₀'⟩ := htu
      have hA : (Fs.filter (· ≤ u)).Nonempty := ⟨r₀, Finset.mem_filter.2 ⟨(hmem _).2 hr₀, hr₀'⟩⟩
      have hB : (Fs.filter (u < ·)).Nonempty :=
        ⟨1, Finset.mem_filter.2 ⟨(hmem 1).2 (hF01 s hs).2, hu.2⟩⟩
      obtain ⟨ha, hau⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hA)
      obtain ⟨hb, hub⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hB)
      refine ⟨_, (hmem _).1 ha, _, (hmem _).1 hb, hau.trans_lt hub,
        disjoint_left.2 fun r hr hrF => ?_, hau.trans hu.1, ?_⟩
      · rcases le_or_gt r u with h | h
        · exact not_le.2 hr.1 (Finset.le_max' _ r (Finset.mem_filter.2 ⟨(hmem r).2 hrF, h⟩))
        · exact not_le.2 hr.2 (Finset.min'_le _ r (Finset.mem_filter.2 ⟨(hmem r).2 hrF, h⟩))
      · rcases hut with h | h
        · exact h.trans hub.le
        · exact le_of_not_gt fun h' => h _ ((hmem _).1 hb) ⟨hub, h'⟩
    have hdis : Disjoint (s.point '' Ioo a b) (frontier O) := disjoint_left.2 fun y hy hyf => by
      obtain ⟨r, hr, rfl⟩ := hy
      have hr01 : r ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1.1 hb.1.2 (Ioo_subset_Icc_self hr)
      exact disjoint_left.1 hab' hr ⟨hr01, hfr s hs ⟨⟨r, hr01, rfl⟩, hyf⟩⟩
    have hc : IsPreconnected (s.point '' Ioo a b) :=
      isPreconnected_Ioo.image _ s.contMDiff_point.continuous.continuousOn
    have hcov : s.point '' Ioo a b ⊆ O ∪ (closure O)ᶜ := fun y hy => by
      by_contra hn
      rw [mem_union, not_or, mem_compl_iff, not_not] at hn
      exact disjoint_left.1 hdis hy ⟨hn.2, by rw [hO.interior_eq]; exact hn.1⟩
    rcases hc.subset_or_subset hO isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hcov with h | h
    · refine .inr ⟨?_, fun h' => hxO (interior_subset h')⟩
      have := (image_closure_subset_closure_image s.contMDiff_point.continuous).trans
        (closure_mono h) (mem_image_of_mem s.point (by rw [closure_Ioo hab.ne]; exact htab))
      exact this
    · refine .inl (ChartSegment.mem_carriers.2 ⟨s.sub a b hab.ne,
        ⟨s, hs, a, ha, b, hb, hab, hab', rfl, disjoint_left.2 fun y hy hyO => h hy
          (subset_closure hyO)⟩, ?_⟩)
      rw [s.carrier_sub hab]
      exact mem_image_of_mem _ htab
  · rintro p ⟨s, hs, a, ha, b, hb, hab, hFab, rfl, -⟩
    refine ⟨by simpa [s.point_sub hab.ne] using ha.2, by simpa [s.point_sub hab.ne] using hb.2,
      disjoint_left.2 ?_⟩
    rintro _ ⟨r, hr, rfl⟩ hrE
    rw [s.point_sub hab.ne] at hrE
    have hmem : a + r * (b - a) ∈ Ioo a b := ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
    exact disjoint_left.1 hFab hmem ⟨Icc_subset_Icc ha.1.1 hb.1.2 (Ioo_subset_Icc_self hmem), hrE⟩

end Canon
