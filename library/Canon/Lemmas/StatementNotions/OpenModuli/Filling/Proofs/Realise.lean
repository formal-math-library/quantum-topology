/-
Every filling system is that of a cut system.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.CutCompact
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Insert
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.ArcCusps
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.OrderPreserved
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Proofs.RegionArc

/-!
# Filling systems are cut systems

The pairs of cusps of the arcs of a cut system form a filling system, and every filling system is of
this form: arcs can be added in the regions, and an arc with a smaller filling system off it has two
different regions at its sides, so it can be removed.

## Main results

* `StatementNotions.OpenModuli.IsCuspedCover.exists_isCutSystem`.
-/

open Filter Topology Set FareySet Manifold
open scoped unitInterval ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- Thin parts of disjoint strips are off the other arcs. -/
theorem exists_stripPoint_notMem_arc {S ι : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S] [Finite ι] {κ : ι → Strip S}
    (hκ : Pairwise fun i i' => Disjoint (range (κ i).arc.1) (range (κ i').arc.1)) :
    ∃ δ : I, δ ≠ 0 ∧ ∀ i i' z, (κ i).toFun (stripPoint δ z) ∈ range (κ i').arc.1 → i = i' := by
  choose r hr hrd using fun i => (κ i).exists_between_disjoint
    (F := ⋃ i' : {i' // i' ≠ i}, range (κ i').arc.1)
    (isClosed_iUnion_of_finite fun i' => (κ i').isClosed_range_arc)
    (disjoint_iUnion_right.2 fun i' => hκ i'.2.symm)
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, δ < r i := eventually_all.2 fun i =>
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hr i).1)
  obtain ⟨δ, hδr, hδ⟩ := (h1.and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  refine ⟨⟨δ, hδ.1.le, hδ.2⟩, fun h0 => hδ.1.ne' (congrArg Subtype.val h0), fun i i' z hz => ?_⟩
  by_contra hne
  refine disjoint_left.1 (hrd i) (mem_image_of_mem _ ?_) (mem_iUnion.2 ⟨⟨i', Ne.symm hne⟩, hz⟩)
  show ‖_‖ ∈ Ioo _ _
  have h2 := (projIcc (-1 : ℝ) 1 (by norm_num) z.1).2
  have h3 := hδr i
  rw [norm_stripPoint]
  constructor <;> simp only <;> nlinarith [h2.1, h2.2, hδ.1]

/-- A pair that separates two points separates them from a third point or ends there. -/
theorem mem_of_crosses {C : Type*} [CircularOrder C] {s : Sym2 C} {x y z : C}
    (h : Crosses s s(x, y)) (hx : ¬ Crosses s s(x, z)) (hy : ¬ Crosses s s(z, y)) : z ∈ s := by
  induction s using Sym2.ind with
  | _ e f =>
    obtain ⟨L, h0, hL⟩ := exists_linearOrder_sbtw e
    have := h0 x
    have := h0 y
    have := h0 z
    have := h0 f
    simp only [crosses_iff, hL, Sym2.mem_iff] at *
    grind

/-- The sides of a wedge are seen in its direction. -/
theorem IsWedge.sees_right {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]
    {b : Set (Sym2 C)} (hb : IsFilling G b) {x y u v : C} (h : IsWedge b x y u v)
    (hxy : Sees b x y) : Sees b y u := by
  intro s hs hc
  have h1 := mem_of_crosses hc (hxy.symm s hs) (hb.sees_of_mem h.left_mem s hs)
  obtain ⟨f, rfl⟩ := h1
  have h2 := h.left
  have h3 := h.right
  have h4 := h.not_mem f hs
  obtain ⟨L, h0, hL⟩ := exists_linearOrder_sbtw x
  have := h0 f
  simp only [crosses_iff, hL] at *
  grind

/-- If the two ends of a missing pair and their translates see each other, the translation is the
identity: otherwise the pair separates two regions that are translates of each other. -/
theorem IsFilling.eq_one_of_sees_smul {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]
    [IsFareyAction G C] {b : Set (Sym2 C)} (hb : IsFilling G b) {u v : C} {g : G} (huv : u ≠ v)
    (hn : s(u, v) ∉ b) (h₁ : Sees b u v)
    (h₂ : ∀ x ∈ s(u, v), ∀ y ∈ s(u, v), Sees b x (g • y)) : g = 1 := by
  have hg : s(g • u, g • v) ∉ b := fun h => hn (by simpa using hb.smul_mem g⁻¹ _ _ h)
  have hinj := MulAction.injective g (β := C)
  have h₃ : ∀ x ∈ s(u, v), ∀ y ∈ s(u, v), Sees b (g • x) (g • y) := fun x hx y hy =>
    hb.sees_smul g (by
      rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
      exacts [.refl _ _, h₁, h₁.symm, .refl _ _])
  have h₄ : ∀ x ∈ s(u, v), ∀ y ∈ s(u, v), Sees b x (g • g • y) := fun x hx y hy s hs hc => by
    have key : ∀ z ∈ s(u, v), g • z ∈ s := fun z hz =>
      mem_of_crosses hc (h₂ x hx z hz s hs) (hb.sees_smul g (h₂ z hz y hy) s hs)
    have := (Sym2.mem_and_mem_iff (hinj.ne huv)).1 ⟨key u (by simp), key v (by simp)⟩
    exact hg (this ▸ hs)
  have hu : u ∈ s(u, v) := by simp
  have hv : v ∈ s(u, v) := by simp
  by_cases h : ∀ z ∈ s(u, v), g • z ∈ s(u, v)
  · refine eq_one_of_map_smul_eq (s := s(u, v)) (by simpa using huv) ?_
    exact ((Sym2.mem_and_mem_iff (hinj.ne huv)).1 ⟨h u hu, h v hv⟩).symm
  · push Not at h
    obtain ⟨z, hz, hgz⟩ := h
    have h5 : u ≠ g • z ∧ v ≠ g • z := by
      simpa [Sym2.mem_iff, eq_comm] using hgz
    exact hb.eq_one_of_sees huv h5.2 h5.1.symm h₁ (h₂ v hv z hz) (h₂ u hu z hz).symm
      ⟨h₂ u hu u hu, h₂ v hv u hu, h₃ z hz u hu⟩ ⟨h₂ u hu v hv, h₂ v hv v hv, h₃ z hz v hv⟩
      ⟨h₄ u hu z hz, h₄ v hv z hz, hb.sees_smul g (h₂ z hz z hz)⟩

variable {ι : Type} {S W E X G C : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace W] [TopologicalSpace E]
  [TopologicalSpace X] [Group G] [MulAction G E] [MulAction G X] {P : Set W}
  {p : E → {x : W // x ∉ P}} {q : X → W} {e : E → X} {j : S → W} {cusp : C → Filter E} {k : X → C}

namespace IsCuspedCover

variable (h : IsCuspedCover (G := G) p q e j cusp k) {κ : ι → Strip S} [T2Space S]
  [SecondCountableTopology S] [IsManifold (𝓡∂ 2) ∞ S] [Finite ι]

include h

/-- The regions over one piece of the surface are translates of each other. -/
theorem exists_smul_mem_component (hp : IsQuotientCoveringMap p G) {a b : E} {s t : S}
    (ha : (p a).1 = j s) (hb : (p b).1 = j t)
    (hst : connectedComponentIn (⋃ i, range (κ i).arc.1)ᶜ s =
      connectedComponentIn (⋃ i, range (κ i).arc.1)ᶜ t) (hs : s ∉ ⋃ i, range (κ i).arc.1)
    (ht : t ∉ ⋃ i, range (κ i).arc.1) :
    ∃ g : G, g • b ∈ connectedComponentIn (offArcs p j κ) a := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  set U := (⋃ i, range (κ i).arc.1)ᶜ
  have hR : IsOpen (connectedComponentIn U s) := (isClosed_iUnion_of_finite fun i =>
    (κ i).isClosed_range_arc).isOpen_compl.connectedComponentIn
  have := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_connectedComponentIn (F := U) (x := s))
  have h1 := (isPreconnected_preimage_interior
    hR.isOpenEmbedding_subtypeVal.isLocalHomeomorph).image _ continuous_subtype_val.continuousOn
  rw [Subtype.image_preimage_coe] at h1
  have hint : ∀ {a : E} {s : S}, (p a).1 = j s → s ∈ (𝓡∂ 2).interior S := fun {a s} ha =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint s).2 fun hs =>
      (p a).2 (ha ▸ (h.mem_iff s).2 hs)
  have hs' : s ∈ connectedComponentIn U s ∩ (𝓡∂ 2).interior S :=
    ⟨mem_connectedComponentIn hs, hint ha⟩
  obtain ⟨m, hm⟩ := ((hR.inter ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))
    ).isConnected_iff_isPathConnected.1 ⟨⟨s, hs'⟩, h1⟩).joinedIn s hs' t
      ⟨hst ▸ mem_connectedComponentIn ht, hint hb⟩
  obtain ⟨f, hf, hf0⟩ := hp.isCoveringMap.exists_path_lifts
    ⟨fun r => ⟨j (m r), fun hP => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hm r).2
      ((h.mem_iff _).1 hP)⟩, (h.isOpenEmbedding_surface.continuous.comp m.continuous).subtype_mk _⟩
    a (Subtype.ext (by simpa using ha.symm))
  have hpf : ∀ r, (p (f r)).1 = j (m r) := fun r => congrArg Subtype.val (congrFun hf r)
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1
    (Subtype.ext ((hpf 1).trans (by simpa using hb.symm)) : p (f 1) = p b)
  have hg : g • b = f 1 := hg
  refine ⟨g, hg.symm ▸ (isPreconnected_range f.continuous).subset_connectedComponentIn ⟨0, hf0⟩ ?_
    (mem_range_self 1)⟩
  rintro _ ⟨r, rfl⟩
  exact ⟨m r, connectedComponentIn_subset _ _ (hm r).1, (hpf r).symm⟩

variable [CircularOrder C] [MulAction G C] [SimplyConnectedSpace E] [SimplyConnectedSpace X]
  [LocallyPathConnectedSpace E] {ι' : Type*} (T : IdealTriangulation G p cusp ι')

include T

omit [SecondCountableTopology S] in
/-- The chords of a cut system, with the pairs of neighbours, form a filling system. -/
theorem isFilling_chords (hκ : IsCutSystem κ) :
    IsFilling G (chords q j k (arcClasses κ) ∪ sides C) := by
  obtain ⟨δ, hδ, hthin⟩ := exists_stripPoint_notMem_arc hκ.disjoint
  exact h.wallPairs_eq T κ δ ▸ h.isFilling T hδ hthin hκ

/-- **An arc can be removed** from a cut system if its pairs of cusps are not needed for a filling
system. -/
theorem isCutSystem_remove (hκ : IsCutSystem κ) {b : Set (Sym2 C)} (hb : IsFilling G b)
    (hbκ : b ⊆ chords q j k (arcClasses κ) ∪ sides C) (i₀ : ι) {u v : C} (huv : u ≠ v)
    (hi : Joins q j k (.mk (κ i₀).arc) u v) (hn : s(u, v) ∉ b) :
    IsCutSystem fun i : {i // i ≠ i₀} => κ i := by
  have hfarey := T.isFareyAction
  have hp := T.isQuotientCoveringMap
  obtain ⟨δ, hδ, hthin⟩ := exists_stripPoint_notMem_arc hκ.disjoint
  refine hκ.remove i₀ fun δ₁ hδ₁ => ?_
  by_contra hc
  push Not at hc
  -- a lift of the strip
  obtain ⟨l, rfl, rfl, rfl⟩ := h.exists_stripLift_of_joins T (δ := δ) hi
  have hw := h.isWallFamily hp.isCoveringMap.continuous hδ hthin
  obtain ⟨τ, c, n, hT, hn', hτ⟩ := h.exists_isWallTree T hδ hthin
  have hgn : ∀ (g : G) (v : offArcs p j κ), g • v.1 ∈ offArcs p j κ := fun g v =>
    connectedComponentIn_subset _ _ (smul_mem_component hp g (mem_connectedComponentIn v.2))
  -- the regions at its two sides are translates of each other
  obtain ⟨g, hg⟩ : ∃ g : G, ∀ m, τ m (n l true) = τ m ⟨g • (n l false).1, hgn g _⟩ := by
    have hδ' : (0 : ℝ) < δ := unitInterval.pos_iff_ne_zero.2 hδ
    set r : ℝ := min (1 / 2) (δ₁ / 2)
    have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
    have hr1 : r ≤ 1 / 2 := min_le_left _ _
    have hr2 : r ≤ δ₁ / 2 := min_le_right _ _
    have hsq : ∀ s : ℝ, |s| = r → ((s, 1 / 2) : ℝ × ℝ) ∈ stripSquare := fun s hs => by
      have := abs_le.1 hs.le
      refine ⟨⟨by simp only; linarith, by simp only; linarith⟩, by norm_num, by norm_num⟩
    have hnorm : ∀ s : ℝ, |s| = r → ‖(stripPoint δ (s, 1 / 2)).1.1‖ = 3 + δ * s := fun s hs => by
      rw [norm_stripPoint, projIcc_of_mem _ (Ioo_subset_Icc_self (hsq s hs).1)]
    have h1 : |(-r)| = r := by rw [abs_neg, abs_of_pos hr0]
    have h2 : |r| = r := abs_of_pos hr0
    have hpt : ∀ s : ℝ, |s| = r →
        (p (l.toCover e (s, 1 / 2))).1 = j ((κ l.1).toFun (stripPoint δ (s, 1 / 2))) :=
      fun s hs => by rw [← h.proj_eq, h.toCover_eq l (hsq s hs), l.2.2]
    have hoff : ∀ s : ℝ, |s| = r →
        (κ l.1).toFun (stripPoint δ (s, 1 / 2)) ∉ ⋃ i, range (κ i).arc.1 := fun s hs =>
      StripLift.notMem_arcs hδ hthin l.1 (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
        (hsq s hs)) fun h0 => hr0.ne' (by rw [← hs, show s = 0 from h0, abs_zero])
    have hrδ : δ * r < δ₁ := by nlinarith [δ.2.2]
    obtain ⟨g, hg⟩ := h.exists_smul_mem_component hp (hpt _ h1) (hpt _ h2)
      (hc _ (by
        show ‖_‖ ∈ Ioo _ _
        rw [hnorm _ h1]
        constructor <;> nlinarith) _ (by
        show ‖_‖ ∈ Ioo _ _
        rw [hnorm _ h2]
        constructor <;> nlinarith)) (hoff _ h1) (hoff _ h2)
    have h3 := hw.mem_component l (hsq _ h1) (neg_ne_zero.2 hr0.ne')
    have h4 := hw.mem_component l (hsq _ h2) hr0.ne'
    rw [h.diff_midLine_eq] at h3 h4
    simp only [Left.neg_neg_iff, hr0, decide_true, not_lt.2 hr0.le, decide_false, ← hn'] at h3 h4
    refine ⟨g, (hτ _ _).2 ?_⟩
    rw [connectedComponentIn_eq h3, connectedComponentIn_eq hg,
      ← connectedComponentIn_eq (smul_mem_component hp g h4)]
    exact mem_connectedComponentIn (hgn g _)
  -- so four cusps see each other
  have hsee : ∀ x y, (∃ w, (∀ m, τ m (n l true) = τ m w) ∧ Access κ p q e j k x w) →
      (∃ w, (∀ m, τ m (n l true) = τ m w) ∧ Access κ p q e j k y w) → Sees b x y := by
    rintro x y ⟨w, hw, hx⟩ ⟨w', hw', hy⟩ s hs
    have h1 := hT.sees_of_access hx hy fun m => (hw m).symm.trans (hw' m)
    rw [h.wallPairs_eq T] at h1
    exact h1 s (hbκ hs)
  have hu := fun ε => hT.access_left l ε
  have hv := fun ε => hT.access_right l ε
  have hg1 : g = 1 := by
    refine hb.eq_one_of_sees_smul huv hn (hsee _ _ ⟨_, fun _ => rfl, hu true⟩
      ⟨_, fun _ => rfl, hv true⟩) fun x hx y hy => hsee _ _ ⟨_, fun _ => rfl, ?_⟩ ⟨_, hg, ?_⟩
    · rcases Sym2.mem_iff.1 hx with rfl | rfl
      exacts [hu true, hv true]
    · rcases Sym2.mem_iff.1 hy with rfl | rfl
      exacts [h.access_smul T g (hu false), h.access_smul T g (hv false)]
  subst hg1
  have h1 := hg l
  simp only [one_smul, hT.self] at h1
  exact absurd h1 (by decide)

/-- Every filling system beneath a cut system is given by a part of the cut system. -/
theorem exists_isCutSystem_of_subset (hκ : IsCutSystem κ) {b : Set (Sym2 C)} (hb : IsFilling G b)
    (hbκ : b ⊆ chords q j k (arcClasses κ) ∪ sides C) :
    ∃ (ι' : Type) (_ : Finite ι') (κ' : ι' → Strip S), IsCutSystem κ' ∧
      chords q j k (arcClasses κ') ∪ sides C = b := by
  induction hN : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | _ N ih =>
    subst hN
    have hside : sides C ⊆ b := by
      rintro _ ⟨x, y, rfl, hxy, hz⟩
      exact hb.side_mem x y hxy hz
    by_cases hall : chords q j k (arcClasses κ) ⊆ b
    · exact ⟨ι, inferInstance, κ, hκ, (union_subset hall hside).antisymm hbκ⟩
    · obtain ⟨s, hs, hsb⟩ := not_subset.1 hall
      obtain ⟨i₀, u, v, huv, hi, rfl⟩ : ∃ i₀ u v, u ≠ v ∧ Joins q j k (.mk (κ i₀).arc) u v ∧
          s = s(u, v) := by
        induction s using Sym2.ind with
        | _ u v =>
          obtain ⟨huv, i₀, hi | hi⟩ := mem_chords_arcClasses.1 hs
          exacts [⟨i₀, u, v, huv, hi, rfl⟩, ⟨i₀, v, u, huv.symm, hi, Sym2.eq_swap⟩]
      refine ih _ ?_ (h.isCutSystem_remove T hκ hb hbκ i₀ huv hi hsb) (fun t ht => ?_) rfl
      · exact Finite.card_subtype_lt (x := i₀) (by simp)
      refine (hbκ ht).imp_left fun h1 => ?_
      induction t using Sym2.ind with
      | _ x y =>
        obtain ⟨hxy, i, h2⟩ := mem_chords_arcClasses.1 h1
        refine mem_chords_arcClasses.2 ⟨hxy, ⟨i, ?_⟩, h2⟩
        rintro rfl
        rcases h2 with h2 | h2
        all_goals
          obtain ⟨g, rfl, rfl⟩ := h.exists_smul_eq_of_joins T h2 hi
          have := hb.smul_mem g _ _ ht
        exacts [hsb this, hsb (by rwa [Sym2.eq_swap])]

omit [SecondCountableTopology S] in
/-- **An arc can be added** to a cut system between cusps that see each other. -/
theorem exists_strip_of_sees [LocallyPathConnectedSpace X] (hκ : IsCutSystem κ) {u v : C}
    (huv : u ≠ v) (hn : s(u, v) ∉ chords q j k (arcClasses κ) ∪ sides C)
    (hsee : Sees (chords q j k (arcClasses κ) ∪ sides C) u v) :
    ∃ d : Strip S, (∀ i, Disjoint (range d.arc.1) (range (κ i).arc.1)) ∧
      Joins q j k (.mk d.arc) u v := by
  have hb := h.isFilling_chords T hκ
  have := T.isFareyAction
  obtain ⟨w, w', hw⟩ := hb.exists_isWedge (isFreePart T u) huv hn
  obtain ⟨δ, hδ, hthin⟩ := exists_stripPoint_notMem_arc hκ.disjoint
  obtain ⟨τ, c, n, hT, -, hτ⟩ := h.exists_isWallTree T hδ hthin
  have hl : ∀ {x y}, Sees (chords q j k (arcClasses κ) ∪ sides C) x y →
      ∀ l : StripLift q j κ δ, ¬ Crosses s(k (l.2.1 (0, 0)), k (l.2.1 (0, 1))) s(x, y) :=
    fun hxy => sees_wallPairs_iff.1 (h.wallPairs_eq T κ δ ▸ hxy)
  have hself : ∀ x, Sees (chords q j k (arcClasses κ) ∪ sides C) x x := fun x => .refl _ x
  have hwu := hb.sees_of_mem hw.left_mem
  have hwv := hw.sees_right hb hsee
  obtain ⟨ρ, hρ⟩ := hT.exists_region huv (fun e => hn (e ▸ hw.left_mem))
    (hb.ne _ _ hw.left_mem).symm (hl hsee) (hl hwv) (hl hwu.symm)
  obtain ⟨a, ha, haρ⟩ := hρ u (hl (hself u)) (hl hsee.symm) (hl hwu.symm)
  obtain ⟨a', ha', haρ'⟩ := hρ v (hl hsee) (hl (hself v)) (hl hwv.symm)
  obtain ⟨d, f, hd, hf, rfl, rfl⟩ := h.exists_strip_of_access hκ huv ha ha'
    ((hτ _ _).1 fun m => (haρ m).trans (haρ' m).symm)
  exact ⟨d, fun i => disjoint_left.2 fun x hx hi => hd hx (mem_iUnion.2 ⟨i, hi⟩),
    d.arc, f, rfl, hf, rfl, rfl⟩

/-- **Every filling system is that of a cut system.** -/
theorem exists_isCutSystem [LocallyPathConnectedSpace X] (hκ : IsCutSystem κ) {b : Set (Sym2 C)}
    (hb : IsFilling G b) : ∃ (ι' : Type) (_ : Finite ι') (κ' : ι' → Strip S), IsCutSystem κ' ∧
      chords q j k (arcClasses κ') ∪ sides C = b := by
  have := T.isFareyAction
  refine mem_of_toggles T (X := {b | ∃ (ι' : Type) (_ : Finite ι') (κ' : ι' → Strip S),
    IsCutSystem κ' ∧ chords q j k (arcClasses κ') ∪ sides C = b}) ?_
    ⟨_, ι, inferInstance, κ, hκ, rfl⟩ ?_ ?_ hb
  · rintro _ ⟨ι', _, κ', hκ', rfl⟩
    exact h.isFilling_chords T hκ'
  · rintro _ ⟨ι', _, κ', hκ', rfl⟩ u v huv hn hsee -
    obtain ⟨d, hd, hj⟩ := h.exists_strip_of_sees T hκ' huv hn hsee
    refine ⟨Option ι', inferInstance, _, hκ'.insert d hd, ?_⟩
    ext s
    induction s using Sym2.ind with
    | _ x y =>
      have ht : s(x, y) ∈ translates G u v ↔
          x ≠ y ∧ (Joins q j k (.mk d.arc) x y ∨ Joins q j k (.mk d.arc) y x) := by
        constructor
        · rintro ⟨g, hg⟩
          have hne := (MulAction.injective g).ne huv
          obtain ⟨γ, f, hγ, hf, rfl, rfl⟩ := hj
          have hg' := hγ ▸ (h.joins_mk_iff T hf).2 ⟨g, rfl, rfl⟩
          obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hg
          exacts [⟨hne, .inl hg'⟩, ⟨hne.symm, .inr hg'⟩]
        · rintro ⟨-, h1 | h1⟩
          all_goals obtain ⟨g, rfl, rfl⟩ := h.exists_smul_eq_of_joins T hj h1
          exacts [⟨g, rfl⟩, ⟨g, Sym2.eq_swap⟩]
      simp only [mem_union, mem_chords_arcClasses, Option.exists, Option.elim, ht]
      rw [and_or_left, or_assoc, or_comm]
  · rintro _ ⟨ι', _, κ', hκ', rfl⟩ u v - hb'
    exact h.exists_isCutSystem_of_subset T hκ' hb' sdiff_subset

end IsCuspedCover

end StatementNotions.OpenModuli
