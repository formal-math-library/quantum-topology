import Canon.Geometry.Metric.CATZero
import Canon.Lemmas.Geometry.Hyperbolic.SlimFourPoint
import Canon.Lemmas.GroupTheory.Quasiconvex.Walks
import Canon.Lemmas.GroupTheory.WordHyperbolicAction.Quasiconvex
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.SvarcMilnor

/-!
# Word-hyperbolic groups by their actions

A group is word-hyperbolic exactly when it acts properly and cocompactly by isometries on a
nonempty geodesic space with slim triangles.  In one direction the space is the realisation of a
Cayley graph with the action by left multiplication.  The other is the lemma of Švarc and Milnor:
a compact set whose translates cover the space has a neighbourhood which only finitely many
elements move to a set that meets it, so that a geodesic of bounded length passes boundedly many of
the translates, in finitely many ways.

## Main results

* `RefinedNotions.isWordHyperbolic_of_isGeometricAction`: a group that acts geometrically on a
  hyperbolic space is word-hyperbolic.
* `RefinedNotions.isWordHyperbolic_iff_exists_isGeometricAction`: the comparison of the definitions.
-/

open Set EMetric
open scoped Pointwise

namespace RefinedNotions

universe u v

section Action

variable {G : Type u} [Group G] {X : Type v} [PseudoEMetricSpace X] [MulAction G X]

/-- A compact set has a neighbourhood that only finitely many elements of a proper action move to a
set meeting it. -/
theorem exists_isOpen_finite_meeting (hG : IsGeometricAction G X) {K : Set X} (hK : IsCompact K) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ {g : G | (g • U ∩ U).Nonempty}.Finite := by
  obtain ⟨hiso, hprop, -⟩ := hG
  choose r hr hfin using hprop
  have hed : ∀ (g : G) (x y : X), edist (g • x) (g • y) = edist x y := fun g x y => hiso g x y
  let B : X → Set X := fun x => Metric.eball x (ENNReal.ofReal (r x / 4))
  have hB : ∀ x, x ∈ B x := fun x =>
    Metric.mem_eball_self (ENNReal.ofReal_pos.2 (by linarith [hr x]))
  -- finitely many elements move one small ball to a set meeting another
  have key : ∀ x y : X, r x ≤ r y → {g : G | (g • B x ∩ B y).Nonempty}.Finite := by
    intro x y hxy
    rcases Set.eq_empty_or_nonempty {g : G | (g • B x ∩ B y).Nonempty} with he | ⟨g₀, hg₀⟩
    · rw [he]; exact Set.finite_empty
    refine ((hfin y).image fun h => h * g₀).subset fun g hg => ⟨g * g₀⁻¹, ?_, by group⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, hay⟩ := hg₀
    obtain ⟨_, ⟨b, hb, rfl⟩, hby⟩ := hg
    simp only [B, Metric.mem_eball] at ha hb hay hby
    have hry : ENNReal.ofReal (r y / 4) ≤ ENNReal.ofReal (r y) :=
      ENNReal.ofReal_le_ofReal (by linarith [hr y])
    refine ⟨g • b, ⟨g₀ • b, ?_, by simp [← mul_smul]⟩, Metric.mem_eball.2 (hby.trans_le hry)⟩
    refine Metric.mem_eball.2 ?_
    calc edist (g₀ • b) y ≤ edist (g₀ • b) (g₀ • x) + edist (g₀ • x) (g₀ • a)
          + edist (g₀ • a) y := edist_triangle4 _ _ _ _
      _ = edist b x + edist a x + edist (g₀ • a) y := by rw [hed, hed, edist_comm x a]
      _ < ENNReal.ofReal (r y / 4) + ENNReal.ofReal (r y / 4) + ENNReal.ofReal (r y / 4) := by
          have h1 : ENNReal.ofReal (r x / 4) ≤ ENNReal.ofReal (r y / 4) :=
            ENNReal.ofReal_le_ofReal (by linarith)
          exact ENNReal.add_lt_add (ENNReal.add_lt_add (hb.trans_le h1) (ha.trans_le h1)) hay
      _ ≤ ENNReal.ofReal (r y) := by
          rw [← ENNReal.ofReal_add (by linarith [hr y]) (by linarith [hr y]),
            ← ENNReal.ofReal_add (by linarith [hr y]) (by linarith [hr y])]
          exact ENNReal.ofReal_le_ofReal (by linarith [hr y])
  have key' : ∀ x y : X, {g : G | (g • B x ∩ B y).Nonempty}.Finite := by
    intro x y
    rcases le_total (r x) (r y) with h | h
    · exact key x y h
    · refine ((key y x h).image fun g => g⁻¹).subset fun g hg => ⟨g⁻¹, ?_, inv_inv g⟩
      obtain ⟨_, ⟨a, ha, rfl⟩, hay⟩ := hg
      exact ⟨a, ⟨g • a, hay, by simp⟩, ha⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : X => B x) (fun x => Metric.isOpen_eball)
    fun x _ => Set.mem_iUnion.2 ⟨x, hB x⟩
  refine ⟨⋃ x ∈ t, B x, isOpen_biUnion fun x _ => Metric.isOpen_eball, ht, ?_⟩
  refine (t.finite_toSet.biUnion fun x _ => t.finite_toSet.biUnion fun y _ => key' x y).subset ?_
  rintro g ⟨_, ⟨a, ha, rfl⟩, hga⟩
  obtain ⟨x, hx, hax⟩ := Set.mem_iUnion₂.1 ha
  obtain ⟨y, hy, hay⟩ := Set.mem_iUnion₂.1 hga
  exact Set.mem_biUnion hx (Set.mem_biUnion hy ⟨g • a, ⟨a, hax, rfl⟩, hay⟩)

/-- In a geodesic space, finitely many elements of a geometric action move a point a bounded way:
a geodesic passes boundedly many of the translates of a compact set, and from one to the next there
are finitely many ways. -/
theorem finite_setOf_edist_smul_le (hX : ∀ x y : X, ∃ (γ : ℝ → X) (L : ℝ), IsGeodesic γ L x y)
    (hG : IsGeometricAction G X) (o : X) (R : ℝ) :
    {g : G | edist o (g • o) ≤ ENNReal.ofReal R}.Finite := by
  obtain ⟨K, hK, hcov⟩ := hG.2.2
  obtain ⟨U, hU, hKU, hfin⟩ := exists_isOpen_finite_meeting hG hK
  obtain ⟨ε, hε, hεU⟩ := hK.exists_thickening_subset_open hU hKU
  have hed : ∀ (g : G) (x y : X), edist (g • x) (g • y) = edist x y := fun g x y => hG.1 g x y
  have hmem : ∀ x : X, ∃ g : G, g⁻¹ • x ∈ K := fun x => by
    obtain ⟨g, y, hy, hyx⟩ := Set.mem_iUnion.1 (hcov.symm ▸ Set.mem_univ x)
    exact ⟨g, by rw [← hyx]; simpa using hy⟩
  set T := {g : G | (g • U ∩ U).Nonempty} with hT
  -- neighbouring translates
  have hstep : ∀ (x y : X) (h g : G), h⁻¹ • x ∈ K → g⁻¹ • y ∈ K →
      edist x y ≤ ENNReal.ofReal (ε / 2) → h⁻¹ * g ∈ T := by
    intro x y h g hx hy hxy
    refine ⟨h⁻¹ • y, ⟨g⁻¹ • y, hKU hy, by simp [← mul_smul]⟩, hεU ?_⟩
    refine (Metric.mem_thickening_iff_exists_edist_lt _ _).2 ⟨h⁻¹ • x, hx, ?_⟩
    rw [hed, edist_comm]
    exact hxy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith))
  have hchain : ∀ n : ℕ, {g : G | ∃ x ∈ K, ∃ y : X, g⁻¹ • y ∈ K ∧
      edist x y ≤ ENNReal.ofReal (n * (ε / 2))}.Finite := by
    intro n
    induction n with
    | zero =>
      refine hfin.subset fun g ⟨x, hx, y, hy, hxy⟩ => ?_
      simpa using hstep x y 1 g (by simpa using hx) hy (hxy.trans (by simp))
    | succ n ih =>
      refine (ih.mul hfin).subset fun g ⟨x, hx, y, hy, hxy⟩ => ?_
      obtain ⟨γ, L, hL, h0, h1, hγ⟩ := hX x y
      have hLe : L ≤ (n + 1 : ℕ) * (ε / 2) := by
        have h2 := hγ 0 ⟨le_rfl, hL⟩ L ⟨hL, le_rfl⟩
        rw [h0, h1, zero_sub, abs_neg, abs_of_nonneg hL] at h2
        rw [h2] at hxy
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hxy
      set s := min (n * (ε / 2)) L with hs
      have hs0 : 0 ≤ s := le_min (by positivity) hL
      have hsL : s ≤ L := min_le_right _ _
      obtain ⟨h, hh⟩ := hmem (γ s)
      refine ⟨h, ⟨x, hx, γ s, hh, ?_⟩, h⁻¹ * g, hstep (γ s) y h g hh hy ?_, by group⟩
      · rw [← h0, hγ 0 ⟨le_rfl, hL⟩ s ⟨hs0, hsL⟩, zero_sub, abs_neg, abs_of_nonneg hs0]
        exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
      · rw [← h1, hγ s ⟨hs0, hsL⟩ L ⟨hL, le_rfl⟩, abs_sub_comm, abs_of_nonneg (by linarith)]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases min_cases (n * (ε / 2)) L with h | h
        · rw [hs, h.1]; push_cast at hLe; linarith
        · rw [hs, h.1]; linarith
  obtain ⟨g₀, hg₀⟩ := hmem o
  obtain ⟨n, hn⟩ := exists_nat_ge (R / (ε / 2))
  refine ((hchain n).preimage ((MulAut.conj g₀⁻¹).injective.injOn)).subset fun g hg => ?_
  refine ⟨g₀⁻¹ • o, hg₀, g₀⁻¹ • g • o, ?_, ?_⟩
  · simpa [← mul_smul, mul_assoc] using hg₀
  · rw [hed]
    exact hg.trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).1 hn))

/-- **The lemma of Švarc and Milnor for hyperbolic spaces**: a group that acts properly and
cocompactly by isometries on a nonempty geodesic space with slim triangles is word-hyperbolic. -/
theorem isWordHyperbolic_of_isGeometricAction [Nonempty X] {δ : ℝ} (hX : IsSlimHyperbolic X δ)
    (hG : IsGeometricAction G X) : Group.IsWordHyperbolic G := by
  have hfin : ∀ x y : X, edist x y ≠ ⊤ := fun x y => by
    obtain ⟨γ, L, hL, h0, h1, hγ⟩ := hX.1 x y
    rw [← h0, ← h1, hγ 0 ⟨le_rfl, hL⟩ L ⟨hL, le_rfl⟩]
    exact ENNReal.ofReal_ne_top
  let _ := PseudoEMetricSpace.toPseudoMetricSpace hfin
  obtain ⟨o⟩ := ‹Nonempty X›
  obtain ⟨η, hη0, hη⟩ := EMetric.IsSlimHyperbolic.exists_fourPoint hX
  let φ : G →* (X ≃ᵢ X) :=
    { toFun := fun g => ⟨MulAction.toPerm g, hG.1 g⟩
      map_one' := by ext x; exact one_smul G x
      map_mul' := fun g h => by ext x; exact mul_smul g h x }
  have hφ : ∀ (g : G) (x : X), φ g x = g • x := fun _ _ => rfl
  obtain ⟨K, hK, hcov⟩ := hG.2.2
  obtain ⟨D, hD⟩ := hK.isBounded.subset_closedBall o
  refine Group.isWordHyperbolic_of_orbit φ (o := o) hη hη0
    (EMetric.IsSlimHyperbolic.exists_segment hX) (D := D) (fun x => ?_) fun r => ?_
  · obtain ⟨g, y, hy, rfl⟩ := Set.mem_iUnion.1 (hcov.symm ▸ Set.mem_univ x)
    refine ⟨g, ?_⟩
    rw [hφ, (hG.1 g).dist_eq]
    exact Metric.mem_closedBall.1 (hD hy)
  · refine (finite_setOf_edist_smul_le hX.1 hG o r).subset fun g hg => ?_
    simp only [Set.mem_ofPred_eq, edist_dist] at hg ⊢
    exact ENNReal.ofReal_le_ofReal hg

end Action

section Cayley

open SimpleGraph SimpleGraph.MetricGraph

variable {G : Type u} [Group G] (S : Set G)

/-- Left multiplication carries closed edges of a Cayley graph to closed edges. -/
theorem mapDomain_mem_closedEdge (g u v : G) {p : G →₀ ℝ} (hp : p ∈ closedEdge u v) :
    p.mapDomain (g * ·) ∈ closedEdge (g * u) (g * v) := by
  obtain ⟨t, ht, rfl⟩ := hp
  refine ⟨t, ht, ?_⟩
  beta_reduce
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]

/-- Left multiplication keeps points of one edge of a Cayley graph in one edge. -/
theorem inCommonEdge_mapDomain (g : G) {p q : G →₀ ℝ} (h : (mulCayley S).InCommonEdge p q) :
    (mulCayley S).InCommonEdge (p.mapDomain (g * ·)) (q.mapDomain (g * ·)) := by
  obtain ⟨u, v, huv, hp, hq⟩ := h
  refine ⟨g * u, g * v, huv.imp (congrArg _) fun h => ?_, mapDomain_mem_closedEdge g u v hp,
    mapDomain_mem_closedEdge g u v hq⟩
  rw [mulCayley_adj] at h ⊢
  simpa [mul_assoc] using h

/-- The group acts on the realisation of its Cayley graph by left multiplication. -/
noncomputable abbrev cayleyAction : MulAction G (MetricGraph (mulCayley S)) where
  smul g p := (⟨p.1.mapDomain (g * ·), inCommonEdge_mapDomain S g p.2⟩ :
    RealisationPoint (mulCayley S))
  one_smul p := Subtype.ext (by
    change p.1.mapDomain (1 * ·) = p.1
    simp only [one_mul]
    exact Finsupp.mapDomain_id)
  mul_smul g h p := Subtype.ext (by
    change p.1.mapDomain (g * h * ·) = (p.1.mapDomain (h * ·)).mapDomain (g * ·)
    rw [← Finsupp.mapDomain_comp]
    congr 1
    funext x
    exact mul_assoc g h x)

/-- Left multiplication does not lengthen the distances of the realisation of a Cayley graph. -/
theorem edist_cayleyAction_le (g : G) (p q : MetricGraph (mulCayley S)) :
    EDist.edist ((cayleyAction S).smul g p) ((cayleyAction S).smul g q) ≤ EDist.edist p q := by
  change pathEDist _ _ ≤ pathEDist p q
  refine le_iInf fun n => le_iInf fun x => le_iInf fun ⟨h0, hn, hx⟩ => ?_
  refine (pathEDist_le (n := n) (x := fun i => (cayleyAction S).smul g (x i))
    ⟨by rw [← h0], by rw [← hn], fun i hi => inCommonEdge_mapDomain S g (hx i hi)⟩).trans
    (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [halfTotal]
  congr 2
  change (((x i).1.mapDomain (g * ·) - (x (i + 1)).1.mapDomain (g * ·)).sum fun _ r => |r|) = _
  have e : (x i).1.mapDomain (g * ·) - (x (i + 1)).1.mapDomain (g * ·) =
      ((x i).1 - (x (i + 1)).1).mapDomain (g * ·) := by
    simpa using (map_sub (Finsupp.mapDomain.addMonoidHom (M := ℝ) (g * ·)) (x i).1
      (x (i + 1)).1).symm
  rw [e, Finsupp.sum_mapDomain_index_inj (mul_right_injective g)]

/-- The points of a closed edge of the realisation of a graph form a compact set. -/
theorem isCompact_setOf_mem_closedEdge {V : Type u} {Γ : SimpleGraph V} {a b : V}
    (h : a = b ∨ Γ.Adj a b) : IsCompact {p : MetricGraph Γ | p.1 ∈ closedEdge a b} := by
  rcases eq_or_ne a b with rfl | hab
  · have e : {p : MetricGraph Γ | p.1 ∈ closedEdge a a} = {ofVertex a} := by
      ext p
      refine ⟨fun ⟨t, _, ht⟩ => Subtype.ext ?_, fun hp => hp ▸ left_mem_closedEdge a a⟩
      rw [← ht]
      simp [ofVertex]
    exact e ▸ isCompact_singleton
  · let f : Icc (0 : ℝ) 1 → MetricGraph Γ := fun t =>
      (⟨Finsupp.single a (1 - t.1) + Finsupp.single b t.1, a, b, h, ⟨t, t.2, rfl⟩,
        ⟨t, t.2, rfl⟩⟩ : RealisationPoint Γ)
    have hf : LipschitzWith 1 f := fun s t => by
      obtain ⟨h0, γ, hγ0, hγL, hγ⟩ := joinedBy_of_inCommonEdge (p := f s) (q := f t)
        ⟨a, b, h, ⟨s, s.2, rfl⟩, ⟨t, t.2, rfl⟩⟩
      have h1 := hγ 0 ⟨le_rfl, h0⟩ _ ⟨h0, le_rfl⟩
      rw [hγ0, hγL, zero_sub, abs_neg, abs_of_nonneg h0, edgeGap_eq_abs hab rfl rfl] at h1
      rwa [ENNReal.coe_one, one_mul, Subtype.edist_eq, edist_dist, Real.dist_eq]
    have e : {p : MetricGraph Γ | p.1 ∈ closedEdge a b} = range f := by
      ext p
      exact ⟨fun ⟨t, ht, hp⟩ => ⟨⟨t, ht⟩, Subtype.ext hp⟩, fun ⟨t, ht⟩ => ht ▸ ⟨t, t.2, rfl⟩⟩
    exact e ▸ isCompact_range hf.continuous

/-- The action of a finitely generated group on the realisation of its Cayley graph is proper and
cocompact, by isometries. -/
theorem isGeometricAction_cayley (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) :
    letI := cayleyAction S
    IsGeometricAction G (MetricGraph (mulCayley S)) := by
  let _ := cayleyAction S
  have hc := connected_mulCayley hgen
  have hle : ∀ (g : G) (p q : MetricGraph (mulCayley S)),
      EDist.edist (g • p) (g • q) ≤ EDist.edist p q := edist_cayleyAction_le S
  have hiso : ∀ (g : G) (p q : MetricGraph (mulCayley S)),
      EDist.edist (g • p) (g • q) = EDist.edist p q := fun g p q =>
    (hle g p q).antisymm (by simpa using hle g⁻¹ (g • p) (g • q))
  have hv : ∀ g a : G, g • (ofVertex a : MetricGraph (mulCayley S)) = ofVertex (g * a) :=
    fun g a => Subtype.ext (Finsupp.mapDomain_single (f := (g * ·)))
  refine ⟨fun g p q => hiso g p q, fun p => ⟨1, one_pos, ?_⟩, ?_⟩
  · obtain ⟨a, ha⟩ := exists_edist_ofVertex_le_one p
    refine ((finite_setOf_dist_mulCayley_le hgen hS a 4).preimage
      (mul_left_injective a).injOn).subset ?_
    rintro g ⟨_, ⟨q, hq, rfl⟩, hgq⟩
    rw [ENNReal.ofReal_one, Metric.mem_eball] at hq hgq
    have h1 : EDist.edist (ofVertex a : MetricGraph (mulCayley S)) (ofVertex (g * a)) ≤ 4 := by
      calc EDist.edist (ofVertex a : MetricGraph (mulCayley S)) (ofVertex (g * a))
          ≤ EDist.edist (ofVertex a : MetricGraph (mulCayley S)) p + EDist.edist p (g • q) +
              EDist.edist (g • q) (ofVertex (g * a)) := edist_triangle4 _ _ _ _
        _ ≤ 1 + 1 + (1 + 1) := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · rwa [PseudoEMetricSpace.edist_comm]
            · rw [PseudoEMetricSpace.edist_comm]; exact hgq.le
            · rw [← hv, hiso]
              exact (edist_triangle q p _).trans (add_le_add hq.le ha)
        _ = 4 := by norm_num
    rw [edist_ofVertex hc] at h1
    exact_mod_cast h1
  · refine ⟨⋃ s ∈ insert 1 S, {p | p.1 ∈ closedEdge 1 s}, (hS.insert 1).isCompact_biUnion
      fun s hs => isCompact_setOf_mem_closedEdge ?_, Set.eq_univ_of_forall fun p => ?_⟩
    · rcases eq_or_ne 1 s with h | h
      · exact Or.inl h
      · exact Or.inr ((mulCayley_adj S 1 s).2 ⟨h, by simpa using Or.inl (hs.resolve_left h.symm)⟩)
    obtain ⟨u, v, huv, hp, -⟩ := p.2
    have key : ∀ a b : G, p.1 ∈ closedEdge a b → a⁻¹ * b ∈ insert 1 S →
        p ∈ ⋃ g : G, (fun q => g • q) '' ⋃ s ∈ insert 1 S,
          {p : MetricGraph (mulCayley S) | p.1 ∈ closedEdge 1 s} := fun a b hab hs => by
      refine Set.mem_iUnion.2 ⟨a, a⁻¹ • p, Set.mem_biUnion hs ?_, smul_inv_smul a p⟩
      have := mapDomain_mem_closedEdge a⁻¹ a b hab
      rwa [inv_mul_cancel] at this
    rcases huv with rfl | huv
    · exact key u u hp (Or.inl (inv_mul_cancel u))
    · rcases ((mulCayley_adj S u v).1 huv).2 with h | h
      · exact key u v hp (Or.inr h)
      · exact key v u (closedEdge_comm u v ▸ hp) (Or.inr h)

/-- **Word-hyperbolic groups by their actions.**  A group is word-hyperbolic exactly when it acts
properly discontinuously and cocompactly by isometries on a nonempty metric space that is geodesic
and has slim triangles. -/
theorem isWordHyperbolic_iff_exists_isGeometricAction (G : Type u) [Group G] :
    Group.IsWordHyperbolic G ↔ ∃ (X : Type u) (_ : MetricSpace X) (_ : MulAction G X) (δ : ℝ),
      Nonempty X ∧ IsSlimHyperbolic X δ ∧ IsGeometricAction G X := by
  refine ⟨fun ⟨S, hS, hgen, δ, hδ⟩ => ?_, fun ⟨X, _, _, δ, _, hX, hG⟩ =>
    isWordHyperbolic_of_isGeometricAction hX hG⟩
  exact ⟨(mulCayley S).MetricGraph,
    EMetricSpace.toMetricSpace (edist_ne_top (connected_mulCayley hgen)),
    cayleyAction S, δ, ⟨ofVertex 1⟩, hδ, isGeometricAction_cayley S hS hgen⟩

end Cayley

end RefinedNotions
