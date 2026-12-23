/-
The outer set of a crushing sphere in the surgery along the sphere.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.OuterSet
import Canon.NormalSurfaces.Crushing.Proofs.BandSurgery
import Canon.NormalSurfaces.Crushing.Proofs.OuterBalls

/-!
# The outer space

The surgery of a closed manifold along a crushing sphere is a manifold in which the outer set is
what lies outside finitely many disjoint open balls: one round each vertex and one at each new
point.

## Main results

* `NormalSurfaces.IsCrushingSphere.exists_outerSpace`: the balls.
-/

open Set Metric Topology Function NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

namespace FamilySurgery

variable {ι W V : Type} [TopologicalSpace W] [TopologicalSpace V] (s : FamilySurgery ι W V)

/-- A cap off its centre is the image of its side of the bicollar. -/
theorem exists_cap_eq_map (i : ι) (b : Bool) {y : (EuclideanSpace ℝ (Fin 3))} (hy : y ≠ 0) :
    ∃ u, s.cap i b y = s.map (s.c i (u, cond b ‖y‖ (-‖y‖))) := by
  obtain ⟨u, t, ht, rfl⟩ := exists_pos_smul_eq hy
  refine ⟨u, ?_⟩
  rw [show ‖t • (u : (EuclideanSpace ℝ (Fin 3)))‖ = t by simp [norm_smul, abs_of_pos ht]]
  cases b
  · simpa using (s.map_neg i u (-t) (neg_lt_zero.2 ht)).symm
  · exact (s.map_pos i u t ht).symm

/-- Two caps are disjoint. -/
theorem cap_ne_cap_of_ne (i : ι) {b b' : Bool} (hb : b ≠ b') (y y' : EuclideanSpace ℝ (Fin 3)) :
    s.cap i b y ≠ s.cap i b' y' := by
  intro hy
  rcases eq_or_ne y 0 with rfl | h0 <;> rcases eq_or_ne y' 0 with rfl | h0'
  · exact hb (congrArg Prod.snd (@s.injective_centre (i, b) (i, b') hy))
  · exact s.cap_notMem_centres h0' ⟨(i, b), hy⟩
  · exact s.cap_notMem_centres h0 ⟨(i, b'), hy.symm⟩
  · obtain ⟨u, hu⟩ := s.exists_cap_eq_map i b h0
    obtain ⟨u', hu'⟩ := s.exists_cap_eq_map i b' h0'
    have hm : ∀ (b : Bool) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (y : EuclideanSpace ℝ (Fin 3)), y ≠ 0 →
        s.c i (u, cond b ‖y‖ (-‖y‖)) ∈ s.middlesᶜ := fun b u y hy hm => by
      have := s.c_mem_middles_iff.1 hm
      cases b <;> simp [hy] at this
    have := congrArg Prod.snd ((s.isOpenEmbedding_c i).injective
      (s.injOn_map (hm b u _ h0) (hm b' u' _ h0') (hu.symm.trans (hy.trans hu'))))
    have h1 := norm_pos_iff.2 h0
    have h2 := norm_pos_iff.2 h0'
    cases b <;> cases b' <;>
      first
        | exact hb rfl
        | (simp only [cond_true, cond_false] at this; linarith)

/-- A point off the middles is in the scaled caps at some radii just when it is in the bicollar at
those heights. -/
theorem exists_cap_smul_eq_map_iff (i : ι) {k : ℝ} (hk : 0 < k) {z : W} (hz : z ∈ s.middlesᶜ)
    (p : ℝ → Prop) :
    (∃ b, ∃ y : EuclideanSpace ℝ (Fin 3), p ‖y‖ ∧ s.cap i b (k • y) = s.map z) ↔
      ∃ u r, p (|r| / k) ∧ s.c i (u, r) = z := by
  constructor
  · rintro ⟨b, y, hy, e⟩
    have hy0 : k • y ≠ 0 := fun h0 => s.map_notMem_centres hz ⟨(i, b), by rw [← e, h0]⟩
    obtain ⟨u, hu⟩ := s.exists_cap_eq_map i b hy0
    rw [norm_smul, Real.norm_of_nonneg hk.le] at hu
    refine ⟨u, _, ?_, s.injOn_map (fun hm => ?_) hz (hu.symm.trans e)⟩
    · cases b <;> simpa [abs_of_pos hk, mul_div_cancel_left₀ _ hk.ne'] using hy
    · have := s.c_mem_middles_iff.1 hm
      cases b <;> simp [hk.ne', (smul_ne_zero_iff.1 hy0).2] at this
  · rintro ⟨u, r, hr, rfl⟩
    have hr0 : r ≠ 0 := fun h0 => hz (s.c_mem_middles_iff.2 h0)
    refine ⟨decide (0 < r), (|r| / k) • (u : EuclideanSpace ℝ (Fin 3)), ?_, ?_⟩
    · rwa [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg (by positivity)]
    · rw [smul_smul, mul_div_cancel₀ _ hk.ne']
      rcases lt_or_gt_of_ne hr0 with h' | h'
      · rw [s.map_neg i u r h', abs_of_neg h', decide_eq_false (not_lt.2 h'.le)]
      · rw [s.map_pos i u r h', abs_of_pos h', decide_eq_true h']

end FamilySurgery

/-- A height is below a bound when the real number is. -/
theorem abs_collarHeight_lt_iff {η δ r : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    (|collarHeight (η + δ) r| < η ↔ |r| < η / δ) ∧
      (|collarHeight (η + δ) r| = η ↔ |r| = η / δ) := by
  have h : |collarHeight (η + δ) r| = (η + δ) * |r| / (1 + |r|) := by
    have hval : (orderIsoIooNegOneOne ℝ r : ℝ) = r / (1 + |r|) := by
      simp [orderIsoIooNegOneOne, codRestrict]
    rw [collarHeight, hval, ← mul_div_assoc, abs_div, abs_mul, abs_of_pos (add_pos hη hδ),
      abs_of_pos (by positivity : (0 : ℝ) < 1 + |r|)]
  rw [h, div_lt_iff₀ (by positivity), lt_div_iff₀ hδ, div_eq_iff (by positivity),
    eq_div_iff hδ.ne']
  constructor <;> constructor <;> intro <;> linarith

/-- In the main slab the offset decides the narrower slabs. -/
theorem IsFlatCoordinates.mem_mainSlab_iff_flatOffset {τ : Type} {g : TetrahedralGluing τ}
    {x : τ × Fin 10 → ℕ} (hx : IsFlatCoordinates g x) {ν : τ × Fin 10 × ℕ → ZMod 2}
    (hν : IsSideChoice g x ν) {δ : ℝ} (hδ : δ ≤ 1 / 2) {z : g.space}
    (hz : z ∈ mainSlab g x {r | |r| < δ}) {p : ℝ → Prop} (hp : ∀ r, p r → r < 1 / 2) :
    z ∈ mainSlab g x {r | p |r|} ↔ p |flatOffset g (withLinks x) (linksSide ν) z| := by
  have key : ∀ R : Set ℝ, z ∈ mainSlab g x R → (∀ r ∈ R, |r| < 1 / 2) →
      ∃ r ∈ R, |r| = |flatOffset g (withLinks x) (linksSide ν) z| ∧
        ∀ R' : Set ℝ, r ∈ R' → z ∈ mainSlab g x R' := by
    intro R h hR
    obtain ⟨t, k, j, y, hj, hl, hr, rfl⟩ := mem_mainSlab_iff.1 h
    refine ⟨_, hr, ?_, fun R' h' => mem_mainSlab_iff.2 ⟨t, k, j, y, hj, hl, h', rfl⟩⟩
    rw [hx.addLinks.flatOffset_toSpace hν.addLinks hj (hR _ hr), abs_signedBy]
  constructor
  · intro h
    obtain ⟨r, hr, he, -⟩ := key _ h fun r hr => hp _ hr
    rw [← he]
    exact hr
  · intro h
    obtain ⟨r, -, he, hall⟩ := key _ hz fun r hr => (show |r| < δ from hr).trans_le hδ
    exact hall _ (show p |r| by rwa [he])

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {x : Fin n × Fin 10 → ℕ}

/-- A chart about a vertex inside the outer bound, off the slab. -/
theorem IsFlatCoordinates.exists_outerChart (hx : IsFlatCoordinates g x)
    (hM : TopManifold.IsClosedManifold 3 g.space) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hηδ : η + δ < 1 / 2) {v : g.space} (hv : v ∈ range fun p : Fin n × Fin 4 => g.vertex p.1 p.2) :
    ∃ F : EuclideanSpace ℝ (Fin 3) → g.space, IsOpenEmbedding F ∧
      (∀ z, F z ∉ mainSlab g x {r | |r| < η + δ}) ∧ F '' closedBall 0 1 = levelBall g x v (1 + η) ∧
      F '' sphere 0 1 = levelSphere g x v (1 + η) := by
  obtain ⟨⟨t, a⟩, rfl⟩ := hv
  obtain ⟨F, hF, hFr, hFb, hFs⟩ := hx.exists_vertexChart hM (c := 1 + η) (C := 1 + (η + δ))
    (by linarith) (by linarith) (by linarith) t a
  refine ⟨F, hF, fun z hm => ?_, hFb, hFs⟩
  refine disjoint_left.1 (hx.disjoint_levelBall_mainSlab hηδ _) (hFr (mem_range_self z)) ?_
  obtain ⟨t, k, j, y, hj, hl, hr, e⟩ := mem_mainSlab_iff.1 hm
  exact mem_mainSlab_iff.2 ⟨t, k, j, y, hj, hl, le_of_lt (show _ < η + δ from hr), e⟩

/-- The outer set misses the main sphere. -/
theorem IsFlatCoordinates.notMem_flatMain_of_mem_outerSet (hx : IsFlatCoordinates g x) {η : ℝ}
    (hη : 0 < η) (hη' : η < 1 / 2) {z : g.space} (hz : z ∈ outerSet g x η) :
    z ∉ flatMain g x := fun hm => by
  rw [← hx.mainSlab_singleton] at hm
  refine ((hx.mem_outerSet_iff hη hη').1 hz).1 ?_
  obtain ⟨t, k, j, y, hj, hl, hr, rfl⟩ := mem_mainSlab_iff.1 hm
  exact mem_mainSlab_iff.2 ⟨t, k, j, y, hj, hl, by rw [mem_singleton_iff] at hr; simpa [hr], rfl⟩

variable {W : Type} [TopologicalSpace W] {s : FamilySurgery Unit g.space W}
  {F : (range fun p : Fin n × Fin 4 => g.vertex p.1 p.2) → EuclideanSpace ℝ (Fin 3) → g.space}
  {d : Bool → EuclideanSpace ℝ (Fin 3) → W}

/-- The outer set is mapped onto what is outside the open balls. -/
theorem image_outerSet_eq (hx : IsFlatCoordinates g x) {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 2)
    (hout : outerSet g x η ⊆ s.middlesᶜ) (hFm : ∀ v z, F v z ∈ s.middlesᶜ)
    (hFi : ∀ v, Injective (F v)) (hFb : ∀ v, F v '' closedBall 0 1 = levelBall g x v (1 + η))
    (hFs : ∀ v, F v '' sphere 0 1 = levelSphere g x v (1 + η))
    (hcentre : ∀ b : Bool, s.cap () b 0 ∈ d b '' ball 0 1)
    (hin : ∀ z ∈ s.middlesᶜ, (z ∈ mainSlab g x {r | |r| < η} ↔
      ∃ b, ∃ y : EuclideanSpace ℝ (Fin 3), ‖y‖ < 1 ∧ d b y = s.map z)) :
    s.map '' outerSet g x η = (⋃ j, Sum.elim (fun v z => s.map (F v z)) d j '' ball 0 1)ᶜ := by
  ext w
  simp only [mem_compl_iff, mem_iUnion, not_exists]
  constructor
  · rintro ⟨z, hz, rfl⟩ (v | b) ⟨y, hy, hyz⟩
    · obtain rfl := s.injOn_map (hFm v y) (hout hz) hyz
      have hv := ((hx.mem_outerSet_iff hη hη').1 hz).2 v
        (hFb v ▸ mem_image_of_mem _ (ball_subset_closedBall hy))
      rw [← hFs v, (hFi v).mem_set_image] at hv
      exact (mem_ball_zero_iff.1 hy).ne (mem_sphere_zero_iff_norm.1 hv)
    · exact ((hx.mem_outerSet_iff hη hη').1 hz).1
        ((hin z (hout hz)).2 ⟨b, y, mem_ball_zero_iff.1 hy, hyz⟩)
  · intro hw
    obtain ⟨z, hz, rfl⟩ := s.image_map.superset (show w ∈ s.centresᶜ from fun ⟨q, hq⟩ =>
      hw (.inr q.2) (hq ▸ hcentre q.2))
    refine ⟨z, (hx.mem_outerSet_iff hη hη').2 ⟨fun hm => ?_, fun v hv => ?_⟩, rfl⟩
    · obtain ⟨b, y, hy, e⟩ := (hin z hz).1 hm
      exact hw (.inr b) ⟨y, mem_ball_zero_iff.2 hy, e⟩
    · have hP : v ∈ range fun p : Fin n × Fin 4 => g.vertex p.1 p.2 := by
        simp only [levelBall, mem_iUnion, mem_image, mem_ofPred_eq] at hv
        obtain ⟨t, -, ⟨a, ha, -⟩, -⟩ := hv
        exact ⟨(t, a), ha⟩
      obtain ⟨y, hy, rfl⟩ := (hFb ⟨v, hP⟩).superset hv
      rw [← hFs ⟨v, hP⟩]
      refine mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 ?_)
      refine (mem_closedBall_zero_iff.1 hy).antisymm (not_lt.1 fun hlt => ?_)
      exact hw (.inl ⟨v, hP⟩) ⟨y, mem_ball_zero_iff.2 hlt, rfl⟩

/-- The boundary of the outer set is mapped to the spheres of the balls. -/
theorem exists_map_mem_cap_sphere_iff {η : ℝ} (hη : 0 < η)
    (hout : outerSet g x η ⊆ s.middlesᶜ) (hFm : ∀ v z, F v z ∈ s.middlesᶜ)
    (hFs : ∀ v, F v '' sphere 0 1 = levelSphere g x v (1 + η))
    (hon : ∀ z ∈ s.middlesᶜ, (z ∈ mainSlab g x {r | |r| = η} ↔
      ∃ b, ∃ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = 1 ∧ d b y = s.map z)) :
    ∀ z ∈ outerSet g x η, (∃ j, s.map z ∈ Sum.elim (fun v z => s.map (F v z)) d j '' sphere 0 1) ↔
      z ∈ outerBoundary g x η := by
  intro z hz
  rw [mem_outerBoundary_iff hη, and_iff_right hz, hon z (hout hz)]
  constructor
  · rintro ⟨v | b, y, hy, hyz⟩
    · obtain rfl := s.injOn_map (hFm v y) (hout hz) hyz
      exact .inr ⟨v, hFs v ▸ mem_image_of_mem _ hy⟩
    · exact .inl ⟨b, y, mem_sphere_zero_iff_norm.1 hy, hyz⟩
  · rintro (⟨b, y, hy, e⟩ | ⟨v, hv⟩)
    · exact ⟨.inr b, y, mem_sphere_zero_iff_norm.2 hy, e⟩
    · have hP : v ∈ range fun p : Fin n × Fin 4 => g.vertex p.1 p.2 := by
        obtain ⟨t, a, -, ha, -⟩ := mem_levelSphere_iff.1 hv
        exact ⟨(t, a), ha⟩
      obtain ⟨y, hy, rfl⟩ := (hFs ⟨v, hP⟩).superset hv
      exact ⟨.inl ⟨v, hP⟩, y, hy, rfl⟩

/-- **The outer space.**  After the surgery along a crushing sphere the outer set is what is
outside finitely many disjoint balls, its boundary their spheres. -/
theorem IsCrushingSphere.exists_outerSpace (h : IsCrushingSphere g x)
    (hM : TopManifold.IsClosedManifold 3 g.space) {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 2) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W),
      CompactSpace W ∧ T2Space W ∧ SecondCountableTopology W ∧ LocallyConnectedSpace W ∧
      ∃ (J : Type) (_ : Finite J) (cap : J → EuclideanSpace ℝ (Fin 3) → W)
        (s : FamilySurgery Unit g.space W),
        (∀ j, IsOpenEmbedding (cap j)) ∧
        (∀ i j, i ≠ j → Disjoint (cap i '' closedBall 0 1) (cap j '' closedBall 0 1)) ∧
        outerSet g x η ⊆ s.middlesᶜ ∧
        s.map '' outerSet g x η = (⋃ j, cap j '' ball 0 1)ᶜ ∧
        ∀ z ∈ outerSet g x η,
          (∃ j, s.map z ∈ cap j '' sphere 0 1) ↔ z ∈ outerBoundary g x η := by
  classical
  have := g.t2Space_space
  have := g.compactSpace_space
  have := hM.2.2.1
  let := hM.chartedSpace
  have : LocallyConnectedSpace g.space :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) g.space
  have hx := h.isFlatCoordinates
  obtain ⟨ν, e, hν, hc⟩ := h.exists_mainBicollar (g.hasNoReversedEdge_of_isClosedManifold hM)
  obtain ⟨δ, hδ, hηδ⟩ : ∃ δ, 0 < δ ∧ η + δ < 1 / 2 := ⟨(1 / 2 - η) / 2, by linarith, by linarith⟩
  obtain ⟨hce, hcr, hc0, hoff⟩ := hc (η + δ) (add_pos hη hδ) hηδ
  set c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → g.space := fun q =>
    mainCollar g x ν (η + δ) (e q.1, q.2)
  obtain ⟨W, _, hWc, hWT, hWs, hWl, s, hs⟩ :=
    exists_familySurgery (ι := Unit) (fun _ => c) (fun _ => hce) fun i j hij => absurd rfl hij
  have hsc : s.c () = c := congrFun hs ()
  -- the middle sphere and the slab
  have hmid : s.middles = flatMain g x := by
    refine Eq.trans ?_ hc0
    simp only [FamilySurgery.middles, hs]
    exact iUnion_const _
  have hcin : ∀ q, c q ∈ mainSlab g x {r | |r| < η + δ} := fun q => hcr ▸ mem_range_self q
  have hcη : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
      (c q ∈ mainSlab g x {r | |r| < η} ↔ |q.2| < η / δ) ∧
      (c q ∈ mainSlab g x {r | |r| = η} ↔ |q.2| = η / δ) := fun q => by
    rw [hx.mem_mainSlab_iff_flatOffset hν hηδ.le (hcin q) (p := (· < η)) fun r hr => hr.trans hη',
      hx.mem_mainSlab_iff_flatOffset hν hηδ.le (hcin q) (p := (· = η)) fun r hr => hr.trans_lt hη',
      hoff q]
    exact abs_collarHeight_lt_iff hη hδ
  have hout : ∀ z ∈ outerSet g x η, z ∉ s.middles := fun z hz =>
    hmid ▸ hx.notMem_flatMain_of_mem_outerSet hη hη' hz
  -- the balls
  let P : Set g.space := range fun p : Fin n × Fin 4 => g.vertex p.1 p.2
  choose F hF hFr hFb hFs using fun v : P => hx.exists_outerChart hM hη hδ hηδ v.2
  have hFoff : ∀ v z, F v z ∉ mainSlab g x {r | |r| < η + δ} ∧ F v z ∈ s.middlesᶜ := fun v z =>
    ⟨hFr v z, fun hm => hFr v z (by
      rw [hmid, ← hc0] at hm
      obtain ⟨u, hu⟩ := hm
      exact hu ▸ hcin _)⟩
  have hk : 0 < η / δ := div_pos hη hδ
  let cap : P ⊕ Bool → EuclideanSpace ℝ (Fin 3) → W := Sum.elim (fun v z => s.map (F v z))
    fun b z => s.cap () b ((η / δ) • z)
  have hinj := s.injOn_map
  -- a slab inside the bicollar, in the caps
  have hslab : ∀ (p : ℝ → Prop) (R : Set ℝ), (∀ r ∈ R, |r| < η + δ) →
      (∀ q, c q ∈ mainSlab g x R ↔ p (|q.2| / (η / δ))) → ∀ z ∈ s.middlesᶜ,
      (z ∈ mainSlab g x R ↔ ∃ b, ∃ y : EuclideanSpace ℝ (Fin 3), p ‖y‖ ∧
        cap (.inr b) y = s.map z) := fun p R hR hp z hz => by
    refine Iff.trans ?_ (s.exists_cap_smul_eq_map_iff () hk hz p).symm
    simp only [hsc]
    refine ⟨fun hm => ?_, fun ⟨u, r, hr, e⟩ => e ▸ (hp (u, r)).2 hr⟩
    obtain ⟨⟨u, r⟩, rfl⟩ : z ∈ range c := hcr ▸ by
      obtain ⟨t, k, j, y, hj, hl, hr, e⟩ := mem_mainSlab_iff.1 hm
      exact mem_mainSlab_iff.2 ⟨t, k, j, y, hj, hl, hR _ hr, e⟩
    exact ⟨u, r, (hp _).1 hm, rfl⟩
  have hin := hslab (· < 1) {r | |r| < η} (fun r hr => hr.trans (lt_add_of_pos_right η hδ))
    fun q => ((hcη q).1).trans (div_lt_one hk).symm
  have hon := hslab (· = 1) {r | |r| = η}
    (fun r hr => (le_of_eq hr).trans_lt (lt_add_of_pos_right η hδ))
    fun q => ((hcη q).2).trans (div_eq_one_iff_eq hk.ne').symm
  refine ⟨W, inferInstance, s.chartedSpace, hWc, hWT, hWs, hWl, P ⊕ Bool,
    have : Finite P := Finite.Set.finite_range _
    inferInstance, cap, s, ?_, ?_, hout, ?_, ?_⟩
  · rintro (v | b)
    · exact s.isOpenEmbedding_map.comp (IsOpenEmbedding.of_comp
        (fun z => (⟨F v z, (hFoff v z).2⟩ : (s.middlesᶜ : Set g.space)))
        s.isClosed_middles.isOpen_compl.isOpenEmbedding_subtypeVal (hF v))
    · exact (s.isOpenEmbedding_cap () b).comp (Homeomorph.smulOfNeZero _ hk.ne').isOpenEmbedding
  · have hvb : ∀ v b, Disjoint (cap (.inl v) '' closedBall 0 1)
        (cap (.inr b) '' closedBall 0 1) := fun v b => disjoint_left.2 <| by
      rintro _ ⟨z, -, rfl⟩ ⟨y, -, hy⟩
      obtain ⟨u, r, -, e⟩ := (s.exists_cap_smul_eq_map_iff () hk (hFoff v z).2 fun _ => True).1
        ⟨b, y, trivial, hy⟩
      exact (hFoff v z).1 (e ▸ hsc ▸ hcin _)
    rintro (v | b) (w | b') hne
    · rw [show cap (.inl v) '' closedBall 0 1 = s.map '' (F v '' closedBall 0 1) from
          image_comp _ _ _, show cap (.inl w) '' closedBall 0 1 = s.map '' (F w '' closedBall 0 1)
          from image_comp _ _ _]
      refine Disjoint.image ?_ hinj (image_subset_iff.2 fun z _ => (hFoff v z).2)
        (image_subset_iff.2 fun z _ => (hFoff w z).2)
      rw [hFb, hFb]
      exact hx.disjoint_levelBall hη' fun e => hne (congrArg Sum.inl (Subtype.ext e))
    · exact hvb v b'
    · exact (hvb w b).symm
    · refine disjoint_left.2 ?_
      rintro _ ⟨y, -, rfl⟩ ⟨y', -, hy⟩
      exact s.cap_ne_cap_of_ne () (fun e => hne (congrArg Sum.inr e)) _ _ hy.symm
  · exact image_outerSet_eq hx hη hη' hout (fun v z => (hFoff v z).2) (fun v => (hF v).injective)
      hFb hFs (fun b => ⟨0, mem_ball_self one_pos, by simp⟩) hin
  · exact exists_map_mem_cap_sphere_iff hη hout (fun v z => (hFoff v z).2) hFs hon

end NormalSurfaces
