/-
Three arcs of nonplanar points: what tells a vertex from a point of a triple line.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.SquareKinds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Arcs of nonplanar points

* `SimplePolyhedronSanity.HasThreeArcs`: three disjoint arcs of nonplanar points leave the point.
* `SimplePolyhedronSanity.not_hasThreeArcs_tripleLine`: none leave the centre of a triple line.
* `SimplePolyhedronSanity.hasThreeArcs_vertex`: they leave a vertex of the 2-skeleton.
* `SimplePolyhedronSanity.not_tripleLine_of_vertexCone'`: the two kinds exclude each other.
-/

noncomputable section

namespace SimplePolyhedronSanity

open Set Topology Filter Geometry.SimplicialComplex SpineModel SpineWitness

/-- Three continuous arcs leave `y` through points that are not planar and are all different. -/
def HasThreeArcs {Y : Type*} [TopologicalSpace Y] (y : Y) : Prop :=
  ∃ (r₀ : ℝ) (c : Fin 3 → ℝ → Y), 0 < r₀ ∧ ∀ l, ContinuousOn (c l) (Icc 0 r₀) ∧ c l 0 = y ∧
    ∀ r ∈ Ioc 0 r₀, ¬IsPlanarAt (c l r) ∧ c l r ≠ y ∧
      ∀ l' r', r' ∈ Ioc (0 : ℝ) r₀ → c l r = c l' r' → l = l'

/-- Three arcs may be shortened into a neighbourhood. -/
theorem HasThreeArcs.exists_inside {Y : Type*} [TopologicalSpace Y] {y : Y} {N : Set Y}
    (h : HasThreeArcs y) (hN : N ∈ 𝓝 y) :
    ∃ (r₀ : ℝ) (c : Fin 3 → ℝ → Y), 0 < r₀ ∧ ∀ l, ContinuousOn (c l) (Icc 0 r₀) ∧ c l 0 = y ∧
      (∀ r ∈ Icc 0 r₀, N ∈ 𝓝 (c l r)) ∧ ∀ r ∈ Ioc 0 r₀, ¬IsPlanarAt (c l r) ∧ c l r ≠ y ∧
        ∀ l' r', r' ∈ Ioc (0 : ℝ) r₀ → c l r = c l' r' → l = l' := by
  obtain ⟨r₀, c, hr₀, hc⟩ := h
  obtain ⟨V, hVN, hVo, hyV⟩ := mem_nhds_iff.1 hN
  have hev : ∀ l, ∀ᶠ r in 𝓝[Icc 0 r₀] (0 : ℝ), c l r ∈ V := fun l => by
    have := (hc l).1 0 ⟨le_rfl, hr₀.le⟩
    exact this.tendsto.eventually (hVo.mem_nhds ((hc l).2.1 ▸ hyV))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (eventually_all.2 hev)
  have hsub : Icc 0 (min r₀ (δ / 2)) ⊆ Icc 0 r₀ := Icc_subset_Icc_right (min_le_left _ _)
  refine ⟨min r₀ (δ / 2), c, lt_min hr₀ (half_pos hδ), fun l => ⟨(hc l).1.mono hsub, (hc l).2.1,
    fun r hr => ?_, fun r hr => ?_⟩⟩
  · refine mem_of_superset (hVo.mem_nhds (hball ⟨?_, hsub hr⟩ l)) hVN
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    linarith [hr.2, min_le_right r₀ (δ / 2)]
  · obtain ⟨h1, h2, h3⟩ := (hc l).2.2 r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
    exact ⟨h1, h2, fun l' r' hr' => h3 l' r' ⟨hr'.1, hr'.2.trans (min_le_left _ _)⟩⟩

/-- Three arcs pass to a closed neighbourhood's model. -/
theorem HasThreeArcs.map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {N : Set X}
    (e : N ≃ₜ Y) {x : N} (hx : N ∈ 𝓝 (x : X)) (h : HasThreeArcs (x : X)) :
    HasThreeArcs (e x) := by
  classical
  obtain ⟨r₀, c, hr₀, hc⟩ := h.exists_inside hx
  let d : Fin 3 → ℝ → N := fun l r => if hr : c l r ∈ N then ⟨c l r, hr⟩ else x
  have hd : ∀ l, ∀ r ∈ Icc 0 r₀, (d l r : X) = c l r := fun l r hr => by
    simp [d, mem_of_mem_nhds ((hc l).2.2.1 r hr)]
  refine ⟨r₀, fun l r => e (d l r), hr₀, fun l => ⟨?_, ?_, fun r hr => ?_⟩⟩
  · refine e.continuous.comp_continuousOn ?_
    rw [IsInducing.subtypeVal.continuousOn_iff]
    exact (hc l).1.congr (hd l)
  · exact congrArg e (Subtype.ext ((hd l 0 ⟨le_rfl, hr₀.le⟩).trans (hc l).2.1))
  · have hr' : r ∈ Icc 0 r₀ := ⟨hr.1.le, hr.2⟩
    obtain ⟨h1, h2, h3⟩ := (hc l).2.2.2 r hr
    refine ⟨fun hp => h1 ?_, fun heq => h2 ?_, fun l' r' hr'' heq => h3 l' r' hr'' ?_⟩
    · rw [← hd l r hr']
      exact (isPlanarAt_iff e (by rw [hd l r hr']; exact (hc l).2.2.1 r hr')).2 hp
    · rw [← hd l r hr', e.injective heq]
    · rw [← hd l r hr', e.injective heq, hd l' r' ⟨hr''.1.le, hr''.2⟩]

/-- Three arcs come back from the model of a closed neighbourhood. -/
theorem HasThreeArcs.comap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {N : Set X}
    (e : N ≃ₜ Y) {x : N} (hx : N ∈ 𝓝 (x : X)) (h : HasThreeArcs (e x)) :
    HasThreeArcs (x : X) := by
  obtain ⟨V, hVN, hVo, hxV⟩ := mem_nhds_iff.1 hx
  obtain ⟨r₀, c, hr₀, hc⟩ := h.exists_inside (N := e '' (Subtype.val ⁻¹' V))
    ((e.isOpenMap _ (hVo.preimage continuous_subtype_val)).mem_nhds ⟨x, hxV, rfl⟩)
  refine ⟨r₀, fun l r => (e.symm (c l r) : X), hr₀, fun l => ⟨?_, ?_, fun r hr => ?_⟩⟩
  · exact (continuous_subtype_val.comp e.symm.continuous).comp_continuousOn (hc l).1
  · simp [(hc l).2.1]
  · obtain ⟨h1, h2, h3⟩ := (hc l).2.2.2 r hr
    refine ⟨fun hp => h1 ?_, fun heq => h2 ?_, fun l' r' hr' heq => h3 l' r' hr' ?_⟩
    · obtain ⟨y, hy, hye⟩ := mem_of_mem_nhds ((hc l).2.2.1 r ⟨hr.1.le, hr.2⟩)
      replace hp : IsPlanarAt (e.symm (c l r) : X) := hp
      rw [← hye, Homeomorph.symm_apply_apply] at hp
      rw [← hye]
      exact (isPlanarAt_iff e (mem_of_superset (hVo.mem_nhds hy) hVN)).1 hp
    · rw [← e.apply_symm_apply (c l r), Subtype.ext heq]
    · rw [← e.apply_symm_apply (c l r), Subtype.ext heq, e.apply_symm_apply]

/-- In the triple line model only the points of the axis are not planar. -/
theorem eq_zero_of_not_isPlanarAt {y : tripleLine} (h : ¬IsPlanarAt y) :
    (y : Fin 3 → ℝ) 1 = 0 ∧ (y : Fin 3 → ℝ) 2 = 0 := by
  have hc : ∀ i, Continuous fun z : tripleLine => (z : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  by_contra hne
  refine h ?_
  obtain ⟨-, hy⟩ := mem_tripleLine_iff.1 y.2
  have key : ∀ (U : Set tripleLine) (j : Fin 3), IsOpen U → y ∈ U →
      (∀ z ∈ U, ∀ z' ∈ U, (z : Fin 3 → ℝ) 0 = (z' : Fin 3 → ℝ) 0 →
        (z : Fin 3 → ℝ) j = (z' : Fin 3 → ℝ) j → z = z') → IsPlanarAt y := fun U j hU hyU hinj =>
    ⟨U, hU.mem_nhds hyU, fun z => ((z : Fin 3 → ℝ) 0, (z : Fin 3 → ℝ) j),
      ((hc 0).prodMk (hc j)).continuousOn, fun z hz z' hz' h => by
      simp only [Prod.mk.injEq] at h
      exact hinj z hz z' hz' h.1 h.2⟩
  rcases lt_trichotomy ((y : Fin 3 → ℝ) 1) 0 with h1 | h1 | h1
  · refine key {z | (z : Fin 3 → ℝ) 1 < 0} 1 (isOpen_lt (hc 1) continuous_const) h1
      fun z hz z' hz' e0 e1 => Subtype.ext (funext fun i => ?_)
    have := (mem_tripleLine_iff.1 z.2).2
    have := (mem_tripleLine_iff.1 z'.2).2
    simp only [mem_ofPred_eq] at hz hz'
    fin_cases i <;> simp <;> grind
  · refine key {z | 0 < (z : Fin 3 → ℝ) 2} 2 (isOpen_lt continuous_const (hc 2))
      (by simp only [mem_ofPred_eq]; grind) fun z hz z' hz' e0 e1 => Subtype.ext (funext fun i => ?_)
    have := (mem_tripleLine_iff.1 z.2).2
    have := (mem_tripleLine_iff.1 z'.2).2
    simp only [mem_ofPred_eq] at hz hz'
    fin_cases i <;> simp <;> grind
  · refine key {z | 0 < (z : Fin 3 → ℝ) 1} 1 (isOpen_lt continuous_const (hc 1)) h1
      fun z hz z' hz' e0 e1 => Subtype.ext (funext fun i => ?_)
    have := (mem_tripleLine_iff.1 z.2).2
    have := (mem_tripleLine_iff.1 z'.2).2
    simp only [mem_ofPred_eq] at hz hz'
    fin_cases i <;> simp <;> grind

/-- No three arcs of nonplanar points leave the centre of a triple line. -/
theorem not_hasThreeArcs_tripleLine (h0 : (0 : Fin 3 → ℝ) ∈ tripleLine) :
    ¬HasThreeArcs (⟨0, h0⟩ : tripleLine) := by
  rintro ⟨r₀, c, hr₀, hc⟩
  let φ : Fin 3 → ℝ → ℝ := fun l r => (c l r : Fin 3 → ℝ) 0
  have hax : ∀ l, ∀ r ∈ Ioc 0 r₀, (c l r : Fin 3 → ℝ) = ![φ l r, 0, 0] := fun l r hr => by
    obtain ⟨e1, e2⟩ := eq_zero_of_not_isPlanarAt ((hc l).2.2 r hr).1
    ext i
    fin_cases i <;> simp [φ, e1, e2]
  have hφ : ∀ l, ContinuousOn (φ l) (Icc 0 r₀) := fun l =>
    ((continuous_apply 0).comp continuous_subtype_val).comp_continuousOn (hc l).1
  have hφ0 : ∀ l, φ l 0 = 0 := fun l => by simp [φ, (hc l).2.1]
  have hne : ∀ l, φ l r₀ ≠ 0 := fun l h => ((hc l).2.2 r₀ ⟨hr₀, le_rfl⟩).2.1
    (Subtype.ext (by rw [hax l r₀ ⟨hr₀, le_rfl⟩, h]; ext i; fin_cases i <;> simp))
  obtain ⟨a, b, hab, hsame⟩ : ∃ a b : Fin 3, a ≠ b ∧ (0 < φ a r₀ ↔ 0 < φ b r₀) := by
    by_cases h0 : 0 < φ 0 r₀ <;> by_cases h1 : 0 < φ 1 r₀ <;> by_cases h2 : 0 < φ 2 r₀
    all_goals first
      | exact ⟨0, 1, by decide, by tauto⟩
      | exact ⟨0, 2, by decide, by tauto⟩
      | exact ⟨1, 2, by decide, by tauto⟩
  -- a value taken by both arcs
  obtain ⟨v, hv0, ha, hb⟩ : ∃ v, v ≠ 0 ∧ v ∈ φ a '' Icc 0 r₀ ∧ v ∈ φ b '' Icc 0 r₀ := by
    rcases lt_or_gt_of_ne (hne a) with h | h
    · have hb' : φ b r₀ < 0 :=
        lt_of_le_of_ne (not_lt.1 fun h' => absurd (hsame.2 h') (asymm h)) (hne b)
      refine ⟨max (φ a r₀) (φ b r₀), (max_lt h hb').ne, ?_, ?_⟩
      · exact intermediate_value_Icc' hr₀.le (hφ a)
          ⟨le_max_left _ _, by rw [hφ0]; exact (max_lt h hb').le⟩
      · exact intermediate_value_Icc' hr₀.le (hφ b)
          ⟨le_max_right _ _, by rw [hφ0]; exact (max_lt h hb').le⟩
    · have hb' : 0 < φ b r₀ := hsame.1 h
      refine ⟨min (φ a r₀) (φ b r₀), (lt_min h hb').ne', ?_, ?_⟩
      · exact intermediate_value_Icc hr₀.le (hφ a)
          ⟨by rw [hφ0]; exact (lt_min h hb').le, min_le_left _ _⟩
      · exact intermediate_value_Icc hr₀.le (hφ b)
          ⟨by rw [hφ0]; exact (lt_min h hb').le, min_le_right _ _⟩
  obtain ⟨r, hr, rfl⟩ := ha
  obtain ⟨r', hr', hrr⟩ := hb
  have hpos : ∀ l s, s ∈ Icc 0 r₀ → φ l s ≠ 0 → s ∈ Ioc 0 r₀ := fun l s hs h =>
    ⟨lt_of_le_of_ne hs.1 fun e => h (e ▸ hφ0 l), hs.2⟩
  have hra := hpos a r hr hv0
  have hrb := hpos b r' hr' (hrr.symm ▸ hv0)
  exact hab (((hc a).2.2 r hra).2.2 b r' hrb (Subtype.ext (by rw [hax a r hra, hax b r' hrb, hrr])))

/-- The point of the skeleton on the edge from `0` to `l + 1` at the parameter `r`. -/
def edgePoint (l : Fin 3) (r : ℝ) : Fin 5 → ℝ :=
  fun m => if m = 0 then 1 - r else if m = ⟨l + 1, by omega⟩ then r else 0

/-- The arcs along three edges leave a vertex of the 2-skeleton. -/
theorem hasThreeArcs_vertex (hx : (Pi.single 0 1 : Fin 5 → ℝ) ∈ SimplexSkeleton.skeleton) :
    HasThreeArcs (⟨Pi.single 0 1, hx⟩ : SimplexSkeleton.skeleton) := by
  classical
  have hm : ∀ l : Fin 3, (⟨l + 1, by omega⟩ : Fin 5) ≠ 0 := fun l h =>
    absurd (congrArg Fin.val h) (by simp)
  have e0 : ∀ l r, edgePoint l r 0 = 1 - r := fun l r => if_pos rfl
  have el : ∀ (l : Fin 3) r, edgePoint l r ⟨l + 1, by omega⟩ = r := fun l r => by
    simp [edgePoint, hm l]
  have erest : ∀ (l : Fin 3) r m, m ≠ 0 → m ≠ ⟨l + 1, by omega⟩ → edgePoint l r m = 0 :=
    fun l r m h h' => by simp [edgePoint, h, h']
  have hmem : ∀ l, ∀ r ∈ Icc (0 : ℝ) (1 / 2), edgePoint l r ∈ SimplexSkeleton.skeleton := by
    intro l r hr
    refine ⟨fun m => ?_, ?_, 0, ⟨l + 1, by omega⟩, 0, fun m h h' _ => erest l r m h h'⟩
    · by_cases h : m = 0
      · subst h; rw [e0]; linarith [hr.2]
      by_cases h' : m = ⟨l + 1, by omega⟩
      · subst h'; rw [el]; exact hr.1
      · rw [erest l r m h h']
    · rw [Fintype.sum_eq_add 0 ⟨l + 1, by omega⟩ (hm l).symm fun m h => erest l r m h.1 h.2,
        e0, el]
      ring
  let c : Fin 3 → ℝ → SimplexSkeleton.skeleton := fun l r =>
    if hr : r ∈ Icc (0 : ℝ) (1 / 2) then ⟨edgePoint l r, hmem l r hr⟩ else ⟨_, hx⟩
  have hcv : ∀ l, ∀ r ∈ Icc (0 : ℝ) (1 / 2), (c l r : Fin 5 → ℝ) = edgePoint l r :=
    fun l r hr => by simp only [c]; rw [dif_pos hr]
  refine ⟨1 / 2, c, by norm_num, fun l => ⟨?_, ?_, fun r hr => ?_⟩⟩
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr ?_ (hcv l)
    refine continuousOn_pi.2 fun m => ?_
    simp only [edgePoint]
    split_ifs <;> fun_prop
  · refine Subtype.ext ?_
    rw [hcv l 0 ⟨le_rfl, by norm_num⟩]
    funext m
    by_cases h : m = 0 <;> simp [edgePoint, h]
  · have hr' : r ∈ Icc (0 : ℝ) (1 / 2) := ⟨hr.1.le, hr.2⟩
    have h3 : (0 : Fin 3 → ℝ) ∈ tripleLine := mem_tripleLine_iff.2 ⟨by simp, by simp⟩
    have hk := SimplexSkeleton.kind_edge (z := edgePoint l r) (hm l).symm
      (by rw [e0]; linarith [hr.2]) (by rw [el]; exact hr.1) (by rw [e0, el]; ring)
      (fun m h h' => erest l r m h h')
    obtain ⟨N, hN, -, e, hxN, he⟩ := isSpinePointOfKind_of_isPLPointOfKind h3 (hmem l r hr') hk
    refine ⟨fun hp => ?_, fun h => ?_, fun l' r' hr'' h => ?_⟩
    · rw [show c l r = ⟨edgePoint l r, hmem l r hr'⟩ from Subtype.ext (hcv l r hr')] at hp
      have := (isPlanarAt_iff e (y := ⟨_, hxN⟩) hN).1 hp
      rw [show e ⟨_, hxN⟩ = ⟨0, h3⟩ from Subtype.ext he] at this
      exact not_isPlanarAt_tripleLine h3 this
    · have := congrFun (congrArg Subtype.val h) ⟨l + 1, by omega⟩
      rw [hcv l r hr', el] at this
      simp [hm l] at this
      linarith [hr.1]
    · have := congrFun (congrArg Subtype.val h) ⟨l + 1, by omega⟩
      rw [hcv l r hr', el, hcv l' r' ⟨hr''.1.le, hr''.2⟩] at this
      by_contra hne
      rw [erest l' r' _ (hm l) (by simp [Fin.ext_iff, Fin.val_inj, hne])] at this
      linarith [hr.1]

/-- A vertex is no point of a triple line. -/
theorem not_tripleLine_of_vertexCone' {X : Type*} [TopologicalSpace X] {x : X}
    (hv : IsSpinePointOfKind X vertexCone x) : ¬IsSpinePointOfKind X tripleLine x := by
  intro ht
  obtain ⟨N, hN, -, e, hxN, he⟩ := hv
  obtain ⟨M, hM, -, g, hxM, hg⟩ := ht
  have h4 : (0 : Fin 3 → ℝ) ∈ vertexCone := he ▸ (e ⟨x, hxN⟩).2
  have h3 : (0 : Fin 3 → ℝ) ∈ tripleLine := hg ▸ (g ⟨x, hxM⟩).2
  have hx : (Pi.single 0 1 : Fin 5 → ℝ) ∈ SimplexSkeleton.skeleton :=
    ⟨fun m => by fin_cases m <;> simp, by simp, 0, 0, 0, fun m h _ _ => by simp [h]⟩
  obtain ⟨P, hP, -, p, hxP, hp⟩ :=
    isSpinePointOfKind_of_isPLPointOfKind h4 hx (SimplexSkeleton.kind_vertex 0)
  have hcone : HasThreeArcs (⟨0, h4⟩ : vertexCone) := by
    have := (hasThreeArcs_vertex hx).map p (x := ⟨_, hxP⟩) hP
    rwa [show p ⟨_, hxP⟩ = ⟨0, h4⟩ from Subtype.ext hp] at this
  have hX : HasThreeArcs x := HasThreeArcs.comap e (x := ⟨x, hxN⟩) hN
    ((show e ⟨x, hxN⟩ = ⟨0, h4⟩ from Subtype.ext he).symm ▸ hcone)
  have := hX.map g (x := ⟨x, hxM⟩) hM
  rw [show g ⟨x, hxM⟩ = ⟨0, h3⟩ from Subtype.ext hg] at this
  exact not_hasThreeArcs_tripleLine h3 this

end SimplePolyhedronSanity
