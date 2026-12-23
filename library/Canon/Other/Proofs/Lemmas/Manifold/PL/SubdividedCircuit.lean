import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.CycleSide
import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles

/-!
# Circles of edges in a subdivision

A circle of edges of a complex is cut by a subdivision into a circle of edges with the same points.
-/

open Set Topology
open Canon.TriangleSurface

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K K' : Geometry.SimplicialComplex ℝ E} {s g : Finset E} {x v : E}

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- Each face of a subdivision with a point in an edge lies in an edge of the subdivision inside
that edge. -/
theorem IsSubdivision.exists_edge_refining (hsub : IsSubdivision K' K) (hK' : K'.faces.Finite)
    (hg : g ∈ K.faces) (hg2 : g.card = 2) (hs : s ∈ K'.faces) (hx : x ∈ openFace s)
    (hxg : x ∈ convexHull ℝ (g : Set E)) :
    ∃ e ∈ K'.faces, s ⊆ e ∧ e.card = 2 ∧ openFace e ⊆ openFace g := by
  classical
  obtain ⟨U, hU, hxU, hstar⟩ := exists_star_nhds hK' hs hx
  obtain ⟨y₁, hy₁, hy₁U⟩ := exists_mem_openFace_inter hxg hU hxU
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hg2
  have hne : a ≠ y₁ := fun h ↦ by
    have ha : ({a} : Finset E) ∈ K.faces :=
      K.down_closed hg (by simp) (Finset.singleton_nonempty a)
    have := congrArg Finset.card
      (face_eq_of_mem_openFace ha hg (by rw [openFace_singleton]; exact h.symm) hy₁)
    rw [Finset.card_singleton, hg2] at this
    omega
  have hcont : Continuous fun l : ℝ ↦ (1 - l) • a + l • y₁ := by fun_prop
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1 (hU.preimage hcont) 1 (by simpa using hy₁U)
  have hinf : ((fun l : ℝ ↦ (1 - l) • a + l • y₁) '' Ioo (max 0 (1 - δ)) 1).Infinite := by
    refine (Ioo_infinite (max_lt one_pos (by linarith))).image fun l _ l' _ h ↦ ?_
    have h' : (l - l') • (y₁ - a) = 0 := by
      rw [← sub_eq_zero] at h
      rw [← h]
      module
    rcases smul_eq_zero.1 h' with h' | h'
    · exact sub_eq_zero.1 h'
    · exact absurd (sub_eq_zero.1 h').symm hne
  obtain ⟨y, ⟨l, ⟨hl0, hl1⟩, rfl⟩, hy⟩ := hinf.exists_notMem_finset (hK'.toFinset.biUnion id)
  have hyg := combo_mem_openFace (subset_convexHull ℝ _ (Finset.mem_insert_self a {b})) hy₁
    (l := l) ((le_max_left _ _).trans_lt hl0) hl1.le
  have hyU : (1 - l) • a + l • y₁ ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right 0 (1 - δ)])
  obtain ⟨w, hw, hsw, hyw⟩ := hstar _ ⟨hsub.space_eq ▸ openFace_subset_space hg hyg, hyU⟩
  obtain ⟨τ, hτ, hwτ⟩ := hsub.exists_openFace_subset hw
  obtain rfl := face_eq_of_mem_openFace hτ hg (hwτ hyw) hyg
  refine ⟨w, hw, hsw, le_antisymm (hg2 ▸ card_le_of_openFace_subset (K'.indep hw) hwτ) ?_, hwτ⟩
  by_contra hlt
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (show w.card = 1 by
    have := (K'.nonempty_of_mem_faces hw).card_pos; omega)
  rw [openFace_singleton, mem_singleton_iff] at hyw
  exact hy (Finset.mem_biUnion.2 ⟨{p}, hK'.mem_toFinset.2 hw, by simp [hyw]⟩)

open scoped Classical in
/-- The edges of a complex at a vertex inside a given segment are at most two, and one when the
vertex is an end of the segment. -/
theorem card_edges_in_segment_le (hK' : K'.faces.Finite) (hgi : AffineIndependent ℝ ((↑) : g → E))
    (hg2 : g.card = 2) (v : E) :
    (hK'.toFinset.filter fun e : Finset E ↦ e.card = 2 ∧ v ∈ e ∧
        (e : Set E) ⊆ convexHull ℝ (g : Set E)).card ≤ if v ∈ g then 1 else 2 := by
  set F := hK'.toFinset.filter fun e : Finset E ↦ e.card = 2 ∧ v ∈ e ∧
    (e : Set E) ⊆ convexHull ℝ (g : Set E) with hF
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hg2
  obtain ⟨φ, hφ⟩ := exists_affine_interpolation hgi fun z ↦ if z = a then (0 : ℝ) else 1
  have hφa : φ a = 0 := by simp [hφ]
  have hφb : φ b = 1 := by simp [hφ, hab.symm]
  have hline : ∀ p ∈ convexHull ℝ (({a, b} : Finset E) : Set E),
      p = (1 - φ p) • a + φ p • b ∧ 0 ≤ φ p ∧ φ p ≤ 1 := by
    intro p hp
    rw [Finset.coe_pair, convexHull_pair] at hp
    obtain ⟨r₁, r, h₁, hr, hsum, rfl⟩ := hp
    obtain rfl : r₁ = 1 - r := by linarith
    have : φ ((1 - r) • a + r • b) = r := by
      have h := Convex.combo_affine_apply (f := φ.toAffineMap) (x := a) (y := b) hsum
      change φ _ = (1 - r) • φ a + r • φ b at h
      rw [h, hφa, hφb]
      simp
    rw [this]
    exact ⟨rfl, hr, by linarith⟩
  have hmem : ∀ {e}, e ∈ F → ∃ p, e = {v, p} ∧ v ≠ p ∧ e ∈ K'.faces ∧
      v ∈ convexHull ℝ (({a, b} : Finset E) : Set E) ∧
      p ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := by
    intro e he
    obtain ⟨he', he2, hve, hea⟩ := Finset.mem_filter.1 he
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1
      (show (e.erase v).card = 1 by rw [Finset.card_erase_of_mem hve, he2])
    have hpe : e = {v, p} := by rw [← Finset.insert_erase hve, hp]
    refine ⟨p, hpe, fun h ↦ ?_, hK'.mem_toFinset.1 he', hea hve, hea (by simp [hpe])⟩
    simp [hpe, h] at he2
  -- of two edges on the same side one contains the far end of the other
  have key : ∀ {p q}, ({v, p} : Finset E) ∈ K'.faces → ({v, q} : Finset E) ∈ K'.faces → v ≠ q →
      v ∈ convexHull ℝ (({a, b} : Finset E) : Set E) →
      p ∈ convexHull ℝ (({a, b} : Finset E) : Set E) →
      q ∈ convexHull ℝ (({a, b} : Finset E) : Set E) → ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      φ q - φ v = c * (φ p - φ v) → q = p := by
    intro p q hp hq hne hv hpa hqa c hc hc1 hcq
    have hqK : ({q} : Finset E) ∈ K'.faces :=
      K'.down_closed hq (by simp) (Finset.singleton_nonempty q)
    have hq' : q ∈ convexHull ℝ (({v, p} : Finset E) : Set E) := by
      rw [Finset.coe_pair, convexHull_pair]
      refine ⟨1 - c, c, by linarith, hc, by ring, ?_⟩
      rw [(hline q hqa).1, (hline v hv).1, (hline p hpa).1,
        show φ q = φ v + c * (φ p - φ v) by linarith]
      module
    have := face_subset_of_mem hqK hp (x := q) (by rw [openFace_singleton]; rfl) hq'
    rw [Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_left hne.symm
  let side : Finset E → Bool := fun e ↦ decide (∃ p ∈ e, φ v < φ p)
  have hside : ∀ {p}, side {v, p} = decide (φ v < φ p) := fun {p} ↦ by simp [side]
  have hinj : InjOn side F := by
    intro e he e' he' hee
    obtain ⟨p, rfl, hvp, hp, hv, hpa⟩ := hmem (Finset.mem_coe.1 he)
    obtain ⟨q, rfl, hvq, hq, -, hqa⟩ := hmem (Finset.mem_coe.1 he')
    rw [hside, hside, decide_eq_decide] at hee
    have hd : ∀ {r}, v ≠ r → r ∈ convexHull ℝ (({a, b} : Finset E) : Set E) → φ r - φ v ≠ 0 :=
      fun hvr hr h ↦ hvr <| by
        rw [(hline v hv).1, (hline _ hr).1, sub_eq_zero.1 h]
    have hpos : 0 < (φ q - φ v) / (φ p - φ v) := by
      rcases lt_or_gt_of_ne (hd hvp hpa) with h | h
      · refine div_pos_of_neg_of_neg ?_ h
        exact lt_of_le_of_ne (not_lt.1 fun h' ↦ by linarith [hee.2 (by linarith)]) (hd hvq hqa)
      · exact div_pos (by linarith [hee.1 (by linarith)]) h
    rcases le_total ((φ q - φ v) / (φ p - φ v)) 1 with h | h
    · rw [key hp hq hvq hv hpa hqa _ hpos.le h (div_mul_cancel₀ _ (hd hvp hpa)).symm]
    · rw [key hq hp hvp hv hqa hpa _ (inv_pos.2 hpos).le (inv_le_one_of_one_le₀ h)
        (by rw [inv_div, div_mul_cancel₀ _ (hd hvq hqa)])]
  rw [← Finset.card_image_of_injOn hinj]
  split_ifs with hvg
  · refine Finset.card_le_one.2 fun i hi j hj ↦ ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨p, rfl, hvp, -, hv, hpa⟩ := hmem he
    obtain ⟨q, rfl, hvq, -, -, hqa⟩ := hmem he'
    rw [hside, hside, decide_eq_decide]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvg
    rcases hvg with rfl | rfl
    · rw [hφa]
      have : ∀ {r}, v ≠ r → r ∈ convexHull ℝ (({v, b} : Finset E) : Set E) → 0 < φ r :=
        fun hvr hr ↦ lt_of_le_of_ne (hline _ hr).2.1 fun h ↦ hvr <| by
          rw [(hline _ hr).1, ← h]; simp
      exact iff_of_true (this hvp hpa) (this hvq hqa)
    · rw [hφb]
      exact iff_of_false (hline _ hpa).2.2.not_gt (hline _ hqa).2.2.not_gt
  · exact Finset.card_le_univ _

omit [FiniteDimensional ℝ E] in
/-- The union of a circle of edges is connected. -/
theorem isPreconnected_biUnion_of_isCircuit {Z : Finset (Finset E)} (hZ : IsCircuit Z) :
    IsPreconnected (⋃ e ∈ Z, convexHull ℝ (e : Set E)) := by
  classical
  refine IsPreconnected.biUnion_of_reflTransGen (t := (Z : Set (Finset E)))
    (fun e _ ↦ (convex_convexHull ℝ _).isPreconnected) fun i hi j hj ↦ ?_
  let r : Finset E → Finset E → Prop := fun i j ↦
    (convexHull ℝ (i : Set E) ∩ convexHull ℝ (j : Set E)).Nonempty ∧ i ∈ (Z : Set (Finset E))
  have hall : Z.filter (Relation.ReflTransGen r i) = Z := hZ.eq_of_closed _
    (Finset.filter_subset _ _) ⟨i, Finset.mem_filter.2 ⟨hi, .refl⟩⟩ fun e he f hf ⟨y, hy⟩ ↦ by
      obtain ⟨heZ, hie⟩ := Finset.mem_filter.1 he
      rw [Finset.mem_inter] at hy
      exact Finset.mem_filter.2 ⟨hf, hie.tail
        ⟨⟨y, subset_convexHull ℝ _ hy.1, subset_convexHull ℝ _ hy.2⟩, heZ⟩⟩
  rw [← hall] at hj
  exact (Finset.mem_filter.1 hj).2

/-- A subdivision cuts a circle of edges into a circle of edges with the same points. -/
theorem IsSubdivision.isCircuit (hsub : IsSubdivision K' K) (hK' : K'.faces.Finite)
    {Z : Finset (Finset E)} (hZ : IsCircuit Z) (hZK : ∀ e ∈ Z, e ∈ K.faces)
    {Z' : Finset (Finset E)} (hZ' : ∀ e, e ∈ Z' ↔
      e ∈ K'.faces ∧ e.card = 2 ∧ ∃ g ∈ Z, openFace e ⊆ openFace g) :
    IsCircuit Z' ∧ ⋃ e ∈ Z', convexHull ℝ (e : Set E) = ⋃ g ∈ Z, convexHull ℝ (g : Set E) := by
  classical
  have hunion : ⋃ e ∈ Z', convexHull ℝ (e : Set E) = ⋃ g ∈ Z, convexHull ℝ (g : Set E) := by
    refine subset_antisymm (iUnion₂_subset fun e he ↦ ?_) (iUnion₂_subset fun g hg y hy ↦ ?_)
    · obtain ⟨-, -, g, hg, heg⟩ := (hZ' e).1 he
      exact (convexHull_subset_of_openFace_subset heg).trans
        (subset_biUnion_of_mem (u := fun g : Finset E ↦ convexHull ℝ (g : Set E))
          (Finset.mem_coe.2 hg))
    · obtain ⟨w, hw, hyw⟩ := exists_face_mem_openFace K'
        (hsub.space_eq ▸ K.convexHull_subset_space (hZK g hg) hy)
      obtain ⟨e, he, hwe, he2, heg⟩ :=
        hsub.exists_edge_refining hK' (hZK g hg) (hZ.card_eq g hg) hw hyw hy
      exact mem_iUnion₂.2 ⟨e, (hZ' e).2 ⟨he, he2, g, hg, heg⟩,
        convexHull_mono (Finset.coe_subset.2 hwe) (openFace_subset_convexHull w hyw)⟩
  refine ⟨⟨fun e he ↦ ((hZ' e).1 he).2.1, ?_, fun v ↦ ?_, fun C hC hCne hclosed ↦ ?_⟩, hunion⟩
  · obtain ⟨g, hg⟩ := hZ.nonempty
    obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces (hZK g hg))
    have : y ∈ ⋃ e ∈ Z', convexHull ℝ (e : Set E) :=
      hunion ▸ mem_iUnion₂.2 ⟨g, hg, openFace_subset_convexHull g hy⟩
    exact ⟨_, (mem_iUnion₂.1 this).choose_spec.1⟩
  · have hsub' : Z'.filter (v ∈ ·) ⊆
        (Z.filter fun g : Finset E ↦ v ∈ convexHull ℝ (g : Set E)).biUnion
        fun g ↦ hK'.toFinset.filter fun e : Finset E ↦ e.card = 2 ∧ v ∈ e ∧
          (e : Set E) ⊆ convexHull ℝ (g : Set E) := by
      intro e he
      obtain ⟨he, hve⟩ := Finset.mem_filter.1 he
      obtain ⟨heK, he2, g, hg, heg⟩ := (hZ' e).1 he
      have hh := (subset_convexHull ℝ (e : Set E)).trans (convexHull_subset_of_openFace_subset heg)
      exact Finset.mem_biUnion.2 ⟨g, Finset.mem_filter.2 ⟨hg, hh hve⟩,
        Finset.mem_filter.2 ⟨hK'.mem_toFinset.2 heK, he2, hve, hh⟩⟩
    refine ((Finset.card_le_card hsub').trans Finset.card_biUnion_le).trans
      ((Finset.sum_le_sum fun g hg ↦ card_edges_in_segment_le hK'
        (K.indep (hZK g (Finset.mem_filter.1 hg).1)) (hZ.card_eq g (Finset.mem_filter.1 hg).1)
        v).trans ?_)
    by_cases hv : ∃ g ∈ Z, v ∈ g
    · obtain ⟨g₀, hg₀, hvg₀⟩ := hv
      have hvK : ({v} : Finset E) ∈ K.faces := K.down_closed (hZK g₀ hg₀)
        (Finset.singleton_subset_iff.2 hvg₀) (Finset.singleton_nonempty v)
      have hiff : ∀ g ∈ Z, v ∈ convexHull ℝ (g : Set E) → v ∈ g := fun g hg h ↦
        Finset.singleton_subset_iff.1
          (face_subset_of_mem hvK (hZK g hg) (by rw [openFace_singleton]; rfl) h)
      rw [Finset.sum_congr rfl fun g hg ↦
        if_pos (hiff g (Finset.mem_filter.1 hg).1 (Finset.mem_filter.1 hg).2),
        ← Finset.card_eq_sum_ones]
      refine (Finset.card_le_card fun g hg ↦ ?_).trans (hZ.card_at_le v)
      obtain ⟨hg, hvg⟩ := Finset.mem_filter.1 hg
      exact Finset.mem_filter.2 ⟨hg, hiff g hg hvg⟩
    · push Not at hv
      rw [Finset.sum_congr rfl fun g hg ↦ if_neg (hv g (Finset.mem_filter.1 hg).1),
        Finset.sum_const, smul_eq_mul]
      suffices h : (Z.filter fun g : Finset E ↦ v ∈ convexHull ℝ (g : Set E)).card ≤ 1 by omega
      refine Finset.card_le_one.2 fun g hg g' hg' ↦ ?_
      rw [Finset.mem_filter] at hg hg'
      have hopen : ∀ g ∈ Z, v ∈ convexHull ℝ (g : Set E) → v ∈ openFace g := by
        intro g hg hvg
        obtain ⟨r, hrg, hr, hvr⟩ := exists_mem_openFace hvg
        by_cases h1 : r.card = 1
        · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h1
          rw [openFace_singleton, mem_singleton_iff] at hvr
          exact absurd (hvr ▸ Finset.singleton_subset_iff.1 hrg) (hv g hg)
        · rwa [← Finset.eq_of_subset_of_card_le hrg (by
            rw [hZ.card_eq g hg]; have := hr.card_pos; omega)]
      exact face_eq_of_mem_openFace (hZK g hg.1) (hZK g' hg'.1) (hopen g hg.1 hg.2)
        (hopen g' hg'.1 hg'.2)
  · by_contra hne
    obtain ⟨f₀, hf₀, hf₀C⟩ := Finset.not_subset.1 fun h ↦ hne (hC.antisymm h)
    have hclosedU : ∀ F : Finset (Finset E), IsClosed (⋃ e ∈ F, convexHull ℝ (e : Set E)) :=
      fun F ↦ F.finite_toSet.isClosed_biUnion fun e _ ↦ e.finite_toSet.isClosed_convexHull ℝ
    have hmemZ : ∀ e ∈ Z', ∀ y ∈ e, y ∈ ⋃ g ∈ Z, convexHull ℝ (g : Set E) := fun e he y hy ↦
      hunion ▸ mem_iUnion₂.2 ⟨e, he, subset_convexHull ℝ _ hy⟩
    obtain ⟨e₀, he₀⟩ := hCne
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.1 (show 0 < e₀.card by
      rw [((hZ' e₀).1 (hC he₀)).2.1]; norm_num)
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.1 (show 0 < f₀.card by
      rw [((hZ' f₀).1 hf₀).2.1]; norm_num)
    obtain ⟨y, -, hyC, hyD⟩ := isPreconnected_closed_iff.1
      (isPreconnected_biUnion_of_isCircuit hZ) _ _ (hclosedU C)
      (hclosedU (Z' \ C)) (fun y hy ↦ by
        rw [← hunion] at hy
        obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hy
        by_cases heC : e ∈ C
        · exact .inl (mem_iUnion₂.2 ⟨e, heC, hye⟩)
        · exact .inr (mem_iUnion₂.2 ⟨e, Finset.mem_sdiff.2 ⟨he, heC⟩, hye⟩))
      ⟨y₀, hmemZ e₀ (hC he₀) y₀ hy₀, mem_iUnion₂.2 ⟨e₀, he₀, subset_convexHull ℝ _ hy₀⟩⟩
      ⟨y₁, hmemZ f₀ hf₀ y₁ hy₁, mem_iUnion₂.2
        ⟨f₀, Finset.mem_sdiff.2 ⟨hf₀, hf₀C⟩, subset_convexHull ℝ _ hy₁⟩⟩
    obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hyC
    obtain ⟨f, hf, hyf⟩ := mem_iUnion₂.1 hyD
    obtain ⟨hf, hfC⟩ := Finset.mem_sdiff.1 hf
    have h := K'.inter_subset_convexHull ((hZ' e).1 (hC he)).1 ((hZ' f).1 hf).1 ⟨hye, hyf⟩
    rw [← Finset.coe_inter] at h
    exact hfC (hclosed e he f hf (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨y, h⟩)))

end Canon
