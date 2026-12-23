import Canon.Other.Proofs.Lemmas.Manifold.IdealPolygon.FacePolygon
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Linked
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.Ears
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Triangulated surfaces that are polygons

If every face of a connected surface marked on the boundary has a side on the boundary and some
face has two, the faces are glued along all interior edges to one polygon, and no two of its
corners are one marked point, as only two half lines leave a point in the boundary. So the surface
is a disc.

## Main results

* `Canon.IdealTriangulation.nonempty_homeomorph_closedBall`: such a surface is a closed disc.
-/

noncomputable section

open scoped Manifold
open Set Metric Topology

namespace Canon

/-- Three paths that leave a boundary point of a surface along the boundary meet again. -/
theorem IsTopologicalManifoldWithBoundary.exists_meet_of_three {X : Type*} [TopologicalSpace X]
    (h : IsTopologicalManifoldWithBoundary 2 X) {p : manifoldBoundary 2 X}
    (γ : Fin 3 → ℝ → manifoldBoundary 2 X) (hc : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (h0 : ∀ i, γ i 0 = p) (hne : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, γ i s ≠ p) :
    ∃ i j, i ≠ j ∧ ∃ s ∈ Ioc (0 : ℝ) 1, ∃ t ∈ Ioc (0 : ℝ) 1, γ i s = γ j t := by
  obtain ⟨g, hg, c, rfl⟩ := h.hasArcs_manifoldBoundary p
  have hsmall : ∀ i, ∃ ε ∈ Ioc (0 : ℝ) 1, MapsTo (γ i) (Icc 0 ε) (range g) := fun i => by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hc i 0 ⟨le_rfl, zero_le_one⟩)
      (hg.isOpen_range.mem_nhds (show γ i 0 ∈ range g from (h0 i).symm ▸ ⟨c, rfl⟩)))
    refine ⟨min (δ / 2) 1, ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩, fun s hs =>
      hball ⟨?_, hs.1, hs.2.trans (min_le_right _ _)⟩⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [min_le_left (δ / 2) 1, hs.2]
  choose ε hε hmaps using hsmall
  let e := hg.isEmbedding.toHomeomorph
  let u : Fin 3 → ℝ → ℝ := fun i => IccExtend (hε i).1.le fun s => e.symm ⟨γ i s, hmaps i s.2⟩
  have hu : ∀ i, ∀ s ∈ Icc 0 (ε i), g (u i s) = γ i s := fun i s hs => by
    simp only [u, IccExtend_of_mem _ _ hs]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨γ i s, hmaps i hs⟩)
  have huc : ∀ i, Continuous (u i) := fun i => by
    refine Continuous.Icc_extend' (e.symm.continuous.comp (Continuous.subtype_mk ?_ _))
    exact ((hc i).mono (Icc_subset_Icc_right (hε i).2)).domRestrict
  have hu0 : ∀ i, u i 0 = c := fun i =>
    hg.injective ((hu i 0 ⟨le_rfl, (hε i).1.le⟩).trans (h0 i))
  have hue : ∀ i, u i (ε i) ≠ c := fun i e' =>
    hne i (ε i) (hε i) ((hu i _ ⟨(hε i).1.le, le_rfl⟩).symm.trans (congrArg g e'))
  -- two of the paths start into the same half line
  obtain ⟨i, j, hij, hside⟩ : ∃ i j, i ≠ j ∧ (c < u i (ε i) ↔ c < u j (ε j)) := by
    obtain ⟨i, j, hij, e'⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i => decide (c < u i (ε i))) (by simp)
    exact ⟨i, j, hij, decide_eq_decide.1 e'⟩
  have hval : ∀ k, ∀ v ∈ uIcc c (u k (ε k)), v ≠ c → ∃ s ∈ Ioc (0 : ℝ) 1, γ k s = g v := by
    intro k v hv hvc
    rw [← hu0 k] at hv
    obtain ⟨s, hs, rfl⟩ := intermediate_value_uIcc ((huc k).continuousOn) hv
    rw [uIcc_of_le (hε k).1.le] at hs
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun e' => hvc (e' ▸ hu0 k), hs.2.trans (hε k).2⟩, ?_⟩
    exact (hu k s hs).symm
  obtain ⟨v, hvc, hvi, hvj⟩ :
      ∃ v, v ≠ c ∧ v ∈ uIcc c (u i (ε i)) ∧ v ∈ uIcc c (u j (ε j)) := by
    rcases lt_or_gt_of_ne (hue i) with hi | hi
    · have hj := lt_of_le_of_ne (not_lt.1 (hside.not.1 hi.le.not_gt)) (hue j)
      refine ⟨max (u i (ε i)) (u j (ε j)), (max_lt hi hj).ne, ?_, ?_⟩
      · exact mem_uIcc.2 (.inr ⟨le_max_left _ _, (max_lt hi hj).le⟩)
      · exact mem_uIcc.2 (.inr ⟨le_max_right _ _, (max_lt hi hj).le⟩)
    · have hj := hside.1 hi
      refine ⟨min (u i (ε i)) (u j (ε j)), (lt_min hi hj).ne', ?_, ?_⟩
      · exact mem_uIcc.2 (.inl ⟨(lt_min hi hj).le, min_le_left _ _⟩)
      · exact mem_uIcc.2 (.inl ⟨(lt_min hi hj).le, min_le_right _ _⟩)
  obtain ⟨s, hs, es⟩ := hval i v hvi hvc
  obtain ⟨t, ht, et⟩ := hval j v hvj hvc
  exact ⟨i, j, hij, s, hs, t, ht, es.trans et.symm⟩

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- Linked faces form one polygon, glued along one edge fewer than there are faces. -/
theorem exists_isFacePolygon_univ [Nonempty (Fin T.numFaces)]
    (hconn : ∀ f g, T.gluing.Linked univ f g) :
    ∃ χ emb Es, IsFacePolygon T χ emb Finset.univ Es ∧ Es.card + 1 = T.numFaces ∧
      ∀ j ∈ Es, ¬T.gluing.IsBoundaryEdge j := by
  have key : ∀ n, 1 ≤ n → n ≤ T.numFaces → ∃ χ emb Fs Es, IsFacePolygon T χ emb Fs Es ∧
      Fs.card = n ∧ Es.card + 1 = n ∧ ∀ j ∈ Es, ¬T.gluing.IsBoundaryEdge j := by
    intro n h1
    induction n, h1 using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨χ, emb, h, -⟩ := exists_isFacePolygon_single T (Classical.arbitrary _)
      exact ⟨χ, emb, _, ∅, h, Finset.card_singleton _, rfl, by simp⟩
    | succ n h1 ih =>
      intro hn
      obtain ⟨χ, emb, Fs, Es, h, hFs, hEs, hint⟩ := ih (by omega)
      obtain ⟨f₀, hf₀⟩ := Finset.card_pos.1 (by omega : 0 < Fs.card)
      obtain ⟨g₀, hg₀⟩ : ∃ g, g ∉ Fs := by
        by_contra! hall
        rw [Finset.eq_univ_of_forall hall, Finset.card_univ, Fintype.card_fin] at hFs
        omega
      obtain ⟨a, b, hab, ha, hb⟩ :
          ∃ a b, T.gluing.Glued univ a b ∧ a.1 ∈ Fs ∧ b.1 ∉ Fs := by
        by_contra! hall
        exact hg₀ (((hconn f₀ g₀).mem_of_closed (P := (· ∈ Fs)) hall).1 hf₀)
      have hj : T.side a.1 a.2 ∉ Es := fun hjE =>
        hb (h.mem_of_side b.1 b.2 ((show T.side a.1 a.2 = T.side b.1 b.2 from hab.2.1) ▸ hjE))
      obtain ⟨χ', emb', -, h', -⟩ := h.exists_insert ha hb hj hab.2.1.symm
      refine ⟨χ', emb', _, _, h', by rw [Finset.card_insert_of_notMem hb, hFs],
        by rw [Finset.card_insert_of_notMem hj, hEs], ?_⟩
      simp only [Finset.mem_insert, forall_eq_or_imp]
      exact ⟨TriangleGluing.not_isBoundarySide_of_side_eq (G := T.gluing) hab.2.1 hab.1, hint⟩
  obtain ⟨χ, emb, Fs, Es, h, hFs, hEs, hint⟩ :=
    key T.numFaces (Fin.pos (Classical.arbitrary _)) le_rfl
  obtain rfl : Fs = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hFs, Fintype.card_fin])
  exact ⟨χ, emb, Es, h, hEs, hint⟩

/-- When every face touches the boundary and one does twice, one edge fewer than faces are all
the interior edges. -/
theorem mem_of_not_isBoundaryEdge (hin : T.gluing.innerFaces = ∅) (hear : ¬T.gluing.HasNoEar)
    {Es : Finset (Fin T.numEdges)} (hcard : Es.card + 1 = T.numFaces)
    (hint : ∀ j ∈ Es, ¬T.gluing.IsBoundaryEdge j) {j : Fin T.numEdges}
    (hj : ¬T.gluing.IsBoundaryEdge j) : j ∈ Es := by
  classical
  by_contra hjE
  simp only [TriangleGluing.hasNoEar_iff, not_forall, not_le] at hear
  obtain ⟨f₀, hf₀⟩ := hear
  have h1 : ∀ f, 1 ≤ T.gluing.boundaryCount f := fun f =>
    Nat.one_le_iff_ne_zero.2 fun h => hin.subset (show f ∈ T.gluing.innerFaces from h)
  have hlow : T.numFaces + 1 ≤ ∑ f, T.gluing.boundaryCount f := by
    have := Finset.sum_lt_sum (s := Finset.univ) (f := fun _ => 1) (fun f _ => h1 f)
      ⟨f₀, Finset.mem_univ _, hf₀⟩
    simpa using this
  have hsum : ∑ f, T.gluing.boundaryCount f =
      (Finset.univ.filter fun p : Fin T.numFaces × Fin 3 =>
        T.gluing.IsBoundaryEdge (T.side p.1 p.2)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    rfl
  have hfib : ∀ e, ¬T.gluing.IsBoundaryEdge e →
      (Finset.univ.filter fun p : Fin T.numFaces × Fin 3 => T.side p.1 p.2 = e).card = 2 := by
    intro e he
    rw [← (T.gluing.ncard_incidences e).resolve_left he, ncard_eq_toFinset_card']
    congr 1
    ext p
    simp
    rfl
  have hup : ((insert j Es).biUnion fun e =>
      Finset.univ.filter fun p : Fin T.numFaces × Fin 3 => T.side p.1 p.2 = e).card =
        2 * (Es.card + 1) := by
    rw [Finset.card_biUnion fun e _ e' _ hne => Finset.disjoint_filter.2 fun p _ h h' =>
      hne (h.symm.trans h')]
    rw [Finset.sum_congr rfl fun e he => hfib e ?_, Finset.sum_const,
      Finset.card_insert_of_notMem hjE, smul_eq_mul, mul_comm]
    exact (Finset.mem_insert.1 he).elim (fun h => h ▸ hj) (hint e)
  have hsub : ((insert j Es).biUnion fun e =>
      Finset.univ.filter fun p : Fin T.numFaces × Fin 3 => T.side p.1 p.2 = e) ⊆
        Finset.univ.filter fun p => ¬T.gluing.IsBoundaryEdge (T.side p.1 p.2) := by
    intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨e, he, rfl⟩ := hp
    exact (Finset.mem_insert.1 he).elim (fun h => h ▸ hj) (hint _)
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun p : Fin T.numFaces × Fin 3 => T.gluing.IsBoundaryEdge (T.side p.1 p.2))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  have := Finset.card_le_card hsub
  omega

/-- Two points of the circle with one marked image are one, when nearby points have different
images. -/
private theorem eq_of_corner (χ : PolygonChart S)
    (hbd : ∀ z ∈ sphere (0 : ℂ) 1, χ.toFun z ∈ manifoldBoundary 2 S.carrier)
    (hinj : ∀ z ∈ sphere (0 : ℂ) 1, ∀ w ∈ sphere (0 : ℂ) 1, χ.toFun z ∉ S.marked →
      χ.toFun z = χ.toFun w → z = w)
    {z z' : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (hz' : z' ∈ sphere (0 : ℂ) 1)
    (hm : χ.toFun z ∈ S.marked) (e : χ.toFun z = χ.toFun z') : z = z' := by
  by_contra hne
  obtain ⟨U, U', hU, hU', hzU, hzU', hUU'⟩ := t2_separation hne
  have hs : ∀ t : ℝ, (Circle.exp t : ℂ) ∈ sphere (0 : ℂ) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  obtain ⟨a, ha⟩ : ∃ a, (Circle.exp a : ℂ) = z :=
    ⟨Complex.arg z, congrArg Subtype.val (Circle.exp_arg ⟨z, hz⟩)⟩
  obtain ⟨b, hb⟩ : ∃ b, (Circle.exp b : ℂ) = z' :=
    ⟨Complex.arg z', congrArg Subtype.val (Circle.exp_arg ⟨z', hz'⟩)⟩
  have hcont : Continuous fun t : ℝ => (Circle.exp t : ℂ) := by fun_prop
  -- short steps do not return
  have hexp : ∀ {x y : ℝ}, (Circle.exp x : ℂ) = Circle.exp y → |x - y| < 2 → x = y := by
    intro x y h hlt
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Subtype.ext h)
    have e' : x - y = n * (2 * Real.pi) := by linarith
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa using hn
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    rw [e', abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    nlinarith [Real.two_le_pi]
  -- a step that stays in the two neighbourhoods and meets no other corner
  have hev : ∀ c, ∀ W : Set ℂ, IsOpen W → (Circle.exp c : ℂ) ∈ W →
      ∀ᶠ s in 𝓝 (0 : ℝ), (Circle.exp (c + s) : ℂ) ∈
        W \ ({w ∈ sphere (0 : ℂ) 1 | χ.toFun w ∈ S.marked} \ {(Circle.exp c : ℂ)}) := by
    intro c W hW hc
    refine ((hcont.comp (continuous_const_add c)).continuousAt).eventually_mem
      ((hW.sdiff (χ.finite_corners.sdiff.isClosed)).mem_nhds ?_)
    simp only [Function.comp_apply, add_zero]
    exact ⟨hc, fun h => h.2 rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hev a U hU (ha ▸ hzU)).and (hev b U' hU' (hb ▸ hzU')))
  set r := min δ 1 / 2 with hr
  have hr0 : 0 < r := half_pos (lt_min hδ one_pos)
  have hr1 : r < 1 ∧ r < δ := by
    constructor <;> linarith [min_le_left δ 1, min_le_right δ 1]
  let base : Fin 3 → ℝ := ![a, a, b]
  let sign : Fin 3 → ℝ := ![r, -r, r]
  let θ : Fin 3 → ℝ → ℝ := fun i s => base i + sign i * s
  have hstep : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1,
      |sign i * s| < 1 ∧ dist (sign i * s) 0 < δ ∧ sign i * s ≠ 0 := fun i s hs => by
    have hsign : |sign i| = r := by fin_cases i <;> simp [sign, abs_of_pos hr0]
    have habs : |sign i * s| = r * s := by rw [abs_mul, hsign, abs_of_pos hs.1]
    refine ⟨by nlinarith [hs.2], by rw [Real.dist_eq, sub_zero]; nlinarith [hs.2], fun h0 => ?_⟩
    rw [h0, abs_zero] at habs
    nlinarith [hs.1]
  let γ : Fin 3 → ℝ → manifoldBoundary 2 S.carrier := fun i s =>
    ⟨χ.toFun (Circle.exp (θ i s)), hbd _ (hs _)⟩
  have hrest : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, χ.toFun (Circle.exp (θ i s)) ∉ S.marked := by
    intro i s hs' hmk
    obtain ⟨h1, h2, h3⟩ := hstep i s hs'
    have hmove : (Circle.exp (θ i s) : ℂ) ≠ Circle.exp (base i) := fun e' =>
      h3 (by have := hexp e' (by simpa [θ] using h1.trans one_lt_two); simpa [θ] using this)
    have hb' := hball h2
    fin_cases i
    exacts [hb'.1.2 ⟨⟨hs _, hmk⟩, hmove⟩, hb'.1.2 ⟨⟨hs _, hmk⟩, hmove⟩,
      hb'.2.2 ⟨⟨hs _, hmk⟩, hmove⟩]
  obtain ⟨i, j, hij, s, hs', t, ht', est⟩ :=
    (MarkedSurface.isTopologicalManifold (S := S)).exists_meet_of_three γ
      (p := ⟨χ.toFun z, hbd z hz⟩)
      (fun i => (Continuous.subtype_mk (χ.continuousOn.comp_continuous
        (hcont.comp (by fun_prop)) fun s => sphere_subset_closedBall (hs _)) _).continuousOn)
      (fun i => Subtype.ext (by fin_cases i <;> simp [γ, θ, base, ha, hb, e]))
      fun i s hs' e' => hrest i s hs' (by
        rw [show χ.toFun (Circle.exp (θ i s)) = χ.toFun z from congrArg Subtype.val e']
        exact hm)
  have eq : (Circle.exp (θ i s) : ℂ) = Circle.exp (θ j t) :=
    hinj _ (hs _) _ (hs _) (hrest i s hs') (congrArg Subtype.val est)
  obtain ⟨si, di, -⟩ := hstep i s hs'
  obtain ⟨sj, dj, -⟩ := hstep j t ht'
  have inU : ∀ {k x}, dist (sign k * x) 0 < δ → (k ≠ 2 → (Circle.exp (θ k x) : ℂ) ∈ U) ∧
      (k = 2 → (Circle.exp (θ k x) : ℂ) ∈ U') := fun {k x} h => by
    have h2 := hball h
    fin_cases k
    exacts [⟨fun _ => h2.1.1, fun h => absurd h (by decide)⟩,
      ⟨fun _ => h2.1.1, fun h => absurd h (by decide)⟩, ⟨fun h => absurd rfl h, fun _ => h2.2.1⟩]
  rcases eq_or_ne i 2 with rfl | hi
  · exact hUU'.notMem_of_mem_left ((inU dj).1 hij.symm) (eq ▸ (inU di).2 rfl)
  rcases eq_or_ne j 2 with rfl | hj
  · exact hUU'.notMem_of_mem_left ((inU di).1 hi) (eq.symm ▸ (inU dj).2 rfl)
  -- the two sides of one corner
  have hbase : base i = base j := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hi | exact absurd rfl hj
  have key : θ i s = θ j t := hexp eq (by
    simp only [θ, hbase, add_sub_add_left_eq_sub]
    linarith [abs_sub (sign i * s) (sign j * t)])
  fin_cases i <;> fin_cases j <;> simp [θ, base, sign] at hij hi hj key
  all_goals nlinarith [mul_pos hr0 hs'.1, mul_pos hr0 ht'.1]

/-- **A connected surface all whose faces touch the boundary, one of them twice, is a disc.** -/
theorem nonempty_homeomorph_closedBall [PreconnectedSpace S.carrier] (hS : S.BoundaryMarked)
    (hin : T.gluing.innerFaces = ∅) (hear : ¬T.gluing.HasNoEar) :
    Nonempty (S.carrier ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨f₀, -⟩ : ∃ f, 2 ≤ T.gluing.boundaryCount f := by
    simpa [TriangleGluing.hasNoEar_iff, not_le, Nat.succ_le_iff] using hear
  have : Nonempty (Fin T.numFaces) := ⟨f₀⟩
  obtain ⟨χ, emb, Es, h, hcard, hint⟩ := T.exists_isFacePolygon_univ (T.linked_of_connected hS)
  have hedge : ∀ {j}, j ∉ Es → T.gluing.IsBoundaryEdge j := fun hj =>
    by_contra fun hb => hj (T.mem_of_not_isBoundaryEdge hin hear hcard hint hb)
  have hbd : ∀ z ∈ sphere (0 : ℂ) 1, χ.toFun z ∈ manifoldBoundary 2 S.carrier := fun z hz => by
    rw [manifoldBoundary_eq_boundary]
    rcases h.mem_skeleton hz with hm | hm
    · exact hS hm
    · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
      exact (T.gluing_isBoundaryEdge_iff j).1 (hedge hj) hm
  have hinj : ∀ z ∈ sphere (0 : ℂ) 1, ∀ w ∈ sphere (0 : ℂ) 1, χ.toFun z ∉ S.marked →
      χ.toFun z = χ.toFun w → z = w := fun z hz w hw hm e => by
    obtain ⟨f, hf, k, hk, q, hq, rfl⟩ := h.exists_side_of_sphere hz hm
    obtain ⟨g, hg, l, hl, r, hr, rfl⟩ := h.exists_side_of_sphere hw (e ▸ hm)
    rw [h.apply_eq f hf q (stdTriangleSide_subset k hq),
      h.apply_eq g hg r (stdTriangleSide_subset l hr)] at e
    have heq : T.side f k = T.side g l := by_contra fun hne => disjoint_left.1
      (T.edge_disjoint hne) ((T.face_side f k).mapsTo hq) (e ▸ (T.face_side g l).mapsTo hr)
    obtain ⟨p, hp⟩ := ncard_eq_one.1 (hedge hk)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hp.subset (show (f, k) ∈ T.gluing.incidences _ from rfl)
      : (f, k) = p).trans (hp.subset (show (g, l) ∈ T.gluing.incidences _ from heq.symm)).symm)
    rw [(T.face_side f k).injOn hq hr e]
  have hinjOn : InjOn χ.toFun (closedBall 0 1) := by
    intro z hz w hw e
    rw [← ball_union_sphere] at hz hw
    rcases hw with hw | hw
    · exact χ.eq_of_apply_eq (ball_union_sphere (x := (0 : ℂ)) (ε := 1) ▸ hz) hw e
    rcases hz with hz | hz
    · exact (χ.eq_of_apply_eq (sphere_subset_closedBall hw) hz e.symm).symm
    by_cases hm : χ.toFun z ∈ S.marked
    exacts [eq_of_corner χ hbd hinj hz hw hm e, hinj z hz w hw hm e]
  have hc : Continuous ((closedBall (0 : ℂ) 1).domRestrict χ.toFun) :=
    χ.continuousOn.domRestrict
  have hsurj : univ ⊆ χ.toFun '' closedBall 0 1 := by
    have hsub : (S.marked : Set S.carrier)ᶜ ⊆ χ.toFun '' closedBall 0 1 := fun x hx => by
      obtain ⟨f, q, hq, rfl⟩ := (T.mem_marked_or_exists_face x).resolve_left hx
      exact ⟨emb f q, h.mapsTo f (Finset.mem_univ f) hq, h.apply_eq f (Finset.mem_univ f) q hq⟩
    have hdense : manifoldInterior 2 S.carrier ⊆ (S.marked : Set S.carrier)ᶜ := fun x hx hm => by
      have hb : x ∈ (𝓡∂ 2).boundary S.carrier := hS hm
      rw [← manifoldBoundary_eq_boundary] at hb
      exact hb hx
    rw [← (MarkedSurface.isTopologicalManifold (S := S)).dense_manifoldInterior.closure_eq]
    exact closure_minimal (hdense.trans hsub)
      ((isCompact_closedBall _ _).image_of_continuousOn χ.continuousOn).isClosed
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    ⟨hinjOn.injective, fun x => let ⟨z, hz, e⟩ := hsurj (mem_univ x); ⟨⟨z, hz⟩, e⟩⟩) hc).symm⟩

end IdealTriangulation

end Canon
