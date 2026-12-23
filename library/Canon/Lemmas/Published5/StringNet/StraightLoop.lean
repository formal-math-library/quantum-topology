import Canon.Lemmas.Published5.StringNet.MarkedLegs
import Canon.Lemmas.Published5.StringNet.RingCross

/-!
# A graph with a loop round a marked point near this point

A graph that is straight near its marked points stays so in smaller boxes when a loop round one of
these points is added.

## Main results

* `Published5.StringNet.exists_agree_strands_of_isCrossLoop`: the graph with the loop agrees with
  the rays.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]
  {h : A → ℂ → S} (hd : ∀ a, IsEmbeddedDisc σ univ (h a))
  (hdis : Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare))

include hd hdis in
/-- In a box smaller than the loop a graph with a loop round a marked point is the ray. -/
theorem agree_strands_of_isCrossLoop {X : A → C} {G : GraphData C S} (L : ColouredGraph C σ univ)
    {s r : ℝ} {a : A} {y : Center C} (hy : y.1 = X a) {B : C} (hs : 0 < s)
    (hr : r ∈ Ioc (2 * s) 1) (hL : IsCrossLoop (h a) (5 / 8) r y B G L.toGraphData)
    (hL0 : ∀ w, L.vertex w = h a squareCentre → L.vertexColour w = 0) :
    L.AgreeOutside (strands (straightLegs h X))
      (h a '' interior (centredBox squareCentre s))ᶜ := by
  obtain ⟨p, q, e, l, e', hp, hq, hw, hpe, hqe, hedge, he, -⟩ := hL.exists_loop
  have hr0 : r ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  set O : Set S := h a '' interior (centredBox squareCentre s)
  have hbox : ∀ {z}, z ∈ interior (centredBox squareCentre s) → 2 * boxDist squareCentre z < r :=
    fun {z} hz => by linarith [mem_interior_centredBox_iff.1 hz, hr.1]
  have hsq : ∀ {z}, z ∈ interior (centredBox squareCentre s) → z ∈ unitSquare := fun {z} hz =>
    mem_unitSquare_iff.2 ((hbox hz).le.trans hr.2)
  have hOD : O ⊆ shrunkDisc (h a) r '' unitSquare := by
    rintro _ ⟨z, hz, rfl⟩
    exact (mem_shrunkDisc_iff (hd a) hr0 (hsq hz)).2 (hbox hz).le
  have hray : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → straightLeg (h a) t ∈ O → t < r := by
    rintro t ht ⟨z, hz, hzt⟩
    obtain rfl := (hd a).injOn (hsq hz) (straight_mem_unitSquare ht) hzt
    have := hbox hz
    rwa [boxDist_straight ht.1] at this
  have hrim : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → shrunkDisc (h a) r (rim x) ∉ O := by
    rintro x hx ⟨z, hz, hzx⟩
    obtain rfl := (hd a).injOn (hsq hz) (homothety_mem_unitSquare (Ioc_subset_Icc_self hr0)
      (rim_mem hx).1) hzx
    have := hbox hz
    rw [boxDist_homothety hr0.1.le, mul_left_comm, boxDist_rim hx, mul_one] at this
    exact this.false
  have hcol : L.colour e = X a := by
    rw [GraphData.ends, hqe] at he
    exact (congrArg Prod.fst (List.cons.inj he).1).trans hy
  have hedge' : ∀ t ∈ Icc (0 : ℝ) 1, L.edge e t = straightLeg (h a) (r * t) := fun t ht =>
    (hedge t ht).1.trans (shrunkDisc_lineMap _ _ _)
  have hvO : ∀ w, L.vertex w ∈ O → w = p := fun w hwO => by
    refine (hw w (hOD hwO)).resolve_right ?_
    rintro rfl
    exact hrim (by norm_num) (hq ▸ hwO)
  -- the edges in the box
  have heO : ∀ e₁, ∀ τ ∈ Ioo (0 : ℝ) 1, L.edge e₁ τ ∈ O → e₁ = e := by
    intro e₁ τ hτ hm
    obtain ⟨z, hz | ⟨x, hx, rfl⟩, hzx⟩ := hL.support_subset
      ⟨edge_mem_support _ e₁ (Ioo_subset_Icc_self hτ), hOD hm⟩
    · rw [segment_eq_image_lineMap] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact (eq_of_edge_eq L hτ ht (hzx.symm.trans (hedge t ht).1.symm)).1.symm
    · exact (hrim hx (hzx ▸ hm)).elim
  -- the ray as a strand
  have hT : ∃ i : Fin (straightLegs h X).length,
      (straightLegs h X)[i] = (straightLeg (h a), X a) := by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (show (straightLeg (h a), X a) ∈ straightLegs h X from
      List.mem_map.2 ⟨a, by simp, rfl⟩)
    exact ⟨⟨i, hi⟩, e⟩
  have hstrand : ∀ i : Fin (straightLegs h X).length, ∀ t ∈ Icc (0 : ℝ) 1,
      (strands (straightLegs h X)).edge i t ∈ O →
        (straightLegs h X)[i] = (straightLeg (h a), X a) := by
    intro i t ht hm
    obtain ⟨b, -, hb⟩ := List.mem_map.1 (List.getElem_mem (l := straightLegs h X) i.2)
    obtain ⟨z, hz, hzt⟩ := hm
    obtain rfl : a = b := by_contra fun hne => disjoint_left.1 (hdis hne) ⟨z, hsq hz, rfl⟩
      ⟨_, straight_mem_unitSquare ht, (congrFun (congrArg Prod.fst hb) t).trans hzt.symm⟩
    exact hb.symm
  have hTe : ∀ i : Fin (straightLegs h X).length, (straightLegs h X)[i] = (straightLeg (h a), X a) →
      (∀ t, (strands (straightLegs h X)).edge i t = straightLeg (h a) t) ∧
        (strands (straightLegs h X)).colour i = L.colour e ∧
        (strands (straightLegs h X)).vertex (strandEnd _ i true) = L.vertex p ∧
        (strands (straightLegs h X)).ends (strandEnd _ i true) = L.ends p := by
    intro i hi
    have h1 : ∀ t, (strands (straightLegs h X)).edge i t = straightLeg (h a) t :=
      congrFun (congrArg Prod.fst hi)
    have h2 : (strands (straightLegs h X)).colour i = L.colour e :=
      (congrArg Prod.snd hi).trans hcol.symm
    refine ⟨h1, h2, (vertex_strandEnd _ i true).trans ((h1 0).trans
      ((straightLeg_zero (h a)).trans hp.symm)), ?_⟩
    rw [GraphData.ends, GraphData.ends, halfEdges_strandEnd, hpe]
    exact congrArg (fun Y => [(Y, true)]) h2
  have hpc := hL0 p hp
  have hinv : ∀ {t : ℝ}, 0 ≤ t → t < r → r⁻¹ * t ∈ Icc (0 : ℝ) 1 := fun {t} h0 h1 =>
    ⟨mul_nonneg (inv_nonneg.2 hr0.1.le) h0, by
      rw [inv_mul_le_iff₀ hr0.1, mul_one]
      exact h1.le⟩
  constructor
  · obtain ⟨i, hi⟩ := hT
    obtain ⟨h1, h2, h3, h4⟩ := hTe i hi
    refine occursOutside_of_affine (fun e₁ x y hx hxy hy hn => ?_) fun v hv => ?_
    · obtain rfl := heO e₁ ((x + y) / 2) ⟨by linarith, by linarith⟩
        (not_not.1 (hn _ ⟨by linarith, by linarith⟩))
      refine ⟨i, 0, r, hr0.1, ?_, ?_, h2, fun τ hτ => ?_⟩
      · rw [zero_add]
        exact mul_nonneg hr0.1.le hx
      · rw [zero_add]
        exact mul_le_one₀ hr0.2 (hx.trans hxy.le) hy
      · rw [zero_add, h1, hedge' τ ⟨hx.trans hτ.1, hτ.2.trans hy⟩]
    · obtain rfl := hvO v (not_not.1 hv)
      refine ⟨_, h3, h4.symm, by rw [hpc]; exact Limits.zero_comp, fun n b hb => ?_⟩
      rw [hpe] at hb
      obtain ⟨rfl, rfl⟩ : n = 0 ∧ (e, true) = b := by
        rcases n with _ | n
        exacts [⟨rfl, Option.some.inj hb⟩, nomatch hb]
      exact ⟨(i, true), by rw [halfEdges_strandEnd]; rfl, r, hr0.1, fun τ hτ _ =>
        (h1 _).trans (hedge' τ hτ).symm⟩
  · refine occursOutside_of_affine (fun i x y hx hxy hy hn => ?_) fun v hv => ?_
    · obtain ⟨h1, h2, -, -⟩ := hTe i (hstrand i x ⟨hx, hxy.le.trans hy⟩
        (not_not.1 (hn x ⟨le_rfl, hxy.le⟩)))
      have hlt : ∀ τ ∈ Icc x y, τ < r := fun τ hτ => hray ⟨hx.trans hτ.1, hτ.2.trans hy⟩
        (h1 τ ▸ not_not.1 (hn τ hτ))
      refine ⟨e, 0, r⁻¹, inv_pos.2 hr0.1, ?_, ?_, h2.symm, fun τ hτ => ?_⟩
      · rw [zero_add]
        exact (hinv hx (hlt x ⟨le_rfl, hxy.le⟩)).1
      · rw [zero_add]
        exact (hinv (hx.trans hxy.le) (hlt y ⟨hxy.le, le_rfl⟩)).2
      · rw [zero_add, h1, hedge' _ (hinv (hx.trans hτ.1) (hlt τ hτ)),
          mul_inv_cancel_left₀ hr0.1.ne']
    · obtain ⟨i, b, rfl⟩ := exists_strandEnd _ v
      have hm := not_not.1 hv
      rw [vertex_strandEnd] at hm
      obtain ⟨h1, -, h3, h4⟩ := hTe i (hstrand i (cond b 0 1) (by cases b <;> simp) hm)
      cases b
      · exact absurd (hray ⟨zero_le_one, le_rfl⟩ (h1 1 ▸ hm)) hr.2.not_gt
      · refine ⟨p, h3.symm, h4, by rw [hpc]; exact Limits.zero_comp, fun n b hb => ?_⟩
        rw [halfEdges_strandEnd] at hb
        obtain ⟨rfl, rfl⟩ : n = 0 ∧ (i, true) = b := by
          rcases n with _ | n
          exacts [⟨rfl, Option.some.inj hb⟩, nomatch hb]
        refine ⟨(e, true), by rw [hpe]; rfl, r⁻¹, inv_pos.2 hr0.1, fun τ hτ hτr => ?_⟩
        change L.edge e (r⁻¹ * τ) = (strands (straightLegs h X)).edge i τ
        rw [h1, hedge' _ ⟨mul_nonneg (inv_nonneg.2 hr0.1.le) hτ.1, hτr⟩,
          mul_inv_cancel_left₀ hr0.1.ne']

include hd hdis in
/-- **A loop round a marked point leaves the graph straight near this point**: outside a compact set
that avoids the boxes of half-width `t`, smaller than the loop, the graph with the loop consists of
the rays if the graph without it does. -/
theorem exists_agree_strands_of_isCrossLoop {X : A → C} {G L : ColouredGraph C σ univ} {t r : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) (hG : ∃ K ⊆ outerPart h t, IsCompact K ∧
      G.AgreeOutside (strands (straightLegs h X)) K) {a : A} {y : Center C} (hy : y.1 = X a) {B : C}
    (hr : r ∈ Ioc (2 * t) 1)
    (hL : IsCrossLoop (h a) (5 / 8) r y B G.toGraphData L.toGraphData)
    (hL0 : ∀ w, L.vertex w = h a squareCentre → L.vertexColour w = 0) :
    ∃ K ⊆ outerPart h t, IsCompact K ∧ L.AgreeOutside (strands (straightLegs h X)) K := by
  have := σ.t2Space
  obtain ⟨K, hK, hKc, hGK⟩ := hG
  obtain ⟨ε, hKε, hε⟩ := ((eventually_subset_outerPart hd ht.2 hKc hK).and
    (Ioo_mem_nhdsGT (show 0 < r / 2 - t by linarith [hr.1]))).exists
  have hs : t + ε < 1 / 2 := by linarith [hε.2, hr.2]
  have hsub : interior (centredBox squareCentre (t + ε)) ⊆ openUnitSquare :=
    interior_subset.trans (centredBox_subset_openUnitSquare hs)
  set O : Set S := h a '' interior (centredBox squareCentre (t + ε))
  have hO : IsOpen O := isOpen_image_disc (hd a) isOpen_interior hsub
  have hr0 : r ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hr.1, ht.1], hr.2⟩
  have hD : IsCompact (shrunkDisc (h a) r '' unitSquare) := by
    rw [shrunkDisc, image_comp]
    refine (isCompact_unitSquare.image
      (AffineMap.homothety_continuous squareCentre r)).image_of_continuousOn
        ((continuousOn_disc (hd a)).mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact homothety_mem_unitSquare (Ioc_subset_Icc_self hr0) hz
  have h1 := agree_strands_of_isCrossLoop hd hdis L hy (s := t + ε) (by linarith [ht.1, hε.1])
    ⟨by linarith [hε.2], hr.2⟩ hL hL0
  have h2 : G.AgreeOutside (strands (straightLegs h X)) Oᶜ := agreeOutside_mono (fun x hx hxO =>
    hKε hx (mem_iUnion.2 ⟨a, image_mono interior_subset hxO⟩)) hGK
  have h3 : L.AgreeOutside G.toGraphData (shrunkDisc (h a) r '' unitSquare ∩ Oᶜ) :=
    agreeOutside_inter L G hD.isClosed hO.isClosed_compl ⟨hL.agree.2, hL.agree.1⟩
      (AgreeOutside.trans h1 ⟨h2.2, h2.1⟩)
  refine ⟨K ∪ shrunkDisc (h a) r '' unitSquare ∩ Oᶜ, union_subset hK ?_,
    hKc.union (hD.diff hO), AgreeOutside.trans (agreeOutside_mono subset_union_right h3)
      (agreeOutside_mono subset_union_left hGK)⟩
  rintro _ ⟨⟨z, hz, rfl⟩, hzO⟩
  have hz' := homothety_mem_unitSquare (Ioc_subset_Icc_self hr0) hz
  refine (mem_outerPart_iff hd hdis ht.2 hz').2 (not_le.1 fun hle => hzO
    (mem_image_of_mem _ (mem_interior_centredBox_iff.2 (by linarith [hε.1]))))

end Published5.StringNet
