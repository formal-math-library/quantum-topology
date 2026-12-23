import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopSquare
import Canon.Lemmas.Published5.StringNet.MarkedLegs

/-!
# A graph that is straight near its marked points

In discs round its marked points a graph is only the ray straight up. Then it consists of these rays
near the boxes round the marked points.

## Main results

* `Published5.StringNet.exists_agree_strands_of_isLegIn`: the graph agrees with the rays.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A]
  {h : A → ℂ → S} (hd : ∀ a, IsEmbeddedDisc σ univ (h a))
  (hdis : Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare))

include hd hdis in
/-- **A graph that is in discs round its marked points only the ray straight up** consists of these
rays outside a compact set that avoids the boxes of half-width `t`. -/
theorem exists_agree_strands_of_isLegIn {γ : A → ℝ → S} {X : A → C} {q : A → ℝ}
    (hq : ∀ a, q a ∈ Ioo (0 : ℝ) (1 / 2))
    (hγ : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, γ a (q a * s) = straightLeg (h a) s)
    (G : ColouredGraph C σ univ) (hG : ∀ a, IsLegIn (h a) (γ a) (X a) G.toGraphData) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : ∃ K ⊆ outerPart h t, IsCompact K ∧
      G.AgreeOutside (strands (straightLegs h X)) K := by
  choose p e hp hpe hpc hc he hw using fun a => (hG a).exists_leg
  obtain ⟨r, hr, hr'⟩ := exists_between ht.2
  set O : Set S := ⋃ a, h a '' interior (centredBox squareCentre r)
  have hbox : interior (centredBox squareCentre r) ⊆ unitSquare :=
    interior_subset.trans ((centredBox_subset_openUnitSquare hr').trans openUnitSquare_subset)
  have hOo : IsOpen O := isOpen_iUnion fun a => isOpen_image_disc (hd a) isOpen_interior
    (interior_subset.trans (centredBox_subset_openUnitSquare hr'))
  have hray : ∀ s ∈ Icc (0 : ℝ) 1, (⟨1 / 2, (1 + s) / 2⟩ : ℂ) ∈ unitSquare := fun s hs =>
    ⟨⟨by norm_num, by norm_num⟩, by simp only; linarith [hs.1], by simp only; linarith [hs.2]⟩
  have hqs : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, q a * s ∈ Icc (0 : ℝ) 1 := fun a s hs =>
    ⟨mul_nonneg (hq a).1.le hs.1, by nlinarith [(hq a).1, (hq a).2, hs.1, hs.2]⟩
  have hinj : ∀ a b, e a = e b → a = b := fun a b hab => by_contra fun hne => by
    have h0 : straightLeg (h a) 0 = straightLeg (h b) 0 := by
      rw [← hγ a 0 ⟨le_rfl, zero_le_one⟩, ← hγ b 0 ⟨le_rfl, zero_le_one⟩, ← he, ← he, hab, mul_zero,
        mul_zero]
    exact disjoint_left.1 (hdis hne) ⟨_, hray 0 ⟨le_rfl, zero_le_one⟩, rfl⟩
      ⟨_, hray 0 ⟨le_rfl, zero_le_one⟩, h0.symm⟩
  -- the legs as strands
  have hL : ∀ i : Fin (straightLegs h X).length, ∃ a, (straightLegs h X)[i] =
      (straightLeg (h a), X a) := fun i => by
    obtain ⟨a, -, ha⟩ := List.mem_map.1 (List.getElem_mem (l := straightLegs h X) i.2)
    exact ⟨a, ha.symm⟩
  have hL' : ∀ a, ∃ i : Fin (straightLegs h X).length, (straightLegs h X)[i] =
      (straightLeg (h a), X a) := fun a => by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (show (straightLeg (h a), X a) ∈ straightLegs h X from
      List.mem_map.2 ⟨a, by simp, rfl⟩)
    exact ⟨⟨i, hi⟩, e⟩
  -- the edges in the boxes
  have hedge : ∀ e', ∀ τ ∈ Ioo (0 : ℝ) 1, G.edge e' τ ∈ O → ∃ a, e' = e a ∧ τ < q a := by
    intro e' τ hτ hm
    obtain ⟨a, z, hz, hzx⟩ := mem_iUnion.1 hm
    obtain ⟨z', hz', hx⟩ := (hG a).support_subset
      ⟨edge_mem_support _ e' (Ioo_subset_Icc_self hτ), ⟨z, hbox hz, hzx⟩⟩
    rw [segment_eq_image_lineMap] at hz'
    obtain ⟨s, hs, rfl⟩ := hz'
    rw [lineMap_squareCentre_rim, show 1 / 2 + s / 2 = (1 + s) / 2 by ring] at hx
    obtain ⟨rfl, hqτ⟩ := eq_of_edge_eq G hτ (hqs a s hs)
      (hx.symm.trans ((hγ a s hs).symm.trans (congrFun (he a) _).symm))
    have hz1 : z = ⟨1 / 2, (1 + s) / 2⟩ := (hd a).injOn (hbox hz) (hray s hs) (hzx.trans hx.symm)
    have hs1 : s / 2 < r := by
      have := (le_max_right _ _).trans_lt (mem_interior_centredBox_iff.1 hz)
      rw [hz1] at this
      linarith [(abs_lt.1 this).2]
    exact ⟨a, rfl, hqτ ▸ mul_lt_of_lt_one_right (hq a).1 (by linarith)⟩
  have hcol : ∀ a i, (straightLegs h X)[i] = (straightLeg (h a), X a) →
      (strands (straightLegs h X)).colour i = G.colour (e a) := fun a i hi =>
    (congrArg Prod.snd hi).trans (hc a).symm
  have hvert : ∀ a i, (straightLegs h X)[i] = (straightLeg (h a), X a) →
      (strands (straightLegs h X)).vertex (strandEnd _ i true) = G.vertex (p a) := fun a i hi =>
    (vertex_strandEnd _ i true).trans ((congrFun (congrArg Prod.fst hi) 0).trans
      ((straightLeg_zero (h a)).trans (hp a).symm))
  have hends : ∀ a i, (straightLegs h X)[i] = (straightLeg (h a), X a) →
      (strands (straightLegs h X)).ends (strandEnd _ i true) = G.ends (p a) := fun a i hi => by
    rw [GraphData.ends, GraphData.ends, halfEdges_strandEnd, hpe]
    exact congrArg (fun Y => [(Y, true)]) (hcol a i hi)
  have htime : ∀ a i, (straightLegs h X)[i] = (straightLeg (h a), X a) → ∀ s ∈ Icc (0 : ℝ) 1,
      G.edge (e a) (q a * s) = (strands (straightLegs h X)).edge i s := fun a i hi s hs =>
    (congrFun (he a) _).trans ((hγ a s hs).trans (congrFun (congrArg Prod.fst hi) s).symm)
  have hag : G.AgreeOutside (strands (straightLegs h X)) Oᶜ := by
    constructor
    · refine occursOutside_of_affine (fun e' x y hx hxy hy hn => ?_) fun v hv => ?_
      · have hin : ∀ τ ∈ Ioo x y, ∃ a, e' = e a ∧ τ < q a := fun τ hτ =>
          hedge e' τ ⟨hx.trans_lt hτ.1, hτ.2.trans_le hy⟩
            (not_not.1 (hn τ (Ioo_subset_Icc_self hτ)))
        obtain ⟨a, rfl, hlt⟩ := hin ((x + y) / 2) ⟨by linarith, by linarith⟩
        have hya : y ≤ q a := by
          by_contra! hgt
          obtain ⟨b, hb, hlt'⟩ := hin (q a) ⟨by linarith, hgt⟩
          exact (hinj _ _ hb ▸ hlt').false
        obtain ⟨i, hi⟩ := hL' a
        have hqa := (hq a).1
        have hq1 : ∀ τ ∈ Icc x y, (q a)⁻¹ * τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
          ⟨mul_nonneg (inv_nonneg.2 hqa.le) (hx.trans hτ.1), by
            rw [inv_mul_le_iff₀ hqa, mul_one]
            exact hτ.2.trans hya⟩
        refine ⟨i, 0, (q a)⁻¹, inv_pos.2 hqa, ?_, ?_, hcol a i hi, fun τ hτ => ?_⟩
        · rw [zero_add]
          exact (hq1 x ⟨le_rfl, hxy.le⟩).1
        · rw [zero_add]
          exact (hq1 y ⟨hxy.le, le_rfl⟩).2
        · rw [zero_add, ← htime a i hi _ (hq1 τ hτ), mul_inv_cancel_left₀ hqa.ne']
      · obtain ⟨a, z, hz, hzx⟩ := mem_iUnion.1 (not_not.1 hv)
        obtain rfl := hw a v ⟨z, hbox hz, hzx⟩
        obtain ⟨i, hi⟩ := hL' a
        refine ⟨_, hvert a i hi, (hends a i hi).symm, by rw [hpc]; exact Limits.zero_comp,
          fun n b hb => ?_⟩
        rw [hpe] at hb
        obtain ⟨rfl, rfl⟩ : n = 0 ∧ (e a, true) = b := by
          rcases n with _ | n
          exacts [⟨rfl, Option.some.inj hb⟩, nomatch hb]
        have hqa := (hq a).1
        refine ⟨(i, true), by rw [halfEdges_strandEnd]; rfl, (q a)⁻¹, inv_pos.2 hqa,
          fun τ hτ h1 => ?_⟩
        have := htime a i hi ((q a)⁻¹ * τ) ⟨mul_nonneg (inv_nonneg.2 hqa.le) hτ.1, h1⟩
        rw [mul_inv_cancel_left₀ hqa.ne'] at this
        exact this.symm
    · refine occursOutside_of_affine (fun i x y hx hxy hy hn => ?_) fun v hv => ?_
      · obtain ⟨a, hi⟩ := hL i
        refine ⟨e a, 0, q a, (hq a).1, ?_, ?_, (hcol a i hi).symm, fun τ hτ => ?_⟩
        · rw [zero_add]
          exact (hqs a x ⟨hx, hxy.le.trans hy⟩).1
        · rw [zero_add]
          exact (hqs a y ⟨hx.trans hxy.le, hy⟩).2
        · rw [zero_add]
          exact htime a i hi τ ⟨hx.trans hτ.1, hτ.2.trans hy⟩
      · obtain ⟨i, b, rfl⟩ := exists_strandEnd _ v
        obtain ⟨a, hi⟩ := hL i
        cases b
        · obtain ⟨c, z, hz, hzx⟩ := mem_iUnion.1 (not_not.1 hv)
          replace hzx : h c z = straightLeg (h a) 1 := hzx.trans ((vertex_strandEnd _ i false).trans
            (congrFun (congrArg Prod.fst hi) 1))
          have h1 := hray 1 ⟨zero_le_one, le_rfl⟩
          obtain rfl : c = a := by_contra fun hne =>
            disjoint_left.1 (hdis hne) ⟨z, hbox hz, hzx⟩ ⟨_, h1, rfl⟩
          obtain rfl := (hd c).injOn (hbox hz) h1 hzx
          have := (abs_lt.1 ((le_max_right _ _).trans_lt (mem_interior_centredBox_iff.1 hz))).2
          linarith
        · refine ⟨p a, (hvert a i hi).symm, hends a i hi, by rw [hpc]; exact Limits.zero_comp,
            fun n b hb => ?_⟩
          rw [halfEdges_strandEnd] at hb
          obtain ⟨rfl, rfl⟩ : n = 0 ∧ (i, true) = b := by
            rcases n with _ | n
            exacts [⟨rfl, Option.some.inj hb⟩, nomatch hb]
          exact ⟨(e a, true), by rw [hpe]; rfl, q a, (hq a).1, fun τ hτ _ => htime a i hi τ hτ⟩
  refine ⟨G.support \ O, fun x hx hm => ?_, (isCompact_support G).diff hOo,
    AgreeOutside.of_support hag (fun x hx => hx) fun x hx => ⟨?_, hx.2⟩⟩
  · obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.1 hm
    exact hx.2 (mem_iUnion.2 ⟨a, z, mem_interior_centredBox_iff.2
      ((mem_centredBox_iff.1 hz).trans_lt hr), rfl⟩)
  · obtain ⟨q', hq', τ, hτ, rfl⟩ := exists_of_mem_support_strands hx.1
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq'
    change straightLeg (h a) τ ∈ G.support
    rw [← hγ a τ hτ, ← he]
    exact edge_mem_support _ _ (hqs a τ hτ)

end Published5.StringNet
