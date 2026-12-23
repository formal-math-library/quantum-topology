/-
Functions of coloured graphs that do not change when a picture is replaced by one vertex.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Class
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Replace
import Canon.Lemmas.BordismPresentation.StringNet.Value.Congr
import Canon.Lemmas.BordismPresentation.StringNet.Value.Split
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.CutPictured
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Pictured
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Rotate

/-!
# Replacing a part with a value by one vertex

A function of piecewise-linear coloured graphs that does not change when a picture in a piece of a
disc is replaced by one vertex does not change either when the part of a graph with a value in the
disc is replaced by one vertex of that colour.

## Main definitions

* `Links5.StringNet.IsPictureInvariant`: such functions.

## Main results

* `Links5.StringNet.agreeOutside_compl`: a change on one side of a wall is none on the other.
* `Links5.StringNet.IsPictureInvariant.eq_of_hasValue`: parts with a value can be replaced.
-/

open CategoryTheory MonoidalCategory Set Filter Topology
open scoped Manifold ComplexConjugate

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (Leg legsObj lineObj castLine opposite oppositeLine rotateLine
  glueLines ColouredGraph GraphData SurfaceOrientation IsEmbeddedDisc HasValue)
open BordismPresentation.StringNets
open Canon.StringNet (unitSquare)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}

/-! ### Graphs with the same part in a piece -/

/-- A star of a graph is a star of each graph with the same part in the piece. -/
theorem exists_isStar_of_occurs {G : ColouredGraph C σ U} {G' : ColouredGraph C σ U'} {K : Set S}
    (ho : G.toGraphData.AgreeOutside G'.toGraphData K) (hsup : G'.support \ K ⊆ G.support)
    {Q : Set ℂ} (hQ : IsPiece Q) (hdis : Disjoint (h '' Q) K) {v : Fin G.numVertices} {m : ℂ}
    {q : List ℂ} (hs : G.IsStar h Q v m q) :
    ∃ (v' : Fin G'.numVertices) (he : G.ends v = G'.ends v'),
      G.vertexColour v ≫ eqToHom (congrArg lineObj he) = G'.vertexColour v' ∧
        G'.IsStar h Q v' m q := by
  obtain ⟨hm, hq, hl, hv, hlegs, huniq, hedge⟩ := hs
  have hout : ∀ {x}, x ∈ h '' Q → x ∉ K := fun hx => disjoint_left.1 hdis hx
  have hmQ : h m ∈ h '' Q := mem_image_of_mem h (interior_subset hm)
  obtain ⟨v', hv', he, hcol, hgerms⟩ := ho.1.2 v (hout (hv ▸ hmQ))
  have hlen : (G'.halfEdges v').length = (G.halfEdges v).length := by
    simpa [GraphData.ends] using congrArg List.length he.symm
  refine ⟨v', he, hcol, hm, hq, hl.trans hlen.symm, hv'.trans hv, fun i a' z hi hz => ?_,
    fun w hw => ?_, fun e t ht hmem => ?_⟩
  · have hil : i < (G.halfEdges v).length := hlen ▸ (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨a, hai⟩ : ∃ a, (G.halfEdges v)[i]? = some a := ⟨_, List.getElem?_eq_getElem hil⟩
    obtain ⟨a₀, ha₀, ε, hε, ψ, h0, -, hψc, hψm, hψg⟩ := hgerms i a hai
    obtain rfl : a₀ = a' := Option.some.inj (ha₀.symm.trans hi)
    obtain ⟨χ, χ0, χmono, χc, χmaps, χeq⟩ := hlegs i a z hai hz
    have hside : a₀.2 = a.2 := by
      have := congrArg (fun l => (l[i]?).map Prod.snd) he
      simpa [GraphData.ends, hai, hi] using this.symm
    have hz' := hQ.frontier_subset (hq z (List.mem_of_getElem? hz))
    have hr : χ 1 ∈ Ioc (0 : ℝ) 1 := ⟨χ0 ▸ χmono (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) one_pos, (χmaps (right_mem_Icc.2 zero_le_one)).2⟩
    have hr' : ∀ t ∈ Icc (0 : ℝ) 1, χ t ∈ Icc 0 (χ 1) := fun t ht =>
      ⟨χ0 ▸ χmono.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
        χmono.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩
    obtain ⟨φ, φ0, φmono, φc, φmaps, φeq⟩ := exists_germ_extension (eq_of_edge_eq G') ho.1 hside hr
      (fun s hs => by
        obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one χc
          (show s ∈ Icc (χ 0) (χ 1) by rwa [χ0])
        rw [χeq t ht]
        exact hout (mem_image_of_mem h
          (combination_mem hQ.convex (interior_subset hm) hz' ht)))
      hε h0 hψc hψm hψg
    exact ⟨φ ∘ χ, by simp [χ0, φ0], φmono.comp χmono hr', φc.comp χc hr', φmaps.comp hr',
      fun t ht => (φeq _ (hr' t ht)).trans (χeq t ht)⟩
  · obtain ⟨w₀, hw₀, -⟩ := ho.2.2 w (hout hw)
    obtain rfl := huniq w₀ (hw₀.symm ▸ hw)
    exact G'.vertex_injective (hw₀.symm.trans hv'.symm)
  · rcases hsup ⟨.inr (mem_iUnion.2 ⟨e, t, ht, rfl⟩), hout hmem⟩ with ⟨u, hu⟩ | hu
    · obtain rfl := huniq u (hu ▸ hmem)
      have het : G'.edge e t = G'.vertex v' := hu.symm.trans hv'.symm
      obtain ⟨a, haa⟩ : ∃ a, a ∈ G'.halfEdges v' := by
        rcases ht.1.eq_or_lt with rfl | h0
        · exact ⟨(e, true), (G'.mem_halfEdges v' _).2
            (G'.vertex_injective ((G'.edge_zero e).symm.trans het))⟩
        rcases ht.2.eq_or_lt with rfl | h1
        · exact ⟨(e, false), (G'.mem_halfEdges v' _).2
            (G'.vertex_injective ((G'.edge_one e).symm.trans het))⟩
        exact absurd ⟨v', het.symm⟩ (G'.edge_mem e t ⟨h0, h1⟩).2
      obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos
        (l := q) (by rw [hl, ← hlen]; exact List.length_pos_of_mem haa)
      exact ⟨z, hz, m, left_mem_segment _ _ _, hv.symm.trans hu⟩
    · obtain ⟨e₀, t₀, ht₀, h₀⟩ := mem_iUnion.1 hu
      obtain ⟨z, hz, hzm⟩ := hedge e₀ t₀ ht₀ (h₀.symm ▸ hmem)
      exact ⟨z, hz, h₀ ▸ hzm⟩

variable [T2Space S]

omit [T2Space S] in
/-- Inside an interval of an edge on one side of a wall the edge is off the wall. -/
theorem notMem_of_wall {G : ColouredGraph C σ U} (hd : IsEmbeddedDisc σ U' h) {P Q : Set ℂ}
    (hP : IsPiece P) (hQ : Q ⊆ unitSquare) (hPQ : Disjoint (interior P) Q) {L : List (Leg C)}
    (hL : HasLegs G.toGraphData h P L) {e : Fin G.numEdges} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hmem : ∀ t ∈ Icc a b, G.edge e t ∈ h '' Q) : ∀ t ∈ Ioo a b, G.edge e t ∉ h '' P := by
  -- on the interval the edge is in `P` at breaks only
  have hbr : ∀ t ∈ Ioo a b, G.edge e t ∈ h '' P → t ∈ breaks G.toGraphData h P e := by
    rintro t ht ⟨z, hz, hzt⟩
    obtain ⟨w, hw, hwt⟩ := hmem t (Ioo_subset_Icc_self ht)
    obtain rfl : z = w := hd.injOn (hP.subset hz) (hQ hw) (hzt.trans hwt.symm)
    exact .inr ⟨⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩, z,
      ⟨subset_closure hz, fun hi => disjoint_left.1 hPQ hi hw⟩, hzt⟩
  intro t ht htP
  obtain ⟨z, hz, hzt⟩ := mem_of_mem_breaks (hbr t ht htP) ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
  obtain ⟨x, hx, rfl⟩ := hL.exists_leg z hz (hzt ▸ edge_mem_support _ _
    ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩)
  obtain ⟨e', τ, hτ, he', -, hev⟩ := hL.isLegAt x hx
  obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G hτ ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
    (he'.trans hzt)
  -- beside the crossing it is in `P` on one side
  have hnear := (hev.and (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2))).and
    (nhdsNE_le_cofinite t (finite_breaks hL e).compl_mem_cofinite)
  cases hx2 : x.colour.2
  · obtain ⟨s, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := ((hnear.filter_mono (nhdsGT_le_nhdsNE t)).and
      eventually_mem_nhdsWithin).exists
    exact h3 (hbr s h2 (h1.2 (by simpa [hx2] using (mem_Ioi.1 h4).le)))
  · obtain ⟨s, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := ((hnear.filter_mono (nhdsLT_le_nhdsNE t)).and
      eventually_mem_nhdsWithin).exists
    exact h3 (hbr s h2 (h1.2 (by simpa [hx2] using mem_Iio.1 h4)))

/-- One direction of `agreeOutside_compl`. -/
theorem occursOutside_compl {G : ColouredGraph C σ U} {G' : ColouredGraph C σ U'}
    {U₀ : Set S} (hd : IsEmbeddedDisc σ U₀ h) {P Q : Set ℂ} (hP : IsPiece P) (hQ : Q ⊆ unitSquare)
    (hPQ : Disjoint (interior P) Q) {L : List (Leg C)} (hL : HasLegs G.toGraphData h P L)
    (ha : G.AgreeOutside G'.toGraphData (h '' P)) : G.OccursOutside G'.toGraphData (h '' Q)ᶜ := by
  refine ⟨fun e a ha₀ b hb₀ hab hn => ?_, fun v hv => ha.1.2 v ?_⟩
  · have hn' := notMem_of_wall hd hP hQ hPQ hL ha₀.1 hb₀.2 fun t ht => not_not.1 (hn t ht)
    refine isTraced_of_interior G G' ha₀.1 hb₀.2 hab (fun t ht ⟨w, hw⟩ => ?_)
      fun s u has hsu hub => ha.1.1 e s ⟨ha₀.1.trans has.le, (hsu.trans hub).le.trans hb₀.2⟩ u
        ⟨ha₀.1.trans (has.trans hsu).le, hub.le.trans hb₀.2⟩ hsu fun t ht =>
          hn' t ⟨has.trans_le ht.1, ht.2.trans_lt hub⟩
    obtain ⟨w₀, hw₀, -⟩ := ha.2.2 w (hw ▸ hn' t ht)
    exact (G.edge_mem e t ⟨ha₀.1.trans_lt ht.1, ht.2.trans_le hb₀.2⟩).2 ⟨w₀, hw₀.trans hw⟩
  · rintro ⟨z, hz, hzv⟩
    obtain ⟨w, hw, hwv⟩ := not_not.1 hv
    obtain rfl : z = w := hd.injOn (hP.subset hz) (hQ hw) (hzv.trans hwv.symm)
    exact hL.vertex_ne z ⟨subset_closure hz, fun hi => disjoint_left.1 hPQ hi hw⟩ v hzv.symm

/-- **A change on one side of a wall is none on the other**: graphs that agree outside the piece
`P`, with the same legs there, have the same part in a piece `Q` beside it. -/
theorem agreeOutside_compl {G : ColouredGraph C σ U} {G' : ColouredGraph C σ U'} {U₀ : Set S}
    (hd : IsEmbeddedDisc σ U₀ h) {P Q : Set ℂ} (hP : IsPiece P) (hQ : Q ⊆ unitSquare)
    (hPQ : Disjoint (interior P) Q) {L : List (Leg C)} (hL : HasLegs G.toGraphData h P L)
    (hL' : HasLegs G'.toGraphData h P L) (ha : G.AgreeOutside G'.toGraphData (h '' P)) :
    G.AgreeOutside G'.toGraphData (h '' Q)ᶜ ∧ G'.support \ (h '' Q)ᶜ ⊆ G.support := by
  refine ⟨⟨occursOutside_compl hd hP hQ hPQ hL ha,
    occursOutside_compl hd hP hQ hPQ hL' ⟨ha.2, ha.1⟩⟩, fun y ⟨hy, hyQ⟩ => ?_⟩
  by_cases hyP : y ∈ h '' P
  · obtain ⟨z, hz, rfl⟩ := hyP
    obtain ⟨w, hw, hwz⟩ := not_not.1 hyQ
    obtain rfl : w = z := hd.injOn (hQ hw) (hP.subset hz) hwz
    obtain ⟨x, hx, rfl⟩ := hL'.exists_leg w
      ⟨subset_closure hz, fun hi => disjoint_left.1 hPQ hi hw⟩ hy
    exact mem_support_of_isLegAt (hL.isLegAt x hx)
  · exact support_sdiff_subset ((hP.isCompact.image_of_continuousOn
      ((continuousOn_disc hd).mono hP.subset)).isClosed) ha.2 ⟨hy, hyP⟩

/-! ### Replacing a part with a value -/

section Invariant

variable [PivotalCategoryB C]

omit [T2Space S] in
variable (h) in
/-- A function of graphs that takes one value on a graph which is pictured in a piece of the disc
`h` and on the graph with one vertex there. -/
def IsPictureInvariant {M : Type*} (f : ColouredGraph C σ U → M) : Prop :=
  ∀ (Q : Set ℂ) (L : List (Leg C)) (c : 𝟙_ C ⟶ legsObj L) (Γ Γ' : ColouredGraph C σ U)
    (v : Fin Γ'.numVertices) (z : ℂ) (e : Γ'.ends v = L.map Leg.colour), IsPiece Q →
    IsPictured Γ.toGraphData h Q L c → Γ'.IsStar h Q v z (L.map Leg.point) →
    Γ'.vertexColour v ≫ castLine e = c → Γ.AgreeOutside Γ'.toGraphData (h '' Q) → f Γ = f Γ'

variable {M : Type*} {f : ColouredGraph C σ U → M}

/-- A graph with the same part in a piece as a graph with a value there has this value, and the part
can be replaced by one vertex. -/
theorem IsPictureInvariant.hasValue_and_eq (hd : IsEmbeddedDisc σ U h)
    (hf : IsPictureInvariant h f) (G : ColouredGraph C σ U) {Q : Set ℂ} {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h Q L c) :
    IsPiece Q → ∀ Γ : ColouredGraph C σ U, G.AgreeOutside Γ.toGraphData (h '' Q)ᶜ →
      Γ.support \ (h '' Q)ᶜ ⊆ G.support → HasValue Γ.toGraphData h Q L c ∧
        ∀ (Γ' : ColouredGraph C σ U) (v : Fin Γ'.numVertices) (z : ℂ)
          (e : Γ'.ends v = L.map Leg.colour), Γ'.IsStar h Q v z (L.map Leg.point) →
          Γ'.vertexColour v ≫ castLine e = c → Γ.AgreeOutside Γ'.toGraphData (h '' Q) →
            f Γ = f Γ' := by
  induction hv with
  | @empty Q hdis =>
    intro hQ Γ ho hsup
    have hdis' : Disjoint Γ.support (h '' Q) := disjoint_left.2 fun y hy hyQ =>
      disjoint_left.1 hdis (hsup ⟨hy, not_not.2 hyQ⟩) hyQ
    exact ⟨.empty hdis', fun Γ' v z e hs hc ha => hf Q [] _ Γ Γ' v z e hQ
      (isPictured_of_disjoint hQ ⟨z, hs.1⟩ hdis') hs hc ha⟩
  | @vertex Q L v m he hs =>
    intro hQ Γ ho hsup
    obtain ⟨v', he', hcol, hs'⟩ := exists_isStar_of_occurs ho hsup hQ disjoint_compl_right hs
    have hcol' : G.vertexColour v ≫ castLine he =
        Γ.vertexColour v' ≫ castLine (he'.symm.trans he) := by
      rw [← hcol, castLine, castLine, Category.assoc, eqToHom_trans]
    rw [hcol']
    have hv := HasValue.vertex v' m (he'.symm.trans he) hs'
    have H := hasLegs_of_hasValue Γ hd hv hQ
    exact ⟨hv, fun Γ' w z e hs₁ hc ha => hf Q L _ Γ Γ' w z e hQ (isPictured_of_isStar hQ _ hs'
      H.nodup (List.triplewise_map.2 (H.isCcw m hs'.1))) hs₁ hc ha⟩
  | @strand Q e p m q φ χ hm hp hq hj φmono φc φmaps χmono χc χmaps hon hsub hdis =>
    intro hQ Γ ho hsup
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hφ : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc (φ 0) (χ 1) := fun t ht =>
      ⟨φmono.monotoneOn h0 ht ht.1,
        ((φmono.monotoneOn ht h1 ht.2).trans_eq hj).trans (χmono.monotoneOn h0 h1 zero_le_one)⟩
    have hχ : ∀ t ∈ Icc (0 : ℝ) 1, χ t ∈ Icc (φ 0) (χ 1) := fun t ht =>
      ⟨(φmono.monotoneOn h0 h1 zero_le_one).trans (hj.trans_le (χmono.monotoneOn h0 ht ht.1)),
        χmono.monotoneOn ht h1 ht.2⟩
    obtain ⟨e', ψ, hcol, ψmono, ψc, ψmaps, ψeq⟩ := ho.1.1 e _ (φmaps h0) _ (χmaps h1)
      ((φmono h0 h1 one_pos).trans_eq hj |>.trans (χmono h0 h1 one_pos)) fun t ht => by
        refine not_not.2 ?_
        rcases le_total t (φ 1) with hle | hle
        · obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one φc
            (show t ∈ Icc (φ 0) (φ 1) from ⟨ht.1, hle⟩)
          rw [(hon s hs).1]
          exact mem_image_of_mem h
            (combination_mem hQ.convex (hQ.frontier_subset hp) (interior_subset hm) hs)
        · obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one χc
            (show t ∈ Icc (χ 0) (χ 1) from ⟨hj ▸ hle, ht.2⟩)
          rw [(hon s hs).2]
          exact mem_image_of_mem h
            (combination_mem hQ.convex (interior_subset hm) (hQ.frontier_subset hq) hs)
    have hon' : ∀ t ∈ Icc (0 : ℝ) 1, Γ.edge e' ((ψ ∘ φ) t) = h ((1 - t : ℝ) * p + (t : ℝ) * m) ∧
        Γ.edge e' ((ψ ∘ χ) t) = h ((1 - t : ℝ) * m + (t : ℝ) * q) := fun t ht =>
      ⟨(ψeq _ (hφ t ht)).trans (hon t ht).1, (ψeq _ (hχ t ht)).trans (hon t ht).2⟩
    have hsub' : Γ.support ∩ h '' Q ⊆ h '' (segment ℝ p m ∪ segment ℝ m q) := fun x hx =>
      hsub ⟨hsup ⟨hx.1, not_not.2 hx.2⟩, hx.2⟩
    have hdis' : Disjoint (range Γ.vertex) (h '' Q) := disjoint_left.2 fun x ⟨u, hu⟩ hxQ => by
      obtain ⟨w, hw, -⟩ := ho.2.2 u (hu ▸ not_not.2 hxQ)
      exact disjoint_left.1 hdis ⟨w, hw.trans hu⟩ hxQ
    rw [← hcol]
    have hv := HasValue.strand (G := Γ.toGraphData) e' p m q (ψ ∘ φ) (ψ ∘ χ) hm hp hq
      (congrArg ψ hj) (ψmono.comp φmono hφ) (ψc.comp φc hφ) (ψmaps.comp hφ) (ψmono.comp χmono hχ)
      (ψc.comp χc hχ) (ψmaps.comp hχ) hon' hsub' hdis'
    refine ⟨hv, fun Γ' v z e hs hc ha => hf Q _ _ Γ Γ' v z e hQ (isPictured_of_strand hQ e' p m q
      (ψ ∘ φ) (ψ ∘ χ) hm hp hq (fun hpq => ?_) (ψmono.comp φmono hφ) (ψc.comp φc hφ)
      (ψmaps.comp hφ) (ψmono.comp χmono hχ) (ψc.comp χc hχ) (ψmaps.comp hχ) hon' hsub' hdis')
      hs hc ha⟩
    simpa [hpq] using (hasLegs_of_hasValue Γ hd hv hQ).nodup
  | @rotate Q a L c _ ih =>
    intro hQ Γ ho hsup
    obtain ⟨h₁, h₂⟩ := ih hQ Γ ho hsup
    refine ⟨h₁.rotate, fun Γ' v z e hs hc ha => ?_⟩
    have H := hasLegs_of_hasValue Γ hd h₁ hQ
    obtain ⟨Γ₁, v₁, E, hR, ha₁, hs₁⟩ := exists_replacement Γ hd hQ H hs.1 c
    obtain ⟨e₁, hc₁⟩ := hR.colour_new
    refine (h₂ Γ₁ v₁ z e₁ hs₁ hc₁ ha₁).trans (hf Q _ _ Γ₁ Γ' v z e hQ ?_ hs hc
      (AgreeOutside.trans ⟨ha₁.2, ha₁.1⟩ ha))
    rw [← hc₁]
    exact isPictured_rotate hQ hd.injOn e₁ hs₁ H.nodup (List.triplewise_map.2 (H.isCcw z hs₁.1))
  | @cut Q n b V X W L₁ L₂ c₁ c₂ e₁ e₂ hn hX hVW hord hex hv₁ hv₂ ih₁ ih₂ =>
    intro hQ Γ ho hsup
    subst e₁ e₂
    have hQ₁ := hQ.inter_lowerSide n b
    have hQ₂ := hQ.inter_upperSide n b
    -- graphs with the same part in the piece have the same parts on the sides
    have side : ∀ T : Set ℂ, G.AgreeOutside Γ.toGraphData (h '' (Q ∩ T))ᶜ ∧
        Γ.support \ (h '' (Q ∩ T))ᶜ ⊆ G.support := fun T =>
      have hT : (h '' Q)ᶜ ⊆ (h '' (Q ∩ T))ᶜ := compl_subset_compl.2 (image_mono inter_subset_left)
      ⟨agreeOutside_mono hT ho, fun y hy => hsup ⟨hy.1, fun hyQ => hy.2 (hT hyQ)⟩⟩
    obtain ⟨w₁, g₁⟩ := ih₁ hQ₁ Γ (side _).1 (side _).2
    obtain ⟨w₂, g₂⟩ := ih₂ hQ₂ Γ (side _).1 (side _).2
    have hvQ := HasValue.cut n b rfl rfl hn hX hVW hord hex w₁ w₂
    refine ⟨hvQ, fun Γ' v z e hs hc ha => ?_⟩
    have H := hasLegs_of_hasValue Γ hd hvQ hQ
    have hval : legCalculus.glue V X W c₁ c₂ = glueLines (V.map Leg.colour) (X.map Leg.colour)
        (W.map Leg.colour) (c₁ ≫ castLine (by simp))
          (c₂ ≫ castLine (by simp [Function.comp_def])) ≫ castLine (by simp) := by
      show lineCalculus.cast _ (glueLines (V.map Leg.colour) (X.map Leg.colour)
        (W.map Leg.colour) (lineCalculus.cast _ c₁) (lineCalculus.cast _ c₂)) = _
      simp only [lineCalculus_cast]
      erw [lineCalculus_cast]
    have hside₁ : Disjoint (interior (Q ∩ lowerSide n b)) (Q ∩ upperSide n b) :=
      disjoint_left.2 fun z hz hz' => by
        have := interior_mono inter_subset_right hz
        rw [interior_lowerSide hn, mem_ofPred_eq] at this
        exact absurd this (not_lt.2 (show b ≤ (conj n * z).re from hz'.2))
    have hside₂ : Disjoint (interior (Q ∩ upperSide n b)) (Q ∩ lowerSide n b) :=
      disjoint_left.2 fun z hz hz' => by
        have := interior_mono inter_subset_right hz
        rw [interior_upperSide hn, mem_ofPred_eq] at this
        exact absurd this (not_lt.2 (show (conj n * z).re ≤ b from hz'.2))
    by_cases hi₁ : (interior (Q ∩ lowerSide n b)).Nonempty
    · by_cases hi₂ : (interior (Q ∩ upperSide n b)).Nonempty
      · obtain ⟨z₁, hz₁⟩ := hi₁
        obtain ⟨z₂, hz₂⟩ := hi₂
        -- one vertex in the lower side, then one in the upper side
        obtain ⟨Γ₁, v₁, E₁, hR₁, ha₁, hs₁⟩ := exists_replacement Γ hd hQ₁
          (hasLegs_of_hasValue Γ hd w₁ hQ₁) hz₁ c₁
        obtain ⟨e₁, hc₁⟩ := hR₁.colour_new
        have hw₁ := hasLegs_of_hasValue Γ₁ hd (HasValue.vertex v₁ z₁ e₁ hs₁) hQ₁
        obtain ⟨ho₁, hsup₁⟩ := agreeOutside_compl hd hQ₁ hQ₂.subset hside₁
          (hasLegs_of_hasValue Γ hd w₁ hQ₁) hw₁ ha₁
        obtain ⟨w₃, g₃⟩ := ih₂ hQ₂ Γ₁ (AgreeOutside.trans (side _).1 ho₁) fun y hy =>
          (side _).2 ⟨hsup₁ hy, hy.2⟩
        obtain ⟨Γ₂, v₂, E₂, hR₂, ha₂, hs₂⟩ := exists_replacement Γ₁ hd hQ₂
          (hasLegs_of_hasValue Γ₁ hd w₃ hQ₂) hz₂ c₂
        obtain ⟨e₂, hc₂⟩ := hR₂.colour_new
        obtain ⟨ho₂, hsup₂⟩ := agreeOutside_compl hd hQ₂ hQ₁.subset hside₂
          (hasLegs_of_hasValue Γ₁ hd w₃ hQ₂)
          (hasLegs_of_hasValue Γ₂ hd (HasValue.vertex v₂ z₂ e₂ hs₂) hQ₂) ha₂
        obtain ⟨v₃, e₃, hc₃, hs₃⟩ :=
          exists_isStar_of_occurs ho₂ hsup₂ hQ₁ disjoint_compl_right hs₁
        refine (g₁ Γ₁ v₁ z₁ e₁ hs₁ hc₁ ha₁).trans ((g₃ Γ₂ v₂ z₂ e₂ hs₂ hc₂ ha₂).trans
          (hf Q _ _ Γ₂ Γ' v z e hQ ?_ hs hc (AgreeOutside.trans
            (AgreeOutside.trans (agreeOutside_mono (image_mono inter_subset_left) ⟨ha₂.2, ha₂.1⟩)
              (agreeOutside_mono (image_mono inter_subset_left) ⟨ha₁.2, ha₁.1⟩)) ha)))
        have hl : ∃ p ∈ interior Q, (conj n * p).re = b := by
          have hcont : ContinuousOn (fun z : ℂ => (conj n * z).re) (interior Q) :=
            (Complex.continuous_re.comp (continuous_const.mul continuous_id)).continuousOn
          rw [interior_inter, interior_lowerSide hn] at hz₁
          rw [interior_inter, interior_upperSide hn] at hz₂
          exact hQ.convex.interior.isPreconnected.intermediate_value hz₁.1 hz₂.1 hcont
            ⟨hz₁.2.le, hz₂.2.le⟩
        have := isPictured_cut (D := Γ₂.toGraphData) hQ hd.injOn ⟨hn, hX, hVW, hord, hex⟩
          H.mem_frontier H.nodup hl (v₁ := v₃) (v₂ := v₂) (e₃.symm.trans (e₁.trans (by simp)))
          (e₂.trans (by simp [oppositeLine, Function.comp_def])) hs₃ hs₂
        convert this using 3
        · simp only [← hc₁, ← hc₃, castLine, Category.assoc, eqToHom_trans]
        · simp only [← hc₂, castLine, Category.assoc, eqToHom_trans]
      · -- the upper side has no interior
        have hsame : Q ∩ lowerSide n b = Q := inter_eq_left.2 fun y hy =>
          closure_minimal (fun w hw => not_lt.1 fun hlt =>
            hi₂ ⟨w, mem_interior_inter_upperSide hn hw hlt⟩) (isClosed_lowerSide n b)
              (hQ.convex.closure_interior_eq_closure_of_nonempty_interior ⟨z, hs.1⟩ ▸
                subset_closure hy)
        obtain ⟨hL, hc₂⟩ := Sigma.mk.inj_iff.1
          (eq_of_interior_eq_empty (not_nonempty_iff_eq_empty.1 hi₂) hv₂)
        obtain ⟨hX', rfl⟩ := List.append_eq_nil_iff.1 hL
        obtain rfl : X = [] := by simpa using hX'
        obtain rfl := eq_of_heq hc₂
        exact g₁ Γ' v z e (hsame.symm ▸ hs) ((hc.trans hval.symm).trans (glue_nil_unit c₁))
          (hsame.symm ▸ ha)
    · -- the lower side has no interior
      have hsame : Q ∩ upperSide n b = Q := inter_eq_left.2 fun y hy =>
        closure_minimal (fun w hw => not_lt.1 fun hlt =>
          hi₁ ⟨w, mem_interior_inter_lowerSide hn hw hlt⟩)
            (show IsClosed (upperSide n b) from
              upperSide_eq_lowerSide n b ▸ isClosed_lowerSide (-n) (-b))
            (hQ.convex.closure_interior_eq_closure_of_nonempty_interior ⟨z, hs.1⟩ ▸
              subset_closure hy)
      obtain ⟨hL, hc₁⟩ := Sigma.mk.inj_iff.1
        (eq_of_interior_eq_empty (not_nonempty_iff_eq_empty.1 hi₁) hv₁)
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hL
      obtain rfl := eq_of_heq hc₁
      exact g₂ Γ' v z e (hsame.symm ▸ hs) ((hc.trans hval.symm).trans
        (Turned.eq H.nodup.of_map (turned_glue_unit c₂)).symm) (hsame.symm ▸ ha)

/-- **A part with a value is replaced by one vertex**: a function that does not change when a
picture in a piece is replaced by one vertex takes one value on a graph with a value in the disc and
on the graph with one vertex of that colour there. -/
theorem IsPictureInvariant.eq_of_hasValue (hd : IsEmbeddedDisc σ U h)
    (hf : IsPictureInvariant h f) {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L}
    {Γ Γ' : ColouredGraph C σ U} (hv : HasValue Γ.toGraphData h unitSquare L c)
    {v : Fin Γ'.numVertices} {z : ℂ} (e : Γ'.ends v = L.map Leg.colour)
    (hs : Γ'.IsStar h unitSquare v z (L.map Leg.point)) (hc : Γ'.vertexColour v ≫ castLine e = c)
    (ha : Γ.AgreeOutside Γ'.toGraphData (h '' unitSquare)) : f Γ = f Γ' :=
  (hf.hasValue_and_eq hd Γ hv isPiece_unitSquare Γ (agreeOutside_self _ _) sdiff_subset).2
    Γ' v z e hs hc ha

end Invariant

end Links5.StringNet

end
