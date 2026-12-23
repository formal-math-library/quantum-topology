import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Levels

/-!
# The index of the body after slides

Outside the boxes of the slides the crossings of the squares are those from before. An arc of the
screen has one end outside the boxes at most, and then a suture beyond it that the body does not
see; its ends in the boxes count where the box faces the body. So the index of the body is at most
the collar index from before and the number of rays that face the body, and where it is as large,
all boxes face the body and cross one suture each, and an arc without an end outside the boxes has
no suture beyond it outside them.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.bodyIndex_le`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} [T2Space N] [IsManifold (𝓡 3) ∞ N]
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ}

namespace Frame.Slides.IsSlid

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The strips lie in squares, so the far sides do. -/
theorem farSide_subset_squares (h : S.IsSlid F₂ G σ ψ φ') {b : S.Index} {m : ℝ}
    (hm : m ∈ S.slopes b) : S.farSide F₂ φ' b m ⊆ ⋃₀ F₂.squares := by
  obtain ⟨W, -, hW, -, -, y, hy, j, -, hj⟩ := h.exists_preconnected_beyond hm
  exact fun z hz => mem_sUnion.2
    ⟨_, ⟨h.disc_mem_discs hm, j, y, (hW hy).1, hj⟩, h.farSide_subset hm hz⟩

/-- Outside the boxes the squares cross no sutures but those from before. -/
theorem ncard_squares_sutures_diff_boxes_le (h : S.IsSlid F₂ G σ ψ φ') :
    ((⋃₀ F₂.squares ∩ P.sutures) \ S.boxes).ncard ≤ F.collarIndex := by
  rw [F.collarIndex_eq_ncard]
  refine ncard_le_ncard (fun x hx => ⟨?_, hx.1.2⟩) (F.finite_discSet_inter_sutures.subset
    fun x ⟨⟨D, hD, hxD⟩, hxs⟩ => ⟨F.subset_discSet hD.1 hxD, hxs⟩)
  obtain ⟨⟨⟨D, ⟨hD, k, y, hyD, hy⟩, hxD⟩, -⟩, hxB⟩ := hx
  have hfix : G.symm x = x := G.injective ((G.apply_symm_apply x).trans
    (h.fix_outside x fun b hb => hxB (mem_iUnion.2 ⟨b, hb⟩)).symm)
  have hDs := F₂.subset_discSet hD
  have himage : G.symm '' D ⊆ discSet P F.core F.disc := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := h.discSet_eq.le (hDs hz)
    simpa using hw
  have hxd : x ∈ discSet P F.core F.disc := himage ⟨x, hxD, hfix⟩
  exact mem_sUnion.2 ⟨_, ⟨mem_image_of_mem _ hxd, σ k, G.symm y,
    ((F₂.isPreconnected_of_mem_discs hD).image _ G.symm.continuous.continuousOn
      ).subset_connectedComponentIn ⟨x, hxD, hfix⟩ himage ⟨y, hyD, rfl⟩,
    (h.core_eq k y).symm.trans hy⟩, mem_connectedComponentIn hxd⟩

/-- **The index of the body.** It is at most the collar index from before and the rays that face
the body, and where it is that large the collar index is no more than it and no arc without an end
outside the boxes has a suture outside them on its far side. -/
theorem bodyIndex_le (h : S.IsSlid F₂ G σ ψ φ') [DecidablePred fun b => S.FacesBody b]
    (hcollar : F₂.collarIndex = F.collarIndex + ∑ b, (S.cuts b).card * (S.slopes b).card)
    (hsut : F₂.body (S.screen F₂ φ') ∩ P.sutures ⊆ (⋃₀ F₂.squares ∩ P.sutures) \ S.boxes)
    (hbody : ∀ (b : S.Index), ∀ m ∈ S.slopes b,
      Disjoint (F₂.body (S.screen F₂ φ')) (S.farSide F₂ φ' b m))
    (hsides : ∀ (b b' : S.Index), ∀ m ∈ S.slopes b, ∀ m' ∈ S.slopes b',
      S.screenArc F₂ φ' b m ≠ S.screenArc F₂ φ' b' m' →
      Disjoint (S.farSide F₂ φ' b m) (S.farSide F₂ φ' b' m'))
    (hends : ∀ (b : S.Index), ∀ m ∈ S.slopes b,
      ((S.screenArc F₂ φ' b m ∩ P.edge) \ S.boxes).Subsingleton)
    (hinbox : ∀ x ∈ S.screen F₂ φ' ∩ P.edge ∩ S.boxes, ∃ (b : S.Index) (m t : ℝ),
      m ∈ S.slopes b ∧ (slidRay (S.shift b) m (t, 0)).1.re = S.reach b ∧
      x = S.point b m (t, 0) ∧
      ((∃ᶠ z in 𝓝 x, z ∈ F₂.body (S.screen F₂ φ') ∧ 0 < P.sign x * (φ' z).im) →
        S.FacesBody b))
    (hfar : ∀ (b : S.Index), ∀ m ∈ S.slopes b,
      ((S.screenArc F₂ φ' b m ∩ P.edge) \ S.boxes).Nonempty →
        ((S.farSide F₂ φ' b m ∩ P.sutures) \ S.boxes).Nonempty)
    {m₀ : S.Index → ℝ} (hm₀ : ∀ b, m₀ b ∈ S.slopes b) (hcuts : ∀ b, (S.cuts b).Nonempty)
    (hbase : ∀ b, (S.cuts b).card ≤
        ((S.farSide F₂ φ' b (m₀ b) ∩ P.sutures) \ S.boxes).ncard ∧
      ∀ q ∈ (S.screenArc F₂ φ' b (m₀ b) ∩ P.edge) \ S.boxes,
        (∃ᶠ z in 𝓝 q, z ∈ F₂.body (S.screen F₂ φ') ∧ 0 < P.sign q * (φ' z).im) →
          S.FacesBody b) :
    F₂.bodyIndex φ' (S.screen F₂ φ') ≤
      F.collarIndex + ∑ b : {b // S.FacesBody b}, (S.slopes b.1).card ∧
    (F₂.bodyIndex φ' (S.screen F₂ φ') =
      F.collarIndex + ∑ b : {b // S.FacesBody b}, (S.slopes b.1).card →
      F₂.collarIndex ≤ F₂.bodyIndex φ' (S.screen F₂ φ') ∧
      ∀ (b : S.Index), ∀ m ∈ S.slopes b, S.screenArc F₂ φ' b m ∩ P.edge ⊆ S.boxes →
        S.farSide F₂ φ' b m ∩ P.sutures ⊆ S.boxes) := by
  classical
  set T := S.screen F₂ φ'
  set E := {r ∈ T ∩ P.edge | ∃ᶠ z in 𝓝 r, z ∈ F₂.body T ∧ 0 < P.sign r * (φ' z).im}
  set Q := (⋃₀ F₂.squares ∩ P.sutures) \ S.boxes
  set far : S.Index × ℝ → Set N := fun p => (S.farSide F₂ φ' p.1 p.2 ∩ P.sutures) \ S.boxes
  set arc : S.Index × ℝ → Set N := fun p => S.screenArc F₂ φ' p.1 p.2
  set pairs : Finset (S.Index × ℝ) :=
    Finset.univ.biUnion fun b => (S.slopes b).image fun m => (b, m)
  have hpairs : ∀ p, p ∈ pairs ↔ p.2 ∈ S.slopes p.1 := fun ⟨b, m⟩ => by simp [pairs]
  set arcs := pairs.image arc
  set out : Set N → Set N := fun a => {x ∈ E | x ∈ a ∧ x ∉ S.boxes}
  have hQ : Q.Finite := F₂.finite_discSet_inter_sutures.subset
    fun x ⟨⟨⟨D, hD, hxD⟩, hxs⟩, _⟩ => ⟨F₂.subset_discSet hD.1 hxD, hxs⟩
  have hout : ∀ a ∈ arcs, (out a).Subsingleton := fun a ha => by
    obtain ⟨⟨b, m⟩, hp, rfl⟩ := Finset.mem_image.1 ha
    exact (hends b m ((hpairs _).1 hp)).anti fun x hx => ⟨⟨hx.2.1, hx.1.1.2⟩, hx.2.2⟩
  -- the ends in the boxes
  have hin : (E ∩ S.boxes).Finite ∧
      (E ∩ S.boxes).ncard ≤ ∑ b : {b // S.FacesBody b}, (S.slopes b.1).card := by
    set ι := Σ b : {b // S.FacesBody b}, {m // m ∈ S.slopes b.1}
    have hchoose : ∀ x : ↥(E ∩ S.boxes), ∃ i : ι, ∃ t : ℝ,
        (slidRay (S.shift i.1.1) i.2.1 (t, 0)).1.re = S.reach i.1.1 ∧
          (x : N) = S.point i.1.1 i.2.1 (t, 0) := fun ⟨x, hxE, hxB⟩ => by
      obtain ⟨b, m, t, hm, hre, hx, hfaces⟩ := hinbox x ⟨hxE.1, hxB⟩
      exact ⟨⟨⟨b, hfaces hxE.2⟩, ⟨m, hm⟩⟩, t, hre, hx⟩
    choose i t hre hpt using hchoose
    have hi : Injective i := fun x y hxy => by
      refine Subtype.ext ?_
      have h1 := hre x
      have h2 := hre y
      rw [hxy] at h1
      rw [hpt x, hpt y, hxy]
      rcases lt_trichotomy (t x) (t y) with hlt | heq | hgt
      · exact absurd (h2.trans h1.symm)
          ((S.isSlideChart _).re_slidRay_lt (i y).2.2 hlt).ne
      · rw [heq]
      · exact absurd (h1.trans h2.symm)
          ((S.isSlideChart _).re_slidRay_lt (i y).2.2 hgt).ne
    have := Finite.of_injective i hi
    refine ⟨toFinite _, ?_⟩
    calc (E ∩ S.boxes).ncard = Nat.card ↥(E ∩ S.boxes) := rfl
      _ ≤ Nat.card ι := Nat.card_le_card_of_injective i hi
      _ = _ := by simp [ι, Nat.card_eq_fintype_card]
  -- one suture beyond each end outside, for any choice of a pair at each arc
  have main : ∀ r : Set N → S.Index × ℝ, (∀ a ∈ arcs, r a ∈ pairs ∧ arc (r a) = a) →
      F₂.bodyIndex φ' T + ∑ a ∈ arcs, ((far (r a)).ncard - (out a).ncard) ≤
        F.collarIndex + ∑ b : {b // S.FacesBody b}, (S.slopes b.1).card := fun r hr => by
    have hfarQ : ∀ a ∈ arcs, far (r a) ⊆ Q := fun a ha x hx =>
      ⟨⟨h.farSide_subset_squares ((hpairs _).1 (hr a ha).1) hx.1.1, hx.1.2⟩, hx.2⟩
    have hle : ∀ a ∈ arcs, (out a).ncard ≤ (far (r a)).ncard := fun a ha => by
      obtain ⟨hp, hpa⟩ := hr a ha
      rcases (out a).eq_empty_or_nonempty with he | ⟨x, hx⟩
      · simp [he]
      refine ((ncard_le_one (hout a ha).finite).2 fun _ hy _ hz => hout a ha hy hz).trans
        ((ncard_pos (hQ.subset (hfarQ a ha))).2 ?_)
      exact hfar _ _ ((hpairs _).1 hp)
        ⟨x, ⟨show x ∈ arc (r a) from hpa.symm ▸ hx.2.1, hx.1.1.2⟩, hx.2.2⟩
    -- the sutures of the body and those beyond the arcs are different
    have hsum : (F₂.body T ∩ P.sutures).ncard + ∑ a ∈ arcs, (far (r a)).ncard ≤ Q.ncard := by
      have hfin : (F₂.body T ∩ P.sutures).Finite := hQ.subset hsut
      have hd : (arcs : Set (Set N)).PairwiseDisjoint fun a => far (r a) := by
        intro a ha a' ha' hne
        obtain ⟨hp, hpa⟩ := hr a ha
        obtain ⟨hp', hpa'⟩ := hr a' ha'
        exact (hsides _ _ _ ((hpairs _).1 hp) _ ((hpairs _).1 hp')
          (show arc (r a) ≠ arc (r a') by rw [hpa, hpa']; exact hne)).mono
            (fun x hx => hx.1.1) fun x hx => hx.1.1
      have hun : (⋃ a ∈ arcs, far (r a)).ncard = ∑ a ∈ arcs, (far (r a)).ncard := by
        rw [← finsum_mem_coe_finset]
        exact Finite.ncard_biUnion arcs.finite_toSet (fun a ha => hQ.subset (hfarQ a ha)) hd
      have hunQ : (⋃ a ∈ arcs, far (r a)) ⊆ Q := iUnion₂_subset hfarQ
      rw [← hun, ← ncard_union_eq ?_ hfin (hQ.subset hunQ)]
      · exact ncard_le_ncard (union_subset hsut hunQ) hQ
      · refine disjoint_left.2 fun x hx hx' => ?_
        obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx'
        exact disjoint_left.1 (hbody _ _ ((hpairs _).1 (hr a ha).1)) hx.1 hxa.1.1
    have hE : E.ncard ≤ (E ∩ S.boxes).ncard + ∑ a ∈ arcs, (out a).ncard := by
      have hsub : E ⊆ (E ∩ S.boxes) ∪ ⋃ a ∈ arcs, out a := fun x hx => by
        by_cases hxB : x ∈ S.boxes
        · exact .inl ⟨hx, hxB⟩
        obtain ⟨b, hxb⟩ := mem_iUnion.1 hx.1.1
        obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 hxb
        exact .inr (mem_iUnion₂.2 ⟨arc (b, m),
          Finset.mem_image_of_mem arc ((hpairs (b, m)).2 hm), hx, hxm, hxB⟩)
      exact (ncard_le_ncard hsub (hin.1.union (arcs.finite_toSet.biUnion
        fun a ha => (hout a ha).finite))).trans ((ncard_union_le _ _).trans
          (Nat.add_le_add_left (Finset.set_ncard_biUnion_le _ _) _))
    have hQle : Q.ncard ≤ F.collarIndex := h.ncard_squares_sutures_diff_boxes_le
    have hdiff : ∑ a ∈ arcs, ((far (r a)).ncard - (out a).ncard) + ∑ a ∈ arcs, (out a).ncard =
        ∑ a ∈ arcs, (far (r a)).ncard := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hle a ha)
    have hidx : F₂.bodyIndex φ' T = (F₂.body T ∩ P.sutures).ncard + E.ncard := rfl
    have := hin.2
    omega
  rcases isEmpty_or_nonempty S.Index with hI | hI
  · have hE₀ : E = ∅ := eq_empty_of_forall_notMem fun x hx =>
      hI.false (mem_iUnion.1 hx.1.1).choose
    have hidx : F₂.bodyIndex φ' T = (F₂.body T ∩ P.sutures).ncard := by
      rw [show F₂.bodyIndex φ' T = (F₂.body T ∩ P.sutures).ncard + E.ncard from rfl, hE₀,
        ncard_empty, add_zero]
    have hle := (ncard_le_ncard hsut hQ).trans h.ncard_squares_sutures_diff_boxes_le
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hidx, hcollar] at hle ⊢
    exact ⟨hle, fun heq => ⟨heq.ge, fun b => isEmptyElim b⟩⟩
  have hrep : ∀ a ∈ arcs, ∃ p ∈ pairs, arc p = a := fun a ha => Finset.mem_image.1 ha
  choose! r₀ hr₀ using hrep
  refine ⟨(Nat.le_add_right _ _).trans (main r₀ hr₀), fun heq => ?_⟩
  -- where nothing is lost, beyond each arc there are no more sutures than ends outside
  have hlost : ∀ p ∈ pairs, (far p).ncard ≤ (out (arc p)).ncard := fun p hp => by
    have ha : arc p ∈ arcs := Finset.mem_image_of_mem arc hp
    have hr : ∀ a ∈ arcs, update r₀ (arc p) p a ∈ pairs ∧ arc (update r₀ (arc p) p a) = a :=
      fun a ha' => by
      by_cases h' : a = arc p
      · subst h'
        rw [update_self]
        exact ⟨hp, rfl⟩
      · rw [update_of_ne h']
        exact hr₀ a ha'
    have hmain := main _ hr
    have hzero := Finset.single_le_sum (f := fun a =>
      (far (update r₀ (arc p) p a)).ncard - (out a).ncard) (fun a _ => Nat.zero_le _) ha
    simp only [update_self] at hzero
    omega
  -- so each box faces the body and crosses one suture
  have hall : ∀ b, S.FacesBody b ∧ (S.cuts b).card = 1 := fun b => by
    have hb : (b, m₀ b) ∈ pairs := (hpairs _).2 (hm₀ b)
    have ha : arc (b, m₀ b) ∈ arcs := Finset.mem_image_of_mem arc hb
    obtain ⟨hle, hfaces⟩ := hbase b
    have hone := (ncard_le_one (hout _ ha).finite).2 fun _ hy _ hz => hout _ ha hy hz
    have hpos := Finset.card_pos.2 (hcuts b)
    have hle' : (S.cuts b).card ≤ (far (b, m₀ b)).ncard := hle
    have hb' := hlost _ hb
    obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero
      (show (out (arc (b, m₀ b))).ncard ≠ 0 by omega)
    exact ⟨hfaces x ⟨⟨hx.2.1, hx.1.1.2⟩, hx.2.2⟩ hx.1.2, by omega⟩
  have hsumeq : ∑ b : {b // S.FacesBody b}, (S.slopes b.1).card =
      ∑ b, (S.cuts b).card * (S.slopes b).card := by
    rw [← Finset.sum_subtype Finset.univ (fun x => by simp [(hall x).1])
      (fun b => (S.slopes b).card)]
    exact Finset.sum_congr rfl fun b _ => by rw [(hall b).2, one_mul]
  refine ⟨by omega, fun b m hm hbox x hx => by_contra fun hxB => ?_⟩
  have hempty : out (arc (b, m)) = ∅ :=
    eq_empty_of_forall_notMem fun y hy => hy.2.2 (hbox ⟨hy.2.1, hy.1.1.2⟩)
  have hzero := hlost _ ((hpairs (b, m)).2 hm)
  rw [hempty, ncard_empty, Nat.le_zero, ncard_eq_zero (hQ.subset fun y hy =>
    ⟨⟨h.farSide_subset_squares hm hy.1.1, hy.1.2⟩, hy.2⟩)] at hzero
  exact eq_empty_iff_forall_notMem.1 hzero x ⟨hx, hxB⟩

end Frame.Slides.IsSlid

end Canon.Sutured

end
