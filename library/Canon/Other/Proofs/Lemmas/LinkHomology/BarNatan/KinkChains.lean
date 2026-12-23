import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.EntryClasses
import Canon.Other.Proofs.Lemmas.LinkHomology.CurlPoints
import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.HeightSign

/-!
# The formal map of a first move on Khovanov chains

Where the `0`-smoothing cuts off the loop, the punctured torus less the saddle gives `ρ₁`: `x` on
the loop with the old labels, less `1` there with `x` multiplied into the arc. For the other curl
the disc gives `(-1)^n ρ₁`, `n` the number of negative crossings.
-/

noncomputable section

namespace Canon.LinkHomology.ReidemeisterOneData

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory KhovanovGenerator Sum
open UnorientedDiagram (IsSplitKink)
open UnorientedDiagram.IsSplitKink (curlLabel_eq_some restrictsTo_iff_labels)

variable {R : Type*} [CommRing R] {D D' : LinkDiagram} (M : ReidemeisterOneData D D')
  {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
  {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}

/-- Tubes along the old circles beside a piece on the loop, with handles or none. -/
theorem entryValue_tubes_beside {cut : Prop} (C : M.CurlCircles B B' cut) (hcut : cut)
    (H : Finset (MarkedPoint D'.toUnorientedDiagram)) (hH : ∀ q ∈ H, q = M.loopPoint)
    (x : D.Circle B → KhovanovLabel) (y : D'.Circle B' → KhovanovLabel)
    [Decidable ((∀ p, y (markedCircle (M.curlPoint p) B') = x (markedCircle p B)) ∧
      H.card + (if y (markedCircle M.loopPoint B') = .one then 1 else 0) = 1)] :
    entryValue (hD := hD) (hD' := hD')
        (pointSurface ℤ hD hD' B B' (fun p q => q = M.curlPoint p) H) x y =
      if (∀ p, y (markedCircle (M.curlPoint p) B') = x (markedCircle p B)) ∧
          H.card + (if y (markedCircle M.loopPoint B') = .one then 1 else 0) = 1 then
        2 ^ H.card else 0 := by
  classical
  choose pre hpre using fun c : D.Circle B =>
    markedCircle_surjective (D := D.toUnorientedDiagram) B c
  have hα : ∀ p, markedCircle (M.curlPoint (pre (markedCircle p B))) B' =
      markedCircle (M.curlPoint p) B' := fun p => (C.agree _ p).2 (hpre _)
  have hsep : ∀ c, markedCircle (M.curlPoint (pre c)) B' ≠ markedCircle M.loopPoint B' :=
    fun c => C.ne_loop hcut _
  rw [entryValue_pointSurface_of_injective (fun c => markedCircle (M.curlPoint (pre c)) B')
    (fun c c' e => (hpre c).symm.trans (((C.agree _ _).1 e).trans (hpre c'))) _ H
    (fun p q e => (hα p).trans (congrArg (fun r => markedCircle r B') e).symm)
    (fun c => ⟨pre c, _, rfl, hpre c⟩) (fun q hq c => hH q hq ▸ hsep c)]
  have hfil : (H.filter fun q => markedCircle q B' = markedCircle M.loopPoint B') = H :=
    Finset.filter_true_of_mem fun q hq => congrArg (fun r => markedCircle r B') (hH q hq)
  refine if_congr ⟨fun h => ⟨fun p => ?_, ?_⟩, fun h => ⟨fun c => ?_, fun n hn => ?_⟩⟩ rfl rfl
  · exact (congrArg y (hα p).symm).trans (h.1 _)
  · have := h.2 _ hsep
    rwa [hfil] at this
  · exact (h.1 _).trans (congrArg x (hpre c))
  · obtain ⟨q, rfl⟩ := markedCircle_surjective (D := D'.toUnorientedDiagram) B' n
    rcases C.cases q with ⟨p, hp⟩ | hq
    · exact absurd ((hα p).trans hp.symm) (hn _)
    · rw [hq, hfil]
      exact h.2

/-- Where one further circle is sent into the class `c₀`, a sum over a class has one more term
there. -/
theorem sum_merged {P Q : Type*} [Fintype Q] [DecidableEq P] [DecidableEq Q] {F : P → Q}
    (hF : Function.Injective F) {σ : Q} {c₀ : P} (hσ : ∀ c, F c ≠ σ)
    (hcases : ∀ d, d = σ ∨ ∃ c, F c = d) (w : Q → ℕ) (n : P) :
    ∑ d with Function.extend F id (fun _ => c₀) d = n, w d =
      w (F n) + if n = c₀ then w σ else 0 := by
  classical
  rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ (F n)),
    if_pos (show Function.extend F id (fun _ => c₀) (F n) = n from hF.extend_apply id _ n)]
  congr 1
  have hσ' : Function.extend F id (fun _ => c₀) σ = c₀ :=
    Function.extend_apply' _ _ _ fun ⟨c, hc⟩ => hσ c hc
  rw [Finset.sum_eq_single σ (fun d hd hne => ?_)
    fun h => absurd (Finset.mem_erase.2 ⟨(hσ n).symm, Finset.mem_univ _⟩) h, hσ']
  · exact if_congr eq_comm rfl rfl
  · rcases hcases d with rfl | ⟨c, rfl⟩
    · exact absurd rfl hne
    · rw [if_neg]
      exact fun e => (Finset.mem_erase.1 hd).1 (congrArg F ((hF.extend_apply id _ c).symm.trans e))

section Even

variable (hs : (M.s : ℕ) % 2 = 0)
include hs

variable {g g₂ : KhovanovGenerator D.toUnorientedDiagram}

/-- The saddle that splits the loop off the strand and the merge that joins it back have the same
coefficients. -/
theorem entryValue_split_merge (hX : g₂.state = g.state) {c₀ : D.Circle g.state}
    (hc₀ : ∀ p, (∀ B'' : Finset (Fin D'.numCrossings),
      markedCircle (.inl (D'.opposite (M.crossing, M.s))) B'' = markedCircle (M.curlPoint p) B'') →
        markedCircle p g.state = c₀) (ℓ : KhovanovLabel) :
    let g' := (M.isSplitKink hs).lift g₂ (some ℓ)
    let y := fun c => g'.label ((M.isSplitKink hs).mapCircle g.state g'.state c)
    entryValue (hD := hD) (hD' := hD') (pointSurface ℤ hD hD' g.state g'.state fun p q =>
        q = M.curlPoint p ∨ (q = M.loopPoint ∧ markedCircle (M.curlPoint p) g'.state =
          markedCircle (.inl (D'.opposite (M.crossing, M.s))) g'.state)) g.label g'.label =
      (if ∀ n, (if g.label n = .x then 1 else 0) + ((if y n = .one then 1 else 0) +
        if n = c₀ then (if ℓ = .one then 1 else 0) else 0) = 1 then 1 else 0) := by
  classical
  intro g' y
  set h := M.isSplitKink hs
  obtain ⟨hl, hr⟩ := h.lift_spec g₂ (some ℓ)
  obtain ⟨ha, hℓ⟩ := curlLabel_eq_some.1 hl
  have hB : ∀ c, c ∈ g.state ↔ M.old c ∈ g'.state := hX ▸ hr.1
  set F := h.mapCircle g.state g'.state with hF
  have hFi : Function.Injective F := h.mapCircle_injective hB
  have hφ : ∀ p, markedCircle (M.curlPoint p) g'.state = F (markedCircle p g.state) :=
    h.markedCircle_mapPoint hB
  have hσ : ∀ c, F c ≠ markedCircle M.loopPoint g'.state := h.mapCircle_ne_small hB ha
  have hcases : ∀ d, d = markedCircle M.loopPoint g'.state ∨ ∃ c, F c = d := fun d =>
    (h.mapCircle_cases hB d).imp And.right id
  set G : D'.Circle g'.state → D.Circle g.state := Function.extend F id fun _ => c₀
  obtain ⟨p₁, hp₁⟩ := M.exists_strand hs
  have hGσ : G (markedCircle M.loopPoint g'.state) = c₀ :=
    Function.extend_apply' _ _ _ fun ⟨c, hc⟩ => hσ c hc
  have hlab : IsClassLabelling (fun p q => q = M.curlPoint p ∨ (q = M.loopPoint ∧
      markedCircle (M.curlPoint p) g'.state =
        markedCircle (.inl (D'.opposite (M.crossing, M.s))) g'.state)) id G := by
    refine ⟨fun n => ⟨inl n, rfl⟩, ?_, fun {β} φ ψ hlink a b hab => ?_⟩
    · rintro p q (rfl | ⟨rfl, hp⟩)
      · rw [hφ]
        exact (hFi.extend_apply id _ _).symm
      · rw [hGσ, id, ← hc₀ p₁ hp₁]
        exact hFi ((hφ p).symm.trans (hp.trans ((hp₁ _).trans (hφ p₁))))
    · suffices key : ∀ a, Sum.elim φ ψ a = φ (Sum.elim id G a) by rw [key, key, hab]
      rintro (c | d)
      · rfl
      rcases hcases d with rfl | ⟨c, rfl⟩
      · show ψ _ = φ (G _)
        rw [hGσ, ← hc₀ p₁ hp₁]
        exact (hlink p₁ _ (.inr ⟨rfl, (hp₁ _).symm⟩)).symm
      · obtain ⟨p, rfl⟩ := markedCircle_surjective (D := D.toUnorientedDiagram) g.state c
        show ψ _ = φ (G _)
        rw [show G (F (markedCircle p g.state)) = markedCircle p g.state from
          hFi.extend_apply id _ _, ← hφ]
        exact (hlink p _ (.inl rfl)).symm
  rw [hlab.entryValue_eq]
  refine if_congr (forall_congr' fun n => ?_) rfl rfl
  have e : (∑ c with id c = n, if g.label c = .x then 1 else 0) =
      if g.label n = .x then 1 else 0 := sum_fibre_of_injective Function.injective_id n _
  rw [e, sum_merged hFi hσ hcases]
  simp only [y, ← hℓ]
  rfl

/-- The merge at the curl of the loop labelled `x`. -/
theorem edgeCoeff_merge (hX : g₂.state = g.state) {c₀ : D.Circle g.state}
    (hc₀ : ∀ p, (∀ B'' : Finset (Fin D'.numCrossings),
      markedCircle (.inl (D'.opposite (M.crossing, M.s))) B'' = markedCircle (M.curlPoint p) B'') →
        markedCircle p g.state = c₀) (hP' : D'.IsPlanar) :
    let u := (M.isSplitKink hs).lift g₂ none
    let z := fun c => u.label ((M.isSplitKink hs).mapCircle g.state u.state c)
    edgeCoeff (0 : ℤ) 0 M.crossing ((M.isSplitKink hs).lift g (some .x)) u =
      (if ∀ n, (if g.label n = .x then 1 else 0) + ((if z n = .one then 1 else 0) +
        if n = c₀ then 1 else 0) = 1 then 1 else 0) := by
  classical
  intro u z
  have hD₁ : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar :=
    (UnorientedVirtualTangleDiagram.isPlanar_toUnorientedDiagram
      (C := (VirtualTangleDiagram.ofLinkDiagram D').toUnorientedVirtualTangleDiagram)).1 hP'
  set h := M.isSplitKink hs
  obtain ⟨hl, hr⟩ := h.lift_spec g (some .x)
  obtain ⟨ha, hℓ⟩ := curlLabel_eq_some.1 hl
  obtain ⟨hlU, hrU⟩ := h.lift_spec g₂ none
  set A := h.lift g (some .x) with hA
  have haU : M.crossing ∈ u.state := (h.mem_state_lift_iff g₂ none).2 rfl
  have hBU : ∀ c, c ∈ g.state ↔ M.old c ∈ u.state := hX ▸ hrU.1
  have hU : u.state = insert M.crossing A.state := by
    ext c
    by_cases hc : c = M.crossing
    · subst hc; simp [haU]
    · obtain ⟨c, rfl⟩ := h.mem_range_iff.2 hc
      rw [Finset.mem_insert, or_iff_right hc]
      exact ((hr.1 c).symm.trans (hBU c)).symm
  rw [← entryValue_pointSurface_insert (hD' := hD₁) hP' A u ha hU]
  set F := h.mapCircle g.state A.state
  set F' := h.mapCircle g.state u.state
  have hFi : Function.Injective F := h.mapCircle_injective hr.1
  have hFi' : Function.Injective F' := h.mapCircle_injective hBU
  have hσ : ∀ c, F c ≠ markedCircle M.loopPoint A.state := h.mapCircle_ne_small hr.1 ha
  have hcases : ∀ d, d = markedCircle M.loopPoint A.state ∨ ∃ c, F c = d := fun d =>
    (h.mapCircle_cases hr.1 d).imp And.right id
  have hsurj' : Function.Surjective F' := fun d =>
    (h.mapCircle_cases hBU d).resolve_left fun hn => hn.1 haU
  set G : D'.Circle A.state → D.Circle g.state := Function.extend F id fun _ => c₀
  have : Nonempty (D.Circle g.state) := ⟨c₀⟩
  set G' : D'.Circle u.state → D.Circle g.state := Function.invFun F'
  have hG' : ∀ c, G' (F' c) = c := Function.leftInverse_invFun hFi'
  have hGσ : G (markedCircle M.loopPoint A.state) = c₀ :=
    Function.extend_apply' _ _ _ fun ⟨c, hc⟩ => hσ c hc
  have hG : ∀ c, G (F c) = c := hFi.extend_apply id _
  obtain ⟨p₁, hp₁⟩ := M.exists_strand hs
  have hσ' : markedCircle M.loopPoint u.state = F' c₀ := by
    rw [← hc₀ p₁ hp₁]
    refine Eq.trans ?_ ((hp₁ _).trans (h.markedCircle_mapPoint hBU p₁))
    exact h.loop_eq_arc haU
  have hpt : ∀ q, (∃ c, markedCircle q A.state = F c ∧ markedCircle q u.state = F' c) ∨
      (markedCircle q A.state = markedCircle M.loopPoint A.state ∧
        markedCircle q u.state = markedCircle M.loopPoint u.state) := fun q => by
    rcases h.point_cases q with ⟨p, hp⟩ | hq
    · exact .inl ⟨markedCircle p g.state, (hp _).trans (h.markedCircle_mapPoint hr.1 p),
        (hp _).trans (h.markedCircle_mapPoint hBU p)⟩
    · exact .inr ⟨hq _, hq _⟩
  have hlab : IsClassLabelling (B := A.state) (B' := u.state)
      (Eq : MarkedPoint D'.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
      G G' := by
    refine ⟨fun n => ⟨inl (F n), hG n⟩, ?_, fun {β} φ ψ hlink a b hab => ?_⟩
    · rintro q _ rfl
      rcases hpt q with ⟨c, h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, h₂, hG, hG']
      · rw [h₁, h₂, hGσ, hσ', hG']
    · have hF : ∀ c, φ (F c) = ψ (F' c) := fun c => by
        obtain ⟨p, rfl⟩ := markedCircle_surjective (D := D.toUnorientedDiagram) g.state c
        exact (congrArg φ (h.markedCircle_mapPoint hr.1 p)).symm.trans
          ((hlink _ _ rfl).trans (congrArg ψ (h.markedCircle_mapPoint hBU p)))
      suffices key : ∀ a, Sum.elim φ ψ a = ψ (F' (Sum.elim G G' a)) by rw [key, key, hab]
      rintro (d | d)
      · rcases hcases d with rfl | ⟨c, rfl⟩
        · show φ _ = ψ (F' (G _))
          rw [hGσ, hlink _ _ rfl, hσ']
        · show φ _ = ψ (F' (G _))
          rw [hG, hF]
      · obtain ⟨c, rfl⟩ := hsurj' d
        show ψ _ = ψ (F' (G' _))
        rw [hG']
  rw [hlab.entryValue_eq]
  refine if_congr (forall_congr' fun n => ?_) rfl rfl
  have hU' : (∑ c with G' c = n, if u.label c = .one then 1 else 0) =
      if z n = .one then 1 else 0 := by
    refine (Finset.sum_eq_single (F' n) (fun d hd hne => ?_)
      fun h' => (h' (by simp [hG'])).elim).trans rfl
    obtain ⟨c, rfl⟩ := hsurj' d
    exact absurd (congrArg F' ((hG' c).symm.trans (Finset.mem_filter.1 hd).2)) hne
  rw [hU', sum_merged hFi hσ hcases]
  have hlabA : ∀ c, g.label c = A.label (F c) := (h.restrictsTo_iff.1 hr).2
  rw [← hlabA, show A.label (markedCircle M.loopPoint A.state) = .x from hℓ, if_pos rfl]
  simp only [add_assoc, add_comm (ite (n = c₀) 1 0)]

/-- The curtains with the punctured torus, less the saddle, give `ρ₁`. -/
theorem entryChains_formalEntry_even :
    entryChains R (M.formalEntry ℤ hD hD') = (M.isSplitKink hs).section₁ (0 : R) 0 := by
  classical
  set h := M.isSplitKink hs
  refine chains_ext R fun g k => ?_
  obtain ⟨g₂, o, rfl⟩ := h.lift_cases k
  obtain ⟨ho, hr⟩ := h.lift_spec g₂ o
  obtain ⟨p₁, hp₁⟩ := M.exists_strand hs
  set c₀ : D.Circle g.state := markedCircle p₁ g.state
  obtain ⟨hn, hone, hx⟩ := h.coord_section₁ (hh := (0 : R)) (t := 0) (Pi.single g 1)
  have hc₀ : ∀ p, (∀ B'' : Finset (Fin D'.numCrossings),
      markedCircle (.inl (D'.opposite (M.crossing, M.s))) B'' = markedCircle (M.curlPoint p) B'') →
        markedCircle p g.state = c₀ := fun p hp => by
    refine (h.circlesAgree_mapPoint (B := g.state) (B' := g.state.image M.old)
      (fun c => (by simp [M.old_strictMono.injective.eq_iff])) p p₁).1 ?_
    exact (hp _).symm.trans (hp₁ _)
  have hst : (h.lift g₂ o).state = g.state.image M.old ↔ o ≠ none ∧ g₂.state = g.state := by
    refine ⟨fun e => ⟨fun h' => ?_, ?_⟩, fun e => ?_⟩
    · have := e ▸ (h.mem_state_lift_iff g₂ o).2 h'
      obtain ⟨d, -, hd⟩ := Finset.mem_image.1 this
      exact h.e_ne d hd
    · exact Finset.ext fun c => (hr.1 c).trans (by simp [e, h.e_injective.eq_iff])
    · ext c
      by_cases hc : c = M.crossing
      · subst hc
        simp [h.mem_state_lift_iff, e.1, h.e_ne]
      · obtain ⟨d, rfl⟩ := h.mem_range_iff.2 hc
        simp [← hr.1 d, e.2, h.e_injective.eq_iff]
  have hT : ∀ g₁, kinkTensor R M.old M.crossing M.s .x (Pi.single g₁ 1) =
      Pi.single (h.lift g₁ (some .x)) 1 := fun g₁ => funext fun k => by
    obtain ⟨g₀, o', rfl⟩ := h.lift_cases k
    rw [h.kinkTensor_apply]
    simp [Pi.single_apply, IsSplitKink.lift, and_comm]
    split_ifs <;> simp_all
  rw [entryChains_single]
  simp only [formalEntry, if_pos hs, hst]
  by_cases hne : o ≠ none ∧ g₂.state = g.state
  swap
  · rw [if_neg hne, entryValue_zero, mul_zero, Int.cast_zero, ite_self]
    symm
    rcases o with _ | (_ | _)
    · exact congrFun hn g₂
    · refine (congrFun hone g₂).trans (neg_eq_zero.2 ?_)
      rw [IsSplitKink.mergeX, LinearMap.comp_apply, LinearMap.comp_apply, h.coord_apply,
        hT g, bracketDifferential_single,
        h.differentialCoeff_curl
            (fun ha => Option.some_ne_none _ ((h.mem_state_lift_iff g (some .x)).1 ha))
          ((h.mem_state_lift_iff g₂ none).2 rfl), if_neg fun e => hne ⟨nofun, ?_⟩]
      ext c
      rw [(h.lift_spec g₂ none).2.1, e, Finset.mem_insert, or_iff_right (h.e_ne c),
        ← (h.lift_spec g (some .x)).2.1]
    · exact (congrFun hx g₂).trans (Pi.single_eq_of_ne (fun e => hne ⟨nofun, by rw [e]⟩) _)
  obtain ⟨hnone, hX⟩ := hne
  obtain ⟨ℓ, rfl⟩ := Option.ne_none_iff_exists'.1 hnone
  obtain ⟨ha, hℓ⟩ := curlLabel_eq_some.1 ho
  have hst' := hst.2 ⟨hnone, hX⟩
  have hcard : (h.lift g₂ (some ℓ)).state.card = g.state.card := by
    rw [hst', Finset.card_image_of_injective _ h.e_injective]
  have hdeg : g.homologicalDegree = (h.lift g₂ (some ℓ)).homologicalDegree := by
    show (g.state.card : ℤ) - D.numNegative = ((h.lift g₂ (some ℓ)).state.card : ℤ) - D'.numNegative
    rw [hcard, M.numSigns.2, if_pos hs, add_zero]
  rw [if_pos (And.intro hnone hX), if_pos hdeg, hcard, Even.neg_one_pow ⟨_, rfl⟩, one_mul,
      sub_eq_add_neg,
    ← neg_one_zsmul, entryValue_add, entryValue_smul,
    M.entryValue_tubes_beside (M.curlCircles (hX ▸ hr.1)) (by simp [ha, hs]) {_}
      (fun q hq => Finset.mem_singleton.1 hq),
    M.entryValue_split_merge hs hX hc₀ ℓ]
  have hℓ' : (h.lift g₂ (some ℓ)).label (markedCircle M.loopPoint (h.lift g₂ (some ℓ)).state) = ℓ :=
    hℓ
  have hagree : (∀ p, (h.lift g₂ (some ℓ)).label
      (markedCircle (M.curlPoint p) (h.lift g₂ (some ℓ)).state) =
        g.label (markedCircle p g.state)) ↔ g₂ = g := by
    constructor
    · intro H
      exact generator_ext hX fun p => (((restrictsTo_iff_labels hr.1).1 hr p).symm.trans (H p))
    · rintro rfl
      exact (restrictsTo_iff_labels hr.1).1 hr
  simp only [hagree, hℓ', Finset.card_singleton]
  have hlift : ∀ o' n, (h.lift g₂ o').label (h.mapCircle g.state (h.lift g₂ o').state n) =
      g₂.label (hX ▸ n) := fun o' n => by
    obtain ⟨B₂, l₂⟩ := g₂
    obtain rfl : B₂ = g.state := hX
    exact ((h.restrictsTo_iff.1 (h.lift_spec ⟨g.state, l₂⟩ o').2).2 n).symm
  rcases ℓ with _ | _
  · have hins : (h.lift g₂ none).state = insert M.crossing (h.lift g (some .x)).state := by
      ext c
      by_cases hc : c = M.crossing
      · subst hc
        simp [(h.mem_state_lift_iff g₂ none).2 rfl]
      · obtain ⟨d, rfl⟩ := h.mem_range_iff.2 hc
        simp [hc, ← (h.lift_spec g₂ none).2.1 d, ← (h.lift_spec g (some .x)).2.1 d, hX]
    have hR : h.section₁ (0 : R) 0 (Pi.single g 1) (h.lift g₂ (some .one)) =
        -edgeCoeff (0 : R) 0 M.crossing (h.lift g (some .x)) (h.lift g₂ none) := by
      refine (congrFun hone g₂).trans (congrArg Neg.neg ?_)
      rw [IsSplitKink.mergeX, LinearMap.comp_apply, LinearMap.comp_apply, h.coord_apply, hT g,
        bracketDifferential_single,
        h.differentialCoeff_curl
          (fun ha => Option.some_ne_none _ ((h.mem_state_lift_iff g (some .x)).1 ha))
          ((h.mem_state_lift_iff g₂ none).2 rfl), if_pos hins]
    rw [hR, ← cast_edgeCoeff, M.edgeCoeff_merge hs hX hc₀ (isPlanar_of_ofLinkDiagram hD'),
      if_neg (by simp : ¬(g₂ = g ∧ 1 + (if KhovanovLabel.one = .one then 1 else 0) = 1)), zero_add,
      neg_one_mul, Int.cast_neg]
    refine congrArg (fun z : ℤ => -(z : R)) (if_congr (forall_congr' fun n => ?_) rfl rfl)
    simp [hlift]
  · rw [show h.section₁ (0 : R) 0 (Pi.single g 1) (h.lift g₂ (some .x)) = _ from congrFun hx g₂,
      Pi.single_apply]
    have hiff : (∀ n, (if g.label n = .x then 1 else 0) +
        ((if (h.lift g₂ (some .x)).label (h.mapCircle g.state (h.lift g₂ (some .x)).state n) =
          .one then 1 else 0) +
          if n = c₀ then (if KhovanovLabel.x = .one then 1 else 0) else 0) = 1) ↔ g₂ = g := by
      obtain ⟨B₂, l₂⟩ := g₂
      obtain rfl : B₂ = g.state := hX
      have hp : ∀ a b : KhovanovLabel,
          (if a = .x then 1 else 0) + (if b = .one then 1 else 0) = 1 ↔ b = a := fun a b => by
        cases a <;> cases b <;> simp
      simp only [hlift, show KhovanovLabel.x ≠ .one by decide, if_false, ite_self, add_zero, hp]
      exact ⟨fun H => generator_ext rfl fun p => H _, fun e n => by cases g; cases e; rfl⟩
    simp only [hiff]
    split_ifs <;> simp_all

end Even

/-- The disc on the loop gives `ρ₁` of the other curl, up to sign. -/
theorem entryChains_formalEntry_odd (hs : (M.s : ℕ) % 2 = 1) :
    entryChains R (M.formalEntry ℤ hD hD') =
      (-1 : R) ^ D.numNegative • (M.unitOnLoop R ∘ₗ heightSign R D) := by
  classical
  refine chains_ext R fun g g' => ?_
  set B₁ := g.state.image M.old
  have ha₁ : M.crossing ∉ B₁ := fun h => by
    obtain ⟨d, -, hd⟩ := Finset.mem_image.1 h
    exact (M.old_lt_crossing d).ne hd
  have hold : ∀ c, c ∈ g.state ↔ M.old c ∈ B₁ := fun c => by
    simp [B₁, M.old_strictMono.injective.eq_iff]
  have C₁ := M.curlCircles hold
  obtain ⟨z, hz, hzl, hT⟩ := exists_transferChains_single (R := R) (e := M.old) (S := ∅)
    (E := ∅) (S' := {M.crossing}) (F := ∅) (φ := M.curlPoint) g (Finset.inter_empty _)
    (B' := B₁) (Finset.inter_singleton_of_notMem ha₁)
    (by rw [Finset.sdiff_empty, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem ha₁])
    (fun p q => (C₁.agree p q).1) fun q => (C₁.cases q).elim id fun hq => by
      obtain ⟨p, hp⟩ := C₁.eq_loop (by simp [ha₁, hs])
      exact ⟨p, hq.trans hp.symm⟩
  have hsign : heightSign R D (Pi.single g 1) =
      (-1 : R) ^ (g.state.card + D.numNegative) • Pi.single g 1 := by
    funext k
    by_cases hk : k = g
    · subst hk; simp [heightSign_apply]
    · simp [heightSign_apply, hk]
  have hneg : (-1 : R) ^ D.numNegative * (-1) ^ (g.state.card + D.numNegative) =
      (-1) ^ g.state.card := by
    rw [← pow_add]
    exact neg_one_pow_congr (by simp [parity_simps]; tauto)
  rw [entryChains_single, LinearMap.smul_apply, LinearMap.comp_apply, hsign, map_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, hneg, unitOnLoop,
    LinearMap.comp_apply, hT, adjoinCircle, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, Matrix.of_apply, hz]
  have hin₁ : B₁ ∩ {M.crossing} = ∅ := Finset.inter_singleton_of_notMem ha₁
  have hstate : g'.state ∩ {M.crossing} = {M.crossing} ∧
      g'.state \ {M.crossing} = B₁ \ {M.crossing} ↔ g'.state = insert M.crossing B₁ := by
    refine ⟨fun h => eq_of_inter_sdiff h.1 h.2 ?_ ?_, fun h => ?_⟩ <;>
      simp [*, Finset.insert_sdiff_of_mem]
  simp only [formalEntry, if_neg (show ¬(M.s : ℕ) % 2 = 0 by omega)]
  by_cases hg' : g'.state = insert M.crossing B₁
  swap
  · rw [if_neg hg', entryValue_zero, mul_zero, Int.cast_zero, ite_self,
      if_neg fun h => hg' (hstate.1 ⟨h.2.1, h.2.2.1⟩), mul_zero]
  have hcard : g'.state.card = g.state.card + 1 := by
    rw [hg', Finset.card_insert_of_notMem ha₁,
      Finset.card_image_of_injective _ M.old_strictMono.injective]
  have hdeg : g.homologicalDegree = g'.homologicalDegree := by
    show (g.state.card : ℤ) - D.numNegative = (g'.state.card : ℤ) - D'.numNegative
    rw [hcard, M.numSigns.2, if_neg (by omega)]
    push_cast
    ring
  have C := M.curlCircles (B' := g'.state) fun c => (hold c).trans
    (by simp [hg', (M.old_lt_crossing c).ne])
  have hcut : M.crossing ∈ g'.state ↔ (M.s : ℕ) % 2 = 1 := by simp [hg', hs]
  rw [if_pos hg', if_pos hdeg, hcard, Nat.choose_succ_succ', Nat.choose_one_right, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one,
    M.entryValue_tubes_beside C hcut ∅ (fun q hq => absurd hq (Finset.notMem_empty q))]
  refine congrArg₂ (· * ·) (neg_one_pow_congr (by simp [parity_simps]; tauto)) ?_
  rw [apply_ite (Int.cast : ℤ → R), Finset.card_empty, pow_zero, Int.cast_one, Int.cast_zero]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hl, hone⟩
    refine ⟨hin₁, (hstate.2 hg').1, (hstate.2 hg').2, ?_, fun q hq => ?_⟩
    · by_contra hn
      simp [hn] at hone
    · rcases M.point_cases q with ⟨p, hp⟩ | hq'
      · rw [hp, hp, hzl, hl]
      · exact absurd (hq' _) hq
  · rintro ⟨-, -, -, hone, hl⟩
    refine ⟨fun p => (hl _ (C.ne_loop hcut p)).trans ?_, by simp [hone]⟩
    rw [hzl]

/-- The entries of the formal map of a first move carry a chain to `ρ₁` of it, up to one sign for
the diagram. -/
theorem entryChains_formalEntry {v : KhovanovGenerator D.toUnorientedDiagram → R}
    {w : KhovanovGenerator D'.toUnorientedDiagram → R} (h : M.Corresponds R v w) :
    entryChains R (M.formalEntry ℤ hD hD') v =
      (if (M.s : ℕ) % 2 = 0 then (1 : R) else (-1) ^ D.numNegative) • w := by
  rcases Nat.mod_two_eq_zero_or_one (M.s : ℕ) with hs | hs
  · rw [if_pos hs, one_smul, M.entryChains_formalEntry_even hs, (M.corresponds_iff hs v w).1 h]
  · rw [Corresponds, if_neg (by omega)] at h
    rw [if_neg (by omega), M.entryChains_formalEntry_odd hs, h]
    rfl

end Canon.LinkHomology.ReidemeisterOneData

end
