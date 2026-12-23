/-
The sign of a homeomorphism and of the map of mirror groups that it follows.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.PullbackSums
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.Colours

/-!
# The sign through a followed map

Cocycles of a component of the sides pulled back along images of its loops have, along closed
walks, the sums of the corresponding transports, as the boundary is injective.  So the sign of the
homeomorphism on transports and the sign of the map on pullbacks are one.

## Main results

* `LowDimensionalTopology.FollowsMap.mirrorHasSign_of_hasSign`,
  `LowDimensionalTopology.FollowsMap.hasSign_of_mirrorHasSign`.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.Refuter
open Manifold3 (tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology

variable {x y : PieceInput} {hx : IsPiece x} {hy : IsPiece y} {a b : ℕ}
  {P Q : List (List ℕ)} {hP : treeTest x.1 a P = true} {hQ : treeTest y.1 b Q = true}
  {Ψ : listedGroup (mirrorPresentation x.1 P (sideList x.1)) →*
    listedGroup (mirrorPresentation y.1 Q (sideList y.1))} {h : x.space ≃ₜ y.space}

/-- Representatives of the path components correspond under a homeomorphism. -/
theorem exists_equiv_of_joined {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X ≃ₜ Y) {ι ι' : Type*} {r : ι → X} {r' : ι' → Y} (hr : ∀ p, ∃! j, Joined (r j) p)
    (hr' : ∀ p, ∃! j, Joined (r' j) p) :
    ∃ σ : ι ≃ ι', ∀ j, Joined (g (r j)) (r' (σ j)) := by
  choose σ hσ hσu using fun j => hr' (g (r j))
  refine ⟨Equiv.ofBijective σ ⟨fun i j hij => ?_, fun n => ?_⟩, fun j => (hσ j).symm⟩
  · refine (hr (r j)).unique ?_ (Joined.refl _)
    have := ((hσ i).symm.trans (hij ▸ hσ j)).map g.symm.continuous
    simpa using this
  · obtain ⟨j, hj, -⟩ := hr (g.symm (r' n))
    refine ⟨j, (hσu j n ?_).symm⟩
    simpa using hj.symm.map g.continuous

/-- The sums of a closed boundary walk conjugated along the boundary. -/
theorem IsPiece.walkSum_eq_of_conj (hy : IsPiece y) (hQ : treeTest y.1 b Q = true)
    {c : ℕ → ℕ → ℤ} (hc : IsMemberCocycle y.sides c) {w₀ w : ℕ} {t U L W : List ℕ}
    (ht : isWalk y.sides w₀ w t) (hU : isWalk y.sides w₀ w₀ U) (hL : isWalk y.sides w w L)
    (hW : isWalk y.sides w₀ w₀ W)
    (he : walkElt y.1 Q W = walkElt y.1 Q U * walkElt y.1 Q t * walkElt y.1 Q L *
      (walkElt y.1 Q t)⁻¹ * (walkElt y.1 Q U)⁻¹) :
    walkSum c W = walkSum c L := by
  have hs : ∀ m ∈ sideList y.1, ∃ M ∈ y.1.2, m ⊆ M := fun m hm =>
    exists_superset_of_mem_sideList hm
  have hlift : ∀ {p q : ℕ} {l : List ℕ}, isWalk y.sides p q l → isWalk y.1 p q l :=
    fun hl => isWalk_of_sublist hs hl
  have h₁ := (isWalk_append hU ht).1
  have h₂ := (isWalk_append h₁ hL).1
  have hr := (isWalk_reverse ht).1
  have hur := (isWalk_reverse hU).1
  have h₃ := (isWalk_append h₂ hr).1
  have h₄ := (isWalk_append h₃ hur).1
  rw [hy.walkSum_eq_of_walkElt_eq hQ hc hW h₄ (by
    rw [he, walkElt_append (hlift h₃) (hlift hur), walkElt_append (hlift h₂) (hlift hr),
      walkElt_append (hlift h₁) (hlift hL), walkElt_append (hlift hU) (hlift ht),
      walkElt_reverse (hlift ht), walkElt_reverse (hlift hU)]),
    walkSum_append hc h₃ hur, walkSum_append hc h₂ hr, walkSum_append hc h₁ hL,
    walkSum_append hc hU ht, walkSum_reverse hc ht, walkSum_reverse hc hU]
  ring

/-- A pulled-back cocycle has the sums of the transport. -/
theorem FollowsMap.walkSum_eq_of_isLoopImage (F : FollowsMap hx hy hP hQ Ψ h) {v w₀ : ℕ}
    {R : List (List ℕ)} (hR : componentTest x.sides v R = true)
    (hw₀ : SameMember y.sides w₀ w₀)
    {g₀ : listedGroup (mirrorPresentation y.1 Q (sideList y.1))}
    (hg₀ : Ψ (mirrorVal x.1 P (sideList x.1) v) =
      g₀ * mirrorVal y.1 Q (sideList y.1) w₀ * g₀⁻¹)
    {W : ℕ → ℕ → List ℕ}
    (hW : IsLoopImage (pieceList x P) (pieceList y Q) Ψ R w₀ g₀ W)
    (τ : PathTransport (tetrahedraSpace y.sides) (Multiplicative ℤ)) {p q : ℕ}
    (hpq : InComponent x.sides R p q) :
    walkSum (y.edgeValue τ) (W p q) =
      walkSum (x.edgeValue (τ.comap (hx.sideMap hy h : C(_, _)))) (edgeLoop R p q) := by
  have hsx : ∀ m ∈ sideList x.1, ∃ M ∈ x.1.2, m ⊆ M := fun m hm =>
    exists_superset_of_mem_sideList hm
  have hsy : ∀ m ∈ sideList y.1, ∃ M ∈ y.1.2, m ⊆ M := fun m hm =>
    exists_superset_of_mem_sideList hm
  have hv := (componentTest_iff.1 hR).1
  obtain ⟨w, hw, z, -, hz, hzl⟩ := F v hv
  have hl := (isWalk_edgeLoop hR hpq).1
  obtain ⟨L, hL, hfold, hτ⟩ := hzl _ hl
  obtain ⟨t, ht⟩ := exists_walk_of_isConj_mirrorVal (L := sideList y.1) hQ hw₀ hw
    ((isConj_iff.2 ⟨g₀, hg₀.symm⟩).trans (isConj_iff.2 ⟨z, hz.symm⟩).symm)
  set T := mirrorIncl hQ (sideList y.1) (walkElt y.1 Q t) with hT
  have hu : Commute (g₀⁻¹ * z * T⁻¹) (mirrorVal y.1 Q (sideList y.1) w₀) := by
    have e := hg₀.symm.trans hz
    rw [mirrorVal_eq_conj_of_walk hQ ht, ← hT] at e
    rw [commute_iff_eq]
    calc g₀⁻¹ * z * T⁻¹ * mirrorVal y.1 Q (sideList y.1) w₀
        = g₀⁻¹ * (z * (T⁻¹ * mirrorVal y.1 Q (sideList y.1) w₀ * T) * z⁻¹) *
          (z * T⁻¹) := by group
      _ = _ := by rw [← e]; group
  obtain ⟨U, hU, hUe⟩ := exists_walk_of_commute_mirrorVal hQ hsy hw₀ hu
  have hUf : foldHom hQ (sideList y.1) (g₀⁻¹ * z * T⁻¹) = walkElt y.1 Q U := by
    rcases hUe with e | e <;> simp [e, foldHom_mirrorIncl, foldHom_mirrorVal hQ hw₀.1]
  rw [map_mul, map_mul, map_inv, map_inv, hT, foldHom_mirrorIncl] at hUf
  obtain ⟨hWw, hWe⟩ := hW p q hpq
  have hWv : (pieceList y Q).walk (W p q) = mirrorIncl hQ (sideList y.1) (walkElt y.1 Q (W p q)) :=
    listedVal_walkWord_mirror hQ (isWalk_of_sublist hsy hWw)
  have hlv : (pieceList x P).walk (edgeLoop R p q) =
      mirrorIncl hP (sideList x.1) (walkElt x.1 P (edgeLoop R p q)) :=
    listedVal_walkWord_mirror hP (isWalk_of_sublist hsx hl)
  have hf : foldHom hQ (sideList y.1)
      (Ψ (mirrorIncl hP (sideList x.1) (walkElt x.1 P (edgeLoop R p q)))) =
      foldHom hQ (sideList y.1) g₀ * walkElt y.1 Q (W p q) *
        (foldHom hQ (sideList y.1) g₀)⁻¹ := by
    have hm : foldHom hQ (sideList y.1) (mirrorVal y.1 Q (sideList y.1) w₀) = 1 :=
      foldHom_mirrorVal hQ hw₀.1
    have hWe' : Ψ (mirrorIncl hP (sideList x.1) (walkElt x.1 P (edgeLoop R p q))) =
          g₀ * mirrorIncl hQ (sideList y.1) (walkElt y.1 Q (W p q)) * g₀⁻¹ ∨
        Ψ (mirrorIncl hP (sideList x.1) (walkElt x.1 P (edgeLoop R p q))) =
          g₀ * (mirrorIncl hQ (sideList y.1) (walkElt y.1 Q (W p q)) *
            mirrorVal y.1 Q (sideList y.1) w₀) * g₀⁻¹ := by
      rw [hWv, hlv] at hWe
      exact hWe
    rcases hWe' with e | e <;> rw [e] <;>
      simp only [map_mul, map_inv, foldHom_mirrorIncl, hm, mul_one]
  rw [hτ τ]
  refine hy.walkSum_eq_of_conj hQ (y.isMemberCocycle_edgeValue τ) ht hU hL hWw ?_
  rw [hfold] at hf
  rw [← hUf]
  calc _ = (foldHom hQ (sideList y.1) g₀)⁻¹ * (foldHom hQ (sideList y.1) g₀ *
        walkElt y.1 Q (W p q) * (foldHom hQ (sideList y.1) g₀)⁻¹) *
        foldHom hQ (sideList y.1) g₀ := by group
    _ = _ := by rw [← hf]; group

/-- Off the class of a label reached from the partner, the sums vanish. -/
theorem FollowsMap.walkSum_eq_zero (F : FollowsMap hx hy hP hQ Ψ h) {v u w₀ : ℕ} {l : List ℕ}
    (hv : SameMember x.sides v v) (hl : isWalk x.sides u u l)
    (hu : ¬ ∃ m, isWalk x.sides v u m) (hw₀ : SameMember y.sides w₀ w₀)
    (hj : Joined (hx.sideMap hy h (labelVertex hv)) (labelVertex hw₀))
    (τ : PathTransport (tetrahedraSpace y.sides) (Multiplicative ℤ))
    (hτ : ∀ p q, SameMember y.sides p q → (¬ ∃ m, isWalk y.sides w₀ p m) →
      y.edgeValue τ p q = 0) :
    walkSum (x.edgeValue (τ.comap (hx.sideMap hy h : C(_, _)))) l = 0 := by
  have hu' : SameMember x.sides u u := sameMember_left hl
  obtain ⟨w, hw, z, hjw, -, hwl⟩ := F u hu'
  obtain ⟨L, hL, -, hτ'⟩ := hwl l hl
  rw [hτ' τ, walkSum_congr (c := fun _ _ => 0) (c' := y.edgeValue τ) hL
    fun p q hpq ⟨n, hn⟩ =>
    hτ p q hpq fun ⟨m, hm⟩ => hu ((joined_iff_exists_walk hv hu').1 ?_)]
  · simp [walkSum]
  · have hw' : Joined (labelVertex hw₀) (labelVertex hw) := (joined_iff_exists_walk hw₀ hw).2
      ⟨_, (isWalk_append hm (isWalk_reverse hn).1).1⟩
    simpa using ((hj.trans (hw'.trans hjw.symm)).map (hx.sideMap hy h).symm.continuous)

/-- **A homeomorphism with a sign gives the map that sign.** -/
theorem FollowsMap.mirrorHasSign_of_hasSign (F : FollowsMap hx hy hP hQ Ψ h) {e : Bool}
    (hs : HasSign x y h e) :
    MirrorHasSign (pieceList x P) (pieceList y Q) Ψ (signOf e) := by
  intro v R w₀ R' g₀ W c₁ c₂ hR hR' hg₀ hW hc₁ hc₂
  have hR₀ : componentTest x.sides v R = true := hR
  have hR₁ : componentTest y.sides w₀ R' = true := hR'
  have hv : SameMember x.sides v v := (componentTest_iff.1 hR₀).1
  have hw₀ : SameMember y.sides w₀ w₀ := (componentTest_iff.1 hR₁).1
  have hj := (F.isConj_iff_joined hv hw₀).1 (isConj_iff.2 ⟨g₀, hg₀.symm⟩).symm
  set G : C(tetrahedraSpace x.sides, tetrahedraSpace y.sides) :=
    ⟨hx.sideMap hy h, (hx.sideMap hy h).continuous⟩ with hG
  have key : ∀ c, IsComponentCocycle y.sides R' c →
      ∃ τ : PathTransport (tetrahedraSpace y.sides) (Multiplicative ℤ),
        (∀ w l, isWalk y.sides w w l → walkSum (y.edgeValue τ) l = walkSum c l) ∧
        IsMemberCocycle x.sides (pullback x.sides R c W) ∧ ∀ u l, isWalk x.sides u u l →
          walkSum (pullback x.sides R c W) l = walkSum (x.edgeValue (τ.comap G)) l := by
    intro c hc
    obtain ⟨τ, hτ⟩ := y.exists_transport (c := c) hc.2
    have hcl : ∀ {p q : ℕ} {l : List ℕ}, isWalk y.sides p q l →
        walkSum (y.edgeValue τ) l = walkSum c l :=
      fun hl => walkSum_congr hl fun p q hpq _ => hτ p q hpq
    obtain ⟨hcoc, hsum⟩ := walkSum_pullback (c := c) hR₀
      (x.isMemberCocycle_edgeValue (τ.comap G)) (W := W) fun p q hpq => by
        rw [← hcl (hW p q hpq).1]
        exact F.walkSum_eq_of_isLoopImage hR₀ hw₀ hg₀ hW τ hpq
    refine ⟨τ, fun w l hl => hcl hl, hcoc, fun u l hl => (hsum u l hl).trans ?_⟩
    by_cases hu : ∃ m, isWalk x.sides v u m
    · exact (walkSum_classPart _ hl).1 hu
    · refine ((walkSum_classPart _ hl).2 hu).trans (F.walkSum_eq_zero hv hl hu hw₀ hj τ
        fun p q hpq hno => ?_).symm
      rw [hτ p q hpq]
      by_contra hne
      exact hno ((inComponent_iff hR₁).1 (hc.1 p q hne)).2
  obtain ⟨τ₁, hy₁, hp₁, hx₁⟩ := key c₁ hc₁
  obtain ⟨τ₂, hy₂, hp₂, hx₂⟩ := key c₂ hc₂
  have hmain := hs G (fun p q hq => hx.coe_sideMap hy h p q hq) (τ₁.comap G) (τ₂.comap G)
    τ₁ τ₂
    (fun _ => rfl) (fun _ => rfl)
  show pairing (NormalSurfaces.tetraList x.1) x.2.1 (sideList x.1) (pullback x.sides R c₁ W)
      (pullback x.sides R c₂ W) =
    _ * pairing (NormalSurfaces.tetraList y.1) y.2.1 (sideList y.1) c₁ c₂
  rw [pairing_congr_of_walkSum hx.sides_shape hx.bounds
      (x.isMemberCocycle_edgeValue (τ₁.comap G)) hp₁
      (x.isMemberCocycle_edgeValue (τ₂.comap G)) hp₂ hx₁ hx₂,
    ← pairing_congr_of_walkSum hy.sides_shape hy.bounds hc₁.2
      (y.isMemberCocycle_edgeValue τ₁) hc₂.2 (y.isMemberCocycle_edgeValue τ₂) hy₁ hy₂]
  exact hmain

/-- **A map with a sign gives the homeomorphism that sign.** -/
theorem FollowsMap.hasSign_of_mirrorHasSign (F : FollowsMap hx hy hP hQ Ψ h) {e : Bool}
    (hs : MirrorHasSign (pieceList x P) (pieceList y Q) Ψ (signOf e)) : HasSign x y h e := by
  classical
  intro g hg σ₁ σ₂ σ₁' σ₂' h₁ h₂
  set G : C(tetrahedraSpace x.sides, tetrahedraSpace y.sides) :=
    ⟨hx.sideMap hy h, (hx.sideMap hy h).continuous⟩ with hG
  obtain rfl : g = G := ContinuousMap.ext fun p => Subtype.ext
    ((hg p ⟨p.1, hx.sides_subset p.2⟩ rfl).symm.trans (hx.coe_sideMap hy h p _ rfl))
  have he₁ : x.edgeValue σ₁ = x.edgeValue (σ₁'.comap G) :=
    funext fun p => funext fun q => by
    by_cases hpq : SameMember x.sides p q
    · simp only [PieceInput.edgeValue, dif_pos hpq]
      exact congrArg _ (h₁ _)
    · simp only [PieceInput.edgeValue, dif_neg hpq]
  have he₂ : x.edgeValue σ₂ = x.edgeValue (σ₂'.comap G) :=
    funext fun p => funext fun q => by
    by_cases hpq : SameMember x.sides p q
    · simp only [PieceInput.edgeValue, dif_pos hpq]
      exact congrArg _ (h₂ _)
    · simp only [PieceInput.edgeValue, dif_neg hpq]
  obtain ⟨k, rep, hmem, hrep, hrepj⟩ := exists_classReps x.1 (sideList x.1)
  obtain ⟨k', rep', hmem', hrep', hrepj'⟩ := exists_classReps y.1 (sideList y.1)
  obtain ⟨π, hπj⟩ := exists_equiv_of_joined (hx.sideMap hy h) hrepj hrepj'
  have hπ := fun j => (hπj j).symm
  rw [PieceInput.sidePairing, PieceInput.sidePairing, he₁, he₂,
    pairing_eq_sum_classPart hx.sides_shape rep hrep,
    pairing_eq_sum_classPart hy.sides_shape rep' hrep', Finset.mul_sum,
    ← π.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨w, hw, z, hjw, hz, hzl⟩ := F (rep j) (hmem j)
  have hclass : ∀ c, classPart y.sides (rep' (π j)) c = classPart y.sides w c := fun c => by
    obtain ⟨m, hm⟩ := (joined_iff_exists_walk (hmem' _) hw).1 ((hπ j).trans hjw)
    funext p q
    simp only [classPart]
    exact if_congr (and_congr_right fun _ =>
      ⟨fun ⟨l, hl⟩ => ⟨_, (isWalk_append (isWalk_reverse hm).1 hl).1⟩,
        fun ⟨l, hl⟩ => ⟨_, (isWalk_append hm hl).1⟩⟩) rfl rfl
  rw [show classPart (y.1.1, sideList y.1) (rep' (π j)) = classPart y.sides w from funext hclass]
  obtain ⟨R, hR⟩ := exists_componentTest (hmem j)
  obtain ⟨R', hR'⟩ := exists_componentTest hw
  have hsx : ∀ m ∈ sideList x.1, ∃ M ∈ x.1.2, m ⊆ M := fun m hm =>
    exists_superset_of_mem_sideList hm
  have hsy : ∀ m ∈ sideList y.1, ∃ M ∈ y.1.2, m ⊆ M := fun m hm =>
    exists_superset_of_mem_sideList hm
  have hex : ∀ p q, InComponent x.sides R p q → ∃ U, isWalk y.sides w w U ∧
      (Ψ (mirrorIncl hP (sideList x.1) (walkElt x.1 P (edgeLoop R p q))) =
          z * mirrorIncl hQ (sideList y.1) (walkElt y.1 Q U) * z⁻¹ ∨
        Ψ (mirrorIncl hP (sideList x.1) (walkElt x.1 P (edgeLoop R p q))) =
          z * (mirrorIncl hQ (sideList y.1) (walkElt y.1 Q U) *
            mirrorVal y.1 Q (sideList y.1) w) * z⁻¹) := by
    intro p q hpq
    have hl := (isWalk_edgeLoop hR hpq).1
    have hc : Commute (mirrorVal x.1 P (sideList x.1) (rep j))
        (mirrorIncl hP (sideList x.1) (walkElt x.1 P (edgeLoop R p q))) := mirrorVal_walk hP hl
    have hc' := hc.map Ψ
    rw [hz] at hc'
    obtain ⟨U, hU, hUe⟩ := exists_walk_of_commute_mirrorVal hQ hsy hw
      (u := z⁻¹ * Ψ (mirrorIncl hP (sideList x.1) (walkElt x.1 P (edgeLoop R p q))) * z) (by
        rw [commute_iff_eq]
        calc z⁻¹ * Ψ _ * z * mirrorVal y.1 Q (sideList y.1) w
            = z⁻¹ * (Ψ (mirrorIncl hP (sideList x.1) (walkElt x.1 P (edgeLoop R p q))) *
              (z * mirrorVal y.1 Q (sideList y.1) w * z⁻¹)) * z := by group
          _ = _ := by rw [← hc'.eq]; group)
    refine ⟨U, hU, hUe.imp (fun e => ?_) fun e => ?_⟩ <;>
      rw [← e] <;> group
  let W : ℕ → ℕ → List ℕ := fun p q =>
    if hpq : InComponent x.sides R p q then (hex p q hpq).choose else []
  have hW : IsLoopImage (pieceList x P) (pieceList y Q) Ψ R w z W := fun p q hpq => by
    simp only [W, dif_pos (show InComponent x.sides R p q from hpq)]
    obtain ⟨hU, hUe⟩ := (hex p q hpq).choose_spec
    have hlv : (pieceList x P).walk (edgeLoop R p q) =
        mirrorIncl hP (sideList x.1) (walkElt x.1 P (edgeLoop R p q)) :=
      listedVal_walkWord_mirror hP (isWalk_of_sublist hsx (isWalk_edgeLoop hR hpq).1)
    have hUv : (pieceList y Q).walk (hex p q hpq).choose =
        mirrorIncl hQ (sideList y.1) (walkElt y.1 Q (hex p q hpq).choose) :=
      listedVal_walkWord_mirror hQ (isWalk_of_sublist hsy hU)
    refine ⟨hU, ?_⟩
    rw [hlv, hUv]
    exact hUe
  have key : ∀ τ : PathTransport (tetrahedraSpace y.sides) (Multiplicative ℤ),
      IsComponentCocycle y.sides R' (classPart y.sides w (y.edgeValue τ)) ∧
      IsMemberCocycle x.sides (pullback x.sides R (classPart y.sides w (y.edgeValue τ)) W) ∧
      ∀ u l, isWalk x.sides u u l →
        walkSum (pullback x.sides R (classPart y.sides w (y.edgeValue τ)) W) l =
          walkSum (classPart x.sides (rep j) (x.edgeValue (τ.comap G))) l := by
    intro τ
    refine ⟨⟨fun p q hne => (inComponent_iff hR').2 ?_,
      (y.isMemberCocycle_edgeValue τ).classPart w⟩,
      walkSum_pullback hR (x.isMemberCocycle_edgeValue _) fun p q hpq => ?_⟩
    · by_contra hno
      exact hne (if_neg hno)
    · have hWp : isWalk y.sides w w (W p q) := (hW p q hpq).1
      rw [(walkSum_classPart _ hWp).1 ⟨[w], isWalk_singleton.2 ⟨rfl, rfl, hw⟩⟩]
      exact F.walkSum_eq_of_isLoopImage hR hw hz hW τ hpq
  obtain ⟨hc₁, hp₁, hx₁⟩ := key σ₁'
  obtain ⟨hc₂, hp₂, hx₂⟩ := key σ₂'
  have hmain := hs (rep j) R w R' z W _ _ hR hR' hz hW hc₁ hc₂
  refine Eq.trans ?_ hmain
  exact (pairing_congr_of_walkSum hx.sides_shape hx.bounds
    ((x.isMemberCocycle_edgeValue _).classPart _) hp₁
    ((x.isMemberCocycle_edgeValue _).classPart _) hp₂ hx₁ hx₂).symm

end LowDimensionalTopology

end
