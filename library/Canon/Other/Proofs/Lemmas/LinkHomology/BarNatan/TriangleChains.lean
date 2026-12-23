import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.EntryClasses
import Canon.Other.Proofs.Lemmas.LinkHomology.SupportedChains
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleCover
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleHomology
import Canon.Other.Proofs.LinkHomology.Khovanov.MoveMaps

/-!
# The formal map of a third move on Khovanov chains

The links that include the common retract of the two sides of a third move give the chains
`x + β x + y` and `x' + β' x' + y'`, a saddle with a disc on the small circle being the unit after
the edge. So a formal map that carries the one inclusion to the other gives `ρ₃`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory KhovanovGenerator

variable {R : Type*} [CommRing R]

theorem crossingDifferential_single_apply {E : UnorientedDiagram} (a : Fin E.numCrossings)
    (g k : KhovanovGenerator E) :
    crossingDifferential R E a (Pi.single g 1) k =
      if a ∉ g.state ∧ k.state = insert a g.state then edgeCoeff (0 : R) 0 a g k else 0 :=
  congrFun (Matrix.mulVec_single_one _ g) k

namespace ReidemeisterThreeData

open Triangle

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)

open Classical in
/-- The entries of the inclusion of the common retract into the complex of `D`. -/
def leftEntry (B A : Finset (Fin D.numCrossings)) : StateHom ℤ hD hD B A :=
  if M.InSummand B then linkEntry ℤ hD hD B A (M.leftLink B A) else 0

open Classical in
/-- The entries of its inclusion into the complex of `D'`. -/
def rightEntry (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) :
    StateHom ℤ hD hD' B B' :=
  if M.InSummand B then linkEntry ℤ hD hD' B B' (M.rightLink B B') else 0

variable {hD hD'}

theorem inter_bigon_iff {B : Finset (Fin D.numCrossings)} :
    B ∩ {M.crossingA, M.crossingB, M.crossingC} = {M.crossingA} ↔
      M.crossingA ∈ B ∧ M.crossingB ∉ B ∧ M.crossingC ∉ B := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  constructor
  · intro h
    simp only [Finset.ext_iff, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h
    exact ⟨((h _).2 rfl).1, fun hb => hab ((h _).1 ⟨hb, .inr (.inl rfl)⟩).symm,
      fun hc => hac ((h _).1 ⟨hc, .inr (.inr rfl)⟩).symm⟩
  · rintro ⟨ha, hb, hc⟩
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl | rfl⟩ <;> trivial
    · rintro rfl
      exact ⟨ha, .inl rfl⟩

theorem samePlace_mem_image {B : Finset (Fin D.numCrossings)} (c : Fin D.numCrossings) :
    M.samePlace c ∈ B.image M.samePlace ↔ c ∈ B :=
  M.samePlace_injective.mem_finset_image

theorem inSummand_bigon {B : Finset (Fin D.numCrossings)}
    (h : B ∩ {M.crossingA, M.crossingB, M.crossingC} = {M.crossingA}) : M.InSummand B :=
  .inr ⟨(M.inter_bigon_iff.1 h).1, (M.inter_bigon_iff.1 h).2.1⟩

/-- Between states of equally many `1`-smoothings a coefficient is the value of the entry. -/
theorem entryChains_single_of_card {E : LinkDiagram}
    {hE : (VirtualTangleDiagram.ofLinkDiagram E).IsPlanar}
    (F : ∀ B B', StateHom ℤ hD hE B B') (g : KhovanovGenerator D.toUnorientedDiagram)
    (k : KhovanovGenerator E.toUnorientedDiagram) (hneg : E.numNegative = D.numNegative)
    (hcard : k.state.card ≠ g.state.card → F g.state k.state = 0) :
    entryChains R F (Pi.single g 1) k =
      ((entryValue (hD := hD) (hD' := hE) (F g.state k.state) g.label k.label : ℤ) : R) := by
  rw [entryChains_single]
  by_cases hc : k.state.card = g.state.card
  · rw [if_pos, hc, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
    show (g.state.card : ℤ) - D.numNegative = (k.state.card : ℤ) - E.numNegative
    rw [hc, hneg]
  · rw [hcard hc, entryValue_zero, mul_zero, Int.cast_zero, ite_self]

theorem card_insert_erase_eq {n : ℕ} {B : Finset (Fin n)} {a b : Fin n} (ha : a ∈ B)
    (hb : b ∉ B) : (insert b (B.erase a)).card = B.card := by
  rw [Finset.card_insert_of_notMem (fun h => hb (Finset.mem_of_mem_erase h)),
    Finset.card_erase_add_one ha]

theorem entryValue_cylinder (g k : KhovanovGenerator D.toUnorientedDiagram)
    (h : k.state = g.state) :
    entryValue (hD := hD) (hD' := hD) (pointSurface ℤ hD hD g.state k.state Eq) g.label k.label =
      if k = g then 1 else 0 := by
  classical
  obtain ⟨B, l⟩ := k
  obtain rfl : B = g.state := h
  rw [show (Eq : MarkedPoint D.toUnorientedDiagram → MarkedPoint D.toUnorientedDiagram → Prop) =
    fun p q => q = id p from funext fun p => funext fun q => propext eq_comm,
    entryValue_pointSurface_transfer (φ := id) (fun _ _ => Iff.rfl) (fun q => ⟨q, rfl⟩)]
  refine if_congr ⟨fun H => ?_, fun e p => ?_⟩ rfl rfl
  · exact generator_ext rfl H
  · cases g; cases e; rfl

/-- The inclusion into the complex of `D` on the resolution `100`. -/
theorem entryChains_leftEntry_bigon {g : KhovanovGenerator D.toUnorientedDiagram}
    (hg : g.state ∩ {M.crossingA, M.crossingB, M.crossingC} = {M.crossingA}) :
    entryChains R (M.leftEntry hD) (Pi.single g 1) =
      Pi.single g 1 + M.correctionMap R (Pi.single g 1) := by
  classical
  funext k
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨ha, hb, hc⟩ := M.inter_bigon_iff.1 hg
  set A₀ := insert M.crossingB (g.state.erase M.crossingA) with hA₀
  have hAS : A₀ ∩ {M.crossingA, M.crossingB, M.crossingC} = {M.crossingB} := by
    ext x; simp [hA₀]; grind
  have hAsd : A₀ \ {M.crossingA, M.crossingB, M.crossingC} =
      g.state \ {M.crossingA, M.crossingB, M.crossingC} := by
    ext x; simp [hA₀]; grind
  have hUS : insert M.crossingB g.state ∩ {M.crossingA, M.crossingB, M.crossingC} =
      {M.crossingA, M.crossingB} := by
    ext x; simp; grind
  have hUsd : insert M.crossingB g.state \ {M.crossingA, M.crossingB, M.crossingC} =
      g.state \ {M.crossingA, M.crossingB, M.crossingC} := by
    ext x; simp; grind
  have hne : A₀ ≠ g.state := fun e => hb (e ▸ Finset.mem_insert_self _ _)
  have hcorr : k.state ≠ A₀ → M.correctionMap R (Pi.single g 1) k = 0 := fun hk => by
    refine adjoinCircle_apply_eq_zero _ fun z hz hk' hsd => ?_
    rw [crossingDifferential_single_apply, if_neg]
    rintro ⟨-, hzs⟩
    exact hk (eq_of_inter_sdiff hk' hsd hAS (hAsd.trans (hzs ▸ hUsd).symm))
  rw [entryChains_single_of_card _ g k rfl fun hcard => ?_]
  swap
  · rw [leftEntry, if_pos (M.inSummand_bigon hg)]
    simp only [leftLink, hc, not_false_eq_true, true_and, ← hA₀]
    rw [if_neg fun e => hcard (congrArg Finset.card e),
      if_neg fun e => hcard (by rw [e, hA₀, card_insert_erase_eq ha hb])]
    rfl
  rw [leftEntry, if_pos (M.inSummand_bigon hg), Pi.add_apply, Pi.single_apply]
  simp only [leftLink, hc, not_false_eq_true, true_and, ← hA₀]
  by_cases hk : k.state = g.state
  · rw [if_pos hk, hcorr (hk ▸ hne.symm), add_zero, linkEntry, Option.elim_some,
      entryValue_cylinder g k hk]
    split_ifs <;> simp
  rw [if_neg hk, if_neg (fun e => hk (e ▸ rfl) : k ≠ g), zero_add]
  by_cases hkA : k.state = A₀
  swap
  · rw [if_neg hkA, hcorr hkA, linkEntry, Option.elim_none, entryValue_zero, Int.cast_zero]
  rw [if_pos hkA, linkEntry, Option.elim_some]
  have hP := isPlanar_of_ofLinkDiagram hD
  have hAk : M.crossingB ∈ k.state ∧ M.crossingA ∉ k.state ∧ M.crossingC ∉ k.state := by
    simp [hkA, hA₀, hab, hbc.symm, hc]
  have hU : insert M.crossingB g.state = insert M.crossingA k.state := by
    rw [hkA, hA₀, Finset.insert_comm, Finset.insert_erase ha]
  have habs : M.smallCircle.Absorbs M.crossingA k.state (insert M.crossingB g.state) :=
    ⟨hAk, Or.inr ⟨Or.inl rfl, hU⟩⟩
  have hin : ∀ q, markedCircle q k.state ≠
      markedCircle (.inl (M.crossingB, M.t)) k.state ↔ ¬ M.IsSidePoint q := fun q =>
    not_congr (M.smallCircle.markedCircle_small _ hAk.1 hAk.2.1 hAk.2.2 q)
  refine entryValue_saddle_disc (φ := id) (hD := hD) (hD' := hD) R hP g g k (fun _ _ => Iff.rfl)
    (fun q => ⟨q, rfl⟩) (fun _ => rfl) hb hUS (hkA ▸ hAS)
    ((hkA ▸ hAsd).trans hUsd.symm)
    (fun q q' hq hq' => (habs.circle_iff hP ((hin q).1 hq) ((hin q').1 hq')).symm)
    (fun q => ?_) ?_ (fun q hq => ⟨q, rfl, hq⟩) _
    fun z hz => (crossingDifferential_single_apply _ g z).trans (if_pos ⟨hb, hz⟩)
  · obtain ⟨v, hv, h₁, h₂⟩ := M.exists_not_isSidePoint_both (B := g.state)
      (U := insert M.crossingB g.state) (by simp [M.cornerBits_eq, ha, hb, hc])
      (by simp [M.cornerBits_eq, ha, hbc.symm, hc]) q
    exact ⟨v, (hin v).2 hv, h₁, h₂⟩
  · rintro p q ⟨rfl, hp⟩
    exact ⟨rfl, hp⟩

/-- Where `c` has the `1`-smoothing both inclusions are the identification. -/
theorem entryChains_leftEntry_one {g : KhovanovGenerator D.toUnorientedDiagram}
    (hg : M.crossingC ∈ g.state) :
    entryChains R (M.leftEntry hD) (Pi.single g 1) = Pi.single g 1 := by
  classical
  funext k
  have hlink : ∀ A, M.leftEntry hD g.state A =
      linkEntry ℤ hD hD g.state A (if A = g.state then some Eq else none) := fun A => by
    rw [leftEntry, if_pos (.inl hg)]
    simp [leftLink, hg]
  rw [entryChains_single_of_card _ g k rfl fun hcard => ?_, hlink, Pi.single_apply]
  · by_cases hk : k.state = g.state
    · rw [if_pos hk, linkEntry, Option.elim_some, entryValue_cylinder g k hk]
      split_ifs <;> simp
    · rw [if_neg hk, if_neg (fun e => hk (e ▸ rfl) : k ≠ g), linkEntry, Option.elim_none,
        entryValue_zero, Int.cast_zero]
  · rw [hlink, if_neg fun e => hcard (congrArg Finset.card e)]
    rfl

/-- The inclusion into the complex of `D'` on the resolution `100`. -/
theorem entryChains_rightEntry_bigon {g : KhovanovGenerator D.toUnorientedDiagram}
    (hg : g.state ∩ {M.crossingA, M.crossingB, M.crossingC} = {M.crossingA}) :
    entryChains R (M.rightEntry hD hD') (Pi.single g 1) =
      M.bigonTransfer R (Pi.single g 1) +
        M.correctionMap' R (M.bigonTransfer R (Pi.single g 1)) := by
  classical
  funext k
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨ha, hb, hc⟩ := M.inter_bigon_iff.1 hg
  set same := g.state.image M.samePlace with hsame
  set bg := insert (M.samePlace M.crossingB) (same.erase (M.samePlace M.crossingA)) with hbg
  set S' : Finset (Fin D'.numCrossings) :=
    {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC}
  have hne' : M.samePlace M.crossingA ≠ M.samePlace M.crossingB ∧
      M.samePlace M.crossingA ≠ M.samePlace M.crossingC ∧
      M.samePlace M.crossingB ≠ M.samePlace M.crossingC :=
    ⟨M.samePlace_injective.ne hab, M.samePlace_injective.ne hac, M.samePlace_injective.ne hbc⟩
  have ha' : M.samePlace M.crossingA ∈ same := (M.samePlace_mem_image _).2 ha
  have hb' : M.samePlace M.crossingB ∉ same := mt (M.samePlace_mem_image _).1 hb
  have hc' : M.samePlace M.crossingC ∉ same := mt (M.samePlace_mem_image _).1 hc
  have hsS : same ∩ S' = {M.samePlace M.crossingA} := by
    ext x; simp [S']; grind
  have hbS : bg ∩ S' = {M.samePlace M.crossingB} := by
    ext x; simp [S', hbg]; grind
  have hbsd : bg \ S' = same \ S' := by
    ext x; simp [S', hbg]; grind
  have himg : same \ S' = (g.state \ {M.crossingA, M.crossingB, M.crossingC}).image
      M.samePlace := by
    rw [hsame, Finset.image_sdiff _ _ M.samePlace_injective, ← M.image_triple]
  have hcirc := M.isPartEquiv_bigon.circlesAgree g.state bg hg hbS (hbsd.trans himg)
  have hcov : ∀ q, ∃ p, markedCircle q bg = markedCircle (M.bigonPoint p) bg := fun q => by
    obtain ⟨p, hp⟩ := M.isPartEquiv_bigon.cover q
    exact ⟨p, hp g.state bg hg hbS (hbsd.trans himg)⟩
  obtain ⟨z, hz, hzl, hT⟩ := exists_transferChains_single (R := R) g hg hbS (hbsd.trans himg)
    (fun p q => (hcirc p q).1) hcov
  have hne : same ≠ bg := fun e => hb' (e ▸ Finset.mem_insert_self _ _)
  have hneg : D'.numNegative = D.numNegative := M.numSigns_eq.2
  have hcard' : same.card = g.state.card :=
    Finset.card_image_of_injective _ M.samePlace_injective
  have hlink : ∀ B', M.rightEntry hD hD' g.state B' = linkEntry ℤ hD hD' g.state B'
      (if B' = bg then some fun p q => q = M.bigonPoint p
      else if B' = same then some fun p q =>
          markedCircle (M.bigonPoint p) bg = markedCircle q bg ∧
            markedCircle q B' ≠ markedCircle (M.slidPoint (.inl (M.crossingB, M.t))) B'
      else none) := fun B' => by
    rw [rightEntry, if_pos (M.inSummand_bigon hg)]
    simp only [rightLink, hc, if_false]
    rfl
  have hU : insert (M.samePlace M.crossingA) bg = insert (M.samePlace M.crossingB) same := by
    rw [hbg, Finset.insert_comm, Finset.insert_erase ha']
  have hUS : insert (M.samePlace M.crossingA) bg ∩ S' =
      {M.samePlace M.crossingA, M.samePlace M.crossingB} := by
    ext x; simp [S', hU]; grind
  have hUsd : insert (M.samePlace M.crossingA) bg \ S' = same \ S' := by
    ext x; simp [S', hU]; grind
  have habg : M.samePlace M.crossingA ∉ bg := by simp [hbg, hne'.1]
  have hcorr : k.state ≠ same → M.correctionMap' R (Pi.single z 1) k = 0 := fun hk => by
    refine adjoinCircle_apply_eq_zero _ fun w hw hk' hsd => ?_
    rw [crossingDifferential_single_apply, if_neg]
    rintro ⟨-, hws⟩
    rw [hz] at hws
    exact hk (eq_of_inter_sdiff hk' hsd hsS (hws ▸ hUsd).symm)
  rw [show M.bigonTransfer R (Pi.single g 1) = Pi.single z 1 from hT]
  rw [entryChains_single_of_card _ g k hneg fun hcard => ?_]
  swap
  · rw [hlink, if_neg (show k.state ≠ bg from fun e => hcard (by
      rw [e, hbg, card_insert_erase_eq ha' hb', hcard'])),
      if_neg (show k.state ≠ same from fun e => hcard ((congrArg Finset.card e).trans hcard'))]
    rfl
  rw [hlink, Pi.add_apply, Pi.single_apply]
  by_cases hk : k.state = bg
  · rw [if_pos hk, hcorr (hk ▸ hne.symm), add_zero, linkEntry, Option.elim_some]
    obtain ⟨B, l⟩ := k
    obtain rfl : B = bg := hk
    rw [entryValue_pointSurface_transfer hcirc hcov]
    have hiff : (∀ p, l (markedCircle (M.bigonPoint p) bg) = g.label (markedCircle p g.state)) ↔
        (⟨bg, l⟩ : KhovanovGenerator D'.toUnorientedDiagram) = z := by
      obtain ⟨B, m⟩ := z
      obtain rfl : B = bg := hz
      refine ⟨fun H => generator_ext rfl fun q => ?_, fun e p => ?_⟩
      · obtain ⟨p, hp⟩ := hcov q
        rw [hp]
        exact (H p).trans (hzl p).symm
      · cases e; exact hzl p
    split_ifs <;> simp_all
  rw [if_neg hk, if_neg (fun e => hk (e ▸ hz) : k ≠ z), zero_add]
  by_cases hks : k.state = same
  swap
  · rw [if_neg hks, hcorr hks, linkEntry, Option.elim_none, entryValue_zero, Int.cast_zero]
  rw [if_pos hks, linkEntry, Option.elim_some]
  have hP := isPlanar_of_ofLinkDiagram hD'
  have hAk : M.samePlace M.crossingA ∈ k.state ∧ M.samePlace M.crossingB ∉ k.state ∧
      M.samePlace M.crossingC ∉ k.state := hks.symm ▸ ⟨ha', hb', hc'⟩
  have habs : M.slidSmallCircle.Absorbs (M.samePlace M.crossingB) k.state
      (insert (M.samePlace M.crossingA) z.state) :=
    ⟨hAk, Or.inr ⟨Or.inl rfl, by rw [hz, hU, hks]⟩⟩
  have hin : ∀ q, markedCircle q k.state ≠
      markedCircle (M.slidPoint (.inl (M.crossingB, M.t))) k.state ↔ ¬ M.IsSlidSidePoint q :=
    fun q => not_congr (M.slidSmallCircle.markedCircle_small _ hAk.1 hAk.2.1 hAk.2.2 q)
  refine entryValue_saddle_disc (φ := M.bigonPoint) (hD := hD) (hD' := hD') R hP g z k
    (hz.symm ▸ hcirc) (fun q => hz.symm ▸ hcov q) hzl (hz.symm ▸ habg) (hz.symm ▸ hUS)
    (hks.symm ▸ hsS) (by rw [hks, hz, hUsd])
    (fun q q' hq hq' => (habs.circle_iff hP ((hin q).1 hq) ((hin q').1 hq')).symm)
    (fun q => ?_) ?_ ?_ _
    fun w hw => (crossingDifferential_single_apply _ z w).trans
      (if_pos ⟨hz.symm ▸ habg, hw⟩)
  · obtain ⟨v, hv, h₁, h₂⟩ := M.exists_not_isSlidSidePoint_both (B := z.state)
      (U := insert (M.samePlace M.crossingA) z.state)
      (by simp [M.cornerBits'_eq, hz, hbg, hne', hne'.1.symm, hne'.2.1.symm, hne'.2.2.symm, hc'])
      (by simp [M.cornerBits'_eq, hz, hbg, hne', hne'.1.symm, hne'.2.1.symm, hne'.2.2.symm, hc']) q
    exact ⟨v, (hin v).2 hv, h₁, h₂⟩
  · rintro p q ⟨h₁, h₂⟩
    exact ⟨hz.symm ▸ h₁, h₂⟩
  · intro q hq
    obtain ⟨p, hp⟩ := hcov q
    exact ⟨p, hp.symm, hq⟩

/-- Where `c` has the `1`-smoothing the inclusion into the complex of `D'` is the isotopy. -/
theorem entryChains_rightEntry_one {g : KhovanovGenerator D.toUnorientedDiagram}
    (hg : M.crossingC ∈ g.state) :
    entryChains R (M.rightEntry hD hD') (Pi.single g 1) =
      M.isotopyTransfer R (Pi.single g 1) := by
  classical
  funext k
  set same := g.state.image M.samePlace with hsame
  have hgS : g.state ∩ {M.crossingC} = {M.crossingC} := by simp [hg]
  have hsS : same ∩ {M.samePlace M.crossingC} = {M.samePlace M.crossingC} := by
    simp [hsame, M.samePlace_mem_image, hg]
  have hsd : same \ {M.samePlace M.crossingC} =
      (g.state \ {M.crossingC}).image M.samePlace := by
    rw [hsame, Finset.image_sdiff _ _ M.samePlace_injective, Finset.image_singleton]
  have hcirc := M.isPartEquiv_isotopy.circlesAgree g.state same hgS hsS hsd
  have hcov : ∀ q, ∃ p, markedCircle q same = markedCircle (M.isotopyPoint p) same := fun q => by
    obtain ⟨p, hp⟩ := M.isPartEquiv_isotopy.cover q
    exact ⟨p, hp g.state same hgS hsS hsd⟩
  obtain ⟨z, hz, hzl, hT⟩ := exists_transferChains_single (R := R) g hgS hsS hsd
    (fun p q => (hcirc p q).1) hcov
  have hlink : ∀ B', M.rightEntry hD hD' g.state B' = linkEntry ℤ hD hD' g.state B'
      (if B' = same then some fun p q => q = M.isotopyPoint p else none) := fun B' => by
    rw [rightEntry, if_pos (.inl hg)]
    simp only [rightLink, if_pos hg]
    rfl
  rw [show M.isotopyTransfer R (Pi.single g 1) = Pi.single z 1 from hT,
    entryChains_single_of_card _ g k M.numSigns_eq.2 fun hcard => ?_, hlink, Pi.single_apply]
  · by_cases hk : k.state = same
    · rw [if_pos hk, linkEntry, Option.elim_some]
      obtain ⟨B, l⟩ := k
      obtain rfl : B = same := hk
      rw [entryValue_pointSurface_transfer hcirc hcov]
      have hiff : (∀ p, l (markedCircle (M.isotopyPoint p) same) =
          g.label (markedCircle p g.state)) ↔
          (⟨same, l⟩ : KhovanovGenerator D'.toUnorientedDiagram) = z := by
        obtain ⟨B, m⟩ := z
        obtain rfl : B = same := hz
        refine ⟨fun H => generator_ext rfl fun q => ?_, fun e p => ?_⟩
        · obtain ⟨p, hp⟩ := hcov q
          rw [hp]
          exact (H p).trans (hzl p).symm
        · cases e; exact hzl p
      split_ifs <;> simp_all
    · rw [if_neg hk, if_neg (fun e => hk (e ▸ hz) : k ≠ z), linkEntry, Option.elim_none,
        entryValue_zero, Int.cast_zero]
  · rw [hlink, if_neg (show k.state ≠ same from fun e =>
      hcard ((congrArg Finset.card e).trans
          (Finset.card_image_of_injective _ M.samePlace_injective)))]
    rfl

/-- Both inclusions at a pair `x`, `y` of the retract. -/
theorem entryChains_entry_apply {x y : KhovanovGenerator D.toUnorientedDiagram → R}
    (hx : x ∈ M.part R {M.crossingA})
    (hy : y ∈ resolutionPart R D.toUnorientedDiagram {M.crossingC} {M.crossingC}) :
    entryChains R (M.leftEntry hD) (x + y) = x + M.correctionMap R x + y ∧
      entryChains R (M.rightEntry hD hD') (x + y) =
        M.bigonTransfer R x + M.correctionMap' R (M.bigonTransfer R x) +
          M.isotopyTransfer R y := by
  have hc : ∀ g : KhovanovGenerator D.toUnorientedDiagram,
      g.state ∩ {M.crossingC} = {M.crossingC} → M.crossingC ∈ g.state := fun g h =>
    Finset.mem_of_mem_inter_left (h.symm ▸ Finset.mem_singleton_self _)
  have e₁ : entryChains R (M.leftEntry hD) x = x + M.correctionMap R x :=
    eqOn_supportedChains (T' := LinearMap.id + M.correctionMap R)
      (fun g hg => M.entryChains_leftEntry_bigon hg) hx
  have e₂ : entryChains R (M.leftEntry hD) y = y :=
    eqOn_supportedChains (T' := LinearMap.id)
      (fun g hg => M.entryChains_leftEntry_one (hc g hg)) hy
  have e₃ : entryChains R (M.rightEntry hD hD') x =
      M.bigonTransfer R x + M.correctionMap' R (M.bigonTransfer R x) :=
    eqOn_supportedChains (T' := M.bigonTransfer R + M.correctionMap' R ∘ₗ M.bigonTransfer R)
      (fun g hg => M.entryChains_rightEntry_bigon hg) hx
  have e₄ : entryChains R (M.rightEntry hD hD') y = M.isotopyTransfer R y :=
    eqOn_supportedChains (fun g hg => M.entryChains_rightEntry_one (hc g hg)) hy
  rw [map_add, map_add, e₁, e₂, e₃, e₄]
  exact ⟨rfl, rfl⟩

/-- Each pair related by `ρ₃` is the image of one chain under the two inclusions. -/
theorem exists_entryChains_of_corresponds {v : KhovanovGenerator D.toUnorientedDiagram → R}
    {w : KhovanovGenerator D'.toUnorientedDiagram → R} (h : M.Corresponds R v w) :
    ∃ u, entryChains R (M.leftEntry hD) u = v ∧ entryChains R (M.rightEntry hD hD') u = w := by
  obtain ⟨x, hx, y, hy, rfl, rfl⟩ := h
  exact ⟨x + y, M.entryChains_entry_apply hx hy⟩

/-- A formal map of a third move carries a chain to `ρ₃` of it. -/
theorem formalChains_of_isFormalMoveMap
    {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    (hφ : (ReidemeisterMove.three M).IsFormalMoveMap ℤ hD hD' φ)
        {v : KhovanovGenerator D.toUnorientedDiagram → R}
    {w : KhovanovGenerator D'.toUnorientedDiagram → R} (h : M.Corresponds R v w) :
    formalChains R φ v = w := by
  classical
  obtain ⟨u, rfl, rfl⟩ := M.exists_entryChains_of_corresponds (hD := hD) (hD' := hD') h
  refine LinearMap.congr_fun (formalChains_comp_entryChains R φ fun r B B' => ?_) u
  by_cases hB : M.InSummand (layerState B)
  · simp only [leftEntry, rightEntry, if_pos hB]
    exact hφ r B B' hB
  · simp [leftEntry, rightEntry, hB]

/-- A formal inverse of a third move carries `ρ₃` of a chain back to it. -/
theorem formalChains_of_isFormalInverseMoveMap
    {ψ : (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD' ⟶
      (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD}
    (hψ : (ReidemeisterMove.three M).IsFormalInverseMoveMap ℤ hD hD' ψ)
        {v : KhovanovGenerator D.toUnorientedDiagram → R}
    {w : KhovanovGenerator D'.toUnorientedDiagram → R} (h : M.Corresponds R v w) :
    formalChains R ψ w = v := by
  classical
  obtain ⟨u, rfl, rfl⟩ := M.exists_entryChains_of_corresponds (hD := hD) (hD' := hD') h
  refine LinearMap.congr_fun (formalChains_comp_entryChains R ψ fun r B B₁ => ?_) u
  by_cases hB : M.InSummand (layerState B)
  · simp only [leftEntry, rightEntry, if_pos hB]
    exact hψ r B B₁ hB
  · simp [leftEntry, rightEntry, hB]

end ReidemeisterThreeData

end Canon.LinkHomology

end
