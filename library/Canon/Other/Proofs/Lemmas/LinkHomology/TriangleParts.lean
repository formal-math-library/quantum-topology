import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleCircles

/-!
# The parts identified by a third Reidemeister move

The bigon transfer identifies the resolution `100` of the triangle with `010` of the slid one, the
isotopy transfer the parts with the last crossing `1`-smoothed.
-/

namespace Canon.LinkHomology.ReidemeisterThreeData

open Triangle

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')

theorem agreeOutside_of_sdiff {S : Finset (Fin D.numCrossings)}
    (hS : ∀ c, (∀ k, M.corner k ≠ c) → c ∉ S) {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)}
    (h : B' \ S.image M.samePlace = (B \ S).image M.samePlace) : M.AgreeOutside B B' := by
  intro c hc
  have := Finset.ext_iff.1 h (M.samePlace c)
  simpa [M.samePlace_injective.eq_iff, hS c hc] using this

theorem mem_iff_of_sdiff {S : Finset (Fin D.numCrossings)} {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} (h : B' \ S.image M.samePlace = (B \ S).image M.samePlace)
    {c : Fin D.numCrossings} (hc : c ∉ S) : M.samePlace c ∈ B' ↔ c ∈ B := by
  have := Finset.ext_iff.1 h (M.samePlace c)
  simpa [M.samePlace_injective.eq_iff, hc] using this

theorem image_triple :
    ({M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC} : Finset _) =
      ({M.crossingA, M.crossingB, M.crossingC} : Finset _).image M.samePlace := by
  simp [Finset.image_insert]

theorem not_mem_triple {c : Fin D.numCrossings} :
    c ∉ ({M.crossingA, M.crossingB, M.crossingC} : Finset _) ↔ ∀ k, M.corner k ≠ c := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun ⟨ha, hb, hc⟩ k e => by fin_cases k; exacts [ha e.symm, hb e.symm, hc e.symm],
    fun h => ⟨(h 0).symm, (h 1).symm, (h 2).symm⟩⟩

theorem crossing_ne :
    M.crossingA ≠ M.crossingB ∧ M.crossingA ≠ M.crossingC ∧ M.crossingB ≠ M.crossingC :=
  ⟨M.corner_injective.ne (a₁ := 0) (a₂ := 1) (by decide),
    M.corner_injective.ne (a₁ := 0) (a₂ := 2) (by decide),
    M.corner_injective.ne (a₁ := 1) (a₂ := 2) (by decide)⟩

theorem lt_crossingC {c : Fin D.numCrossings} (hc : c ≠ M.crossingC) : c < M.crossingC := by
  by_cases h : ∀ k, M.corner k ≠ c
  · exact M.lt_corner h 2
  · push Not at h
    obtain ⟨k, rfl⟩ := h
    fin_cases k
    exacts [M.corner_lt_corner (j := 0) (k := 2) (by decide),
      M.corner_lt_corner (j := 1) (k := 2) (by decide), absurd rfl hc]

theorem localPoint_of_not (ψ : Fin 3 × Fin 4 → Fin 3 × Fin 4) {c : Fin D.numCrossings}
    (hc : ∀ k, M.corner k ≠ c) (v : Fin 4) :
    (M.slidPoint ∘ M.localPoint ψ) (.inl (c, v)) = .inl (M.samePlace c, v) := by
  simp only [Function.comp_apply, localPoint, Sum.map_inl]
  rw [extendLocal_of_not ψ fun l e => hc l.1 (congrArg Prod.fst e), M.slidPoint_inl,
    M.slideEquiv_of_not hc]

theorem bits_of_inter_bigon {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (hB : B ∩ {M.crossingA, M.crossingB, M.crossingC} = {M.crossingA})
    (hB' : B' ∩ {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC} =
      {M.samePlace M.crossingB}) :
    M.cornerBits B = bits true false false ∧ M.cornerBits' B' = bits false true false := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  rw [M.cornerBits_eq, M.cornerBits'_eq]
  simp only [Finset.ext_iff, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hB hB'
  have := hB M.crossingA; have := hB M.crossingB; have := hB M.crossingC
  have := hB' (M.samePlace M.crossingA); have := hB' (M.samePlace M.crossingB)
  have := hB' (M.samePlace M.crossingC)
  simp_all [M.samePlace_injective.eq_iff, hab.symm, hac.symm, hbc.symm]

theorem isPartEquiv_bigon : IsPartEquiv {M.crossingA, M.crossingB, M.crossingC} {M.crossingA}
    {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC}
    {M.samePlace M.crossingB} M.samePlace M.bigonPoint where
  injective := M.samePlace_injective
  mem_image c' hc' := ⟨Fin.cast M.numCrossings_eq.symm c', fun h => hc' (by
    rw [M.image_triple]; exact Finset.mem_image.2 ⟨_, h, rfl⟩), rfl⟩
  not_mem c hc := by rwa [M.image_triple, M.samePlace_injective.mem_finset_image]
  lt_iff _ _ := Iff.rfl
  lt_resolved c hc := by
    have hlt := M.lt_corner (M.not_mem_triple.1 hc)
    rw [M.image_triple]
    simp only [Finset.forall_mem_image, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq]
    exact ⟨⟨hlt 0, hlt 1, hlt 2⟩, hlt 0, hlt 1, hlt 2⟩
  subset := by simp
  subset' := by simp
  card_eq := rfl
  circlesAgree B B' hE hF h := by
    obtain ⟨hb, hb'⟩ := M.bits_of_inter_bigon hE hF
    rw [M.image_triple] at h
    rw [M.bigonPoint_eq]
    refine M.circlesAgree_slid (χ := collapse (2, 2) (0, 3) (0, 3))
      (M.agreeOutside_of_sdiff (fun _ => M.not_mem_triple.2) h) ?_
    rw [hb, hb']
    exact match_bigon
  cover q := by
    obtain ⟨p, hp⟩ := M.exists_point_of_cover bigon (collapse (2, 2) (1, 3) (0, 3)) q
    refine ⟨p, fun B B' hE hF _ => ?_⟩
    rw [M.bigonPoint_eq]
    exact hp B' fun l => (M.bits_of_inter_bigon hE hF).2 ▸ bigon_cover false l
  slots c hc := ⟨0, 2, Or.inl ⟨rfl, rfl⟩, fun B B' _ _ _ => by
    rw [M.bigonPoint_eq, M.localPoint_of_not _ (M.not_mem_triple.1 hc),
      M.localPoint_of_not _ (M.not_mem_triple.1 hc)]
    exact ⟨rfl, rfl⟩⟩

theorem bits_of_inter_isotopy {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} (hB : B ∩ {M.crossingC} = {M.crossingC})
    (hB' : B' ∩ {M.samePlace M.crossingC} = {M.samePlace M.crossingC})
    (h : B' \ {M.samePlace M.crossingC} = (B \ {M.crossingC}).image M.samePlace) :
    ∃ a b, M.cornerBits B = bits a b true ∧ M.cornerBits' B' = bits a b true := by
  obtain ⟨-, hac, hbc⟩ := M.crossing_ne
  rw [← Finset.image_singleton] at h
  refine ⟨decide (M.crossingA ∈ B), decide (M.crossingB ∈ B), ?_, ?_⟩
  · rw [M.cornerBits_eq, decide_eq_true (p := M.crossingC ∈ B) (Finset.inter_eq_right.1 hB
      (Finset.mem_singleton_self _))]
  · rw [M.cornerBits'_eq, decide_eq_true (p := M.samePlace M.crossingC ∈ B')
      (Finset.inter_eq_right.1 hB' (Finset.mem_singleton_self _))]
    simp only [M.mem_iff_of_sdiff h (show M.crossingA ∉ ({M.crossingC} : Finset _) by simp [hac]),
      M.mem_iff_of_sdiff h (show M.crossingB ∉ ({M.crossingC} : Finset _) by simp [hbc])]

theorem match_isotopy (a b : Bool) : ∃ χ, Match (pairing (bits a b true))
    (slidPairing (bits a b true)) isotopy χ := by
  cases a <;> cases b
  exacts [⟨_, match_isotopy₀₀⟩, ⟨_, match_isotopy₀₁⟩, ⟨_, match_isotopy₁₀⟩, ⟨_, match_isotopy₁₁⟩]

theorem isPartEquiv_isotopy : IsPartEquiv {M.crossingC} {M.crossingC}
    {M.samePlace M.crossingC} {M.samePlace M.crossingC} M.samePlace M.isotopyPoint where
  injective := M.samePlace_injective
  mem_image c' hc' := ⟨Fin.cast M.numCrossings_eq.symm c', fun h => hc' (by
    rw [← Finset.image_singleton]; exact Finset.mem_image.2 ⟨_, h, rfl⟩), rfl⟩
  not_mem c hc := by rwa [← Finset.image_singleton, M.samePlace_injective.mem_finset_image]
  lt_iff _ _ := Iff.rfl
  lt_resolved c hc := by
    have hlt := M.lt_crossingC (Finset.notMem_singleton.1 hc)
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨hlt, hlt⟩
  subset := Finset.Subset.refl _
  subset' := Finset.Subset.refl _
  card_eq := rfl
  circlesAgree B B' hE hF h := by
    obtain ⟨a, b, hb, hb'⟩ := M.bits_of_inter_isotopy hE hF h
    obtain ⟨χ, hχ⟩ := match_isotopy a b
    rw [← Finset.image_singleton] at h
    rw [M.isotopyPoint_eq]
    refine M.circlesAgree_slid (χ := χ) (M.agreeOutside_of_sdiff
      (fun c hc h' => hc 2 (Finset.mem_singleton.1 h').symm) h) ?_
    rwa [hb, hb']
  cover q := by
    obtain ⟨p, hp⟩ := M.exists_point_of_cover isotopy cover q
    refine ⟨p, fun B B' hE hF h => ?_⟩
    obtain ⟨a, b, -, hb'⟩ := M.bits_of_inter_isotopy hE hF h
    rw [M.isotopyPoint_eq]
    exact hp B' fun l => hb' ▸ isotopy_cover a b l
  slots c hc := by
    by_cases h : ∀ k, M.corner k ≠ c
    · refine ⟨0, 2, Or.inl ⟨rfl, rfl⟩, fun B B' _ _ _ => ?_⟩
      rw [M.isotopyPoint_eq, M.localPoint_of_not _ h, M.localPoint_of_not _ h]
      exact ⟨rfl, rfl⟩
    · push Not at h
      obtain ⟨k, rfl⟩ := h
      rw [M.isotopyPoint_eq]
      fin_cases k
      · obtain ⟨i, j, hij, hs⟩ := M.exists_slots (k := 0) (k' := 1) (δ := 2) (Or.inr rfl)
          (ψ := isotopy)
        refine ⟨i, j, hij, fun B B' hE hF h => ?_⟩
        obtain ⟨a, b, -, hb'⟩ := M.bits_of_inter_isotopy hE hF h
        exact hs B' fun r => hb' ▸ (isotopy_slots a b r).1
      · obtain ⟨i, j, hij, hs⟩ := M.exists_slots (k := 1) (k' := 0) (δ := 2) (Or.inr rfl)
          (ψ := isotopy)
        refine ⟨i, j, hij, fun B B' hE hF h => ?_⟩
        obtain ⟨a, b, -, hb'⟩ := M.bits_of_inter_isotopy hE hF h
        exact hs B' fun r => hb' ▸ (isotopy_slots a b r).2
      · exact absurd (Finset.mem_singleton_self _) hc

end Canon.LinkHomology.ReidemeisterThreeData
