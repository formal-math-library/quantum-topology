import Canon.Lemmas.StateCircles.SublinkSum

/-!
# Alternating sublink sums in a diagram and in a diagram inside it

Let a second diagram sit inside the first along injections `φ` of its darts and `ι` of its
crossings, such that all crossings with over and under information lie in the second one and
such that every arc of the second diagram is a path of the first that follows the fixed pairing
at the other crossings.  Then the state sum of every sublink of the first diagram is a power of
the loop value times that of the corresponding sublink of the second
(`StateCircles.stateSumAt_subdiagram_of_pairing`).  A component of the first diagram that misses
the second one makes the alternating sum vanish unless it meets the chosen set of darts.
Consequently divisibility of the alternating sums of the second diagram by powers of `η` passes
to the first (`StateCircles.pow_dvd_sublinkSum_subdiagram`).
-/

open Finset

namespace StateCircles

variable {H H' C C' : Type*} {α a b : H → H} {α' a' b' : H' → H'} {cr : H → C} {cr' : H' → C'}
  [DecidableEq C] [DecidableEq C']

/-- **The state sum of a diagram and of a diagram inside it, for any fixed pairing outside.**
Every crossing that is smoothed in all ways lies in the second diagram, and every arc of the
second diagram follows the fixed pairing across the crossings outside it.  Then the state sum of
the first diagram is that of the second times one loop value for every closed curve outside. -/
theorem stateSumAt_subdiagram_of_pairing [Finite H] {R : Type*} [CommRing R] (A : Rˣ)
    (hS : IsSmoothingPair α a b cr) (hS' : IsSmoothingPair α' a' b' cr')
    {φ : H' → H} (hφ : Function.Injective φ) {ι : C' → C} (hι : Function.Injective ι)
    (hcr : ∀ x, cr (φ x) = ι (cr' x)) (ha : ∀ x, φ (a' x) = a (φ x))
    (hb : ∀ x, φ (b' x) = b (φ x)) (g₀ : C → Fin 3) (g₀' : C' → Fin 3) (L' : Finset C')
    (hg : ∀ c', c' ∉ L' → g₀ (ι c') = g₀' c')
    (hout : ∀ x, x ∉ Set.range φ → cr x ∉ L'.image ι) (π : H → H)
    (hπ : ∀ x, x ∉ Set.range φ → triPairing a b cr g₀ x = π x)
    (hrange : ∀ x, x ∈ Set.range φ → π x ∈ Set.range φ)
    (hret : ∀ x', ∃ n : ℕ, φ (α' x') = α ((fun y => π (α y))^[n] (φ x')) ∧
      ∀ i < n, α ((fun y => π (α y))^[i] (φ x')) ∉ Set.range φ) :
    stateSumAt A α a b cr g₀ (L'.image ι) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ curvesAvoiding α π (Set.range φ) *
        stateSumAt A α' a' b' cr' g₀' L' := by
  unfold stateSumAt
  rw [Finset.powerset_image, Finset.sum_image fun T₁ _ T₂ _ h => Finset.image_injective hι h,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T' _ => ?_
  have hstate : ∀ c', liveState g₀ (L'.image ι) (T'.image ι) (ι c') = liveState g₀' L' T' c' := by
    intro c'
    unfold liveState
    by_cases hc : c' ∈ L'
    · rw [if_pos (Finset.mem_image_of_mem ι hc), if_pos hc]
      exact if_congr (by simp [hι.eq_iff]) rfl rfl
    · rw [if_neg hc, if_neg (by simp [hι.eq_iff, hc]), hg c' hc]
  have hφτ : ∀ x', φ (triPairing a' b' cr' (liveState g₀' L' T') x') =
      triPairing a b cr (liveState g₀ (L'.image ι) (T'.image ι)) (φ x') := by
    intro x'
    have hst := hstate (cr' x')
    rw [← hcr] at hst
    unfold triPairing
    rw [hst]
    split_ifs
    · exact ha x'
    · exact hb x'
    · rw [ha, hb]
  have hpass' : ∀ x, x ∉ Set.range φ →
      triPairing a b cr (liveState g₀ (L'.image ι) (T'.image ι)) x = π x := fun x hx =>
    (triPairing_congr (liveState_of_notMem_live (hout x hx))).trans (hπ x hx)
  rw [numCircles_subdiagram (a := π) (b := id) hS.α_α hS'.α_α hφ hrange
      (fun x => hS.triPairing_triPairing _ x) (fun x => hS'.triPairing_triPairing _ x) hφτ hpass'
      hret,
    Finset.card_image_of_injective _ hι, Finset.card_image_of_injective _ hι, pow_add,
    curvesAvoiding_eq_card_comap]
  have hcard : Nat.card (Quotient ((circleSetoid α (π ∘ id)).comap
      (Subtype.val : {x // ∀ x', ¬ circleSetoid α (π ∘ id) x (φ x')} → H))) =
      Nat.card (Quotient ((circleSetoid α π).comap
        (Subtype.val : {x // ∀ y : Set.range φ, ¬ circleSetoid α π x y} → H))) := by
    refine Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight fun x => ?_) fun _ _ => Iff.rfl)
    exact ⟨fun h y => by obtain ⟨_, x', rfl⟩ := y; exact h x',
      fun h x' => h ⟨φ x', x', rfl⟩⟩
  rw [hcard]
  ring

variable [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H'] {R : Type*} [CommRing R]

open Classical in
/-- **Divisibility passes to the larger diagram.** -/
theorem pow_dvd_sublinkSum_subdiagram (A : Rˣ) (η : R)
    (hS : IsSmoothingPair α a b cr) (hS' : IsSmoothingPair α' a' b' cr')
    {φ : H' → H} (hφ : Function.Injective φ) {ι : C' → C} (hι : Function.Injective ι)
    (hcr : ∀ x, cr (φ x) = ι (cr' x)) (ha : ∀ x, φ (a' x) = a (φ x))
    (hb : ∀ x, φ (b' x) = b (φ x)) (hfull : ∀ x y, cr y = cr (φ x) → y ∈ Set.range φ)
    (hsurj : Function.Surjective cr') (g₀ : C → Fin 3) (g₀' : C' → Fin 3) (L' : Finset C')
    (hg : ∀ c', c' ∉ L' → g₀ (ι c') = g₀' c')
    (hret : ∀ x', ∃ n : ℕ, φ (α' x') =
        α ((fun y => triPairing a b cr (passOn g₀ (L'.image ι)) (α y))^[n] (φ x')) ∧
      ∀ i < n, α ((fun y => triPairing a b cr (passOn g₀ (L'.image ι)) (α y))^[i] (φ x')) ∉
        Set.range φ)
    (hrec : ∀ S' : Finset H',
      η ^ curvesAvoiding α' (triPairing a' b' cr' (passOn g₀' L')) (S' : Set H') ∣
        sublinkSum A α' a' b' cr' g₀' L' S')
    (S : Finset H) :
    η ^ curvesAvoiding α (triPairing a b cr (passOn g₀ (L'.image ι))) (S : Set H) ∣
      sublinkSum A α a b cr g₀ (L'.image ι) S := by
  set L := L'.image ι with hL
  set π := triPairing a b cr (passOn g₀ L) with hπ
  set π' := triPairing a' b' cr' (passOn g₀' L') with hπ'
  have hLrange : ∀ x, cr x ∈ L → x ∈ Set.range φ := by
    intro x hx
    obtain ⟨c', -, hc'⟩ := Finset.mem_image.1 hx
    obtain ⟨x', rfl⟩ := hsurj c'
    exact hfull x' x (hc'.symm.trans (hcr x').symm)
  have hpassι : ∀ c', passOn g₀ L (ι c') = passOn g₀' L' c' := by
    intro c'
    unfold passOn
    by_cases hc : c' ∈ L'
    · rw [if_pos (Finset.mem_image_of_mem ι hc), if_pos hc]
    · rw [if_neg hc, if_neg (by simp [hL, hι.eq_iff, hc]), hg c' hc]
  have hφπ : ∀ x', φ (π' x') = π (φ x') := by
    intro x'
    have e : passOn g₀ L (cr (φ x')) = passOn g₀' L' (cr' x') := by rw [hcr, hpassι]
    rw [hπ, hπ']
    unfold triPairing
    rw [e]
    split_ifs
    · exact ha x'
    · exact hb x'
    · rw [ha, hb]
  have hrangeπ : ∀ x, x ∈ Set.range φ → π x ∈ Set.range φ := by
    rintro _ ⟨x', rfl⟩
    exact ⟨π' x', hφπ x'⟩
  have hπ2 : ∀ x, π (π x) = x := hS.triPairing_triPairing _
  set r := circleSetoid α π with hr
  have hiff : ∀ x y, circleSetoid α' π' x y ↔ r (φ x) (φ y) :=
    circleSetoid_subdiagram_iff (a := π) (b := id) hS.α_α hS'.α_α hφ hπ2
      (hS'.triPairing_triPairing _) hφπ (fun _ _ => rfl) hret
  unfold sublinkSum
  rw [← hπ]
  by_cases hfree : ∃ x, (∀ x', ¬ r x (φ x')) ∧ ∀ y ∈ S, ¬ r x y
  · -- a component outside both the second diagram and the set
    obtain ⟨x, hxφ, hxS⟩ := hfree
    set K := Finset.univ.filter fun z => r x z with hK
    have hmemK : ∀ z, z ∈ K ↔ r x z := fun z => by simp [hK]
    refine Dvd.dvd.trans (dvd_zero _) (dvd_of_eq ?_)
    refine (Finset.sum_involution (fun T _ => if x ∈ T then T \ K else T ∪ K) ?_ ?_ ?_ ?_).symm
    · intro T hT
      obtain ⟨-, hTsat⟩ := mem_saturatedOver.1 hT
      have key : ∀ T : Finset H, r.IsSaturated (T : Set H) → x ∉ T →
          sublinkTerm A α a b cr g₀ L T + sublinkTerm A α a b cr g₀ L (T ∪ K) = 0 := by
        intro T hTsat hx
        have hlive : liveWithin cr L (T ∪ K) = liveWithin cr L T := by
          refine Finset.filter_congr fun c hc => ⟨fun h d hd => ?_,
            fun h d hd => Finset.mem_union_left _ (h d hd)⟩
          refine (Finset.mem_union.1 (h d hd)).resolve_right fun hK' => ?_
          obtain ⟨x', rfl⟩ := hLrange d (hd.symm ▸ hc)
          exact hxφ x' ((hmemK _).1 hK')
        have hav : ∀ y ∈ (T : Set H), ¬ r x y := fun y hy hxy =>
          hx (hTsat y x (r.symm' hxy) hy)
        have hcount : curvesAvoiding α π ((T ∪ K : Finset H) : Set H) + 1 =
            curvesAvoiding α π (T : Set H) := by
          rw [← curvesAvoiding_insert_add_one hav]
          congr 1
          refine curvesAvoiding_eq_of_meet (fun y hy => ?_) fun y hy =>
            ⟨y, ?_, r.refl' y⟩
          · rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe, hmemK] at hy
            exact hy.elim (fun h => ⟨y, Set.mem_insert_of_mem _ h, r.refl' y⟩)
              fun h => ⟨x, Set.mem_insert _ _, r.symm' h⟩
          · rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe, hmemK]
            exact (Set.mem_insert_iff.1 hy).elim (fun e => Or.inr (e ▸ r.refl' y)) Or.inl
        unfold sublinkTerm
        rw [← hπ, hlive, ← hcount, pow_succ]
        ring
      by_cases hx : x ∈ T
      · rw [if_pos hx]
        have hKT : K ⊆ T := fun z hz => hTsat x z ((hmemK z).1 hz) hx
        have hsd : r.IsSaturated ((T \ K : Finset H) : Set H) := by
          intro u v huv hu
          rw [Finset.mem_coe, Finset.mem_sdiff, hmemK] at hu ⊢
          exact ⟨hTsat u v huv hu.1, fun h => hu.2 (r.trans' h (r.symm' huv))⟩
        have := key (T \ K) hsd (fun h => (Finset.mem_sdiff.1 h).2 ((hmemK x).2 (r.refl' x)))
        rw [Finset.sdiff_union_of_subset hKT] at this
        rw [add_comm]
        exact this
      · rw [if_neg hx]
        exact key T hTsat hx
    · intro T _ _ h
      by_cases hx : x ∈ T
      · rw [if_pos hx] at h
        rw [← h] at hx
        exact (Finset.mem_sdiff.1 hx).2 ((hmemK x).2 (r.refl' x))
      · rw [if_neg hx] at h
        exact hx (h ▸ Finset.mem_union_right T ((hmemK x).2 (r.refl' x)))
    · intro T hT
      rw [mem_saturatedOver] at hT ⊢
      by_cases hx : x ∈ T
      · rw [if_pos hx]
        refine ⟨fun y hy => Finset.mem_sdiff.2 ⟨hT.1 hy, fun h => hxS y hy ((hmemK y).1 h)⟩,
          fun u v huv hu => ?_⟩
        rw [Finset.mem_coe, Finset.mem_sdiff, hmemK] at hu ⊢
        exact ⟨hT.2 u v huv hu.1, fun h => hu.2 (r.trans' h (r.symm' huv))⟩
      · rw [if_neg hx]
        refine ⟨hT.1.trans Finset.subset_union_left, fun u v huv hu => ?_⟩
        rw [Finset.mem_coe, Finset.mem_union, hmemK] at hu ⊢
        exact hu.imp (hT.2 u v huv) fun h => r.trans' h huv
    · intro T hT
      obtain ⟨-, hTsat⟩ := mem_saturatedOver.1 hT
      by_cases hx : x ∈ T
      · rw [if_pos hx, if_neg (fun h => (Finset.mem_sdiff.1 h).2 ((hmemK x).2 (r.refl' x)))]
        exact Finset.sdiff_union_of_subset fun z hz => hTsat x z ((hmemK z).1 hz) hx
      · rw [if_neg hx, if_pos (Finset.mem_union_right _ ((hmemK x).2 (r.refl' x))),
          Finset.union_sdiff_right, Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
        exact fun z hz hzK => hx (hTsat z x (r.symm' ((hmemK z).1 hzK)) hz)
  -- every component avoiding the set meets the second diagram
  have hmeet : ∀ x, (∀ y ∈ S, ¬ r x y) → ∃ x', r x (φ x') := fun x hx => by
    by_contra hcon
    exact hfree ⟨x, fun x' h => hcon ⟨x', h⟩, hx⟩
  set pre : Finset H → Finset H' := fun T => Finset.univ.filter fun x' => ∃ y ∈ T, r (φ x') y
    with hpre
  have havoid : ∀ T : Finset H, S ⊆ T →
      curvesAvoiding α π (T : Set H) = curvesAvoiding α' π' (pre T : Set H') := by
    intro T hST
    symm
    let f : {q : Quotient (circleSetoid α' π') // ∀ y ∈ (pre T : Set H'), q ≠ Quotient.mk _ y} →
        {q : Quotient r // ∀ y ∈ (T : Set H), q ≠ Quotient.mk _ y} := fun q =>
      ⟨Quotient.map φ (fun u v huv => (hiff u v).1 huv) q.1, by
        obtain ⟨q, hq⟩ := q
        induction q using Quotient.inductionOn with
        | h u =>
        intro y hy e
        exact hq u (by simpa [hpre] using ⟨y, hy, Quotient.exact e⟩) rfl⟩
    refine Nat.card_eq_of_bijective f ⟨?_, ?_⟩
    · rintro ⟨q, hq⟩ ⟨q', hq'⟩ h
      induction q using Quotient.inductionOn with
      | h u =>
      induction q' using Quotient.inductionOn with
      | h v =>
      exact Subtype.ext (Quotient.sound ((hiff u v).2 (Quotient.exact (congrArg Subtype.val h))))
    · rintro ⟨q, hq⟩
      induction q using Quotient.inductionOn with
      | h x =>
      obtain ⟨x', hx'⟩ := hmeet x fun y hy hxy => hq y (hST hy) (Quotient.sound hxy)
      refine ⟨⟨Quotient.mk _ x', fun v hv e => ?_⟩, Subtype.ext (Quotient.sound (r.symm' hx'))⟩
      simp only [hpre, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv
      obtain ⟨y, hy, hvy⟩ := hv
      exact hq y hy (Quotient.sound (r.trans' hx' (r.trans' ((hiff _ _).1 (Quotient.exact e)) hvy)))
  set post : Finset H' → Finset H := fun T' => Finset.univ.filter fun y =>
    (∃ s ∈ S, r y s) ∨ ∃ x' ∈ T', r y (φ x') with hpost
  rw [havoid S subset_rfl]
  refine ((hrec (pre S)).trans (Dvd.intro_left
    ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ curvesAvoiding α π (Set.range φ)) ?_))
  unfold sublinkSum
  rw [Finset.mul_sum]
  refine (Finset.sum_bij' (fun T _ => pre T) (fun T' _ => post T') ?_ ?_ ?_ ?_ ?_).symm
  · intro T hT
    obtain ⟨hST, hTsat⟩ := mem_saturatedOver.1 hT
    refine mem_saturatedOver.2 ⟨fun x' hx' => ?_, fun u v huv hu => ?_⟩
    · simp only [hpre, Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢
      obtain ⟨y, hy, hxy⟩ := hx'
      exact ⟨y, hST hy, hxy⟩
    · simp only [hpre, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
      obtain ⟨y, hy, huy⟩ := hu
      exact ⟨y, hy, r.trans' (r.symm' ((hiff u v).1 huv)) huy⟩
  · intro T' hT'
    refine mem_saturatedOver.2 ⟨fun s hs => ?_, fun u v huv hu => ?_⟩
    · simp only [hpost, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inl ⟨s, hs, r.refl' s⟩
    · simp only [hpost, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
      exact hu.imp (fun ⟨s, hs, h⟩ => ⟨s, hs, r.trans' (r.symm' huv) h⟩)
        fun ⟨x', hx', h⟩ => ⟨x', hx', r.trans' (r.symm' huv) h⟩
  · intro T hT
    obtain ⟨hST, hTsat⟩ := mem_saturatedOver.1 hT
    ext y
    simp only [hpost, hpre, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨s, hs, h⟩ | ⟨x', ⟨z, hz, hxz⟩, h⟩)
      · exact hTsat s y (r.symm' h) (hST hs)
      · exact hTsat z y (r.symm' (r.trans' h hxz)) hz
    · intro hy
      by_cases hs : ∃ s ∈ S, r y s
      · exact Or.inl hs
      · obtain ⟨x', hx'⟩ := hmeet y fun s hs' h => hs ⟨s, hs', h⟩
        exact Or.inr ⟨x', ⟨y, hy, r.symm' hx'⟩, hx'⟩
  · intro T' hT'
    obtain ⟨hST', hTsat'⟩ := mem_saturatedOver.1 hT'
    ext x'
    simp only [hpost, hpre, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, (⟨s, hs, h⟩ | ⟨z, hz, h⟩), hxy⟩
      · exact hST' (by simpa [hpre] using ⟨s, hs, r.trans' hxy h⟩)
      · exact hTsat' z x' (Setoid.symm' _ ((hiff _ _).2 (r.trans' hxy h))) hz
    · exact fun hx' => ⟨φ x', Or.inr ⟨x', hx', r.refl' _⟩, r.refl' _⟩
  · intro T hT
    obtain ⟨hST, hTsat⟩ := mem_saturatedOver.1 hT
    have hlive : liveWithin cr L T = (liveWithin cr' L' (pre T)).image ι := by
      ext c
      simp only [liveWithin, Finset.mem_filter, Finset.mem_image, hL]
      constructor
      · rintro ⟨⟨c', hc', rfl⟩, hc⟩
        refine ⟨c', ⟨hc', fun d hd => ?_⟩, rfl⟩
        simp only [hpre, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨φ d, hc _ (by rw [hcr, hd]), r.refl' _⟩
      · rintro ⟨c', ⟨hc', hc⟩, rfl⟩
        refine ⟨⟨c', hc', rfl⟩, fun d hd => ?_⟩
        obtain ⟨x', rfl⟩ := hLrange d (hd.symm ▸ Finset.mem_image_of_mem ι hc')
        have := hc x' (hι (by rw [← hcr, hd]))
        simp only [hpre, Finset.mem_filter, Finset.mem_univ, true_and] at this
        obtain ⟨y, hy, h⟩ := this
        exact hTsat y _ (r.symm' h) hy
    unfold sublinkTerm
    rw [← hπ, ← hπ', hlive, havoid T hST,
      stateSumAt_subdiagram_of_pairing A hS hS' hφ hι hcr ha hb _ (passOn g₀' L') _
        (fun c' _ => hpassι c') (fun x hx h => hx (hLrange x ?_)) π (fun _ _ => rfl) hrangeπ
        hret]
    · ring
    · obtain ⟨c', hc', e⟩ := Finset.mem_image.1 h
      exact e ▸ Finset.mem_image_of_mem ι (Finset.mem_filter.1 hc').1

end StateCircles
