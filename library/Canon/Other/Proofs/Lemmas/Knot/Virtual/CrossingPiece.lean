import Canon.Other.Proofs.Lemmas.Knot.Virtual.CrossingChart
import Canon.Other.Proofs.Lemmas.Knot.Virtual.GaussPlaces
import Canon.Other.Proofs.Lemmas.Knot.Virtual.ShadowExtension
import Canon.Other.Proofs.Lemmas.Knot.Virtual.SideChart
import Canon.Other.Proofs.Lemmas.Knot.Virtual.TopPiece

/-!
# A piece of a link that moves to where it crosses other strands

A piece of a component of a link in a thickened surface that lies on top and whose projection can
be deformed, the ends fixed, to an embedded piece that meets the rest transversally is the upper
strand at the crossings on it afterwards, and the other crossings are as before.

## Main result

* `Canon.GaussDiagram.exists_isotopic_of_crossingPiece`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

namespace SurfaceLink

variable {S : ClosedOrientedManifold 2} {L : SurfaceLink S}

/-- The velocity of a closed curve has the period of the curve. -/
theorem curveVelocity_periodic {P : ℝ → S.carrier} (hP : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ P)
    (hper : Periodic P 1) (t : ℝ) (k : ℤ) :
    (curveVelocity (𝓡 2) P (t + k) : EuclideanSpace ℝ (Fin 2)) = curveVelocity (𝓡 2) P t := by
  have hh : (fun u => P (u + t)) = fun u => P (u + (t + k)) := funext fun u => by
    rw [← add_assoc]
    simpa using ((hper.int_mul k) (u + t)).symm
  rw [← curveVelocity_add_const hP (s := t + k), ← curveVelocity_add_const hP (s := t), hh]

end SurfaceLink

namespace GaussDiagram

variable {G H : GaussDiagram} {S : ClosedOrientedManifold 2} {L : SurfaceLink S}

/-- A piece that lies on top moves to a new piece: the arrows of the new diagram are old ones
without an end in the piece, or leave the new piece for a strand outside its ramps with the sign
of the new crossing. -/
theorem exists_isotopic_of_crossingPiece (hL : L.IsGeneric)
    {v : Fin G.numArrows × Bool → Fin L.numComponents × ℝ} (hF : G.FollowsParameters v)
    (hdouble : ∀ p, L.IsDoublePoint p ↔ ∃ x, SameParam (v x) p)
    (harr : ∀ c, L.shadow (v (c, true)).1 (v (c, true)).2 =
        L.shadow (v (c, false)).1 (v (c, false)).2 ∧
      L.height (v (c, false)).1 (v (c, false)).2 < L.height (v (c, true)).1 (v (c, true)).2 ∧
      (G.isPositive c = true ↔ IsPositiveFrame
        (S.orientation.orient (L.shadow (v (c, true)).1 (v (c, true)).2))
        (planeFrame (L.shadowVelocity (v (c, true)).1 (v (c, true)).2)
          (L.shadowVelocity (v (c, false)).1 (v (c, false)).2))))
    (i : Fin L.numComponents)
    {A a' a b b' B : ℝ} (hA : A < a') (ha : a' < a) (hab : a ≤ b) (hb : b < b') (hB : b' < B)
    (hlen : B - A < 1) (up : Bool)
    (hclear : ∀ t ∈ Icc A B, L.IsDoublePoint (i, t) → t ∈ Icc a b)
    (habove : ∀ t ∈ Icc a b, ∀ q : Fin L.numComponents × ℝ,
      L.shadow i t = L.shadow q.1 q.2 → (q.1 = i → ∀ k : ℤ, q.2 + k ∉ Icc A B) →
      L.height q.1 q.2 < L.height i t)
    (hself : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → L.shadow i x = L.shadow i y →
      if up then L.height i x < L.height i y else L.height i y < L.height i x)
    {P' : ℝ → S.carrier} (hP' : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ P') (hper : Periodic P' 1)
    (heq : ∀ t ∈ Icc b (a + 1), P' t = L.shadow i t)
    (himm : ∀ t ∈ Icc a b, (curveVelocity (𝓡 2) P' t : EuclideanSpace ℝ (Fin 2)) ≠ 0)
    {w : Fin H.numArrows × Bool → Fin L.numComponents × ℝ} (hFw : H.FollowsParameters w)
    (harrows : ∀ c,
      (∃ c', H.isPositive c = G.isPositive c' ∧ ∀ β, SameParam (w (c, β)) (v (c', β)) ∧
        ((v (c', β)).1 = i → ∀ k : ℤ, (v (c', β)).2 + k ∉ Icc a b)) ∨
      ∃ t ∈ Icc a b, SameParam (w (c, true)) (i, t) ∧
        ((w (c, false)).1 = i → ∀ k : ℤ, (w (c, false)).2 + k ∉ Icc A B) ∧
        P' t = L.shadow (w (c, false)).1 (w (c, false)).2 ∧
        LinearIndependent ℝ ![(curveVelocity (𝓡 2) P' t : EuclideanSpace ℝ (Fin 2)),
          L.shadowVelocity (w (c, false)).1 (w (c, false)).2] ∧
        (H.isPositive c = true ↔ IsPositiveFrame (S.orientation.orient (P' t))
          (planeFrame (curveVelocity (𝓡 2) P' t)
            (L.shadowVelocity (w (c, false)).1 (w (c, false)).2))))
    (hkeep : ∀ c', (∀ β, (v (c', β)).1 = i → ∀ k : ℤ, (v (c', β)).2 + k ∉ Icc a b) →
      ∃ c, ∀ β, SameParam (w (c, β)) (v (c', β)))
    (hnew : ∀ t ∈ Icc a b, ∀ q : Fin L.numComponents × ℝ,
      Function.update L.shadow i P' q.1 q.2 = P' t →
      SameParam q (i, t) ∨ ∃ c, SameParam (w (c, true)) (i, t) ∧ SameParam (w (c, false)) q)
    (K : ℝ × ℝ → S.carrier) (hK : ContinuousOn K (Icc 0 1 ×ˢ Icc a b))
    (hKW : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, ∀ u ∈ Icc A a' ∪ Icc b' B, L.shadow i u ≠ K p)
    (hK0 : ∀ t ∈ Icc a b, K (0, t) = L.shadow i t) (hK1 : ∀ t ∈ Icc a b, K (1, t) = P' t)
    (hKa : ∀ s ∈ Icc (0 : ℝ) 1, K (s, a) = L.shadow i a)
    (hKb : ∀ s ∈ Icc (0 : ℝ) 1, K (s, b) = L.shadow i b) :
    ∃ L' : SurfaceLink S, L.IsIsotopic L' ∧ H.IsGaussDiagramOf L' := by
  obtain ⟨γ, hγ, hiso, hsh, hord, htop, -⟩ := hL.exists_isIsotopic_of_topPiece i hA ha hab hb hB
    hlen up hclear habove hself hP' hper heq K hK hKW hK0 hK1 hKa hKb
  refine ⟨⟨L.numComponents, γ, hγ⟩, hiso, ?_⟩
  set L' : SurfaceLink S := ⟨L.numComponents, γ, hγ⟩
  -- outside the piece nothing has changed
  let Out : Fin L.numComponents × ℝ → Prop := fun p => p.1 = i → ∀ k : ℤ, p.2 + k ∉ Icc a b
  have hshadow : ∀ j t, L'.shadow j t = Function.update L.shadow i P' j t := hsh
  have hgerm : ∀ p : Fin L.numComponents × ℝ, Out p →
      L'.shadow p.1 =ᶠ[𝓝 p.2] L.shadow p.1 := by
    rintro ⟨j, t⟩ hp
    by_cases hj : j = i
    · subst hj
      have hopen : IsOpen {u : ℝ | ∀ k : ℤ, u + k ∉ Icc a b} := by
        have := (isClosed_setOf_exists_int_mem_Icc a b).isOpen_compl
        convert this using 1
        ext u
        simp
      filter_upwards [hopen.mem_nhds (hp rfl)] with u hu
      rw [hshadow, Function.update_self]
      set k := -⌊u - b⌋
      have hk : u + k ∈ Ico b (b + 1) := by
        simp only [k, Int.cast_neg]
        constructor <;> linarith [Int.floor_le (u - b), Int.lt_floor_add_one (u - b)]
      have hle : u + k ≤ a + 1 := by
        by_contra! hgt
        exact hu (k - 1) ⟨by push_cast; linarith, by push_cast; linarith [hk.2]⟩
      rw [← L.shadow_add_int j u k, ← heq _ ⟨hk.1, hle⟩]
      simpa using ((hper.int_mul k) u).symm
    · exact Eventually.of_forall fun u => by rw [hshadow, Function.update_of_ne hj]
  have hout : ∀ p, Out p → L'.shadow p.1 p.2 = L.shadow p.1 p.2 ∧
      L'.shadowVelocity p.1 p.2 = L.shadowVelocity p.1 p.2 := fun p hp =>
    ⟨(hgerm p hp).eq_of_nhds, by
      simp only [SurfaceLink.shadowVelocity, curveVelocity, (hgerm p hp).mfderiv_eq]
      rfl⟩
  have hOut : ∀ {p p' : Fin L.numComponents × ℝ}, SameParam p p' → Out p' → Out p := by
    rintro p p' ⟨h₁, k, hk⟩ hp' hi m hm
    exact hp' (h₁.symm.trans hi) (m - k) (by push_cast; convert hm using 1; linarith)
  have hAB : Icc a b ⊆ Icc A B := Icc_subset_Icc (by linarith) (by linarith)
  have hwide : ∀ c β, Out (v (c, β)) →
      (v (c, β)).1 = i → ∀ k : ℤ, (v (c, β)).2 + k ∉ Icc A B := fun c β ho hi k hk =>
    ho hi k (hclear _ hk ((hdouble _).2 ⟨(c, β), hi, k, rfl⟩))
  have hfun : L'.shadow i = P' := funext fun u => by rw [hshadow, Function.update_self]
  have hvel : ∀ {p : Fin L.numComponents × ℝ} {t : ℝ}, SameParam p (i, t) →
      L'.shadow p.1 p.2 = P' t ∧
        L'.shadowVelocity p.1 p.2 = (curveVelocity (𝓡 2) P' t : EuclideanSpace ℝ (Fin 2)) := by
    intro p t h
    rw [L'.shadow_eq_of_sameParam h, L'.shadowVelocity_eq_of_sameParam h]
    exact ⟨congrFun hfun t, by rw [SurfaceLink.shadowVelocity, hfun]⟩
  have hsame : ∀ {p q : Fin L.numComponents × ℝ}, SameParam p q → L.shadow p.1 p.2 =
      L.shadow q.1 q.2 := fun {p q} h => L.shadow_eq_of_sameParam h
  -- at an arrow from the piece the strands are transverse and the upper one is the piece
  have hpiece : ∀ {c}, ¬Out (w (c, true)) → Out (w (c, false)) ∧
      LinearIndependent ℝ ![L'.shadowVelocity (w (c, true)).1 (w (c, true)).2,
        L'.shadowVelocity (w (c, false)).1 (w (c, false)).2] := fun {c} hc => by
    rcases harrows c with ⟨c', -, hc'⟩ | ⟨t, -, hwt, hfar, -, hind, -⟩
    · exact absurd (hOut (hc' true).1 (hc' true).2) hc
    have ho : Out (w (c, false)) := fun hi k hk => hfar hi k (hAB hk)
    exact ⟨ho, by rwa [(hvel hwt).2, (hout _ ho).2]⟩
  -- in the piece a point meets only itself and the other strand of its arrow
  have hin : ∀ {p : Fin L.numComponents × ℝ}, ¬Out p → ∀ q : Fin L.numComponents × ℝ,
      L'.shadow q.1 q.2 = L'.shadow p.1 p.2 → SameParam q p ∨
        ∃ c, SameParam (w (c, true)) p ∧ SameParam (w (c, false)) q := by
    rintro ⟨j, t⟩ hp q hq
    simp only [Out, Classical.not_imp, not_forall, not_not] at hp
    obtain ⟨rfl, k, hk⟩ := hp
    have hk' : SameParam (j, t + k) (j, t) := ⟨rfl, -k, by push_cast; ring⟩
    refine (hnew _ hk q ?_).imp (fun h => h.trans hk') fun ⟨c, h, h'⟩ => ⟨c, h.trans hk', h'⟩
    rw [hshadow, hshadow, Function.update_self] at hq
    rw [hq]
    simpa using ((hper.int_mul k) t).symm
  have hgen : L'.IsGeneric := by
    refine ⟨fun j t => ?_, fun p q r hp hq hr hpq hpr => ?_, fun p q hp hq hne hpq => ?_⟩
    · by_cases ho : Out (j, t)
      · rw [(hout _ ho).2]
        exact hL.immersed j t
      · simp only [Out, Classical.not_imp, not_forall, not_not] at ho
        obtain ⟨rfl, k, hk⟩ := ho
        rw [SurfaceLink.shadowVelocity, hfun,
          ← SurfaceLink.curveVelocity_periodic hP' hper t k]
        exact himm _ hk
    · have key : ∀ {p q r : Fin L.numComponents × ℝ}, ¬Out p →
          L'.shadow p.1 p.2 = L'.shadow q.1 q.2 → L'.shadow p.1 p.2 = L'.shadow r.1 r.2 →
          SameParam p q ∨ SameParam p r ∨ SameParam q r := fun {p q r} hp hpq hpr => by
        rcases hin hp q hpq.symm with h | ⟨c, hc, hc'⟩
        · exact .inl h.symm
        rcases hin hp r hpr.symm with h | ⟨d, hd, hd'⟩
        · exact .inr (.inl h.symm)
        obtain rfl : c = d := congrArg Prod.fst (hFw.eq_of_sameParam _ _ (hc.trans hd.symm))
        exact .inr (.inr (hc'.symm.trans hd'))
      by_cases hpo : Out p
      · by_cases hqo : Out q
        · by_cases hro : Out r
          · exact hL.double p q r hp hq hr
              ((hout p hpo).1.symm.trans (hpq.trans (hout q hqo).1))
              ((hout p hpo).1.symm.trans (hpr.trans (hout r hro).1))
          · rcases key hro hpr.symm (hpr.symm.trans hpq) with h | h | h
            exacts [.inr (.inl (L.eq_of_sameParam_of_mem hp hr h.symm)),
              .inr (.inr (L.eq_of_sameParam_of_mem hq hr h.symm)),
              .inl (L.eq_of_sameParam_of_mem hp hq h)]
        · rcases key hqo hpq.symm (hpq.symm.trans hpr) with h | h | h
          exacts [.inl (L.eq_of_sameParam_of_mem hp hq h.symm),
            .inr (.inr (L.eq_of_sameParam_of_mem hq hr h)),
            .inr (.inl (L.eq_of_sameParam_of_mem hp hr h))]
      · exact (key hpo hpq hpr).imp (L.eq_of_sameParam_of_mem hp hq)
          (Or.imp (L.eq_of_sameParam_of_mem hp hr) (L.eq_of_sameParam_of_mem hq hr))
    · have hns : ¬SameParam p q := fun h => hne (L.eq_of_sameParam_of_mem hp hq h)
      have key : ∀ {p q : Fin L.numComponents × ℝ}, ¬Out p → ¬SameParam q p →
          L'.shadow q.1 q.2 = L'.shadow p.1 p.2 →
          LinearIndependent ℝ ![L'.shadowVelocity p.1 p.2, L'.shadowVelocity q.1 q.2] :=
        fun {p q} hp hne hqp => by
        obtain ⟨c, hc, hc'⟩ := (hin hp q hqp).resolve_left hne
        rw [← L'.shadowVelocity_eq_of_sameParam hc, ← L'.shadowVelocity_eq_of_sameParam hc']
        exact (hpiece fun h => hp (hOut hc.symm h)).2
      by_cases hpo : Out p
      · by_cases hqo : Out q
        · rw [(hout p hpo).2, (hout q hqo).2]
          exact hL.transverse p q hp hq hne
            ((hout p hpo).1.symm.trans (hpq.trans (hout q hqo).1))
        · exact LinearIndependent.pair_symm_iff.1 (key hqo hns hpq)
      · exact key hpo (fun h => hns h.symm) hpq.symm
  have harrow : ∀ c, L'.shadow (w (c, true)).1 (w (c, true)).2 =
        L'.shadow (w (c, false)).1 (w (c, false)).2 ∧
      L'.height (w (c, false)).1 (w (c, false)).2 < L'.height (w (c, true)).1 (w (c, true)).2 ∧
      (H.isPositive c = true ↔ IsPositiveFrame
        (S.orientation.orient (L'.shadow (w (c, true)).1 (w (c, true)).2))
        (planeFrame (L'.shadowVelocity (w (c, true)).1 (w (c, true)).2)
          (L'.shadowVelocity (w (c, false)).1 (w (c, false)).2))) := fun c => by
    have hh : ∀ {p q : Fin L.numComponents × ℝ}, SameParam p q →
        L'.height p.1 p.2 = L'.height q.1 q.2 := fun {p q} ⟨h₁, k, hk⟩ => by
      rw [hk, ← h₁, L'.height_add_int]
    rcases harrows c with ⟨c', hsign, hc'⟩ | ⟨t, ht, hwt, hfar, hsh', -, hsign⟩
    · obtain ⟨h₁, h₂, h₃⟩ := harr c'
      rw [L'.shadow_eq_of_sameParam (hc' true).1, L'.shadow_eq_of_sameParam (hc' false).1,
        L'.shadowVelocity_eq_of_sameParam (hc' true).1,
        L'.shadowVelocity_eq_of_sameParam (hc' false).1, hh (hc' true).1, hh (hc' false).1,
        (hout _ (hc' true).2).1, (hout _ (hc' false).2).1, (hout _ (hc' true).2).2,
        (hout _ (hc' false).2).2, hsign]
      exact ⟨h₁, (hord _ _ _ _ (hwide _ _ (hc' false).2) (hwide _ _ (hc' true).2)).2 h₂, h₃⟩
    · have ho : Out (w (c, false)) := fun hi k hk => hfar hi k (hAB hk)
      rw [(hvel hwt).1, (hvel hwt).2, (hout _ ho).1, (hout _ ho).2, hh hwt]
      exact ⟨hsh', htop t ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ _ hfar, hsign⟩
  refine isGaussDiagramOf_iff_followsParameters.2
    ⟨hgen, w, hFw, fun p => ⟨fun hp => ?_, ?_⟩, harrow⟩
  · obtain ⟨q, -, hne, hs⟩ := hp
    by_cases hpo : Out p
    · by_cases hqo : Out q
      · have hsL : L.shadow q.1 q.2 = L.shadow p.1 p.2 :=
          (hout q hqo).1.symm.trans (hs.trans (hout p hpo).1)
        obtain ⟨⟨c, β⟩, hx⟩ := (hdouble p).1 (L.isDoublePoint_of_shadow_eq hsL hne)
        have hne' : ¬SameParam (v (c, β)) (v (c, !β)) := fun h => by
          simpa using hF.eq_of_sameParam _ _ h
        have hshc : L.shadow (v (c, β)).1 (v (c, β)).2 =
            L.shadow (v (c, !β)).1 (v (c, !β)).2 := by
          cases β <;> [exact (harr c).1.symm; exact (harr c).1]
        have hqx : SameParam (v (c, !β)) q := by
          rcases hL.sameParam_or_of_shadow_eq hshc hne' (x := q) (hsL.trans (hsame hx).symm) with
            h | h
          · exact absurd (h.trans hx) hne
          · exact h.symm
        obtain ⟨d, hd⟩ := hkeep c fun β' => by
          rcases Bool.eq_or_eq_not β' β with rfl | rfl
          exacts [hOut hx hpo, hOut hqx hqo]
        exact ⟨(d, β), (hd β).trans hx⟩
      · obtain ⟨c, -, hc'⟩ := (hin hqo p hs.symm).resolve_left fun h => hne (SameParam.symm h)
        exact ⟨(c, false), hc'⟩
    · obtain ⟨c, hc, -⟩ := (hin hpo q hs).resolve_left hne
      exact ⟨(c, true), hc⟩
  · rintro ⟨⟨c, β⟩, hx⟩
    refine L'.isDoublePoint_congr hx
      (L'.isDoublePoint_of_shadow_eq (q := w (c, !β)) ?_ fun h => ?_)
    · cases β <;> [exact (harrow c).1; exact (harrow c).1.symm]
    · simpa using hFw.eq_of_sameParam (c, !β) (c, β) h

end GaussDiagram

end Canon
