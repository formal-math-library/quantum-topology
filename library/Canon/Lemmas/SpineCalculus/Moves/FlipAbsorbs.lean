/-
A 2–3 move beside a marked vertex is absorbed.
-/
import Canon.Lemmas.SpineCalculus.Moves.AdjustedStep
import Canon.Lemmas.SpineCalculus.Moves.Flip.Rename
import Canon.Lemmas.SpineCalculus.Moves.RerouteFlip
import Canon.Lemmas.SpineCalculus.Moves.Weights.FlipWeights

/-!
# Flips beside a marked vertex

A 2–3 move whose patch has the mark as an apex is a growing move. If the mark is one of the three
other vertices of the patch, either a face with which it is absorbed after the move is already
there before it, or a growing move after the move is one before it and commutes with it. If the
mark is no vertex of the patch, either it is absorbed at a face that the move keeps, or a growing
move avoids the patch and commutes, or a frontier side of the star leads into the patch.

## Main results

* `SpineCalculus.LinkedTriangulation.Marked.grow_of_apex`: the mark is an apex.
* `SpineCalculus.LinkedTriangulation.Marked.absorbs_of_equator`: another vertex of the patch.
* `SpineCalculus.LinkedTriangulation.Marked.absorbs_or_exists_frontier`: no vertex of it.
-/

open Finset Equiv Relation TuraevViro SpineCalculus.Flip

noncomputable section

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- Outside two names there are more than two. -/
theorem two_lt_card_compl {Q : Finset (Fin 5)} (hQ : Q.card = 2) : 2 < Qᶜ.card := by
  rw [card_compl, hQ]
  simp

namespace Marked

variable [PreconnectedSpace M] {P P' : Marked M} {Q : Finset (Fin 5)}

/-- Every mark reaches a state by growing and absorbing. -/
theorem exists_reaches : ∀ P : Marked M, ∃ x, Reaches Grow Red P x := by
  suffices h : ∀ (m : ℕ) (P : Marked M), P.outside = m → ∃ x, Reaches Grow Red P x from
    fun P => h _ P rfl
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro P hm
    by_cases hP : ∃ x, P.Red x
    · obtain ⟨x, hx⟩ := hP
      exact ⟨x, P, .refl, hx⟩
    · obtain ⟨Q, hQ⟩ := exists_grow (not_exists.1 hP)
      obtain ⟨x, hx⟩ := ih _ (hm ▸ hQ.outside_lt) Q rfl
      exact ⟨x, hx.of_desc (.single hQ)⟩

/-- A growing move is absorbed. -/
theorem Absorbs.of_grow {R : LinkedTriangulation M → LinkedTriangulation M → Prop}
    (h : Grow P P') : Absorbs R P P' := by
  obtain ⟨x, hx⟩ := exists_reaches P'
  exact Or.inl ⟨x, x, hx.of_desc (.single h), hx, .refl x⟩

variable (s : P.base.FlipSite Q) (ord : ↥Qᶜ → Perm (Fin 4))

omit [PreconnectedSpace M] in
/-- A 2–3 move with the mark as an apex is a growing move. -/
theorem grow_of_apex (hQ : Q.card = 2) (hb : P'.base = s.flip ord) (hm : P'.mark = P.mark)
    {d : ↥Q} (hd : s.nameVertex d = P.mark) : Grow P P' := by
  obtain ⟨X', m', hfree⟩ := P'
  dsimp only at hb hm
  subst hb hm
  obtain ⟨d, hdQ⟩ := d
  obtain ⟨e, he, hed⟩ := exists_mem_ne (show 1 < Q.card by omega) d
  obtain ⟨σ, h0, h1⟩ : ∃ σ : Perm (Fin 5), σ 0 = d ∧ σ 1 = e := by
    refine ⟨Equiv.swap 0 d * Equiv.swap 1 (Equiv.swap 0 d e), ?_, ?_⟩
    · have h : (0 : Fin 5) ≠ Equiv.swap 0 d e := fun h => hed ((Equiv.swap (0 : Fin 5) d).injective
        (h.symm.trans (Equiv.swap_apply_right 0 d).symm))
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne zero_ne_one h, Equiv.swap_apply_left]
    · rw [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
  have hQ' : Q = {d, e} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, hdQ, he])
    (by rw [card_pair hed.symm, hQ])).symm
  have hσ : ∀ v, σ v ∈ Q ↔ v ∈ poles := fun v => by
    simp only [hQ', mem_insert, mem_singleton, ← h0, ← h1, σ.injective.eq_iff]
  refine ⟨rfl, s.renamed σ hσ, FlipSite.renamedOrder σ hσ ord, ⟨?_, fun hmem => ?_⟩,
    ⟨s.carryingRenamed σ hσ ord⟩⟩
  · refine mem_vertexStar.2 ⟨place (σ 1) (s.order (FlipSite.oldPole σ hσ nearPole)) d, ?_⟩
    rw [← hd]
    exact s.cornerPoint_place (p := FlipSite.oldPole σ hσ nearPole) (fun h => hed (h1.symm.trans h))
  · obtain ⟨a, ha⟩ := mem_vertexStar.1 hmem
    rw [← hd] at ha
    exact name_ne _ _ a ((s.nameVertex_injective ((s.cornerPoint_tet _ a).symm.trans ha)).trans
      h0.symm)

omit [PreconnectedSpace M] in
/-- A face at the mark that a flip keeps absorbs it before and after the flip. -/
theorem absorbs_of_touch (hQ : Q.card = 2) (hb : P'.base = s.flip ord) (hm : P'.mark = P.mark)
    (c : P.base.Touch) (hc : c.point = P.mark)
    (h : ∀ p : ↥Q, s.tet p = c.tet → ∃ q ∈ Qᶜ, q ≠ name p (s.order p) c.fst ∧
      q ≠ name p (s.order p) c.mid ∧ q ≠ name p (s.order p) c.snd) :
    Absorbs (IsAdjusted IsStep) P P' := by
  obtain ⟨X', m', hfree⟩ := P'
  dsimp only at hb hm
  subst hb hm
  have hnr := s.toPatch.not_removed (two_lt_card_compl hQ)
  obtain ⟨c', hc', he⟩ := s.exists_reroute_flip ord c (hnr _) (hnr _) h
  exact .of_red ⟨c, hc, rfl⟩ ⟨c', hc'.trans hc, rfl⟩
    (.of_rel (Or.inl ⟨Q, s.rerouteSite c (hnr _) (hnr _), ord, hQ, ⟨he ▸ Carrying.refl _⟩⟩))

omit [PreconnectedSpace M] in
/-- A growing move apart from a flip commutes with it. -/
theorem absorbs_of_apart (hQ : Q.card = 2) (hb : P'.base = s.flip ord) (hm : P'.mark = P.mark)
    {S : Patch P.base.tri poles} (hS : IsGrowPatch P.base.quasiRegular P.mark S)
    (ha : S.IsApart s.toPatch) : Absorbs (IsAdjusted IsStep) P P' := by
  obtain ⟨X', m', hfree⟩ := P'
  dsimp only at hb hm
  subst hb hm
  have h₁ : IsGrowPatch (s.flip ord).quasiRegular P.mark
      (Patch.lift ord P.base.quasiRegular.1 s.nonempty s.nonempty_compl ha.symm) :=
    ⟨(inl_mem_vertexStar_flipped (hQ := s.nonempty_compl) _ _).2 hS.1,
      fun h => hS.2 ((inl_mem_vertexStar_flipped (hQ := s.nonempty_compl) _ _).1 h)⟩
  let o : ↥polesᶜ → Perm (Fin 4) := fun _ => 1
  let t : ((growSite hS).flip o).FlipSite Q :=
    { toPatch := Patch.lift o P.base.quasiRegular.1 (growSite hS).nonempty
        (growSite hS).nonempty_compl ha
      nonempty := s.nonempty
      nonempty_compl := s.nonempty_compl
      apex_ne := s.apex_ne
      notMem := fun e _ => Patch.not_removed _ (two_lt_card_compl hQ) e }
  obtain ⟨E⟩ := (growSite hS).nonempty_carrying_flip_flip s ha o ord t
    (growSite (X := s.flip ord) h₁) rfl rfl
  let P' : Marked M := ⟨s.flip ord, P.mark, hfree⟩
  exact Or.inr ⟨P.grown (growSite hS) o, P'.grown (growSite (X := s.flip ord) h₁) o,
    .single (P.grow_grown _ o hS), .single (P'.grow_grown _ o h₁),
    Or.inr ⟨.of_rel (Or.inl ⟨Q, t, ord, hQ, ⟨E⟩⟩), rfl⟩, (P.grow_grown _ o hS).outside_lt⟩

/-- A 2–3 move with the mark among the other three vertices of its patch is absorbed. -/
theorem absorbs_of_equator (hQ : Q.card = 2) (hb : P'.base = s.flip ord)
    (hm : P'.mark = P.mark) {a : ↥Qᶜ} (ha : s.nameVertex a = P.mark) :
    Absorbs (IsAdjusted IsStep) P P' := by
  obtain ⟨X', m', hfree⟩ := P'
  dsimp only at hb hm
  subst hb hm
  let P' : Marked M := ⟨s.flip ord, P.mark, hfree⟩
  by_cases hP' : ∃ y, P'.Red y
  · obtain ⟨-, c, hc, -⟩ := hP'
    obtain ⟨u, i, j, k, hij, hkj, hik, hfr, hL⟩ := c
    rcases u with u | q
    · have hmem := (s.mem_linkEdges_flip_iff ord
        (s.toPatch.edgeSet_flipped_inl ord P.base.quasiRegular.1 s.nonempty s.nonempty_compl u
          hik)).1 hL
      have hj : cornerPoint P.base.quasiRegular u.1 j = P.mark := hc
      exact absorbs_of_touch s ord hQ rfl rfl
        ⟨u.1, i, j, k, hij, hkj, hik, hj.symm ▸ P.isFree, hmem⟩ hj
        fun p hp => absurd ⟨p, hp⟩ u.2
    -- a face of a new tetrahedron misses an apex, so it lies on an outer side
    have hj : name q (ord q) j = a := s.nameVertex_injective
      (((s.cornerPoint_flip_inr ord q j).symm.trans hc).trans ha.symm)
    have hjQ : (a : Fin 5) ∉ Q := mem_compl.1 a.2
    have hik' := (name_injective (q : Fin 5) (ord q)).ne hik
    obtain ⟨p, hp, hpi, hpk⟩ : ∃ p ∈ Q, p ≠ name q (ord q) i ∧ p ≠ name q (ord q) k := by
      by_contra hall
      push Not at hall
      refine s.edgeOf_notMem_linkEdges_flip ord q hik' (name_ne _ _ _) (name_ne _ _ _)
        (fun p hp => ?_) (by rw [place_name, place_name]; exact hL)
      rw [mem_insert, mem_singleton]
      exact or_iff_not_imp_left.2 (hall p hp)
    have hpj : p ≠ name q (ord q) j := fun e => hjQ (hj ▸ e ▸ hp)
    let p' : ↥Q := ⟨p, hp⟩
    let f : Fin 4 → Fin 4 := fun x => place p' (s.order p') (name q (ord q) x)
    have hne : ∀ x y, p ≠ name q (ord q) x → p ≠ name q (ord q) y → x ≠ y → f x ≠ f y :=
      fun x y hx hy hxy e => hxy (name_injective _ _ (Patch.place_injOn hx.symm hy.symm e))
    have hmem : edgeOf P.base.tri (s.tet p') (f i) (f k) ∈ P.base.linkEdges := by
      refine (s.mem_linkEdges_flip_iff ord (s.toPatch.edgeSet_flipped_inr ord P.base.quasiRegular.1
        s.nonempty s.nonempty_compl p' q hik' hpi.symm hpk.symm (name_ne _ _ _)
        (name_ne _ _ _))).1 ?_
      rw [place_name, place_name]
      exact hL
    have hv : cornerPoint P.base.quasiRegular (s.tet p') (f j) = P.mark := by
      rw [← ha, ← hj]
      exact s.cornerPoint_place (p := p') hpj
    refine absorbs_of_touch s ord hQ rfl rfl ⟨s.tet p', f i, f j, f k, hne i j hpi hpj hij,
      hne k j hpk hpj hkj, hne i k hpi hpk hik, hv.symm ▸ P.isFree, hmem⟩ hv fun p₁ hp₁ => ?_
    obtain rfl : p₁ = p' := s.tet_injective hp₁
    refine ⟨q, q.2, ?_, ?_, ?_⟩
    all_goals
      show (q : Fin 5) ≠ name p' (s.order p') (f _)
      rw [name_place _ (by first | exact hpi.symm | exact hpj.symm | exact hpk.symm)]
      exact (name_ne _ _ _).symm
  · -- a frontier side after the flip with another target than the new tetrahedron off the mark
    have hnone : ∀ y, ¬ P'.Red y := not_exists.1 hP'
    obtain ⟨e, he⟩ := (s.flip ord).nonempty
    have haS : (Sum.inr a : s.toPatch.NewTet) ∉ vertexStar (s.flip ord).quasiRegular P.mark := by
      intro h
      obtain ⟨b, hb⟩ := mem_vertexStar.1 h
      exact name_ne _ _ b (s.nameVertex_injective
        (((s.cornerPoint_flip_inr ord a b).symm.trans hb).trans ha.symm))
    obtain ⟨⟨u, b⟩, hx, hne⟩ := exists_isFrontier_target_ne P'.vertexStar_nonempty
      (P'.notMem_edgeEnds he) (not_isTouchedAt hnone he) haS
    rcases u with u | q
    · rcases hy : (s.flipTri ord).neighbourSide (.inl u) b with ⟨u' | q, b'⟩
      · have hin : ¬ s.toPatch.IsInner (u.1, b) :=
          (Patch.Corresp.keep (X := s.toPatch) (ord := ord) u b).not_isInner
        obtain ⟨y, φ, hyφ⟩ := Patch.exists_corresp (ord := ord)
          (Patch.Corresp.not_isInner_neighbour
            (Patch.Corresp.keep (X := s.toPatch) (ord := ord) u b))
        have hg := (s.toPatch.glue_flipped ord P.base.quasiRegular.1 s.nonempty s.nonempty_compl
          (.outer (Patch.Corresp.keep (X := s.toPatch) (ord := ord) u b) hyφ)).1
        have hy' : y = (Sum.inl u', b') := hg.symm.trans hy
        subst hy'
        have hu' : (P.base.tri.neighbourSide u.1 b).1 = u'.1 := by
          generalize hz : P.base.tri.neighbourSide u.1 b = z at hyφ
          cases hyφ with
          | keep t c => rfl
        have hx' : IsFrontier P.base.quasiRegular P.mark (u.1, b) := by
          refine ⟨(inl_mem_vertexStar_flipped (hQ := s.nonempty_compl) _ u).1 hx.1,
            fun h => hx.2 ?_⟩
          show ((s.flipTri ord).neighbourSide (.inl u) b).1 ∈ _
          rw [hy]
          exact (inl_mem_vertexStar_flipped (hQ := s.nonempty_compl) _ u').2 (hu' ▸ h)
        refine absorbs_of_apart s ord hQ rfl rfl hx'.isGrowPatch fun p p₁ hp => ?_
        obtain rfl | rfl := eq_nearPole_or_farPole p
        · rw [tet_patchOfSide_nearPole] at hp
          exact u.2 ⟨p₁, hp.symm⟩
        · rw [tet_patchOfSide_farPole] at hp
          exact u'.2 ⟨p₁, hp.symm.trans hu'⟩
      · -- a new tetrahedron other than `a` is in the star
        refine absurd ?_ hx.2
        show ((s.flipTri ord).neighbourSide (.inl u) b).1 ∈ _
        rw [hy]
        have hqa : q ≠ a := fun h => hne (by
          show ((s.flipTri ord).neighbourSide (.inl u) b).1 = _
          rw [hy, h])
        refine mem_vertexStar.2 ⟨place q (ord q) a, ?_⟩
        exact (s.cornerPoint_flip_inr ord q _).trans
          (by rw [name_place _ (fun h => hqa (Subtype.ext h.symm)), ha])
    · -- the side of a new tetrahedron opposite the mark leads to `a`
      refine absurd ?_ hne
      have hqa : q ≠ a := fun h => haS (h ▸ hx.1)
      have hb : b = place q (ord q) a := by
        rw [← place_name (q : Fin 5) (ord q) b]
        exact congrArg _ (s.nameVertex_injective
          (((s.cornerPoint_flip_inr ord q b).symm.trans hx.corner_eq).trans ha.symm))
      rw [hb]
      exact congrArg Prod.fst (s.toPatch.glue_flipped ord P.base.quasiRegular.1 s.nonempty
        s.nonempty_compl (.inner q a hqa)).1

/-- A 2–3 move with the mark off its patch is absorbed, or a frontier side of the star of the mark
leads into the patch. -/
theorem absorbs_or_exists_frontier (hQ : Q.card = 2) (hb : P'.base = s.flip ord)
    (hm : P'.mark = P.mark) (hv : ∀ n, s.nameVertex n ≠ P.mark) :
    Absorbs (IsAdjusted IsStep) P P' ∨ ∃ x, IsFrontier P.base.quasiRegular P.mark x ∧
      ∃ p : ↥Q, (P.base.tri.neighbourSide x.1 x.2).1 = s.tet p := by
  have hoff : ∀ t a, cornerPoint P.base.quasiRegular t a = P.mark → t ∉ Set.range s.tet := by
    rintro t a h ⟨p, rfl⟩
    exact hv _ ((s.cornerPoint_tet p a).symm.trans h)
  by_cases hP : ∃ x, P.Red x
  · obtain ⟨-, c, hc, -⟩ := hP
    exact Or.inl (absorbs_of_touch s ord hQ hb hm c hc fun p hp =>
      absurd ⟨p, hp⟩ (hoff _ _ hc))
  obtain ⟨x, hx⟩ := exists_isFrontier (not_exists.1 hP)
  by_cases hp : ∃ p : ↥Q, (P.base.tri.neighbourSide x.1 x.2).1 = s.tet p
  · exact Or.inr ⟨x, hx, hp⟩
  refine Or.inl (absorbs_of_apart s ord hQ hb hm hx.isGrowPatch fun q p hq => ?_)
  obtain rfl | rfl := eq_nearPole_or_farPole q
  · rw [tet_patchOfSide_nearPole] at hq
    exact hoff _ _ hx.corner_eq ⟨p, hq.symm⟩
  · rw [tet_patchOfSide_farPole] at hq
    exact hp ⟨p, hq⟩

end Marked

end SpineCalculus.LinkedTriangulation

end
