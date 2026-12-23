/-
Chains and faces of a complex and of the one with plates in place of caps in it.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseContraction

/-!
# Faces over plates

With plates in place of parts that are caps the faces of a complex are the same: two lakes of the
complex with plates are of one face just when the darts over them are. So a chain outside the parts
stays one, and bounds the same faces.

## Main results

* `PatternedComplex.CollapseSetting.faceSetoid_liftDart_iff`.
* `PatternedComplex.CollapseSetting.isOuterChain_old_iff`, and likewise the ends, the faces and
  that the ends are apart.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting

open Equiv PlateData

variable {C : PatternedComplex} {D : C.PlateData} (S : C.CollapseSetting D) {k : Fin S.count}

/-- The faces of a part off its chain lie in faces of the complex. -/
theorem faceSetoid_emb (hcap : (S.part k).IsCap (S.out k) (S.lakes k))
    {x y : Fin (S.part k).size} (h : (S.part k).faceSetoid x y)
    (hx : (S.part k).IsOffChain (S.out k) x) :
    (S.part k).IsOffChain (S.out k) y ∧ S.face k x = S.face k y ∧
      C.faceSetoid (S.emb k x) (S.emb k y) := by
  suffices ∀ x y, (S.part k).faceSetoid x y →
      ((S.part k).IsOffChain (S.out k) x ↔ (S.part k).IsOffChain (S.out k) y) ∧
        ((S.part k).IsOffChain (S.out k) x →
          S.face k x = S.face k y ∧ C.faceSetoid (S.emb k x) (S.emb k y)) from
    ⟨(this x y h).1.1 hx, (this x y h).2 hx⟩
  intro x y h
  induction h with
  | rel a b hab =>
    refine ⟨and_congr (iff_of_true hab.1 hab.2.1) (not_congr
      (hcap.chain.mem_quadDarts_iff_of_faceSetoid (Relation.EqvGen.rel _ _ hab))), fun ha => ?_⟩
    have hka : C.kind (S.emb k a) = .lake := S.kind_emb_of_isOffChain ha
    rcases hab.2.2 with rfl | ⟨hu, rfl⟩
    · exact ⟨((S.shape k).face_next a ha).symm, by rw [S.emb_next]; exact faceSetoid_next hka⟩
    · obtain ⟨hb, hf⟩ := (S.shape k).face_mate a ha hu
      have he := S.boundaryMate_emb ha.2 (by rw [ha.1]; exact nofun) hb.2
      refine ⟨hf.symm, ?_⟩
      rw [← he]
      exact faceSetoid_boundaryMate hka (he ▸ S.kind_emb_of_isOffChain hb)
        ((S.mark_emb k a ha hb).symm.trans hu)
  | refl => exact ⟨Iff.rfl, fun _ => ⟨rfl, Setoid.refl' _ _⟩⟩
  | symm a b _ ih =>
    exact ⟨ih.1.symm, fun hb => ⟨(ih.2 (ih.1.2 hb)).1.symm,
      Setoid.symm' _ (ih.2 (ih.1.2 hb)).2⟩⟩
  | trans a b c _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun ha => ⟨(ih.2 ha).1.trans (ih'.2 (ih.1.1 ha)).1,
      Setoid.trans' _ (ih.2 ha).2 (ih'.2 (ih.1.1 ha)).2⟩⟩

/-- Off its chain the faces of a part are those of the plate. -/
theorem faceSetoid_part_of_face_eq (hcap : (S.part k).IsCap (S.out k) (S.lakes k))
    {x y : Fin (S.part k).size} (hx : (S.part k).IsOffChain (S.out k) x)
    (hy : (S.part k).IsOffChain (S.out k) y) (h : S.face k x = S.face k y) :
    (S.part k).faceSetoid x y := by
  obtain ⟨hhead, hlast⟩ := S.head_last k
  obtain ⟨-, hall, -⟩ := hcap.faces _ hhead _ hlast
  set a := (S.out k)[0]'(S.length_pos k)
  set z := (S.out k)[(S.out k).length - 1]'(Nat.sub_one_lt_of_lt (S.length_pos k))
  obtain ⟨p, hp, hpx⟩ := hall x hx.1
  obtain ⟨q, hq, hqy⟩ := hall y hy.1
  obtain ⟨hp', hpf, -⟩ := S.faceSetoid_emb hcap (Setoid.symm' _ hpx) hx
  obtain ⟨hq', hqf, -⟩ := S.faceSetoid_emb hcap (Setoid.symm' _ hqy) hy
  suffices p = q from Setoid.trans' _ (Setoid.symm' _ hpx) (this ▸ hqy)
  have ha : a ∈ (S.part k).quadDarts (S.out k) :=
    mem_quadDarts.2 ⟨a, List.getElem_mem _, .inl rfl⟩
  obtain ⟨⟨-, h0⟩, -, h1⟩ := (S.shape k).face_ends a (List.getElem_mem _)
  have hne : p ≠ a ∧ q ≠ a := ⟨fun e => hp'.2 (e ▸ ha), fun e => hq'.2 (e ▸ ha)⟩
  rw [hpf, hqf] at h
  rcases (by decide : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2) (S.lakes k) with e | e | e
  all_goals
    rw [e] at hp hq
    simp [capFaces, -PatternedComplex.next_apply, hne.1, hne.2] at hp hq
  · rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp_all
  all_goals
    obtain ⟨⟨-, hA⟩, -, hZ⟩ :=
      (S.shape k).face_seams (by rw [e]; decide) a hhead z hlast
    simp [e, firstSide, -PatternedComplex.next_apply] at hA
  · rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> simp_all
  · rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> simp_all

/-- **A face of a part is one face**: its lakes with one face of the plate are together. -/
theorem faceSetoid_of_face_eq (hcap : (S.part k).IsCap (S.out k) (S.lakes k))
    {x y : Fin (S.part k).size} (hx : (S.part k).IsOffChain (S.out k) x)
    (hy : (S.part k).IsOffChain (S.out k) y) (h : S.face k x = S.face k y) :
    C.faceSetoid (S.emb k x) (S.emb k y) :=
  (S.faceSetoid_emb hcap (S.faceSetoid_part_of_face_eq hcap hx hy h) hx).2.2

/-- Over the dart of a face lies a dart of it. -/
theorem exists_liftDart_faceDart {A : Fin 4} (hA : (A : ℕ) < S.lakes k + 2) :
    ∃ r, (S.part k).IsOffChain (S.out k) r ∧ S.face k r = A ∧
      S.liftDart (S.faceDart k A) = S.emb k r := by
  have hn := S.length_pos k
  have hlen : S.len k = (S.out k).length + S.lakes k := rfl
  obtain ⟨⟨h0, f0⟩, h1, f1⟩ := (S.shape k).face_ends _ (List.getElem_mem (l := S.out k) hn)
  by_cases e0 : A = 0
  · refine ⟨_, h0, f0.trans e0.symm, ?_⟩
    rw [faceDart, if_pos e0, S.liftDart_coverDart k (by omega), coverLift, dif_pos hn, cond_false]
  by_cases e1 : A = 1
  · refine ⟨_, h1, f1.trans e1.symm, ?_⟩
    rw [faceDart, if_neg e0, if_pos e1, S.liftDart_coverDart k (by omega), coverLift, dif_pos hn,
      cond_true]
  have hA2 : 2 ≤ (A : ℕ) := by
    have h₀ : (A : ℕ) ≠ 0 := fun e => e0 (Fin.ext e)
    have h₁ : (A : ℕ) ≠ 1 := fun e => e1 (Fin.ext e)
    omega
  have hline : IsPlateLine (S.lakes k) A 0 := ⟨e0, fun h => by omega, hA, by simp⟩
  obtain ⟨-, ⟨hs, hf⟩, -⟩ := (S.shape k).seg_spec _ _ hline
  refine ⟨_, hs, hf, ?_⟩
  rw [faceDart, if_neg e0, if_neg e1, S.liftDart_sideDart k (by omega)]
  have hside : S.sideFace k ((S.out k).length + (A - 2 : ℕ)) = A := by
    unfold sideFace
    have := A.isLt
    split_ifs with h <;> apply Fin.ext <;> simp <;> omega
  simp [sideLift, hside]

/-- The place of a lake is a lake. -/
theorem kind_place {d : Fin C.size} (hk : C.kind d = .lake) :
    (C.plated D).kind (S.place d) = .lake := by
  by_cases hd : d ∈ D.kept
  · rw [place, S.byPart_of_mem _ _ hd, S.kind_old hd, hk]
  obtain ⟨k, x, rfl⟩ := S.exists_emb hd
  have hq : x ∉ (S.part k).quadDarts (S.out k) := fun hq => by
    rw [(S.chain_dart k hq).1] at hk
    exact RegionKind.noConfusion hk
  have hlt := (S.shape k).face_lt x ⟨(S.kind_emb k x hq).trans hk, hq⟩
  rw [place, byPart_emb, faceDart]
  split_ifs with h₀ h₁
  · simp [coverDart, plateKind]
  · simp [coverDart, plateKind]
  · have hA : 2 ≤ (S.face k x : ℕ) := by
      have h₂ : (S.face k x : ℕ) ≠ 0 := fun e => h₀ (Fin.ext e)
      have h₃ : (S.face k x : ℕ) ≠ 1 := fun e => h₁ (Fin.ext e)
      omega
    simp [sideDart, plateKind,
      S.side_index_none k ((S.out k).length + (S.face k x - 2 : ℕ)) (by omega) (by omega)]

/-- Faces go into faces. -/
theorem faceSetoid_place {x y : Fin C.size} (h : C.faceSetoid x y) :
    (C.plated D).faceSetoid (S.place x) (S.place y) := by
  induction h with
  | rel d e hde =>
    obtain ⟨hd, he, rfl | ⟨hu, rfl⟩⟩ := hde
    · exact faceSetoid_of_sameRegion (S.kind_place hd) (S.contraction.place_next d hd)
    · cases hk : S.keep d
      · exact faceSetoid_of_sameRegion (S.kind_place hd) (S.contraction.place_mate d hd hk)
      · have hi := S.contraction.kind_image d hd hk
        obtain ⟨hk', hm⟩ := S.contraction.image_mate d hd hk
        have hi' := S.contraction.kind_image _ he hk'
        refine Setoid.trans' _
          (faceSetoid_of_sameRegion (S.kind_place hd) (S.contraction.place_image d hd hk))
          (Setoid.trans' _ ?_ (Setoid.symm' _
            (faceSetoid_of_sameRegion (S.kind_place he) (S.contraction.place_image _ he hk'))))
        rw [hm] at hi' ⊢
        exact faceSetoid_boundaryMate hi hi' ((S.contraction.mark_image d hd hk).trans hu)
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

variable (hcap : ∀ k, (S.part k).IsCap (S.out k) (S.lakes k))
include hcap

/-- The dart across from the one over a lake's mate is in the face over the lake. -/
theorem faceSetoid_mate_liftDart {e : Fin (C.plated D).size}
    (he : (C.plated D).kind e = .lake) :
    C.faceSetoid (S.liftDart e) (C.boundaryMate (S.liftDart ((C.plated D).boundaryMate e))) := by
  have he' : (C.plated D).kind e ≠ .glued := by rw [he]; exact nofun
  rcases S.liftDart_cases he' with ⟨hv, ho⟩ | ⟨k, A, B, hl, rfl, e'⟩
  · obtain ⟨hv', ho'⟩ := S.boundaryMate_outside hv
    rw [ho] at ho'
    rw [ho', S.liftDart_outside hv', boundaryMate_boundaryMate]
  · have hl' : IsPlateLine (S.lakes k) B A :=
      ⟨hl.1.symm, fun e => hl.2.1 ⟨e.2, e.1⟩, hl.2.2.2, hl.2.2.1⟩
    obtain ⟨-, ⟨hs, hA⟩, -⟩ := (S.shape k).seg_spec _ _ hl
    obtain ⟨-, ⟨hs', -⟩, hm, hA'⟩ := (S.shape k).seg_spec _ _ hl'
    rw [e', S.boundaryMate_lineDart k hl, S.liftDart_lineDart hl',
      S.boundaryMate_emb hs'.2 (by rw [hs'.1]; exact nofun) hm.2]
    exact S.faceSetoid_of_face_eq (hcap k) hs hm (hA.trans hA'.symm)

/-- The dart over the place of a lake is in its face. -/
theorem faceSetoid_liftDart_place {d : Fin C.size} (hk : C.kind d = .lake) :
    C.faceSetoid (S.liftDart (S.place d)) d := by
  by_cases hd : d ∈ D.kept
  · rw [place, S.byPart_of_mem _ _ hd, S.liftDart_old hd]
  obtain ⟨k, x, rfl⟩ := S.exists_emb hd
  have hq : x ∉ (S.part k).quadDarts (S.out k) := fun hq => by
    rw [(S.chain_dart k hq).1] at hk
    exact RegionKind.noConfusion hk
  have hx : (S.part k).IsOffChain (S.out k) x := ⟨(S.kind_emb k x hq).trans hk, hq⟩
  obtain ⟨r, hr, hf, e⟩ := S.exists_liftDart_faceDart ((S.shape k).face_lt x hx)
  rw [place, byPart_emb, e]
  exact S.faceSetoid_of_face_eq (hcap k) hr hx hf

/-- **The faces with plates are those over them.** -/
theorem faceSetoid_liftDart_iff {e f : Fin (C.plated D).size}
    (he : (C.plated D).kind e = .lake) (hf : (C.plated D).kind f = .lake) :
    C.faceSetoid (S.liftDart e) (S.liftDart f) ↔ (C.plated D).faceSetoid e f := by
  constructor
  · intro h
    have up : ∀ {g}, (C.plated D).kind g = .lake →
        (C.plated D).faceSetoid (S.place (S.liftDart g)) g := fun {g} hg => by
      have hg' : (C.plated D).kind g ≠ .glued := by rw [hg]; exact nofun
      have hl := (S.kind_liftDart hg').trans hg
      obtain ⟨hk, hi⟩ : S.keep (S.liftDart g) = true ∧ S.image (S.liftDart g) = g := by
        rcases S.liftDart_cases hg' with ⟨hv, ho⟩ | ⟨k, A, B, hl', el, e'⟩
        · exact ⟨S.keep_eq_true.2 (.inl hv), by rw [image, if_pos hv, ho]⟩
        · obtain ⟨-, ⟨hs, hA⟩, hs', hB⟩ := (S.shape k).seg_spec _ _ hl'
          exact ⟨e' ▸ S.keep_eq_true.2 (.inr (S.seg_inner hl').2),
            by rw [e', S.image_of_isInner hs hs', hA, hB, el]⟩
      have hr := S.contraction.place_image _ hl hk
      rw [show S.contraction.image (S.liftDart g) = g from hi] at hr
      exact faceSetoid_of_sameRegion (S.kind_place hl) hr
    exact Setoid.trans' _ (Setoid.symm' _ (up he))
      (Setoid.trans' _ (S.faceSetoid_place h) (up hf))
  · intro h
    clear he hf
    induction h with
    | rel a b hab =>
      obtain ⟨ha, hb, rfl | ⟨hu, rfl⟩⟩ := hab
      · have ha' : (C.plated D).kind a ≠ .glued := by rw [ha]; exact nofun
        obtain ⟨n, hn, e', hfree⟩ := S.turn_liftDart (kind_boundaryMate_ne ha')
        rw [turn_apply, boundaryMate_boundaryMate] at e'
        rw [← e']
        have h₀ := S.faceSetoid_mate_liftDart hcap ha
        refine Setoid.trans' _ h₀ ?_
        have hk₀ : C.kind (C.boundaryMate (S.liftDart ((C.plated D).boundaryMate a))) = .lake :=
          (kind_lake_iff_of_faceSetoid h₀).1 ((S.kind_liftDart ha').trans ha)
        clear e' h₀
        induction n with
        | zero => omega
        | succ n ih =>
          rcases Nat.eq_zero_or_pos n with rfl | hpos
          · rw [zero_add, pow_one, turn_apply]
            exact faceSetoid_next hk₀
          · obtain ⟨⟨k, x, hx, hm, e⟩, hu⟩ := hfree n hpos (Nat.lt_succ_self n)
            refine Setoid.trans' _ (ih hpos fun i h₁ h₂ => hfree i h₁ (by omega)) ?_
            rw [pow_succ', Perm.mul_apply, turn_apply, ← e]
            have hk := S.kind_emb_of_isOffChain hm
            rw [← S.boundaryMate_emb hx.2 (by rw [hx.1]; exact nofun) hm.2] at hk
            exact Setoid.trans' _ (faceSetoid_boundaryMate (S.kind_emb_of_isOffChain hx) hk
              (e ▸ hu)) (faceSetoid_next hk)
      · have ha' : (C.plated D).kind a ≠ .glued := by rw [ha]; exact nofun
        obtain ⟨hv, ho⟩ := S.isVisible_liftDart ha' hu
        obtain ⟨hv', ho'⟩ := S.boundaryMate_outside hv
        rw [ho] at ho'
        rw [ho', S.liftDart_outside hv']
        refine faceSetoid_boundaryMate ((S.kind_liftDart ha').trans ha) ?_
          ((S.mark_liftDart ha').trans hu)
        rw [← S.kind_outside hv', ← ho', hb]
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

omit hcap

variable {out : List (Fin C.size)} {lakes : Fin 3}

/-- Outside the parts one dart is across from another as with plates. -/
theorem boundaryMate_old_eq_iff {x y : Fin C.size} (hx : x ∈ D.kept) (hy : y ∈ D.kept)
    (hkx : C.kind x ≠ .glued) (hky : C.kind y ≠ .glued) :
    (C.plated D).boundaryMate (S.old x) = S.old y ↔ C.boundaryMate x = y := by
  obtain ⟨hv, ho⟩ := S.boundaryMate_outside (d := x) ⟨hkx, .inl hx⟩
  rw [← S.outside_of_mem hx, ho, ← S.outside_of_mem hy]
  exact ⟨S.outside_inj hv ⟨hky, .inl hy⟩, fun e => e ▸ rfl⟩

/-- **A chain outside the parts is one with plates just when it is one.** -/
theorem isOuterChain_old_iff (hout : ∀ o ∈ out, o ∈ D.kept) {closed : Bool} :
    (C.plated D).IsOuterChain (out.map S.old) closed ↔ C.IsOuterChain out closed := by
  have hn : ∀ {o}, o ∈ D.kept → (C.plated D).next (S.old o) = S.old (C.next o) ∧
      (C.plated D).next ((C.plated D).next (S.old o)) = S.old (C.next (C.next o)) ∧
      (C.plated D).next ((C.plated D).next ((C.plated D).next (S.old o))) =
        S.old (C.next (C.next (C.next o))) := fun {o} h => by
    refine ⟨S.next_old h, ?_, ?_⟩
    · rw [S.next_old h, S.next_old (D.next_mem h)]
    · rw [S.next_old h, S.next_old (D.next_mem h), S.next_old (D.next_mem (D.next_mem h))]
  have hflat : (out.map S.old).flatMap (fun o => [o, (C.plated D).next o,
      (C.plated D).next ((C.plated D).next o),
      (C.plated D).next ((C.plated D).next ((C.plated D).next o))]) =
      (out.flatMap fun o => [o, C.next o, C.next (C.next o), C.next (C.next (C.next o))]).map
        S.old := by
    rw [List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun o ho => ?_
    have h := hout o ho
    simp only [List.map_cons, List.map_nil, S.next_old h, S.next_old (D.next_mem h),
      S.next_old (D.next_mem (D.next_mem h))]
  have hinj : ∀ x ∈ out.flatMap (fun o =>
      [o, C.next o, C.next (C.next o), C.next (C.next (C.next o))]), x ∈ D.kept := fun x hx => by
    obtain ⟨o, ho, hx⟩ := List.mem_flatMap.1 hx
    have h := hout o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [h, D.next_mem h, D.next_mem (D.next_mem h), D.next_mem (D.next_mem (D.next_mem h))]
  have hne : ∀ {o}, o ∈ D.kept → C.kind o = .lake → ∀ {x}, C.kind x = C.kind o →
      C.kind x ≠ .glued := fun _ hk _ e => by rw [e, hk]; exact nofun
  have hkn : ∀ o, C.kind (C.next o) = C.kind o := fun o => by
    rw [PatternedComplex.next_apply, C.kind_next]
  have hkind : (∀ o ∈ out.map S.old, (C.plated D).kind o = .lake) ↔
      ∀ o ∈ out, C.kind o = .lake :=
    List.forall_mem_map.trans (forall₂_congr fun o ho => by rw [S.kind_old (hout o ho)])
  have hzip : (out.map S.old).zip (out.map S.old).tail =
      (out.zip out.tail).map (Prod.map S.old S.old) := by rw [← List.map_tail, List.zip_map]
  have hpair : (∀ o ∈ out, C.kind o = .lake) → ∀ {a z}, a ∈ out → z ∈ out →
      ((C.plated D).mark ((C.plated D).next (S.old a)) = C.mark (C.next a) ∧
        (C.plated D).mark ((C.plated D).next ((C.plated D).next ((C.plated D).next (S.old z)))) =
          C.mark (C.next (C.next (C.next z))) ∧
        ((C.plated D).boundaryMate ((C.plated D).next ((C.plated D).next
            ((C.plated D).next (S.old z)))) = (C.plated D).next (S.old a) ↔
          C.boundaryMate (C.next (C.next (C.next z))) = C.next a)) := by
    intro hk a z ha hz
    have hza := D.next_mem (D.next_mem (D.next_mem (hout z hz)))
    rw [(hn (hout a ha)).1, (hn (hout z hz)).2.2, S.mark_old hza,
      S.mark_old (D.next_mem (hout a ha))]
    refine ⟨rfl, rfl, S.boundaryMate_old_eq_iff hza (D.next_mem (hout a ha)) ?_ ?_⟩
    · exact hne (hout z hz) (hk z hz) (by rw [hkn, hkn, hkn])
    · exact hne (hout a ha) (hk a ha) (hkn a)
  have hmem : ∀ p ∈ out.zip out.tail, p.1 ∈ out ∧ p.2 ∈ out := fun p hp =>
    ⟨(List.of_mem_zip hp).1, List.mem_of_mem_tail (List.of_mem_zip hp).2⟩
  constructor
  · intro h
    have hk := hkind.1 h.kind
    refine ⟨fun e => h.ne_nil (by rw [e]; rfl), List.Nodup.of_map _ (hflat ▸ h.nodup), hk,
      fun o ho => ?_, fun o ho => ?_, fun p hp => ?_, fun a ha z hz => ?_⟩
    · have := h.rim _ (List.mem_map.2 ⟨o, ho, rfl⟩)
      rw [(hn (hout o ho)).2.2, S.next_old (D.next_mem (D.next_mem (D.next_mem (hout o ho))))]
        at this
      exact S.old_inj (D.next_mem (D.next_mem (D.next_mem (D.next_mem (hout o ho))))) (hout o ho)
        this
    · have := h.mark_ends _ (List.mem_map.2 ⟨o, ho, rfl⟩)
      rwa [S.mark_old (hout o ho), (hn (hout o ho)).2.1,
        S.mark_old (D.next_mem (D.next_mem (hout o ho)))] at this
    · obtain ⟨h₁, h₂⟩ := hmem p hp
      obtain ⟨e₁, -, e₃⟩ := hpair hk h₂ h₁
      have := h.follows (Prod.map S.old S.old p) (hzip ▸ List.mem_map.2 ⟨p, hp, rfl⟩)
      exact ⟨e₁ ▸ this.1, e₃.1 this.2⟩
    · obtain ⟨e₁, e₂, e₃⟩ := hpair hk (List.mem_of_mem_head? ha) (List.mem_of_mem_getLast? hz)
      have := h.ends (S.old a) (by simp only [List.head?_map, Option.mem_def] at ha ⊢; simp [ha])
        (S.old z) (by simp only [List.getLast?_map, Option.mem_def] at hz ⊢; simp [hz])
      cases closed
      · exact ⟨e₁ ▸ this.1, e₂ ▸ this.2⟩
      · exact ⟨e₁ ▸ this.1, e₃.1 this.2⟩
  · intro h
    refine ⟨by simpa using h.ne_nil, hflat ▸ h.nodup.map_on
        (fun x hx y hy => S.old_inj (hinj x hx) (hinj y hy)), hkind.2 h.kind,
      List.forall_mem_map.2 fun o ho => ?_, List.forall_mem_map.2 fun o ho => ?_,
      hzip ▸ List.forall_mem_map.2 fun p hp => ?_, fun a ha z hz => ?_⟩
    · rw [(hn (hout o ho)).2.2, S.next_old (D.next_mem (D.next_mem (D.next_mem (hout o ho)))),
        h.rim o ho]
    · rw [S.mark_old (hout o ho), (hn (hout o ho)).2.1,
        S.mark_old (D.next_mem (D.next_mem (hout o ho)))]
      exact h.mark_ends o ho
    · obtain ⟨h₁, h₂⟩ := hmem p hp
      obtain ⟨e₁, -, e₃⟩ := hpair h.kind h₂ h₁
      exact ⟨e₁.trans (h.follows p hp).1, e₃.2 (h.follows p hp).2⟩
    · simp only [List.head?_map, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff]
        at ha hz
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨z, hz, rfl⟩ := hz
      obtain ⟨e₁, e₂, e₃⟩ := hpair h.kind (List.mem_of_mem_head? ha) (List.mem_of_mem_getLast? hz)
      have := h.ends a ha z hz
      cases closed
      · exact ⟨e₁.trans this.1, e₂.trans this.2⟩
      · exact ⟨e₁.trans this.1, e₃.2 this.2⟩

include S in
/-- **Lakes meet lakes with plates just when they do without.** -/
theorem forall_kind_mate_iff :
    (∀ e, (C.plated D).kind e = .lake → (C.plated D).kind ((C.plated D).boundaryMate e) = .lake) ↔
      ∀ d, C.kind d = .lake → C.kind (C.boundaryMate d) = .lake := by
  constructor
  · intro h d hk
    rcases S.isVisible_or_isInner hk with hv | ⟨k, x, hx, hm, rfl⟩
    · obtain ⟨hv', ho⟩ := S.boundaryMate_outside hv
      rw [← S.kind_outside hv', ← ho]
      exact h _ ((S.kind_outside hv).trans hk)
    · rw [S.boundaryMate_emb hx.2 (by rw [hx.1]; exact nofun) hm.2]
      exact S.kind_emb_of_isOffChain hm
  · intro h e he
    rcases S.liftDart_cases (e := e) (by rw [he]; exact nofun) with
      ⟨hv, ho⟩ | ⟨k, A, B, hl, rfl, -⟩
    · obtain ⟨hv', ho'⟩ := S.boundaryMate_outside hv
      rw [ho] at ho'
      rw [ho', S.kind_outside hv']
      exact h _ (by rw [S.kind_liftDart (by rw [he]; exact nofun), he])
    · rw [S.boundaryMate_lineDart k hl]
      exact (S.lineDart_spec k
        ⟨hl.1.symm, fun e => hl.2.1 ⟨e.2, e.1⟩, hl.2.2.2, hl.2.2.1⟩).1

variable (hcap : ∀ k, (S.part k).IsCap (S.out k) (S.lakes k)) (hout : ∀ o ∈ out, o ∈ D.kept)
  (hkind : ∀ o ∈ out, C.kind o = .lake)
  (hml : ∀ d, C.kind d = .lake → C.kind (C.boundaryMate d) = .lake)

include hml in
/-- The darts across from kept lakes. -/
theorem mate_old {o : Fin C.size} (ho : o ∈ D.kept) (hk : C.kind o = .lake) :
    S.liftDart ((C.plated D).boundaryMate (S.old o)) = C.boundaryMate o ∧
      (C.plated D).kind ((C.plated D).boundaryMate (S.old o)) = .lake := by
  obtain ⟨hv, e⟩ := S.boundaryMate_outside (d := o) ⟨by rw [hk]; exact nofun, .inl ho⟩
  rw [← S.outside_of_mem ho, e, S.kind_outside hv, S.liftDart_outside hv]
  exact ⟨rfl, hml o hk⟩

include hcap hout hkind hml

/-- **The ends of a chain are in one face each with plates just when they are.** -/
theorem ends_old_iff :
    (∀ a ∈ (out.map S.old).head?, ∀ o ∈ out.map S.old,
      (C.plated D).faceSetoid ((C.plated D).boundaryMate a) ((C.plated D).boundaryMate o) ∧
        (C.plated D).faceSetoid
          ((C.plated D).boundaryMate ((C.plated D).next ((C.plated D).next a)))
          ((C.plated D).boundaryMate ((C.plated D).next ((C.plated D).next o)))) ↔
      ∀ a ∈ out.head?, ∀ o ∈ out, C.faceSetoid (C.boundaryMate a) (C.boundaryMate o) ∧
        C.faceSetoid (C.boundaryMate (C.next (C.next a)))
          (C.boundaryMate (C.next (C.next o))) := by
  have hk₂ : ∀ o ∈ out, C.kind (C.next (C.next o)) = .lake := fun o ho => by
    simp [C.kind_next, hkind o ho]
  have key : ∀ {x y}, x ∈ D.kept → y ∈ D.kept → C.kind x = .lake → C.kind y = .lake →
      ((C.plated D).faceSetoid ((C.plated D).boundaryMate (S.old x))
          ((C.plated D).boundaryMate (S.old y)) ↔
        C.faceSetoid (C.boundaryMate x) (C.boundaryMate y)) := fun hx hy hkx hky => by
    obtain ⟨e₁, k₁⟩ := S.mate_old hml hx hkx
    obtain ⟨e₂, k₂⟩ := S.mate_old hml hy hky
    rw [← S.faceSetoid_liftDart_iff hcap k₁ k₂, e₁, e₂]
  simp only [List.head?_map, Option.mem_def, Option.map_eq_some_iff, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, List.forall_mem_map]
  refine forall₂_congr fun a ha => forall₂_congr fun o ho => ?_
  have ham := List.mem_of_mem_head? ha
  have hk := fun o ho => D.next_mem (hout o ho)
  rw [key (hout a ham) (hout o ho) (hkind a ham) (hkind o ho),
    S.next_old (hout a ham), S.next_old (hk a ham), S.next_old (hout o ho), S.next_old (hk o ho),
    key (D.next_mem (hk a ham)) (D.next_mem (hk o ho)) (hk₂ a ham) (hk₂ o ho)]

omit hcap in
/-- The faces named at a chain are over those named with plates. -/
theorem capFaces_old {a z : Fin C.size} (ha : a ∈ out) (hz : z ∈ out) :
    ((C.plated D).capFaces (S.old a) (S.old z) lakes).map S.liftDart = C.capFaces a z lakes ∧
      ∀ e ∈ (C.plated D).capFaces (S.old a) (S.old z) lakes, (C.plated D).kind e = .lake := by
  have hka := hkind a ha
  have h0 := hout a ha
  have hz0 := hout z hz
  obtain ⟨e₀, k₀⟩ := S.mate_old hml h0 hka
  obtain ⟨e₁, k₁⟩ := S.mate_old hml (D.next_mem h0) (by simp [C.kind_next, hka])
  obtain ⟨e₂, k₂⟩ := S.mate_old hml (D.next_mem (D.next_mem h0)) (by simp [C.kind_next, hka])
  obtain ⟨e₃, k₃⟩ := S.mate_old hml (D.next_mem (D.next_mem (D.next_mem hz0)))
    (by simp [C.kind_next, hkind z hz])
  have hk := (S.kind_old h0).trans hka
  rcases (by decide : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2) lakes with rfl | rfl | rfl <;>
    simp [-PatternedComplex.next_apply, capFaces, S.next_old h0, S.next_old (D.next_mem h0),
      S.next_old hz0, S.next_old (D.next_mem hz0), S.next_old (D.next_mem (D.next_mem hz0)),
      e₀, k₀, e₁, k₁, e₂, k₂, e₃, k₃, S.liftDart_old h0, hk]

/-- **The faces at a chain are those of a plate with plates just when they are.** -/
theorem faces_old_iff :
    (∀ a ∈ (out.map S.old).head?, ∀ z ∈ (out.map S.old).getLast?,
      ((C.plated D).capFaces a z lakes).Pairwise (fun x y => ¬ (C.plated D).faceSetoid x y) ∧
        (∀ d, (C.plated D).kind d = .lake →
          ∃ x ∈ (C.plated D).capFaces a z lakes, (C.plated D).faceSetoid x d) ∧
        (lakes = 1 → (C.plated D).faceSetoid ((C.plated D).boundaryMate ((C.plated D).next a))
          ((C.plated D).boundaryMate
            ((C.plated D).next ((C.plated D).next ((C.plated D).next z)))))) ↔
      ∀ a ∈ out.head?, ∀ z ∈ out.getLast?,
        (C.capFaces a z lakes).Pairwise (fun x y => ¬ C.faceSetoid x y) ∧
          (∀ d, C.kind d = .lake → ∃ x ∈ C.capFaces a z lakes, C.faceSetoid x d) ∧
          (lakes = 1 → C.faceSetoid (C.boundaryMate (C.next a))
            (C.boundaryMate (C.next (C.next (C.next z))))) := by
  simp only [List.head?_map, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun a ha => forall₂_congr fun z hz => ?_
  have ha := List.mem_of_mem_head? ha
  have hz := List.mem_of_mem_getLast? hz
  obtain ⟨hmap, hk⟩ := S.capFaces_old (lakes := lakes) hout hkind hml ha hz
  obtain ⟨e₁, k₁⟩ := S.mate_old hml (D.next_mem (hout a ha))
    (by simp [C.kind_next, hkind a ha])
  obtain ⟨e₃, k₃⟩ := S.mate_old hml (D.next_mem (D.next_mem (D.next_mem (hout z hz))))
    (by simp [C.kind_next, hkind z hz])
  refine and_congr ?_ (and_congr ⟨fun h d hd => ?_, fun h e he => ?_⟩ (imp_congr_right fun _ => ?_))
  · rw [← hmap, List.pairwise_map]
    exact List.Pairwise.iff_of_mem fun {x y} hx hy =>
      (not_congr (S.faceSetoid_liftDart_iff hcap (hk x hx) (hk y hy))).symm
  · obtain ⟨x, hx, hxd⟩ := h (S.place d) (S.kind_place hd)
    refine ⟨S.liftDart x, hmap ▸ List.mem_map.2 ⟨x, hx, rfl⟩, Setoid.trans' _ ?_
      (S.faceSetoid_liftDart_place hcap hd)⟩
    exact (S.faceSetoid_liftDart_iff hcap (hk x hx) (S.kind_place hd)).2 hxd
  · obtain ⟨x, hx, hxe⟩ := h (S.liftDart e)
      (by rw [S.kind_liftDart (by rw [he]; exact nofun), he])
    rw [← hmap] at hx
    obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    exact ⟨x, hx', (S.faceSetoid_liftDart_iff hcap (hk x hx') he).1 hxe⟩
  · rw [S.next_old (hout z hz), S.next_old (D.next_mem (hout z hz)),
      S.next_old (D.next_mem (D.next_mem (hout z hz))), S.next_old (hout a ha),
      ← S.faceSetoid_liftDart_iff hcap k₁ k₃, e₁, e₃]

/-- **The ends of a chain are apart with plates just when they are.** -/
theorem apart_old_iff :
    (∀ a ∈ (out.map S.old).head?, ∀ e, (C.plated D).mark e = true →
      (C.plated D).faceSetoid ((C.plated D).boundaryMate a) e →
      ¬ (C.plated D).faceSetoid
        ((C.plated D).boundaryMate ((C.plated D).next ((C.plated D).next a)))
        ((C.plated D).boundaryMate e)) ↔
      ∀ a ∈ out.head?, ∀ d, C.mark d = true → C.faceSetoid (C.boundaryMate a) d →
        ¬ C.faceSetoid (C.boundaryMate (C.next (C.next a))) (C.boundaryMate d) := by
  simp only [List.head?_map, Option.mem_def, Option.map_eq_some_iff,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun a ha => ?_
  have ha := List.mem_of_mem_head? ha
  have hml' := S.forall_kind_mate_iff.2 hml
  obtain ⟨e₀, k₀⟩ := S.mate_old hml (hout a ha) (hkind a ha)
  obtain ⟨e₂, k₂⟩ := S.mate_old hml (D.next_mem (D.next_mem (hout a ha)))
    (by simp [C.kind_next, hkind a ha])
  rw [S.next_old (hout a ha), S.next_old (D.next_mem (hout a ha))]
  constructor
  · intro h d hm hd hd'
    have hkd := (kind_lake_iff_of_faceSetoid hd).1 (hml a (hkind a ha))
    have hkeep : S.keep d = true := S.keep_eq_true.2 (.inr hm)
    have hki : (C.plated D).kind (S.image d) = .lake := S.contraction.kind_image d hkd hkeep
    obtain ⟨hkeep', him⟩ : S.keep (C.boundaryMate d) = true ∧
        S.image (C.boundaryMate d) = (C.plated D).boundaryMate (S.image d) :=
      S.contraction.image_mate d hkd hkeep
    have toLift : ∀ {x}, C.kind x = .lake → S.keep x = true →
        (C.plated D).kind (S.image x) = .lake →
        C.faceSetoid x (S.liftDart (S.image x)) := fun {x} hx hk hi => by
      exact Setoid.trans' _ (Setoid.symm' _ (S.faceSetoid_liftDart_place hcap hx))
        ((S.faceSetoid_liftDart_iff hcap (S.kind_place hx) hi).2
          (faceSetoid_of_sameRegion (S.kind_place hx) (S.contraction.place_image x hx hk)))
    refine h (S.image d) ((S.contraction.mark_image d hkd hkeep).trans hm) ?_ ?_
    · rw [← S.faceSetoid_liftDart_iff hcap k₀ hki, e₀]
      exact Setoid.trans' _ hd (toLift hkd hkeep hki)
    · rw [← S.faceSetoid_liftDart_iff hcap k₂ (hml' _ hki), e₂]
      exact Setoid.trans' _ hd' (him ▸ toLift (hml d hkd) hkeep'
        (S.contraction.kind_image _ (hml d hkd) hkeep'))
  · intro h e hm he he'
    have hke := (kind_lake_iff_of_faceSetoid he).1 k₀
    refine h (S.liftDart e) ((S.mark_liftDart (by rw [hke]; exact nofun)).trans hm) ?_ ?_
    · rw [← e₀]
      exact (S.faceSetoid_liftDart_iff hcap k₀ hke).2 he
    · rw [← e₂]
      refine Setoid.trans' _ ((S.faceSetoid_liftDart_iff hcap k₂ (hml' _ hke)).2 he') ?_
      have := S.faceSetoid_mate_liftDart hcap (hml' _ hke)
      rwa [boundaryMate_boundaryMate] at this

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting
