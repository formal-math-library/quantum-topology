/-
A cap has the shape of its plate.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CapCircle
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.PlateShape

/-!
# The sides at the lines of a cap

The faces of a cap off its chain have numbers, those of its plate. The numbers on the two sides of
a mark stay along a line of marks, and at a vertex of three marks they go round.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (C : PatternedComplex)

open scoped Classical in
/-- The number of the face of a dart off a chain from `a` to `z`. -/
noncomputable def capFace (a z d : Fin C.size) : Fin 4 :=
  if C.faceSetoid (C.boundaryMate a) d then 0
  else if C.faceSetoid (C.boundaryMate (C.next (C.next a))) d then 1
  else if C.faceSetoid (C.boundaryMate (C.next (C.next (C.next z)))) d then 2
  else 3

/-- The number of the face of a dart, the chain counted as one more. -/
noncomputable def capSide (out : List (Fin C.size)) (a z d : Fin C.size) : Fin 5 :=
  if d ∈ C.quadDarts out then 4 else (C.capFace a z d).castSucc

variable {C} {out : List (Fin C.size)} {lakes : Fin 3} {a z : Fin C.size}

/-- Darts of one face have one number. -/
theorem capFace_congr {d e : Fin C.size} (h : C.faceSetoid d e) :
    C.capFace a z d = C.capFace a z e := by
  classical
  have key : ∀ x, C.faceSetoid x d ↔ C.faceSetoid x e := fun x =>
    ⟨fun h' => Setoid.trans' _ h' h, fun h' => Setoid.trans' _ h' (Setoid.symm' _ h)⟩
  unfold capFace
  exact if_congr (key _) rfl (if_congr (key _) rfl (if_congr (key _) rfl rfl))

/-- On the chain the number is the last. -/
theorem capSide_eq_four_iff {d : Fin C.size} :
    C.capSide out a z d = 4 ↔ d ∈ C.quadDarts out := by
  unfold capSide
  split
  · simp_all
  · rename_i hd
    simp only [hd, iff_false]
    exact fun e => absurd (congrArg Fin.val e) (by simp; omega)

/-- Off the chain it is that of the face. -/
theorem capSide_of_notMem {d : Fin C.size} (hd : d ∉ C.quadDarts out) :
    C.capSide out a z d = (C.capFace a z d).castSucc :=
  if_neg hd

/-- The edges between regions of a chain that follow one another. -/
theorem IsOuterChain.sector_of_follows {closed : Bool} (hc : C.IsOuterChain out closed)
    {o p : Fin C.size} (ho : o ∈ out) (hp : p ∈ out) (hu : C.mark (C.next p) = false)
    (hmate : C.boundaryMate (C.next (C.next (C.next o))) = C.next p) :
    C.Sector (C.boundaryMate p) o ∧
      C.Sector (C.boundaryMate (C.next (C.next o))) (C.next (C.next p)) := by
  have hback : C.boundaryMate (C.next p) = C.next (C.next (C.next o)) := by
    rw [← hmate, boundaryMate_boundaryMate]
  refine ⟨⟨(mark_boundaryMate p).trans (hc.mark_ends p hp).1, (hc.mark_ends o ho).1, 2, by omega,
    ?_, fun i hi hi' => ?_⟩, ⟨(mark_boundaryMate _).trans (hc.mark_ends o ho).2,
    (hc.mark_ends p hp).2, 2, by omega, ?_, fun i hi hi' => ?_⟩⟩
  · simp [pow_two, turn_apply, boundaryMate_boundaryMate, hback, hc.rim o ho, -next_apply]
  · obtain rfl : i = 1 := by omega
    simpa [turn_apply, boundaryMate_boundaryMate, -next_apply] using hu
  · simp [pow_two, turn_apply, boundaryMate_boundaryMate, hmate, -next_apply]
  · obtain rfl : i = 1 := by omega
    simp only [pow_one, turn_apply, boundaryMate_boundaryMate]
    rw [← mark_boundaryMate, hmate, hu]

/-- The last edge between two regions of an open chain is not the first. -/
theorem IsOuterChain.next_three_ne {closed : Bool} (hc : C.IsOuterChain out closed)
    (ha : a ∈ out.head?) (hz : z ∈ out) : C.next (C.next (C.next z)) ≠ C.next a := fun e => by
  obtain ⟨hsame, hdisj⟩ := List.nodup_flatMap.1 hc.nodup
  by_cases hza : z = a
  · subst hza
    have := hsame z hz
    simp [e, -next_apply] at this
  · obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.1 ha
    have hdis := (List.pairwise_cons.1 hdisj).1 z ((List.mem_cons.1 hz).resolve_left hza)
    exact @hdis (C.next a) (by simp) (by simp [← e, -next_apply])

namespace IsCap

variable (h : C.IsCap out lakes) (hm : C.HasClosedMarks) (ha : a ∈ out.head?)
  (hz : z ∈ out.getLast?)
include h

/-- Darts of one face have one number, the chain counted as one more. -/
theorem capSide_congr {d e : Fin C.size} (hde : C.faceSetoid d e) :
    C.capSide out a z d = C.capSide out a z e := by
  have := h.chain.mem_quadDarts_iff_of_faceSetoid hde
  simp only [capSide, capFace_congr hde, this]

/-- Round a vertex one stays in a face from one mark to the next. -/
theorem capSide_sector {x y : Fin C.size} (hx : C.kind x = .lake) (hxy : C.Sector x y) :
    C.capSide out a z (C.boundaryMate x) = C.capSide out a z y :=
  h.capSide_congr (hxy.faceSetoid_mate h.mate_lake hx)

/-- A list of as many marks at vertices of three as a cap has holds all of them. -/
theorem mem_of_branches {M : List (Fin C.size)} (hM : M.Nodup)
    (hMB : ∀ x ∈ M, C.IsLineDart x ∧ C.markDegree x = 3)
    (hlen : M.length = (![0, 12, 18] : Fin 3 → ℕ) lakes) {d : Fin C.size} (hd : C.IsLineDart d)
    (hd₃ : C.markDegree d = 3) : d ∈ M := by
  classical
  have hsub : (↑M.toFinset : Set (Fin C.size)) ⊆
      {d | C.kind d = .lake ∧ C.mark d = true ∧ C.markDegree d = 3} := fun x hx => by
    obtain ⟨⟨hu, hk⟩, h₃⟩ := hMB x (List.mem_toFinset.1 (Finset.mem_coe.1 hx))
    exact ⟨hk, hu, h₃⟩
  have hcard := Set.eq_of_subset_of_ncard_le hsub
    (by rw [h.branches, Set.ncard_coe_finset, List.toFinset_card_of_nodup hM, hlen])
  exact List.mem_toFinset.1 (Finset.mem_coe.1 (hcard ▸ ⟨hd.2, hd.1, hd₃⟩))

include ha hz

/-- The faces off the chain at its ends. -/
theorem capFace_names :
    (C.boundaryMate a ∉ C.quadDarts out ∧ C.capFace a z (C.boundaryMate a) = 0) ∧
      (C.boundaryMate (C.next (C.next a)) ∉ C.quadDarts out ∧
        C.capFace a z (C.boundaryMate (C.next (C.next a))) = 1) ∧
      (lakes ≠ 0 → (C.boundaryMate (C.next a) ∉ C.quadDarts out ∧
        C.capFace a z (C.boundaryMate (C.next a)) = firstSide lakes) ∧
        (C.boundaryMate (C.next (C.next (C.next z))) ∉ C.quadDarts out ∧
        C.capFace a z (C.boundaryMate (C.next (C.next (C.next z)))) = 2)) := by
  classical
  obtain ⟨hpw, -, hone⟩ := h.faces a ha z hz
  have hoff : ∀ x, ¬ C.faceSetoid a x → x ∉ C.quadDarts out := fun x hx hq =>
    hx (h.chain.faceSetoid_head ha hq)
  have hsymm : ∀ {x y}, ¬ C.faceSetoid x y → ¬ C.faceSetoid y x := fun hxy e =>
    hxy (Setoid.symm' _ e)
  fin_cases lakes
  · simp [capFaces, -next_apply] at hpw
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hpw
    exact ⟨⟨hoff _ h₁, by simp [capFace, -next_apply]⟩,
      ⟨hoff _ h₂, by simp [capFace, h₃, -next_apply]⟩, fun e => absurd rfl e⟩
  · simp [capFaces, -next_apply] at hpw
    obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, h₆⟩ := hpw
    have hs := hone rfl
    have h₅' : ¬ C.faceSetoid (C.boundaryMate a)
        (C.boundaryMate (C.next (C.next (C.next z)))) := fun e =>
      h₅ (Setoid.trans' _ e (Setoid.symm' _ hs))
    have h₆' : ¬ C.faceSetoid (C.boundaryMate (C.next (C.next a)))
        (C.boundaryMate (C.next (C.next (C.next z)))) := fun e =>
      h₆ (Setoid.trans' _ e (Setoid.symm' _ hs))
    exact ⟨⟨hoff _ h₁, by simp [capFace, -next_apply]⟩,
      ⟨hoff _ h₂, by simp [capFace, h₄, -next_apply]⟩, fun _ =>
      ⟨⟨hoff _ h₃, by simp [capFace, h₅, h₆, Setoid.symm' _ hs, firstSide, -next_apply]⟩,
        hoff _ fun e => h₃ (Setoid.trans' _ e (Setoid.symm' _ hs)),
        by simp [capFace, h₅', h₆', -next_apply]⟩⟩
  · simp [capFaces, -next_apply] at hpw
    obtain ⟨⟨h₁, h₂, h₃, h₄⟩, ⟨h₅, h₆, h₇⟩, ⟨h₈, h₉⟩, h₁₀⟩ := hpw
    exact ⟨⟨hoff _ h₁, by simp [capFace, -next_apply]⟩,
      ⟨hoff _ h₂, by simp [capFace, h₅, -next_apply]⟩, fun _ =>
      ⟨⟨hoff _ h₃, by simp [capFace, h₆, h₈, hsymm h₁₀, firstSide, -next_apply]⟩,
        hoff _ h₄, by simp [capFace, h₇, h₉, -next_apply]⟩⟩

/-- The faces at the ends of all regions of the chain. -/
theorem capFace_ends {o : Fin C.size} (ho : o ∈ out) :
    (C.boundaryMate o ∉ C.quadDarts out ∧ C.capFace a z (C.boundaryMate o) = 0) ∧
      (C.boundaryMate (C.next (C.next o)) ∉ C.quadDarts out ∧
        C.capFace a z (C.boundaryMate (C.next (C.next o))) = 1) := by
  obtain ⟨⟨qa, fa⟩, ⟨qa', fa'⟩, -⟩ := h.capFace_names ha hz
  obtain ⟨e, e'⟩ := h.ends a ha o ho
  exact ⟨⟨fun hq => qa ((h.chain.mem_quadDarts_iff_of_faceSetoid e).2 hq),
    (capFace_congr e).symm.trans fa⟩,
    fun hq => qa' ((h.chain.mem_quadDarts_iff_of_faceSetoid e').2 hq),
    (capFace_congr e').symm.trans fa'⟩

/-- Each face off the chain has a marked edge at the chain and a number as on the plate. -/
theorem exists_name {d : Fin C.size} (hd : C.kind d = .lake) (hq : d ∉ C.quadDarts out) :
    ∃ n, C.IsLineDart n ∧ C.boundaryMate n ∈ C.quadDarts out ∧ C.faceSetoid d n ∧
      (C.capFace a z d : ℕ) < lakes + 2 := by
  obtain ⟨⟨-, f₀⟩, ⟨-, f₁⟩, fs⟩ := h.capFace_names ha hz
  have hao := List.mem_of_mem_head? ha
  have hzo := List.mem_of_mem_getLast? hz
  have hends := h.chain.ends a ha z hz
  obtain ⟨x, hx, hxd⟩ := (h.faces a ha z hz).2.1 d hd
  have key : ∀ y ∈ C.quadDarts out, C.mark y = true →
      C.IsLineDart (C.boundaryMate y) ∧
        C.boundaryMate (C.boundaryMate y) ∈ C.quadDarts out := fun y hy hu =>
    ⟨⟨(mark_boundaryMate y).trans hu, h.mate_lake y (h.chain.kind_of_mem_quadDarts hy)⟩,
      by rwa [boundaryMate_boundaryMate]⟩
  have hlt : ∀ {y : Fin C.size} {k : Fin 4}, x = y → C.capFace a z y = k →
      (k : ℕ) < lakes + 2 → (C.capFace a z d : ℕ) < lakes + 2 := by
    rintro _ _ rfl rfl hk
    rwa [← capFace_congr hxd]
  have hx' : x = a ∨ x = C.boundaryMate a ∨ x = C.boundaryMate (C.next (C.next a)) ∨
      (lakes ≠ 0 ∧ (x = C.boundaryMate (C.next a) ∨
        x = C.boundaryMate (C.next (C.next (C.next z))))) := by
    fin_cases lakes <;> simp [capFaces, -next_apply] at hx ⊢ <;> tauto
  rcases hx' with e | e | e | ⟨h0, e | e⟩
  · exact absurd ((h.chain.mem_quadDarts_iff_of_faceSetoid hxd).1
      (mem_quadDarts.2 ⟨a, hao, .inl e⟩)) hq
  · obtain ⟨k₁, k₂⟩ := key a (mem_quadDarts.2 ⟨a, hao, .inl rfl⟩) (h.chain.mark_ends a hao).1
    exact ⟨_, k₁, k₂, e ▸ Setoid.symm' _ hxd, hlt e f₀ (by simp)⟩
  · obtain ⟨k₁, k₂⟩ := key (C.next (C.next a))
      (mem_quadDarts.2 ⟨a, hao, .inr (.inr (.inl rfl))⟩) (h.chain.mark_ends a hao).2
    exact ⟨_, k₁, k₂, e ▸ Setoid.symm' _ hxd, hlt e f₁ (by simp)⟩
  · simp only [decide_eq_true_eq, h0, if_false] at hends
    obtain ⟨k₁, k₂⟩ := key (C.next a) (mem_quadDarts.2 ⟨a, hao, .inr (.inl rfl)⟩) hends.1
    exact ⟨_, k₁, k₂, e ▸ Setoid.symm' _ hxd, hlt e (fs h0).1.2
      (by revert h0; fin_cases lakes <;> simp [firstSide])⟩
  · simp only [decide_eq_true_eq, h0, if_false] at hends
    obtain ⟨k₁, k₂⟩ := key (C.next (C.next (C.next z)))
      (mem_quadDarts.2 ⟨z, hzo, .inr (.inr (.inr rfl))⟩) hends.2
    exact ⟨_, k₁, k₂, e ▸ Setoid.symm' _ hxd, hlt e (fs h0).2.2
      (by revert h0; fin_cases lakes <;> simp)⟩

omit ha hz in
/-- Along a line the two faces stay. -/
theorem capSide_eq_of_eqvGen {d e : Fin C.size} (hde : Relation.EqvGen (C.IsLineStep out) d e) :
    C.capSide out a z d = C.capSide out a z e ∧
      C.capSide out a z (C.boundaryMate d) = C.capSide out a z (C.boundaryMate e) ∧
      (C.IsLineDart d ↔ C.IsLineDart e) := by
  induction hde with
  | rel u v huv =>
    obtain ⟨x, hux, hxu, -, rfl, hu, -, hx, hv⟩ := huv
    rw [boundaryMate_boundaryMate]
    exact ⟨(h.capSide_sector hx.1 hxu).symm, h.capSide_sector hu.1 hux,
      iff_of_true ⟨hux.1, hu.1⟩ ⟨(mark_boundaryMate x).trans hux.2.1, hv.1⟩⟩
  | refl u => exact ⟨rfl, rfl, Iff.rfl⟩
  | symm u v _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.symm⟩
  | trans u v w _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, ih.2.1.trans ih'.2.1, ih.2.2.trans ih'.2.2⟩

include hm

omit ha hz in
/-- Past a vertex of two marks a line goes on round the face. -/
theorem isLineStep_of_sector {x y : Fin C.size} (hx : C.IsLineDart x) (hxq : x ∉ C.quadDarts out)
    (hxm : C.boundaryMate x ∉ C.quadDarts out) (h₃ : C.markDegree (C.boundaryMate x) ≠ 3)
    (hxy : C.Sector (C.boundaryMate x) y) : C.IsLineStep out y x := by
  obtain ⟨hback, hne⟩ := h.sector_two hm hx.boundaryMate h₃ hxy
  have hy : C.IsLineDart y := hx.boundaryMate.of_sameCycle hxy.2.1 hxy.sameCycle
  have h₁ := hxy.faceSetoid_mate h.mate_lake hx.boundaryMate.2
  have h₂ := hback.faceSetoid_mate h.mate_lake hy.2
  rw [boundaryMate_boundaryMate] at h₁
  have hyq : y ∉ C.quadDarts out := fun e =>
    hxq ((h.chain.mem_quadDarts_iff_of_faceSetoid h₁).2 e)
  have hymq : C.boundaryMate y ∉ C.quadDarts out := fun e =>
    hxm ((h.chain.mem_quadDarts_iff_of_faceSetoid h₂).1 e)
  exact ⟨C.boundaryMate x, hback, hxy, hne.symm, (boundaryMate_boundaryMate x).symm,
    ⟨hy.2, hyq⟩, ⟨hy.boundaryMate.2, hymq⟩, ⟨hx.boundaryMate.2, hxm⟩, hx.2, hxq⟩

/-- A line ends at a vertex of three marks. -/
theorem exists_branch_ahead {d : Fin C.size} (hd : C.IsLineDart d) (hq : d ∉ C.quadDarts out)
    (hqm : C.boundaryMate d ∉ C.quadDarts out) :
    ∃ e, C.IsLineDart e ∧ C.markDegree e = 3 ∧
      C.capSide out a z e = C.capSide out a z (C.boundaryMate d) ∧
      C.capSide out a z (C.boundaryMate e) = C.capSide out a z d := by
  by_contra! hno
  obtain ⟨n, hn, hnq, hdn, -⟩ := h.exists_name ha hz hd.2 hq
  have hP := h.forall_of_succ (P := fun x => Relation.EqvGen (C.IsLineStep out) d x)
    (fun x y hx hxy hdx => by
      obtain ⟨s₁, s₂, -⟩ := h.capSide_eq_of_eqvGen (a := a) (z := z) hdx
      have hxq : x ∉ C.quadDarts out := fun e => hq (capSide_eq_four_iff.1
        (s₁.trans (capSide_eq_four_iff.2 e)))
      have hxm : C.boundaryMate x ∉ C.quadDarts out := fun e => hqm (capSide_eq_four_iff.1
        (s₂.trans (capSide_eq_four_iff.2 e)))
      refine .trans _ _ _ hdx (.symm _ _ (.rel _ _
        (h.isLineStep_of_sector hm hx hxq hxm (fun h₃ => ?_) hxy)))
      exact hno _ hx.boundaryMate h₃ s₂.symm (by rw [boundaryMate_boundaryMate, s₁]))
    hd hq hn hdn (.refl d)
  exact hqm (capSide_eq_four_iff.1 ((h.capSide_eq_of_eqvGen (a := a) (z := z) hP).2.1.trans
    (capSide_eq_four_iff.2 hnq)))

omit ha hz in
/-- A vertex where the chain ends has three marks. -/
theorem exists_corner {x y : Fin C.size} (hx : C.IsLineDart x) (hxy : C.Sector x y)
    (hy : y ∈ C.quadDarts out) (hxq : x ∉ C.quadDarts out)
    (hym : C.boundaryMate y ∉ C.quadDarts out)
    (hne : C.capFace a z (C.boundaryMate y) ≠ C.capFace a z x) :
    ∃ t, C.Sector y t ∧ C.Sector t x ∧ C.IsLineDart t ∧
      C.capSide out a z t = (C.capFace a z (C.boundaryMate y)).castSucc ∧
      C.capSide out a z (C.boundaryMate t) = (C.capFace a z x).castSucc ∧
      C.markDegree x = 3 ∧ C.markDegree y = 3 ∧ C.markDegree t = 3 := by
  have hyl : C.IsLineDart y := hx.of_sameCycle hxy.2.1 hxy.sameCycle
  obtain ⟨t, hyt, hct, -⟩ := exists_sector hyl.1
  have htl : C.IsLineDart t := hyl.of_sameCycle hyt.2.1 hct
  have ht := h.capSide_sector hyl.2 hyt (a := a) (z := z)
  rw [capSide_of_notMem hym] at ht
  have hty : y ≠ t := fun e => absurd (ht.trans (capSide_eq_four_iff.2 (e ▸ hy)))
    fun e' => absurd (congrArg Fin.val e') (by simp; omega)
  have htx : t ≠ x := fun e => hne (by
    rw [e, capSide_of_notMem hxq] at ht
    exact Fin.castSucc_injective _ ht)
  have h₃ := h.markDegree_eq_three hm hx hyl htl hxy.sameCycle (hxy.sameCycle.trans hct)
    (fun e : x = y => hxq (e ▸ hy)) hty htx
  obtain ⟨hback, -, -, -, hy₃, ht₃⟩ := h.sector_three hm hx h₃ hxy hyt
  refine ⟨t, hyt, hback, htl, ht.symm, ?_, h₃, hy₃, ht₃⟩
  rw [h.capSide_sector htl.2 hback, capSide_of_notMem hxq]

/-- A line off the chain ends at three marks that go round between its two sides. -/
theorem exists_branch_cycle {t : Fin C.size} {A B : Fin 4} (ht : C.IsLineDart t)
    (hA : C.capSide out a z t = A.castSucc)
    (hB : C.capSide out a z (C.boundaryMate t) = B.castSucc) :
    ∃ p p' p'', ((C.IsLineDart p ∧ C.markDegree p = 3) ∧ (C.IsLineDart p' ∧ C.markDegree p' = 3) ∧
        (C.IsLineDart p'' ∧ C.markDegree p'' = 3)) ∧
      (C.Sector p p' ∧ C.Sector p' p'' ∧ C.Sector p'' p) ∧ (p ≠ p' ∧ p' ≠ p'' ∧ p'' ≠ p) ∧
      C.capSide out a z p = B.castSucc ∧ C.capSide out a z (C.boundaryMate p) = A.castSucc ∧
      C.capSide out a z p' = A.castSucc ∧ C.capSide out a z (C.boundaryMate p'') = B.castSucc := by
  have hin : ∀ {x : Fin C.size} {k : Fin 4}, C.capSide out a z x = k.castSucc →
      x ∉ C.quadDarts out := fun hx hq => absurd ((capSide_eq_four_iff.2 hq).symm.trans hx)
    fun e => absurd (congrArg Fin.val e) (by simp; omega)
  obtain ⟨p, lp, dp, p₁, p₂⟩ := h.exists_branch_ahead hm ha hz ht (hin hA) (hin hB)
  rw [hB] at p₁
  rw [hA] at p₂
  obtain ⟨p', hpp, hc, -⟩ := exists_sector lp.1
  have lp' : C.IsLineDart p' := lp.of_sameCycle hpp.2.1 hc
  obtain ⟨p'', hpp', hc', -⟩ := exists_sector lp'.1
  have lp'' : C.IsLineDart p'' := lp'.of_sameCycle hpp'.2.1 hc'
  obtain ⟨hback, n₁, n₂, n₃, dp', dp''⟩ := h.sector_three hm lp dp hpp hpp'
  exact ⟨p, p', p'', ⟨⟨lp, dp⟩, ⟨lp', dp'⟩, lp'', dp''⟩, ⟨hpp, hpp', hback⟩, ⟨n₁, n₂, n₃⟩, p₁, p₂,
    by rw [← h.capSide_sector lp.2 hpp, p₂], by rw [h.capSide_sector lp''.2 hback, p₁]⟩

omit hm hz in
/-- A mark between the far end and the near end is impossible. -/
theorem not_far_near {d : Fin C.size} (hd : C.IsLineDart d)
    (h₁ : C.capSide out a z d = 1) (h₀ : C.capSide out a z (C.boundaryMate d) = 0) : False := by
  classical
  have key : ∀ (x : Fin C.size) (k : Fin 4), C.capSide out a z x = k.castSucc →
      C.capFace a z x = k := fun x k hx => by
    by_cases hq : x ∈ C.quadDarts out
    · exact absurd ((capSide_eq_four_iff.2 hq).symm.trans hx)
        fun e => absurd (congrArg Fin.val e) (by simp; omega)
    · exact Fin.castSucc_injective _ ((capSide_of_notMem hq).symm.trans hx)
  have f₀ := key (C.boundaryMate d) 0 h₀
  have f₁ := key d 1 h₁
  have hN : C.faceSetoid (C.boundaryMate a) (C.boundaryMate d) := by
    by_contra hN
    unfold capFace at f₀
    rw [if_neg hN] at f₀
    split_ifs at f₀ <;> simp at f₀
  have hF : C.faceSetoid (C.boundaryMate (C.next (C.next a))) d := by
    by_contra hF
    unfold capFace at f₁
    rw [if_neg hF] at f₁
    split_ifs at f₁ <;> simp at f₁
  exact h.apart a ha _ ((mark_boundaryMate d).trans hd.1) hN
    (by rwa [boundaryMate_boundaryMate])

end IsCap

end NormalSurfaces.Knottedness.PatternedComplex
