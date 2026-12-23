/-
The pattern of a complex from a pattern of plates and patterns of the parts under them.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CollapseGroups
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Carried
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.PartPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Refinements

/-!
# The glued pattern

A pattern of the complex with plates and patterns of the parts that have its arcs at the chains
make one pattern of the complex: that of the plated complex on the kept cells and those of the
parts in these. The patterns pushed in from the plates have the arcs wanted at the chains.

## Main definitions

* `PatternedComplex.CollapseSetting.chainDart`: the side of a plate under a dart of a chain.
* `PatternedComplex.CollapseSetting.IsGlued`: the pattern glued from those of plates and parts.

## Main results

* `PatternedComplex.CollapseSetting.exists_isGlued`.
* `PatternedComplex.CollapseSetting.Refinements.exists_isGlued`: the pattern pushed into all parts.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting

open Equiv Function PlateData

variable {C : PatternedComplex} {D : C.PlateData} (S : C.CollapseSetting D)

/-- The dart of a side of a plate under a dart of a chain. -/
noncomputable def chainDart (k : Fin S.count) (x : Fin (S.part k).size) :
    Fin (C.plated D).size :=
  S.across (S.emb k x)

/-- The gluing leads from the kept partner of a chain dart to the side under it. -/
theorem glue_chainDart (k : Fin S.count) (x : Fin (S.part k).size) :
    (C.plated D).glue (S.chainDart k x) = S.old (C.glue (S.emb k x)) :=
  (C.plated D).glue_glue _

/-- The sides under a chain run along the chain. -/
theorem chainDart_next {k : Fin S.count} {x : Fin (S.part k).size}
    (hx : x ∈ (S.part k).quadDarts (S.out k)) :
    (S.part k).next x ∈ (S.part k).quadDarts (S.out k) ∧
      S.chainDart k ((S.part k).next x) = (C.plated D).next (S.chainDart k x) := by
  obtain ⟨o, ho, hxo⟩ := mem_quadDarts.1 hx
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 ho
  obtain ⟨-, hrim, h₀, h₃, h₂, h₁⟩ := S.isCorner_out k hm
  have hr : (S.part k).next ((S.part k).next ((S.part k).next ((S.part k).next (S.out k)[m]))) =
      (S.out k)[m] := (S.shape k).chain.rim _ (List.getElem_mem hm)
  have e₀ := S.across_of_isCorner h₀
  have e₁ := S.across_of_isCorner h₁
  have e₂ := S.across_of_isCorner h₂
  have e₃ := S.across_of_isCorner h₃
  refine ⟨mem_quadDarts.2 ⟨_, List.getElem_mem hm, ?_⟩, ?_⟩
  · rcases hxo with rfl | rfl | rfl | rfl
    exacts [.inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl)), .inl hr]
  · rcases hxo with rfl | rfl | rfl | rfl <;>
      simp only [chainDart, S.emb_next, hrim, e₀, e₁, e₂, e₃, plated_next_apply, plateNext] <;>
      rfl

/-- Chain darts are carried to the sides under them, with their numbers of points. -/
theorem isCarrying_chainDart {P : (C.plated D).Pattern} (k : Fin S.count)
    {a : Fin (S.part k).size → ℕ}
    (ha : ∀ x, x ∈ (S.part k).quadDarts (S.out k) → a x = P.count (S.chainDart k x))
    (hinj : ∀ x y, x ∈ (S.part k).quadDarts (S.out k) → y ∈ (S.part k).quadDarts (S.out k) →
      S.chainDart k x = S.chainDart k y → x = y) :
    IsCarrying (S.chainDart k) (· ∈ (S.part k).quadDarts (S.out k)) a P.count :=
  ⟨fun _ hx => (S.chainDart_next hx).1, fun _ hx => (S.chainDart_next hx).2, hinj,
    fun x hx => (ha x hx).symm⟩

/-- The pattern glued from a pattern of the complex with plates and patterns of the parts: the
first on kept darts, those of the parts on theirs. -/
structure IsGlued (P : (C.plated D).Pattern) (Q : ∀ k, (S.part k).Pattern) (R : C.Pattern) :
    Prop where
  /-- The numbers of points on kept darts. -/
  count_old : ∀ d ∈ D.kept, P.count (S.old d) = R.count d
  /-- The numbers of points on parts. -/
  count_emb : ∀ k x, R.count (S.emb k x) = (Q k).count x
  /-- The arcs on kept darts. -/
  arc_old : ∀ (q : Point R.count) (p : Point P.count), q.1 ∈ D.kept → IsPointOver S.old q p →
    IsPointOver S.old (R.arc q) (P.arc p)
  /-- The arcs on parts. -/
  arc_emb : ∀ k (p : Point (Q k).count) (q : Point R.count), IsPointOver (S.emb k) p q →
    IsPointOver (S.emb k) ((Q k).arc p) (R.arc q)

/-- The darts of a part with the numbers of points of a glued pattern. -/
theorem IsGlued.isCarrying {P : (C.plated D).Pattern} {Q : ∀ k, (S.part k).Pattern}
    {R : C.Pattern} (hR : S.IsGlued P Q R) (k : Fin S.count) :
    IsCarrying (S.emb k) (fun _ => True) (Q k).count R.count :=
  ⟨fun _ _ => trivial, fun x _ => S.emb_next k x, fun _ _ _ _ h => S.emb_injective k h,
    fun x _ => hR.count_emb k x⟩

/-- Numbers of points that agree at the chains are numbers of points on the complex. -/
theorem exists_gluedCount (P : (C.plated D).Pattern) (Q : ∀ k, (S.part k).Pattern)
    (hcount : ∀ k x, x ∈ (S.part k).quadDarts (S.out k) →
      (Q k).count x = P.count (S.chainDart k x)) :
    ∃ cnt : Fin C.size → ℕ, (∀ {d}, d ∈ D.kept → cnt d = P.count (S.old d)) ∧
      (∀ k x, cnt (S.emb k x) = (Q k).count x) ∧ (∀ d, cnt (C.flip d) = cnt d) ∧
      (∀ d, cnt (C.glue d) = cnt d) ∧ ∀ d, C.kind d = .cap → cnt d = 0 := by
  classical
  let cnt : Fin C.size → ℕ := S.byPart (fun d => P.count (S.old d)) fun k x => (Q k).count x
  have ck : ∀ {d}, d ∈ D.kept → cnt d = P.count (S.old d) := fun h => S.byPart_of_mem _ _ h
  have ce : ∀ k x, cnt (S.emb k x) = (Q k).count x := fun k x => S.byPart_emb _ _ k x
  have hchain : ∀ k x, x ∈ (S.part k).quadDarts (S.out k) →
      cnt (C.glue (S.emb k x)) = cnt (S.emb k x) := fun k x hx => by
    rw [ck (S.chain_dart k hx).2.1, ce, hcount k x hx, ← S.glue_chainDart, P.count_glue]
  have hflip : ∀ d, cnt (C.flip d) = cnt d := fun d => by
    by_cases h : d ∈ D.kept
    · rw [ck h, ck (D.flip_mem _ h), ← S.flip_old h, P.count_flip]
    · obtain ⟨k, x, rfl⟩ := S.exists_emb h
      rw [← S.emb_flip, ce, ce, (Q k).count_flip]
  have hglue : ∀ d, cnt (C.glue d) = cnt d := fun d => by
    by_cases h : d ∈ D.kept
    · by_cases hg : C.glue d ∈ D.kept
      · rw [ck h, ck hg, ← S.glue_old h hg, P.count_glue]
      · obtain ⟨k, x, hx, e⟩ := S.exists_quad_of_glue h hg
        have := hchain k x hx
        rw [e, C.glue_glue] at this
        exact this.symm
    · obtain ⟨k, x, rfl⟩ := S.exists_emb h
      by_cases hx : x ∈ (S.part k).quadDarts (S.out k)
      · exact hchain k x hx
      · rw [← S.emb_glue k x hx, ce, ce, (Q k).count_glue]
  have hcap : ∀ d, C.kind d = .cap → cnt d = 0 := fun d hd => by
    by_cases h : d ∈ D.kept
    · rw [ck h]
      exact P.count_eq_zero_of_cap _ ((S.kind_old h).trans hd)
    · obtain ⟨k, x, rfl⟩ := S.exists_emb h
      rw [ce]
      refine (Q k).count_eq_zero_of_cap _ ?_
      by_cases hx : x ∈ (S.part k).quadDarts (S.out k)
      · rw [(S.chain_dart k hx).1] at hd
        exact absurd hd nofun
      · rw [S.kind_emb k x hx, hd]
  exact ⟨cnt, ck, ce, hflip, hglue, hcap⟩

/-- The kept dart is read off the dart of the complex with plates that it becomes. -/
theorem exists_oldInverse :
    ∃ back : Fin (C.plated D).size → Fin C.size, ∀ {d}, d ∈ D.kept → back (S.old d) = d := by
  classical
  have hne : Fin (C.plated D).size → Nonempty (Fin C.size) := fun a => by
    obtain ⟨u, rfl⟩ := D.dartNumber.surjective a
    rcases u with d | ⟨i, j⟩ | ⟨i, b⟩
    · exact ⟨d.1⟩
    all_goals
      obtain ⟨k, -, -⟩ := S.exists_index i
      exact ⟨S.emb k ((S.out k)[0]'(S.length_pos k))⟩
  let back : Fin (C.plated D).size → Fin C.size := fun a =>
    haveI := hne a
    Classical.epsilon fun d => d ∈ D.kept ∧ S.old d = a
  have hback : ∀ {d}, d ∈ D.kept → back (S.old d) = d := fun {d} h => by
    have : Nonempty (Fin C.size) := ⟨d⟩
    obtain ⟨h₁, h₂⟩ := Classical.epsilon_spec (p := fun e => e ∈ D.kept ∧ S.old e = S.old d)
      ⟨d, h, rfl⟩
    exact S.old_inj h₁ h h₂
  exact ⟨back, hback⟩

/-- The region of a chain dart lies in the chain. -/
theorem mem_quadDarts_of_sameRegion {k : Fin S.count} {x y : Fin (S.part k).size}
    (hx : x ∈ (S.part k).quadDarts (S.out k)) (hxy : (S.part k).SameRegion x y) :
    y ∈ (S.part k).quadDarts (S.out k) := by
  obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hxy
  clear hxy
  induction n with
  | zero => exact hx
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact (S.chainDart_next ih).1

/-- Along a region the other side of the gluing stays kept or not. -/
theorem glue_mem_kept_iff {d e : Fin C.size} (hde : C.SameRegion d e) :
    C.glue e ∈ D.kept ↔ C.glue d ∈ D.kept := by
  obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hde
  clear hde
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ← ih]
    generalize (C.next ^ n) d = z
    by_cases hz : C.kind z = .glued
    · rw [← C.next_glue_next z hz]
      exact ⟨fun h => D.next_mem h, fun h => mem_of_next_mem (fun _ => D.next_mem) h⟩
    · have hn : C.kind (C.next z) ≠ .glued := (kind_next_ne_iff z).2 hz
      rw [C.glue_eq_self hz, C.glue_eq_self hn]
      exact ⟨fun h => mem_of_next_mem (fun _ => D.next_mem) h, fun h => D.next_mem h⟩

/-- The other end of a gluing segment is read twice to give the point back. -/
theorem reversePoint_reversePoint {cnt : Fin C.size → ℕ} (hglue : ∀ d, cnt (C.glue d) = cnt d)
    (q : Point cnt) :
    reversePoint C.glue C.glue_glue hglue (reversePoint C.glue C.glue_glue hglue q) = q := by
  by_cases h : C.glue q.1 = q.1
  · simp only [reversePoint_apply_of_eq h]
  · have h' : C.glue (C.glue q.1) ≠ C.glue q.1 := fun e => h (C.glue.injective e)
    simp only [reversePoint_apply_of_ne h]
    rw [reversePoint_apply_of_ne h']
    refine Point.ext_val (C.glue_glue _) ?_
    have := q.2.2
    simp only [hglue]
    omega

/-- The reversal follows the gluing of the complex with plates on kept darts. -/
theorem isPointOver_old_reversePoint {P : (C.plated D).Pattern} {cnt : Fin C.size → ℕ}
    (ck : ∀ {d}, d ∈ D.kept → cnt d = P.count (S.old d)) (hglue : ∀ d, cnt (C.glue d) = cnt d)
    {q : Point cnt} {p : Point P.count} (hq : q.1 ∈ D.kept) (hg : C.glue q.1 ∈ D.kept)
    (h : IsPointOver S.old q p) :
    IsPointOver S.old (reversePoint C.glue C.glue_glue hglue q) (P.gluePoint p) := by
  refine ⟨by rw [P.fst_gluePoint, h.1, S.glue_old hq hg, fst_reversePoint], ?_⟩
  have hk : (C.plated D).kind p.1 = C.kind q.1 := by rw [h.1, S.kind_old hq]
  by_cases hn : C.kind q.1 = .glued
  · rw [P.val_gluePoint (hk.trans hn), val_reversePoint _ _ ((C.glue_ne_iff _).2 hn), h.2]
    have e : P.count p.1 = cnt q.1 := by rw [ck hq, h.1]
    omega
  · rw [P.gluePoint_eq_self (hk.trans_ne hn), h.2]
    exact congrArg (fun z : Point cnt => z.2.1)
      (reversePoint_apply_of_eq (C.glue_eq_self hn)).symm

/-- A chain point seen from the kept side. -/
theorem isPointOver_old_reversePoint_iff {P : (C.plated D).Pattern}
    {Q : ∀ k, (S.part k).Pattern}
    (hcount : ∀ k x, x ∈ (S.part k).quadDarts (S.out k) →
      (Q k).count x = P.count (S.chainDart k x))
    {cnt : Fin C.size → ℕ} (ce : ∀ k x, cnt (S.emb k x) = (Q k).count x)
    (hglue : ∀ d, cnt (C.glue d) = cnt d) {k : Fin S.count} {p : Point (Q k).count}
    {q : Point cnt} {s : Point P.count} (hp : p.1 ∈ (S.part k).quadDarts (S.out k))
    (hpq : IsPointOver (S.emb k) p q) :
    IsPointOver S.old (reversePoint C.glue C.glue_glue hglue q) s ↔
      IsPointOver (S.chainDart k) p (P.gluePoint s) := by
  let rev := reversePoint (count := cnt) C.glue C.glue_glue hglue
  change IsPointOver S.old (rev q) s ↔ _
  obtain ⟨hg, hkept, -, -⟩ := S.chain_dart k hp
  have hgq : C.kind q.1 = .glued := by rw [hpq.1, hg]
  have hr₁ : (rev q).1 = C.glue (S.emb k p.1) := by
    simp only [rev, fst_reversePoint, hpq.1]
  have hr₂ : (rev q).2.1 = (Q k).count p.1 - 1 - p.2.1 := by
    simp only [rev, val_reversePoint _ _ ((C.glue_ne_iff _).2 hgq), hpq.2]
    rw [show cnt q.1 = (Q k).count p.1 by rw [hpq.1, ce]]
  have hside : (C.plated D).kind (S.old (C.glue (S.emb k p.1))) = .glued := by
    rw [S.kind_old hkept, C.kind_glue, hg]
  have hc := hcount k _ hp
  have := p.2.2
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [hr₁] at h₁
    have hsk : (C.plated D).kind s.1 = .glued := h₁ ▸ hside
    refine ⟨by rw [P.fst_gluePoint, h₁]; rfl, ?_⟩
    rw [P.val_gluePoint hsk]
    have hcs : P.count s.1 = (Q k).count p.1 := by
      rw [h₁, ← S.glue_chainDart, P.count_glue, hc]
    omega
  · rintro ⟨h₁, h₂⟩
    rw [P.fst_gluePoint] at h₁
    have hs : s.1 = S.old (C.glue (S.emb k p.1)) := by
      rw [← S.glue_chainDart, ← h₁, (C.plated D).glue_glue]
    refine ⟨by rw [hr₁, hs], ?_⟩
    have hsk : (C.plated D).kind s.1 = .glued := hs ▸ hside
    rw [P.val_gluePoint hsk] at h₂
    have hcs : P.count s.1 = (Q k).count p.1 := by
      rw [hs, ← S.glue_chainDart, P.count_glue, hc]
    have := s.2.2
    omega

/-- The reversal follows the gluing of a part off its chain. -/
theorem isPointOver_emb_reversePoint {Q : ∀ k, (S.part k).Pattern}
    {cnt : Fin C.size → ℕ} (ce : ∀ k x, cnt (S.emb k x) = (Q k).count x)
    (hglue : ∀ d, cnt (C.glue d) = cnt d) {k : Fin S.count} {p : Point (Q k).count}
    {q : Point cnt} (hp : p.1 ∉ (S.part k).quadDarts (S.out k))
    (h : IsPointOver (S.emb k) p q) :
    IsPointOver (S.emb k) ((Q k).gluePoint p) (reversePoint C.glue C.glue_glue hglue q) := by
  refine ⟨by simp only [fst_reversePoint, (Q k).fst_gluePoint, h.1, S.emb_glue k _ hp], ?_⟩
  have hk : C.kind q.1 = (S.part k).kind p.1 := by rw [h.1, S.kind_emb k _ hp]
  by_cases hn : (S.part k).kind p.1 = .glued
  · simp only [val_reversePoint _ _ ((C.glue_ne_iff _).2 (hk.trans hn)),
      (Q k).val_gluePoint hn, h.2]
    rw [show cnt q.1 = (Q k).count p.1 by rw [h.1, ce]]
  · rw [(Q k).gluePoint_eq_self hn, ← h.2]
    exact congrArg (fun z : Point cnt => z.2.1)
      (reversePoint_apply_of_eq (C.glue_eq_self (hk.trans_ne hn)))

/-- **Patterns that agree at the chains make one pattern.** -/
theorem exists_isGlued (P : (C.plated D).Pattern) (Q : ∀ k, (S.part k).Pattern)
    (hcount : ∀ k x, x ∈ (S.part k).quadDarts (S.out k) →
      (Q k).count x = P.count (S.chainDart k x))
    (harc : ∀ k (p : Point (Q k).count) (s : Point P.count),
      p.1 ∈ (S.part k).quadDarts (S.out k) → IsPointOver (S.chainDart k) p s →
      IsPointOver (S.chainDart k) ((Q k).arc p) (P.arc s)) :
    ∃ R : C.Pattern, S.IsGlued P Q R := by
  classical
  obtain ⟨cnt, ck, ce, hflip, hglue, hcap⟩ := S.exists_gluedCount P Q hcount
  obtain ⟨back, hback⟩ := S.exists_oldInverse
  let Y : Option (Fin S.count) → PatternedComplex := fun o => o.elim (C.plated D) S.part
  let f : ∀ o, Fin (Y o).size → Fin C.size := fun o => match o with
    | none => back
    | some k => S.emb k
  let dom : ∀ o, Fin (Y o).size → Prop := fun o => match o with
    | none => fun a => ∃ d ∈ D.kept, S.old d = a
    | some _ => fun _ => True
  let QQ : ∀ o, (Y o).Pattern := fun o => match o with
    | none => P
    | some k => Q k
  have hold : ∀ {p : Point P.count} {q : Point cnt}, dom none p.1 → IsPointOver back p q →
      q.1 ∈ D.kept ∧ IsPointOver S.old q p := by
    rintro p q ⟨d, hd, e⟩ ⟨h₁, h₂⟩
    rw [← e, hback hd] at h₁
    exact ⟨h₁ ▸ hd, by rw [h₁, e], h₂.symm⟩
  have hover : ∀ {p : Point P.count} {q : Point cnt}, q.1 ∈ D.kept → IsPointOver S.old q p →
      dom none p.1 ∧ IsPointOver back p q := fun {p q} hq h =>
    ⟨⟨q.1, hq, h.1.symm⟩, by rw [h.1, hback hq], h.2.symm⟩
  let rev := reversePoint (count := cnt) C.glue C.glue_glue hglue
  have hrev : ∀ q, rev (rev q) = q := reversePoint_reversePoint hglue
  have hrevOld : ∀ {q : Point cnt} {p : Point P.count}, q.1 ∈ D.kept → C.glue q.1 ∈ D.kept →
      IsPointOver S.old q p → IsPointOver S.old (rev q) (P.gluePoint p) :=
    S.isPointOver_old_reversePoint ck hglue
  have hkey : ∀ {k} {p : Point (Q k).count} {q : Point cnt} {s : Point P.count},
      p.1 ∈ (S.part k).quadDarts (S.out k) → IsPointOver (S.emb k) p q →
      (IsPointOver S.old (rev q) s ↔ IsPointOver (S.chainDart k) p (P.gluePoint s)) :=
    S.isPointOver_old_reversePoint_iff hcount ce hglue
  have hrevEmb : ∀ {k} {p : Point (Q k).count} {q : Point cnt},
      p.1 ∉ (S.part k).quadDarts (S.out k) → IsPointOver (S.emb k) p q →
      IsPointOver (S.emb k) ((Q k).gluePoint p) (rev q) :=
    S.isPointOver_emb_reversePoint ce hglue
  have hf : ∀ o, IsCarrying (f o) (dom o) (QQ o).count cnt := fun o => by
    cases o with
    | none =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro a ⟨d, hd, rfl⟩
        exact ⟨_, D.next_mem hd, (S.next_old hd).symm⟩
      · rintro a ⟨d, hd, rfl⟩
        change back ((C.plated D).next (S.old d)) = C.next (back (S.old d))
        rw [S.next_old hd, hback (D.next_mem hd), hback hd]
      · rintro a b ⟨d, hd, rfl⟩ ⟨e, he, rfl⟩ h
        change back (S.old d) = back (S.old e) at h
        rw [hback hd, hback he] at h
        exact congrArg S.old h
      · rintro a ⟨d, hd, rfl⟩
        change cnt (back (S.old d)) = P.count (S.old d)
        rw [hback hd, ck hd]
    | some k =>
      exact ⟨fun _ _ => trivial, fun x _ => S.emb_next k x,
        fun _ _ _ _ h => S.emb_injective k h, fun x _ => ce k x⟩
  obtain ⟨R, hcnt, hR⟩ := exists_pattern_of_pieces QQ hf
    (fun d => by
      by_cases h : d ∈ D.kept
      · exact ⟨none, S.old d, ⟨d, h, rfl⟩, hback h⟩
      · obtain ⟨k, x, e⟩ := S.exists_emb h
        exact ⟨some k, x, trivial, e⟩)
    (fun o o' x y hx hy e => by
      cases o <;> cases o'
      · rfl
      · obtain ⟨d, hd, rfl⟩ := hx
        have e' : d = S.emb _ y := (hback hd).symm.trans e
        exact absurd (e' ▸ hd) (S.emb_notMem _ _)
      · obtain ⟨d, hd, rfl⟩ := hy
        have e' : d = S.emb _ x := (hback hd).symm.trans e.symm
        exact absurd (e' ▸ hd) (S.emb_notMem _ _)
      · exact congrArg some (S.eq_of_emb_eq _ _ _ _ e))
    hflip hglue hcap
    (by
      intro o o' p p' q q₁ hp hp' hpq hpq' hq₁
      have harcdom : dom o ((QQ o).arc p).1 :=
        (hf o).dom_of_sameRegion hp ((QQ o).sameRegion_arc p)
      have harcdom' : dom o' ((QQ o').arc p').1 :=
        (hf o').dom_of_sameRegion hp' ((QQ o').sameRegion_arc p')
      cases o with
      | none =>
        obtain ⟨hq, hqp⟩ := hold hp hpq
        obtain ⟨hqa, hqp₁⟩ := hold harcdom hq₁
        cases o' with
        | none =>
          obtain ⟨hgq, hqp'⟩ := hold hp' hpq'
          rw [fst_reversePoint] at hgq
          have hreg : C.SameRegion q.1 q₁.1 := by
            rw [hpq.1, hq₁.1]
            exact (hf none).sameRegion hp ((QQ none).sameRegion_arc p)
          have hga : C.glue q₁.1 ∈ D.kept := (glue_mem_kept_iff hreg).2 hgq
          rw [show p' = P.gluePoint p from hqp'.right_unique (hrevOld hq hgq hqp),
            show (QQ none).arc (P.gluePoint p) = P.gluePoint (P.arc p) from P.arc_gluePoint p]
          exact (hover (by rw [fst_reversePoint]; exact hga) (hrevOld hqa hga hqp₁)).2
        | some k =>
          have hquad' : p'.1 ∈ (S.part k).quadDarts (S.out k) := by
            by_contra h
            refine S.glue_emb_notMem k h ?_
            have e : (rev q).1 = S.emb k p'.1 := hpq'.1
            rw [← e]
            simp only [rev, fst_reversePoint, C.glue_glue]
            exact hq
          have h₁ := (hkey (s := p) hquad' hpq').1 (by rw [hrev]; exact hqp)
          have h₂ := harc k p' _ hquad' h₁
          have hag : P.arc (P.gluePoint p) = P.gluePoint (P.arc p) := P.arc_gluePoint p
          rw [hag] at h₂
          obtain ⟨r, hr⟩ := (hf (some k)).exists_point harcdom'
          have hquad'' := S.mem_quadDarts_of_sameRegion hquad' ((Q k).sameRegion_arc p')
          have h₃ := (hkey (s := P.arc p) hquad'' hr).2 h₂
          have hkept : (rev r).1 ∈ D.kept := by
            simp only [rev, fst_reversePoint]
            rw [hr.1]
            exact (S.chain_dart k hquad'').2.1
          have he : q₁ = rev r := Point.ext_val
            (S.old_inj hqa hkept (hqp₁.1.symm.trans h₃.1)) (hqp₁.2.symm.trans h₃.2)
          change IsPointOver (S.emb k) ((Q k).arc p') (rev q₁)
          rw [he, hrev]
          exact hr
      | some k =>
        cases o' with
        | none =>
          obtain ⟨hgq, hqp'⟩ := hold hp' hpq'
          have hquad' : p.1 ∈ (S.part k).quadDarts (S.out k) := by
            by_contra h
            refine S.glue_emb_notMem k h ?_
            rw [fst_reversePoint, hpq.1] at hgq
            exact hgq
          have h₂ := harc k p _ hquad' ((hkey (s := p') hquad' hpq).1 hqp')
          have hag : P.arc (P.gluePoint p') = P.gluePoint (P.arc p') := P.arc_gluePoint p'
          rw [hag] at h₂
          have hquad'' := S.mem_quadDarts_of_sameRegion hquad' ((Q k).sameRegion_arc p)
          refine (hover ?_ ((hkey (s := P.arc p') hquad'' hq₁).2 h₂)).2
          rw [fst_reversePoint, hq₁.1]
          exact (S.chain_dart k hquad'').2.1
        | some l =>
          have hquad' : p.1 ∉ (S.part k).quadDarts (S.out k) := fun h => by
            refine S.emb_notMem l p'.1 ?_
            have e : (rev q).1 = S.emb l p'.1 := hpq'.1
            rw [← e]
            simp only [rev, fst_reversePoint]
            rw [show q.1 = S.emb k p.1 from hpq.1]
            exact (S.chain_dart k h).2.1
          have h₁ := hrevEmb hquad' hpq
          obtain rfl : k = l := S.eq_of_emb_eq k l _ _ (h₁.1.symm.trans hpq'.1)
          obtain rfl : p' = (Q k).gluePoint p :=
            (hf (some k)).left_unique_point trivial trivial hpq' h₁
          change IsPointOver (S.emb k) ((Q k).arc ((Q k).gluePoint p)) (rev q₁)
          have hag : (Q k).arc ((Q k).gluePoint p) = (Q k).gluePoint ((Q k).arc p) :=
            (Q k).arc_gluePoint p
          rw [hag]
          exact hrevEmb (fun h => hquad'
            (S.mem_quadDarts_of_sameRegion h ((Q k).sameRegion_arc p).symm)) hq₁)
  subst hcnt
  refine ⟨R, fun d hd => (ck hd).symm, ce, fun q p hq h => ?_,
    fun k p q h => hR (some k) p q trivial h⟩
  obtain ⟨h₁, h₂⟩ := hover hq h
  exact (hold ((hf none).dom_of_sameRegion h₁ (P.sameRegion_arc p)) (hR none p q h₁ h₂)).2

namespace Refinements

variable {S} (RS : S.Refinements)

include RS in
/-- Different darts of a chain lie over different sides. -/
theorem chainDart_injOn (k : Fin S.count) {x y : Fin (S.part k).size}
    (hx : x ∈ (S.part k).quadDarts (S.out k)) (hy : y ∈ (S.part k).quadDarts (S.out k))
    (h : S.chainDart k x = S.chainDart k y) : x = y := by
  have ex := (RS.path_across k x hx).2
  have ey := (RS.path_across k y hy).2
  rw [show S.across (S.emb k x) = S.across (S.emb k y) from h, ey] at ex
  simpa using ex.symm

/-- The numbers of points and the gaps of a chain dart are those of its side. -/
theorem refGap_chain {P : (C.plated D).Pattern} {hP : Place P.count → ℤ} (k : Fin S.count)
    {x : Fin (S.part k).size} (hx : x ∈ (S.part k).quadDarts (S.out k)) :
    IsRefinement.refCount P hP (RS.cell k) (RS.path k) (RS.face k) x = P.count (S.chainDart k x) ∧
      ∀ i, IsRefinement.refGap P hP (RS.cell k) (RS.path k) (RS.face k) x i =
        ⟨S.chainDart k x, ⟨min i (P.count (S.chainDart k x)), by omega⟩⟩ := by
  obtain ⟨ha, hpath⟩ := RS.path_across k x hx
  have hmem : x ∈ RS.path k (S.across (S.emb k x)) := by simp [hpath]
  have hseg : IsRefinement.segDart (RS.path k) (S.across (S.emb k x)) = some x := by
    simp [IsRefinement.segDart, hpath]
  refine ⟨?_, fun i => ?_⟩
  · rw [(RS.isRefinement k).refCount_rim ha hmem, if_pos hseg]
    rfl
  · rw [(RS.isRefinement k).refGap_rim ha hmem, if_pos hseg]
    rfl

/-- **The patterns pushed into all parts make one pattern.** -/
theorem exists_isGlued {P : (C.plated D).Pattern} {hP g : Place P.count → ℤ}
    (hd : P.IsDepth hP) {Q : ∀ k, (S.part k).Pattern} {H G : ∀ k, Place (Q k).count → ℤ}
    (hQ : ∀ k, IsRefinement.IsPushed (RS.cell k) (RS.path k) (RS.face k) P hP g (Q k) (H k) (G k)) :
    ∃ R : C.Pattern, S.IsGlued P Q R := by
  have hlake : ∀ k x, x ∈ (S.part k).quadDarts (S.out k) → (S.part k).kind x = .lake :=
    fun k x hx => (S.chain_dart k hx).2.2.2
  have hcount : ∀ k x, x ∈ (S.part k).quadDarts (S.out k) →
      (Q k).count x = P.count (S.chainDart k x) := fun k x hx =>
    ((hQ k).count_lake x (hlake k x hx)).trans (RS.refGap_chain k hx).1
  refine S.exists_isGlued P Q hcount fun k p s hp hps => ?_
  rw [(hQ k).arc, hd.arc]
  refine (hQ k).height.arcFun_isPointOver
    (S.isCarrying_chainDart k (hcount k) fun x y hx hy h => RS.chainDart_injOn k hx hy h)
    hd.height (fun x y hx hxy => ?_) hp hps
  rw [(hQ k).apply_lake x (hlake k _ hx), (RS.refGap_chain k hx).2]
  refine congrArg hP (Place.ext_val hxy.1 ?_)
  have := x.2.2
  have := hcount k _ hx
  show y.2.1 = min x.2.1 (P.count (S.chainDart k x.1))
  rw [hxy.2]
  omega

end Refinements

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting
