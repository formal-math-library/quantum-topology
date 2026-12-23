/-
Values of weights of sheets in the lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CornerValue
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.SheetFalls
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Groups

/-!
# Cycles on a sheet in the lakes

Let weights on the points of a stack of sheets, equal at both ends of each arc, vanish against
all values given at the vertices: they are a cycle. At each level the cycle is the change of values
on the gaps above the level, which near the boundary come from values of the regions of the lakes,
since the lakes are a sphere: round each vertex of the lakes what the cycle asks adds up to zero.

## Main results

* `PatternedComplex.Pattern.IsSheetHeight.exists_lakeValue`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex}

namespace Pattern

variable {Q : C.Pattern}

/-- A value kept along the rims of lakes is one on a lake. -/
private theorem eq_of_sameRegion_lake {φ : Fin C.size → ZMod 2}
    (hφn : ∀ e, C.kind e = .lake → φ (C.next e) = φ e) {d e : Fin C.size}
    (hd : C.kind d = .lake) (hde : C.SameRegion d e) : φ e = φ d := by
  obtain ⟨n, rfl⟩ := hde.exists_nat_pow_eq
  clear hde
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, hφn _ ((C.kind_eq_of_sameRegion ⟨n, by simp⟩).trans hd), ih]

namespace IsSheetHeight

variable {g : Place Q.count → ℤ} (h : Q.IsSheetHeight g) {j : ℤ} {w : Point Q.count → ZMod 2}
  (harc : ∀ p, w (Q.arc p) = w p)
  (hw : ∀ G : Point Q.count → ZMod 2, (∀ p, G (Q.flipPoint p) = G p) →
    (∀ p, G (Q.gluePoint p) = G p) → ∑ p, w p * G p = 0)
include h harc hw

open scoped Classical in
omit harc hw in
/-- At a glued point on an edge into the boundary the changes cancel with the glued one. -/
private theorem add_gluePoint_eq_zero (hΓ : ∀ p, glueSum w (Q.arc p) = glueSum w p)
    (hΓg : ∀ p, glueSum w (Q.gluePoint p) = glueSum w p) {c : Place Q.count → ZMod 2}
    (hcg : ∀ x : Place Q.count, C.kind x.1 = .glued → c x + c (Q.glueGap x) =
      if ∀ e, circleSetoid C.flip C.glue x.1 e → C.kind e = .glued then 0
      else fallValue g j (glueSum w) x)
    {q : Point Q.count} (hk : C.kind q.1 = .glued)
    (hopen : ¬ ∀ e, circleSetoid C.flip C.glue q.1 e → C.kind e = .glued) :
    (c q.before + c q.place + if sheetLevel g q = j then w q else 0) +
      (c (Q.gluePoint q).before + c (Q.gluePoint q).place +
        if sheetLevel g (Q.gluePoint q) = j then w (Q.gluePoint q) else 0) = 0 := by
  set Γ := glueSum w
  let k : Place Q.count → ZMod 2 := fun x =>
    if ∀ e, circleSetoid C.flip C.glue x.1 e → C.kind e = .glued then 0 else fallValue g j Γ x
  have hk' : C.kind (Q.gluePoint q).1 = .glued := by rw [fst_gluePoint, C.kind_glue, hk]
  have h₁ : c q.before + c (Q.glueGap q.before) = k q.before := hcg q.before hk
  have h₂ : c (Q.gluePoint q).before + c (Q.glueGap (Q.gluePoint q).before) =
      k (Q.gluePoint q).before := hcg _ hk'
  rw [Q.glueGap_before hk] at h₁
  rw [Q.glueGap_before hk', Q.gluePoint_gluePoint] at h₂
  have hkb : k (Q.gluePoint q).before = k q.place := by
    have := h.fallValue_glueGap (j := j) hΓ hΓg (x := (Q.gluePoint q).before) hk'
    rw [Q.glueGap_before hk', Q.gluePoint_gluePoint] at this
    have hopen' : ¬ ∀ e, circleSetoid C.flip C.glue (Q.gluePoint q).before.1 e →
        C.kind e = .glued := fun hb => hopen fun e he => hb e
      (Setoid.trans' _ (Setoid.symm' _ (show circleSetoid C.flip C.glue q.1
        (Q.gluePoint q).before.1 by
          show circleSetoid C.flip C.glue q.1 (Q.gluePoint q).1
          rw [fst_gluePoint]; exact circleSetoid_right _ _ _)) he)
    simp only [k]
    rw [if_neg hopen', if_neg (show ¬ ∀ e, circleSetoid C.flip C.glue q.place.1 e → _ from
      hopen), this]
  have hadd := h.fallValue_add (j := j) hΓ hk
  have e₁ : k q.before = fallValue g j Γ q.before := if_neg hopen
  have e₂ : k q.place = fallValue g j Γ q.place := if_neg hopen
  have hΓq : Γ q = w q + w (Q.gluePoint q) := if_pos hk
  rw [← e₁, ← e₂, ← h₁] at hadd
  rw [hkb] at h₂
  rw [← h₂] at hadd
  simp only [(h.sheetLevel_eq q).2.2]
  by_cases hl : sheetLevel g q = j
  · rw [if_pos hl, hΓq] at hadd
    rw [if_pos hl, if_pos hl]
    linear_combination hadd + (CharTwo.add_self_eq_zero (w q + w (Q.gluePoint q)))
  · rw [if_neg hl] at hadd
    rw [if_neg hl, if_neg hl]
    linear_combination hadd

open scoped Classical in
omit harc in
/-- Round a point of the boundary the changes and the cycle add up to zero. -/
private theorem add_matePoint_eq_zero (hΓ : ∀ p, glueSum w (Q.arc p) = glueSum w p)
    (hΓg : ∀ p, glueSum w (Q.gluePoint p) = glueSum w p) {c : Place Q.count → ZMod 2}
    (hcf : ∀ x, c (Q.flipGap x) = c x)
    (hcg : ∀ x : Place Q.count, C.kind x.1 = .glued → c x + c (Q.glueGap x) =
      if ∀ e, circleSetoid C.flip C.glue x.1 e → C.kind e = .glued then 0
      else fallValue g j (glueSum w) x)
    {p : Point Q.count} (hp : C.kind p.1 ≠ .glued) :
    c p.before + c p.place + (if sheetLevel g p = j then glueSum w p else 0) +
      (c (Q.matePoint p).before + c (Q.matePoint p).place +
        if sheetLevel g (Q.matePoint p) = j then glueSum w (Q.matePoint p) else 0) = 0 := by
  let K : Finset (Point Q.count) :=
    Finset.univ.filter fun q => circleSetoid Q.flipPoint Q.gluePoint p q
  let u : Point Q.count → ZMod 2 := fun q =>
    c q.before + c q.place + if sheetLevel g q = j then w q else 0
  have hflipK : ∀ q, Q.flipPoint q ∈ K ↔ q ∈ K := fun q => by
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => Setoid.trans' _ h (Setoid.symm' _ (circleSetoid_left _ _ q)),
      fun h => Setoid.trans' _ h (circleSetoid_left _ _ q)⟩
  have hglueK : ∀ q, Q.gluePoint q ∈ K ↔ q ∈ K := fun q => by
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => Setoid.trans' _ h (Setoid.symm' _ (circleSetoid_right _ _ q)),
      fun h => Setoid.trans' _ h (circleSetoid_right _ _ q)⟩
  have hG : ∑ q ∈ K, (if sheetLevel g q = j then w q else 0) = 0 := by
    refine Eq.trans ?_ (hw (fun q => if q ∈ K ∧ sheetLevel g q = j then 1 else 0)
      (fun q => by simp only [hflipK, (h.sheetLevel_eq q).2.1])
      fun q => by simp only [hglueK, (h.sheetLevel_eq q).2.2])
    rw [← Finset.sum_filter]
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp
  have hu : ∑ q ∈ K, u q = 0 := by
    simp only [u, Finset.sum_add_distrib, hG, add_zero]
    rw [show ∑ q ∈ K, c q.place = ∑ q ∈ K, c q.before from
      (Finset.sum_equiv Q.flipPoint (fun q => (hflipK q).symm) fun q _ => by
        show _ = c (Q.flipPoint q).place
        rw [← Q.flipGap_before, hcf]).symm,
      CharTwo.add_self_eq_zero]
  have hpK : p ∈ K := by simp [K]
  have hmp : C.kind (Q.matePoint p).1 ≠ .glued := by
    rw [fst_matePoint]; exact kind_boundaryMate_ne hp
  have hmK : Q.matePoint p ∈ K := by
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Q.circleSetoid_iff_matePoint hp hmp).2 (Or.inr rfl)
  have hne : p ≠ Q.matePoint p := fun e => boundaryMate_ne hp (by rw [← fst_matePoint, ← e])
  rw [← Finset.add_sum_erase K u hpK, ← Finset.add_sum_erase (K.erase p) u
    (Finset.mem_erase.2 ⟨hne.symm, hmK⟩)] at hu
  have hrest : ∑ q ∈ (K.erase p).erase (Q.matePoint p), u q = 0 := by
    have hglued : ∀ q ∈ (K.erase p).erase (Q.matePoint p), C.kind q.1 = .glued := fun q hq => by
      simp only [Finset.mem_erase] at hq
      by_contra hk
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases (Q.circleSetoid_iff_matePoint hp hk).1 hq.2.2 with e | e
      exacts [hq.2.1 e, hq.1 e]
    refine Finset.sum_involution (fun q _ => Q.gluePoint q) (fun q hq => ?_)
      (fun q hq _ e => ?_) (fun q hq => ?_) fun q _ => Q.gluePoint_gluePoint q
    · simp only [Finset.mem_erase, K, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact h.add_gluePoint_eq_zero hΓ hΓg hcg (hglued q (by simpa [K] using hq)) fun hb =>
        hp (hb _ (circleSetoid_le (r := Setoid.comap Sigma.fst (circleSetoid C.flip C.glue))
          (fun z => show circleSetoid C.flip C.glue z.1 (Q.flipPoint z).1 by
            rw [fst_flipPoint]; exact circleSetoid_left _ _ _)
          (fun z => show circleSetoid C.flip C.glue z.1 (Q.gluePoint z).1 by
            rw [fst_gluePoint]; exact circleSetoid_right _ _ _)
          (Setoid.symm' _ hq.2.2)))
    · exact (C.glue_ne_iff _).2 (hglued q hq) (by rw [← fst_gluePoint, e])
    · have hk := hglued q hq
      simp only [Finset.mem_erase] at hq ⊢
      refine ⟨fun e => ?_, fun e => ?_, (hglueK q).2 hq.2.2⟩
      · exact hmp (by rw [← e, fst_gluePoint, C.kind_glue, hk])
      · exact hp (by rw [← e, fst_gluePoint, C.kind_glue, hk])
  rw [hrest, add_zero] at hu
  simpa only [u, glueSum, if_neg hp, if_neg hmp] using hu

open scoped Classical in
/-- What is left on the edges of the lakes vanishes against values round the vertices. -/
private theorem sum_mul_lakeChange_eq_zero (hcap : C.IsVertexCapped) (hopen : C.HasOpenSideEdges)
    (hmate : ∀ e, C.kind e = .lake → C.kind (C.boundaryMate e) = .lake) (hj : 0 ≤ j)
    {c K : Place Q.count → ZMod 2} (hcf : ∀ x, c (Q.flipGap x) = c x)
    (hcg : ∀ x : Place Q.count, C.kind x.1 = .glued → c x + c (Q.glueGap x) =
      if ∀ e, circleSetoid C.flip C.glue x.1 e → C.kind e = .glued then 0
      else fallValue g j (glueSum w) x)
    (hKc : ∀ d, K ⟨C.next d, 0⟩ = K ⟨d, Fin.last _⟩)
    {a : Fin C.size → ZMod 2} (ha : ∀ e, C.kind e = .lake → a (C.turn e) = a e) :
    ∑ e with C.kind e = .lake, a e *
      (K ⟨e, 0⟩ + K (Q.mateGap ⟨e, 0⟩) + (c ⟨e, 0⟩ + c (Q.mateGap ⟨e, 0⟩))) = 0 := by
  have hmlast : ∀ e, Q.mateGap ⟨e, 0⟩ = ⟨C.boundaryMate e, Fin.last _⟩ := fun e =>
    Place.ext_val rfl (by simp [val_mateGap, Q.count_boundaryMate])
  have hlk : ∀ e, C.kind e = .lake → C.kind e ≠ .glued := fun e he => by rw [he]; decide
  obtain ⟨A, hAr, hAg, hAv⟩ := exists_cornerValue hcap hopen
    (v := fun e => if C.kind e = .lake then a e else 0) fun x hx => by
      by_cases hl : C.kind x = .lake
      · have hl' : C.kind (C.next (C.boundaryMate x)) = .lake := by
          rw [next_apply, C.kind_next]; exact hmate x hl
        rw [if_pos hl, if_pos hl']
        exact ha x hl
      · rw [if_neg hl, if_neg fun e => hl ?_]
        rw [next_apply, C.kind_next] at e
        rw [← boundaryMate_boundaryMate (C := C) x]
        exact hmate _ e
  have hAlake : ∀ d, C.kind d = .lake → A d = a d := fun d hd => by
    rw [hAv d (hlk d hd), if_pos hd]
  have hAcap : ∀ d, C.kind d = .cap → A d = 0 := fun d hd => by
    rw [hAv d (by rw [hd]; decide), if_neg (by rw [hd]; decide)]
  have hturn : ∀ e, C.kind e = .lake ↔ C.kind (C.turn e) = .lake := fun e => by
    show _ ↔ C.kind (C.next (C.boundaryMate e)) = .lake
    rw [next_apply, C.kind_next]
    exact ⟨hmate e, fun he => by rw [← boundaryMate_boundaryMate (C := C) e]; exact hmate _ he⟩
  -- every end of an edge, and the glued regions there
  let F : Fin C.size → ZMod 2 := fun d => A d * c ⟨d, 0⟩ + A (C.next d) * c ⟨d, Fin.last _⟩
  have hall : ∑ d, F d = 0 := by
    rw [Finset.sum_add_distrib, show ∑ d, A (C.next d) * c ⟨d, Fin.last _⟩ =
      ∑ d, A d * c ⟨d, 0⟩ from (Finset.sum_equiv C.flip (by simp) fun d _ => by
        rw [next_flip, hAr, ← hcf ⟨d, 0⟩]
        exact congrArg (fun z => A d * c z) (Place.ext_val rfl
          (by simp [flipGap, reverseGap, Q.count_flip]))).symm, CharTwo.add_self_eq_zero]
  have hglued : ∑ d with C.kind d = .glued, F d = 0 := by
    refine Eq.trans ?_ (h.sum_mul_fallValue_eq_zero harc hw hj hAr hAg)
    rw [Finset.sum_add_distrib, show ∑ d with C.kind d = .glued,
      A (C.next d) * c ⟨d, Fin.last _⟩ = ∑ d with C.kind d = .glued, A d * c (Q.glueGap ⟨d, 0⟩)
      from (Finset.sum_equiv C.glue (fun d => by simp [C.kind_glue]) fun d hd => by
        rw [hAg d (Finset.mem_filter.1 hd).2]
        exact congrArg (fun z => A d * c z) (Place.ext_val rfl
          (by simp [glueGap, reverseGap, Q.count_glue]))).symm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← mul_add, hcg ⟨d, 0⟩ (Finset.mem_filter.1 hd).2]
  have hcapF : ∀ d, C.kind d = .cap → F d = 0 := fun d hd => by
    have hn : C.kind (C.next d) = .cap := (C.kind_next d).trans hd
    simp only [F, hAcap d hd, hAcap _ hn, zero_mul, add_zero]
  have hlakeF : ∑ d with C.kind d = .lake, F d = 0 := by
    rw [← hall, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d => C.kind d = .glued),
      hglued, zero_add]
    refine (Finset.sum_subset (fun d hd => ?_) fun d hd hne => hcapF d ?_).symm ▸ rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact hlk d hd
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd hne
      cases hk : C.kind d
      exacts [absurd hk hd, absurd hk hne, rfl]
  have hKsum : ∑ e with C.kind e = .lake, a e * K (Q.mateGap ⟨e, 0⟩) =
      ∑ e with C.kind e = .lake, a e * K ⟨e, 0⟩ := by
    refine Finset.sum_equiv C.turn (fun e => by simpa using hturn e) fun e he => ?_
    rw [ha e (Finset.mem_filter.1 he).2, hmlast, ← hKc]
    rfl
  have hcsum : ∑ e with C.kind e = .lake, a e * c (Q.mateGap ⟨e, 0⟩) =
      ∑ d with C.kind d = .lake, A (C.next d) * c ⟨d, Fin.last _⟩ := by
    refine Finset.sum_equiv C.boundaryMate (fun e => ?_) fun e he => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hmate e,
        fun he => by rw [← boundaryMate_boundaryMate (C := C) e]; exact hmate _ he⟩
    · have hel := (Finset.mem_filter.1 he).2
      rw [hmlast, ← ha e hel, ← hAlake _ ((hturn e).1 hel)]
      rfl
  simp only [mul_add, Finset.sum_add_distrib, hKsum, CharTwo.add_self_eq_zero, zero_add,
    hcsum]
  rw [← hlakeF, Finset.sum_add_distrib]
  exact congrArg (· + _) (Finset.sum_congr rfl fun e he => by
    rw [hAlake e (Finset.mem_filter.1 he).2])

open scoped Classical in
omit harc hw in
/-- Below the level the values on the edges do not change across an edge of the boundary. -/
private theorem eq_mateGap_of_le {c : Place Q.count → ZMod 2}
    (hcf : ∀ x, c (Q.flipGap x) = c x)
    (hcg : ∀ x : Place Q.count, C.kind x.1 = .glued → c x + c (Q.glueGap x) =
      if ∀ e, circleSetoid C.flip C.glue x.1 e → C.kind e = .glued then 0
      else fallValue g j (glueSum w) x)
    {x : Place Q.count} (hx : C.kind x.1 ≠ .glued) (hle : g x ≤ j) :
    c x + c (Q.mateGap x) = 0 ∧ g (Q.mateGap x) ≤ j := by
  have hle' := Setoid.eqvGen_le
    (s := Setoid.ker fun z => (g z, if g z ≤ j then c z else 0)) (fun y z hyz => ?_)
    (Q.gapSetoid_boundaryMate hx x.2)
  · change (g x, if g x ≤ j then c x else 0) =
      (g (Q.mateGap x), if g (Q.mateGap x) ≤ j then c (Q.mateGap x) else 0) at hle'
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj hle'
    rw [if_pos hle, if_pos (e₁ ▸ hle)] at e₂
    exact ⟨by rw [← e₂, CharTwo.add_self_eq_zero], e₁ ▸ hle⟩
  · rcases hyz with rfl | ⟨hne, rfl⟩
    · show (g y, if g y ≤ j then c y else 0) =
        (g (Q.flipGap y), if g (Q.flipGap y) ≤ j then c (Q.flipGap y) else 0)
      rw [show g (Q.flipGap y) = g y from h.flip y, hcf]
    · have hk := (C.glue_ne_iff _).1 hne
      show (g y, if g y ≤ j then c y else 0) =
        (g (Q.glueGap y), if g (Q.glueGap y) ≤ j then c (Q.glueGap y) else 0)
      rw [show g (Q.glueGap y) = g y from h.glue y hk]
      refine Prod.ext rfl ?_
      dsimp only
      split_ifs with hy
      · have := hcg y hk
        simp only [fallValue_of_le hy, ite_self] at this
        exact CharTwo.add_eq_zero.1 this
      · rfl

omit harc hw in
/-- The values of the faces are one value below the level. -/
private theorem exists_eq_of_le {c K : Place Q.count → ZMod 2}
    {φ : Fin C.size → ZMod 2} {δ : Point Q.count → ZMod 2}
    (hδ : ∀ p, sheetLevel g p ≠ j → δ p = 0)
    (hKc : ∀ d, K ⟨C.next d, 0⟩ = K ⟨d, Fin.last _⟩)
    (hKp : ∀ p : Point Q.count, K p.place = K p.before + δ p)
    (hKn : ∀ a, K (Q.nextGap a) = K a)
    (hφreg : ∀ {d e}, C.kind d = .lake → C.SameRegion d e → φ e = φ d)
    (hcross : ∀ x : Place Q.count, C.kind x.1 = .lake →
      K x + φ x.1 + (K (Q.mateGap x) + φ (Q.mateGap x).1) = c x + c (Q.mateGap x))
    (hlow : ∀ x : Place Q.count, C.kind x.1 ≠ .glued → g x ≤ j →
      c x + c (Q.mateGap x) = 0 ∧ g (Q.mateGap x) ≤ j) :
    ∃ κ : ZMod 2, ∀ x : Place Q.count, C.kind x.1 = .lake → g x ≤ j → K x + φ x.1 = κ := by
  let φ' : Place Q.count → ZMod 2 := fun x => K x + φ x.1
  have hlk : ∀ e, C.kind e = .lake → C.kind e ≠ .glued := fun e he => by rw [he]; decide
  by_cases he : ∃ x : Place Q.count, C.kind x.1 = .lake ∧ g x ≤ j
  · obtain ⟨x₀, hk₀, hl₀⟩ := he
    refine ⟨φ' x₀, fun x hx hle => ?_⟩
    refine Setoid.eqvGen_le (s := Setoid.ker φ') (fun a b hab => ?_) (h.low j x x₀ hx hk₀ hle hl₀)
    obtain ⟨ha, hb, hla, hlb, rfl | rfl | rfl⟩ := hab
    · have := hcross a ha
      rw [(hlow a (hlk _ ha) hla).1] at this
      exact CharTwo.add_eq_zero.1 this
    · show K a + φ a.1 = K (Q.nextGap a) + φ (Q.nextGap a).1
      rw [hKn]
      refine congrArg (K a + ·) (hφreg ha ?_).symm
      rw [nextGap_eq]
      by_cases hp : Q.chordPerm (Q.succPerm a) = Q.succPerm a
      · rw [hp, coe_succPerm]
        exact sameRegion_succPlace a
      · obtain ⟨p, hp'⟩ := Q.exists_place_of_chordPerm_ne hp
        rw [← hp', chordPerm_place]
        refine Perm.SameCycle.trans (sameRegion_succPlace a) ?_
        rw [← coe_succPerm, ← hp']
        exact Q.sameRegion_arc p
    · show K a + φ a.1 = K (succPlace Q.count a) + φ (succPlace Q.count a).1
      rw [hφreg ha (sameRegion_succPlace a)]
      refine congrArg (· + φ a.1) ?_
      rcases succPlace_eq_corner_or_place a with ⟨hae, e⟩ | ⟨p, rfl, e⟩
      · rw [e, hKc, ← hae]
      · rw [e, hKp]
        rw [e] at hlb
        have hne : sheetLevel g p ≠ j := by
          have := h.height.step p
          simp only [sheetLevel]
          omega
        rw [hδ p hne, add_zero]
  · exact ⟨0, fun x hx hle => absurd ⟨x, hx, hle⟩ he⟩

omit harc hw in
open scoped Classical in
/-- There are values on the edges changing at glued regions by the falls to the level. -/
private theorem exists_fallChange (hΓ : ∀ p, glueSum w (Q.arc p) = glueSum w p)
    (hΓg : ∀ p, glueSum w (Q.gluePoint p) = glueSum w p) :
    ∃ c : Place Q.count → ZMod 2, (∀ x, c (Q.flipGap x) = c x) ∧
      ∀ x : Place Q.count, C.kind x.1 = .glued → c x + c (Q.glueGap x) =
        if ∀ e, circleSetoid C.flip C.glue x.1 e → C.kind e = .glued then 0
        else fallValue g j (glueSum w) x := by
  refine exists_gapChange (Q := Q) _ (fun x hx => ?_) fun x _ hne => ?_
  · have hiff : (∀ e, circleSetoid C.flip C.glue (Q.glueGap x).1 e → C.kind e = .glued) ↔
        ∀ e, circleSetoid C.flip C.glue x.1 e → C.kind e = .glued :=
      forall_congr' fun e => imp_congr_left ⟨Setoid.trans' _ (circleSetoid_right _ _ x.1),
        Setoid.trans' _ (Setoid.symm' _ (circleSetoid_right _ _ x.1))⟩
    simp only [hiff, h.fallValue_glueGap hΓ hΓg hx]
  · simp only [ne_eq, ite_eq_left_iff, not_forall] at hne
    obtain ⟨⟨e, he, hk⟩, -⟩ := hne
    exact ⟨e, he, hk⟩

open scoped Classical in
/-- **Values in the lakes.** There are values on the edges, changing at glued regions by the falls
to a level, and values on the gaps without gluing, changing at the points of the level by the cycle,
zero below it, and changing across edges as the values on those do. -/
theorem exists_lakeValue (hcap : C.IsVertexCapped) (hopen : C.HasOpenSideEdges)
    (hmate : ∀ e, C.kind e = .lake → C.kind (C.boundaryMate e) = .lake)
    (hpot : ∀ ω : Fin C.size → ZMod 2, (∀ e, C.kind e = .lake → ω (C.boundaryMate e) = ω e) →
      (∀ a : Fin C.size → ZMod 2, (∀ e, C.kind e = .lake → a (C.turn e) = a e) →
        ∑ e with C.kind e = .lake, a e * ω e = 0) →
      ∃ φ : Fin C.size → ZMod 2, (∀ e, C.kind e = .lake → φ (C.next e) = φ e) ∧
        ∀ e, C.kind e = .lake → φ e + φ (C.boundaryMate e) = ω e)
    (hj : 0 ≤ j) :
    ∃ c ψ : Place Q.count → ZMod 2,
      (∀ x, c (Q.flipGap x) = c x) ∧
      (∀ x : Place Q.count, C.kind x.1 = .glued → c x + c (Q.glueGap x) =
        if ∀ e, circleSetoid C.flip C.glue x.1 e → C.kind e = .glued then 0
        else fallValue g j (glueSum w) x) ∧
      (∀ d, C.kind d ≠ .glued → ψ ⟨C.next d, 0⟩ = ψ ⟨d, Fin.last _⟩) ∧
      (∀ p : Point Q.count, C.kind p.1 ≠ .glued →
        ψ p.place = ψ p.before + if sheetLevel g p = j then glueSum w p else 0) ∧
      (∀ x : Place Q.count, C.kind x.1 ≠ .glued → g x ≤ j → ψ x = 0) ∧
      ∀ x : Place Q.count, C.kind x.1 ≠ .glued →
        ψ x + ψ (Q.mateGap x) = c x + c (Q.mateGap x) := by
  set Γ := glueSum w
  have hΓ : ∀ p, Γ (Q.arc p) = Γ p := glueSum_arc harc
  have hΓg : ∀ p, Γ (Q.gluePoint p) = Γ p := glueSum_gluePoint w
  obtain ⟨c, hcf, hcg⟩ := h.exists_fallChange (j := j) hΓ hΓg
  -- at a point of the boundary
  let δ : Point Q.count → ZMod 2 := fun p => if sheetLevel g p = j then Γ p else 0
  have hδ : ∀ p, δ (Q.arc p) = δ p := fun p => by
    simp only [δ, (h.sheetLevel_eq p).1, hΓ]
  have hpoint := fun p hp => h.add_matePoint_eq_zero hw hΓ hΓg hcf hcg (p := p) hp
  obtain ⟨K, hKc, hKp, hKn⟩ := Q.exists_faceValue δ hδ
  -- what is left on each edge of the lakes
  let E : Place Q.count → ZMod 2 := fun x => K x + K (Q.mateGap x) + (c x + c (Q.mateGap x))
  have hEp : ∀ p : Point Q.count, C.kind p.1 ≠ .glued → E p.place = E p.before := fun p hp => by
    have hb : Q.mateGap p.before = (Q.matePoint p).place := Q.mateGap_gapBefore hp
    have hpl : Q.mateGap p.place = (Q.matePoint p).before := Q.mateGap_place hp
    simp only [E, hb, hpl, hKp]
    linear_combination hpoint p hp -
      CharTwo.add_self_eq_zero (c p.before + c (Q.matePoint p).place + δ (Q.matePoint p))
  have hEd : ∀ x : Place Q.count, C.kind x.1 ≠ .glued → E x = E ⟨x.1, 0⟩ := by
    rintro ⟨d, i, hi⟩ hd
    induction i with
    | zero => rfl
    | succ i ih => exact (hEp ⟨d, ⟨i, by omega⟩⟩ hd).trans (ih (by omega) hd)
  have hEm : ∀ x, E (Q.mateGap x) = E x := fun x => by
    simp only [E, mateGap_mateGap]
    ring
  have hmlast : ∀ e, Q.mateGap ⟨e, 0⟩ = ⟨C.boundaryMate e, Fin.last _⟩ := fun e =>
    Place.ext_val rfl (by simp [val_mateGap, Q.count_boundaryMate])
  have hlk : ∀ e, C.kind e = .lake → C.kind e ≠ .glued := fun e he => by rw [he]; decide
  obtain ⟨φ, hφn, hφm⟩ := hpot (fun e => E ⟨e, 0⟩) (fun e he => by
    rw [← hEm ⟨e, 0⟩, hmlast]
    exact (hEd ⟨C.boundaryMate e, Fin.last _⟩ (hlk _ (hmate e he))).symm) fun a ha =>
      h.sum_mul_lakeChange_eq_zero harc hw hcap hopen hmate hj hcf hcg hKc ha
  -- the values of the faces
  let φ' : Place Q.count → ZMod 2 := fun x => K x + φ x.1
  have hφreg : ∀ {d e}, C.kind d = .lake → C.SameRegion d e → φ e = φ d :=
    fun hd hde => eq_of_sameRegion_lake hφn hd hde
  have hcross : ∀ x : Place Q.count, C.kind x.1 = .lake →
      φ' x + φ' (Q.mateGap x) = c x + c (Q.mateGap x) := fun x hx => by
    have := hφm x.1 hx
    rw [← hEd x (hlk _ hx)] at this
    simp only [φ', fst_mateGap, E] at this ⊢
    linear_combination this + CharTwo.add_self_eq_zero (K x + K (Q.mateGap x))
  have hlow := fun x hx hle => h.eq_mateGap_of_le (x := x) hcf hcg hx hle
  obtain ⟨κ, hκ⟩ := h.exists_eq_of_le (δ := δ) (fun p hp => if_neg hp) hKc hKp hKn hφreg hcross
    hlow
  refine ⟨c, fun x => if C.kind x.1 = .lake then φ' x + κ else 0, hcf, hcg, fun d hd => ?_,
    fun p hp => ?_, fun x hx hle => ?_, fun x hx => ?_⟩
  · have hk : C.kind (C.next d) = C.kind d := C.kind_next d
    by_cases hl : C.kind d = .lake
    · simp only [hk, hl, if_true, φ', hKc, hφn d hl]
    · simp only [hk, hl, if_false]
  · cases hk : C.kind p.1 with
    | glued => exact absurd hk hp
    | cap => exact absurd p.2.2 (by simp [Q.count_eq_zero_of_cap _ hk])
    | lake =>
      have := hKp p
      simp only [Point.place, Point.before, hk, if_true, φ', δ] at this ⊢
      rw [this]
      ring
  · by_cases hl : C.kind x.1 = .lake
    · simp only [hl, if_true, φ', hκ x hl hle, CharTwo.add_self_eq_zero]
    · simp only [hl, if_false]
  · by_cases hl : C.kind x.1 = .lake
    · have hl' : C.kind (Q.mateGap x).1 = .lake := hmate _ hl
      simp only [hl, hl', if_true]
      linear_combination hcross x hl + CharTwo.add_self_eq_zero κ
    · have hcapx : C.kind x.1 = .cap := by
        cases hk : C.kind x.1
        exacts [absurd hk hx, absurd hk hl, rfl]
      have hl' : C.kind (Q.mateGap x).1 ≠ .lake := fun e => hl <| by
        rw [← boundaryMate_boundaryMate (C := C) x.1]
        exact hmate _ e
      simp only [hl, hl', if_false, add_zero, (hlow x hx ((h.cap x hcapx).symm ▸ hj)).1]

end IsSheetHeight

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
