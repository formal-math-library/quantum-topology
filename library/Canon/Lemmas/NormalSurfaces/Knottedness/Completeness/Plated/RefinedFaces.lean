/-
The faces of a pattern on a cell seen in a refinement.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.RefinedSetup

/-!
# Faces in a refinement

Steps inside refined faces join all the gaps that stand for one face of the cell: below a height
one turns inside the faces to the rim and follows it to the fall.

## Main results

* `PatternedComplex.IsRefinement.IsPushed.faceSetoid_refGap_iff`: the refined faces are the faces.
* `PatternedComplex.IsRefinement.IsPushed.side_eq_of_eqvGen`: the sides are kept in refined faces.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

namespace IsRefinement

variable {X Y : PatternedComplex} {cell : Fin X.size → Prop}
  {path : Fin X.size → List (Fin Y.size)} {face : Fin Y.size → Fin X.size}
variable {P : X.Pattern} {hP : Place P.count → ℤ} {Q : Y.Pattern}

namespace Setup

variable {H : Place Q.count → ℤ} (s : Setup cell path face P hP Q H)
include s

omit s in
/-- The place after the last of a dart. -/
private theorem succPlace_last (e : Fin Y.size) :
    succPlace Q.count ⟨e, Fin.last _⟩ = ⟨Y.next e, 0⟩ :=
  dif_neg (by simp)

/-- Turning inside a face keeps the fall up to steps. -/
private theorem turn_chain {l : ℤ} (hl : 0 ≤ l) (n : ℕ) :
    ∀ e, Y.kind e = .lake → (∀ m < n, ¬ Y.IsRim cell path ((⇑Y.turn)^[m] e)) →
      l < H ⟨e, 0⟩ →
      Relation.EqvGen (IsRefinedStep Q cell path) (s.fallGap l ⟨e, 0⟩)
          (s.fallGap l ⟨(⇑Y.turn)^[n] e, 0⟩) ∧
        l < H ⟨(⇑Y.turn)^[n] e, 0⟩ := by
  induction n with
  | zero => exact fun e _ _ hle => ⟨.refl _, hle⟩
  | succ n ih =>
    intro e he hnr hle
    have hr : ¬ Y.IsRim cell path e := hnr 0 (Nat.succ_pos n)
    have hc := s.count e he
    rw [refCount, if_neg hr] at hc
    have hd : H ⟨e, 0⟩ = (depth P hP cell path face e : ℤ) := by
      have := s.apply_tail he hr (i := 0) (by omega) (Nat.zero_le _)
      simpa using this
    have hi : depth P hP cell path face e - (l + 1).toNat < Q.count e := by omega
    generalize hi' : depth P hP cell path face e - (l + 1).toNat = i at hi
    let p : Point Q.count := ⟨e, ⟨i, hi⟩⟩
    have hpb : H p.before = l + 1 := by
      rw [show p.before = ⟨e, ⟨i, by omega⟩⟩ from Place.ext_val rfl rfl,
        s.apply_tail he hr _ (by omega)]
      omega
    have hpp : H p.place = l := by
      rw [show p.place = ⟨e, ⟨i + 1, by omega⟩⟩ from Place.ext_val rfl rfl,
        s.apply_tail he hr _ (by omega)]
      omega
    have hG : s.fallGap l ⟨e, 0⟩ = p.before := by
      rw [← s.fallGap_self (by omega) hpp.le]
      exact s.fallGap_dart hl he (Nat.zero_le i) (by omega) fun k _ hk => by
        rw [s.apply_tail he hr _ (by omega)]
        omega
    let m := Y.boundaryMate e
    have hm : Y.kind m = .lake := s.refinement.kind_mate e he
    have hmr : ¬ Y.IsRim cell path m := mt s.refinement.isRim_boundaryMate_iff.1 hr
    have hcm : Q.count m = Q.count e := Q.count_boundaryMate e
    have hcm' := s.count m hm
    rw [refCount, if_neg hmr, show Y.boundaryMate m = e from boundaryMate_boundaryMate e] at hcm'
    have hw : Q.mateGap p.before = ⟨m, ⟨Q.count e - i, by omega⟩⟩ :=
      Place.ext_val (Q.fst_mateGap _) (Q.val_mateGap _)
    have hwk : Y.kind (Q.mateGap p.before).1 = .lake := by
      rw [Q.fst_mateGap]
      exact hm
    have hwv : H (Q.mateGap p.before) = l + 1 := by
      rw [s.apply _ hwk, s.standsFor_mateGap (x := p.before) he hr,
        ← s.apply p.before he, hpb]
    have hGw : s.fallGap l (Q.mateGap p.before) = s.fallGap l ⟨m, Fin.last _⟩ := by
      rw [hw]
      exact s.fallGap_dart hl hm (by omega) (Nat.lt_succ_self _) fun k hk hk' => by
        rw [s.apply_head hm hmr _ (by omega)]
        omega
    have hturn : Y.turn e = Y.next m := turn_apply e
    have hlast : l < H ⟨m, Fin.last _⟩ := by
      rw [show (⟨m, Fin.last _⟩ : Place Q.count) = ⟨m, ⟨Q.count m, Nat.lt_succ_self _⟩⟩ from
        Place.ext_val rfl rfl, s.apply_head hm hmr _ (by omega)]
      omega
    have hnext : l < H ⟨Y.turn e, 0⟩ := by
      rw [hturn, s.height.corner]
      exact hlast
    have hcorner : s.fallGap l ⟨Y.turn e, 0⟩ = s.fallGap l ⟨m, Fin.last _⟩ := by
      rw [hturn, ← succPlace_last m]
      refine s.fallGap_succPlace hl hm hlast ?_
      rw [succPlace_last m, ← hturn]
      exact hnext
    have hk' : Y.kind (Y.turn e) = .lake := by
      rw [hturn, next_apply, Y.kind_next]
      exact hm
    obtain ⟨h₁, h₂⟩ := ih (Y.turn e) hk' (fun j hj => by
      rw [← iterate_succ_apply]
      exact hnr (j + 1) (by omega)) hnext
    rw [iterate_succ_apply]
    refine ⟨.trans _ _ _ ?_ h₁, h₂⟩
    rw [hG, hcorner, ← hGw]
    exact .trans _ _ _ (.rel _ _ ⟨he, .inr ⟨hr, rfl⟩⟩) (s.eqvGen_fallGap hl hwk hwv)

/-- A step along the rim keeps the fall up to steps. -/
private theorem step_chain {l : ℤ} (hl : 0 ≤ l) {r r' : Fin Y.size} (hr : Y.kind r = .lake)
    (hstep : Y.IsRimStep (Y.IsRim cell path) r r') (hlr : l < H ⟨r, Fin.last _⟩) :
    Relation.EqvGen (IsRefinedStep Q cell path) (s.fallGap l ⟨r, Fin.last _⟩)
        (s.fallGap l ⟨r', 0⟩) ∧
      l < H ⟨r', 0⟩ := by
  obtain ⟨n, rfl, -, hnr⟩ := hstep
  have h₁ : l < H ⟨Y.next r, 0⟩ := by rwa [s.height.corner]
  have hk : Y.kind (Y.next r) = .lake := by rwa [next_apply, Y.kind_next]
  have e : s.fallGap l ⟨Y.next r, 0⟩ = s.fallGap l ⟨r, Fin.last _⟩ := by
    rw [← succPlace_last r]
    exact s.fallGap_succPlace hl hr hlr (by rwa [succPlace_last r])
  rw [← e]
  exact s.turn_chain hl n _ hk hnr h₁

/-- A lift stands for its gap. -/
private theorem apply_lift {K : Place P.count} (hK : cell K.1) {z : Place Q.count}
    (hz : IsLift path K z) :
    z.1 ∈ path K.1 ∧ Y.kind z.1 = .lake ∧ H z = hP K ∧
      standsFor P hP cell path face z = K := by
  obtain ⟨e, he, hmem⟩ := s.refinement.exists_segDart hK
  obtain rfl : z.1 = e := Option.some_inj.1 (hz.1.symm.trans he)
  have hk := s.refinement.kind_path _ hK _ hmem
  have hμ : standsFor P hP cell path face z = K := by
    rw [standsFor, s.refinement.refGap_rim hK hmem, if_pos he]
    refine Place.ext_val rfl ?_
    show min z.2.1 (P.count K.1) = K.2.1
    rw [hz.2]
    exact min_eq_left (Nat.le_of_lt_succ K.2.2)
  exact ⟨hmem, hk, by rw [s.apply z hk, hμ], hμ⟩

/-- A gap of the cell has a lift. -/
private theorem exists_lift {K : Place P.count} (hK : cell K.1) :
    ∃ z : Place Q.count, IsLift path K z := by
  obtain ⟨e, he, hmem⟩ := s.refinement.exists_segDart hK
  have hc : Q.count e = P.count K.1 := by
    rw [s.count e (s.refinement.kind_path _ hK e hmem), s.refinement.refCount_rim hK hmem, if_pos
        he]
  exact ⟨⟨e, ⟨K.2.1, by rw [hc]; exact K.2.2⟩⟩, he, rfl⟩

omit s in
/-- A gap has one lift. -/
private theorem lift_unique {K : Place P.count} {z z' : Place Q.count}
    (h : IsLift path K z) (h' : IsLift path K z') : z = z' :=
  Place.ext_val (Option.some_inj.1 (h.1.symm.trans h'.1)) (h.2.trans h'.2.symm)

/-- Along a path the fall is kept up to steps. -/
private theorem path_chain {l : ℤ} (hl : 0 ≤ l) {a : Fin X.size} (ha : cell a) {i j : ℕ}
    (hij : i < j) (hj : j < (path a).length)
    (hzero : ∀ k (hk : k < j), i < k → Q.count ((path a)[k]'(hk.trans hj)) = 0)
    (hli : l < H ⟨(path a)[i]'(hij.trans hj), Fin.last _⟩) :
    Relation.EqvGen (IsRefinedStep Q cell path)
        (s.fallGap l ⟨(path a)[i]'(hij.trans hj), Fin.last _⟩)
        (s.fallGap l ⟨(path a)[j], 0⟩) ∧
      l < H ⟨(path a)[j], 0⟩ := by
  have hz : ∀ k (hk : k + 1 < (path a).length),
      Y.IsRimStep (Y.IsRim cell path) ((path a)[k]'(Nat.lt_of_succ_lt hk)) ((path a)[k + 1]'hk) :=
    fun k hk => s.refinement.step a ha ((path a)[k]'(Nat.lt_of_succ_lt hk), (path a)[k + 1]'hk) (by
      rw [List.mem_iff_getElem]
      exact ⟨k, by simp; omega, by simp⟩)
  induction j, hij using Nat.le_induction with
  | base =>
    exact s.step_chain hl (s.refinement.kind_path a ha _ (List.getElem_mem _)) (hz i hj) hli
  | succ j hij ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega) (fun k hk hik => hzero k (by omega) hik) hli
    have e : (⟨(path a)[j], 0⟩ : Place Q.count) = ⟨(path a)[j], Fin.last _⟩ :=
      Place.ext_val rfl (by simp [hzero j (by omega) hij])
    rw [e] at h₁ h₂
    obtain ⟨h₃, h₄⟩ := s.step_chain hl (s.refinement.kind_path a ha _ (List.getElem_mem _))
      (hz j hj) h₂
    exact ⟨.trans _ _ _ h₁ h₃, h₄⟩

omit s in
/-- The place of the end edge in a path. -/
private theorem seg_index (h : IsRefinement cell path face) {a : Fin X.size} (ha : cell a)
    {k : ℕ} (hk : k < (path a).length) :
    segDart path a = some ((path a)[k]'hk) ↔
      if a < X.flip a then k = 0 else k + 1 = (path a).length := by
  have hnd := h.nodup_path a ha
  rw [segDart]
  split
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj,
      hnd.getElem_inj_iff]
    exact eq_comm
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj,
      hnd.getElem_inj_iff]
    omega

/-- Off the end edge a path has no points. -/
private theorem count_eq_zero {a : Fin X.size} (ha : cell a) {k : ℕ}
    (hk : k < (path a).length)
    (hne : ¬ if a < X.flip a then k = 0 else k + 1 = (path a).length) :
    Q.count ((path a)[k]'hk) = 0 := by
  rw [s.count _ (s.refinement.kind_path a ha _ (List.getElem_mem hk)),
    s.refinement.refCount_rim ha (List.getElem_mem hk),
    if_neg (mt (seg_index s.refinement ha hk).1 hne)]

/-- The gap at the tail of a dart of the rim falls like that it stands for. -/
private theorem start_chain {l : ℤ} (hl : 0 ≤ l) {r : Fin Y.size}
    (hr : Y.IsRim cell path r) (hlr : l < H ⟨r, 0⟩) {z : Place Q.count}
    (hz : IsLift path (startGap P cell path face r) z) :
    Relation.EqvGen (IsRefinedStep Q cell path) (s.fallGap l ⟨r, 0⟩) (s.fallGap l z) := by
  obtain ⟨a, ha, hmem⟩ := hr
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hmem
  have hstart := s.refinement.startGap_eq (P := P) ha hmem
  have hnd := s.refinement.nodup_path a ha
  have hhead : (path a).head? = some ((path a)[k]'hk) ↔ k = 0 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj,
      hnd.getElem_inj_iff]
    exact eq_comm
  simp only [hhead] at hstart
  rw [hstart] at hz
  have hcell : cell (startGap P cell path face ((path a)[k]'hk)).1 := by
    rwa [fst_startGap, s.refinement.owner_eq ha hmem]
  by_cases hlt : a < X.flip a
  · rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [if_pos (.inl rfl)] at hz
      have hseg := (seg_index s.refinement ha hk).2 (by rw [if_pos hlt])
      rw [show z = ⟨(path a)[0]'hk, 0⟩ from
        lift_unique hz (⟨hseg, rfl⟩ : IsLift path (⟨a, 0⟩ : Place P.count) _)]
      exact .refl _
    rw [if_neg (by rintro (e | e); exacts [hpos.ne' e, e hlt])] at hz
    have h0 : 0 < (path a).length := by omega
    have hseg := (seg_index s.refinement ha h0).2 (by rw [if_pos hlt])
    obtain ⟨-, hzk, hzv, -⟩ := s.apply_lift (K := ⟨a, Fin.last _⟩) ha hz
    have hz' : z = ⟨(path a)[0]'h0, Fin.last _⟩ := by
      have hc : Q.count ((path a)[0]'h0) = P.count a := by
        rw [s.count _ (s.refinement.kind_path a ha _ (List.getElem_mem h0)),
          s.refinement.refCount_rim ha (List.getElem_mem h0), if_pos hseg]
      exact lift_unique hz ⟨hseg, by simp [hc]⟩
    subst hz'
    have hval : H ⟨(path a)[k]'hk, 0⟩ = hP ⟨a, Fin.last _⟩ := by
      rw [s.apply _ (s.refinement.kind_path a ha _ hmem), standsFor, s.refinement.refGap_rim ha
          hmem,
        if_neg (fun e => hpos.ne' (by simpa [if_pos hlt] using (seg_index s.refinement ha hk).1 e)),
        hstart, if_neg (by rintro (e | e); exacts [hpos.ne' e, e hlt])]
    exact .symm _ _ (s.path_chain hl ha hpos hk
      (fun j hj hj0 => s.count_eq_zero ha (hj.trans hk) (by rw [if_pos hlt]; omega))
      (by omega)).1
  · rw [if_pos (.inr hlt)] at hz
    have hlast : (path a).length - 1 < (path a).length := by omega
    have hseg := (seg_index s.refinement ha hlast).2 (by rw [if_neg hlt]; omega)
    rw [show z = ⟨(path a)[(path a).length - 1]'hlast, 0⟩ from
      lift_unique hz (⟨hseg, rfl⟩ : IsLift path (⟨a, 0⟩ : Place P.count) _)]
    rcases (show k = (path a).length - 1 ∨ k < (path a).length - 1 by omega) with hk' | hk'
    · subst hk'
      exact .refl _
    have hck := s.count_eq_zero ha hk (by rw [if_neg hlt]; omega)
    have e : (⟨(path a)[k]'hk, 0⟩ : Place Q.count) = ⟨(path a)[k]'hk, Fin.last _⟩ :=
      Place.ext_val rfl (by simp [hck])
    rw [e] at hlr ⊢
    exact (s.path_chain hl ha hk' hlast
      (fun j hj _ => s.count_eq_zero ha (hj.trans hlast) (by rw [if_neg hlt]; omega)) hlr).1

/-- Past a corner of the cell the fall is kept up to steps. -/
private theorem corner_chain {l : ℤ} (hl : 0 ≤ l) {a : Fin X.size} (ha : cell a)
    (hla : l < hP ⟨a, Fin.last _⟩) {z z' : Place Q.count}
    (hz : IsLift path (⟨a, Fin.last _⟩ : Place P.count) z)
    (hz' : IsLift path (⟨X.next a, 0⟩ : Place P.count) z') :
    Relation.EqvGen (IsRefinedStep Q cell path) (s.fallGap l z) (s.fallGap l z') := by
  have h0 : 0 < (path a).length := List.length_pos_iff.2 (s.refinement.path_ne_nil a ha)
  have hlast : (path a).length - 1 < (path a).length := by omega
  set r := (path a)[(path a).length - 1]'hlast with hr
  have hgl : (path a).getLast? = some r := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast]
  have ha' := (s.refinement.cell_next a).2 ha
  have hne := s.refinement.path_ne_nil _ ha'
  have hstep := s.refinement.step_next a ha r hgl _ (List.head?_eq_some_head hne)
  obtain ⟨hzm, hzk, hzv, -⟩ := s.apply_lift (K := ⟨a, Fin.last _⟩) ha hz
  have hrk := s.refinement.kind_path a ha r (List.getElem_mem hlast)
  have hend : Relation.EqvGen (IsRefinedStep Q cell path) (s.fallGap l z)
      (s.fallGap l ⟨r, Fin.last _⟩) ∧ l < H ⟨r, Fin.last _⟩ := by
    obtain ⟨e, he, hmem⟩ := s.refinement.exists_segDart ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hmem
    have hz1 : z.1 = (path a)[i]'hi := Option.some_inj.1 (hz.1.symm.trans he)
    have hzlast : z = ⟨(path a)[i]'hi, Fin.last _⟩ := by
      refine Place.ext_val hz1 ?_
      rw [hz.2, Fin.val_last, Fin.val_last, s.count _ (s.refinement.kind_path a ha _ hmem),
        s.refinement.refCount_rim ha hmem, if_pos he]
    subst hzlast
    rcases (show i = (path a).length - 1 ∨ i < (path a).length - 1 by omega) with hi' | hi'
    · subst hi'
      exact ⟨.refl _, hla.trans_eq hzv.symm⟩
    have hlt : a < X.flip a := by
      by_contra hlt
      have := (seg_index s.refinement ha hi).1 he
      rw [if_neg hlt] at this
      omega
    have hi0 : i = 0 := by simpa [if_pos hlt] using (seg_index s.refinement ha hi).1 he
    obtain ⟨h₁, h₂⟩ := s.path_chain hl ha hi' hlast
      (fun j hj hij => s.count_eq_zero ha (hj.trans hlast) (by rw [if_pos hlt]; omega))
      (by omega)
    have e : (⟨r, 0⟩ : Place Q.count) = ⟨r, Fin.last _⟩ :=
      Place.ext_val rfl (by
        simp [hr, s.count_eq_zero ha hlast (by rw [if_pos hlt]; omega)])
    exact ⟨e ▸ h₁, e ▸ h₂⟩
  obtain ⟨h₁, h₂⟩ := s.step_chain hl hrk hstep hend.2
  refine .trans _ _ _ hend.1 (.trans _ _ _ h₁
    (s.start_chain hl ⟨_, ha', List.head_mem hne⟩ h₂ ?_))
  rw [s.refinement.startGap_eq ha' (List.head_mem hne),
    if_pos (show _ ∨ ¬ X.next a < X.flip (X.next a) from .inl (List.head?_eq_some_head hne))]
  exact hz'

/-- Along the cell the fall is kept up to steps. -/
private theorem walk {l : ℤ} (hl : 0 ≤ l) (n : ℕ) :
    ∀ K : Place P.count, cell K.1 → ∀ q : Point P.count,
      (succPlace P.count)^[n] K = q.before →
      (∀ j ≤ n, l < hP ((succPlace P.count)^[j] K)) → hP q.place ≤ l →
      ∀ z zq : Place Q.count, IsLift path K z → IsLift path q.before zq →
      Relation.EqvGen (IsRefinedStep Q cell path) (s.fallGap l z) zq := by
  induction n with
  | zero =>
    intro K hK q hq habove hle z zq hz hzq
    rw [iterate_zero, id] at hq
    subst hq
    obtain rfl := lift_unique hz hzq
    obtain ⟨hmem, hk, hv, -⟩ := s.apply_lift hK hz
    have hc : Q.count z.1 = P.count q.1 := by
      rw [s.count _ hk, s.refinement.refCount_rim (a := q.1) hK hmem,
        if_pos (show segDart path q.1 = some z.1 from hz.1)]
    have hz2 : z.2.1 = q.2.1 := hz.2
    let pz : Point Q.count := ⟨z.1, ⟨q.2.1, by rw [hc]; exact q.2.2⟩⟩
    have e : z = pz.before := Place.ext_val rfl hz2
    obtain ⟨-, -, hv', -⟩ := s.apply_lift (K := q.place) hK
      (z := pz.place) ⟨hz.1, by simp [Point.place, pz]⟩
    have h0 : l < hP q.before := habove 0 le_rfl
    rw [e, s.fallGap_self (by rw [← e, hv]; exact h0) (by omega)]
    exact .refl _
  | succ n ih =>
    intro K hK q hq habove hle z zq hz hzq
    have h0 : l < hP K := habove 0 (Nat.zero_le _)
    have h1 : l < hP (succPlace P.count K) := habove 1 (by omega)
    have hK' : cell (succPlace P.count K).1 :=
      s.refinement.cell_of_sameRegion hK (sameRegion_succPlace K)
    obtain ⟨z', hz'⟩ := s.exists_lift hK'
    have hrec := ih (succPlace P.count K) hK' q (by rw [← iterate_succ_apply, hq])
      (fun j hj => by rw [← iterate_succ_apply]; exact habove (j + 1) (by omega)) hle z' zq hz' hzq
    refine .trans _ _ _ ?_ hrec
    rcases succPlace_eq_corner_or_place K with ⟨e, e'⟩ | ⟨p, rfl, e'⟩
    · rw [e] at hz h0
      rw [e'] at hz'
      exact s.corner_chain hl hK h0 hz hz'
    rw [e'] at hz' h1
    obtain ⟨-, hk, hv, -⟩ := s.apply_lift (K := p.before) hK hz
    obtain ⟨-, -, hv', -⟩ := s.apply_lift (K := p.place) hK hz'
    have h1' : z'.1 = z.1 := Option.some_inj.1 (hz'.1.symm.trans hz.1)
    have h2' : z'.2.1 = z.2.1 + 1 := by
      rw [hz'.2, hz.2]
      simp [Point.place, Point.before]
    have hlt : z.2.1 < Q.count z.1 := by
      have := z'.2.2
      have hc : Q.count z'.1 = Q.count z.1 := congrArg Q.count h1'
      omega
    have es : succPlace Q.count z = z' :=
      (dif_pos hlt).trans (Place.ext_val h1'.symm h2'.symm)
    rw [← es, s.fallGap_succPlace hl hk (by omega) (by rw [es]; omega)]
    exact .refl _

/-- A gap above zero is joined to the gap on the rim before the fall of its face. -/
private theorem exists_fall {x : Place Q.count} (hx : Y.kind x.1 = .lake) {l : ℤ} (hl : 0 ≤ l)
    (hlx : H x = l + 1) :
    ∃ (q : Point P.count) (z : Place Q.count), cell q.1 ∧ hP q.before = l + 1 ∧ hP q.place = l ∧
      IsLift path q.before z ∧ Relation.EqvGen (IsRefinedStep Q cell path) x z := by
  obtain ⟨p, hp⟩ := s.exists_isFall hl hx (by omega)
  obtain ⟨hpl, hpb, -⟩ := s.height.apply_fall hp
  have hpk : Y.kind p.1 = .lake :=
    (Y.kind_eq_of_sameRegion (IsHeight.IsFall.sameRegion hp)).trans hx
  have hxp := s.eqvGen_fallGap hl hx hlx
  rw [s.fallGap_eq hp] at hxp
  by_cases hr : Y.IsRim cell path p.1
  · obtain ⟨a, ha, hmem⟩ := hr
    have hc := s.count p.1 hpk
    rw [s.refinement.refCount_rim ha hmem] at hc
    by_cases hseg : segDart path a = some p.1
    swap
    · rw [if_neg hseg] at hc
      exact absurd p.2.2 (by omega)
    rw [if_pos hseg] at hc
    refine ⟨⟨a, ⟨p.2.1, by rw [← hc]; exact p.2.2⟩⟩, p.before, ha, ?_, ?_, ⟨hseg, rfl⟩, hxp⟩
    · rw [← (s.apply_lift (K := Point.before ⟨a, ⟨p.2.1, by rw [← hc]; exact p.2.2⟩⟩) ha
        (z := p.before) ⟨hseg, rfl⟩).2.2.1, hpb]
    · rw [← (s.apply_lift (K := Point.place ⟨a, ⟨p.2.1, by rw [← hc]; exact p.2.2⟩⟩) ha
        (z := p.place) ⟨hseg, rfl⟩).2.2.1, hpl]
  have hc := s.count p.1 hpk
  rw [refCount, if_neg hr] at hc
  have hid : p.2.1 < depth P hP cell path face p.1 := by
    by_contra hge
    rw [show p.place = ⟨p.1, ⟨p.2.1 + 1, by omega⟩⟩ from Place.ext_val rfl rfl,
      s.apply_head hpk hr _ (by omega)] at hpl
    rw [show p.before = ⟨p.1, ⟨p.2.1, by omega⟩⟩ from Place.ext_val rfl rfl,
      s.apply_head hpk hr _ (by omega)] at hpb
    omega
  have hpb' := hpb
  rw [show p.before = ⟨p.1, ⟨p.2.1, by omega⟩⟩ from Place.ext_val rfl rfl,
    s.apply_tail hpk hr _ hid.le] at hpb'
  have hG : s.fallGap l ⟨p.1, 0⟩ = p.before := by
    rw [← s.fallGap_self (l := l) (p := p) (by omega) hpl.le]
    exact s.fallGap_dart hl hpk (Nat.zero_le _) (by omega) fun k _ hk => by
      rw [s.apply_tail hpk hr _ (by omega)]
      omega
  have hex : ∃ n, Y.IsRim cell path ((⇑Y.turn)^[n] p.1) := by
    by_contra hno
    have h0 := coe_depth s.isDepth (cell := cell) (path := path) (face := face) p.1
    rw [tailGap, dif_neg hno, (baseGap_spec s.isDepth _).1] at h0
    omega
  classical
  obtain ⟨hT, hTl⟩ := s.turn_chain hl (Nat.find hex) p.1 hpk
    (fun m hm => Nat.find_min hex hm) (by
      rw [show (⟨p.1, 0⟩ : Place Q.count) = ⟨p.1, ⟨0, by omega⟩⟩ from Place.ext_val rfl rfl,
        s.apply_tail hpk hr _ (Nat.zero_le _)]
      omega)
  rw [hG] at hT
  set r := (⇑Y.turn)^[Nat.find hex] p.1
  have hrr : Y.IsRim cell path r := Nat.find_spec hex
  have hK : cell (startGap P cell path face r).1 := by
    obtain ⟨a, ha, hmem⟩ := hrr
    rwa [fst_startGap, s.refinement.owner_eq ha hmem]
  have hKv : hP (startGap P cell path face r) = H ⟨r, 0⟩ := by
    rw [s.apply _ (s.refinement.kind_of_isRim hrr)]
    have := s.isDepth.apply_eq (s.refinement.faceSetoid_refGap_zero (P := P) (hP := hP) s.isDepth r)
    rw [tailGap_of_isRim hrr] at this
    exact this.symm
  obtain ⟨q, hq⟩ := s.isDepth.exists_isFall (x := startGap P cell path face r) hl (by omega)
  obtain ⟨hql, hqb, -⟩ := s.isDepth.height.apply_fall hq
  have hqc : cell q.1 := s.refinement.cell_of_sameRegion hK (IsHeight.IsFall.sameRegion hq)
  obtain ⟨z, hz⟩ := s.exists_lift hK
  obtain ⟨zq, hzq⟩ := s.exists_lift (K := q.before) hqc
  obtain ⟨n, hn, habove, hle⟩ := hq
  exact ⟨q, zq, hqc, hqb, hql, hzq, .trans _ _ _ hxp (.trans _ _ _ hT (.trans _ _ _
    (s.start_chain hl hrr hTl hz) (s.walk hl n _ hK q hn habove hle z zq hz hzq)))⟩

/-- Gaps standing for one face are one refined face. -/
private theorem eqvGen_of_standsFor {x y : Place Q.count} (hx : Y.kind x.1 = .lake)
    (hy : Y.kind y.1 = .lake)
    (hxy : P.faceSetoid (standsFor P hP cell path face x) (standsFor P hP cell path face y)) :
    Relation.EqvGen (IsRefinedStep Q cell path) x y := by
  have hv : H x = H y := by
    rw [s.apply x hx, s.apply y hy, s.isDepth.apply_eq hxy]
  rcases (s.apply_nonneg hx).lt_or_eq with hpos | h0
  · obtain ⟨q, z, hq, hqb, hql, hz, hxz⟩ := s.exists_fall hx (l := H x - 1) (by omega) (by omega)
    obtain ⟨q', z', hq', hqb', hql', hz', hyz⟩ :=
      s.exists_fall hy (l := H x - 1) (by omega) (by omega)
    have hface : P.faceSetoid q.before q'.before := by
      rw [← (s.apply_lift hq hz).2.2.2, ← (s.apply_lift hq' hz').2.2.2]
      exact P.faceSetoid.iseqv.trans (P.faceSetoid.iseqv.symm (s.faceSetoid_of_eqvGen hxz))
        (P.faceSetoid.iseqv.trans hxy (s.faceSetoid_of_eqvGen hyz))
    have hf : IsHeight.IsFall hP q.before (H x - 1) q :=
      ⟨0, rfl, fun j hj => by rw [Nat.le_zero.1 hj, iterate_zero, id]; omega, by omega⟩
    have hf' : IsHeight.IsFall hP q'.before (H x - 1) q' :=
      ⟨0, rfl, fun j hj => by rw [Nat.le_zero.1 hj, iterate_zero, id]; omega, by omega⟩
    obtain rfl : q = q' :=
      IsHeight.isFall_unique ((s.isDepth.isFall_iff hface (by omega)).1 hf) hf'
    obtain rfl := lift_unique hz hz'
    exact .trans _ _ _ hxz (.symm _ _ hyz)
  · refine s.eqvGen_zero hx hy h0.symm (by omega) ?_
    have key : ∀ {a b : Place P.count}, P.faceSetoid a b → X.SameRegion a.1 b.1 := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        subst hab
        by_cases hlt : a.2.1 < P.count a.1
        · rw [Pattern.nextGap, dif_pos hlt]
          exact P.sameRegion_arc ⟨a.1, ⟨a.2.1, hlt⟩⟩
        · rw [Pattern.nextGap, dif_neg hlt]
          exact ⟨1, by simp⟩
      | refl a => exact Perm.SameCycle.refl _ _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (s.sameRegion_standsFor hx).trans ((key hxy).trans (s.sameRegion_standsFor hy).symm)

end Setup

variable {H G : Place Q.count → ℤ} {g : Place P.count → ℤ}

/-- A pushed pattern has the counts and the heights of the depth. -/
private theorem IsPushed.setup (hQ : IsPushed cell path face P hP g Q H G)
    (h : IsRefinement cell path face) (hd : P.IsDepth hP) : Setup cell path face P hP Q H :=
  ⟨h, hd, hQ.count_lake, hQ.height, hQ.arc, hQ.apply_lake⟩

/-- The rim of a face in a lake of a pushed pattern stands for one face of the cell. -/
theorem IsPushed.faceSetoid_refGap_nextGap (hQ : IsPushed cell path face P hP g Q H G)
    (h : IsRefinement cell path face) (hd : P.IsDepth hP) {x : Place Q.count}
    (hx : Y.kind x.1 = .lake) :
    P.faceSetoid (refGap P hP cell path face x.1 x.2.1)
      (refGap P hP cell path face (Q.nextGap x).1 (Q.nextGap x).2.1) :=
  (hQ.setup h hd).standsFor_nextGap hx

/-- A pushed pattern has one gap of the cell on both sides of an edge off the rim. -/
theorem IsPushed.refGap_mateGap (hQ : IsPushed cell path face P hP g Q H G)
    (h : IsRefinement cell path face) (hd : P.IsDepth hP) {x : Place Q.count}
    (hx : Y.kind x.1 = .lake) (hr : ¬ Y.IsRim cell path x.1) :
    refGap P hP cell path face (Q.mateGap x).1 (Q.mateGap x).2.1 =
      refGap P hP cell path face x.1 x.2.1 :=
  (hQ.setup h hd).standsFor_mateGap hx hr

/-- **The refined faces are the faces of the cell.** -/
theorem IsPushed.faceSetoid_refGap_iff (hQ : IsPushed cell path face P hP g Q H G)
    (h : IsRefinement cell path face) (hd : P.IsDepth hP) {x y : Place Q.count}
    (hx : Y.kind x.1 = .lake) (hy : Y.kind y.1 = .lake) :
    P.faceSetoid (refGap P hP cell path face x.1 x.2.1) (refGap P hP cell path face y.1 y.2.1) ↔
      Relation.EqvGen (IsRefinedStep Q cell path) x y :=
  ⟨(hQ.setup h hd).eqvGen_of_standsFor hx hy, (hQ.setup h hd).faceSetoid_of_eqvGen⟩

/-- **The sides of a pushed pattern are kept in refined faces.** -/
theorem IsPushed.side_eq_of_eqvGen (hQ : IsPushed cell path face P hP g Q H G)
    (h : IsRefinement cell path face) (hd : P.IsDepth hP) (hg : IsHeight g)
    (hgarc : ∀ p, g (P.arc p).place = g p.before) {x y : Place Q.count}
    (hx : Y.kind x.1 = .lake) (hy : Y.kind y.1 = .lake)
    (hxy : Relation.EqvGen (IsRefinedStep Q cell path) x y) : G x = G y := by
  rw [hQ.side_lake x hx, hQ.side_lake y hy]
  exact hg.apply_eq_of_arc hgarc ((hQ.faceSetoid_refGap_iff h hd hx hy).2 hxy)

end IsRefinement

end NormalSurfaces.Knottedness.PatternedComplex
