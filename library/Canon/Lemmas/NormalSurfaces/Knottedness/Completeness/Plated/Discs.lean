/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CapCircle
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.CutSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CellSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.Product.Potential
import Canon.Lemmas.NormalSurfaces.Knottedness.Relabel

/-!
# The lakes of a cap are a sphere, its faces discs

In a cap without loose marks the lakes sewn along all edges are a sphere, so values on the edges
that sum to zero round the points are differences of values of the lakes. A face off the chain is
a disc: twice its lakes and its points without mark are two more than its darts off the marks.

## Main results

* `PatternedComplex.IsCap.lakeEuler_eq_two`: the lakes are a sphere.
* `PatternedComplex.IsCap.exists_lakePotential`: values on edges from values on lakes.
* `PatternedComplex.IsCap.two_mul_faceCount`: a face off the chain is a disc.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex}

/-- Round a point of the lakes one stays at one point of the lakes. -/
theorem circleSetoid_lake_of_sameCycle (hsep : C.HasSeparateCaps) {d e : Fin C.size}
    (hd : C.kind d = .lake) (he : C.kind e = .lake) (h : C.turn.SameCycle d e) :
    circleSetoid C.lakeCornerPerm C.lakeMatePerm (⟨d, hd⟩, false) (⟨e, he⟩, false) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Setoid.refl' _ _
  | succ n ih =>
    have hn : C.kind ((C.turn ^ n) d) = .lake := by
      clear ih he
      induction n with
      | zero => exact hd
      | succ n ih => rw [pow_succ', Perm.mul_apply, turn_apply, next_apply, C.kind_next, hsep _ ih]
    have e : C.lakeCornerPerm (C.lakeMatePerm (⟨_, hn⟩, false)) =
        (⟨(C.turn ^ (n + 1)) d, he⟩, false) := by
      rw [lakeMatePerm_apply hsep, Bool.not_false, lakeCornerPerm_head]
      exact Prod.ext (Subtype.ext (by simp [pow_succ', turn_apply, -next_apply])) rfl
    refine Setoid.trans' _ (ih hn) ?_
    refine Setoid.trans' _ (circleSetoid_right C.lakeCornerPerm C.lakeMatePerm _) ?_
    exact e ▸ circleSetoid_left C.lakeCornerPerm C.lakeMatePerm _

namespace IsCap

variable {out : List (Fin C.size)} {lakes : Fin 3} (h : C.IsCap out lakes)
include h

/-- The lakes are connected along all their edges. -/
theorem isConnected_lake : IsConnected C.lakeEndPerm C.lakeCornerPerm C.lakeMatePerm := by
  set s := flagSetoid C.lakeEndPerm C.lakeCornerPerm C.lakeMatePerm
  obtain ⟨a, ha⟩ : ∃ a, a ∈ out.head? := ⟨_, List.head?_eq_some_head h.chain.ne_nil⟩
  obtain ⟨z, hz⟩ : ∃ z, z ∈ out.getLast? :=
    ⟨_, List.getLast?_eq_some_getLast h.chain.ne_nil⟩
  have hao := List.mem_of_mem_head? ha
  have hzo := List.mem_of_mem_getLast? hz
  have hak := h.chain.kind a hao
  have hle : flagSetoid C.lakeEndPerm C.lakeCornerPerm C.slitMatePerm ≤ s := by
    refine flagSetoid_le (flagSetoid_apply₀ _ _ _) (flagSetoid_apply₁ _ _ _) fun φ => ?_
    by_cases hu : C.mark φ.1.1 = false
    · rw [slitMatePerm_of_not_mark hu (h.mate_lake _ φ.1.2), ← lakeMatePerm_apply h.mate_lake φ]
      exact flagSetoid_apply₂ _ _ _ φ
    · rw [slitMatePerm_of_mark (Bool.not_eq_false _ ▸ hu)]
  have hface : ∀ {x y} (hx : C.kind x = .lake) (hy : C.kind y = .lake) (b b' : Bool),
      C.faceSetoid x y → s (⟨x, hx⟩, b) (⟨y, hy⟩, b') := fun hx hy b b' hxy =>
    hle (flagSetoid_of_faceSetoid hxy hx hy b b')
  have hcross : ∀ {x} (hx : x ∈ C.quadDarts out) (hk) (b : Bool),
      s (⟨a, hak⟩, false) (⟨C.boundaryMate x, hk⟩, b) := fun {x} hx hk b => by
    have hxk := h.chain.kind_of_mem_quadDarts hx
    refine Setoid.trans' _ (hface hak hxk false (!b) (h.chain.faceSetoid_head ha hx)) ?_
    have := flagSetoid_apply₂ C.lakeEndPerm C.lakeCornerPerm C.lakeMatePerm (⟨x, hxk⟩, !b)
    rwa [lakeMatePerm_apply h.mate_lake, Bool.not_not] at this
  suffices key : ∀ φ, s (⟨a, hak⟩, false) φ from
    fun φ ψ => Setoid.trans' _ (Setoid.symm' _ (key φ)) (key ψ)
  rintro ⟨⟨d, hd⟩, b⟩
  obtain ⟨x, hx, hxd⟩ := (h.faces a ha z hz).2.1 d hd
  have hx' : x = a ∨ x = C.boundaryMate a ∨ x = C.boundaryMate (C.next (C.next a)) ∨
      x = C.boundaryMate (C.next a) ∨ x = C.boundaryMate (C.next (C.next (C.next z))) := by
    fin_cases lakes <;> simp [capFaces, -next_apply] at hx ⊢ <;> tauto
  have hxk := (kind_lake_iff_of_faceSetoid hxd).2 hd
  refine Setoid.trans' _ ?_ (hface hxk hd b b hxd)
  rcases hx' with rfl | rfl | rfl | rfl | rfl
  · exact hface _ _ _ _ (Setoid.refl' _ _)
  · exact hcross (mem_quadDarts.2 ⟨a, hao, .inl rfl⟩) hxk b
  · exact hcross (mem_quadDarts.2 ⟨a, hao, .inr (.inr (.inl rfl))⟩) hxk b
  · exact hcross (mem_quadDarts.2 ⟨a, hao, .inr (.inl rfl)⟩) hxk b
  · exact hcross (mem_quadDarts.2 ⟨z, hzo, .inr (.inr (.inr rfl))⟩) hxk b

/-- **The lakes of a cap are a sphere.** -/
theorem lakeEuler_eq_two (hm : C.HasClosedMarks) : C.lakeEuler = 2 := by
  have hjoin : ∀ φ ψ : C.LakeFlag, C.mark φ.1.1 = true → C.mark ψ.1.1 = true → φ.2 = false →
      ψ.2 = false → C.vertexSetoid φ.1.1 ψ.1.1 →
      circleSetoid C.lakeCornerPerm C.lakeMatePerm φ ψ := by
    rintro ⟨⟨d, hd⟩, _⟩ ⟨⟨e, he⟩, _⟩ hmd hme rfl rfl hv
    refine circleSetoid_lake_of_sameCycle h.mate_lake hd he ?_
    have hdl : C.IsLineDart d := ⟨hmd, hd⟩
    have hset : {x | C.IsLineDart x ∧ C.turn.SameCycle d x} =
        {x | C.kind x = .lake ∧ C.mark x = true ∧ C.vertexSetoid d x} :=
      Set.eq_of_subset_of_ncard_le
        (fun x hx => ⟨hx.1.2, hx.1.1, (vertexSetoid_of_sameCycle_turn hdl.kind_ne hx.2).1⟩)
        (h.markDegree_eq_card hm hdl).le (Set.toFinite _)
    exact ((Set.ext_iff.1 hset e).2 ⟨he, hme, hv⟩).2
  have := six_mul_slitEuler_of_join h.mate_lake hjoin h.degree
  rw [h.euler, h.branches] at this
  fin_cases lakes <;> simp at this <;> omega

/-- **Values on the edges of the lakes of a cap that sum to zero round the points are changes of
values of the lakes.** -/
theorem exists_lakePotential (hm : C.HasClosedMarks) (ω : Fin C.size → ZMod 2)
    (hω : ∀ e, C.kind e = .lake → ω (C.boundaryMate e) = ω e)
    (hsum : ∀ a : Fin C.size → ZMod 2, (∀ e, C.kind e = .lake → a (C.turn e) = a e) →
      ∑ e with C.kind e = .lake, a e * ω e = 0) :
    ∃ φ : Fin C.size → ZMod 2, (∀ e, C.kind e = .lake → φ (C.next e) = φ e) ∧
      ∀ e, C.kind e = .lake → φ e + φ (C.boundaryMate e) = ω e := by
  classical
  obtain ⟨c, hc⟩ := exists_sub_apply_eq C.turn (fun e => if C.kind e = .lake then ω e else 0)
    fun z => by
      have := hsum (fun e => if C.turn.SameCycle z e then 1 else 0) fun e _ => by
        simp [Perm.sameCycle_apply_right]
      simp only [boole_mul, Finset.sum_filter] at this
      rw [Finset.sum_filter]
      exact (Finset.sum_congr rfl fun e _ => by split_ifs <;> rfl).trans this
  have hstep : ∀ e, C.kind e = .lake → c (C.turn e) = c e + ω e := fun e he => by
    have := hc e
    rw [if_pos he] at this
    exact (by decide : ∀ x y w : ZMod 2, x - y = w → y = x + w) _ _ _ this
  obtain ⟨hS, -⟩ := isFlagSurface_lake (C := C) h.mate_lake
  have hdual : IsBorderedSurface C.lakeMatePerm C.lakeCornerPerm C.lakeEndPerm :=
    { invol₀ := hS.invol₂
      invol₁ := hS.invol₁
      invol₂ := hS.invol₀
      ne₀ := hS.ne₂
      ne₁ := hS.ne₁
      comm := fun φ => (hS.comm φ).symm
      ne₀₂ := fun φ => (hS.ne₀₂ φ).symm }
  have hconn : IsConnected C.lakeMatePerm C.lakeCornerPerm C.lakeEndPerm := fun φ ψ =>
    flagSetoid_le (flagSetoid_apply₂ _ _ _) (flagSetoid_apply₁ _ _ _) (flagSetoid_apply₀ _ _ _)
      (h.isConnected_lake φ ψ)
  have hχ : eulerChar C.lakeMatePerm C.lakeCornerPerm C.lakeEndPerm = 2 := by
    rw [← h.lakeEuler_eq_two hm, lakeEuler]
    simp only [eulerChar]
    rw [Contraction.numCircles_comm C.lakeCornerPerm C.lakeEndPerm,
      Contraction.numCircles_comm C.lakeMatePerm C.lakeEndPerm,
      Contraction.numCircles_comm C.lakeMatePerm C.lakeCornerPerm]
    ring
  obtain ⟨a, ha⟩ : ∃ a, a ∈ out.head? := ⟨_, List.head?_eq_some_head h.chain.ne_nil⟩
  let g : C.LakeFlag → ZMod 2 := fun φ => c (bif φ.2 then C.next φ.1.1 else φ.1.1)
  have hg : ∀ φ, g (C.lakeMatePerm φ) = g φ + ω φ.1.1 := by
    rintro ⟨⟨d, hd⟩, _ | _⟩ <;> simp only [g, lakeMatePerm_apply h.mate_lake, Bool.not_false,
      Bool.not_true, cond_true, cond_false]
    · rw [← turn_apply, hstep d hd]
    · have := hstep _ (h.mate_lake d hd)
      rw [turn_apply, boundaryMate_boundaryMate, hω d hd] at this
      exact (by decide : ∀ x y w : ZMod 2, x = y + w → y = x + w) _ _ _ this
  have hquot : ∀ φ : C.LakeFlag, (Multiplicative.ofAdd (g φ))⁻¹ *
      Multiplicative.ofAdd (g (C.lakeMatePerm φ)) = Multiplicative.ofAdd (ω φ.1.1) := fun φ => by
    rw [hg, ← ofAdd_neg, ← ofAdd_add, neg_add_cancel_left]
  obtain ⟨F, hF₁, hF₂, hF₀⟩ := hdual.exists_potential_of_eulerChar_eq_two hconn hχ
    ((⟨a, h.chain.kind a (List.mem_of_mem_head? ha)⟩, false) : C.LakeFlag)
    (ψ := fun φ => Multiplicative.ofAdd (g φ))
    (fun φ => by
      obtain ⟨d, _ | _⟩ := φ <;>
        simp [g, lakeCornerPerm_head, lakeCornerPerm_tail, -next_apply])
    fun φ => by
      rw [hquot, hquot]
      rfl
  refine ⟨fun e => if he : C.kind e = .lake then (F (⟨e, he⟩, false)).toAdd else 0,
    fun e he => ?_, fun e he => ?_⟩
  · have hn : C.kind (C.next e) = .lake := by rw [next_apply, C.kind_next, he]
    simp only [dif_pos he, dif_pos hn]
    have h₁ := hF₁ (⟨e, he⟩, true)
    have h₂ := hF₂ (⟨e, he⟩, false)
    rw [lakeCornerPerm_head] at h₁
    rw [lakeEndPerm_apply, Bool.not_false] at h₂
    rw [h₁, h₂]
  · have hk := h.mate_lake e he
    simp only [dif_pos he, dif_pos hk]
    have h₀ := (hF₀ (⟨e, he⟩, false)).trans (hquot _)
    rw [lakeMatePerm_apply h.mate_lake, Bool.not_false] at h₀
    have h₂ := hF₂ (⟨C.boundaryMate e, hk⟩, false)
    rw [lakeEndPerm_apply, Bool.not_false] at h₂
    simp only [h₂] at h₀
    have := congrArg Multiplicative.toAdd h₀
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at this
    rw [← this]
    exact (by decide : ∀ x y : ZMod 2, x + y = -x + y) _ _

end IsCap

/-- Off the marks alone a flag has a mate across its edge. -/
theorem subtypePerm_slitMatePerm_eq_self_iff (hsep : C.HasSeparateCaps) {T : Set C.LakeFlag}
    (h₂ : ∀ φ, C.slitMatePerm φ ∈ T ↔ φ ∈ T) (φ : T) :
    C.slitMatePerm.subtypePerm (p := (· ∈ T)) h₂ φ = φ ↔ C.mark φ.1.1.1 = true := by
  refine ⟨fun e => ?_, fun e => Subtype.ext (slitMatePerm_of_mark e)⟩
  by_contra hu
  rw [Bool.not_eq_true] at hu
  have e' : C.slitMatePerm φ.1 = φ.1 := congrArg Subtype.val e
  rw [slitMatePerm_of_not_mark hu (hsep _ φ.1.1.2)] at e'
  exact Bool.not_ne_self _ (congrArg Prod.snd e')

/-- The lakes of a set of flags are the orbits of its darts along the lakes. -/
theorem numCircles_eq_card_lakes (P : Fin C.size → Prop)
    (hlake : ∀ x, P x → C.kind x = .lake) (hnext : ∀ x, P x → P (C.next x))
    (h₀ : ∀ φ, C.lakeEndPerm φ ∈ {φ : C.LakeFlag | P φ.1.1} ↔ φ ∈ {φ : C.LakeFlag | P φ.1.1})
    (h₁ : ∀ φ, C.lakeCornerPerm φ ∈ {φ : C.LakeFlag | P φ.1.1} ↔
      φ ∈ {φ : C.LakeFlag | P φ.1.1}) :
    numCircles (C.lakeEndPerm.subtypePerm h₀) (C.lakeCornerPerm.subtypePerm h₁) =
      Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap
        (Subtype.val : {x // P x} → Fin C.size))) := by
  classical
  let T : Set C.LakeFlag := {φ | P φ.1.1}
  set r₀ := C.lakeEndPerm.subtypePerm (p := (· ∈ T)) h₀
  set r₁ := C.lakeCornerPerm.subtypePerm (p := (· ∈ T)) h₁
  let flag : ∀ x, P x → T := fun x hx => ⟨(⟨x, hlake x hx⟩, false), hx⟩
  refine card_quotient_eq_of_maps (fun φ => ⟨φ.1.1.1, φ.2⟩) (fun x => flag x.1 x.2)
    (fun φ ψ e => circleSetoid_le (α := r₀) (τ := r₁)
      (r := (Perm.SameCycle.setoid C.next).comap fun φ : T => φ.1.1.1)
      (fun φ => Perm.SameCycle.refl _ _) (fun φ => ?_) e)
    (fun x y e => ?_) (fun x => Setoid.refl' _ _) fun φ => ?_
  · obtain ⟨⟨⟨d, hd⟩, _ | _⟩, hφ⟩ := φ
    · exact Perm.SameCycle.symm ⟨1, by simp [r₁, lakeCornerPerm_tail, -next_apply]⟩
    · exact ⟨1, by simp [r₁, lakeCornerPerm_head, -next_apply]⟩
  · obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq (show C.next.SameCycle x y from e)
    subst hn
    clear e
    induction n with
    | zero => exact Setoid.refl' _ _
    | succ n ih =>
      have hn : P ((C.next ^ n) x) := by
        clear ih hy
        induction n with
        | zero => exact hx
        | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hnext _ ih
      refine Setoid.trans' _ (ih hn) (Setoid.trans' _ (circleSetoid_left r₀ r₁ _) ?_)
      have e : r₁ (r₀ (flag _ hn)) = flag ((C.next ^ (n + 1)) x) hy := Subtype.ext (by
        simp [r₁, r₀, flag, lakeEndPerm_apply, lakeCornerPerm_head, pow_succ', -next_apply])
      exact e ▸ circleSetoid_right r₀ r₁ _
  · obtain ⟨⟨⟨d, hd⟩, _ | _⟩, hφ⟩ := φ
    · exact Setoid.refl' _ _
    · have := circleSetoid_left r₀ r₁ (flag d hφ)
      exact this

/-- The flag of a dart and that of its turn are at one point when it has no mark. -/
theorem circleSetoid_flag_turn (hsep : C.HasSeparateCaps) {T : Set C.LakeFlag}
    (h₁ : ∀ φ, C.lakeCornerPerm φ ∈ T ↔ φ ∈ T) (h₂ : ∀ φ, C.slitMatePerm φ ∈ T ↔ φ ∈ T)
    {x : Fin C.size} (hk : C.kind x = .lake) (hk' : C.kind (C.turn x) = .lake)
    (hu : C.mark x = false) (hT : ((⟨x, hk⟩, false) : C.LakeFlag) ∈ T)
    (hT' : ((⟨C.turn x, hk'⟩, false) : C.LakeFlag) ∈ T) :
    circleSetoid (C.lakeCornerPerm.subtypePerm h₁) (C.slitMatePerm.subtypePerm h₂)
      ⟨(⟨x, hk⟩, false), hT⟩ ⟨(⟨C.turn x, hk'⟩, false), hT'⟩ := by
  set r₁ := C.lakeCornerPerm.subtypePerm (p := (· ∈ T)) h₁
  set r₂ := C.slitMatePerm.subtypePerm (p := (· ∈ T)) h₂
  refine Setoid.trans' _ (circleSetoid_right r₁ r₂ _) ?_
  have e : r₁ (r₂ ⟨(⟨x, hk⟩, false), hT⟩) = ⟨(⟨C.turn x, hk'⟩, false), hT'⟩ := by
    refine Subtype.ext ?_
    simp only [r₁, r₂, Perm.subtypePerm_apply,
      slitMatePerm_of_not_mark (φ := (⟨x, hk⟩, false)) hu (hsep _ hk),
      Bool.not_false, lakeCornerPerm_head]
    exact Prod.ext (Subtype.ext (turn_apply x).symm) rfl
  rw [← e]
  exact circleSetoid_left r₁ r₂ _

/-- Flags of a set at one point have their darts on one cycle round the point. -/
theorem sameCycle_tail_of_circleSetoid (hsep : C.HasSeparateCaps) {T : Set C.LakeFlag}
    (h₁ : ∀ φ, C.lakeCornerPerm φ ∈ T ↔ φ ∈ T) (h₂ : ∀ φ, C.slitMatePerm φ ∈ T ↔ φ ∈ T)
    (hfix : ∀ φ : T, C.slitMatePerm.subtypePerm h₂ φ = φ ↔ C.mark φ.1.1.1 = true) {φ ψ : T}
    (e : circleSetoid (C.lakeCornerPerm.subtypePerm h₁) (C.slitMatePerm.subtypePerm h₂) φ ψ) :
    C.turn.SameCycle (bif φ.1.2 then C.next φ.1.1.1 else φ.1.1.1)
      (bif ψ.1.2 then C.next ψ.1.1.1 else ψ.1.1.1) := by
  set r₁ := C.lakeCornerPerm.subtypePerm (p := (· ∈ T)) h₁
  set r₂ := C.slitMatePerm.subtypePerm (p := (· ∈ T)) h₂
  let tail : T → Fin C.size := fun φ => bif φ.1.2 then C.next φ.1.1.1 else φ.1.1.1
  refine circleSetoid_le (r := (Perm.SameCycle.setoid C.turn).comap tail) (fun φ => ?_)
    (fun φ => ?_) e
  · obtain ⟨⟨⟨d, hd⟩, _ | _⟩, hφ⟩ := φ <;>
      simp [Setoid.comap_rel, tail, r₁, lakeCornerPerm_head, lakeCornerPerm_tail, -next_apply]
  · by_cases hu : C.mark φ.1.1.1 = false
    swap
    · rw [(hfix φ).2 (Bool.not_eq_false _ ▸ hu)]
    obtain ⟨⟨⟨d, hd⟩, _ | _⟩, hφ⟩ := φ <;>
      simp [Setoid.comap_rel, tail, r₂, slitMatePerm_of_not_mark hu (hsep d hd), -next_apply]
    · exact ⟨1, by simp [turn_apply, -next_apply]⟩
    · exact Perm.SameCycle.symm ⟨1, by simp [turn_apply, boundaryMate_boundaryMate, -next_apply]⟩

/-- The points without mark of a set of flags are the orbits round a point of its darts at such
points. -/
theorem card_free_points_eq (hsep : C.HasSeparateCaps) (P : Fin C.size → Prop)
    (hlake : ∀ x, P x → C.kind x = .lake) (hnext : ∀ x, P x → P (C.next x))
    (hmate : ∀ x, P x → C.mark x = false → P (C.boundaryMate x))
    (h₁ : ∀ φ, C.lakeCornerPerm φ ∈ {φ : C.LakeFlag | P φ.1.1} ↔ φ ∈ {φ : C.LakeFlag | P φ.1.1})
    (h₂ : ∀ φ, C.slitMatePerm φ ∈ {φ : C.LakeFlag | P φ.1.1} ↔ φ ∈ {φ : C.LakeFlag | P φ.1.1}) :
    Nat.card {q : Quotient (circleSetoid (C.lakeCornerPerm.subtypePerm h₁)
        (C.slitMatePerm.subtypePerm h₂)) //
      ¬ ∃ x, C.slitMatePerm.subtypePerm h₂ x = x ∧ Quotient.mk _ x = q} =
      Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {x // P x ∧ ∀ n, C.mark ((⇑C.turn)^[n] x) = false} → Fin C.size))) := by
  classical
  let T : Set C.LakeFlag := {φ | P φ.1.1}
  set r₁ := C.lakeCornerPerm.subtypePerm (p := (· ∈ T)) h₁
  set r₂ := C.slitMatePerm.subtypePerm (p := (· ∈ T)) h₂
  let flag : ∀ x, P x → T := fun x hx => ⟨(⟨x, hlake x hx⟩, false), hx⟩
  let tail : T → Fin C.size := fun φ => bif φ.1.2 then C.next φ.1.1.1 else φ.1.1.1
  have hturn : ∀ x (hx : P x) (hu : C.mark x = false),
      circleSetoid r₁ r₂ (flag x hx) (flag (C.turn x) (hnext _ (hmate x hx hu))) := fun x hx hu =>
    circleSetoid_flag_turn hsep h₁ h₂ (hlake x hx) (hlake _ (hnext _ (hmate x hx hu))) hu hx
      (hnext _ (hmate x hx hu))
  have hfixed : ∀ φ : T, r₂ φ = φ ↔ C.mark φ.1.1.1 = true :=
    subtypePerm_slitMatePerm_eq_self_iff hsep h₂
  have htail : ∀ φ ψ : T, circleSetoid r₁ r₂ φ ψ → C.turn.SameCycle (tail φ) (tail ψ) :=
    fun _ _ e => sameCycle_tail_of_circleSetoid hsep h₁ h₂ hfixed e
  let g : {x // P x ∧ ∀ n, C.mark ((⇑C.turn)^[n] x) = false} →
      {q : Quotient (circleSetoid r₁ r₂) // ¬ ∃ x, r₂ x = x ∧ Quotient.mk _ x = q} :=
    fun x => ⟨Quotient.mk _ (flag x.1 x.2.1), by
      rintro ⟨ψ, hψ, e⟩
      have hu := (hfixed ψ).1 hψ
      have hcyc := htail _ _ (Setoid.symm' _ (Quotient.exact e))
      obtain ⟨⟨⟨d, hd⟩, _ | _⟩, hφ⟩ := ψ
      · obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq
          (show C.turn.SameCycle x.1 d from hcyc)
        have := x.2.2 n
        rw [← Perm.coe_pow, hn] at this
        exact Bool.false_ne_true (this.symm.trans hu)
      · have hcyc' : C.turn.SameCycle x.1 (C.boundaryMate d) :=
          Perm.sameCycle_apply_right.1 (by
            rw [turn_apply, boundaryMate_boundaryMate]
            exact hcyc)
        obtain ⟨n, hn⟩ := hcyc'.exists_nat_pow_eq
        have := x.2.2 n
        rw [← Perm.coe_pow, hn, mark_boundaryMate] at this
        exact Bool.false_ne_true (this.symm.trans hu)⟩
  refine (Nat.card_eq_of_bijective (Quotient.lift g ?_) ⟨?_, ?_⟩).symm
  · rintro ⟨x, hx, hfree⟩ ⟨y, hy⟩ e
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq (show C.turn.SameCycle x y from e)
    subst hn
    refine Subtype.ext (Quotient.sound ?_)
    clear e
    suffices ∀ m, ∀ hm : P ((C.turn ^ m) x),
        circleSetoid r₁ r₂ (flag x hx) (flag ((C.turn ^ m) x) hm) from this n hy.1
    intro m
    induction m with
    | zero => exact fun _ => Setoid.refl' _ _
    | succ m ih =>
      intro hm
      have hmP : P ((C.turn ^ m) x) := by
        clear ih hm
        induction m with
        | zero => exact hx
        | succ m ih =>
          rw [pow_succ', Perm.mul_apply, turn_apply]
          exact hnext _ (hmate _ ih (by rw [Perm.coe_pow]; exact hfree m))
      refine Setoid.trans' _ (ih hmP) ?_
      have := hturn _ hmP (by rw [Perm.coe_pow]; exact hfree m)
      simp only [pow_succ', Perm.mul_apply]
      exact this
  · refine fun q q' => Quotient.inductionOn₂ q q' fun x y e => Quotient.sound ?_
    exact htail _ _ (Quotient.exact (congrArg Subtype.val e))
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | h φ =>
    have hin : ∀ n, ∃ hn : P ((C.turn ^ n) (tail φ)),
        circleSetoid r₁ r₂ φ (flag _ hn) := by
      intro n
      induction n with
      | zero =>
        obtain ⟨⟨⟨d, hd⟩, _ | _⟩, hφ⟩ := φ
        · exact ⟨hφ, Setoid.refl' _ _⟩
        · refine ⟨hnext d hφ, ?_⟩
          have := circleSetoid_left r₁ r₂ ⟨(⟨d, hd⟩, true), hφ⟩
          simp only [r₁, Perm.subtypePerm_apply, lakeCornerPerm_head] at this
          exact this
      | succ n ih =>
        obtain ⟨hn, hc⟩ := ih
        have hu : C.mark ((C.turn ^ n) (tail φ)) = false := by
          by_contra hu
          rw [Bool.not_eq_false] at hu
          exact hq ⟨_, (hfixed _).2 hu, Quotient.sound (Setoid.symm' _ hc)⟩
        simp only [pow_succ', Perm.mul_apply]
        exact ⟨hnext _ (hmate _ hn hu), Setoid.trans' _ hc (hturn _ hn hu)⟩
    obtain ⟨h0, hc⟩ := hin 0
    refine ⟨Quotient.mk _ ⟨(C.turn ^ 0) (tail φ), h0, fun n => ?_⟩,
      Subtype.ext (Quotient.sound (Setoid.symm' _ hc))⟩
    obtain ⟨hn, hc⟩ := hin n
    by_contra hu
    rw [Bool.not_eq_false, ← Perm.coe_pow] at hu
    exact hq ⟨_, (hfixed _).2 hu, Quotient.sound (Setoid.symm' _ hc)⟩

/-- **A disc of lakes by its darts**: twice the lakes and the points without mark are two more
than the darts off the marks. -/
theorem two_mul_count_of_eulerChar (hsep : C.HasSeparateCaps) (P : Fin C.size → Prop)
    (hlake : ∀ x, P x → C.kind x = .lake) (hnext : ∀ x, P x → P (C.next x))
    (hmate : ∀ x, P x → C.mark x = false → P (C.boundaryMate x))
    (h₀ : ∀ φ, C.lakeEndPerm φ ∈ {φ : C.LakeFlag | P φ.1.1} ↔ φ ∈ {φ : C.LakeFlag | P φ.1.1})
    (h₁ : ∀ φ, C.lakeCornerPerm φ ∈ {φ : C.LakeFlag | P φ.1.1} ↔ φ ∈ {φ : C.LakeFlag | P φ.1.1})
    (h₂ : ∀ φ, C.slitMatePerm φ ∈ {φ : C.LakeFlag | P φ.1.1} ↔ φ ∈ {φ : C.LakeFlag | P φ.1.1})
    (hχ : eulerChar (C.lakeEndPerm.subtypePerm h₀) (C.lakeCornerPerm.subtypePerm h₁)
      (C.slitMatePerm.subtypePerm h₂) = 1) :
    2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap
        (Subtype.val : {x // P x} → Fin C.size))) +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap
        (Subtype.val : {x // P x ∧ ∀ n, C.mark ((⇑C.turn)^[n] x) = false} → Fin C.size))) =
      Nat.card {x // P x ∧ C.mark x = false} + 2 := by
  classical
  let T : Set C.LakeFlag := {φ | P φ.1.1}
  set r₀ := C.lakeEndPerm.subtypePerm (p := (· ∈ T)) h₀
  set r₁ := C.lakeCornerPerm.subtypePerm (p := (· ∈ T)) h₁
  set r₂ := C.slitMatePerm.subtypePerm (p := (· ∈ T)) h₂
  have hB : IsBorderedSurface r₀ r₁ r₂ :=
    (isFlagSurface_lake hsep).2.subtypePerm (K := T) h₀ h₁ h₂
  have hfixed : ∀ φ : T, r₂ φ = φ ↔ C.mark φ.1.1.1 = true :=
    subtypePerm_slitMatePerm_eq_self_iff hsep h₂
  have hF : numCircles r₀ r₁ = _ := numCircles_eq_card_lakes P hlake hnext h₀ h₁
  have hV : Nat.card {q : Quotient (circleSetoid r₁ r₂) //
      ¬ ∃ x, r₂ x = x ∧ Quotient.mk _ x = q} = _ :=
    card_free_points_eq hsep P hlake hnext hmate h₁ h₂
  have hsplit : numCircles r₁ r₂ =
      Nat.card {q : Quotient (circleSetoid r₁ r₂) // ∃ x, r₂ x = x ∧ Quotient.mk _ x = q} +
      Nat.card {q : Quotient (circleSetoid r₁ r₂) //
        ¬ ∃ x, r₂ x = x ∧ Quotient.mk _ x = q} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _).symm
  -- counts of flags
  have hcard : Nat.card {φ // φ ∈ T} = 2 * Nat.card {x // P x} := by
    rw [show 2 = Nat.card Bool by simp, mul_comm, ← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun φ => (⟨φ.1.1.1, φ.2⟩, φ.1.2)
        invFun := fun p => ⟨(⟨p.1.1, hlake _ p.1.2⟩, p.2), p.1.2⟩
        left_inv := fun φ => rfl
        right_inv := fun p => rfl }
  have hmarked : Nat.card {φ : {φ // φ ∈ T} // r₂ φ = φ} =
      2 * Nat.card {x // P x ∧ C.mark x = true} := by
    rw [show 2 = Nat.card Bool by simp, mul_comm, ← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun φ => (⟨φ.1.1.1.1, φ.1.2, (hfixed φ.1).1 φ.2⟩, φ.1.1.2)
        invFun := fun p => ⟨⟨(⟨p.1.1, hlake _ p.1.2.1⟩, p.2), p.1.2.1⟩, (hfixed _).2 p.1.2.2⟩
        left_inv := fun φ => rfl
        right_inv := fun p => rfl }
  have hdarts : Nat.card {x // P x} =
      Nat.card {x // P x ∧ C.mark x = true} + Nat.card {x // P x ∧ C.mark x = false} := by
    rw [← Nat.card_congr (Equiv.sumCompl fun x : {x // P x} => C.mark x.1 = true), Nat.card_sum]
    exact congrArg₂ (· + ·) (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _
      (fun x => C.mark x = true))) (Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _
      (fun x => ¬ C.mark x = true)).trans (Equiv.subtypeEquivRight fun x =>
        and_congr_right fun _ => Bool.not_eq_true _ ▸ Iff.rfl)))
  have hE := hB.four_mul_numCircles_sides
  have hend := two_mul_card_fixed_classes (a := r₁) (b := r₂) hB.invol₁ hB.ne₁ hB.invol₂
  simp only [eulerChar] at hχ
  omega

namespace IsCap

variable {out : List (Fin C.size)} {lakes : Fin 3} (h : C.IsCap out lakes)
include h

/-- **A face off the chain is a disc.** -/
theorem two_mul_faceCount {e : Fin C.size} (he : C.kind e = .lake)
    (hq : e ∉ C.quadDarts out) :
    2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap
        (Subtype.val : {x // C.faceSetoid e x} → Fin C.size))) +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {x // C.faceSetoid e x ∧ ∀ n, C.mark ((⇑C.turn)^[n] x) = false} → Fin C.size))) =
      Nat.card {x // C.faceSetoid e x ∧ C.mark x = false} + 2 := by
  have hlake : ∀ x, C.faceSetoid e x → C.kind x = .lake := fun x hx =>
    (kind_lake_iff_of_faceSetoid hx).1 he
  have hmate : ∀ x, C.faceSetoid e x → C.mark x = false → C.faceSetoid e (C.boundaryMate x) :=
    fun x hx hu => Setoid.trans' _ hx
      (faceSetoid_boundaryMate (hlake x hx) (h.mate_lake _ (hlake x hx)) hu)
  have hoff : ∀ x, C.faceSetoid e x → x ∉ C.quadDarts out := fun x hx hx' =>
    hq ((h.chain.mem_quadDarts_iff_of_faceSetoid hx).2 hx')
  -- the class of the flags of a face
  have hstep₁ : ∀ φ : C.LakeFlag, C.faceSetoid φ.1.1 (C.lakeCornerPerm φ).1.1 := by
    rintro ⟨⟨d, hd⟩, _ | _⟩
    · refine Setoid.symm' _ ?_
      have := faceSetoid_next (x := C.next.symm d) (by
        rw [← C.kind_next, ← next_apply, Equiv.apply_symm_apply, hd])
      rwa [Equiv.apply_symm_apply] at this
    · exact faceSetoid_next hd
  have hstep₂ : ∀ φ : C.LakeFlag, C.faceSetoid φ.1.1 (C.slitMatePerm φ).1.1 := by
    intro φ
    by_cases hu : C.mark φ.1.1 = false
    · rw [slitMatePerm_of_not_mark hu (h.mate_lake _ φ.1.2)]
      exact faceSetoid_boundaryMate φ.1.2 (h.mate_lake _ φ.1.2) hu
    · rw [slitMatePerm_of_mark (Bool.not_eq_false _ ▸ hu)]
  have hT : ∀ r : Perm C.LakeFlag, (∀ φ, C.faceSetoid φ.1.1 (r φ).1.1) → ∀ φ,
      r φ ∈ {φ : C.LakeFlag | C.faceSetoid e φ.1.1} ↔
        φ ∈ {φ : C.LakeFlag | C.faceSetoid e φ.1.1} := fun r hr φ =>
    ⟨fun x => Setoid.trans' _ x (Setoid.symm' _ (hr φ)), fun x => Setoid.trans' _ x (hr φ)⟩
  refine two_mul_count_of_eulerChar h.mate_lake _ hlake
    (fun x hx => Setoid.trans' _ hx (faceSetoid_next (hlake x hx))) hmate
    (hT _ fun φ => Setoid.refl' _ _) (hT _ hstep₁) (hT _ hstep₂) ?_
  -- the component
  obtain ⟨hb, hle⟩ := h.exists_boundary_and_card_le
  set K : Set C.LakeFlag := {φ | φ.1.1 ∉ C.quadDarts out}
  set q₀ := C.lakeEndPerm.subtypePerm (p := (· ∈ K)) h.chain.apply_mem_iff.1
  set q₁ := C.lakeCornerPerm.subtypePerm (p := (· ∈ K)) h.chain.apply_mem_iff.2.1
  set q₂ := C.slitMatePerm.subtypePerm (p := (· ∈ K)) h.chain.apply_mem_iff.2.2
  let x₀ : K := ⟨(⟨e, he⟩, false), hq⟩
  have hmem : ∀ φ : K, flagSetoid q₀ q₁ q₂ x₀ φ ↔ C.faceSetoid e φ.1.1.1 := by
    intro φ
    constructor
    · intro r
      exact flagSetoid_le (r₀ := q₀) (r₁ := q₁) (r₂ := q₂)
        (r := C.faceSetoid.comap fun φ : K => φ.1.1.1)
        (fun φ => Setoid.refl' C.faceSetoid φ.1.1.1) (fun φ => hstep₁ φ.1) (fun φ => hstep₂ φ.1) r
    · intro r
      exact (FlagMove.flagSetoid_subtypePerm (K := K) _ _ _).ge
        (flagSetoid_of_faceSetoid r _ _ _ _)
  let Ψ : FlagMove.Component q₀ q₁ q₂ x₀ ≃
      ↥{φ : C.LakeFlag | C.faceSetoid e φ.1.1} :=
    { toFun := fun z => ⟨z.1.1, (hmem z.1).1 z.2⟩
      invFun := fun φ => ⟨⟨φ.1, hoff _ φ.2⟩, (hmem _).2 φ.2⟩
      left_inv := fun z => rfl
      right_inv := fun φ => rfl }
  have hone := ((isFlagSurface_lake h.mate_lake).2.subtypePerm (K := K) h.chain.apply_mem_iff.1
    h.chain.apply_mem_iff.2.1 h.chain.apply_mem_iff.2.2).eulerChar_component_eq_one hb hle x₀
  rw [← hone]
  simp only [eulerChar]
  have e : ∀ (a b : Perm C.LakeFlag) (a' b' : Perm K) (ha : ∀ φ, a φ ∈
      {φ : C.LakeFlag | C.faceSetoid e φ.1.1} ↔ φ ∈ {φ : C.LakeFlag | C.faceSetoid e φ.1.1})
      (hb : ∀ φ, b φ ∈ {φ : C.LakeFlag | C.faceSetoid e φ.1.1} ↔
        φ ∈ {φ : C.LakeFlag | C.faceSetoid e φ.1.1})
      (ha' : ∀ z, a' z ∈ FlagMove.Component q₀ q₁ q₂ x₀ ↔ z ∈ FlagMove.Component q₀ q₁ q₂ x₀)
      (hb' : ∀ z, b' z ∈ FlagMove.Component q₀ q₁ q₂ x₀ ↔ z ∈ FlagMove.Component q₀ q₁ q₂ x₀),
      (∀ z, (a' z).1 = a z.1) → (∀ z, (b' z).1 = b z.1) →
      numCircles (a.subtypePerm ha) (b.subtypePerm hb) =
        numCircles (a'.subtypePerm ha') (b'.subtypePerm hb') := fun a b a' b' ha hb ha' hb' h₁ h₂ =>
    (numCircles_congr Ψ (fun z => Subtype.ext (h₁ z.1))
      (fun z => Subtype.ext (h₂ z.1))).symm
  rw [e _ _ q₁ q₂ _ _ _ _ (fun _ => rfl) fun _ => rfl,
    e _ _ q₀ q₂ _ _ _ _ (fun _ => rfl) fun _ => rfl,
    e _ _ q₀ q₁ _ _ _ _ (fun _ => rfl) fun _ => rfl]
  rfl

end IsCap

end NormalSurfaces.Knottedness.PatternedComplex
