/-
The graph of the pattern on a sphere of the boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.SphereSide
import Canon.Lemmas.NormalSurfaces.Knottedness.EndTest
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The graph of the pattern

A graph with no more vertices than edges has a circle, that is a non-empty set of edges meeting
every vertex an even number of times. On a regular boundary the turns go round the vertices, so
the vertices of the graph of the pattern are those of the complex. A division of a sphere into two
sides may be enlarged to one with both sides connected, without cutting any further edge.

## Main results

* `exists_even_subset`: a circle in a graph given by darts.
* `PatternedComplex.sameCycle_turn_iff_vertexSetoid`: vertices as cycles of the turn.
* `PatternedComplex.exists_division`: two connected sides.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

/-- **A circle in a graph.** If the darts are at least twice as many as the vertices, a non-empty
set of darts closed under reversal meets every vertex an even number of times. -/
theorem exists_even_subset {A Q : Type*} [Finite A] [Finite Q] [Nonempty A] (m : A → A)
    (hm : ∀ a, m (m a) = a) (hne : ∀ a, m a ≠ a) (π : A → Q)
    (hcard : 2 * Nat.card Q ≤ Nat.card A) :
    ∃ B : Set A, B.Nonempty ∧ (∀ a ∈ B, m a ∈ B) ∧
      ∀ q, Even (Nat.card {a // a ∈ B ∧ π a = q}) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Fintype Q := Fintype.ofFinite Q
  let key : A → Fin (Fintype.card A) := Fintype.equivFin A
  let low : A → A := fun a => if key a < key (m a) then a else m a
  have hlow : ∀ a, key (low a) < key (m (low a)) := fun a => by
    have h : key a ≠ key (m a) := fun e => hne a ((Fintype.equivFin A).injective e).symm
    by_cases hlt : key a < key (m a)
    · simp [low, hlt]
    · simp only [low, if_neg hlt, hm]
      exact lt_of_le_of_ne (not_lt.1 hlt) h.symm
  have hlowm : ∀ a, low (m a) = low a := fun a => by
    have h : key a ≠ key (m a) := fun e => hne a ((Fintype.equivFin A).injective e).symm
    rcases lt_or_gt_of_ne h with hlt | hlt <;> simp [low, hm, hlt, hlt.not_gt]
  let R := {a : A // key a < key (m a)}
  let L : (R → ZMod 2) →ₗ[ZMod 2] (Q → ZMod 2) :=
    { toFun := fun x q => ∑ a with π a = q, x ⟨low a, hlow a⟩
      map_add' := fun x y => funext fun q => by simp [Finset.sum_add_distrib]
      map_smul' := fun c x => funext fun q => by simp [Finset.mul_sum] }
  let total : (Q → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ q, LinearMap.proj q
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hrange : LinearMap.range L ≤ LinearMap.ker total := by
    rintro _ ⟨x, rfl⟩
    have e : total (L x) = ∑ q, ∑ a with π a = q, x ⟨low a, hlow a⟩ := by
      simp [total, L, LinearMap.coe_sum]
    rw [LinearMap.mem_ker, e, Finset.sum_fiberwise Finset.univ π]
    exact Finset.sum_involution (fun a _ => m a) (fun a _ => by
      rw [show (⟨low (m a), hlow (m a)⟩ : R) = ⟨low a, hlow a⟩ from Subtype.ext (hlowm a)]
      exact CharTwo.add_self_eq_zero _) (fun a _ _ => hne a) (fun _ _ => Finset.mem_univ _)
      fun a _ => hm a
  have hproper : LinearMap.ker total ≠ ⊤ := fun e => by
    have : total (Pi.single (π a₀) 1) = 0 := LinearMap.mem_ker.1 (e ▸ Submodule.mem_top)
    simp [total, LinearMap.coe_sum, Pi.single_apply] at this
  have h₁ := Submodule.finrank_mono hrange
  have h₂ := Submodule.finrank_lt hproper
  have h₃ := LinearMap.finrank_range_add_finrank_ker L
  simp only [Module.finrank_fintype_fun_eq_card] at h₂ h₃
  have hR : 2 * Fintype.card R = Fintype.card A := by
    have e : {a : A // ¬ key a < key (m a)} ≃ R :=
      { toFun := fun a => ⟨m a.1, by
          rw [hm]
          exact lt_of_le_of_ne (not_lt.1 a.2) fun e => hne a.1 ((Fintype.equivFin A).injective e)⟩
        invFun := fun a => ⟨m a.1, by rw [hm]; exact a.2.not_gt⟩
        left_inv := fun a => Subtype.ext (hm _)
        right_inv := fun a => Subtype.ext (hm _) }
    rw [two_mul]
    conv_lhs => enter [2]; rw [← Fintype.card_congr e]
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl _)
  simp only [Nat.card_eq_fintype_card] at hcard
  have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.ker L) := by omega
  obtain ⟨⟨x, hx⟩, hx0⟩ := (Module.finrank_pos_iff_exists_ne_zero.1 hpos)
  obtain ⟨r, hr⟩ : ∃ r, x r ≠ 0 := by
    by_contra hall
    exact hx0 (Subtype.ext (funext fun r => by_contra fun h => hall ⟨r, h⟩))
  refine ⟨{a | x ⟨low a, hlow a⟩ = 1}, ⟨r.1, ?_⟩, fun a ha => ?_, fun q => ?_⟩
  · show x _ = 1
    rw [show (⟨low r.1, hlow r.1⟩ : R) = r from Subtype.ext (if_pos r.2)]
    revert hr
    generalize x r = v
    revert v
    decide
  · show x _ = 1
    rw [show (⟨low (m a), hlow (m a)⟩ : R) = ⟨low a, hlow a⟩ from Subtype.ext (hlowm a)]
    exact ha
  · rw [← ZMod.natCast_eq_zero_iff_even, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Eq.trans ?_ (congrFun (LinearMap.mem_ker.1 hx) q)
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hq : π a = q
    · by_cases h1 : x ⟨low a, hlow a⟩ = 1
      · simp [hq, h1]
      · simp only [Set.mem_ofPred_eq, hq, h1, false_and, if_false, Nat.cast_zero, if_true]
        exact (by
          revert h1
          generalize x ⟨low a, hlow a⟩ = v
          revert v
          decide : (0 : ZMod 2) = x ⟨low a, hlow a⟩)
    · simp [hq]

namespace PatternedComplex

variable {C : PatternedComplex}

/-- A mate of a marked dart of a lake is one. -/
theorem IsLineDart.boundaryMate {d : Fin C.size} (h : C.IsLineDart d) :
    C.IsLineDart (C.boundaryMate d) := by
  have hd : C.kind d ≠ .glued := by rw [h.2]; decide
  refine ⟨(mark_boundaryMate d).trans h.1, ?_⟩
  cases hk : C.kind (C.boundaryMate d) with
  | glued => exact absurd hk (kind_boundaryMate_ne hd)
  | lake => rfl
  | cap => exact absurd hk (C.kind_ne_cap_of_mark _ ((mark_boundaryMate d).trans h.1))

/-- A dart of a lake is not glued. -/
theorem IsLineDart.kind_ne {d : Fin C.size} (h : C.IsLineDart d) : C.kind d ≠ .glued := by
  rw [h.2]
  decide

/-- The turn goes round a vertex. -/
theorem vertexSetoid_of_sameCycle_turn {d e : Fin C.size} (hd : C.kind d ≠ .glued)
    (h : C.turn.SameCycle d e) : C.vertexSetoid d e ∧ C.kind e ≠ .glued := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact ⟨Setoid.refl' _ _, hd⟩
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, turn_apply]
    exact ⟨Setoid.trans' _ ih.1 (vertexSetoid_next_boundaryMate ih.2),
      (kind_next_ne_iff _).2 (kind_boundaryMate_ne ih.2)⟩

/-- **On a regular boundary the vertices are the cycles of the turn.** -/
theorem sameCycle_turn_iff_vertexSetoid (hreg : C.HasRegularVertices) {d e : Fin C.size}
    (hd : C.kind d ≠ .glued) (he : C.kind e ≠ .glued) :
    C.turn.SameCycle d e ↔ C.vertexSetoid d e := by
  refine ⟨fun h => (vertexSetoid_of_sameCycle_turn hd h).1, fun h => ?_⟩
  refine circleSetoid_le (r := (Perm.SameCycle.setoid C.turn).comap C.tailDart) (fun φ => ?_)
    (fun φ => ?_) (hreg (⟨d, hd⟩, false) (⟨e, he⟩, false) h)
  · show C.turn.SameCycle _ _
    rw [tailDart_cornerPerm]
  · show C.turn.SameCycle _ _
    obtain ⟨⟨x, hx⟩, _ | _⟩ := φ
    · exact ⟨1, by simp [tailDart, turn_apply, -next_apply]⟩
    · refine Perm.SameCycle.symm ⟨1, ?_⟩
      simp [tailDart, turn_apply, boundaryMate_boundaryMate, -next_apply]

/-- The head of a marked dart and the tail of its mate are one vertex. -/
theorem vertexSetoid_next_of_line {d : Fin C.size} (h : C.IsLineDart d) :
    C.vertexSetoid (C.boundaryMate d) (C.next d) := by
  have := vertexSetoid_next_boundaryMate (kind_boundaryMate_ne h.kind_ne)
  rwa [boundaryMate_boundaryMate] at this

/-- A smaller side not chosen leaves the other side joined, when the chosen vertices are. -/
theorem sideJoin_of_true {φ₀ : C.BoundaryFlag} {T t : Fin C.size → Bool} {k₀ : Fin C.size}
    (hvert : ∀ d e, C.vertexSetoid d e → t d = t e) (hmono : C.sideJoin φ₀ T ≤ C.sideJoin φ₀ t)
    (hcut : ∀ d, C.OnSphere φ₀ d → t d ≠ t (C.next d) → T d ≠ T (C.next d))
    (htrue : ∀ d, T d = true → t d = true) (hk₀ : C.OnSphere φ₀ k₀)
    (hTconn : ∀ d, C.OnSphere φ₀ d → T d = true → C.sideJoin φ₀ T d k₀) :
    ∀ d, C.OnSphere φ₀ d → t d = true → C.sideJoin φ₀ t d k₀ := by
  classical
  let S : C.BoundaryFlag → Prop := fun φ => t (C.tailDart φ) = false ∨
    C.sideJoin φ₀ t (C.tailDart φ) k₀
  have hedge : ∀ d, C.OnSphere φ₀ d → ∀ x y, ((x = d ∧ y = C.next d) ∨ (x = C.next d ∧ y = d)) →
      (t x = false ∨ C.sideJoin φ₀ t x k₀) → (t y = false ∨ C.sideJoin φ₀ t y k₀) := by
    intro d hd x y hxy hx
    have hyK : C.OnSphere φ₀ y := by
      rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [onSphere_next_iff.2 hd, hd]
    cases hty : t y
    · exact Or.inl rfl
    refine Or.inr ?_
    by_cases e : t x = t y
    · have hj : C.sideJoin φ₀ t x y := by
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨hd, e, rfl⟩)
        · exact Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hd, e.symm, rfl⟩))
      exact Setoid.trans' _ (Setoid.symm' _ hj)
        (hx.resolve_left fun h => by rw [h, hty] at e; exact Bool.noConfusion e)
    · refine hmono (hTconn y hyK ?_)
      have hne : T x ≠ T y := by
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcut _ hd e
        · exact (hcut _ hd (Ne.symm e)).symm
      cases hTy : T y
      · have hTx : T x = true := by
          revert hne
          rw [hTy]
          cases T x <;> simp
        exact absurd ((htrue x hTx).trans hty.symm) e
      · rfl
  let T' : Setoid C.BoundaryFlag := Setoid.ker fun φ =>
    (flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ,
      (flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ → S φ))
  have hflag : flagSetoid C.endPerm C.cornerPerm C.matePerm ≤ T' := by
    refine flagSetoid_le (fun φ => ?_) (fun φ => ?_) fun φ => ?_ <;> show (_, _) = (_, _)
    · have h1 : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ (C.endPerm φ) ↔
          flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ :=
        FlagMove.apply_mem_class_iff (flagSetoid_apply₀ _ _ _) φ₀ φ
      simp only [h1]
      refine congrArg (Prod.mk _) (propext (imp_congr_right fun hφ => ?_))
      have hd := onSphere_of_flag hφ
      obtain ⟨⟨d, hd'⟩, _ | _⟩ := φ
      · exact ⟨hedge d hd _ _ (Or.inl ⟨rfl, rfl⟩), hedge d hd _ _ (Or.inr ⟨rfl, rfl⟩)⟩
      · exact ⟨hedge d hd _ _ (Or.inr ⟨rfl, rfl⟩), hedge d hd _ _ (Or.inl ⟨rfl, rfl⟩)⟩
    · have h1 : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ (C.cornerPerm φ) ↔
          flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ :=
        FlagMove.apply_mem_class_iff (flagSetoid_apply₁ _ _ _) φ₀ φ
      simp only [h1, S, tailDart_cornerPerm]
    · have h1 : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ (C.matePerm φ) ↔
          flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ :=
        FlagMove.apply_mem_class_iff (flagSetoid_apply₂ _ _ _) φ₀ φ
      have hv := vertexSetoid_tailDart (circleSetoid_right C.cornerPerm C.matePerm φ)
      simp only [h1, S, hvert _ _ hv]
      refine congrArg (Prod.mk _) (propext (imp_congr_right fun _ => or_congr_right ?_))
      exact ⟨fun h => Setoid.trans' _ (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl hv))) h,
        fun h => Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inl hv)) h⟩
  intro d hd htd
  have h := hflag (Setoid.trans' _ (Setoid.symm' _ hk₀.2) hd.2)
  have hiff := iff_of_eq (congrArg Prod.snd h)
  exact ((hiff.1 (fun _ => Or.inr (Setoid.refl' _ _))) hd.2).resolve_left
    fun e => by rw [show t (C.tailDart (⟨d, hd.1⟩, false)) = t d from rfl, htd] at e
                exact Bool.noConfusion e

/-- **Two connected sides.** If the chosen vertices of a sphere are joined among each other, the
side not chosen may be shrunk to one component of it, and then both sides are connected; no edge
is cut that was not cut before. -/
theorem exists_division {φ₀ : C.BoundaryFlag} {T : Fin C.size → Bool}
    (hT : ∀ d e, C.vertexSetoid d e → T d = T e) {k₀ e₀ : Fin C.size} (hk₀ : C.OnSphere φ₀ k₀)
    (hTk₀ : T k₀ = true) (he₀ : C.OnSphere φ₀ e₀) (hTe₀ : T e₀ = false)
    (hTconn : ∀ d, C.OnSphere φ₀ d → T d = true → C.sideJoin φ₀ T d k₀) :
    ∃ t : Fin C.size → Bool, (∀ d e, C.vertexSetoid d e → t d = t e) ∧
      (∀ d e, C.OnSphere φ₀ d → C.OnSphere φ₀ e → t d = t e → C.sideJoin φ₀ t d e) ∧
      (∀ d, T d = true → t d = true) ∧
      (∀ d, T d = false → C.sideJoin φ₀ T d e₀ → t d = false) ∧
      (∀ d, C.OnSphere φ₀ d → t d ≠ t (C.next d) → T d ≠ T (C.next d)) ∧
      ∃ d₀, C.OnSphere φ₀ d₀ ∧ t d₀ ≠ t (C.next d₀) := by
  classical
  let t : Fin C.size → Bool := fun d => decide ¬(T d = false ∧ C.sideJoin φ₀ T d e₀)
  have hle : C.sideJoin φ₀ T ≤ Setoid.ker fun d => (T d, t d) := by
    intro d e h
    show (_, _) = (_, _)
    have hTeq : T d = T e := by
      induction h with
      | rel x y hxy =>
        rcases hxy with hv | ⟨-, hx, rfl⟩
        · exact hT x y hv
        · exact hx
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    refine Prod.ext hTeq (decide_eq_decide.2 (not_congr (and_congr (by rw [hTeq]) ?_)))
    exact ⟨Setoid.trans' _ (Setoid.symm' _ h), Setoid.trans' _ h⟩
  have hmono : C.sideJoin φ₀ T ≤ C.sideJoin φ₀ t := fun d e h => by
    induction h with
    | rel x y hxy =>
      refine Relation.EqvGen.rel _ _ (hxy.imp_right fun ⟨hx, hxt, hy⟩ => ⟨hx, ?_, hy⟩)
      exact congrArg Prod.snd (hle (Relation.EqvGen.rel _ _ (Or.inr ⟨hx, hxt, rfl⟩)))
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
  have hcut : ∀ d, C.OnSphere φ₀ d → t d ≠ t (C.next d) → T d ≠ T (C.next d) := fun d hd h e =>
    h (congrArg Prod.snd (hle (Relation.EqvGen.rel _ _ (Or.inr ⟨hd, e, rfl⟩))))
  have hvert : ∀ d e, C.vertexSetoid d e → t d = t e := fun d e h =>
    congrArg Prod.snd (hle (Relation.EqvGen.rel _ _ (Or.inl h)))
  have htrue : ∀ d, T d = true → t d = true := fun d hd => by simp [t, hd]
  have hfalse : ∀ d, T d = false → C.sideJoin φ₀ T d e₀ → t d = false := fun d hd hj => by
    simp [t, hd, hj]
  have hS : ∀ d, C.OnSphere φ₀ d → t d = true → C.sideJoin φ₀ t d k₀ :=
    sideJoin_of_true hvert hmono hcut htrue hk₀ hTconn
  refine ⟨t, hvert, fun d e hd he hde => ?_, htrue, hfalse, hcut, ?_⟩
  · cases htd : t d
    · have hd' : T d = false ∧ C.sideJoin φ₀ T d e₀ := by simpa [t] using htd
      have hte : t e = false := hde.symm.trans htd
      have he' : T e = false ∧ C.sideJoin φ₀ T e e₀ := by simpa [t] using hte
      exact hmono (Setoid.trans' _ hd'.2 (Setoid.symm' _ he'.2))
    · exact Setoid.trans' _ (hS d hd htd) (Setoid.symm' _ (hS e he (hde.symm.trans htd)))
  · by_contra hall
    let T' : Setoid C.BoundaryFlag := Setoid.ker fun φ =>
      (flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ,
        if flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ then t (C.tailDart φ) else false)
    have hflag : flagSetoid C.endPerm C.cornerPerm C.matePerm ≤ T' := by
      refine flagSetoid_le (fun φ => ?_) (fun φ => ?_) fun φ => ?_ <;> show (_, _) = (_, _)
      · have h1 : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ (C.endPerm φ) ↔
            flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ :=
          FlagMove.apply_mem_class_iff (flagSetoid_apply₀ _ _ _) φ₀ φ
        simp only [h1]
        split
        · next hφ =>
          have hd := onSphere_of_flag hφ
          have e : t φ.1.1 = t (C.next φ.1.1) := by_contra fun e => hall ⟨_, hd, e⟩
          obtain ⟨⟨d, hd'⟩, _ | _⟩ := φ <;> simp [tailDart, e, -next_apply]
        · rfl
      · have h1 : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ (C.cornerPerm φ) ↔
            flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ :=
          FlagMove.apply_mem_class_iff (flagSetoid_apply₁ _ _ _) φ₀ φ
        simp only [h1, tailDart_cornerPerm]
      · have h1 : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ (C.matePerm φ) ↔
            flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ :=
          FlagMove.apply_mem_class_iff (flagSetoid_apply₂ _ _ _) φ₀ φ
        simp only [h1, hvert _ _ (vertexSetoid_tailDart (circleSetoid_right C.cornerPerm
          C.matePerm φ))]
    have h := congrArg Prod.snd (hflag (Setoid.trans' _ (Setoid.symm' _ hk₀.2) he₀.2))
    simp only [if_pos hk₀.2, if_pos he₀.2] at h
    exact Bool.noConfusion ((htrue k₀ hTk₀).symm.trans
      (h.trans (hfalse e₀ hTe₀ (Setoid.refl' _ _))))

end PatternedComplex

end NormalSurfaces.Knottedness
