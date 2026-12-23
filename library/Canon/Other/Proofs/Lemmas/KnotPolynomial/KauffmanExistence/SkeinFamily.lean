import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Hypercube
import Mathlib.Data.Fintype.Card

/-!
# Families of values on resolutions and patterns

A skein family gives a value to each resolution and each pattern on its straight crossings, so
that switching a crossing is governed by the values at its two smoothings. Families exist with
any value at one pattern of each resolution, and this determines them.
-/

open Finset Function

namespace Canon

namespace SkeinState

variable {X : Type*} [Fintype X] [DecidableEq X] {R : Type*} [CommRing R]

/-- The skein relation at the crossings in `U`, on the resolutions that agree with `π₀` outside. -/
def IsSkeinFamilyOn (ε z : R) (U : Finset X) (π₀ : X → Fin 3)
    (F : (X → Fin 3) → (X → Bool) → R) : Prop :=
  ∀ π, (∀ x ∉ U, π x = π₀ x) → DependsOn (F π) {x | π x = 2} ∧
    ∀ x ∈ U, π x = 2 → ∀ o, o x = false →
      F π o + ε * F π (switchAt o x) = z * (F (update π x 0) o + ε * F (update π x 1) o)

variable {ε z : R}

omit [Fintype X] in
/-- A skein family stays one on a smaller set of crossings. -/
theorem IsSkeinFamilyOn.mono {U V : Finset X} {π₀ π₁ : X → Fin 3}
    {F : (X → Fin 3) → (X → Bool) → R} (hF : IsSkeinFamilyOn ε z V π₀ F) (hUV : U ⊆ V)
    (h : ∀ x ∉ V, π₁ x = π₀ x) : IsSkeinFamilyOn ε z U π₁ F := fun π hπ =>
  have hV : ∀ x ∉ V, π x = π₀ x := fun x hx => (hπ x fun e => hx (hUV e)).trans (h x hx)
  ⟨(hF π hV).1, fun x hx => (hF π hV).2 x (hUV hx)⟩

/-- Smoothing a straight crossing lowers the number of straight crossings. -/
lemma card_filter_update_lt {π : X → Fin 3} {x : X} (hx : π x = 2) {j : Fin 3} (hj : j ≠ 2) :
    (univ.filter (update π x j · = 2)).card < (univ.filter (π · = 2)).card := by
  refine card_lt_card ⟨fun y hy => ?_, fun h => ?_⟩
  · simp only [mem_filter, mem_univ, true_and, update_apply] at hy ⊢
    split_ifs at hy with e
    exacts [absurd hy hj, hy]
  · simpa [hj] using (mem_filter.1 (h (mem_filter.2 ⟨mem_univ x, hx⟩))).2

/-- Two skein families that share one value at each resolution agree. -/
theorem IsSkeinFamilyOn.eq_of_forall_exists (hε : ε * ε = 1) {U : Finset X} {π₀ : X → Fin 3}
    {F F' : (X → Fin 3) → (X → Bool) → R} (hF : IsSkeinFamilyOn ε z U π₀ F)
    (hF' : IsSkeinFamilyOn ε z U π₀ F') {o₀ : X → Bool}
    (base : ∀ π, (∀ x ∉ U, π x = π₀ x) →
      ∃ o, (∀ x ∉ U, π x = 2 → o x = o₀ x) ∧ F π o = F' π o) :
    ∀ π, (∀ x ∉ U, π x = π₀ x) → ∀ o, (∀ x ∉ U, π x = 2 → o x = o₀ x) → F π o = F' π o := by
  intro π hπ o ho
  induction hn : (univ.filter (π · = 2)).card using Nat.strong_induction_on generalizing π o with
  | _ n ih =>
    obtain ⟨b, hb, heq⟩ := base π hπ
    let e : Rˣ := ⟨ε, ε, hε, hε⟩
    let S := univ.filter (π · = 2)
    have hS : (S : Set X) = {x | π x = 2} := by ext; simp [S]
    let d : ((X → Fin 3) → (X → Bool) → R) → X → (X → Bool) → R := fun G x p =>
      z * (G (update π x 0) p + ε * G (update π x 1) p)
    have hsolve : ∀ G, IsSkeinFamilyOn ε z U π₀ G → SolvesSkein 1 e (U ∩ S) (d G) (G π) :=
      fun G hG x hx p hp => by
        obtain ⟨hxU, hxS⟩ := mem_inter.1 hx
        simpa [d, e] using (hG π hπ).2 x hxU (mem_filter.1 hxS).2 p hp
    refine eq_of_solvesSkein (U := S) (Finset.Subset.refl (U ∩ S)) (hsolve F hF) (hsolve F' hF')
      (hS ▸ (hF π hπ).1) (hS ▸ (hF' π hπ).1) (o := b) (fun x hx p hp _ => ?_) heq ?_
    · obtain ⟨hxU, hxS⟩ := mem_inter.1 hx
      have hx2 := (mem_filter.1 hxS).2
      have hstep : ∀ j : Fin 3, j ≠ 2 → F (update π x j) p = F' (update π x j) p := fun j hj => by
        refine ih _ (hn ▸ card_filter_update_lt hx2 hj) _ (fun y hy => ?_) p
            (fun y hy hy2 => ?_) rfl
        · rw [update_of_ne fun (e : y = x) => hy (e ▸ hxU)]; exact hπ y hy
        · rw [update_of_ne fun (e : y = x) => hy (e ▸ hxU)] at hy2
          rw [hp y (mem_filter.2 ⟨mem_univ _, hy2⟩) fun h => hy (mem_inter.1 h).1, hb y hy hy2]
      simp only [d, hstep 0 (by decide), hstep 1 (by decide)]
    · intro y hyS hy
      have hyU : y ∉ U := fun h => hy (mem_inter.2 ⟨h, hyS⟩)
      rw [hb y hyU (mem_filter.1 hyS).2, ho y hyU (mem_filter.1 hyS).2]

/-- The resolution pulled back along `e`, the smoothings exchanged where `q` holds. -/
def pullState {Y : Type*} (e : Y → X) (q : Y → Bool) (π : X → Fin 3) (y : Y) : Fin 3 :=
  if q y then Equiv.swap 0 1 (π (e y)) else π (e y)

/-- The pattern pulled back along `e`, switched where `q` holds. -/
def pullPattern {Y : Type*} (e : Y → X) (q : Y → Bool) (o : X → Bool) (y : Y) : Bool :=
  o (e y) ^^ q y

omit [Fintype X] [DecidableEq X] in
/-- A pulled back resolution passes straight exactly where the resolution does. -/
theorem pullState_eq_two {Y : Type*} {e : Y → X} {q : Y → Bool} {π : X → Fin 3} {y : Y} :
    pullState e q π y = 2 ↔ π (e y) = 2 := by
  have : ∀ (q : Bool) (j : Fin 3), (if q then Equiv.swap 0 1 j else j) = 2 ↔ j = 2 := by decide
  exact this _ _

omit [Fintype X] in
/-- A skein family pulls back to one, up to a constant, as turning crossings is harmless. -/
theorem IsSkeinFamilyOn.comap {Y : Type*} [Fintype Y] [DecidableEq Y] (hε : ε * ε = 1)
    {F : (Y → Fin 3) → (Y → Bool) → R} (hF : IsSkeinFamilyOn ε z univ (fun _ => 2) F)
    {e : Y → X} (he : e.Injective) (q : Y → Bool) (C : R) (π₀ : X → Fin 3) :
    IsSkeinFamilyOn ε z (univ.image e) π₀
      fun π o => C * F (pullState e q π) (pullPattern e q o) := by
  intro π _
  obtain ⟨hdep, hrec⟩ := hF (pullState e q π) fun y hy => absurd (mem_univ y) hy
  refine ⟨fun o o' h => congrArg (C * ·) (hdep fun y hy => ?_), fun x hx h2 o ho => ?_⟩
  · simp only [pullPattern, h (e y) (pullState_eq_two.1 hy)]
  obtain ⟨y, -, rfl⟩ := mem_image.1 hx
  have hup : ∀ j, pullState e q (update π (e y) j) =
      update (pullState e q π) y (if q y then Equiv.swap 0 1 j else j) := fun j =>
        funext fun w => by
    by_cases hw : w = y
    · subst hw; simp [pullState]
    · simp [pullState, hw, he.ne hw]
  have hsw : pullPattern e q (switchAt o (e y)) = switchAt (pullPattern e q o) y :=
    funext fun w => by
      by_cases hw : w = y
      · subst hw; simp [pullPattern]
      · simp [pullPattern, switchAt_apply_of_ne hw, switchAt_apply_of_ne (he.ne hw)]
  simp only [hup, hsw]
  by_cases hq : q y
  · have := hrec y (mem_univ y) (pullState_eq_two.2 h2) (switchAt (pullPattern e q o) y)
      (by simp [pullPattern, ho, hq])
    rw [switchAt_switchAt] at this
    have hd : ∀ j : Fin 3, j ≠ 2 → F (update (pullState e q π) y j)
        (switchAt (pullPattern e q o) y) = F (update (pullState e q π) y j) (pullPattern e q o) :=
      fun j hj => (hF _ fun w hw => absurd (mem_univ w) hw).1 fun w hw =>
        switchAt_apply_of_ne fun h : w = y => by subst h; simp [hj] at hw
    rw [hd 0 (by decide), hd 1 (by decide)] at this
    simp only [hq, if_true, Equiv.swap_apply_left, Equiv.swap_apply_right]
    linear_combination C * ε * this - C * (F (pullState e q π) (pullPattern e q o) -
      z * F (update (pullState e q π) y 1) (pullPattern e q o)) * hε
  · simp only [hq, Bool.false_eq_true, if_false]
    linear_combination C * hrec y (mem_univ y) (pullState_eq_two.2 h2) (pullPattern e q o)
      (by simp [pullPattern, ho, hq])

/-- A skein family may have any value at one pattern of each resolution. -/
theorem exists_isSkeinFamilyOn (hε : ε * ε = 1) (b : (X → Fin 3) → X → Bool)
    (v : (X → Fin 3) → R) :
    ∃ F, IsSkeinFamilyOn ε z univ (fun _ => 2) F ∧ ∀ π, F π (b π) = v π := by
  let e : Rˣ := ⟨ε, ε, hε, hε⟩
  suffices H : ∀ N, ∃ F : (X → Fin 3) → (X → Bool) → R, ∀ π : X → Fin 3,
      (univ.filter (π · = 2)).card ≤ N →
      DependsOn (F π) {x | π x = 2} ∧ F π (b π) = v π ∧
        ∀ x, π x = 2 → ∀ o, o x = false →
          F π o + ε * F π (switchAt o x) = z * (F (update π x 0) o + ε * F (update π x 1) o) by
    obtain ⟨F, hF⟩ := H (Fintype.card X)
    exact ⟨F, fun π _ => ⟨(hF π (card_le_univ _)).1, fun x _ => (hF π (card_le_univ _)).2.2 x⟩,
      fun π => (hF π (card_le_univ _)).2.1⟩
  intro N
  induction N with
  | zero =>
    refine ⟨fun π _ => v π, fun π hπ => ⟨fun _ _ _ => rfl, rfl, fun x hx => ?_⟩⟩
    simp [Finset.card_eq_zero, filter_eq_empty_iff] at hπ
    exact (hπ hx).elim
  | succ N ih =>
    obtain ⟨F, hF⟩ := ih
    have hlow : ∀ {π : X → Fin 3} {x}, (univ.filter (π · = 2)).card ≤ N + 1 → π x = 2 →
        ∀ {j : Fin 3}, j ≠ 2 → (univ.filter (update π x j · = 2)).card ≤ N := fun hπ hx _ hj => by
      have := card_filter_update_lt hx hj
      omega
    have hex : ∀ π, (univ.filter (π · = 2)).card ≤ N + 1 → ∃ f : (X → Bool) → R,
        DependsOn f {x | π x = 2} ∧ f (b π) = v π ∧ ∀ x, π x = 2 → ∀ o, o x = false →
          f o + ε * f (switchAt o x) = z * (F (update π x 0) o + ε * F (update π x 1) o) := by
      intro π hπ
      let S := univ.filter (π · = 2)
      have hS : ∀ {x}, x ∈ S ↔ π x = 2 := by simp [S]
      let d : X → (X → Bool) → R := fun x p =>
        z * (F (update π x 0) p + ε * F (update π x 1) p)
      have hcomp : IsCompatible 1 e S d := by
        intro x hx y hy hxy o hox hoy
        have hx' := hS.1 hx
        have hy' := hS.1 hy
        have ey : ∀ j : Fin 3, j ≠ 2 → _ := fun j hj =>
          (hF _ (hlow hπ hx' hj)).2.2 y (by rw [update_of_ne hxy.symm]; exact hy') o hoy
        have ex : ∀ j : Fin 3, j ≠ 2 → _ := fun j hj =>
          (hF _ (hlow hπ hy' hj)).2.2 x (by rw [update_of_ne hxy]; exact hx') o hox
        have a0 := ey 0 (by decide)
        have a1 := ey 1 (by decide)
        have b0 := ex 0 (by decide)
        have b1 := ex 1 (by decide)
        simp only [update_comm hxy] at a0 a1
        simp only [d, e, Units.val_one, one_mul]
        linear_combination z * a0 + z * ε * a1 - z * b0 - z * ε * b1
      have hdep : ∀ x ∈ S, DependsOn (d x) (S : Set X) := fun x hx p q hpq => by
        have : ∀ j : Fin 3, j ≠ 2 → F (update π x j) p = F (update π x j) q := fun j hj =>
          (hF _ (hlow hπ (hS.1 hx) hj)).1 fun i hi => hpq i (hS.2 (by
            simp only [Set.mem_ofPred_eq, update_apply] at hi
            split_ifs at hi with h
            exacts [absurd hi hj, hi]))
        simp only [d, this 0 (by decide), this 1 (by decide)]
      obtain ⟨f, hf, hfd, hfv⟩ :=
        exists_solvesSkein (Finset.Subset.refl S) hcomp hdep (b π) (v π)
      exact ⟨f, fun p q h => hfd fun i hi => h i (hS.1 hi), hfv,
        fun x hx o ho => by simpa [d, e] using hf x (hS.2 hx) o ho⟩
    choose f hfd hfv hfs using hex
    refine ⟨fun π o => if h : (univ.filter (π · = 2)).card ≤ N then F π o
      else if h' : (univ.filter (π · = 2)).card ≤ N + 1 then f π h' o else 0, fun π hπ => ?_⟩
    by_cases h : (univ.filter (π · = 2)).card ≤ N
    · simp only [h, dite_true]
      obtain ⟨h1, h2, h3⟩ := hF π h
      refine ⟨h1, h2, fun x hx o ho => ?_⟩
      have l : ∀ j : Fin 3, j ≠ 2 → _ := fun j hj => hlow hπ hx hj
      simp only [l 0 (by decide), l 1 (by decide), dite_true]
      exact h3 x hx o ho
    · simp only [h, hπ, dite_false, dite_true]
      refine ⟨hfd π hπ, hfv π hπ, fun x hx o ho => ?_⟩
      have l : ∀ j : Fin 3, j ≠ 2 → _ := fun j hj => hlow hπ hx hj
      simp only [l 0 (by decide), l 1 (by decide), dite_true]
      exact hfs π hπ x hx o ho

end SkeinState

end Canon
