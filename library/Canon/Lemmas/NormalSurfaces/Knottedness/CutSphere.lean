/-
A sphere cut along a connected graph.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Disc
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A sphere cut along a connected graph

A connected graph on a sphere has at most as many faces as edges less vertices and two more, since
the parities of two faces at the edges between them sum to zero round every vertex. Cutting along
the graph adds that much to the Euler characteristic, so every face is a disc, and values as on a
disc have potentials on each face.

## Main results

* `NormalSurfaces.Knottedness.numCircles_cut_add`: circles after fixing some flags.
* `NormalSurfaces.Knottedness.card_faces_le`: the bound on the faces.
* `NormalSurfaces.Knottedness.exists_potential_cut`: potentials on the faces.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

variable {Φ : Type*}

/-- The classes of two involutions that meet a set. -/
abbrev MeetingClasses (a b : Perm Φ) (M : Set Φ) : Type _ :=
  {q : Quotient (circleSetoid a b) // ∃ x ∈ M, Quotient.mk (circleSetoid a b) x = q}

/-- **Cutting a surface with boundary along a set of flags.** Where the second involution is
replaced by fixing a set of flags that it moves, every class that meets the set and has no fixed
flag is replaced by half as many classes as it holds flags of the set. Any other class gains half
as many classes as it holds. -/
theorem numCircles_cut_add_of_fixed [Finite Φ] {a b c : Perm Φ} {M : Set Φ}
    (ha : ∀ x, a (a x) = x) (haf : ∀ x, a x ≠ x) (hb : ∀ x, b (b x) = x)
    (hMb : ∀ x ∈ M, b x ≠ x) (hc : ∀ x, c (c x) = x) (hM : ∀ x ∈ M, c x = x)
    (hU : ∀ x ∉ M, c x = b x) :
    2 * numCircles a c + 2 * Nat.card {q : MeetingClasses a b M //
        ∀ x, b x = x → Quotient.mk (circleSetoid a b) x ≠ q.1} =
      2 * numCircles a b + Nat.card M := by
  classical
  have hfix : ∀ x, c x = x ↔ x ∈ M ∨ b x = x := fun x =>
    ⟨fun e => or_iff_not_imp_left.2 fun hx => (hU x hx).symm.trans e, fun e =>
      e.elim (hM x) fun hx => (hU x fun hxM => hMb x hxM hx).trans hx⟩
  have hfine : circleSetoid a c ≤ circleSetoid a b := circleSetoid_le (circleSetoid_left a b)
    fun x => by
      by_cases hx : x ∈ M
      · rw [hM x hx]
      · rw [hU x hx]
        exact circleSetoid_right a b x
  have hfree : ∀ x y, circleSetoid a b x y → (∀ z, c z = z → ¬ circleSetoid a c x z) →
      circleSetoid a c x y := fun x y hxy hx => by
    suffices ∀ u v, circleSetoid a b u v → (circleSetoid a c x u ↔ circleSetoid a c x v) from
      (this x y hxy).1 (Setoid.refl' _ _)
    intro u v huv
    refine iff_of_eq ((circleSetoid_le (r := Setoid.ker fun u => circleSetoid a c x u)
      (fun u => ?_) fun u => ?_) huv)
    · exact propext ⟨fun e => Setoid.trans' _ e (circleSetoid_left a c u),
        fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_left a c u))⟩
    · refine propext ⟨fun e => ?_, fun e => ?_⟩
      · have hu : u ∉ M := fun hu => hx u (hM u hu) e
        rw [← hU u hu]
        exact Setoid.trans' _ e (circleSetoid_right a c u)
      · have h' := circleSetoid_right a c (b u)
        rw [hU _ fun hu => hx _ (hM _ hu) e, hb] at h'
        exact Setoid.trans' _ e h'
  let fixed : Quotient (circleSetoid a c) → Prop := fun q => ∃ x, c x = x ∧ Quotient.mk _ x = q
  let meets : Quotient (circleSetoid a b) → Prop := fun q =>
    ∃ x, (x ∈ M ∨ b x = x) ∧ Quotient.mk (circleSetoid a b) x = q
  have hrest : Nat.card {q // ¬ fixed q} = Nat.card {q // ¬ meets q} := by
    refine Nat.card_eq_of_bijective
      (fun q => ⟨Quotient.map' id (fun _ _ h => hfine h) q.1, ?_⟩) ⟨?_, ?_⟩
    · obtain ⟨q, hq⟩ := q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      rintro ⟨z, hz, hzx⟩
      refine hq ⟨z, (hfix z).2 hz, Quotient.sound (Setoid.symm' _ (hfree x z
        (Setoid.symm' _ (Quotient.exact hzx)) fun w hw hxw => hq ⟨w, hw, ?_⟩))⟩
      exact Quotient.sound (Setoid.symm' _ hxw)
    · rintro ⟨q, hq⟩ ⟨q', _⟩ e
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q'
      refine Subtype.ext (Quotient.sound (hfree x y (Quotient.exact (congrArg Subtype.val e))
        fun w hw hxw => hq ⟨w, hw, Quotient.sound (Setoid.symm' _ hxw)⟩))
    · rintro ⟨q, hq⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      refine ⟨⟨Quotient.mk _ x, ?_⟩, rfl⟩
      rintro ⟨w, hw, hwx⟩
      exact hq ⟨w, (hfix w).1 hw, Quotient.sound (hfine (Quotient.exact hwx))⟩
  have hcard : ∀ {α : Type _} [Finite α] (p : α → Prop),
      Nat.card {q // p q} + Nat.card {q // ¬ p q} = Nat.card α := fun {α} _ p => by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl p)
  have hsplit : Nat.card {q // meets q} =
      Nat.card {q : Quotient (circleSetoid a b) // ∃ x, b x = x ∧ Quotient.mk _ x = q} +
      Nat.card {q : MeetingClasses a b M //
        ∀ x, b x = x → Quotient.mk (circleSetoid a b) x ≠ q.1} := by
    rw [← Nat.card_sum]
    refine Nat.card_eq_of_bijective (fun q =>
      if hq : ∃ x, b x = x ∧ Quotient.mk _ x = q.1 then .inl ⟨q.1, hq⟩
      else .inr ⟨⟨q.1, by
        obtain ⟨x, hx | hx, e⟩ := q.2
        exacts [⟨x, hx, e⟩, absurd ⟨x, hx, e⟩ hq]⟩, fun x hx e => hq ⟨x, hx, e⟩⟩) ⟨?_, ?_⟩
    · intro q r e
      dsimp only at e
      split_ifs at e with hq hr hr
      · simp only [Sum.inl.injEq, Subtype.mk.injEq] at e
        exact Subtype.ext e
      · simp only [Sum.inr.injEq, Subtype.mk.injEq] at e
        exact Subtype.ext e
    · rintro (⟨q, x, hx, e⟩ | ⟨⟨q, x, hx, e⟩, hq⟩)
      · exact ⟨⟨q, x, .inr hx, e⟩, dif_pos ⟨x, hx, e⟩⟩
      · exact ⟨⟨q, x, .inl hx, e⟩, dif_neg fun ⟨y, hy, e'⟩ => hq y hy e'⟩
  have hMc : Nat.card {x // c x = x} = Nat.card M + Nat.card {x // b x = x} := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hfix), ← Nat.card_sum]
    exact Nat.card_congr (subtypeOrEquiv _ _ (Pi.disjoint_iff.2 fun x =>
      Prop.disjoint_iff.2 (not_and.2 (hMb x))))
  have hF := two_mul_card_fixed_classes ha haf hc
  have hG := two_mul_card_fixed_classes ha haf hb
  have h₁ := hcard fixed
  have h₂ := hcard meets
  simp only [numCircles, fixed, meets] at *
  omega

/-- **Cutting along a set of flags.** Where the second involution is replaced by fixing the set,
every class that meets the set is replaced by half as many classes as it holds flags of the set. -/
theorem numCircles_cut_add [Finite Φ] {a b c : Perm Φ} {M : Set Φ} (ha : ∀ x, a (a x) = x)
    (haf : ∀ x, a x ≠ x) (hb : ∀ x, b (b x) = x) (hbf : ∀ x, b x ≠ x) (hc : ∀ x, c (c x) = x)
    (hM : ∀ x ∈ M, c x = x) (hU : ∀ x ∉ M, c x = b x) :
    2 * numCircles a c + 2 * Nat.card (MeetingClasses a b M) =
      2 * numCircles a b + Nat.card M := by
  rw [← numCircles_cut_add_of_fixed ha haf hb (fun x _ => hbf x) hc hM hU,
    Nat.card_congr (Equiv.subtypeUnivEquiv fun q x hx => absurd hx (hbf x))]

/-- The flags of a closed set of a surface with boundary form a surface with boundary. -/
theorem IsBorderedSurface.subtypePerm {r₀ r₁ r₂ : Perm Φ} {K : Set Φ}
    (h : IsBorderedSurface r₀ r₁ r₂) (h₀ : ∀ x, r₀ x ∈ K ↔ x ∈ K) (h₁ : ∀ x, r₁ x ∈ K ↔ x ∈ K)
    (h₂ : ∀ x, r₂ x ∈ K ↔ x ∈ K) :
    IsBorderedSurface (r₀.subtypePerm h₀) (r₁.subtypePerm h₁) (r₂.subtypePerm h₂) where
  invol₀ _ := Subtype.ext (h.invol₀ _)
  invol₁ _ := Subtype.ext (h.invol₁ _)
  invol₂ _ := Subtype.ext (h.invol₂ _)
  ne₀ _ e := h.ne₀ _ (congrArg Subtype.val e)
  ne₁ _ e := h.ne₁ _ (congrArg Subtype.val e)
  comm _ := Subtype.ext (h.comm _)
  ne₀₂ _ e := h.ne₀₂ _ (congrArg Subtype.val e)

/-- A surface whose components all have boundary has no greater Euler characteristic than number
of components. -/
theorem IsBorderedSurface.eulerChar_le_card [Finite Φ] {r₀ r₁ r₂ : Perm Φ}
    (h : IsBorderedSurface r₀ r₁ r₂) (hb : ∀ x, ∃ y, r₂ y = y ∧ flagSetoid r₀ r₁ r₂ x y) :
    eulerChar r₀ r₁ r₂ ≤ Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) := by
  classical
  set D := flagSetoid (doublePerm r₀) (doublePerm r₁) (doubleSwap r₂ h.invol₂)
  have hsame : ∀ s, flagSetoid r₀ r₁ r₂ ≤ D.comap fun x => (x, s) := fun s => by
    refine flagSetoid_le (fun x => flagSetoid_apply₀ _ _ _ (x, s))
      (fun x => flagSetoid_apply₁ _ _ _ (x, s)) fun x => ?_
    by_cases hx : r₂ x = x
    · rw [hx]
    · have := flagSetoid_apply₂ (doublePerm r₀) (doublePerm r₁) (doubleSwap r₂ h.invol₂) (x, s)
      rwa [doubleSwap_apply, if_neg hx] at this
  have hsheet : ∀ x s, D (x, false) (x, s) := fun x s => by
    cases s
    · exact Setoid.refl' _ _
    obtain ⟨y, hy, hxy⟩ := hb x
    have hswap := flagSetoid_apply₂ (doublePerm r₀) (doublePerm r₁) (doubleSwap r₂ h.invol₂)
      (y, false)
    rw [doubleSwap_apply, if_pos hy] at hswap
    exact Setoid.trans' _ (hsame false hxy)
      (Setoid.trans' _ hswap (Setoid.symm' _ (hsame true hxy)))
  have hsurj : Function.Surjective (Quotient.map' (fun x => (x, false))
      (fun _ _ e => hsame false e) : Quotient (flagSetoid r₀ r₁ r₂) → Quotient D) := fun q => by
    obtain ⟨⟨x, s⟩, rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk _ x, Quotient.sound (hsheet x s)⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  have hd := NormalSurfaces.FlagMove.defect_nonneg h.isFlagSurface_double
  rw [NormalSurfaces.FlagMove.defect, h.eulerChar_double] at hd
  change 0 ≤ 2 * (Nat.card (Quotient D) : ℤ) - _ at hd
  omega

variable [Finite Φ] {r₀ r₁ r₂ s₂ : Perm Φ} {M : Set Φ}

/-- Cutting changes the Euler characteristic by the circles of two kinds that meet the cut. -/
theorem eulerChar_cut_eq (h : IsFlagSurface r₀ r₁ r₂) (hs : IsBorderedSurface r₀ r₁ s₂)
    (hM : ∀ x ∈ M, s₂ x = x) (hU : ∀ x ∉ M, s₂ x = r₂ x) :
    eulerChar r₀ r₁ s₂ + Nat.card (MeetingClasses r₁ r₂ M) =
      eulerChar r₀ r₁ r₂ + Nat.card (MeetingClasses r₀ r₂ M) := by
  have h₁ := numCircles_cut_add h.invol₁ h.ne₁ h.invol₂ h.ne₂ hs.invol₂ hM hU
  have h₀ := numCircles_cut_add h.invol₀ h.ne₀ h.invol₂ h.ne₂ hs.invol₂ hM hU
  simp only [eulerChar]
  omega

omit [Finite Φ] in
/-- **Faces by parities.** In a connected graph whose edges have two faces each, if the parities of
any set of faces at the edges sum to zero round every vertex and no set of faces but all or none
has parity zero at every edge, there are at most two faces more than edges less vertices. -/
theorem card_add_card_le {E V F : Type*} [Finite E] [Finite V] [Finite F] (t t' : E → V)
    (l l' : E → F) [DecidableEq V] [Fintype E]
    (hround : ∀ (f : F → ZMod 2) (v : V), ∑ e, (f (l e) + f (l' e)) *
      ((if t e = v then 1 else 0) + if t' e = v then 1 else 0) = 0)
    (hV : ∀ y : V → ZMod 2, (∀ e, y (t e) = y (t' e)) → ∀ v w, y v = y w)
    (hF : ∀ f : F → ZMod 2, (∀ e, f (l e) = f (l' e)) → ∀ a b, f a = f b) :
    Nat.card F + Nat.card V ≤ Nat.card E + 2 := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite F
  let across : (F → ZMod 2) →ₗ[ZMod 2] E → ZMod 2 := LinearMap.pi fun e =>
    (LinearMap.proj (l e) : (F → ZMod 2) →ₗ[ZMod 2] ZMod 2) + LinearMap.proj (l' e)
  let star : (E → ZMod 2) →ₗ[ZMod 2] V → ZMod 2 :=
    { toFun := fun a v => ∑ e, a e * ((if t e = v then 1 else 0) + if t' e = v then 1 else 0)
      map_add' := fun a b => funext fun v => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => funext fun v => by simp [Finset.mul_sum, mul_assoc] }
  have hzero : LinearMap.range across ≤ LinearMap.ker star := by
    rintro _ ⟨f, rfl⟩
    exact LinearMap.mem_ker.2 (funext fun v => hround f v)
  have hker : Module.finrank (ZMod 2) (LinearMap.ker across) ≤ 1 := by
    by_cases hne : Nonempty F
    swap
    · have : IsEmpty F := not_nonempty_iff.1 hne
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero]
      exact Nat.zero_le _
    obtain ⟨a⟩ := hne
    refine (LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.proj a : (F → ZMod 2) →ₗ[ZMod 2] ZMod 2).comp
        (LinearMap.ker across).subtype) ?_).trans (Module.finrank_self (ZMod 2)).le
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ (hf₀ : f a = 0)
    exact Subtype.ext (funext fun b => (hF f (fun e =>
      CharTwo.add_eq_zero.1 (congrFun (LinearMap.mem_ker.1 hf) e)) b a).trans hf₀)
  have hann : Module.finrank (ZMod 2) (LinearMap.range star).dualAnnihilator ≤ 1 := by
    by_cases hne : Nonempty V
    swap
    · have : IsEmpty V := not_nonempty_iff.1 hne
      refine (Submodule.finrank_le _).trans ?_
      rw [Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero]
      exact Nat.zero_le _
    obtain ⟨v₀⟩ := hne
    refine (LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.applyₗ (Pi.single v₀ 1 : V → ZMod 2)).comp
        (LinearMap.range star).dualAnnihilator.subtype) ?_).trans
      (Module.finrank_self (ZMod 2)).le
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨y, hy⟩ (hy₀ : y (Pi.single v₀ 1) = 0)
    refine Subtype.ext (LinearMap.pi_ext' fun v => LinearMap.ext_ring ?_)
    refine (hV (fun v => y (Pi.single v 1)) (fun e => ?_) v v₀).trans hy₀
    have hstar : star (Pi.single e 1) = Pi.single (t e) 1 + Pi.single (t' e) 1 := by
      funext v
      simp [star, Pi.single_apply, eq_comm]
    have := (Submodule.mem_dualAnnihilator y).1 hy _
      (LinearMap.mem_range_self star (Pi.single e 1))
    rw [hstar, map_add] at this
    exact CharTwo.add_eq_zero.1 this
  have h₁ := LinearMap.finrank_range_add_finrank_ker across
  have h₂ := LinearMap.finrank_range_add_finrank_ker star
  have h₃ := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range star)
  have h₄ := Submodule.finrank_mono hzero
  simp only [Module.finrank_fintype_fun_eq_card] at h₁ h₂ h₃
  simp only [Nat.card_eq_fintype_card]
  omega

omit [Finite Φ] in
/-- Values at the points that agree at both ends of every edge of a connected graph are equal. -/
theorem eq_of_eqvGen_edges {r₀ r₁ r₂ : Perm Φ} {M : Set Φ} (hr₀ : ∀ x, r₀ (r₀ x) = x)
    {σ : Φ → Bool} (hσ₀ : ∀ x, σ (r₀ x) = !σ x) (y : MeetingClasses r₁ r₂ M → ZMod 2)
    (hy : ∀ x (hx : x ∈ M) (hx₀ : r₀ x ∈ M), σ x = false →
      y ⟨Quotient.mk _ x, x, hx, rfl⟩ = y ⟨Quotient.mk _ (r₀ x), r₀ x, hx₀, rfl⟩)
    (hconn : ∀ x ∈ M, ∀ y ∈ M, Relation.EqvGen
      (fun a b => a ∈ M ∧ b ∈ M ∧ (b = r₀ a ∨ circleSetoid r₁ r₂ a b)) x y) :
    ∀ v w, y v = y w := by
  classical
  let Y : Φ → ZMod 2 := fun x => if hx : x ∈ M then y ⟨Quotient.mk _ x, x, hx, rfl⟩ else 0
  have key : ∀ a b, Relation.EqvGen
      (fun a b => a ∈ M ∧ b ∈ M ∧ (b = r₀ a ∨ circleSetoid r₁ r₂ a b)) a b → Y a = Y b := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨ha, hb, rfl | e⟩ := hab
      · simp only [Y, dif_pos ha, dif_pos hb]
        cases hσa : σ a
        · exact hy a ha hb hσa
        · have := hy (r₀ a) hb (by rwa [hr₀]) (by simp [hσ₀, hσa])
          simpa only [hr₀] using this.symm
      · simp only [Y, dif_pos ha, dif_pos hb, Quotient.sound e]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
  simpa only [Y, dif_pos ha, dif_pos hb] using key a b (hconn a ha b hb)

omit [Finite Φ] in
open scoped Classical in
/-- At every point the parities of two faces at the flags of a cut sum to zero. -/
theorem sum_face_add_face_eq_zero [Fintype Φ] (h : IsFlagSurface r₀ r₁ r₂) {σ : Φ → Bool}
    (hσ₁ : ∀ x, σ (r₁ x) = !σ x) (hσ₂ : ∀ x, σ (r₂ x) = !σ x)
    (f : Φ → ZMod 2) (hf₁ : ∀ x, f (r₁ x) = f x) (hfU : ∀ x ∉ M, f (r₂ x) = f x)
    (v : Quotient (circleSetoid r₁ r₂)) :
    ∑ x with (x ∈ M ∧ σ x = false) ∧ Quotient.mk _ x = v, (f x + f (r₂ x)) = 0 := by
  have hpt : ∀ x, Quotient.mk (circleSetoid r₁ r₂) (r₁ x) = Quotient.mk _ x ∧
      Quotient.mk (circleSetoid r₁ r₂) (r₂ x) = Quotient.mk _ x := fun x =>
    ⟨Quotient.sound (Setoid.symm' _ (circleSetoid_left r₁ r₂ x)),
      Quotient.sound (Setoid.symm' _ (circleSetoid_right r₁ r₂ x))⟩
  refine Eq.trans (b := ∑ x with σ x = false ∧ Quotient.mk _ x = v, (f x + f (r₂ x))) ?_ ?_
  · refine Finset.sum_subset (fun x hx => ?_) fun x hx hx' => ?_
    · obtain ⟨⟨-, hs⟩, hv⟩ := (Finset.mem_filter.1 hx).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hs, hv⟩
    · obtain ⟨hs, hv⟩ := (Finset.mem_filter.1 hx).2
      have hxM : x ∉ M := fun hxM =>
        hx' (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hxM, hs⟩, hv⟩)
      rw [hfU x hxM, CharTwo.add_self_eq_zero]
  · rw [Finset.sum_add_distrib]
    refine CharTwo.add_eq_zero.2 (Finset.sum_nbij' (fun x => r₂ (r₁ x)) (fun x => r₁ (r₂ x))
      ?_ ?_ (fun x _ => by simp [h.invol₁, h.invol₂]) (fun x _ => by simp [h.invol₁, h.invol₂])
      fun x _ => ?_)
    · intro x hx
      simpa [hσ₁, hσ₂, (hpt _).1, (hpt _).2] using hx
    · intro x hx
      simpa [hσ₁, hσ₂, (hpt _).1, (hpt _).2] using hx
    · rw [h.invol₂, hf₁]

omit [Finite Φ] in
/-- Unless there is no flag to cut at, every face of the cut of a connected surface has
boundary. -/
theorem exists_boundary_flag (hc : IsConnected r₀ r₁ r₂) (hM : ∀ x ∈ M, s₂ x = x)
    (hU : ∀ x ∉ M, s₂ x = r₂ x) (h₂ : ∀ x ∈ M, r₂ x ∈ M) {m : Φ} (hm : m ∈ M) (x : Φ) :
    ∃ y, s₂ y = y ∧ flagSetoid r₀ r₁ s₂ x y := by
  classical
  set S := flagSetoid r₀ r₁ s₂
  by_contra hno
  have key : ∀ a, flagSetoid r₀ r₁ r₂ x a → S x a := fun a ha => by
    refine (iff_of_eq ((flagSetoid_le (r := Setoid.ker fun a => S x a) (fun a => ?_) (fun a => ?_)
      fun a => ?_) ha)).1 (Setoid.refl' _ _)
    · exact propext ⟨fun e => Setoid.trans' _ e (flagSetoid_apply₀ r₀ r₁ s₂ a),
        fun e => Setoid.trans' _ e (Setoid.symm' _ (flagSetoid_apply₀ r₀ r₁ s₂ a))⟩
    · exact propext ⟨fun e => Setoid.trans' _ e (flagSetoid_apply₁ r₀ r₁ s₂ a),
        fun e => Setoid.trans' _ e (Setoid.symm' _ (flagSetoid_apply₁ r₀ r₁ s₂ a))⟩
    · by_cases haM : a ∈ M
      · exact propext ⟨fun e => absurd ⟨a, hM a haM, e⟩ hno,
          fun e => absurd ⟨r₂ a, hM _ (h₂ a haM), e⟩ hno⟩
      · rw [← hU a haM]
        exact propext ⟨fun e => Setoid.trans' _ e (flagSetoid_apply₂ r₀ r₁ s₂ a),
          fun e => Setoid.trans' _ e (Setoid.symm' _ (flagSetoid_apply₂ r₀ r₁ s₂ a))⟩
  exact hno ⟨m, hM m hm, key m (hc x m)⟩

omit [Finite Φ] in
/-- Values at the flags of a connected surface that agree along and across every side are
equal. -/
theorem eq_of_eq_across {α : Type*} (h : IsFlagSurface r₀ r₁ r₂) (hc : IsConnected r₀ r₁ r₂)
    {σ : Φ → Bool} (hσ₂ : ∀ x, σ (r₂ x) = !σ x) (h₂ : ∀ x ∈ M, r₂ x ∈ M) (f : Φ → α)
    (hf₀ : ∀ x, f (r₀ x) = f x) (hf₁ : ∀ x, f (r₁ x) = f x) (hfU : ∀ x ∉ M, f (r₂ x) = f x)
    (hfM : ∀ x ∈ M, σ x = false → f (r₂ x) = f x) (a b : Φ) : f a = f b := by
  refine flagSetoid_le (r := Setoid.ker f) (fun x => (hf₀ x).symm) (fun x => (hf₁ x).symm)
    (fun x => ?_) (hc a b)
  show f x = f (r₂ x)
  by_cases hx : x ∈ M
  · cases hσx : σ x
    · exact (hfM x hx hσx).symm
    · have := hfM (r₂ x) (h₂ x hx) (by simp [hσ₂, hσx])
      rwa [h.invol₂] at this
  · rw [hfU x hx]

/-- **The faces of a connected graph on a sphere.** There are no more of them than two more than
the edges less the vertices. -/
theorem card_faces_le (h : IsFlagSurface r₀ r₁ r₂) (hc : IsConnected r₀ r₁ r₂)
    {σ : Φ → Bool} (hσ₀ : ∀ x, σ (r₀ x) = !σ x) (hσ₁ : ∀ x, σ (r₁ x) = !σ x)
    (hσ₂ : ∀ x, σ (r₂ x) = !σ x) (hU : ∀ x ∉ M, s₂ x = r₂ x)
    (h₀ : ∀ x ∈ M, r₀ x ∈ M) (h₂ : ∀ x ∈ M, r₂ x ∈ M)
    (hconn : ∀ x ∈ M, ∀ y ∈ M, Relation.EqvGen
      (fun a b => a ∈ M ∧ b ∈ M ∧ (b = r₀ a ∨ circleSetoid r₁ r₂ a b)) x y) :
    Nat.card (Quotient (flagSetoid r₀ r₁ s₂)) + Nat.card (MeetingClasses r₁ r₂ M) ≤
      Nat.card (MeetingClasses r₀ r₂ M) + 2 := by
  classical
  have := Fintype.ofFinite Φ
  have := Fintype.ofFinite (MeetingClasses r₀ r₂ M)
  let edge : Φ → Quotient (circleSetoid r₀ r₂) := Quotient.mk _
  let pt : Φ → Quotient (circleSetoid r₁ r₂) := Quotient.mk _
  let face : Φ → Quotient (flagSetoid r₀ r₁ s₂) := Quotient.mk _
  have hpt₁ : ∀ x, pt (r₁ x) = pt x :=
    fun x => Quotient.sound (Setoid.symm' _ (circleSetoid_left r₁ r₂ x))
  have hpt₂ : ∀ x, pt (r₂ x) = pt x :=
    fun x => Quotient.sound (Setoid.symm' _ (circleSetoid_right r₁ r₂ x))
  have hface₀ : ∀ x, face (r₀ x) = face x :=
    fun x => Quotient.sound (Setoid.symm' _ (flagSetoid_apply₀ r₀ r₁ s₂ x))
  have hface₁ : ∀ x, face (r₁ x) = face x :=
    fun x => Quotient.sound (Setoid.symm' _ (flagSetoid_apply₁ r₀ r₁ s₂ x))
  have hfaceU : ∀ x ∉ M, face (r₂ x) = face x := fun x hx => by
    rw [← hU x hx]
    exact Quotient.sound (Setoid.symm' _ (flagSetoid_apply₂ r₀ r₁ s₂ x))
  have hedge₀ : ∀ x, edge (r₀ x) = edge x :=
    fun x => Quotient.sound (Setoid.symm' _ (circleSetoid_left r₀ r₂ x))
  have hedge₂ : ∀ x, edge (r₂ x) = edge x :=
    fun x => Quotient.sound (Setoid.symm' _ (circleSetoid_right r₀ r₂ x))
  -- a flag of each edge with the chosen orientation
  have hrep : ∀ e : MeetingClasses r₀ r₂ M, ∃ x, x ∈ M ∧ σ x = false ∧ edge x = e.1 := by
    rintro ⟨_, x, hx, rfl⟩
    cases hσx : σ x
    · exact ⟨x, hx, hσx, rfl⟩
    · exact ⟨r₀ x, h₀ x hx, by simp [hσ₀, hσx], hedge₀ x⟩
  choose rep hrepM hrepσ hrepe using hrep
  have hcases : ∀ x (hx : x ∈ M), σ x = false →
      x = rep ⟨edge x, x, hx, rfl⟩ ∨ x = r₀ (r₂ (rep ⟨edge x, x, hx, rfl⟩)) := by
    intro x hx hσx
    set z := rep ⟨edge x, x, hx, rfl⟩
    have hz : σ z = false := hrepσ _
    rcases (h.circleSetoid₀₂_iff z x).1 (Quotient.exact (hrepe _)) with e | e | e | e
    all_goals
      first
        | exact Or.inl e
        | exact Or.inr e
        | (rw [e] at hσx; simp [hσ₀, hσ₂, hz] at hσx)
  have hne : ∀ x, x ≠ r₀ (r₂ x) := fun x e => h.ne₀₂ x (by
    conv_lhs => rw [e]
    rw [h.invol₀])
  refine card_add_card_le (fun e => (⟨pt (rep e), rep e, hrepM e, rfl⟩ : MeetingClasses r₁ r₂ M))
    (fun e => ⟨pt (r₀ (rep e)), r₀ (rep e), h₀ _ (hrepM e), rfl⟩)
    (fun e => face (rep e)) (fun e => face (r₂ (rep e))) (fun f v => ?_) ?_ ?_
  · let g : Φ → ZMod 2 := fun x => f (face x) + f (face (r₂ x))
    have hg : ∀ x, g (r₀ (r₂ x)) = g x := fun x => by
      simp only [g]
      rw [← h.comm, hface₀, hface₀, h.invol₂, add_comm]
    have hptswap : ∀ x, pt (r₀ (r₂ x)) = pt (r₀ x) := fun x => by rw [h.comm, hpt₂]
    -- the terms are the flags of the chosen orientation at the vertex, two for every edge
    have hsum : ∑ x with (x ∈ M ∧ σ x = false) ∧ pt x = v.1, g x =
        ∑ e, g (rep e) * ((if pt (rep e) = v.1 then 1 else 0) +
          if pt (r₀ (rep e)) = v.1 then 1 else 0) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := edge)
        (t := Finset.univ.image (Subtype.val : MeetingClasses r₀ r₂ M → _)) (fun x hx =>
          Finset.mem_image.2 ⟨⟨edge x, x, (Finset.mem_filter.1 hx).2.1.1, rfl⟩,
            Finset.mem_univ _, rfl⟩), Finset.sum_image (fun a _ b _ e => Subtype.ext e)]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_filter, Finset.sum_filter,
        Finset.sum_eq_add (rep e) (r₀ (r₂ (rep e))) (hne _) ?_ (by simp) (by simp)]
      · simp only [hrepM e, h₀ _ (h₂ _ (hrepM e)), hrepσ e, hσ₀, hσ₂, Bool.not_not, hrepe e,
          hedge₀, hedge₂, hptswap, hg, true_and, if_true, and_true, mul_add, mul_ite, mul_one,
          mul_zero]
      · intro x _ hx
        split_ifs with h₁ h₃
        · obtain ⟨⟨hxM, hσx⟩, -⟩ := h₁
          have := hcases x hxM hσx
          rw [show (⟨edge x, x, hxM, rfl⟩ : MeetingClasses r₀ r₂ M) = e from Subtype.ext h₃] at this
          exact absurd this (not_or.2 hx)
        all_goals rfl
    simp only [Subtype.ext_iff]
    exact hsum.symm.trans (sum_face_add_face_eq_zero h hσ₁ hσ₂ (fun x => f (face x))
      (fun x => congrArg f (hface₁ x)) (fun x hx => congrArg f (hfaceU x hx)) v.1)
  · intro y hy
    refine eq_of_eqvGen_edges h.invol₀ hσ₀ y (fun x hx hx₀ hσx => ?_) hconn
    have he := hy ⟨edge x, x, hx, rfl⟩
    rcases hcases x hx hσx with e | e
    · exact (congrArg y (Subtype.ext (congrArg pt e))).trans
        (he.trans (congrArg y (Subtype.ext (congrArg (fun u => pt (r₀ u)) e.symm))))
    · refine (congrArg y (Subtype.ext ((congrArg pt e).trans ?_))).trans
        (he.symm.trans (congrArg y (Subtype.ext
          (((congrArg (fun u => pt (r₀ u)) e).trans ?_).symm))))
      · rw [h.comm, hpt₂]
      · rw [h.invol₀, hpt₂]
  · intro f hf p q
    obtain ⟨a, rfl⟩ := Quotient.exists_rep p
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q
    refine eq_of_eq_across h hc hσ₂ h₂ (fun x => f (face x)) (fun x => congrArg f (hface₀ x))
      (fun x => congrArg f (hface₁ x)) (fun x hx => congrArg f (hfaceU x hx))
      (fun x hx hσx => ?_) a b
    have he := hf ⟨edge x, x, hx, rfl⟩
    rcases hcases x hx hσx with e | e
    · rw [← e] at he
      exact he.symm
    · rw [e, hface₀, ← h.comm, hface₀, h.invol₂]
      exact he

/-- **Potentials on the faces.** Cutting a sphere along a connected graph leaves discs, or the
sphere when there is no edge to cut, so values as on a disc have potentials. -/
theorem exists_potential_cut (h : IsFlagSurface r₀ r₁ r₂) (hs : IsBorderedSurface r₀ r₁ s₂)
    (hc : IsConnected r₀ r₁ r₂) (hχ : eulerChar r₀ r₁ r₂ = 2) (φ₀ : Φ)
    {σ : Φ → Bool} (hσ₀ : ∀ x, σ (r₀ x) = !σ x) (hσ₁ : ∀ x, σ (r₁ x) = !σ x)
    (hσ₂ : ∀ x, σ (r₂ x) = !σ x) (hM : ∀ x ∈ M, s₂ x = x) (hU : ∀ x ∉ M, s₂ x = r₂ x)
    (h₀ : ∀ x ∈ M, r₀ x ∈ M) (h₂ : ∀ x ∈ M, r₂ x ∈ M)
    (hconn : ∀ x ∈ M, ∀ y ∈ M, Relation.EqvGen
      (fun a b => a ∈ M ∧ b ∈ M ∧ (b = r₀ a ∨ circleSetoid r₁ r₂ a b)) x y)
    {G : Type*} [Group G] {ψ : Φ → G} (hψ : ∀ p, ψ (r₁ p) = ψ p)
    (hside : ∀ p, (ψ (s₂ p))⁻¹ * ψ (r₀ (s₂ p)) = (ψ p)⁻¹ * ψ (r₀ p)) :
    ∃ φ : Φ → G, (∀ p, φ (r₁ p) = φ p) ∧ (∀ p, φ (s₂ p) = φ p) ∧
      ∀ p, (φ p)⁻¹ * φ (r₀ p) = (ψ p)⁻¹ * ψ (r₀ p) := by
  classical
  by_cases hne : M.Nonempty
  swap
  · have e : s₂ = r₂ := Equiv.ext fun x => hU x fun hx => hne ⟨x, hx⟩
    subst e
    exact hs.exists_potential_of_eulerChar_eq_two hc hχ φ₀ hψ hside
  obtain ⟨m, hm⟩ := hne
  set S := flagSetoid r₀ r₁ s₂
  have hbd : ∀ x, ∃ y, s₂ y = y ∧ S x y := exists_boundary_flag hc hM hU h₂ hm
  -- every face is a disc
  have hdisc : ∀ x, eulerChar (FlagMove.componentPerm₀ r₀ r₁ s₂ x)
      (FlagMove.componentPerm₁ r₀ r₁ s₂ x) (FlagMove.componentPerm₂ r₀ r₁ s₂ x) = 1 := by
    intro x
    have hk₀ := FlagMove.apply_mem_class_iff (flagSetoid_apply₀ r₀ r₁ s₂) x
    have hk₁ := FlagMove.apply_mem_class_iff (flagSetoid_apply₁ r₀ r₁ s₂) x
    have hk₂ := FlagMove.apply_mem_class_iff (flagSetoid_apply₂ r₀ r₁ s₂) x
    have hadd := FlagMove.eulerChar_eq_add hk₀ hk₁ hk₂
    have hcompl := fun {a : Perm Φ} (ha : ∀ z, a z ∈ FlagMove.Component r₀ r₁ s₂ x ↔
      z ∈ FlagMove.Component r₀ r₁ s₂ x) => FlagMove.apply_mem_compl_iff ha
    have hrest := (hs.subtypePerm (hcompl hk₀) (hcompl hk₁) (hcompl hk₂)).eulerChar_le_card
      fun z => by
        obtain ⟨y, hy, hzy⟩ := hbd z.1
        refine ⟨⟨y, fun hy' => z.2 (Setoid.trans' _ hy' (Setoid.symm' _ hzy))⟩,
          Subtype.ext hy, ?_⟩
        rw [FlagMove.flagSetoid_subtypePerm]
        exact hzy
    obtain ⟨y, hy, hxy⟩ := hbd x
    have hle := (hs.subtypePerm hk₀ hk₁ hk₂).eulerChar_le_one
      (FlagMove.isConnected_component r₀ r₁ s₂ x) (φ₀ := ⟨y, hxy⟩) (Subtype.ext hy)
    have hcard := NormalSurfaces.card_quotient_eq_add_of_isSaturated S
      (K := FlagMove.Component r₀ r₁ s₂ x) fun a b e ha => Setoid.trans' S ha e
    have hone : Nat.card (Quotient (S.comap
        (Subtype.val : FlagMove.Component r₀ r₁ s₂ x → Φ))) = 1 := by
      refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => ?_⟩,
        ⟨Quotient.mk _ ⟨x, Setoid.refl' S x⟩⟩⟩
      induction p using Quotient.inductionOn
      induction q using Quotient.inductionOn
      rename_i a b
      exact Quotient.sound (Setoid.trans' S (Setoid.symm' S a.2) b.2)
    have hfaces := card_faces_le h hc hσ₀ hσ₁ hσ₂ hU h₀ h₂ hconn
    have hχs := eulerChar_cut_eq h hs hM hU
    rw [FlagMove.flagSetoid_subtypePerm] at hrest
    rw [hcard, hone] at hfaces
    unfold FlagMove.componentPerm₀ FlagMove.componentPerm₁ FlagMove.componentPerm₂
    simp only [S] at hfaces
    omega
  have hpot : ∀ x, ∃ φ : FlagMove.Component r₀ r₁ s₂ x → G,
      (∀ p, φ (FlagMove.componentPerm₁ r₀ r₁ s₂ x p) = φ p) ∧
      (∀ p, φ (FlagMove.componentPerm₂ r₀ r₁ s₂ x p) = φ p) ∧
      ∀ p, (φ p)⁻¹ * φ (FlagMove.componentPerm₀ r₀ r₁ s₂ x p) =
        (ψ p.1)⁻¹ * ψ (r₀ p.1) := fun x => by
    obtain ⟨y, hy, hxy⟩ := hbd x
    have hsx : IsBorderedSurface (FlagMove.componentPerm₀ r₀ r₁ s₂ x)
        (FlagMove.componentPerm₁ r₀ r₁ s₂ x) (FlagMove.componentPerm₂ r₀ r₁ s₂ x) :=
      hs.subtypePerm _ _ _
    exact hsx.exists_potential (FlagMove.isConnected_component r₀ r₁ s₂ x) (hdisc x)
      ⟨⟨y, hxy⟩, Subtype.ext hy⟩ (ψ := fun p => ψ p.1) (fun p => hψ p.1) fun p => hside p.1
  choose P hP₁ hP₂ hP₀ using hpot
  let pot : Φ → G := fun x => P (Quotient.mk S x).out ⟨x, Quotient.mk_out (s := S) x⟩
  have hpot : ∀ (a x : Φ), a = (Quotient.mk S x).out → ∀ hx, pot x = P a ⟨x, hx⟩ := by
    rintro _ x rfl hx
    rfl
  have hrep : ∀ {r : Perm Φ}, (∀ x, S x (r x)) → ∀ x,
      (Quotient.mk S x).out = (Quotient.mk S (r x)).out := fun hr x => by
    rw [Quotient.sound (hr x)]
  refine ⟨pot, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have hx := Quotient.mk_out (s := S) x
    rw [hpot _ x rfl hx, hpot _ _ (hrep (flagSetoid_apply₁ r₀ r₁ s₂) x)
      (Setoid.trans' _ hx (flagSetoid_apply₁ r₀ r₁ s₂ x))]
    exact hP₁ _ ⟨x, hx⟩
  · have hx := Quotient.mk_out (s := S) x
    rw [hpot _ x rfl hx, hpot _ _ (hrep (flagSetoid_apply₂ r₀ r₁ s₂) x)
      (Setoid.trans' _ hx (flagSetoid_apply₂ r₀ r₁ s₂ x))]
    exact hP₂ _ ⟨x, hx⟩
  · have hx := Quotient.mk_out (s := S) x
    rw [hpot _ x rfl hx, hpot _ _ (hrep (flagSetoid_apply₀ r₀ r₁ s₂) x)
      (Setoid.trans' _ hx (flagSetoid_apply₀ r₀ r₁ s₂ x))]
    exact hP₀ _ ⟨x, hx⟩

end NormalSurfaces.Knottedness
