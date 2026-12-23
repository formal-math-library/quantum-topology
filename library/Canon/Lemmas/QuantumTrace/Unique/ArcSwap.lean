/-
Agreement of two quantum trace families on an arc system is kept when two ends, consecutive in
height on one edge, exchange their heights.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcSystem
import Canon.Lemmas.QuantumTrace.Unique.ArcParam
import Canon.Lemmas.QuantumTrace.Unique.FanValue
import Canon.Lemmas.Skein.TangleDisjointSum
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange

/-!
# The exchange of two consecutive heights of an arc system

Two quantum trace families which agree on the stated tangles of an arc system with one system
of heights, for all states, agree on it with the heights in which two ends of one edge,
consecutive in height on that edge, are exchanged.  This file contains the reduction of that
statement to two facts about arc systems, which it takes as hypotheses:

* isotopy: two admissible systems of heights which order the ends on every edge in the same way
  give isotopic stated tangles;
* the swap identity: for heights in normal form (constant near the ends on the edge, the same
  half-width), the sums over the states on the edge of the values of a quantum trace family
  against the values of a fan of corner arcs agree before and after the exchange.

The heights are first brought to the normal form: `Skein.endFlatHeight h₀ h₁` is the height which
is `h₀` on the first third of the arc and `h₁` on the last third.  The ends on the edge are
listed by increasing height, the two swap identities of the two families are subtracted, and
the state matrix of a fan is injective (`Skein.IsQuantumTrace.eq_zero_of_forall_sum_tmul_fanValue`).

## Main definitions and statements

* `Skein.endFlatHeight`: heights constant near the two ends of an arc.
* `Skein.exists_strictMono_enumeration`: the points of a finite set, listed by increasing value
  of a function which is injective on the set.
* `Skein.IsQuantumTrace.agree_swap_of_exists_swap_identity`: the swap lemma, from the isotopy
  lemma and the swap identity.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Set

universe u v t

noncomputable section

namespace Skein

/-! ### Heights in normal form -/

/-- The height which is `h₀` for the parameters `τ ≤ 1 / 3` and `h₁` for the parameters
`τ ≥ 2 / 3`, smooth in the parameter. -/
def endFlatHeight (h₀ h₁ τ : ℝ) : ℝ :=
  h₀ + (h₁ - h₀) * Real.smoothTransition (3 * τ - 1)

/-- The flat height is smooth. -/
theorem contDiff_endFlatHeight (h₀ h₁ : ℝ) : ContDiff ℝ ∞ (endFlatHeight h₀ h₁) :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The flat height is the first height on the first third. -/
theorem endFlatHeight_of_le {h₀ h₁ τ : ℝ} (hτ : τ ≤ 1 / 3) : endFlatHeight h₀ h₁ τ = h₀ := by
  rw [endFlatHeight, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- The flat height is the second height on the last third. -/
theorem endFlatHeight_of_ge {h₀ h₁ τ : ℝ} (hτ : 2 / 3 ≤ τ) : endFlatHeight h₀ h₁ τ = h₁ := by
  rw [endFlatHeight, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  ring

variable {m : ℕ}

/-- Near an end of an arc, the flat heights with prescribed values at the ends are constant. -/
theorem endFlatHeight_eq_of_abs_le (g : Fin m × Bool → ℝ) (p : Fin m × Bool) {τ : ℝ}
    (hτ : |τ - endParam p.2| ≤ 1 / 3) :
    endFlatHeight (g (p.1, false)) (g (p.1, true)) τ = g p := by
  obtain ⟨j, b⟩ := p
  cases b
  · have h0 : endParam false = 0 := rfl
    rw [h0, sub_zero] at hτ
    exact endFlatHeight_of_le (le_trans (le_abs_self τ) hτ)
  · have h1 : endParam true = 1 := rfl
    rw [h1] at hτ
    exact endFlatHeight_of_ge (by linarith [neg_abs_le (τ - 1)])

/-- The heights of the ends of the flat heights with prescribed values at the ends. -/
theorem arcEndHeight_endFlatHeight (g : Fin m × Bool → ℝ) (p : Fin m × Bool) :
    arcEndHeight (fun j => endFlatHeight (g (j, false)) (g (j, true))) p = g p := by
  refine endFlatHeight_eq_of_abs_le g p ?_
  rw [sub_self, abs_zero]
  norm_num

/-! ### Listing a finite set by increasing heights -/

/-- The points of a finite set, listed by increasing value of a real function which is injective
on the set. -/
theorem exists_strictMono_enumeration {P : Type*} {s : Set P} (hs : s.Finite) {g : P → ℝ}
    (hg : InjOn g s) :
    ∃ (n : ℕ) (ends : Fin n → P), Function.Injective ends ∧ (∀ p, p ∈ s ↔ p ∈ range ends) ∧
      StrictMono fun i => g (ends i) := by
  classical
  set T : Finset ℝ := hs.toFinset.image g with hT
  have hmemT : ∀ i : Fin T.card, ∃ p ∈ s, g p = T.orderEmbOfFin rfl i := fun i => by
    have h1 : T.orderEmbOfFin rfl i ∈ T := T.orderEmbOfFin_mem rfl i
    obtain ⟨p, hp, hpg⟩ := Finset.mem_image.1 h1
    exact ⟨p, hs.mem_toFinset.1 hp, hpg⟩
  choose ends hends hval using hmemT
  refine ⟨T.card, ends, fun i j hij => ?_, fun p => ⟨fun hp => ?_, ?_⟩, fun i j hij => ?_⟩
  · have h1 : T.orderEmbOfFin rfl i = T.orderEmbOfFin rfl j := by rw [← hval, ← hval, hij]
    exact (T.orderEmbOfFin rfl).injective h1
  · have h1 : g p ∈ (T : Set ℝ) :=
      Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, hs.mem_toFinset.2 hp, rfl⟩)
    rw [← T.range_orderEmbOfFin rfl] at h1
    obtain ⟨i, hi⟩ := h1
    exact ⟨i, hg (hends i) hp ((hval i).trans hi)⟩
  · rintro ⟨i, rfl⟩
    exact hends i
  · show g (ends i) < g (ends j)
    rw [hval, hval]
    exact (T.orderEmbOfFin rfl).strictMono hij

/-- Two points of a set listed by increasing heights, with no point of the set strictly between
them in height, are consecutive in the list. -/
theorem exists_consecutive_of_strictMono {P : Type*} {s : Set P} {g : P → ℝ} {n : ℕ}
    {ends : Fin n → P} (hrange : ∀ p, p ∈ s ↔ p ∈ range ends)
    (hmono : StrictMono fun i => g (ends i)) {a b : P} (ha : a ∈ s) (hb : b ∈ s)
    (hab : g a < g b) (hcons : ∀ c ∈ s, ¬(g a < g c ∧ g c < g b)) :
    ∃ (i₀ : Fin n) (hi₀ : (i₀ : ℕ) + 1 < n), a = ends i₀ ∧ b = ends ⟨(i₀ : ℕ) + 1, hi₀⟩ := by
  obtain ⟨i, rfl⟩ := (hrange a).1 ha
  obtain ⟨j, rfl⟩ := (hrange b).1 hb
  have hij : i < j := hmono.lt_iff_lt.1 hab
  have hi : (i : ℕ) + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.2
  refine ⟨i, hi, rfl, ?_⟩
  by_contra hne
  have hk : (⟨(i : ℕ) + 1, hi⟩ : Fin n) < j := by
    refine lt_of_le_of_ne (Nat.succ_le_of_lt hij) fun h => hne ?_
    rw [h]
  exact hcons (ends ⟨(i : ℕ) + 1, hi⟩) ((hrange _).2 ⟨_, rfl⟩)
    ⟨hmono (Fin.lt_def.2 (Nat.lt_succ_self _)), hmono hk⟩

/-- A state restated at the listed ends with its own values is the state itself. -/
theorem restate_self {n : ℕ} (σ : Fin m → Bool → ℤˣ) {ends : Fin n → Fin m × Bool}
    (hends : Function.Injective ends) :
    restate σ ends (fun i => σ (ends i).1 (ends i).2) = σ := by
  funext j b
  rw [restate]
  by_cases hp : ∃ i, ends i = (j, b)
  · obtain ⟨i, hi⟩ := hp
    rw [← hi, hends.extend_apply, hi]
  · rw [Function.extend_apply' _ _ _ hp]

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr Tr' : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  [Fintype F] {lam : Surface.IdealTriangulation S F E}

/-- **The swap lemma, from the isotopy lemma and the swap identity.**  Let `hiso` say that two
admissible systems of heights of the arc system which order the ends on every edge in the same
way give isotopic stated tangles, and let `hswap` be the swap identity for heights in normal
form.  If two quantum trace families agree on the arc system with the heights `η` for all
states, they agree on it with the heights `η'` for all states, when `η'` orders the ends as `η`
does except that the two ends `a`, `b` on one edge, consecutive in `η`-height among the ends on
that edge, are exchanged. -/
theorem agree_swap_of_exists_swap_identity (hTr : IsQuantumTrace w Tr)
    (hTr' : IsQuantumTrace w Tr') (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) {f : Fin m → F}
    {x : Fin m → ℝ → Fin 3 → ℝ} (hx : IsArcSystem lam f x)
    (hiso : ∀ {η η' : Fin m → ℝ → ℝ} {r r' : ℝ} (hη : IsArcParam lam f x η r)
      (hη' : IsArcParam lam f x η' r'),
      (∀ (p q : Fin m × Bool) (e : E), EndOn lam f x p e → EndOn lam f x q e →
        (arcEndHeight η p < arcEndHeight η q ↔ arcEndHeight η' p < arcEndHeight η' q)) →
      ∀ σ : Fin m → Bool → ℤˣ, (arcSystemTangle hη σ).IsotopicB (arcSystemTangle hη' σ))
    (hswap : ∀ {η η' : Fin m → ℝ → ℝ} {r : ℝ} (hη : IsArcParam lam f x η r)
      (hη' : IsArcParam lam f x η' r) (e : E) {n : ℕ} (ends : Fin n → Fin m × Bool),
      Function.Injective ends → (∀ p, EndOn lam f x p e ↔ p ∈ Set.range ends) →
      (StrictMono fun i => arcEndHeight η (ends i)) →
      ∀ (i₀ : Fin n) (hi₀ : (i₀ : ℕ) + 1 < n),
      (∀ i, arcEndHeight η' (ends i) =
        arcEndHeight η (ends (Equiv.swap i₀ ⟨(i₀ : ℕ) + 1, hi₀⟩ i))) →
      (∀ i, ∃ δ > 0, ∀ τ, |τ - endParam (ends i).2| ≤ δ →
        η (ends i).1 τ = arcEndHeight η (ends i) ∧ η' (ends i).1 τ = arcEndHeight η' (ends i)) →
      (∀ (p q : Fin m × Bool) (e' : E), e' ≠ e → EndOn lam f x p e' → EndOn lam f x q e' →
        (arcEndHeight η p < arcEndHeight η q ↔ arcEndHeight η' p < arcEndHeight η' q)) →
      ∃ (E₂ : Type t) (side₂ : PUnit.{v + 1} → Fin 3 → E₂)
        (_ : Function.Injective (side₂ PUnit.unit)) (l : Fin 3) (κ : Fin n → Bool),
        ∀ (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
            [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
            (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
            lam.IsSmooth (𝓡∂ 2) o →
              ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))),
          IsQuantumTrace w Tr → ∀ (σ : Fin m → Bool → ℤˣ) (s : Fin n → ℤˣ),
          ∑ t : Fin n → ℤˣ,
            (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _
              (arcSystemTangle hη (restate σ ends t)))) : ChekhovFock R w lam.side) ⊗ₜ[R]
              fanValue (R := R) w side₂ PUnit.unit l κ (List.finRange n) t s =
          ∑ t : Fin n → ℤˣ,
            (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _
              (arcSystemTangle hη' (restate σ ends t)))) : ChekhovFock R w lam.side) ⊗ₜ[R]
              fanValue (R := R) w side₂ PUnit.unit l κ
                ((List.finRange n).map (Equiv.swap i₀ ⟨(i₀ : ℕ) + 1, hi₀⟩)) t s)
    {η η' : Fin m → ℝ → ℝ} {r r' : ℝ}
    (hη : IsArcParam lam f x η r) (hη' : IsArcParam lam f x η' r') (a b : Fin m × Bool) (e : E)
    (ha : EndOn lam f x a e) (hb : EndOn lam f x b e) (hab : arcEndHeight η a < arcEndHeight η b)
    (hcons : ∀ c, EndOn lam f x c e → ¬(arcEndHeight η a < arcEndHeight η c ∧
      arcEndHeight η c < arcEndHeight η b))
    (hord : ∀ (p q : Fin m × Bool) (e' : E), EndOn lam f x p e' → EndOn lam f x q e' →
      (arcEndHeight η p < arcEndHeight η q ↔
        arcEndHeight η' (Equiv.swap a b p) < arcEndHeight η' (Equiv.swap a b q)))
    (hagree : ∀ σ : Fin m → Bool → ℤˣ,
      Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη σ))) =
        Tr' S o F E lam h (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη σ))))
    (σ : Fin m → Bool → ℤˣ) :
    Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη' σ))) =
      Tr' S o F E lam h (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη' σ))) := by
  classical
  -- the exchange keeps the edge of an end
  have huniq : ∀ {p : Fin m × Bool} {e₁ e₂ : E}, EndOn lam f x p e₁ → EndOn lam f x p e₂ →
      e₁ = e₂ := fun {p} _ _ h₁ h₂ => (hx.existsUnique_endOn p).unique h₁ h₂
  have hsw : ∀ (p : Fin m × Bool) (e' : E), EndOn lam f x p e' →
      EndOn lam f x (Equiv.swap a b p) e' := by
    intro p e' hp
    by_cases hpa : p = a
    · rw [hpa, Equiv.swap_apply_left]
      rw [hpa] at hp
      exact huniq ha hp ▸ hb
    · by_cases hpb : p = b
      · rw [hpb, Equiv.swap_apply_right]
        rw [hpb] at hp
        exact huniq hb hp ▸ ha
      · rwa [Equiv.swap_apply_of_ne_of_ne hpa hpb]
  have hne : ∀ (p q : Fin m × Bool) (e' : E), p ≠ q → EndOn lam f x p e' →
      EndOn lam f x q e' → arcEndHeight η p ≠ arcEndHeight η q := fun p q e' hpq hp hq =>
    hη.arcEndHeight_ne hside hx hpq hp hq
  -- one half-width for the two normal forms
  obtain ⟨r₁, hr₁, hsep⟩ : ∃ r₁ > 0, ∀ (p q : Fin m × Bool) (e' : E), p ≠ q →
      EndOn lam f x p e' → EndOn lam f x q e' →
      2 * r₁ < |arcEndHeight η p - arcEndHeight η q| := by
    set Q : Set ((Fin m × Bool) × (Fin m × Bool)) :=
      {pq | pq.1 ≠ pq.2 ∧ ∃ e', EndOn lam f x pq.1 e' ∧ EndOn lam f x pq.2 e'} with hQ
    rcases Q.eq_empty_or_nonempty with hemp | hnon
    · refine ⟨1, one_pos, fun p q e' hpq hp hq => ?_⟩
      have : (p, q) ∈ Q := ⟨hpq, e', hp, hq⟩
      rw [hemp] at this
      exact absurd this (notMem_empty _)
    · obtain ⟨pq₀, hpq₀, hmin⟩ := Set.exists_min_image Q
        (fun pq => |arcEndHeight η pq.1 - arcEndHeight η pq.2|) (Set.toFinite Q) hnon
      obtain ⟨hne₀, e₀, hp₀, hq₀⟩ := hpq₀
      have hpos : 0 < |arcEndHeight η pq₀.1 - arcEndHeight η pq₀.2| :=
        abs_pos.2 (sub_ne_zero.2 (hne _ _ e₀ hne₀ hp₀ hq₀))
      refine ⟨|arcEndHeight η pq₀.1 - arcEndHeight η pq₀.2| / 4, by positivity,
        fun p q e' hpq hp hq => ?_⟩
      have := hmin (p, q) ⟨hpq, e', hp, hq⟩
      simp only at this
      linarith
  -- the normal forms
  set η₁ : Fin m → ℝ → ℝ := fun j =>
    endFlatHeight (arcEndHeight η (j, false)) (arcEndHeight η (j, true)) with hη₁_def
  set η₁' : Fin m → ℝ → ℝ := fun j =>
    endFlatHeight (arcEndHeight η (Equiv.swap a b (j, false)))
      (arcEndHeight η (Equiv.swap a b (j, true))) with hη₁'_def
  have hval : ∀ p, arcEndHeight η₁ p = arcEndHeight η p := fun p =>
    arcEndHeight_endFlatHeight (arcEndHeight η) p
  have hval' : ∀ p, arcEndHeight η₁' p = arcEndHeight η (Equiv.swap a b p) := fun p =>
    arcEndHeight_endFlatHeight (fun q => arcEndHeight η (Equiv.swap a b q)) p
  have hη₁ : IsArcParam lam f x η₁ r₁ :=
    hx.isArcParam h hside (fun j => contDiff_endFlatHeight _ _) hr₁ fun p q e' hpq hp hq => by
      rw [hval, hval]
      exact hsep p q e' hpq hp hq
  have hη₁' : IsArcParam lam f x η₁' r₁ :=
    hx.isArcParam h hside (fun j => contDiff_endFlatHeight _ _) hr₁ fun p q e' hpq hp hq => by
      rw [hval', hval']
      exact hsep _ _ e' (fun h' => hpq ((Equiv.swap a b).injective h')) (hsw p e' hp)
        (hsw q e' hq)
  -- the two given systems of heights are isotopic to the normal forms
  have hiso₁ : ∀ τ : Fin m → Bool → ℤˣ,
      CoarseStatedSkein.mk o R (w⁻¹ ^ 2) (arcSystemTangle hη τ) =
        CoarseStatedSkein.mk o R (w⁻¹ ^ 2) (arcSystemTangle hη₁ τ) := fun τ =>
    TangleSkein.mk_eq_of_isotopicB o _ _ R _ (hiso hη hη₁ (fun p q e' _ _ => by
      rw [hval, hval]) τ)
  have hiso₁' : ∀ τ : Fin m → Bool → ℤˣ,
      CoarseStatedSkein.mk o R (w⁻¹ ^ 2) (arcSystemTangle hη' τ) =
        CoarseStatedSkein.mk o R (w⁻¹ ^ 2) (arcSystemTangle hη₁' τ) := fun τ =>
    TangleSkein.mk_eq_of_isotopicB o _ _ R _ (hiso hη' hη₁' (fun p q e' hp hq => by
      rw [hval', hval', hord _ _ e' (hsw p e' hp) (hsw q e' hq), Equiv.swap_apply_self,
        Equiv.swap_apply_self]) τ)
  rw [hiso₁' σ]
  have hagree₁ : ∀ τ : Fin m → Bool → ℤˣ,
      Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη₁ τ))) =
        Tr' S o F E lam h (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη₁ τ))) := fun τ => by
    rw [← hiso₁ τ]
    exact hagree τ
  -- the ends on the edge, listed by increasing height
  have hinj : InjOn (arcEndHeight η) {p | EndOn lam f x p e} := fun p hp q hq hpq => by
    by_contra hne'
    exact hne p q e hne' hp hq hpq
  obtain ⟨n, ends, hends, hrange, hmono⟩ :=
    exists_strictMono_enumeration (Set.toFinite {p | EndOn lam f x p e}) hinj
  obtain ⟨i₀, hi₀, rfl, rfl⟩ := exists_consecutive_of_strictMono hrange hmono ha hb hab
    fun c hc => hcons c hc
  have hmono₁ : StrictMono fun i => arcEndHeight η₁ (ends i) := fun i j hij => by
    show arcEndHeight η₁ (ends i) < arcEndHeight η₁ (ends j)
    rw [hval, hval]
    exact hmono hij
  -- the swap identity for the two families
  obtain ⟨E₂, side₂, hside₂, l, κ, hid⟩ := hswap hη₁ hη₁' e ends hends
    (fun p => hrange p) hmono₁ i₀ hi₀
    (fun i => by rw [hval', hval, hends.swap_apply])
    (fun i => ⟨1 / 3, by norm_num, fun τ hτ =>
      ⟨(endFlatHeight_eq_of_abs_le (arcEndHeight η) (ends i) hτ).trans (hval _).symm,
        (endFlatHeight_eq_of_abs_le (fun q => arcEndHeight η (Equiv.swap (ends i₀)
          (ends ⟨(i₀ : ℕ) + 1, hi₀⟩) q)) (ends i) hτ).trans (hval' _).symm⟩⟩)
    (fun p q e' he' hp hq => by
      have hpa : ∀ {p : Fin m × Bool}, EndOn lam f x p e' →
          Equiv.swap (ends i₀) (ends ⟨(i₀ : ℕ) + 1, hi₀⟩) p = p := fun {p} hp =>
        Equiv.swap_apply_of_ne_of_ne (fun h' => he' (huniq (h' ▸ hp) ha))
          (fun h' => he' (huniq (h' ▸ hp) hb))
      rw [hval, hval, hval', hval', hpa hp, hpa hq])
  set X : (Fin n → ℤˣ) → ChekhovFock R w lam.side := fun t =>
    (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _
      (arcSystemTangle hη₁' (restate σ ends t)))) : ChekhovFock R w lam.side) -
    (Tr' S o F E lam h (op (CoarseStatedSkein.mk o R _
      (arcSystemTangle hη₁' (restate σ ends t)))) : ChekhovFock R w lam.side) with hX
  have hzero : ∀ s : Fin n → ℤˣ, ∑ t : Fin n → ℤˣ, X t ⊗ₜ[R]
      fanValue (R := R) w side₂ PUnit.unit l κ
        ((List.finRange n).map (Equiv.swap i₀ ⟨(i₀ : ℕ) + 1, hi₀⟩)) t s = 0 := by
    intro s
    have h1 := hid Tr hTr σ s
    have h2 := hid Tr' hTr' σ s
    simp only [hagree₁] at h1
    rw [h2] at h1
    simp only [hX, TensorProduct.sub_tmul, Finset.sum_sub_distrib]
    rw [h1, sub_self]
  have hX0 := eq_zero_of_forall_sum_tmul_fanValue w side₂ PUnit.unit hside₂ l κ
    (Equiv.Perm.map_finRange_perm (Equiv.swap i₀ ⟨(i₀ : ℕ) + 1, hi₀⟩)) X hzero
    (fun i => σ (ends i).1 (ends i).2)
  simp only [hX] at hX0
  rw [restate_self σ hends] at hX0
  exact Subtype.ext (sub_eq_zero.1 hX0)

end IsQuantumTrace

end Skein
