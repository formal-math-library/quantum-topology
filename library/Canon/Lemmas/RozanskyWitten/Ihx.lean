/-
The IHX relation for the forms of diagrams.
-/
import Canon.Lemmas.RozanskyWitten.CovariantDerivative
import Canon.Lemmas.RozanskyWitten.Orderings

/-!
# IHX

For an edge between two different vertices, the three forms of the graphs in the relation IHX add
up, with their signs, to `∂̄` of the contraction in which the two vertices are replaced by one
carrying the covariant derivative of `Θ`.
-/

open scoped ContDiff Topology Manifold
open Manifold Set
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

namespace RozanskyWitten

variable {m q : ℕ} {H J : Type*} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]

/-- The contraction along all edges of tensors of rank three at the vertices. -/
def fullSum (π : Fin m → Fin m → ℂ) (e : J × Fin 2 ≃ H) (s : Fin (q + 2) × Fin 3 ≃ H)
    (t : Fin (q + 2) → CovariantTensor (Coord m) 3) : ℂ :=
  ∑ l : H → Fin m, (∏ j, π (l (e (j, 0))) (l (e (j, 1)))) *
    ∏ i, t i fun a => EuclideanSpace.single (l (s (i, a))) (1 : ℂ)

/-- The half-edges away from the edge `j₀`. -/
abbrev RestHalf (e : J × Fin 2 ≃ H) (j₀ : J) : Type _ :=
  { h : H // h ≠ e (j₀, 0) ∧ h ≠ e (j₀, 1) }

omit [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J] in
theorem rest_of_ne (e : J × Fin 2 ≃ H) (j₀ : J) {j : J} (hj : j ≠ j₀) (a : Fin 2) :
    e (j, a) ≠ e (j₀, 0) ∧ e (j, a) ≠ e (j₀, 1) :=
  ⟨fun h => hj (congrArg Prod.fst (e.injective h)), fun h => hj (congrArg Prod.fst (e.injective h))⟩

/-- The list of the remaining half-edges by edges. -/
def restEdge (e : J × Fin 2 ≃ H) (j₀ : J) (p : {j : J // j ≠ j₀} × Fin 2) : RestHalf e j₀ :=
  ⟨e (p.1.1, p.2), rest_of_ne e j₀ p.1.2 p.2⟩

omit [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J] in
theorem restEdge_bijective (e : J × Fin 2 ≃ H) (j₀ : J) : Function.Bijective (restEdge e j₀) := by
  constructor
  · rintro ⟨⟨j, hj⟩, a⟩ ⟨⟨j', hj'⟩, a'⟩ h
    have := e.injective (congrArg Subtype.val h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ this
    rfl
  · rintro ⟨h, h0, h1⟩
    obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective h
    refine ⟨(⟨j, fun hj => ?_⟩, a), rfl⟩
    subst hj
    fin_cases a
    · exact h0 rfl
    · exact h1 rfl

/-- The labellings of all half-edges, split at one edge. -/
def labelSplit (e : J × Fin 2 ≃ H) (j₀ : J) :
    (H → Fin m) ≃ (Fin m × Fin m) × (RestHalf e j₀ → Fin m) where
  toFun l := ((l (e (j₀, 0)), l (e (j₀, 1))), fun h => l h.1)
  invFun p h := if h0 : h = e (j₀, 0) then p.1.1 else if h1 : h = e (j₀, 1) then p.1.2
    else p.2 ⟨h, h0, h1⟩
  left_inv l := by
    funext h
    by_cases h0 : h = e (j₀, 0)
    · simp [h0]
    · by_cases h1 : h = e (j₀, 1)
      · simp [h1]
      · simp [h0, h1]
  right_inv p := by
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun h => ?_)
    · simp
    · simp [show e (j₀, 1) ≠ e (j₀, 0) from fun h => by simpa using e.injective h]
    · simp [h.2.1, h.2.2]

/-- The contraction of a function of four vectors at the legs `L` and tensors of rank three at
the remaining vertices. -/
def legSum (π : Fin m → Fin m → ℂ) (e : J × Fin 2 ≃ H) (j₀ : J) (L : Fin 4 → RestHalf e j₀)
    (rest : Fin q → Fin 3 → RestHalf e j₀) (F : (Fin 4 → Coord m) → ℂ)
    (t : Fin q → CovariantTensor (Coord m) 3) : ℂ :=
  ∑ l : RestHalf e j₀ → Fin m,
    (∏ j : {j : J // j ≠ j₀}, π (l (restEdge e j₀ (j, 0))) (l (restEdge e j₀ (j, 1)))) *
      (F (fun a => EuclideanSpace.single (l (L a)) (1 : ℂ)) *
        ∏ i, t i fun a => EuclideanSpace.single (l (rest i a)) (1 : ℂ))

theorem legSum_add (π : Fin m → Fin m → ℂ) (e : J × Fin 2 ≃ H) (j₀ : J)
    (L : Fin 4 → RestHalf e j₀) (rest : Fin q → Fin 3 → RestHalf e j₀)
    (F F' : (Fin 4 → Coord m) → ℂ) (t : Fin q → CovariantTensor (Coord m) 3) :
    legSum π e j₀ L rest (fun w => F w + F' w) t =
      legSum π e j₀ L rest F t + legSum π e j₀ L rest F' t := by
  simp only [legSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- A full contraction is the contraction of the glued tensors at the legs of the edge. -/
theorem fullSum_eq_legSum (π : Fin m → Fin m → ℂ) (e : J × Fin 2 ≃ H) (j₀ : J)
    (s : Fin (q + 2) × Fin 3 ≃ H) (h0 : e (j₀, 0) = s (0, 0)) (h1 : e (j₀, 1) = s (1, 0))
    (L : Fin 4 → RestHalf e j₀) (rest : Fin q → Fin 3 → RestHalf e j₀)
    (hL : ∀ a, (L a).1 = s (![(0, 1), (0, 2), (1, 1), (1, 2)] a))
    (hrest : ∀ i a, (rest i a).1 = s (i.succ.succ, a))
    (t : Fin (q + 2) → CovariantTensor (Coord m) 3) :
    fullSum π e s t =
      legSum π e j₀ L rest (glueTensor π (t 0) (t 1)) fun i => t i.succ.succ := by
  classical
  rw [fullSum, ← (labelSplit e j₀).symm.sum_comp, Fintype.sum_prod_type_right, legSum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [glueTensor, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  let f := (labelSplit (m := m) e j₀).symm ((p, r), l)
  have hf : ((f (e (j₀, 0)), f (e (j₀, 1))), fun h : RestHalf e j₀ => f h.1) = ((p, r), l) :=
    (labelSplit (m := m) e j₀).apply_symm_apply ((p, r), l)
  have hp : f (e (j₀, 0)) = p := congrArg (fun x => x.1.1) hf
  have hr : f (e (j₀, 1)) = r := congrArg (fun x => x.1.2) hf
  have hl : ∀ h : RestHalf e j₀, f h.1 = l h := fun h => congrFun (congrArg Prod.snd hf) h
  show (∏ j, π (f (e (j, 0))) (f (e (j, 1)))) *
      (∏ i, t i fun a => EuclideanSpace.single (f (s (i, a))) (1 : ℂ)) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), hp, hr,
    Finset.prod_subtype (p := fun j => j ≠ j₀) _ (fun j => by simp),
    Fin.prod_univ_succ (fun i => t i fun a => EuclideanSpace.single (f (s (i, a))) (1 : ℂ)),
    Fin.prod_univ_succ]
  have e0 : (fun a => EuclideanSpace.single (f (s ((0 : Fin (q + 2)), a))) (1 : ℂ)) =
      ![EuclideanSpace.single p (1 : ℂ), EuclideanSpace.single (l (L 0)) (1 : ℂ),
        EuclideanSpace.single (l (L 1)) (1 : ℂ)] := by
    funext a
    fin_cases a
    · simp [← h0, hp]
    · simp [← hl, hL]
    · simp [← hl, hL]
  have e1 : (fun a => EuclideanSpace.single (f (s ((1 : Fin (q + 2)), a))) (1 : ℂ)) =
      ![EuclideanSpace.single r (1 : ℂ), EuclideanSpace.single (l (L 2)) (1 : ℂ),
        EuclideanSpace.single (l (L 3)) (1 : ℂ)] := by
    funext a
    fin_cases a
    · simp [← h1, hr]
    · simp [← hl, hL]
    · simp [← hl, hL]
  have ej : ∀ (j : {j : J // j ≠ j₀}) (a : Fin 2), f (e (j.1, a)) = l (restEdge e j₀ (j, a)) :=
    fun j a => hl (restEdge e j₀ (j, a))
  have et : ∀ (i : Fin q) (a : Fin 3), f (s (i.succ.succ, a)) = l (rest i a) := fun i a => by
    rw [← hl, hrest]
  simp only [Fin.succ_zero_eq_one, e0, e1, ej, et]
  ring

theorem succ_succ_ne (i : Fin q) : i.succ.succ ≠ (0 : Fin (q + 2)) ∧ i.succ.succ ≠ 1 :=
  ⟨Fin.succ_ne_zero _, fun h => Fin.succ_ne_zero i
    (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))⟩

/-- The slots of the first two vertices away from their common edge. -/
def outerSlot (q : ℕ) : Fin 4 → Fin (q + 2) × Fin 3 := ![(0, 1), (0, 2), (1, 1), (1, 2)]

theorem outerSlot_snd_ne_zero (a : Fin 4) : (outerSlot q a).2 ≠ 0 := by
  fin_cases a <;> simp [outerSlot]

theorem outerSlot_val (a : Fin 4) :
    (outerSlot q a).1.1 * 2 + (outerSlot q a).2.1 = a.1 + 1 := by
  fin_cases a <;> simp [outerSlot]

theorem outerSlot_fst_lt_two (a : Fin 4) : (outerSlot q a).1.1 < 2 := by
  fin_cases a <;> simp [outerSlot]

section Slots

variable {e : J × Fin 2 ≃ H} {j₀ : J} {s : Fin (q + 2) × Fin 3 ≃ H}
  (h0 : e (j₀, 0) = s (0, 0)) (h1 : e (j₀, 1) = s (1, 0))

omit [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J] in
include h0 h1 in
theorem slot_ne_edge {p : Fin (q + 2) × Fin 3} (h : (p.1 ≠ 0 ∧ p.1 ≠ 1) ∨ p.2 ≠ 0) :
    s p ≠ e (j₀, 0) ∧ s p ≠ e (j₀, 1) := by
  rw [h0, h1]
  refine ⟨fun he => ?_, fun he => ?_⟩ <;>
    rcases h with h | h
  · exact h.1 (congrArg Prod.fst (s.injective he))
  · exact h (congrArg Prod.snd (s.injective he))
  · exact h.2 (congrArg Prod.fst (s.injective he))
  · exact h (congrArg Prod.snd (s.injective he))

/-- The half-edges at the first two vertices away from their common edge. -/
def outerHalf (a : Fin 4) : RestHalf e j₀ :=
  ⟨s (outerSlot q a), slot_ne_edge h0 h1 (Or.inr (outerSlot_snd_ne_zero a))⟩

/-- The half-edges at the other vertices. -/
def otherHalf (i : Fin q) (a : Fin 3) : RestHalf e j₀ :=
  ⟨s (i.succ.succ, a), slot_ne_edge h0 h1 (Or.inl (succ_succ_ne i))⟩

/-- The ranks of the tensors once two vertices are replaced by one. -/
def ihxRank (q : ℕ) : Fin (q + 1) → ℕ := Fin.cases 4 fun _ => 3

/-- The half-edges away from the common edge, by the vertices of the contracted list. -/
def mergedSlot : (i : Fin (q + 1)) → Fin (ihxRank q i) → RestHalf e j₀ :=
  Fin.cases (outerHalf h0 h1) (otherHalf h0 h1)

omit [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J] in
theorem mergedSlot_bijective :
    Function.Bijective fun p : Σ i, Fin (ihxRank q i) => mergedSlot h0 h1 p.1 p.2 := by
  constructor
  · rintro ⟨i, a⟩ ⟨i', a'⟩ h
    have hv := congrArg Subtype.val h
    revert a a'
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun i' => ?_) i'
    · intro (a : Fin 4) (a' : Fin 4) _ hv
      have hl := s.injective (hv : s (outerSlot q a) = s (outerSlot q a'))
      have he := outerSlot_val (q := q) a
      rw [hl, outerSlot_val] at he
      obtain rfl : a = a' := Fin.ext (by omega)
      rfl
    · intro (a : Fin 4) a' _ hv
      have hl := s.injective (hv : s (outerSlot q a) = s (i'.succ.succ, a'))
      have h2 := outerSlot_fst_lt_two (q := q) a
      rw [hl] at h2
      simp at h2
    · intro a (a' : Fin 4) _ hv
      have hl := s.injective (hv : s (i.succ.succ, a) = s (outerSlot q a'))
      have h2 := outerSlot_fst_lt_two (q := q) a'
      rw [← hl] at h2
      simp at h2
    · intro a a' _ hv
      have hl := s.injective (hv : s (i.succ.succ, a) = s (i'.succ.succ, a'))
      obtain rfl : i = i' := Fin.succ_injective _ (Fin.succ_injective _ (congrArg Prod.fst hl))
      obtain rfl : a = a' := congrArg Prod.snd hl
      rfl
  · rintro ⟨h, hh0, hh1⟩
    obtain ⟨⟨i, a⟩, rfl⟩ := s.surjective h
    revert hh0 hh1
    refine Fin.cases ?_ (fun i => ?_) i
    · intro hh0 _
      fin_cases a
      · exact absurd h0.symm hh0
      · exact ⟨⟨0, (0 : Fin 4)⟩, rfl⟩
      · exact ⟨⟨0, (1 : Fin 4)⟩, rfl⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · intro _ hh1
        fin_cases a
        · exact absurd h1.symm (by simpa [Fin.succ_zero_eq_one] using hh1)
        · exact ⟨⟨0, (2 : Fin 4)⟩, rfl⟩
        · exact ⟨⟨0, (3 : Fin 4)⟩, rfl⟩
      · intro _ _
        exact ⟨⟨i.succ, a⟩, rfl⟩

/-- A contraction along the merged list is a contraction at the outer half-edges. -/
theorem contraction_mergedSlot (π : Fin m → Fin m → ℂ)
    (ψ : (i : Fin (q + 1)) → CovariantTensor (Coord m) (ihxRank q i))
    (N : CovariantTensor (Coord m) 4) :
    contraction (ihxRank q) (Matrix.of π) (restEdge e j₀) (mergedSlot h0 h1)
        (Function.update ψ 0 N) =
      legSum π e j₀ (outerHalf h0 h1) (otherHalf h0 h1) N fun i => ψ i.succ := by
  rw [contraction_apply]
  unfold legSum
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.of_apply, Fin.prod_univ_succ]
  rfl

/-- The three full contractions of IHX as one contraction at the outer half-edges. -/
theorem fullSum_ihx_eq_legSum (π : Fin m → Fin m → ℂ)
    (t : Fin (q + 2) → CovariantTensor (Coord m) 3) :
    fullSum π e s t + fullSum π e (s.trans (Equiv.swap (s (0, 2)) (s (1, 1)))) t +
        fullSum π e (s.trans (Equiv.swap (s (0, 2)) (s (1, 2)))) t =
      legSum π e j₀ (outerHalf h0 h1) (otherHalf h0 h1)
        (fun b => glueTensor π (t 0) (t 1) b + glueTensor π (t 0) (t 1) ![b 0, b 2, b 1, b 3] +
          glueTensor π (t 0) (t 1) ![b 0, b 3, b 2, b 1])
        fun i => t i.succ.succ := by
  have hd : ∀ (i j : Fin (q + 2)) (a b : Fin 3), (i, a) ≠ (j, b) → s (i, a) ≠ s (j, b) :=
    fun i j a b h h' => h (s.injective h')
  have hsw : ∀ b : Fin 3, b ≠ 0 → ∀ p : Fin (q + 2) × Fin 3,
      (p.1 ≠ 0 ∧ p.1 ≠ 1) ∨ p.2 = 0 →
      Equiv.swap (s (0, 2)) (s (1, b)) (s p) = s p := fun b hb p hp => by
    refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) fun h => ?_ <;>
      have h' := s.injective h <;> rcases hp with hp | hp
    · exact hp.1 (congrArg Prod.fst h')
    · exact (by decide : (2 : Fin 3) ≠ 0) ((congrArg Prod.snd h').symm.trans hp)
    · exact hp.2 (congrArg Prod.fst h')
    · exact hb ((congrArg Prod.snd h').symm.trans hp)
  have hfull : ∀ (b : Fin 3), b ≠ 0 → ∀ P : Fin 4 → Fin 4,
      (∀ a, Equiv.swap (s (0, 2)) (s (1, b)) (s (outerSlot q a)) = s (outerSlot q (P a))) →
      fullSum π e (s.trans (Equiv.swap (s (0, 2)) (s (1, b)))) t =
        legSum π e j₀ (fun a => outerHalf h0 h1 (P a)) (otherHalf h0 h1)
          (glueTensor π (t 0) (t 1)) fun i => t i.succ.succ := fun b hb P hP =>
    fullSum_eq_legSum π e j₀ (s.trans (Equiv.swap (s (0, 2)) (s (1, b))))
      (by rw [Equiv.trans_apply, hsw b hb (0, 0) (Or.inr rfl), h0])
      (by rw [Equiv.trans_apply, hsw b hb (1, 0) (Or.inr rfl), h1])
      (fun a => outerHalf h0 h1 (P a)) (otherHalf h0 h1) (fun a => (hP a).symm)
      (fun i a => (hsw b hb (i.succ.succ, a) (Or.inl (succ_succ_ne i))).symm) t
  have hP1 : ∀ a, Equiv.swap (s (0, 2)) (s (1, 1)) (s (outerSlot q a)) =
      s (outerSlot q (![0, 2, 1, 3] a)) := fun a => by
    fin_cases a
    · exact Equiv.swap_apply_of_ne_of_ne (hd 0 0 1 2 (by simp)) (hd 0 1 1 1 (by simp))
    · exact Equiv.swap_apply_left _ _
    · exact Equiv.swap_apply_right _ _
    · exact Equiv.swap_apply_of_ne_of_ne (hd 1 0 2 2 (by simp)) (hd 1 1 2 1 (by simp))
  have hP2 : ∀ a, Equiv.swap (s (0, 2)) (s (1, 2)) (s (outerSlot q a)) =
      s (outerSlot q (![0, 3, 2, 1] a)) := fun a => by
    fin_cases a
    · exact Equiv.swap_apply_of_ne_of_ne (hd 0 0 1 2 (by simp)) (hd 0 1 1 2 (by simp))
    · exact Equiv.swap_apply_left _ _
    · exact Equiv.swap_apply_of_ne_of_ne (hd 1 0 1 2 (by simp)) (hd 1 1 1 2 (by simp))
    · exact Equiv.swap_apply_right _ _
  rw [fullSum_eq_legSum π e j₀ s h0 h1 (outerHalf h0 h1) (otherHalf h0 h1) (fun a => rfl)
      (fun i a => rfl), hfull 1 (by decide) ![0, 2, 1, 3] hP1,
    hfull 2 (by decide) ![0, 3, 2, 1] hP2, legSum_add, legSum_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_ <;>
  · refine Finset.sum_congr rfl fun l _ => ?_
    congr 3
    funext a
    fin_cases a <;> rfl

end Slots

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}
  {Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m}

/-- IHX for lists of the half-edges in which the edge `j₀` joins the first slots of the first two
vertices. -/
theorem fullSum_ihx_exact (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) (hsym : IsSymmetricSlot (slotOfForm (thetaForm σ Γ)))
    (e : J × Fin 2 ≃ H) (j₀ : J) (s : Fin (q + 2) × Fin 3 ≃ H) (h0 : e (j₀, 0) = s (0, 0))
    (h1 : e (j₀, 1) = s (1, 0)) :
    ∃ G ∈ antilinearForms (Coord m) X (q + 1), ∀ (x : X) (v : Fin (q + 2) → Coord m),
      formValue (dolbeault G) x v = ∑ g : Equiv.Perm (Fin (q + 2)), Equiv.Perm.sign g •
        (fullSum (bivectorInChart σ x (extChartAt 𝓘(ℂ, Coord m) x x)) e s
            (fun i => slotOfForm (thetaForm σ Γ) x (v (g i))) +
          fullSum (bivectorInChart σ x (extChartAt 𝓘(ℂ, Coord m) x x)) e
            (s.trans (Equiv.swap (s (0, 2)) (s (1, 1))))
            (fun i => slotOfForm (thetaForm σ Γ) x (v (g i))) +
          fullSum (bivectorInChart σ x (extChartAt 𝓘(ℂ, Coord m) x x)) e
            (s.trans (Equiv.swap (s (0, 2)) (s (1, 2))))
            (fun i => slotOfForm (thetaForm σ Γ) x (v (g i)))) := by
  classical
  let φ : X → Coord m →L[ℝ] CovariantTensor (Coord m) 3 := slotOfForm (thetaForm σ Γ)
  let N : X → Coord m →L[ℝ] CovariantTensor (Coord m) 4 := fun x =>
    nablaInChart σ Γ hσ hΓ x (extChartAt 𝓘(ℂ, Coord m) x x)
  have hφ : φ = fun x => thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x) :=
    slotOfForm_thetaForm Γ
  let s' := mergedSlot h0 h1
  have hs' := mergedSlot_bijective h0 h1
  let Φ : (i : Fin (q + 1)) → X → Coord m →L[ℝ] CovariantTensor (Coord m) (ihxRank q i) :=
    Fin.cases N fun _ => φ
  have hclosed : IsClosedSlot φ := hφ ▸ isClosedSlot_theta hσ hΓ
  have hNread : ∀ {a : X} {z : Coord m}, z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target →
      slotFormInChart a N z = nablaInChart σ Γ hσ hΓ a z := fun hz =>
    slotFormInChart_of_family (fun _ _ _ h u v => nablaInChart_eq_chartChange hσ hΓ h u v) hz
  have hsmooth : ∀ (i : Fin (q + 1)) (a : X),
      ContDiffOn ℝ ∞ (slotFormInChart a (Φ i)) (extChartAt 𝓘(ℂ, Coord m) a).target :=
    Fin.cases (fun a => (contDiffOn_nablaInChart hσ hΓ a).congr fun z hz => hNread hz)
      fun _ a => hclosed.smooth a
  have hlin : ∀ (i : Fin (q + 1)) (a : X), ∀ z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target, ∀ u,
      slotFormInChart a (Φ i) z (I • u) = -(I • slotFormInChart a (Φ i) z u) :=
    Fin.cases (fun a z hz u => by
        show slotFormInChart a N z (I • u) = -(I • slotFormInChart a N z u)
        rw [hNread hz, nablaInChart_I_smul hσ hΓ hz])
      fun _ a z _ u => hclosed.map_I_inChart a z u
  let G := contractField σ (ihxRank q) (restEdge e j₀) s' Φ
  have hG : G ∈ antilinearForms (Coord m) X (q + 1) :=
    ⟨fun a => ContDiffOn.congr
        (contDiffOn_contractForm (contDiffOn_bivectorInChart hσ a) fun i => hsmooth i a)
        fun _ hz => formInChartB_contractField hσ (restEdge_bijective e j₀) hs' Φ hz,
      fun x => isAntilinearForm_contractForm fun i u => by
        have h := hlin i x _ (mem_extChartAt_target x) u
        rwa [slotFormInChart_center] at h⟩
  refine ⟨G, hG, fun x v => ?_⟩
  let z := extChartAt 𝓘(ℂ, Coord m) x x
  let π := bivectorInChart σ x z
  have hzt : z ∈ (extChartAt 𝓘(ℂ, Coord m) x).target := mem_extChartAt_target x
  have hdG : formValue (dolbeault G) x = antilinearPart (_root_.extDeriv
      (fun y => contractForm (ihxRank q) (bivectorInChart σ x y) (restEdge e j₀) s'
        fun i => slotFormInChart x (Φ i) y) z) :=
    dolbeault_apply_eq hG x fun y hy =>
      formInChartB_contractField hσ (restEdge_bijective e j₀) hs' Φ hy
  rw [hdG, antilinearPart_extDeriv_contractForm (isOpen_extChartAt_target x) hzt
    (contDiffOn_bivectorInChart hσ x)
    ((contDiffAt_bivectorInChart hσ hzt).differentiableAt (by simp)) (fun i => hsmooth i x)
    (fun i y hy u => hlin i x y hy u), Fin.sum_univ_succ]
  have hzero : ∀ i : Fin q, ∑ g : Equiv.Perm (Fin (q + 2)), Equiv.Perm.sign g •
      contraction (ihxRank q) (Matrix.of π) (restEdge e j₀) s'
        (Function.update (fun l => slotFormInChart x (Φ l) z (v (g l.succ))) i.succ
          (dbarAt (slotFormInChart x (Φ i.succ)) z (v (g 0)) (v (g i.succ.succ)))) = 0 := fun i => by
    refine sum_sign_eq_zero_of_swap (fun w => contraction (ihxRank q) (Matrix.of π) (restEdge e j₀)
      s' (Function.update (fun l => slotFormInChart x (Φ l) z (w l.succ)) i.succ
        (dbarAt (slotFormInChart x (Φ i.succ)) z (w 0) (w i.succ.succ)))) v
      (Fin.succ_ne_zero i.succ).symm fun w => ?_
    congr 1
    funext l
    rcases eq_or_ne l i.succ with rfl | hl
    · simp only [Function.update_self, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      exact hclosed.symm x (w i.succ.succ) (w 0)
    · simp [hl, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero l)
        (fun h => hl (Fin.succ_injective _ h))]
  rw [Finset.sum_eq_zero fun i _ => hzero i, add_zero]
  let T : (Fin (q + 2) → Coord m) → Fin q → CovariantTensor (Coord m) 3 := fun w i =>
    φ x (w i.succ.succ)
  let L : Fin 4 → RestHalf e j₀ := outerHalf h0 h1
  let rest : Fin q → Fin 3 → RestHalf e j₀ := otherHalf h0 h1
  have hdz : dbarAt (slotFormInChart x N) z = dbarAt (nablaInChart σ Γ hσ hΓ x) z :=
    Filter.EventuallyEq.dbarAt_eq (Filter.eventually_of_mem
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, Coord m)) x).mem_nhds hzt) fun y hy => hNread hy)
  have hA : ∀ g : Equiv.Perm (Fin (q + 2)),
      contraction (ihxRank q) (Matrix.of π) (restEdge e j₀) s'
        (Function.update (fun l => slotFormInChart x (Φ l) z (v (g l.succ))) 0
          (dbarAt (slotFormInChart x (Φ 0)) z (v (g 0)) (v (g (Fin.succ 0))))) =
        legSum π e j₀ L rest
          (fun w => dbarAt (nablaInChart σ Γ hσ hΓ x) z (v (g 0)) (v (g 1)) w) (T (v ∘ g)) := by
    intro g
    refine (contraction_mergedSlot h0 h1 π (fun l => slotFormInChart x (Φ l) z (v (g l.succ)))
      (dbarAt (slotFormInChart x N) z (v (g 0)) (v (g (Fin.succ 0))))).trans ?_
    rw [hdz, Fin.succ_zero_eq_one]
    congr 1
    funext i
    show slotFormInChart x φ z _ = φ x _
    rw [slotFormInChart_center]
    rfl
  have hsymz : ∀ (u : Coord m) (p : Equiv.Perm (Fin 3)) (w : Fin 3 → Coord m),
      thetaInChart σ Γ x z u (w ∘ p) = thetaInChart σ Γ x z u w := fun u p w => by
    have h := hsym x u p w
    rw [slotOfForm_thetaForm] at h
    exact h
  obtain ⟨S, hS, hdN⟩ := exists_symm_dbarAt_nablaInChart hσ hΓ hzt hsymz
  let K : (Fin (q + 2) → Coord m) → (Fin 4 → Coord m) → ℂ := fun w b =>
    glueTensor π (φ x (w 0)) (φ x (w 1)) b +
      glueTensor π (φ x (w 0)) (φ x (w 1)) ![b 0, b 2, b 1, b 3] +
      glueTensor π (φ x (w 0)) (φ x (w 1)) ![b 0, b 3, b 2, b 1]
  have hK : ∀ w b, dbarAt (nablaInChart σ Γ hσ hΓ x) z (w 0) (w 1) b =
      S (w 0) (w 1) b + K w b := fun w b => by
    rw [hdN]
    simp only [K, hφ]
    rfl
  refine (Finset.sum_congr rfl fun g _ => congrArg (Equiv.Perm.sign g • ·) (hA g)).trans ?_
  refine (sum_sign_congr_of_swap (i := (0 : Fin (q + 2))) (j := 1)
    (fun w => legSum π e j₀ L rest
      (fun b => dbarAt (nablaInChart σ Γ hσ hΓ x) z (w 0) (w 1) b) (T w))
    (fun w => legSum π e j₀ L rest (K w) (T w)) v (by simp) fun w => ?_).trans ?_
  rotate_left
  · refine Finset.sum_congr rfl fun g _ => ?_
    exact congrArg (Equiv.Perm.sign g • ·)
      (fullSum_ihx_eq_legSum h0 h1 π fun i => φ x (v (g i))).symm
  · have hT : T (w ∘ Equiv.swap (0 : Fin (q + 2)) 1) = T w := by
      funext i
      simp only [T, Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) fun h => Fin.succ_ne_zero i
        (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))]
    simp only [hT, hK, legSum_add, add_sub_cancel_right]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    congr 1
    funext b
    exact hS _ _ b

theorem orderSign_trans_swap {k : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (e : Fin (3 * k) × Fin 2 ≃ H) (s : Fin (2 * k) × Fin 3 ≃ H) {a b : H} (hab : a ≠ b) :
    orderSign e (s.trans (Equiv.swap a b)) = -orderSign e s := by
  have h : s.trans (Equiv.swap a b) = (Equiv.swap (s.symm a) (s.symm b)).trans s :=
    Equiv.ext fun y => by
      have := s.injective.swap_apply (s.symm a) (s.symm b) y
      simpa using this
  rw [h, orderSign_vertex, Equiv.Perm.sign_swap (s.symm.injective.ne hab), neg_one_mul]

/-- IHX for a list of the half-edges in which an edge joins the first slots of the first two
vertices. -/
theorem orderedField_ihx_exact (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) (hsym : IsSymmetricSlot (slotOfForm (thetaForm σ Γ))) {k : ℕ}
    {H : Type*} [Fintype H] [DecidableEq H]
    (e : Fin (3 * (k + 1)) × Fin 2 ≃ H) (j₀ : Fin (3 * (k + 1)))
    (s : Fin (2 * (k + 1)) × Fin 3 ≃ H)
    (h0 : e (j₀, 0) = s (0, 0)) (h1 : e (j₀, 1) = s (1, 0)) :
    orderedField σ (slotOfForm (thetaForm σ Γ)) e s -
        orderedField σ (slotOfForm (thetaForm σ Γ)) e
          (s.trans (Equiv.swap (s (0, 2)) (s (1, 1)))) -
        orderedField σ (slotOfForm (thetaForm σ Γ)) e
          (s.trans (Equiv.swap (s (0, 2)) (s (1, 2)))) ∈
      dolbeaultExactForms (Coord m) X (2 * (k + 1)) := by
  have hne : ∀ a : Fin 3, s (0, 2) ≠ s (1, a) := fun a h => by
    simpa [Fin.ext_iff] using congrArg Prod.fst (s.injective h)
  obtain ⟨G, hG, hdG⟩ := fullSum_ihx_exact (q := 2 * k) hσ hΓ hsym e j₀ s h0 h1
  refine ⟨((orderSign e s : ℤ) : ℂ) • ⟨G, hG⟩, ?_⟩
  rw [map_smul]
  refine form_ext fun x u => ?_
  rw [formValue_smul]
  refine (congrArg (((orderSign e s : ℤ) : ℂ) * ·) (hdG x u)).trans ?_
  show _ = formValue (orderedField σ (slotOfForm (thetaForm σ Γ)) e s) x u -
    formValue (orderedField σ (slotOfForm (thetaForm σ Γ)) e
      (s.trans (Equiv.swap (s (0, 2)) (s (1, 1))))) x u -
    formValue (orderedField σ (slotOfForm (thetaForm σ Γ)) e
      (s.trans (Equiv.swap (s (0, 2)) (s (1, 2))))) x u
  simp only [orderedField_apply, orderSign_trans_swap e s (hne _), fullSum, smul_add,
    Finset.sum_add_distrib, mul_add, Units.val_neg, Int.cast_neg, neg_mul, sub_neg_eq_add]
  rfl

/-- The forms of the three graphs in IHX differ by an exact form. -/
theorem orderedField_ihx (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) (hsym : IsSymmetricSlot (slotOfForm (thetaForm σ Γ))) {k : ℕ}
    (D : Jacobi.Diagram (Fin (2 * k)) Empty) {v w : Fin (2 * k)} (hvw : v ≠ w)
    (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (c : Choices D)
    (c' : Choices (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))))
    (c'' : Choices (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))))) :
    orderedField σ (slotOfForm (thetaForm σ Γ)) c.edge c.vertexSlot -
        orderedField σ (slotOfForm (thetaForm σ Γ)) c'.edge c'.vertexSlot -
        orderedField σ (slotOfForm (thetaForm σ Γ)) c''.edge c''.vertexSlot ∈
      dolbeaultExactForms (Coord m) X (2 * k) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.isLt; omega⟩
  let φ := slotOfForm (thetaForm σ Γ)
  let ρ₁ : Equiv.Perm (Fin (2 * (k + 1))) := Equiv.swap 0 v
  let ρ : Equiv.Perm (Fin (2 * (k + 1))) := ρ₁ * Equiv.swap 1 (ρ₁ w)
  have hρ0 : ρ 0 = v := by
    have hne : ρ₁ w ≠ 0 := fun e => hvw (ρ₁.injective (by simp [ρ₁] at e ⊢; exact e.symm))
    show ρ₁ (Equiv.swap 1 (ρ₁ w) 0) = v
    rw [Equiv.swap_apply_of_ne_of_ne (fun e => by simp at e) hne.symm]
    simp [ρ₁]
  have hρ1 : ρ 1 = w := by
    show ρ₁ (Equiv.swap 1 (ρ₁ w) 1) = w
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_self _ _ w
  obtain ⟨c₁⟩ := nonempty_choices D
  let p := c₁.edge.symm (v, 0)
  let f : Fin (3 * (k + 1)) → Equiv.Perm (Fin 2) := fun j =>
    if j = p.1 then Equiv.swap 0 p.2 else 1
  let c₀ : Choices D :=
    { vertex := ρ
      start := fun _ => 0
      edge := (edgeReorder 1 f).trans c₁.edge
      pair_edge := fun j => by
        rw [Equiv.trans_apply, Equiv.trans_apply, edgeReorder_apply, edgeReorder_apply, pair_inl]
        have hf : f j = 1 ∨ f j = Equiv.swap 0 1 := by
          generalize f j = g
          revert g
          decide
        rcases hf with hf | hf <;> rw [hf]
        · exact congrArg Sum.inl (edge_zero_pair c₁ j)
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact congrArg Sum.inl (edge_one_pair c₁ j) }
  have hs : ∀ i a, c₀.vertexSlot (i, a) = (ρ i, a) := fun i a => by
    show (ρ i, a + 0) = _
    rw [add_zero]
  have he0 : c₀.edge (p.1, 0) = (v, 0) := by
    show c₁.edge (p.1, f p.1 0) = _
    simp only [f, if_true, Equiv.swap_apply_left, Prod.mk.eta]
    exact c₁.edge.apply_symm_apply _
  have he1 : c₀.edge (p.1, 1) = (w, 0) := by
    rw [← edge_zero_pair c₀, he0]
    exact Sum.inl_injective (β := Empty) (by rw [← pair_inl]; exact h)
  rw [orderedField_eq_of_iso φ hsym (isIsomorphicTo_refl D) c₀ c,
    orderedField_eq_of_iso φ hsym (isIsomorphicTo_refl _) (swapChoices c₀ (v, 2) (w, 1)) c',
    orderedField_eq_of_iso φ hsym (isIsomorphicTo_refl _) (swapChoices c₀ (v, 2) (w, 2)) c'',
    orderedField_swapChoices, orderedField_swapChoices]
  have e2 : c₀.vertexSlot (0, 2) = (v, 2) := by rw [hs, hρ0]
  have e11 : c₀.vertexSlot (1, 1) = (w, 1) := by rw [hs, hρ1]
  have e12 : c₀.vertexSlot (1, 2) = (w, 2) := by rw [hs, hρ1]
  rw [← e2, ← e11, ← e12]
  exact orderedField_ihx_exact hσ hΓ hsym c₀.edge p.1 c₀.vertexSlot
    (by rw [he0, hs, hρ0]) (by rw [he1, hs, hρ1])

end RozanskyWitten

end
