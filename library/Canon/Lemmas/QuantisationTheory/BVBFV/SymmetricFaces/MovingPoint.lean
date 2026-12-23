/-
Products of symmetric edge forms in which one point of a collapse moves alone.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.EdgeSymmetry

/-!
# A moving point of a collapse

For a symmetric edge form either orientation of an edge gives the same form, up to sign and up to
a form of the base point.  A product of such forms vanishes on the frame of relative positions if
a single point may move along the only edge at it; so, with two edges at a point, only the edges'
own forms count, not those of the base point.

## Main results

* `QuantisationTheory.BVBFV.wedgeValue_eq_zero_of_moving`: **vanishing by moving a point.**
* `QuantisationTheory.BVBFV.wedgeValue_pair_reduce`: **two edges at a point.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n j q m m' : ℕ}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ}
  {δ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin m]→L[ℝ] ℝ}
  {ε : ℝ} {u : ConfigurationVector n j 1}

/-- The two orientations of an edge sum to the form of the base point. -/
theorem edgeTerm_add_swap (hα : IsSymmetricEdgeForm α δ)
    (hu : Injective (interiorRelative ε u)) {a b : Fin (j + 2)} (hab : a ≠ b) :
    edgeTerm α ε u (a, b) + edgeTerm α ε u (b, a) = baseForm δ := by
  ext z
  have h := DFunLike.congr_fun (hα.symmetric _ (sub_ne_zero.2 (hu.ne hab.symm)))
    (fun i => interiorEdgeDeriv a b (z i))
  simp only [ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, neg_sub] at h
  refine Eq.trans ?_ (h.trans (congrArg δ (funext fun i => rfl)))
  refine congrArg (α (interiorRelative ε u b - interiorRelative ε u a)
      (fun i => interiorEdgeDeriv a b (z i)) + ·)
    (congrArg (α _) (funext fun i => Prod.ext rfl ?_))
  exact (neg_sub _ _).symm

/-- An edge at `v₀` as its form towards `v₀` and the form of the base point. -/
theorem exists_edge_towards {e : Fin (j + 2) × Fin (j + 2)} (he : e.1 ≠ e.2) {v₀ : Fin (j + 2)}
    (hv : e.1 = v₀ ∨ e.2 = v₀) :
    ∃ a, a ≠ v₀ ∧ ∃ s t : ℝ, s * s = 1 ∧ ∀ {m : ℕ} {α δ},
      IsSymmetricEdgeForm (n := n) (m := m) α δ →
      ∀ {ε : ℝ} {u : ConfigurationVector n j 1}, Injective (interiorRelative ε u) →
        edgeTerm α ε u e = s • edgeTerm α ε u (a, v₀) + t • baseForm δ := by
  obtain ⟨p, p'⟩ := e
  rcases hv with rfl | rfl
  · refine ⟨p', he.symm, -1, 1, by norm_num, fun {m α δ} hα {ε u} hu => ?_⟩
    rw [eq_sub_of_add_eq (edgeTerm_add_swap hα hu he), neg_one_smul, one_smul,
      sub_eq_neg_add]
  · refine ⟨p, he, 1, 0, one_mul 1, fun {m α δ} _ {ε u} _ => ?_⟩
    rw [one_smul, zero_smul, add_zero]

/-- **Vanishing by moving a point.**  A product of forms of the base point and of edges vanishes
on the frame if the point `v₀` may move by `x` keeping the directions of all the edges. -/
theorem wedgeValue_eq_zero_of_moving (hε : ε ≠ 0) (hj : 1 ≤ j)
    (hu : Injective (interiorRelative ε u)) (v₀ : Fin (j + 2)) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ≠ 0) {l : List (HomForm (InteriorSpace n j))}
    (hl : ∀ a ∈ l, (∃ (m : ℕ) (δ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin m]→L[ℝ] ℝ),
        a = ⟨m, baseForm δ⟩) ∨
      ∃ (m : ℕ) (β : EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ),
        (∀ w, w ≠ 0 → ∀ (v : Fin m → EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1))) (i : Fin m) (c : ℝ), v i = (0, c • w) → β w v = 0) ∧
        ∃ e : Fin (j + 2) × Fin (j + 2), a = ⟨m, edgeTerm β ε u e⟩ ∧ e.1 ≠ e.2 ∧ ∃ c : ℝ,
          (if e.2 = v₀ then x else 0) - (if e.1 = v₀ then x else 0) =
            c • (interiorRelative ε u e.2 - interiorRelative ε u e.1))
    (z : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue l (Fin.append (fun i => ((z i, 0) : InteriorSpace n j))
      fun i => (0, interiorFrame n j i)) = 0 := by
  classical
  obtain ⟨hr0, hr1⟩ := interiorRelative_zero_one ε u
  set r := interiorRelative ε u with hr
  let d : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1)) := fun w => if w = v₀ then x else 0
  set s : ℝ := (d 1 0 - d 0 0) / ε with hs
  obtain ⟨ξ, hξ⟩ := interiorRelativeDeriv_surjective (fun w => d w - d 0 - s • r w)
    (by simp [hr0]) (by
      simp only [PiLp.sub_apply, PiLp.smul_apply, hr1, smul_eq_mul, hs]
      field_simp
      ring)
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    have hall : ∀ w, d w = d 0 + s • r w := fun w => by
      have h : (0 : EuclideanSpace ℝ (Fin (n + 1))) = d w - d 0 - s • r w := by simpa using hξ w
      rw [eq_comm, sub_sub, sub_eq_zero] at h
      exact h
    obtain ⟨p, p', hp, hp', hpp⟩ : ∃ p p' : Fin (j + 2),
        p ∈ ({v₀}ᶜ : Finset (Fin (j + 2))) ∧ p' ∈ ({v₀}ᶜ : Finset (Fin (j + 2))) ∧ p ≠ p' :=
      Finset.one_lt_card_iff.1 (by rw [Finset.card_compl, Fintype.card_fin]; simp; omega)
    simp only [Finset.mem_compl, Finset.mem_singleton] at hp hp'
    have hd : ∀ w, w ≠ v₀ → d w = 0 := fun w hw => if_neg hw
    have hs0 : s = 0 := by
      have h : s • (r p - r p') = 0 := by
        have h := (hall p).symm.trans ((hd p hp).trans ((hd p' hp').symm.trans (hall p')))
        rw [smul_sub, add_left_cancel h, sub_self]
      exact (smul_eq_zero.1 h).resolve_right (sub_ne_zero.2 (hu.ne hpp))
    have h0 := hall v₀
    have hp0 := hall p
    rw [hd p hp, hs0, zero_smul, add_zero] at hp0
    rw [hs0, zero_smul, add_zero, ← hp0] at h0
    exact hx (by simpa [d] using h0)
  have key := wedgeValue_append_eq_zero_of_kernel (coordinateBasis n j 1)
    (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin (n + 1))) (ConfigurationVector n j 1)) hξ0 l ?_
    fun i => (z i, 0)
  · rw [coordinateBasis_eq_interiorFrame] at key
    exact key
  intro a ha w i hw
  rcases hl a ha with ⟨p, δ, rfl⟩ | ⟨p, β, hβ, e, rfl, he, c, hc⟩
  · exact δ.map_coord_zero i (congrArg Prod.fst hw)
  refine hβ _ (sub_ne_zero.2 (hu.ne he.symm)) _ i (c - s) ?_
  show interiorEdgeDeriv e.1 e.2 (w i) = _
  rw [hw]
  refine Prod.ext rfl ?_
  show interiorRelativeDeriv e.2 ξ - interiorRelativeDeriv e.1 ξ = (c - s) • _
  rw [hξ, hξ, sub_smul, ← hc, smul_sub]
  abel

/-- **A point with two edges, towards it**: only the product of their forms counts. -/
theorem wedgeValue_pair_reduce (hα : IsSymmetricEdgeForm α δ)
    {μ : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m']→L[ℝ] ℝ}
    {δ' : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin m']→L[ℝ] ℝ} (hμ : IsSymmetricEdgeForm μ δ')
    (hε : ε ≠ 0) (hj : 1 ≤ j)
    (hu : Injective (interiorRelative ε u)) {v₀ a c : Fin (j + 2)} (ha : a ≠ v₀) (hc : c ≠ v₀)
    {L : List (HomForm (InteriorSpace n j))}
    (hL : ∀ b ∈ L, ∃ (p : ℕ) (β : EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin p]→L[ℝ] ℝ),
      (∀ w, w ≠ 0 → ∀ (v : Fin p → EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) (i : Fin p) (c : ℝ), v i = (0, c • w) → β w v = 0) ∧
      ∃ e : Fin (j + 2) × Fin (j + 2),
        b = ⟨p, edgeTerm β ε u e⟩ ∧ e.1 ≠ e.2 ∧ e.1 ≠ v₀ ∧ e.2 ≠ v₀)
    (s t s' t' : ℝ) (z : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue (⟨m, s • edgeTerm α ε u (a, v₀) + t • baseForm δ⟩ ::
        ⟨m', s' • edgeTerm μ ε u (c, v₀) + t' • baseForm δ'⟩ :: L)
        (Fin.append (fun i => ((z i, 0) : InteriorSpace n j))
          fun i => (0, interiorFrame n j i)) =
      s * s' * wedgeValue (⟨m, edgeTerm α ε u (a, v₀)⟩ :: ⟨m', edgeTerm μ ε u (c, v₀)⟩ :: L)
        (Fin.append (fun i => ((z i, 0) : InteriorSpace n j))
          fun i => (0, interiorFrame n j i)) := by
  set fr := Fin.append (fun i => ((z i, 0) : InteriorSpace n j))
    fun i => (0, interiorFrame n j i) with hfr
  -- the products with the forms of the base point
  have hmove : ∀ p : Fin (j + 2), p ≠ v₀ → ∀ l : List (HomForm (InteriorSpace n j)),
      (∀ b ∈ l, b = ⟨m, baseForm δ⟩ ∨ b = ⟨m', baseForm δ'⟩ ∨
        b = ⟨m, edgeTerm α ε u (p, v₀)⟩ ∧ p = a ∨ b = ⟨m', edgeTerm μ ε u (p, v₀)⟩ ∧ p = c ∨
        b ∈ L) →
      wedgeValue l fr = 0 := by
    intro p hp l hl
    refine wedgeValue_eq_zero_of_moving hε hj hu v₀ (sub_ne_zero.2 (hu.ne hp.symm))
      (fun b hb => ?_) z
    rcases hl b hb with h | h | ⟨h, -⟩ | ⟨h, -⟩ | h
    · exact Or.inl ⟨m, δ, h⟩
    · exact Or.inl ⟨m', δ', h⟩
    · exact Or.inr ⟨m, α, hα.radial, (p, v₀), h, hp, 1, by simp [hp]⟩
    · exact Or.inr ⟨m', μ, hμ.radial, (p, v₀), h, hp, 1, by simp [hp]⟩
    · obtain ⟨k, β, hβ, e, he, hne, h1, h2⟩ := hL b h
      exact Or.inr ⟨k, β, hβ, e, he, hne, 0, by simp [h1, h2]⟩
  have h1 : ∀ (x : InteriorSpace n j [⋀^Fin m]→L[ℝ] ℝ) (y : InteriorSpace n j [⋀^Fin m']→L[ℝ] ℝ),
      wedgeValue (⟨m, s • x + t • baseForm δ⟩ :: ⟨m', y⟩ :: L) fr =
        s * wedgeValue (⟨m, x⟩ :: ⟨m', y⟩ :: L) fr +
          t * wedgeValue (⟨m, baseForm δ⟩ :: ⟨m', y⟩ :: L) fr := fun x y =>
    (wedgeValue_add [] _ (s • x) (t • baseForm δ) fr).trans
      (congrArg₂ (· + ·) (wedgeValue_smul [] _ s x fr) (wedgeValue_smul [] _ t (baseForm δ) fr))
  have h2 : ∀ (x : InteriorSpace n j [⋀^Fin m]→L[ℝ] ℝ) (y : InteriorSpace n j [⋀^Fin m']→L[ℝ] ℝ),
      wedgeValue (⟨m, x⟩ :: ⟨m', s' • y + t' • baseForm δ'⟩ :: L) fr =
        s' * wedgeValue (⟨m, x⟩ :: ⟨m', y⟩ :: L) fr +
          t' * wedgeValue (⟨m, x⟩ :: ⟨m', baseForm δ'⟩ :: L) fr := fun x y =>
    (wedgeValue_add [⟨m, x⟩] _ (s' • y) (t' • baseForm δ') fr).trans
      (congrArg₂ (· + ·) (wedgeValue_smul [⟨m, x⟩] _ s' y fr)
        (wedgeValue_smul [⟨m, x⟩] _ t' (baseForm δ') fr))
  rw [h1, h2, h2, hmove a ha (⟨m, edgeTerm α ε u (a, v₀)⟩ :: ⟨m', baseForm δ'⟩ :: L),
    hmove c hc (⟨m, baseForm δ⟩ :: ⟨m', edgeTerm μ ε u (c, v₀)⟩ :: L),
    hmove a ha (⟨m, baseForm δ⟩ :: ⟨m', baseForm δ'⟩ :: L)]
  · ring
  all_goals
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr hb)))

end QuantisationTheory.BVBFV
