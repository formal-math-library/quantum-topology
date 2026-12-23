/-
The numbers of the cells of solutions of the matching equations.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellStructure
import Mathlib.Data.ZMod.Basic

/-!
# Additivity of the numbers of cells

The numbers of arcs and points are linear in the coordinates.  For a solution of the matching
equations the number of arcs, counted from both sides, is even, and so is the number of points,
counted from both ends, when no edge is glued to itself reversed.  Hence every solution has an
Euler characteristic, and it is additive.

## Main results

* `TetrahedralGluing.coordinateWeight_add`: the weight is additive.
* `TetrahedralGluing.exists_hasEulerCharacteristic`: every solution has an Euler characteristic.
* `TetrahedralGluing.HasEulerCharacteristic.add`: it is additive.
-/

namespace NormalSurface

/-- The sum over a finite type of a function that an involution without fixed point preserves is
even. -/
theorem two_dvd_sum_of_involution {ι : Type*} [Fintype ι] (φ : ι → ι) (hφ : ∀ i, φ (φ i) = i)
    (hne : ∀ i, φ i ≠ i) {f : ι → ℕ} (hf : ∀ i, f (φ i) = f i) : 2 ∣ ∑ i, f i := by
  rw [← CharP.cast_eq_zero_iff (ZMod 2) 2, Nat.cast_sum]
  exact Finset.sum_involution (fun i _ => φ i)
    (fun i _ => by rw [hf]; exact CharTwo.add_self_eq_zero _)
    (fun i _ _ => hne i) (fun i _ => Finset.mem_univ _) fun i _ => hφ i

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type} (g : TetrahedralGluing τ) {x y : τ × Fin 10 → ℕ}

/-- The arc numbers are additive. -/
theorem arcSum_add (x y : τ × Fin 10 → ℕ) (f : τ × Fin 4) (b : Fin 4) :
    arcSum (x + y) f b = arcSum x f b + arcSum y f b := by
  simp only [arcSum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- No arc cuts off the corner opposite its face. -/
theorem arcSum_self (x : τ × Fin 10 → ℕ) (t : τ) (a : Fin 4) : arcSum x (t, a) a = 0 := by
  simp [arcSum, arcNumber]

/-- The crossing numbers are additive. -/
theorem edgeCount_add (x y : τ × Fin 10 → ℕ) (o : OrientedEdge τ) :
    edgeCount (x + y) o = edgeCount x o + edgeCount y o := by
  simp only [edgeCount, arcSum_add]
  omega

/-- An edge has one crossing number in both orientations. -/
theorem edgeCount_reverse (x : τ × Fin 10 → ℕ) (o : OrientedEdge τ) :
    edgeCount x o.reverse = edgeCount x o := by
  rw [edgeCount_eq x o.reverse (c := thirdCorner o.1.2.1 o.1.2.2) (thirdCorner_ne _ _).2
    (thirdCorner_ne _ _).1, edgeCount]
  exact add_comm _ _

/-- The crossing number of a solution is constant on a class of oriented edges. -/
theorem edgeCount_eq_of_edgeClass_eq
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    {o o' : OrientedEdge τ} (h : g.edgeClass o = g.edgeClass o') :
    edgeCount x o = edgeCount x o' := by
  let F : τ × Fin 4 × Fin 4 → ℕ := fun p =>
    if hp : p.2.1 ≠ p.2.2 then edgeCount x ⟨p, hp⟩ else 0
  have hF : ∀ p p', g.PairGlued p p' → F p = F p' := by
    intro p p' hpp
    have hiff : p.2.1 = p.2.2 ↔ p'.2.1 = p'.2.2 := g.isVertexPair_iff_of_eq (Quot.sound hpp)
    by_cases hp : p.2.1 = p.2.2
    · simp only [F, dif_neg (not_not.2 hp), dif_neg (not_not.2 (hiff.1 hp))]
    · simp only [F, dif_pos hp, dif_pos (mt hiff.2 hp)]
      exact g.edgeCount_eq_of_pairGlued hx (o := ⟨p, hp⟩) (o' := ⟨p', mt hiff.2 hp⟩) hpp
  have := congrArg (Quot.lift F hF) (Subtype.ext_iff.1 h)
  simpa [F, endPair, edgeClass, o.2, o'.2] using this

/-- The sum of solutions is a solution. -/
theorem arcSum_add_eq_partner
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b)) (f : τ × Fin 4)
    (b : Fin 4) :
    arcSum (x + y) f b = arcSum (x + y) (g.partner f) (g.vertexMap f b) := by
  rw [arcSum_add, arcSum_add, hx, hy]

/-- The points of a solution, counted from both ends, are even in number. -/
theorem two_dvd_sum_edgeCount [Fintype g.EdgeClass] (hrev : g.HasNoReversedEdge)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) :
    2 ∣ ∑ C : g.EdgeClass, edgeCount x (g.exists_edgeClass C).choose := by
  refine two_dvd_sum_of_involution g.reverseClass (fun C => ?_) (fun C h => ?_) fun C => ?_
  · obtain ⟨o, rfl⟩ := g.exists_edgeClass C
    exact rfl
  · obtain ⟨⟨⟨t, i, j⟩, hij⟩, rfl⟩ := g.exists_edgeClass C
    exact hrev t i j hij (Subtype.ext_iff.1 h).symm
  · have hC := (g.exists_edgeClass C).choose_spec
    have hR := (g.exists_edgeClass (g.reverseClass C)).choose_spec
    rw [← edgeCount_reverse x (g.exists_edgeClass C).choose]
    exact g.edgeCount_eq_of_edgeClass_eq hx
      (hR.trans ((congrArg g.reverseClass hC.symm).trans (g.reverseClass_edgeClass _)))

variable [Fintype τ]

/-- The arcs of a solution, counted from both sides, are even in number. -/
theorem two_dvd_sum_arcSum (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) :
    2 ∣ ∑ t, ∑ a, ∑ b, arcSum x (t, a) b := by
  rw [← Fintype.sum_prod_type' fun t a => ∑ b, arcSum x (t, a) b]
  refine two_dvd_sum_of_involution g.partner g.partner_partner g.partner_ne fun f => ?_
  rw [← Equiv.sum_comp (g.vertexMap f)]
  exact Finset.sum_congr rfl fun b _ => (hx f b).symm

/-- The weight is additive when one of the summands is a solution. -/
theorem coordinateWeight_add (hrev : g.HasNoReversedEdge)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) (y : τ × Fin 10 → ℕ) :
    g.coordinateWeight (x + y) = g.coordinateWeight x + g.coordinateWeight y := by
  let := Fintype.ofFinite g.EdgeClass
  simp only [coordinateWeight, edgeCount_add, Finset.sum_add_distrib]
  exact Nat.add_div_of_dvd_right (g.two_dvd_sum_edgeCount hrev hx)

/-- Every solution has an Euler characteristic. -/
theorem exists_hasEulerCharacteristic
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) :
    ∃ χ, g.HasEulerCharacteristic x χ := by
  obtain ⟨m, hm⟩ := g.two_dvd_sum_arcSum hx
  refine ⟨g.coordinateWeight x - m + ∑ p, (x p : ℤ), ?_⟩
  have hm' : (∑ t, ∑ a, ∑ b, (arcSum x (t, a) b : ℤ)) = 2 * m := by exact_mod_cast hm
  rw [HasEulerCharacteristic, eulerTwice, hm']
  ring

/-- There is only one Euler characteristic. -/
theorem HasEulerCharacteristic.unique {χ χ' : ℤ} (h : g.HasEulerCharacteristic x χ)
    (h' : g.HasEulerCharacteristic x χ') : χ = χ' := by
  unfold HasEulerCharacteristic at h h'
  omega

/-- The Euler characteristic is additive when one of the summands is a solution. -/
theorem HasEulerCharacteristic.add (hrev : g.HasNoReversedEdge)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) {χ χ' : ℤ}
    (h : g.HasEulerCharacteristic x χ) (h' : g.HasEulerCharacteristic y χ') :
    g.HasEulerCharacteristic (x + y) (χ + χ') := by
  unfold HasEulerCharacteristic at h h' ⊢
  rw [g.coordinateWeight_add hrev hx, mul_add, ← h, ← h']
  simp only [eulerTwice, arcSum_add, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  ring

end TetrahedralGluing
