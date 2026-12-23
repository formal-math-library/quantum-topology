import Canon.Models.GenLoopPathComponents
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMultiples

open Topology Topology.Homotopy unitInterval

namespace CircleHomotopyGroups

open GenLoopComponents

/-- The quotient map `ℝ → ℝ/ℤ` is a covering map.

See more: Friedl, Algebraic Topology I–VI, Proposition 16.9 and its Example.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
theorem isCoveringMap_coe : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) :=
  AddCircle.isCoveringMap_coe 1

/-- Every generalized loop `Iᵏ⁺² → ℝ/ℤ` at `0` is homotopic rel the boundary to the constant loop.

See more: Friedl, Algebraic Topology I–VI, Proposition 40.13; example (1) after Corollary 40.14.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
theorem homotopic_const (k : ℕ) (p : Ω^ (Fin (k + 2)) (AddCircle (1 : ℝ)) 0) :
    GenLoop.Homotopic p GenLoop.const := by
  have cov := isCoveringMap_coe
  let H : C(I × (I^(Fin (k + 1))), AddCircle (1 : ℝ)) :=
    ⟨fun r => p (Fin.cons (α := fun _ => I) r.1 r.2),
      p.1.continuous.comp (Continuous.finCons (A := fun _ => I) continuous_fst continuous_snd)⟩
  have hHb : ∀ t a, Fin.cons (α := fun _ => I) t a ∈ Cube.boundary (Fin (k + 2)) → H (t, a) = 0 :=
    fun t a h => GenLoop.boundary p _ h
  have H0 : ∀ a, H (0, a) = (((ContinuousMap.const (I^(Fin (k + 1))) (0 : ℝ)) a : ℝ) :
      AddCircle (1 : ℝ)) := fun a =>
    (hHb 0 a ⟨0, Or.inl (by simp)⟩).trans (by simp)
  let L := cov.liftHomotopy H _ H0
  have hL : ∀ r, ((L r : ℝ) : AddCircle (1 : ℝ)) = H r :=
    fun r => congr_fun (cov.liftHomotopy_lifts H _ H0) r
  have hL0 : ∀ a, L (0, a) = 0 := fun a => cov.liftHomotopy_zero H _ H0 a
  have hside : ∀ a ∈ Cube.boundary (Fin (k + 1)), ∀ t, L (t, a) = 0 := by
    rintro a ⟨i, hi⟩ t
    have hc := cov.const_of_comp (g := fun t : I => L (t, a)) (by fun_prop) (fun t t' => by
      rw [hL, hL, hHb t a ⟨i.succ, by simpa using hi⟩, hHb t' a ⟨i.succ, by simpa using hi⟩]) t 0
    exact hc.trans (hL0 a)
  have htop : ∀ a, L (1, a) = 0 := by
    intro a
    have hc := cov.const_of_comp (g := fun a => L (1, a)) (by fun_prop) (fun a a' => by
      rw [hL, hL, hHb 1 a ⟨0, Or.inr (by simp)⟩, hHb 1 a' ⟨0, Or.inr (by simp)⟩]) a (fun _ => 0)
    exact hc.trans (hside _ ⟨0, Or.inl rfl⟩ 1)
  let G : C(I^(Fin (k + 2)), ℝ) := ⟨fun v => L (v 0, Fin.tail v), by fun_prop⟩
  have hG : ∀ v, ((G v : ℝ) : AddCircle (1 : ℝ)) = p v := fun v => by
    change ((L (v 0, Fin.tail v) : ℝ) : AddCircle (1 : ℝ)) = p v
    rw [hL]
    change p (Fin.cons (v 0) (Fin.tail v)) = p v
    rw [Fin.cons_self_tail]
  have hGb : ∀ v ∈ Cube.boundary (Fin (k + 2)), G v = 0 := by
    rintro v ⟨i, hi⟩
    change L (v 0, Fin.tail v) = 0
    induction i using Fin.cases with
    | zero =>
      rcases hi with hi | hi
      · rw [hi]; exact hL0 _
      · rw [hi]; exact htop _
    | succ j => exact hside (Fin.tail v) ⟨j, hi⟩ (v 0)
  exact ⟨{
    toFun := fun r => (((1 - (r.1 : ℝ)) * G r.2 : ℝ) : AddCircle (1 : ℝ))
    continuous_toFun := cov.continuous.comp (by fun_prop)
    map_zero_left := fun v => by simpa using hG v
    map_one_left := fun v => by simp
    prop' := fun t v hv => by
      change (((1 - (t : ℝ)) * G v : ℝ) : AddCircle (1 : ℝ)) = p v
      rw [hGb v hv, mul_zero, GenLoop.boundary p v hv]
      simp }⟩

/-- `πₖ₊₂(ℝ/ℤ, 0)` is trivial.

See more: Friedl, Algebraic Topology I–VI, Proposition 40.13; example (1) after Corollary 40.14.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
theorem subsingleton_zero (k : ℕ) :
    Subsingleton (HomotopyGroup (Fin (k + 2)) (AddCircle (1 : ℝ)) 0) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q =>
    Quotient.sound ((homotopic_const k p).trans (homotopic_const k q).symm)⟩

/-- `πₖ₊₂(ℝ/ℤ, z)` is trivial at every basepoint `z` (translate `z` to `0`).

See more: Friedl, Algebraic Topology I–VI, Proposition 40.13; example (1) after Corollary 40.14.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
theorem subsingleton (k : ℕ) (z : AddCircle (1 : ℝ)) :
    Subsingleton (HomotopyGroup (Fin (k + 2)) (AddCircle (1 : ℝ)) z) :=
  (homotopyGroupOfHomeomorph (Homeomorph.addRight (-z)) (add_neg_cancel z)).subsingleton_congr.mpr
    (subsingleton_zero k)

/-- The loop space of the circle has trivial `πₖ₊₁` at every basepoint `γ`.

See more: Friedl, Algebraic Topology I–VI, Corollary 112.15; example (1) after Corollary 40.14.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
theorem subsingleton_loop (k : ℕ) (γ : Ω^ (Fin 1) (AddCircle (1 : ℝ)) 0) :
    Subsingleton (HomotopyGroup (Fin (k + 1)) (Ω^ (Fin 1) (AddCircle (1 : ℝ)) 0) γ) :=
  (loopShiftAt (k + 1) γ).subsingleton_congr.mpr (subsingleton_zero k)

/-- A discrete space has trivial `πₖ₊₁` at every basepoint: a map from the connected cube to a
discrete space is constant.

See more: Friedl, Algebraic Topology I–VI, Lemma 2.61; §40.1, Definition of πn.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
theorem subsingleton_discrete {D : Type*} [TopologicalSpace D] [DiscreteTopology D] (k : ℕ)
    (d : D) : Subsingleton (HomotopyGroup (Fin (k + 1)) D d) := by
  have key : ∀ p : Ω^ (Fin (k + 1)) D d, p = GenLoop.const := fun p =>
    GenLoop.ext _ _ fun v =>
      (PreconnectedSpace.constant inferInstance p.1.continuous).trans
        (GenLoop.boundary p (fun _ => 0) ⟨0, Or.inl rfl⟩)
  exact ⟨fun a b => Quotient.inductionOn₂ a b fun p q => by rw [key p, key q]⟩

end CircleHomotopyGroups
