/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.PivotalSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Closure

/-!
# States of triangles with their corners in any order

Let every directed edge between vertices carry an object, opposite edges carrying duals.  A
state of an ordered triangle is a vector and a covector.  The exchanges of neighbouring corners
act on states by bending, they are involutions and satisfy the braid relation, the two transposes
of a morphism agreeing for a trace that has duality data.  So a state for one order of the corners
gives one for every order, and the weight of a tetrahedron changes only its sign when the order of
its vertices changes.

## Main definitions

* `StateSum.EdgeObjects`: objects on directed edges with duality data.
* `StateSum.EdgeObjects.TriState`, `swapFirst`, `swapLast`: states and exchanges.
* `StateSum.EdgeObjects.IsEquivariant`: states for all orders that agree.
* `StateSum.EdgeObjects.tetWeight`: the weight of an ordered tetrahedron.
* `StateSum.EdgeObjects.toOrder`: the states of all orders from those of increasing corners.

## Main results

* `StateSum.EdgeObjects.swapFirst_swapLast_swapFirst`: the braid relation.
* `StateSum.EdgeObjects.IsEquivariant.weightAt_perm`: change of the order of the vertices.
* `StateSum.EdgeObjects.isEquivariant_toOrder`, `isDualPair_toOrder`: the states of all orders.
-/

open CategoryTheory MonoidalCategory

universe u u₁ v₁ w

namespace StateSum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k)

/-- Objects on the directed edges between vertices, opposite edges carrying duals. -/
structure EdgeObjects (V : Type w) where
  /-- The object of the edge from the first vertex to the second. -/
  obj : V → V → C
  /-- The duality data of an edge and its opposite. -/
  dual : ∀ x y, x ≠ y → TraceDual tr (obj x y) (obj y x)
  /-- The data of the opposite edge are the exchanged ones. -/
  dual_symm : ∀ x y (h : x ≠ y), dual y x h.symm = (dual x y h).symm

namespace EdgeObjects

variable {tr} {V : Type w} (O : EdgeObjects tr V)

/-- A vector and a covector on the triangle with the corners `x`, `y`, `z` in this order. -/
abbrev TriState (x y z : V) : Type v₁ :=
  (O.obj x z ⟶ O.obj y z ⊗ O.obj x y) × (O.obj y z ⊗ O.obj x y ⟶ O.obj x z)

/-- The exchange of the first two corners. -/
def swapFirst {x y z : V} (h : x ≠ y) (t : O.TriState y x z) : O.TriState x y z :=
  ((O.dual x y h).unbendR t.2, (O.dual x y h).bendR t.1)

/-- The exchange of the last two corners. -/
def swapLast {x y z : V} (h : y ≠ z) (t : O.TriState x z y) : O.TriState x y z :=
  ((O.dual y z h).unbendL t.2, (O.dual y z h).bendL t.1)

/-- Exchanging the first two corners twice gives the state back. -/
@[simp]
theorem swapFirst_swapFirst {x y z : V} (h : x ≠ y) (h' : y ≠ x) (t : O.TriState x y z) :
    O.swapFirst h (O.swapFirst h' t) = t := by
  simp only [swapFirst, O.dual_symm x y h]
  exact Prod.ext ((O.dual x y h).unbendR_symm_bendR t.1) ((O.dual x y h).bendR_symm_unbendR t.2)

/-- Exchanging the last two corners twice gives the state back. -/
@[simp]
theorem swapLast_swapLast {x y z : V} (h : y ≠ z) (h' : z ≠ y) (t : O.TriState x y z) :
    O.swapLast h (O.swapLast h' t) = t := by
  simp only [swapLast, O.dual_symm y z h]
  exact Prod.ext ((O.dual y z h).unbendL_symm_bendL t.1) ((O.dual y z h).bendL_symm_unbendL t.2)

/-! ### The two transposes -/

section Transpose

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))

include hcyc in
/-- The trace as the form of a left closure. -/
theorem tr_eq_tr_unit {A A' : C} (D : TraceDual tr A A') (g : A ⟶ A) :
    tr A g = tr (𝟙_ C) (D.η' ≫ A' ◁ g ≫ D.ε) := by
  have h : tr A g = tr (A ⊗ 𝟙_ C) ((ρ_ A).hom ≫ g ≫ (ρ_ A).inv) := by
    rw [hcyc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h, ← D.trace_left]
  congr 1
  monoidal

include hcyc in
/-- Two nested closures. -/
theorem tr_tensor_eq_tr_unit {A A' B B' : C} (D : TraceDual tr A A') (E : TraceDual tr B B')
    (g : A ⊗ B ⟶ A ⊗ B) :
    tr (A ⊗ B) g = tr (𝟙_ C) (E.η' ⊗≫ B' ◁ D.η' ▷ B ⊗≫ (B' ⊗ A') ◁ g ⊗≫
      B' ◁ D.ε ▷ B ⊗≫ E.ε) := by
  rw [← D.trace_left, tr_eq_tr_unit hcyc E]
  congr 1
  monoidal

/-- Sliding a morphism into a product through the coevaluation turns it into its right transpose. -/
theorem coevaluation_transpose {A A' P P' Q Q' : C} (DA : TraceDual tr A A')
    (DP : TraceDual tr P P') (DQ : TraceDual tr Q Q') (f : A' ⟶ Q' ⊗ P') :
    DQ.η' ⊗≫ Q' ◁ DP.η' ▷ Q ⊗≫ (Q' ⊗ P') ◁ DP.bendL (DA.unbendR (DQ.bendL f)) =
      DA.η' ⊗≫ f ▷ A ⊗≫ 𝟙 ((Q' ⊗ P') ⊗ A) := by
  rw [TraceDual.bendL, TraceDual.unbendR, TraceDual.bendL]
  calc _ = DQ.η' ⊗≫ Q' ◁ DP.η' ▷ Q ⊗≫ (Q' ⊗ P' ⊗ P ⊗ Q) ◁ (DA.η' ≫ f ▷ A) ⊗≫
        (Q' ⊗ P' ⊗ P) ◁ DQ.ε' ▷ (P' ⊗ A) ⊗≫ (Q' ⊗ P') ◁ DP.ε' ▷ A ⊗≫ 𝟙 ((Q' ⊗ P') ⊗ A) := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((DQ.η' ⊗≫ Q' ◁ DP.η' ▷ Q ⊗≫ 𝟙 _) ▷ 𝟙_ C ≫
          (Q' ⊗ P' ⊗ P ⊗ Q) ◁ (DA.η' ≫ f ▷ A)) ⊗≫
        (Q' ⊗ P' ⊗ P) ◁ DQ.ε' ▷ (P' ⊗ A) ⊗≫ (Q' ⊗ P') ◁ DP.ε' ▷ A ⊗≫ 𝟙 ((Q' ⊗ P') ⊗ A) := by monoidal
    _ = 𝟙 _ ⊗≫ (DA.η' ≫ f ▷ A) ⊗≫ DQ.η' ▷ (Q' ⊗ P' ⊗ A) ⊗≫
        Q' ◁ DP.η' ▷ (Q ⊗ Q' ⊗ P' ⊗ A) ⊗≫
        (Q' ⊗ P' ⊗ P) ◁ DQ.ε' ▷ (P' ⊗ A) ⊗≫ (Q' ⊗ P') ◁ DP.ε' ▷ A ⊗≫ 𝟙 ((Q' ⊗ P') ⊗ A) := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (DA.η' ≫ f ▷ A) ⊗≫ DQ.η' ▷ (Q' ⊗ P' ⊗ A) ⊗≫
        Q' ◁ (DP.η' ▷ (Q ⊗ Q') ≫ (P' ⊗ P) ◁ DQ.ε') ▷ (P' ⊗ A) ⊗≫
        (Q' ⊗ P') ◁ DP.ε' ▷ A ⊗≫ 𝟙 ((Q' ⊗ P') ⊗ A) := by monoidal
    _ = 𝟙 _ ⊗≫ (DA.η' ≫ f ▷ A) ⊗≫
        (DQ.η' ▷ Q' ≫ (α_ Q' Q Q').hom ≫ Q' ◁ DQ.ε') ▷ (P' ⊗ A) ⊗≫
        Q' ◁ (DP.η' ▷ P' ≫ (α_ P' P P').hom ≫ P' ◁ DP.ε') ▷ A ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [DQ.zag', DP.zag']
      monoidal

include hcyc in
/-- The left and the right transpose of a morphism into a product have the same pairings. -/
theorem tr_comp_transpose {A A' P P' Q Q' : C} (DA : TraceDual tr A A')
    (DP : TraceDual tr P P') (DQ : TraceDual tr Q Q') (f : A' ⟶ Q' ⊗ P') (g : A ⟶ P ⊗ Q) :
    tr A (g ≫ DQ.bendR (DA.unbendL (DP.bendR f))) =
      tr A (g ≫ DP.bendL (DA.unbendR (DQ.bendL f))) := by
  have hL : A' ◁ DQ.bendR (DA.unbendL (DP.bendR f)) ≫ DA.ε =
      𝟙 _ ⊗≫ f ▷ (P ⊗ Q) ⊗≫ Q' ◁ DP.ε ▷ Q ⊗≫ DQ.ε := by
    rw [TraceDual.bendR, TraceDual.unbendL, TraceDual.bendR]
    calc _ = 𝟙 _ ⊗≫ (A' ◁ DA.η ≫ (α_ A' A A').inv ≫ DA.ε ▷ A') ▷ (P ⊗ Q) ⊗≫ f ▷ (P ⊗ Q) ⊗≫
          Q' ◁ DP.ε ▷ Q ⊗≫ DQ.ε := by
          calc _ = 𝟙 _ ⊗≫ A' ◁ DA.η ▷ (P ⊗ Q) ⊗≫ (A' ⊗ A) ◁ (f ▷ (P ⊗ Q) ⊗≫
                Q' ◁ DP.ε ▷ Q ⊗≫ DQ.ε) ⊗≫ DA.ε := by monoidal
            _ = 𝟙 _ ⊗≫ A' ◁ DA.η ▷ (P ⊗ Q) ⊗≫ ((A' ⊗ A) ◁ (f ▷ (P ⊗ Q) ⊗≫
                Q' ◁ DP.ε ▷ Q ⊗≫ DQ.ε) ≫ DA.ε ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
            _ = _ := by
              rw [whisker_exchange]
              monoidal
      _ = _ := by
        rw [DA.zig]
        monoidal
  have hR := coevaluation_transpose DA DP DQ f
  have hRight : tr A (g ≫ DP.bendL (DA.unbendR (DQ.bendL f))) =
      tr (𝟙_ C) (DA.η' ⊗≫ (f ▷ A ≫ (Q' ⊗ P') ◁ g) ⊗≫ Q' ◁ DP.ε ▷ Q ⊗≫ DQ.ε) := by
    rw [hcyc, tr_tensor_eq_tr_unit hcyc DP DQ]
    congr 1
    calc _ = (DQ.η' ⊗≫ Q' ◁ DP.η' ▷ Q ⊗≫
          (Q' ⊗ P') ◁ DP.bendL (DA.unbendR (DQ.bendL f))) ⊗≫
          (Q' ⊗ P') ◁ g ⊗≫ Q' ◁ DP.ε ▷ Q ⊗≫ DQ.ε := by monoidal
      _ = _ := by
        rw [hR]
        monoidal
  rw [hRight, tr_eq_tr_unit hcyc DA]
  congr 1
  calc _ = DA.η' ≫ A' ◁ g ≫ (A' ◁ DQ.bendR (DA.unbendL (DP.bendR f)) ≫ DA.ε) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = DA.η' ⊗≫ (A' ◁ g ≫ f ▷ (P ⊗ Q)) ⊗≫ Q' ◁ DP.ε ▷ Q ⊗≫ DQ.ε := by
      rw [hL]
      monoidal
    _ = _ := by
      rw [whisker_exchange]

variable (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
  (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')

include hcyc hsep

/-- The two chains of exchanges from a vector to a covector of the opposite order agree. -/
theorem bend_braid {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (f : O.obj z x ⟶ O.obj y x ⊗ O.obj z y) :
    (O.dual x y hxy).bendR ((O.dual x z hxz).unbendL ((O.dual y z hyz).bendR f)) =
      (O.dual y z hyz).bendL ((O.dual x z hxz).unbendR ((O.dual x y hxy).bendL f)) :=
  hsep _ _ fun g => tr_comp_transpose hcyc _ _ _ f g

/-- **The braid relation** of the exchanges of neighbouring corners. -/
theorem swapFirst_swapLast_swapFirst {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (t : O.TriState z y x) :
    O.swapFirst hxy (O.swapLast hxz (O.swapFirst hyz t)) =
      O.swapLast hyz (O.swapFirst hxz (O.swapLast hxy t)) := by
  refine Prod.ext ?_ (O.bend_braid hcyc hsep hxy hxz hyz t.1)
  set u := O.swapFirst hxy (O.swapLast hxz (O.swapFirst hyz t)) with hu
  set v := O.swapLast hyz (O.swapFirst hxz (O.swapLast hxy t)) with hv
  have hback : O.swapFirst hyz.symm (O.swapLast hxz.symm (O.swapFirst hxy.symm u)) = t := by
    simp [hu]
  have hback' : O.swapLast hxy.symm (O.swapFirst hxz.symm (O.swapLast hyz.symm v)) = t := by
    simp [hv]
  have hu' := congrArg Prod.snd hback
  have hv' := congrArg Prod.snd hback'
  simp only [swapFirst, swapLast] at hu' hv'
  rw [O.bend_braid hcyc hsep hyz.symm hxz.symm hxy.symm u.1, ← hv'] at hu'
  have inj : ∀ g g' : O.obj x z ⟶ O.obj y z ⊗ O.obj x y,
      (O.dual y x hxy.symm).bendL ((O.dual z x hxz.symm).unbendR
          ((O.dual z y hyz.symm).bendL g)) =
        (O.dual y x hxy.symm).bendL ((O.dual z x hxz.symm).unbendR
          ((O.dual z y hyz.symm).bendL g')) → g = g' := fun g g' e => by
    have e' := congrArg (fun m => (O.dual y z hyz).unbendL ((O.dual x z hxz).bendR
      ((O.dual x y hxy).unbendL m))) e
    simpa only [O.dual_symm _ _ hxy, O.dual_symm _ _ hxz, O.dual_symm _ _ hyz,
      TraceDual.unbendL_symm_bendL, TraceDual.bendR_symm_unbendR] using e'
  exact inj _ _ hu'

end Transpose

/-! ### States for all orders and the weights -/

/-- States of the triangles with their corners in every order that agree under the exchanges. -/
structure IsEquivariant
    (T : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → O.TriState x y z) : Prop where
  /-- An exchange of the first two corners. -/
  first : ∀ x y z (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
    O.swapFirst hxy (T y x z hxy.symm hyz hxz) = T x y z hxy hxz hyz
  /-- An exchange of the last two corners. -/
  last : ∀ x y z (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
    O.swapLast hyz (T x z y hxz hxy hyz.symm) = T x y z hxy hxz hyz

/-- The weight of the tetrahedron with four ordered vertices, positive when `σ` is true, at
states of its faces. -/
def tetWeight (σ : Bool) (w : Fin 4 → V) (t₀ : O.TriState (w 1) (w 2) (w 3))
    (t₁ : O.TriState (w 0) (w 2) (w 3)) (t₂ : O.TriState (w 0) (w 1) (w 3))
    (t₃ : O.TriState (w 0) (w 1) (w 2)) : k :=
  if σ then posWeight tr (O.obj (w 0) (w 1)) (O.obj (w 0) (w 2)) (O.obj (w 1) (w 2))
    (O.obj (w 2) (w 3)) (O.obj (w 1) (w 3)) (O.obj (w 0) (w 3)) t₁.1 t₃.1 t₀.2 t₂.2
  else negWeight tr (O.obj (w 0) (w 1)) (O.obj (w 0) (w 2)) (O.obj (w 1) (w 2))
    (O.obj (w 2) (w 3)) (O.obj (w 1) (w 3)) (O.obj (w 0) (w 3)) t₀.1 t₂.1 t₁.2 t₃.2

variable {T : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → O.TriState x y z}

/-- The weight of an ordered tetrahedron at states for all orders. -/
def weightAt (T : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → O.TriState x y z) (σ : Bool) (w : Fin 4 → V)
    (hw : Function.Injective w) : k :=
  O.tetWeight σ w (T _ _ _ (hw.ne (by decide)) (hw.ne (by decide)) (hw.ne (by decide)))
    (T _ _ _ (hw.ne (by decide)) (hw.ne (by decide)) (hw.ne (by decide)))
    (T _ _ _ (hw.ne (by decide)) (hw.ne (by decide)) (hw.ne (by decide)))
    (T _ _ _ (hw.ne (by decide)) (hw.ne (by decide)) (hw.ne (by decide)))

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hT : O.IsEquivariant T)

include hcyc hT

/-- An exchange of neighbouring vertices changes the sign. -/
theorem IsEquivariant.weightAt_swap (σ : Bool) (w : Fin 4 → V) (hw : Function.Injective w)
    (i : Fin 3) :
    O.weightAt T (!σ) (w ∘ Equiv.swap i.castSucc i.succ) (hw.comp (Equiv.injective _)) =
      O.weightAt T σ w hw := by
  have h01 : w 0 ≠ w 1 := hw.ne (by decide)
  have h02 : w 0 ≠ w 2 := hw.ne (by decide)
  have h03 : w 0 ≠ w 3 := hw.ne (by decide)
  have h12 : w 1 ≠ w 2 := hw.ne (by decide)
  have h13 : w 1 ≠ w 3 := hw.ne (by decide)
  have h23 : w 2 ≠ w 3 := hw.ne (by decide)
  fin_cases i
  · show O.tetWeight (!σ) (w ∘ Equiv.swap 0 1) (T (w 0) (w 2) (w 3) h02 h03 h23)
      (T (w 1) (w 2) (w 3) h12 h13 h23) (T (w 1) (w 0) (w 3) h01.symm h13 h03)
      (T (w 1) (w 0) (w 2) h01.symm h12 h02) = _
    rw [weightAt, ← hT.first _ _ _ h01 h03 h13, ← hT.first _ _ _ h01 h02 h12]
    cases σ
    · exact posWeight_eq_negWeight_swap01 hcyc (O.dual _ _ h01) _ _ _ _
    · exact negWeight_eq_posWeight_swap01 hcyc (O.dual _ _ h01) _ _ _ _
  · show O.tetWeight (!σ) (w ∘ Equiv.swap 1 2) (T (w 2) (w 1) (w 3) h12.symm h23 h13)
      (T (w 0) (w 1) (w 3) h01 h03 h13) (T (w 0) (w 2) (w 3) h02 h03 h23)
      (T (w 0) (w 2) (w 1) h02 h01 h12.symm) = _
    rw [weightAt, ← hT.first _ _ _ h12 h13 h23, ← hT.last _ _ _ h01 h02 h12]
    cases σ
    · exact posWeight_eq_negWeight_swap12 (O.dual _ _ h12) _ _ _ _
    · exact negWeight_eq_posWeight_swap12 (O.dual _ _ h12) _ _ _ _
  · show O.tetWeight (!σ) (w ∘ Equiv.swap 2 3) (T (w 1) (w 3) (w 2) h13 h12 h23.symm)
      (T (w 0) (w 3) (w 2) h03 h02 h23.symm) (T (w 0) (w 1) (w 2) h01 h02 h12)
      (T (w 0) (w 1) (w 3) h01 h03 h13) = _
    rw [weightAt, ← hT.last _ _ _ h12 h13 h23, ← hT.last _ _ _ h02 h03 h23]
    cases σ
    · exact posWeight_eq_negWeight_swap23 hcyc (O.dual _ _ h23) _ _ _ _
    · exact negWeight_eq_posWeight_swap23 hcyc (O.dual _ _ h23) _ _ _ _

/-- **Another order of the vertices**: the sign changes by the parity. -/
theorem IsEquivariant.weightAt_perm (τ : Equiv.Perm (Fin 4)) (σ : Bool) (w : Fin 4 → V)
    (hw : Function.Injective w) :
    O.weightAt T (xor σ (decide (Equiv.Perm.sign τ = -1))) (w ∘ τ) (hw.comp τ.injective) =
      O.weightAt T σ w hw := by
  have hgen : τ ∈ Submonoid.closure (Set.range fun i : Fin 3 =>
      Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  revert σ w hw
  induction hgen using Submonoid.closure_induction_right with
  | one => intro σ w hw; simp
  | mul_right ρ _ s hs ih =>
    intro σ w hw
    obtain ⟨i, rfl⟩ := hs
    rw [← ih σ w hw, ← hT.weightAt_swap (O := O) hcyc (xor σ (decide (Equiv.Perm.sign ρ = -1))) (w ∘ ρ)
      (hw.comp ρ.injective) i]
    have hsign : Equiv.Perm.sign (ρ * Equiv.swap i.castSucc i.succ) = -Equiv.Perm.sign ρ := by
      rw [map_mul, Equiv.Perm.sign_swap i.castSucc_lt_succ.ne, mul_neg_one]
    have hb : xor σ (decide (Equiv.Perm.sign (ρ * Equiv.swap i.castSucc i.succ) = -1)) =
        !xor σ (decide (Equiv.Perm.sign ρ = -1)) := by
      rw [hsign]
      rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> rw [h] <;> cases σ <;> rfl
    simp only [hb]
    rfl

end EdgeObjects

namespace EdgeObjects

open TensorNetwork

variable {tr} {V : Type w} [LinearOrder V] (O : EdgeObjects tr V)

/-- A state of the increasing order of three corners carried to any order. -/
def toOrder (t : ∀ x y z, x < y → y < z → O.TriState x y z) (x y z : V) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : O.TriState x y z :=
  if h₁ : x < y then
    if h₂ : y < z then t x y z h₁ h₂
    else if h₃ : x < z then O.swapLast hyz (t x z y h₃ (hyz.symm.lt_of_le (not_lt.1 h₂)))
    else O.swapLast hyz (O.swapFirst hxz (t z x y (hxz.symm.lt_of_le (not_lt.1 h₃)) h₁))
  else if h₂ : x < z then O.swapFirst hxy (t y x z (hxy.symm.lt_of_le (not_lt.1 h₁)) h₂)
  else if h₃ : y < z then
    O.swapFirst hxy (O.swapLast hxz (t y z x h₃ (hxz.symm.lt_of_le (not_lt.1 h₂))))
  else O.swapFirst hxy (O.swapLast hxz (O.swapFirst hyz
    (t z y x (hyz.symm.lt_of_le (not_lt.1 h₃)) (hxy.symm.lt_of_le (not_lt.1 h₁)))))

/-- On increasing corners nothing changes. -/
theorem toOrder_of_lt (t : ∀ x y z, x < y → y < z → O.TriState x y z) {x y z : V} (h : x < y)
    (h' : y < z) : O.toOrder t x y z h.ne (h.trans h').ne h'.ne = t x y z h h' := by
  simp [toOrder, h, h']

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))

include hcyc

/-- **The states of all orders agree under the exchanges.** -/
theorem isEquivariant_toOrder
    (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
      (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
    (t : ∀ x y z, x < y → y < z → O.TriState x y z) : O.IsEquivariant (O.toOrder t) where
  first x y z hxy hxz hyz := by
    rcases hxy.lt_or_gt with a | a <;> rcases hxz.lt_or_gt with b | b <;>
      rcases hyz.lt_or_gt with c | c
    any_goals exact absurd (a.trans (c.trans b)) (lt_irrefl _)
    any_goals exact absurd (b.trans (c.trans a)) (lt_irrefl _)
    all_goals simp [toOrder, a, b, c, not_lt.2 a.le, not_lt.2 b.le, not_lt.2 c.le]
  last x y z hxy hxz hyz := by
    rcases hxy.lt_or_gt with a | a <;> rcases hxz.lt_or_gt with b | b <;>
      rcases hyz.lt_or_gt with c | c
    any_goals exact absurd (a.trans (c.trans b)) (lt_irrefl _)
    any_goals exact absurd (b.trans (c.trans a)) (lt_irrefl _)
    all_goals simp [toOrder, a, b, c, not_lt.2 a.le, not_lt.2 b.le, not_lt.2 c.le]
    all_goals rw [← O.swapFirst_swapLast_swapFirst hcyc hsep hxy hxz hyz]
    all_goals simp

variable [MonoidalPreadditive C] [MonoidalLinear k C] {ι : Type*} [Fintype ι]

omit [LinearOrder V] in
/-- An exchange of the first two corners carries dual pairs to dual pairs. -/
theorem isDualPair_swapFirst {x y z : V} (h : x ≠ y) (t : ι → O.TriState y x z)
    (ht : IsDualPair (tracePairing tr (O.obj y z) (O.obj x z ⊗ O.obj y x)) (fun i => (t i).1)
      fun i => (t i).2) :
    IsDualPair (tracePairing tr (O.obj x z) (O.obj y z ⊗ O.obj x y))
      (fun i => (O.swapFirst h (t i)).1) fun i => (O.swapFirst h (t i)).2 :=
  (O.dual x y h).isDualPair_unbendR_bendR hcyc ht

omit [LinearOrder V] in
/-- An exchange of the last two corners carries dual pairs to dual pairs. -/
theorem isDualPair_swapLast {x y z : V} (h : y ≠ z) (t : ι → O.TriState x z y)
    (ht : IsDualPair (tracePairing tr (O.obj x y) (O.obj z y ⊗ O.obj x z)) (fun i => (t i).1)
      fun i => (t i).2) :
    IsDualPair (tracePairing tr (O.obj x z) (O.obj y z ⊗ O.obj x y))
      (fun i => (O.swapLast h (t i)).1) fun i => (O.swapLast h (t i)).2 :=
  (O.dual y z h).isDualPair_unbendL_bendL hcyc ht

/-- Dual pairs of the increasing order give dual pairs of every order. -/
theorem isDualPair_toOrder {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (t : ι → ∀ x y z, x < y → y < z → O.TriState x y z)
    (ht : ∀ a b c (h : a < b) (h' : b < c),
      ({a, b, c} : Set V) = {x, y, z} →
      IsDualPair (tracePairing tr (O.obj a c) (O.obj b c ⊗ O.obj a b))
        (fun i => (t i a b c h h').1) fun i => (t i a b c h h').2) :
    IsDualPair (tracePairing tr (O.obj x z) (O.obj y z ⊗ O.obj x y))
      (fun i => (O.toOrder (t i) x y z hxy hxz hyz).1)
      fun i => (O.toOrder (t i) x y z hxy hxz hyz).2 := by
  unfold toOrder
  split_ifs
  · exact ht _ _ _ _ _ rfl
  · exact O.isDualPair_swapLast hcyc _ _ (ht _ _ _ _ _ (by ext; simp; tauto))
  · exact O.isDualPair_swapLast hcyc _ _ (O.isDualPair_swapFirst hcyc _ _
      (ht _ _ _ _ _ (by ext; simp; tauto)))
  · exact O.isDualPair_swapFirst hcyc _ _ (ht _ _ _ _ _ (by ext; simp; tauto))
  · exact O.isDualPair_swapFirst hcyc _ _ (O.isDualPair_swapLast hcyc _ _
      (ht _ _ _ _ _ (by ext; simp; tauto)))
  · exact O.isDualPair_swapFirst hcyc _ _ (O.isDualPair_swapLast hcyc _ _
      (O.isDualPair_swapFirst hcyc _ _ (ht _ _ _ _ _ (by ext; simp; tauto))))

end EdgeObjects

end StateSum
