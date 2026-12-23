/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantisationTheory.SurfacePresentation.Basic

/-!
# The reduced and the full presentation of the flat connections of a surface

In the full presentation there is a base point inside the surface and one on every boundary
circle, a path to each of these, a holonomy at each circle and a gauge transformation at every
base point.  Moving the base point to the first outgoing circle and using up the gauge at the
incoming ones gives an equivalence with `KTheory.ConjugationTwisting.SurfaceConnection`.

## Main results

* `BasedConnection.reduce_expand`: every reduced connection comes from a full one.
* `BasedConnection.existsUnique_smul`: a gauge transformation of reduced connections lifts to
  exactly one of full ones, so the action groupoids are equivalent.
* `BasedConnection.outHolonomy_reduce`, `BasedConnection.transport_in_reduce`: the restrictions
  to the circles agree, at the incoming ones up to the gauge transformation used up.
* `headHolonomy_eq_one_iff`: capping the first outgoing circle gives the relation of the surface
  without it, in particular that of a closed surface.
-/

noncomputable section

namespace QuantisationTheory.SurfacePresentation

open KTheory KTheory.ConjugationTwisting

variable {G : Type*} [Group G] {g p m : ℕ}

/-- The product of the commutators of the handles. -/
def handleProd (h : Fin g ⊕ Fin g → G) : G :=
  (List.ofFn fun i => h (.inl i) * h (.inr i) * (h (.inl i))⁻¹ * (h (.inr i))⁻¹).prod

theorem handleProd_conj (z : G) (h : Fin g ⊕ Fin g → G) :
    handleProd (fun s => z * h s * z⁻¹) = z * handleProd h * z⁻¹ := by
  change _ = MulAut.conj z (handleProd h)
  simp only [handleProd, map_list_prod, List.map_ofFn, Function.comp_def, map_mul, map_inv,
    MulAut.conj_apply]

variable (G g p m) in
/-- A flat connection in the presentation with a base point inside the surface and one on each
boundary circle. -/
structure BasedConnection where
  /-- The holonomies of the handles, at the base point of the surface. -/
  handle : Fin g ⊕ Fin g → G
  /-- The paths to the incoming circles. -/
  inPath : Fin p → G
  /-- The holonomies of the incoming circles, at their base points. -/
  inHolonomy : Fin p → G
  /-- The paths to the outgoing circles. -/
  outPath : Fin (m + 1) → G
  /-- The holonomies of the outgoing circles, at their base points. -/
  outHolonomy : Fin (m + 1) → G
  relation : handleProd handle *
      (List.ofFn fun j => (inPath j * inHolonomy j * (inPath j)⁻¹)⁻¹).prod *
      (List.ofFn fun i => outPath i * outHolonomy i * (outPath i)⁻¹).prod = 1

namespace BasedConnection

/-- Two full connections with the same data are equal. -/
theorem ext' {x y : BasedConnection G g p m} (h₁ : x.handle = y.handle) (h₂ : x.inPath = y.inPath)
    (h₃ : x.inHolonomy = y.inHolonomy) (h₄ : x.outPath = y.outPath)
    (h₅ : x.outHolonomy = y.outHolonomy) : x = y := by
  cases x; cases y; cases h₁; cases h₂; cases h₃; cases h₄; cases h₅; rfl

/-- A gauge transformation at the base point of the surface and at those of the circles. -/
instance : SMul (G × (Fin p → G) × (Fin (m + 1) → G)) (BasedConnection G g p m) where
  smul u x :=
    { handle := fun s => u.1 * x.handle s * u.1⁻¹
      inPath := fun j => u.1 * x.inPath j * (u.2.1 j)⁻¹
      inHolonomy := fun j => u.2.1 j * x.inHolonomy j * (u.2.1 j)⁻¹
      outPath := fun i => u.1 * x.outPath i * (u.2.2 i)⁻¹
      outHolonomy := fun i => u.2.2 i * x.outHolonomy i * (u.2.2 i)⁻¹
      relation := by
        have hc : ∀ z a b c : G, z * a * z⁻¹ * (z * b * z⁻¹) * (z * c * z⁻¹) =
            z * (a * b * c) * z⁻¹ := fun z a b c => by group
        have hl : ∀ {n} (f : Fin n → G), (List.ofFn fun j => u.1 * f j * u.1⁻¹).prod =
            u.1 * (List.ofFn f).prod * u.1⁻¹ := fun f => by
          change _ = MulAut.conj u.1 _
          simp only [map_list_prod, List.map_ofFn, Function.comp_def, MulAut.conj_apply]
        have hi : ∀ j, (u.1 * x.inPath j * (u.2.1 j)⁻¹ * (u.2.1 j * x.inHolonomy j * (u.2.1 j)⁻¹) *
            (u.1 * x.inPath j * (u.2.1 j)⁻¹)⁻¹)⁻¹ =
            u.1 * (x.inPath j * x.inHolonomy j * (x.inPath j)⁻¹)⁻¹ * u.1⁻¹ := fun j => by group
        have ho : ∀ i, u.1 * x.outPath i * (u.2.2 i)⁻¹ *
            (u.2.2 i * x.outHolonomy i * (u.2.2 i)⁻¹) * (u.1 * x.outPath i * (u.2.2 i)⁻¹)⁻¹ =
            u.1 * (x.outPath i * x.outHolonomy i * (x.outPath i)⁻¹) * u.1⁻¹ := fun i => by group
        rw [handleProd_conj, funext hi, funext ho, hl, hl, hc, x.relation]
        group }

instance : MulAction (G × (Fin p → G) × (Fin (m + 1) → G)) (BasedConnection G g p m) where
  one_smul x := by
    refine ext' ?_ ?_ ?_ ?_ ?_ <;>
      refine funext fun s => ?_ <;>
      exact (congrArg _ inv_one).trans ((mul_one _).trans (one_mul _))
  mul_smul u v x := ext'
    (funext fun s => by
      change u.1 * v.1 * x.handle s * (u.1 * v.1)⁻¹ =
        u.1 * (v.1 * x.handle s * v.1⁻¹) * u.1⁻¹
      group)
    (funext fun j => by
      change u.1 * v.1 * x.inPath j * (u.2.1 j * v.2.1 j)⁻¹ =
        u.1 * (v.1 * x.inPath j * (v.2.1 j)⁻¹) * (u.2.1 j)⁻¹
      group)
    (funext fun j => by
      change u.2.1 j * v.2.1 j * x.inHolonomy j * (u.2.1 j * v.2.1 j)⁻¹ =
        u.2.1 j * (v.2.1 j * x.inHolonomy j * (v.2.1 j)⁻¹) * (u.2.1 j)⁻¹
      group)
    (funext fun i => by
      change u.1 * v.1 * x.outPath i * (u.2.2 i * v.2.2 i)⁻¹ =
        u.1 * (v.1 * x.outPath i * (v.2.2 i)⁻¹) * (u.2.2 i)⁻¹
      group)
    (funext fun i => by
      change u.2.2 i * v.2.2 i * x.outHolonomy i * (u.2.2 i * v.2.2 i)⁻¹ =
        u.2.2 i * (v.2.2 i * x.outHolonomy i * (v.2.2 i)⁻¹) * (u.2.2 i)⁻¹
      group)

/-- The base point moved to the first outgoing circle and the paths to the incoming circles made
trivial. -/
def reduce (x : BasedConnection G g p m) : SurfaceConnection G g p m :=
  (Sum.elim (fun s => (x.outPath 0)⁻¹ * x.handle s * x.outPath 0)
    (Sum.elim
      (fun j => (x.outPath 0)⁻¹ * (x.inPath j * x.inHolonomy j * (x.inPath j)⁻¹) * x.outPath 0)
      fun k => (x.outPath 0)⁻¹ * x.outPath k.succ),
    fun k => x.outHolonomy k.succ)

/-- A reduced connection, with constant paths to the incoming circles. -/
def expand (y : SurfaceConnection G g p m) : BasedConnection G g p m where
  handle s := y.transport (.inl s)
  inPath _ := 1
  inHolonomy j := y.transport (.inr (.inl j))
  outPath := SurfacePresentation.outPath y
  outHolonomy := SurfacePresentation.outHolonomy y
  relation := by
    rw [List.ofFn_succ, List.prod_cons]
    simp only [outPath_zero, outPath_succ, outHolonomy_succ, one_mul, inv_one, mul_one]
    rw [← mul_assoc]
    exact y.relation

theorem reduce_expand (y : SurfaceConnection G g p m) : reduce (expand y) = y := by
  refine connection_ext (fun s => ?_) (fun j => ?_) (fun i => ?_) fun k => rfl
  · change 1⁻¹ * y.transport (.inl s) * 1 = _
    simp
  · change 1⁻¹ * (1 * y.transport (.inr (.inl j)) * 1⁻¹) * 1 = _
    simp
  · induction i using Fin.cases with
    | zero => rfl
    | succ k =>
      change 1⁻¹ * y.transport (.inr (.inr k)) = y.transport (.inr (.inr k))
      simp

/-- Reduction keeps the holonomies of all the outgoing circles. -/
theorem outHolonomy_reduce (x : BasedConnection G g p m) (i : Fin (m + 1)) :
    SurfacePresentation.outHolonomy (reduce x) i = x.outHolonomy i := by
  induction i using Fin.cases with
  | succ k => rfl
  | zero =>
    have hl : ∀ {n} (f : Fin n → G),
        (List.ofFn fun j => (x.outPath 0)⁻¹ * f j * x.outPath 0).prod =
          (x.outPath 0)⁻¹ * (List.ofFn f).prod * x.outPath 0 := fun f => by
      have h := map_list_prod (MulAut.conj (x.outPath 0)⁻¹) (List.ofFn f)
      simp only [List.map_ofFn, Function.comp_def, MulAut.conj_apply, inv_inv] at h
      exact h.symm
    have h₁ : ∀ a b h : G, h⁻¹ * a * h * (h⁻¹ * b * h) * (h⁻¹ * a⁻¹ * h) * (h⁻¹ * b⁻¹ * h) =
        h⁻¹ * (a * b * a⁻¹ * b⁻¹) * h := fun a b h => by group
    have h₂ : ∀ c h : G, (h⁻¹ * c * h)⁻¹ = h⁻¹ * c⁻¹ * h := fun c h => by group
    have h₃ : ∀ a d h : G, h⁻¹ * a * d * (h⁻¹ * a)⁻¹ = h⁻¹ * (a * d * a⁻¹) * h :=
      fun a d h => by group
    change (reduce x).headHolonomy = _
    simp only [SurfaceConnection.headHolonomy, SurfaceConnection.transport,
      SurfaceConnection.tailHolonomy, reduce, Sum.elim_inl, Sum.elim_inr, h₁, h₂, h₃, hl]
    have hd : ∀ A B C e d : G, A * B * (e * d * e⁻¹ * C) = 1 →
        (e⁻¹ * A * e * (e⁻¹ * B * e))⁻¹ * (e⁻¹ * C⁻¹ * e) = d := fun A B C e d h => by
      have hC : C = (e * d * e⁻¹)⁻¹ * (A * B)⁻¹ :=
        eq_inv_mul_of_mul_eq (eq_inv_of_mul_eq_one_right h)
      rw [hC]; group
    have hr := x.relation
    rw [List.ofFn_succ (f := fun i => x.outPath i * x.outHolonomy i * (x.outPath i)⁻¹),
      List.prod_cons] at hr
    exact hd _ _ _ _ _ hr

/-- The incoming holonomies change by the gauge transformation that was used up. -/
theorem transport_in_reduce (x : BasedConnection G g p m) (j : Fin p) :
    (reduce x).transport (.inr (.inl j)) =
      ((x.outPath 0)⁻¹ * x.inPath j) * x.inHolonomy j * ((x.outPath 0)⁻¹ * x.inPath j)⁻¹ := by
  change (x.outPath 0)⁻¹ * (x.inPath j * x.inHolonomy j * (x.inPath j)⁻¹) * x.outPath 0 = _
  group

theorem reduce_smul (u : G × (Fin p → G) × (Fin (m + 1) → G)) (x : BasedConnection G g p m) :
    reduce (u • x) = u.2.2 • reduce x := by
  refine connection_ext (fun s => ?_) (fun j => ?_) (fun i => ?_) fun k => rfl
  · change (u.1 * x.outPath 0 * (u.2.2 0)⁻¹)⁻¹ * (u.1 * x.handle s * u.1⁻¹) *
      (u.1 * x.outPath 0 * (u.2.2 0)⁻¹) =
      u.2.2 0 * ((x.outPath 0)⁻¹ * x.handle s * x.outPath 0) * (u.2.2 0)⁻¹
    group
  · change (u.1 * x.outPath 0 * (u.2.2 0)⁻¹)⁻¹ * (u.1 * x.inPath j * (u.2.1 j)⁻¹ *
      (u.2.1 j * x.inHolonomy j * (u.2.1 j)⁻¹) * (u.1 * x.inPath j * (u.2.1 j)⁻¹)⁻¹) *
      (u.1 * x.outPath 0 * (u.2.2 0)⁻¹) =
      u.2.2 0 * ((x.outPath 0)⁻¹ * (x.inPath j * x.inHolonomy j * (x.inPath j)⁻¹) * x.outPath 0) *
        (u.2.2 0)⁻¹
    group
  · induction i using Fin.cases with
    | zero => simp
    | succ k =>
      change (u.1 * x.outPath 0 * (u.2.2 0)⁻¹)⁻¹ * (u.1 * x.outPath k.succ * (u.2.2 k.succ)⁻¹) =
        u.2.2 0 * ((x.outPath 0)⁻¹ * x.outPath k.succ) * (u.2.2 k.succ)⁻¹
      group

/-- **The choices are harmless.** A gauge transformation between reductions lifts to exactly one
between full connections: together with `reduce_expand` the groupoids are equivalent. -/
theorem existsUnique_smul {x y : BasedConnection G g p m} {w : Fin (m + 1) → G}
    (h : w • reduce x = reduce y) :
    ∃! u : G × (Fin p → G) × (Fin (m + 1) → G), u.2.2 = w ∧ u • x = y := by
  set z := y.outPath 0 * w 0 * (x.outPath 0)⁻¹ with hz
  set v : Fin p → G := fun j => (y.inPath j)⁻¹ * z * x.inPath j with hv
  have hh : ∀ s, w 0 * ((x.outPath 0)⁻¹ * x.handle s * x.outPath 0) * (w 0)⁻¹ =
      (y.outPath 0)⁻¹ * y.handle s * y.outPath 0 :=
    fun s => congrArg (fun c : SurfaceConnection G g p m => c.transport (.inl s)) h
  have hc : ∀ j, w 0 * ((x.outPath 0)⁻¹ * (x.inPath j * x.inHolonomy j * (x.inPath j)⁻¹) *
      x.outPath 0) * (w 0)⁻¹ =
      (y.outPath 0)⁻¹ * (y.inPath j * y.inHolonomy j * (y.inPath j)⁻¹) * y.outPath 0 :=
    fun j => congrArg (fun c : SurfaceConnection G g p m => c.transport (.inr (.inl j))) h
  have hp : ∀ k : Fin m, w 0 * ((x.outPath 0)⁻¹ * x.outPath k.succ) * (w k.succ)⁻¹ =
      (y.outPath 0)⁻¹ * y.outPath k.succ :=
    fun k => congrArg (fun c : SurfaceConnection G g p m => c.transport (.inr (.inr k))) h
  refine ⟨(z, v, w), ⟨rfl, ext' (funext fun s => ?_) (funext fun j => ?_) (funext fun j => ?_)
    (funext fun i => ?_) (funext fun i => ?_)⟩, ?_⟩
  · calc z * x.handle s * z⁻¹ = y.outPath 0 *
          (w 0 * ((x.outPath 0)⁻¹ * x.handle s * x.outPath 0) * (w 0)⁻¹) * (y.outPath 0)⁻¹ := by
            rw [hz]; group
      _ = y.handle s := by rw [hh]; group
  · change z * x.inPath j * (v j)⁻¹ = _
    rw [hv]; group
  · calc v j * x.inHolonomy j * (v j)⁻¹ = (y.inPath j)⁻¹ * (y.outPath 0 * (w 0 *
          ((x.outPath 0)⁻¹ * (x.inPath j * x.inHolonomy j * (x.inPath j)⁻¹) * x.outPath 0) *
          (w 0)⁻¹) * (y.outPath 0)⁻¹) * y.inPath j := by rw [hv, hz]; group
      _ = y.inHolonomy j := by rw [hc]; group
  · induction i using Fin.cases with
    | zero =>
      change z * x.outPath 0 * (w 0)⁻¹ = _
      rw [hz]; group
    | succ k =>
      calc z * x.outPath k.succ * (w k.succ)⁻¹ = y.outPath 0 *
            (w 0 * ((x.outPath 0)⁻¹ * x.outPath k.succ) * (w k.succ)⁻¹) := by rw [hz]; group
        _ = y.outPath k.succ := by rw [hp]; group
  · change w i * x.outHolonomy i * (w i)⁻¹ = y.outHolonomy i
    rw [← outHolonomy_reduce x, ← outHolonomy_reduce y, ← h, outHolonomy_smul]
  · rintro ⟨z', v', w'⟩ ⟨rfl, h'⟩
    have e₁ : z' * x.outPath 0 * (w' 0)⁻¹ = y.outPath 0 :=
      congrArg (fun c : BasedConnection G g p m => c.outPath 0) h'
    have e₂ : ∀ j, z' * x.inPath j * (v' j)⁻¹ = y.inPath j :=
      fun j => congrArg (fun c : BasedConnection G g p m => c.inPath j) h'
    have ez : z' = z := by rw [hz, ← e₁]; group
    refine Prod.ext ez (Prod.ext (funext fun j => ?_) rfl)
    change v' j = (y.inPath j)⁻¹ * z * x.inPath j
    rw [← ez, ← e₂ j]
    group

end BasedConnection

/-- Capping the first outgoing circle by a disc leaves the relation without it; for a closed
surface it is that of the product of the commutators. -/
theorem headHolonomy_eq_one_iff (x : SurfaceConnection G g p m) :
    x.headHolonomy = 1 ↔ handleProd (fun s => x.transport (.inl s)) *
      (List.ofFn fun j => (x.transport (.inr (.inl j)))⁻¹).prod *
      (List.ofFn fun k : Fin m => x.transport (.inr (.inr k)) * x.tailHolonomy k *
        (x.transport (.inr (.inr k)))⁻¹).prod = 1 := by
  refine ⟨fun h => by simpa [h, handleProd] using x.relation, fun h => ?_⟩
  rw [SurfaceConnection.headHolonomy, ← mul_inv_rev, inv_eq_one, mul_eq_one_comm]
  exact h

end QuantisationTheory.SurfacePresentation

end
