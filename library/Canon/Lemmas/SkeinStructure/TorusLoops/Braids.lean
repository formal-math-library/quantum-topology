/-
Toroidal closed braids as functions of a braid and an axis.
-/
import Canon.Lemmas.SkeinStructure.TorusLoops.Basic
import Canon.Lemmas.Braid.ClosedBraid.WordMoves

/-!
# Toroidal closures of braids

A braid and a slot fixed by its permutation, the axis, give a link in the thickened torus: the
toroidal closed braid of any word of the braid.  It is unchanged by conjugation, the axis being
carried along by the conjugating braid.

## Main definitions

* `SkeinStructure.TorusLoops.braidClass β o`: the class of the toroidal closure, if `o` is fixed.
* `SkeinStructure.TorusLoops.closure a z δ o β`: its value in the skein of the thickened torus,
  `0` if `o` is not fixed.

## Main results

* `SkeinStructure.TorusLoops.braidClass_mk`: it is the class of the loop of any word.
* `SkeinStructure.TorusLoops.closure_mul_comm`: the closure of a product does not depend on the
  order.
-/

noncomputable section

namespace SkeinStructure.TorusLoops

open Braid Braid.ClosedBraid Skein
open scoped Manifold ContDiff

variable {n : ℕ}

/-- The isotopy classes of framed oriented links of the thickened torus. -/
abbrev TorusLinkClass : Type _ :=
  OrientedLinkClass (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)

/-- The class of the toroidal closed braid of a word with the axis `o`, if the word fixes `o`. -/
def wordAxisClass (w : List (Fin (n - 1) × Bool)) (o : Fin n) : Option TorusLinkClass :=
  if h : strandPerm w o = o then some (torusClass (isConfLoop_strandPos w) h) else none

/-- Two words whose loops are homotopic have the same classes. -/
theorem wordAxisClass_congr {w w' : List (Fin (n - 1) × Bool)}
    (hp : strandPerm w' = strandPerm w)
    (hh : ConfHomotopic (strandPerm w) (fun k θ => (strandPos w k θ).1)
      (fun k θ => (strandPos w k θ).2) (fun k θ => (strandPos w' k θ).1)
      (fun k θ => (strandPos w' k θ).2)) (o : Fin n) :
    wordAxisClass w o = wordAxisClass w' o := by
  simp only [wordAxisClass]
  by_cases h : strandPerm w o = o
  · have h' : strandPerm w' o = o := by rw [hp]; exact h
    have h'' := isConfLoop_strandPos w'
    rw [hp] at h''
    rw [dif_pos h, dif_pos h', torusClass_eq_of_confHomotopic hh (isConfLoop_strandPos w) h'' h]
    refine congrArg some ?_
    simpa using (torusClass_relabel h'' h (Equiv.refl _) (isConfLoop_strandPos w') (by
      simpa using h')).symm
  · rw [dif_neg h, dif_neg (by rw [hp]; exact h)]

/-- A change of a layered end of the word. -/
theorem wordAxisClass_append (u : List (Fin (n - 1) × Bool)) {x y : List (Fin (n - 1) × Bool)}
    {ρ : Fin n → ℤ} (hx : StrictLayered x ρ) (hy : StrictLayered y ρ)
    (hperm : strandPerm x = strandPerm y) (o : Fin n) :
    wordAxisClass (u ++ x) o = wordAxisClass (u ++ y) o :=
  wordAxisClass_congr (by rw [strandPerm_append, strandPerm_append, hperm])
    (confHomotopic_strandPos_append u hx hy hperm) o

/-- Moving the first letter to the end carries the axis along by its transposition. -/
theorem wordAxisClass_rotate (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (o : Fin n) :
    wordAxisClass (x :: w) o = wordAxisClass (w ++ [x]) (BraidGroup.adjSwap n x.1 o) := by
  set e : Fin n ≃ Fin n := BraidGroup.adjSwap n x.1 with he
  have hee : ∀ k, e (e k) = k := adjSwap_adjSwap x.1
  have hfix : strandPerm (w ++ [x]) (e o) = e o ↔ strandPerm (x :: w) o = o := by
    rw [strandPerm_append_singleton, strandPerm_cons]
    exact e.injective.eq_iff
  have hφ : ContDiff ℝ ∞ fun θ : ℝ => θ + 2 * Real.pi / (w.length + 1) :=
    contDiff_id.add contDiff_const
  have hh := ConfHomotopic.comp_reparam (isConfLoop_strandPos (x :: w)) hφ (fun θ => by ring)
  have e1 : ∀ k θ, strandPos (w ++ [x]) k θ =
      strandPos (x :: w) (e.symm k) (θ + 2 * Real.pi / (w.length + 1)) := fun k θ => by
    rw [strandPos_append_singleton x w, show e.symm k = e k by
      rw [Equiv.symm_apply_eq, hee]]
  have h' := isConfLoop_strandPos (w ++ [x])
  simp only [e1] at h'
  simp only [wordAxisClass]
  by_cases h : strandPerm (x :: w) o = o
  · rw [dif_pos h, dif_pos (hfix.2 h),
      torusClass_eq_of_confHomotopic hh (isConfLoop_strandPos (x :: w)) hh.isConfLoop_right h]
    refine congrArg some ((torusClass_relabel hh.isConfLoop_right h e h' (hfix.2 h)).symm.trans ?_)
    congr 1 <;> funext k θ <;> rw [e1]
  · rw [dif_neg h, dif_neg fun h' => h (hfix.1 h')]

/-- A cyclic rotation of a word carries the axis along by the permutation of the moved part. -/
theorem wordAxisClass_append_comm (u v : List (Fin (n - 1) × Bool)) (o : Fin n) :
    wordAxisClass (u ++ v) o = wordAxisClass (v ++ u) (strandPerm u o) := by
  induction u generalizing v o with
  | nil => simp
  | cons x u ih =>
    rw [List.cons_append, wordAxisClass_rotate, List.append_assoc, ih (v ++ [x]),
      List.append_assoc, List.singleton_append, strandPerm_cons, Equiv.Perm.mul_apply]

/-- A change of a layered piece anywhere in a word. -/
theorem wordAxisClass_replace (u v : List (Fin (n - 1) × Bool))
    {x y : List (Fin (n - 1) × Bool)} {ρ : Fin n → ℤ} (hx : StrictLayered x ρ)
    (hy : StrictLayered y ρ) (hperm : strandPerm x = strandPerm y) (o : Fin n) :
    wordAxisClass (u ++ x ++ v) o = wordAxisClass (u ++ y ++ v) o := by
  rw [wordAxisClass_append_comm (u ++ x) v, wordAxisClass_append_comm (u ++ y) v,
    strandPerm_append, strandPerm_append, hperm, ← List.append_assoc, ← List.append_assoc,
    wordAxisClass_append (v ++ u) hx hy hperm]

/-- The classes of the toroidal closures descend to the free group. -/
def freeAxisClass : FreeGroup (Fin (n - 1)) → Fin n → Option TorusLinkClass :=
  Quot.lift wordAxisClass fun L L' h => by
    cases h with
    | @not u v i b =>
      funext o
      have h := wordAxisClass_replace u v (strictLayered_cancel i b) (strictLayered_nil _)
        (strandPerm_cancel i b) o
      simpa using h

/-- The value on the class of a word. -/
theorem freeAxisClass_mk (w : List (Fin (n - 1) × Bool)) :
    freeAxisClass (FreeGroup.mk w) = wordAxisClass w :=
  rfl

/-- The elements which may be inserted anywhere without changing the closures form a normal
subgroup. -/
def axisKernel : Subgroup (FreeGroup (Fin (n - 1))) where
  carrier := {x | ∀ g h, freeAxisClass (g * x * h) = freeAxisClass (g * h)}
  one_mem' := fun g h => by rw [mul_one]
  mul_mem' := fun {x y} hx hy g h => by rw [← mul_assoc, hy (g * x) h, hx g h]
  inv_mem' := fun {x} hx g h => by rw [← hx (g * x⁻¹) h, inv_mul_cancel_right]

/-- The subgroup is normal. -/
theorem axisKernel_normal : (axisKernel (n := n)).Normal :=
  ⟨fun x hx k g h => by
    have := hx (g * k) (k⁻¹ * h)
    simpa only [mul_assoc, mul_inv_cancel_left] using this⟩

/-- If `x` may be replaced by `y` anywhere then `x y⁻¹` is in the subgroup. -/
theorem mul_inv_mem_axisKernel {x y : FreeGroup (Fin (n - 1))}
    (h : ∀ g k, freeAxisClass (g * x * k) = freeAxisClass (g * y * k)) :
    x * y⁻¹ ∈ axisKernel := fun g k => by
  rw [← mul_assoc, mul_assoc _ y⁻¹ k, h g (y⁻¹ * k)]
  simp [mul_assoc]

/-- Two words of one braid have the same classes. -/
theorem wordAxisClass_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    wordAxisClass w = wordAxisClass w' := by
  have key : ∀ (x y : List (Fin (n - 1) × Bool)) (ρ : Fin n → ℤ), StrictLayered x ρ →
      StrictLayered y ρ → strandPerm x = strandPerm y →
      ∀ g k, freeAxisClass (g * FreeGroup.mk x * k) =
        freeAxisClass (g * FreeGroup.mk y * k) := by
    intro x y ρ hx hy hp g k
    induction g using Quot.inductionOn with
    | _ u =>
      induction k using Quot.inductionOn with
      | _ v =>
        simp only [FreeGroup.quot_mk_eq_mk, FreeGroup.mul_mk, freeAxisClass_mk]
        exact funext fun o => wordAxisClass_replace u v hx hy hp o
  have hrel : artinRelators n ⊆
      ((axisKernel (n := n) : Subgroup _) : Set (FreeGroup (Fin (n - 1)))) := by
    rintro r (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · refine mul_inv_mem_axisKernel fun g k => ?_
      simpa [FreeGroup.of, FreeGroup.mul_mk] using
        key _ _ _ (strictLayered_far hij) (strictLayered_far' hij) (strandPerm_far hij) g k
    · refine mul_inv_mem_axisKernel fun g k => ?_
      simpa [FreeGroup.of, FreeGroup.mul_mk] using
        key _ _ _ (strictLayered_braid hij) (strictLayered_braid' hij) (strandPerm_braid hij) g k
  have := axisKernel_normal (n := n)
  have hmem : (FreeGroup.mk w)⁻¹ * FreeGroup.mk w' ∈
      Subgroup.normalClosure (artinRelators n) := by
    rw [← PresentedGroup.mk_eq_one_iff]
    have h' : PresentedGroup.mk (artinRelators n) (FreeGroup.mk w) =
        PresentedGroup.mk (artinRelators n) (FreeGroup.mk w') := h
    rw [map_mul, map_inv, h', inv_mul_cancel]
  have hk := Subgroup.normalClosure_le_normal hrel hmem (FreeGroup.mk w) 1
  rw [mul_inv_cancel_left, mul_one, mul_one, freeAxisClass_mk, freeAxisClass_mk] at hk
  exact hk.symm

/-- The class of the toroidal closure of a braid with the axis `o`, if the braid fixes `o`. -/
def braidClass (β : BraidGroup n) (o : Fin n) : Option TorusLinkClass :=
  wordAxisClass (Homfly.LoopBands.exists_word β).choose o

/-- The class of a braid is that of any of its words. -/
theorem braidClass_mk (w : List (Fin (n - 1) × Bool)) :
    braidClass (BraidGroup.mk n (FreeGroup.mk w)) = wordAxisClass w :=
  wordAxisClass_eq_of_mk_eq (Homfly.LoopBands.exists_word _).choose_spec

/-- The permutation of a word of a braid that fixes the axis fixes it. -/
theorem strandPerm_apply_eq_self {w : List (Fin (n - 1) × Bool)} {o : Fin n}
    (h : BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)) o = o) : strandPerm w o = o := by
  rw [strandPerm_eq_toPerm_inv]
  exact Equiv.Perm.inv_eq_iff_eq.2 h.symm

/-- The class of a product: the order of the factors may be exchanged, the axis following the
first factor. -/
theorem braidClass_mul_comm (β γ : BraidGroup n) (o : Fin n) :
    braidClass (β * γ) o = braidClass (γ * β) ((BraidGroup.toPerm n β)⁻¹ o) := by
  obtain ⟨u, rfl⟩ := Homfly.LoopBands.exists_word β
  obtain ⟨v, rfl⟩ := Homfly.LoopBands.exists_word γ
  rw [← map_mul, ← map_mul, FreeGroup.mul_mk, FreeGroup.mul_mk, braidClass_mk, braidClass_mk,
    ← strandPerm_eq_toPerm_inv]
  exact wordAxisClass_append_comm u v o

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The value in the skein of the thickened torus of the toroidal closure of a braid with the
axis `o`; it is `0` if the braid does not fix `o`. -/
def closure (o : Fin n) (β : BraidGroup n) :
    Homfly.FramedSkeinAlgebra Surface.torusOrientation a z δ :=
  (braidClass β o).elim 0 fun C => Submodule.Quotient.mk (Finsupp.single C 1)

/-- The closure of a product with a factor fixing the axis does not depend on the order. -/
theorem closure_mul_comm {o : Fin n} {β : BraidGroup n} (γ : BraidGroup n)
    (hβ : BraidGroup.toPerm n β o = o) :
    closure a z δ o (β * γ) = closure a z δ o (γ * β) := by
  rw [closure, closure, braidClass_mul_comm β γ o, Equiv.Perm.inv_eq_iff_eq.2 hβ.symm]

/-- The closure of a word fixing the axis is the class of the bands of its loop. -/
theorem closure_mk {w : List (Fin (n - 1) × Bool)} {o : Fin n} (h : strandPerm w o = o) {ε : ℝ}
    (hε : IsTorusWidth o (fun k θ => (strandPos w k θ).1) (fun k θ => (strandPos w k θ).2) ε) :
    closure a z δ o (BraidGroup.mk n (FreeGroup.mk w)) =
      Homfly.FramedSkein.mk _ a z δ _
        (isBandFamily (isConfLoop_strandPos w) h hε (isAxisBase_axisCycleMin h)) := by
  rw [closure, braidClass_mk, wordAxisClass, dif_pos h, ← mk_eq_torusClass _ h hε]
  rfl

end SkeinStructure.TorusLoops
