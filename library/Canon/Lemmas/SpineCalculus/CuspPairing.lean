/-
The intersection pairing of corner weights on closed dart surfaces.
-/
import Canon.Lemmas.ThreeDIndex.Homology.DartSurface
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The intersection pairing on dart surfaces

An integer weight on the darts of a triangulated oriented surface gives every side of every
triangle a flux, the difference of the weights at its two ends.  The weight is closed when glued
sides have opposite fluxes; closed weights stand for cycles of the dual cell structure.  The
pairing of two weights sums, over the darts, the product of the first weight and the flux of the
second at the opposite side.

The pairing is alternating, it annihilates functions of vertices and of triangles, and its values
on closed weights are even.  Half of it is unimodular modulo these functions: this is Poincaré
duality, proved by reading the jumps of a closed weight across the sides as a cycle of sides.

## Main results

* `SpineCalculus.cuspPairing_comm`: the pairing is alternating.
* `SpineCalculus.two_dvd_cuspPairing`: it is even on closed weights.
* `SpineCalculus.exists_eq_add_of_cuspPairing_eq_zero`: it is non-degenerate.
* `SpineCalculus.exists_cuspPairing_eq_two_mul`: half of it is unimodular.
-/

noncomputable section

open Finset TuraevViro

namespace SpineCalculus

/-- Integer functions with zero sum on every fibre of `c` lie in a submodule that contains the
differences of two points of one fibre. -/
theorem mem_of_fiber_sum_eq_zero {α γ : Type*} [Fintype α] [DecidableEq α]
    (c : α → γ) (S : Submodule ℤ (α → ℤ))
    (hS : ∀ x y, c x = c y → Pi.single x (1 : ℤ) - Pi.single y 1 ∈ S) {g : α → ℤ}
    [DecidableEq γ] (hg : ∀ y, ∑ x with c x = c y, g x = 0) : g ∈ S := by
  classical
  have hr : ∀ x, ∃ y, c y = c x := fun x => ⟨x, rfl⟩
  let r : γ → α → α := fun z x => if h : ∃ y, c y = z then h.choose else x
  have hrc : ∀ x, c (r (c x) x) = c x := fun x => by
    simp only [r, dif_pos (hr x)]
    exact (hr x).choose_spec
  have hconst : ∀ x y, c x = c y → r (c x) x = r (c y) y := fun x y h => by
    simp only [r, dif_pos (hr x), dif_pos (hr y)]
    congr 1
    rw [h]
  have key : g = ∑ x, g x • (Pi.single x (1 : ℤ) - Pi.single (r (c x) x) 1) := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    rw [← sum_filter]
    by_cases hz : ∃ x, z = r (c x) x
    · obtain ⟨x, rfl⟩ := hz
      rw [filter_congr (q := fun y => c y = c x) fun y _ =>
        ⟨fun e => ((congrArg c e).trans (hrc y)).symm.trans (hrc x), fun e => (hconst y x e).symm⟩,
        hg, sub_zero]
    · rw [filter_false_of_mem fun x _ hx => hz ⟨x, hx⟩, sum_empty, sub_zero]
  rw [key]
  exact sum_mem fun x _ => S.smul_mem _ (hS _ _ (hrc x).symm)

variable {D Δ V : Type*} (K : DartSurface D Δ V)

/-- The flux of corner weights through the side opposite to each dart: the weight at its first end
less the weight at its second end. -/
def sideFluxMap : (D → ℤ) →ₗ[ℤ] D → ℤ :=
  LinearMap.funLeft ℤ ℤ K.next - LinearMap.funLeft ℤ ℤ fun s => K.next (K.next s)

/-- The flux is the difference of the weights at the two ends of the side. -/
theorem sideFluxMap_apply (w : D → ℤ) (s : D) :
    sideFluxMap K w s = w (K.next s) - w (K.next (K.next s)) :=
  rfl

/-- The closed weights: glued sides have opposite fluxes. -/
def closedWeights : Submodule ℤ (D → ℤ) :=
  LinearMap.ker ((LinearMap.funLeft ℤ ℤ K.glue).comp (sideFluxMap K) + sideFluxMap K)

/-- A weight is closed when glued sides have opposite fluxes. -/
theorem mem_closedWeights_iff {w : D → ℤ} :
    w ∈ closedWeights K ↔ ∀ s, sideFluxMap K w (K.glue s) = -sideFluxMap K w s := by
  simp [closedWeights, funext_iff, eq_neg_iff_add_eq_zero]

variable {K}

/-- The first end of the glued side is the second end of the side. -/
theorem vert_next_glue (s : D) : K.vert (K.next (K.glue s)) = K.vert (K.next (K.next s)) := by
  have := K.vert_glue (K.glue s)
  rw [K.glue_glue] at this
  exact this.symm

/-- Functions of the vertices are closed weights. -/
theorem comp_vert_mem_closedWeights (u : V → ℤ) : (fun s => u (K.vert s)) ∈ closedWeights K :=
  (mem_closedWeights_iff K).2 fun s => by
    simp only [sideFluxMap_apply, vert_next_glue, K.vert_glue]
    ring

/-- Functions of the triangles have no flux. -/
theorem sideFluxMap_comp_tri (κ : Δ → ℤ) : sideFluxMap K (fun s => κ (K.tri s)) = 0 := by
  funext s
  simp [sideFluxMap_apply, K.tri_next]

/-- Functions of the triangles are closed weights. -/
theorem comp_tri_mem_closedWeights (κ : Δ → ℤ) : (fun s => κ (K.tri s)) ∈ closedWeights K :=
  (mem_closedWeights_iff K).2 fun s => by simp [sideFluxMap_comp_tri]

/-- The three fluxes out of a triangle sum to zero. -/
theorem sideFluxMap_sum (w : D → ℤ) (s : D) :
    sideFluxMap K w s + sideFluxMap K w (K.next s) + sideFluxMap K w (K.next (K.next s)) = 0 := by
  simp only [sideFluxMap_apply, K.next_three]
  ring

variable (K) in
/-- The jump of corner weights across the side opposite to a dart: the weight at its first end
less the weight at the same end in the glued triangle. -/
def jumpMap : (D → ℤ) →ₗ[ℤ] D → ℤ :=
  LinearMap.funLeft ℤ ℤ K.next - LinearMap.funLeft ℤ ℤ fun s => K.next (K.next (K.glue s))

/-- The jump is the difference of the weights at the first end on the two sides. -/
theorem jumpMap_apply (w : D → ℤ) (s : D) :
    jumpMap K w s = w (K.next s) - w (K.next (K.next (K.glue s))) :=
  rfl

/-- The jumps of closed weights are opposite on glued sides. -/
theorem jumpMap_glue {w : D → ℤ} (hw : w ∈ closedWeights K) (s : D) :
    jumpMap K w (K.glue s) = -jumpMap K w s := by
  have := (mem_closedWeights_iff K).1 hw s
  simp only [sideFluxMap_apply] at this
  simp only [jumpMap_apply, K.glue_glue]
  linarith

variable (K) in
/-- The next dart at the same vertex. -/
def rotate : Equiv.Perm D :=
  ((K.next.trans K.next).trans (Function.Involutive.toPerm K.glue K.glue_glue)).trans
    (K.next.trans K.next)

/-- Turning around a vertex crosses the side before the dart. -/
theorem rotate_apply (x : D) : rotate K x = K.next (K.next (K.glue (K.next (K.next x)))) :=
  rfl

/-- Turning around a vertex keeps the vertex. -/
theorem vert_rotate (x : D) : K.vert (rotate K x) = K.vert x := by
  rw [rotate_apply, K.vert_glue, K.next_three]

/-- The jump at the side before a dart is the difference to the next dart at its vertex. -/
theorem jumpMap_next_next (w : D → ℤ) (x : D) :
    jumpMap K w (K.next (K.next x)) = w x - w (rotate K x) := by
  simp only [jumpMap_apply, rotate_apply, K.next_three]

/-- The darts that turning around vertices carries to each other have one vertex. -/
theorem vert_eq_of_eqvGen {x y : D}
    (h : Relation.EqvGen (fun x y => y = K.next (K.next (K.glue (K.next (K.next x))))) x y) :
    K.vert x = K.vert y := by
  induction h with
  | rel x y hxy => rw [hxy]; exact (vert_rotate x).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A weight without jumps is a function of the vertices. -/
theorem exists_comp_vert_eq_of_jumpMap_eq_zero {w : D → ℤ} (hw : jumpMap K w = 0) :
    ∃ u : V → ℤ, w = fun s => u (K.vert s) := by
  have key : ∀ a b, K.vert a = K.vert b → w a = w b := by
    intro a b hab
    have h := K.vert_connected a b hab
    induction h with
    | rel x y hxy =>
      have := jumpMap_next_next (K := K) w x
      rw [hw, Pi.zero_apply, rotate_apply, ← hxy] at this
      linarith
    | refl => rfl
    | symm x y h ih => exact (ih (vert_eq_of_eqvGen h)).symm
    | trans x y z h h' ih ih' =>
      exact (ih (vert_eq_of_eqvGen h)).trans (ih' (vert_eq_of_eqvGen h'))
  exact ⟨fun v => w (Function.surjInv K.vert_surjective v),
    funext fun s => (key _ s (Function.surjInv_eq K.vert_surjective _)).symm⟩

variable [Fintype D]

/-- A product of values invariant under gluing and values opposite on glued sides sums to zero. -/
theorem sum_mul_eq_zero {f φ : D → ℤ} (hf : ∀ s, f (K.glue s) = f s)
    (hφ : ∀ s, φ (K.glue s) = -φ s) : ∑ s, f s * φ s = 0 := by
  have h : ∑ s, f (K.glue s) * φ (K.glue s) = ∑ s, f s * φ s :=
    Equiv.sum_comp (Function.Involutive.toPerm K.glue K.glue_glue) fun s => f s * φ s
  simp only [hf, hφ, mul_neg, sum_neg_distrib] at h
  linarith

variable (K) in
/-- The pairing of two corner weights: the sum over the corners of the first weight times the flux
of the second through the opposite side.  On closed weights it is twice the intersection number
of the cycles, up to the sign of the orientation. -/
def cuspPairing : (D → ℤ) →ₗ[ℤ] (D → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun w w' => ∑ s, w s * sideFluxMap K w' s)
    (fun w v w' => by simp [add_mul, sum_add_distrib])
    (fun c w w' => by simp [mul_sum, mul_assoc])
    (fun w w' v' => by simp [mul_add, sum_add_distrib])
    (fun c w w' => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm])

/-- The pairing as a sum over the corners. -/
theorem cuspPairing_apply (w w' : D → ℤ) :
    cuspPairing K w w' = ∑ s, w s * sideFluxMap K w' s :=
  rfl

/-- The pairing is alternating. -/
theorem cuspPairing_comm (w w' : D → ℤ) : cuspPairing K w w' = -cuspPairing K w' w := by
  have hnn : ∀ s, K.next.symm s = K.next (K.next s) := fun s => by
    rw [Equiv.symm_apply_eq, K.next_three]
  have h : ∀ a b : D → ℤ,
      ∑ s, a s * b (K.next s) = ∑ s, b s * a (K.next (K.next s)) := fun a b => by
    rw [← Equiv.sum_comp K.next.symm fun s => a s * b (K.next s)]
    exact sum_congr rfl fun s _ => by rw [Equiv.apply_symm_apply, hnn, mul_comm]
  simp only [cuspPairing_apply, sideFluxMap_apply, mul_sub, sum_sub_distrib]
  rw [h w w', ← h w' w]
  ring

/-- Reindexing a sum by the next dart. -/
theorem sum_comp_next (F : D → ℤ) : ∑ s, F (K.next s) = ∑ s, F s :=
  Equiv.sum_comp K.next F

/-- Functions of the vertices pair to zero with closed weights. -/
theorem cuspPairing_comp_vert (u : V → ℤ) {w : D → ℤ} (hw : w ∈ closedWeights K) :
    cuspPairing K (fun s => u (K.vert s)) w = 0 := by
  have h0 := sum_mul_eq_zero (K := K)
    (f := fun s => u (K.vert (K.next s)) + u (K.vert (K.next (K.next s))))
    (fun s => by simp only [vert_next_glue, K.vert_glue]; ring) ((mem_closedWeights_iff K).1 hw)
  have h1 := sum_comp_next (K := K) fun s => u (K.vert (K.next (K.next s))) * sideFluxMap K w s
  have h1' := sum_comp_next (K := K) fun s => u (K.vert s) * sideFluxMap K w (K.next (K.next s))
  have h3 : ∑ s, u (K.vert s) * (sideFluxMap K w s + sideFluxMap K w (K.next s) +
      sideFluxMap K w (K.next (K.next s))) = 0 :=
    sum_eq_zero fun s _ => by rw [sideFluxMap_sum, mul_zero]
  simp only [K.next_three, mul_add, add_mul, sum_add_distrib] at h0 h1 h1' h3
  rw [cuspPairing_apply]
  linarith

/-- For a weight with jumps `k` the pairing with a closed weight is minus the sum over the sides
of the jump times the flux. -/
theorem cuspPairing_eq_neg_sum_jumpMap {w w' : D → ℤ} (hw' : w' ∈ closedWeights K) :
    cuspPairing K w w' = -∑ s, jumpMap K w s * sideFluxMap K w' s := by
  set φ := sideFluxMap K w' with hφ
  -- the sums over the three corners of each triangle
  have h1 : ∑ s, w s * φ (K.next (K.next s)) = ∑ s, w (K.next s) * φ s := by
    rw [← sum_comp_next (K := K) fun s => w s * φ (K.next (K.next s))]
    simp only [K.next_three]
  have h2 : ∑ s, w s * φ (K.next s) = ∑ s, w (K.next (K.next s)) * φ s := by
    rw [← sum_comp_next (K := K) fun s => w s * φ (K.next s),
      ← sum_comp_next (K := K) fun s => w (K.next s) * φ (K.next (K.next s))]
    simp only [K.next_three]
  have h3 : ∑ s, w s * (φ s + φ (K.next s) + φ (K.next (K.next s))) = 0 :=
    sum_eq_zero fun s _ => by rw [hφ, sideFluxMap_sum, mul_zero]
  simp only [mul_add, sum_add_distrib] at h3
  -- the difference of the two readings is invariant under gluing
  have hz := sum_mul_eq_zero (K := K)
    (f := fun s => w (K.next s) + w (K.next (K.next s)) - jumpMap K w s)
    (fun s => by simp only [jumpMap_apply, K.glue_glue]; ring)
    ((mem_closedWeights_iff K).1 hw')
  simp only [← hφ, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib] at hz
  rw [cuspPairing_apply]
  linarith

/-- The pairing of closed weights is even. -/
theorem two_dvd_cuspPairing {w w' : D → ℤ} (hw : w ∈ closedWeights K)
    (hw' : w' ∈ closedWeights K) : (2 : ℤ) ∣ cuspPairing K w w' := by
  rw [cuspPairing_eq_neg_sum_jumpMap hw', dvd_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  refine sum_involution (fun s _ => K.glue s) (fun s _ => ?_) (fun s _ _ => K.glue_ne s)
    (fun s _ => mem_univ _) fun s _ => K.glue_glue s
  rw [jumpMap_glue hw, (mem_closedWeights_iff K).1 hw', neg_mul_neg]
  exact CharTwo.add_self_eq_zero _

variable (K)

open Classical in
/-- The boundary of a chain of sides: each side runs from its second end to its first. -/
def sideBoundary : (D → ℤ) →ₗ[ℤ] V → ℤ :=
  Fintype.linearCombination ℤ fun s =>
    (Pi.single (K.vert (K.next s)) 1 - Pi.single (K.vert (K.next (K.next s))) 1 : V → ℤ)

/-- A chain less itself carried to the glued sides. -/
def antisymmetrize : (D → ℤ) →ₗ[ℤ] D → ℤ :=
  LinearMap.id - LinearMap.funLeft ℤ ℤ K.glue

omit [Fintype D] in
/-- The antisymmetrised chain on a side. -/
theorem antisymmetrize_apply (k : D → ℤ) (s : D) :
    antisymmetrize K k s = k s - k (K.glue s) :=
  rfl

variable {K}

open Classical in
/-- The value of the boundary at a vertex. -/
theorem sideBoundary_apply (k : D → ℤ) (v : V) :
    sideBoundary K k v =
      ∑ x with K.vert x = v, (k (K.next (K.next x)) - k (K.next x)) := by
  rw [sideBoundary, Fintype.linearCombination_apply, Finset.sum_apply, sum_sub_distrib]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply, mul_sub,
    sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_filter]
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [← sum_comp_next (K := K) fun x => if K.vert x = v then k (K.next (K.next x)) else 0]
    exact sum_congr rfl fun x _ => by simp only [K.next_three, eq_comm]
  · rw [← sum_comp_next (K := K) fun x => if K.vert x = v then k (K.next x) else 0,
      ← sum_comp_next (K := K) fun x =>
        if K.vert (K.next x) = v then k (K.next (K.next x)) else 0]
    exact sum_congr rfl fun x _ => by simp only [K.next_three, eq_comm]

/-- The boundary of the antisymmetrised chain is twice the boundary. -/
theorem sideBoundary_antisymmetrize (k : D → ℤ) :
    sideBoundary K (antisymmetrize K k) = (2 : ℤ) • sideBoundary K k := by
  classical
  funext v
  have h : sideBoundary K (fun s => k (K.glue s)) v = -sideBoundary K k v := by
    simp only [sideBoundary, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (Function.Involutive.toPerm K.glue K.glue_glue) _ _ fun s => ?_
    show _ = -(k (K.glue s) * ((Pi.single (K.vert (K.next (K.glue s))) (1 : ℤ) : V → ℤ) v -
      (Pi.single (K.vert (K.next (K.next (K.glue s)))) (1 : ℤ) : V → ℤ) v))
    rw [vert_next_glue, K.vert_glue]
    ring
  have : antisymmetrize K k = k - fun s => k (K.glue s) := rfl
  simp only [this, map_sub, Pi.sub_apply, h, Pi.smul_apply, smul_eq_mul]
  ring

/-- The jumps of closed weights form a cycle of sides. -/
theorem sideBoundary_jumpMap {w : D → ℤ} (hw : w ∈ closedWeights K) :
    sideBoundary K (jumpMap K w) = 0 := by
  classical
  funext v
  have hstep : ∀ x, jumpMap K w (K.next x) = w x - w ((rotate K).symm x) := by
    intro x
    have h1 := jumpMap_next_next (K := K) w ((rotate K).symm x)
    rw [Equiv.apply_symm_apply] at h1
    have h2 : K.next (K.next ((rotate K).symm x)) = K.glue (K.next x) := by
      have h3 := congrArg K.next (rotate_apply (K := K) ((rotate K).symm x))
      rw [Equiv.apply_symm_apply, K.next_three] at h3
      rw [h3, K.glue_glue]
    rw [h2, jumpMap_glue hw] at h1
    linarith
  rw [sideBoundary_apply, Pi.zero_apply]
  have hrot : ∀ F : D → ℤ, ∑ x with K.vert x = v, F (rotate K x) =
      ∑ x with K.vert x = v, F x := fun F => by
    refine sum_equiv (rotate K) (fun x => ?_) fun _ _ => rfl
    simp [vert_rotate]
  have hrot' : ∀ F : D → ℤ, ∑ x with K.vert x = v, F ((rotate K).symm x) =
      ∑ x with K.vert x = v, F x := fun F => by
    rw [← hrot fun x => F ((rotate K).symm x)]
    simp
  rw [sum_sub_distrib, sum_congr rfl fun x _ => jumpMap_next_next (K := K) w x,
    sum_congr rfl fun x _ => hstep x, sum_sub_distrib, sum_sub_distrib]
  rw [hrot w, hrot' w]
  ring

/-- Every cycle of sides, antisymmetrised, is the jump of a closed weight. -/
theorem exists_jumpMap_eq {k : D → ℤ} (hk : sideBoundary K k = 0) :
    ∃ w ∈ closedWeights K, jumpMap K w = antisymmetrize K k := by
  classical
  set a := antisymmetrize K k with ha
  have hanti : ∀ s, a (K.glue s) = -a s := fun s => by
    simp [ha, antisymmetrize_apply, K.glue_glue]
  let S : Submodule ℤ (D → ℤ) :=
    LinearMap.range (LinearMap.id - LinearMap.funLeft ℤ ℤ (rotate K))
  have hpair : ∀ x y, K.vert x = K.vert y → Pi.single x (1 : ℤ) - Pi.single y 1 ∈ S := by
    intro x y hxy
    have h := K.vert_connected x y hxy
    clear hxy
    induction h with
    | rel x y hxy =>
      subst hxy
      refine ⟨-Pi.single (rotate K x) 1, funext fun z => ?_⟩
      simp [← rotate_apply, Pi.single_apply, LinearMap.funLeft_apply]
      ring
    | refl x => simp
    | symm x y _ ih => simpa using S.neg_mem ih
    | trans x y z _ _ ih ih' => simpa using S.add_mem ih ih'
  have hsum : ∀ y, ∑ x with K.vert x = K.vert y, a (K.next (K.next x)) = 0 := by
    intro y
    have h2 : sideBoundary K a (K.vert y) = 0 := by
      rw [ha, sideBoundary_antisymmetrize, hk, smul_zero, Pi.zero_apply]
    rw [sideBoundary_apply, sum_sub_distrib] at h2
    have h4 : ∑ x with K.vert x = K.vert y, a (K.next x) =
        -∑ x with K.vert x = K.vert y, a (K.next (K.next x)) := by
      rw [← sum_neg_distrib]
      refine sum_equiv (rotate K).symm (fun x => ?_) fun x _ => ?_
      · simp only [mem_filter, mem_univ, true_and]
        rw [← vert_rotate ((rotate K).symm x), Equiv.apply_symm_apply]
      · have h3 := congrArg K.next (rotate_apply (K := K) ((rotate K).symm x))
        rw [Equiv.apply_symm_apply, K.next_three] at h3
        rw [h3, hanti]
    linarith
  obtain ⟨w, hw⟩ := mem_of_fiber_sum_eq_zero K.vert S hpair
    (g := fun x => a (K.next (K.next x))) hsum
  have hjump : jumpMap K w = a := funext fun s => by
    have := congrFun hw (K.next s)
    simp only [LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, LinearMap.funLeft_apply,
      K.next_three] at this
    rw [← this, ← jumpMap_next_next, K.next_three]
  refine ⟨w, (mem_closedWeights_iff K).2 fun s => ?_, hjump⟩
  have h1 := congrFun hjump s
  have h2 := congrFun hjump (K.glue s)
  have := hanti s
  simp only [jumpMap_apply, sideFluxMap_apply, K.glue_glue] at *
  linarith

/-- Every function of sides with zero sum in each triangle is the flux of a weight. -/
theorem exists_sideFluxMap_eq {φ : D → ℤ}
    (hφ : ∀ s, φ s + φ (K.next s) + φ (K.next (K.next s)) = 0) :
    ∃ w : D → ℤ, sideFluxMap K w = φ := by
  classical
  let S : Submodule ℤ (D → ℤ) :=
    LinearMap.range (sideFluxMap K)
  have hpair : ∀ x y, K.tri x = K.tri y → Pi.single x (1 : ℤ) - Pi.single y 1 ∈ S := by
    have h1 : ∀ x, Pi.single x (1 : ℤ) - Pi.single (K.next x) 1 ∈ S := fun x =>
      ⟨Pi.single (K.next (K.next x)) (-1), funext fun z => by
        simp only [sideFluxMap_apply, Pi.sub_apply, Pi.single_apply, K.next.injective.eq_iff]
        split_ifs <;> ring⟩
    intro x y hxy
    rcases K.eq_of_tri_eq x y hxy with rfl | rfl | rfl
    · simp
    · exact h1 x
    · simpa using S.add_mem (h1 x) (h1 (K.next x))
  refine mem_of_fiber_sum_eq_zero K.tri S hpair fun y => ?_
  have hne1 : y ≠ K.next y := (K.next_ne y).symm
  have hne2 : K.next y ≠ K.next (K.next y) := fun e => hne1 (K.next.injective e)
  have hne3 : y ≠ K.next (K.next y) := fun e => hne1 (by
    conv_rhs => rw [e, K.next_three])
  have : ({x | K.tri x = K.tri y} : Finset D) = {y, K.next y, K.next (K.next y)} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun h => K.eq_of_tri_eq y x h.symm, ?_⟩
    rintro (rfl | rfl | rfl) <;> simp [K.tri_next]
  rw [this, sum_insert (by simp [hne1, hne3]), sum_insert (by simp [hne2]), sum_singleton]
  linarith [hφ y]

/-- There is a linear choice of chains whose boundaries are the boundaries of given chains. -/
theorem exists_boundary_section :
    ∃ P : (V → ℤ) →ₗ[ℤ] D → ℤ, ∀ k, sideBoundary K (P (sideBoundary K k)) = sideBoundary K k := by
  classical
  have : Fintype V := Fintype.ofSurjective K.vert K.vert_surjective
  let adj : V → V → Prop := fun a b =>
    ∃ s, K.vert (K.next s) = a ∧ K.vert (K.next (K.next s)) = b
  let rep : V → V := fun v => (Quot.mk adj v).out
  have hrep : ∀ v, ∃ k, sideBoundary K k = Pi.single v (1 : ℤ) - Pi.single (rep v) 1 := by
    intro v
    have h := Quot.eqvGen_exact ((Quot.mk adj v).out_eq).symm
    change Relation.EqvGen adj v (rep v) at h
    generalize rep v = w at h ⊢
    induction h with
    | rel x y hxy =>
      obtain ⟨s, rfl, rfl⟩ := hxy
      exact ⟨Pi.single s 1, by
        rw [sideBoundary, Fintype.linearCombination_apply_single, one_smul]⟩
    | refl x => exact ⟨0, by simp⟩
    | symm x y _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨-k, by simp [hk]⟩
    | trans x y z _ _ ih ih' =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨k', hk'⟩ := ih'
      exact ⟨k + k', by simp [hk, hk']⟩
  choose P hP using hrep
  refine ⟨Fintype.linearCombination ℤ P, fun k => ?_⟩
  refine LinearMap.congr_fun (f := (sideBoundary K).comp
    ((Fintype.linearCombination ℤ P).comp (sideBoundary K))) (g := sideBoundary K) ?_ k
  refine LinearMap.pi_ext' fun s => LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single]
  have hbd : sideBoundary K (Pi.single s 1) =
      Pi.single (K.vert (K.next s)) 1 - Pi.single (K.vert (K.next (K.next s))) 1 := by
    rw [sideBoundary, Fintype.linearCombination_apply_single, one_smul]
  have hr : rep (K.vert (K.next s)) = rep (K.vert (K.next (K.next s))) :=
    congrArg Quot.out (Quot.sound ⟨s, rfl, rfl⟩)
  rw [hbd, map_sub, map_sub, Fintype.linearCombination_apply_single, one_smul,
    Fintype.linearCombination_apply_single, one_smul, hP, hP, hr]
  abel

/-- The pairing is non-degenerate: a closed weight that pairs to zero with all closed weights is
the sum of a function of the vertices and a function of the triangles. -/
theorem exists_eq_add_of_cuspPairing_eq_zero {w : D → ℤ} (hw : w ∈ closedWeights K)
    (h0 : ∀ w' ∈ closedWeights K, cuspPairing K w' w = 0) :
    ∃ (u : V → ℤ) (κ : Δ → ℤ), w = fun s => u (K.vert s) + κ (K.tri s) := by
  classical
  set φ := sideFluxMap K w with hφ
  -- the flux sums to zero along every cycle of sides
  have hcyc : ∀ k, sideBoundary K k = 0 → ∑ s, k s * φ s = 0 := fun k hk => by
    obtain ⟨w', hw', hj⟩ := exists_jumpMap_eq hk
    have h := h0 w' hw'
    rw [cuspPairing_eq_neg_sum_jumpMap hw, hj, neg_eq_zero] at h
    have h' := sum_mul_eq_zero (K := K) (f := fun s => k s + k (K.glue s))
      (fun s => by simp only [K.glue_glue]; ring) ((mem_closedWeights_iff K).1 hw)
    simp only [antisymmetrize_apply, ← hφ, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
      at h h'
    linarith
  obtain ⟨P, hP⟩ := exists_boundary_section (K := K)
  let u : V → ℤ := fun v => ∑ s, P (Pi.single v 1) s * φ s
  have hu : ∀ s, φ s = u (K.vert (K.next s)) - u (K.vert (K.next (K.next s))) := by
    intro s
    have h := hcyc (Pi.single s 1 - P (sideBoundary K (Pi.single s 1)))
      (by rw [map_sub, hP, sub_self])
    have hbd : sideBoundary K (Pi.single s 1) =
        Pi.single (K.vert (K.next s)) 1 - Pi.single (K.vert (K.next (K.next s))) 1 := by
      rw [sideBoundary, Fintype.linearCombination_apply_single, one_smul]
    rw [hbd, map_sub] at h
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, if_true] at h
    simp only [u]
    linarith
  set z : D → ℤ := fun s => w s - u (K.vert s) with hz
  have hz1 : ∀ s, z (K.next s) = z (K.next (K.next s)) := fun s => by
    have := hu s
    simp only [hφ, sideFluxMap_apply] at this
    simp only [hz]
    linarith
  have hz2 : ∀ s, z (K.next s) = z s := fun s => by
    have := hz1 (K.next s)
    rw [K.next_three] at this
    exact (hz1 s).trans this
  refine ⟨u, fun t => z (Function.surjInv K.tri_surjective t), funext fun s => ?_⟩
  have : z (Function.surjInv K.tri_surjective (K.tri s)) = z s := by
    rcases K.eq_of_tri_eq s _ (Function.surjInv_eq K.tri_surjective (K.tri s)).symm with e | e | e
      <;> rw [e]
    · exact hz2 s
    · exact (hz2 _).trans (hz2 s)
  show w s = u (K.vert s) + z (Function.surjInv K.tri_surjective (K.tri s))
  rw [this, hz]
  ring

/-- **Half of the pairing is unimodular:** every integral functional on closed weights that
vanishes on functions of the vertices and of the triangles is half the pairing with some closed
weight. -/
theorem exists_cuspPairing_eq_two_mul (ℓ : closedWeights K →ₗ[ℤ] ℤ)
    (hvert : ∀ u : V → ℤ, ℓ ⟨_, comp_vert_mem_closedWeights u⟩ = 0)
    (htri : ∀ κ : Δ → ℤ, ℓ ⟨_, comp_tri_mem_closedWeights κ⟩ = 0) :
    ∃ w ∈ closedWeights K, ∀ w' : closedWeights K, cuspPairing K w'.1 w = 2 * ℓ w' := by
  classical
  -- closed weights with the same jumps have the same value
  have huniq : ∀ a b : closedWeights K, jumpMap K a.1 = jumpMap K b.1 → ℓ a = ℓ b := fun a b h => by
    obtain ⟨u, hu⟩ := exists_comp_vert_eq_of_jumpMap_eq_zero (K := K) (w := a.1 - b.1)
      (by rw [map_sub, h, sub_self])
    rw [← sub_eq_zero, ← map_sub, ← hvert u]
    exact congrArg ℓ (Subtype.ext hu)
  obtain ⟨P, hP⟩ := exists_boundary_section (K := K)
  let q : (D → ℤ) →ₗ[ℤ] D → ℤ := LinearMap.id - P.comp (sideBoundary K)
  have hq : ∀ k, sideBoundary K (q k) = 0 := fun k => by simp [q, hP]
  have hW : ∀ k, ∃ x : closedWeights K, jumpMap K x.1 = antisymmetrize K (q k) := fun k => by
    obtain ⟨x, hx, he⟩ := exists_jumpMap_eq (hq k)
    exact ⟨⟨x, hx⟩, he⟩
  choose W hW using hW
  let Φ : (D → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun k => ℓ (W k)
      map_add' := fun k k' => by
        rw [← map_add]
        exact huniq _ _ (by rw [Submodule.coe_add, map_add, hW, hW, hW, map_add, map_add])
      map_smul' := fun c k => by
        rw [RingHom.id_apply, ← map_smul]
        exact huniq _ _ (by rw [Submodule.coe_smul, map_smul, hW, hW, map_smul, map_smul]) }
  let φ : D → ℤ := fun s => -Φ (Pi.single s 1)
  have hΦ : ∀ k, ∑ s, k s * φ s = -Φ k := fun k => by
    conv_rhs => rw [pi_eq_sum_univ' k]
    simp only [φ, map_sum, map_smul, smul_eq_mul, mul_neg, sum_neg_distrib]
  have hanti : ∀ s, φ (K.glue s) = -φ s := fun s => by
    have hbd : sideBoundary K (Pi.single s 1 + Pi.single (K.glue s) 1) = 0 := by
      rw [map_add, sideBoundary, Fintype.linearCombination_apply_single,
        Fintype.linearCombination_apply_single, vert_next_glue, K.vert_glue]
      simp
    have h1 : Φ (Pi.single s 1 + Pi.single (K.glue s) 1) = 0 := by
      refine (huniq _ 0 ?_).trans (map_zero ℓ)
      rw [hW, Submodule.coe_zero, map_zero]
      funext r
      have e1 : K.glue r = s ↔ r = K.glue s :=
        ⟨fun h => h ▸ (K.glue_glue r).symm, fun h => h ▸ K.glue_glue s⟩
      have e2 : K.glue r = K.glue s ↔ r = s :=
        ⟨fun h => by rw [← K.glue_glue r, h, K.glue_glue], fun h => h ▸ rfl⟩
      simp [q, antisymmetrize_apply, hbd, Pi.single_apply, e1, e2, add_comm]
    rw [map_add] at h1
    simp only [φ]
    linarith
  have hcl : ∀ s, φ s + φ (K.next s) + φ (K.next (K.next s)) = 0 := fun s => by
    set k : D → ℤ := Pi.single s 1 + Pi.single (K.next s) 1 + Pi.single (K.next (K.next s)) 1
      with hk
    have hbd : sideBoundary K k = 0 := by
      rw [hk, map_add, map_add, sideBoundary, Fintype.linearCombination_apply_single,
        Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single]
      simp only [one_smul, K.next_three]
      abel
    have h1 : Φ k = 0 := by
      refine (huniq _ ⟨_, comp_tri_mem_closedWeights (Pi.single (K.tri s) 1)⟩ ?_).trans (htri _)
      rw [hW]
      funext r
      have hkr : ∀ r, k r = (Pi.single (K.tri s) (1 : ℤ) : Δ → ℤ) (K.tri r) := fun r => by
        have hne : K.next s ≠ s := K.next_ne s
        have hne' : K.next (K.next s) ≠ s := fun e => hne (by
          conv_lhs => rw [← e, K.next_three])
        have hne'' : K.next (K.next s) ≠ K.next s := fun e => hne (K.next.injective e)
        by_cases h : K.tri r = K.tri s
        · rw [h, Pi.single_eq_same]
          rcases K.eq_of_tri_eq s r h.symm with rfl | rfl | rfl <;>
            simp [hk, hne, hne', hne'', hne.symm, hne'.symm, hne''.symm]
        · rw [Pi.single_eq_of_ne h]
          have h1 : r ≠ s := fun e => h (by rw [e])
          have h2 : r ≠ K.next s := fun e => h (by rw [e, K.tri_next])
          have h3 : r ≠ K.next (K.next s) := fun e => h (by rw [e, K.tri_next, K.tri_next])
          simp [hk, h1, h2, h3]
      simp [q, antisymmetrize_apply, jumpMap_apply, hbd, K.tri_next, hkr]
    simp only [hk, map_add] at h1
    simp only [φ]
    linarith
  obtain ⟨w, hw⟩ := exists_sideFluxMap_eq hcl
  have hwc : w ∈ closedWeights K := (mem_closedWeights_iff K).2 fun s => by rw [hw, hanti]
  refine ⟨w, hwc, fun w' => ?_⟩
  rw [cuspPairing_eq_neg_sum_jumpMap hwc, hw, hΦ, neg_neg]
  show ℓ (W (jumpMap K w'.1)) = 2 * ℓ w'
  rw [← smul_eq_mul, ← map_smul]
  refine huniq _ _ ?_
  rw [hW, Submodule.coe_smul, map_smul]
  funext r
  have := jumpMap_glue w'.2 r
  simp [q, antisymmetrize_apply, sideBoundary_jumpMap w'.2, this]
  ring

end SpineCalculus

end
