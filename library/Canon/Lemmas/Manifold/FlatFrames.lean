/-
Systems of orthogonal frames with locally constant changes.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Sets.Opens
import Mathlib.Data.Real.Basic

/-!
# Flat orthogonal frames

A flat metric vector bundle of rank `d` can be given by one frame over a neighbourhood of every
point, the orthogonal changes between the frames being locally constant. A family of values in
`d` copies of a module at each point, read in the frame of that point, then has components in
every other frame, and a linear operator that only sees germs acts on such families by acting on
the components.

## Main definitions

* `Manifold.FlatFrames d M`: the neighbourhoods and the changes to the frame of the point.
* `Manifold.FlatFrames.act`, `Manifold.FlatFrames.unact`: components in another frame and back.
* `Manifold.FlatFrames.twistOp`: an operator acting on the components.

## Main results

* `Manifold.FlatFrames.eventually_mul_transpose`: changes between two frames are locally constant.
* `Manifold.FlatFrames.act_twistOp`: the operator acts on the components in every frame.
-/

open Filter
open scoped Topology Matrix

noncomputable section

namespace Manifold

/-- A frame of a flat metric bundle of rank `d` near every point, recorded by the matrices
`change c x` that give the components in the frame at `c` of the frame at `x`, at the point `x`. -/
structure FlatFrames (d : ℕ) (M : Type*) [TopologicalSpace M] where
  /-- The domain of the frame of a point. -/
  nhds : ∀ x : M, TopologicalSpace.OpenNhdsOf x
  /-- The change to the frame at the first point from that at the second, at the second. -/
  change : M → M → Matrix (Fin d) (Fin d) ℝ
  /-- The changes are orthogonal. -/
  transpose_mul : ∀ c, ∀ x ∈ nhds c, (change c x)ᵀ * change c x = 1
  /-- The changes between two frames are locally constant. -/
  eventually_change : ∀ c, ∀ x ∈ nhds c, ∀ᶠ y in 𝓝 x, change c y = change c x * change x y

namespace FlatFrames

variable {d : ℕ} {M : Type*} [TopologicalSpace M] (K : FlatFrames d M) {W : M → Type*}
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] {c x : M}

/-- The changes are orthogonal from both sides. -/
theorem mul_transpose (hx : x ∈ K.nhds c) : K.change c x * (K.change c x)ᵀ = 1 :=
  mul_eq_one_comm.1 (K.transpose_mul c x hx)

/-- The change of a frame to itself at its point is the identity. -/
theorem change_self (x : M) : K.change x x = 1 := by
  have h := congrArg ((K.change x x)ᵀ * ·) (K.eventually_change x x (K.nhds x).mem').self_of_nhds
  simpa only [← Matrix.mul_assoc, K.transpose_mul x x (K.nhds x).mem', Matrix.one_mul] using h.symm

/-- Near a point in the domain of a frame one is in both domains. -/
theorem eventually_mem (hx : x ∈ K.nhds c) : ∀ᶠ y in 𝓝 x, y ∈ K.nhds c ∧ y ∈ K.nhds x :=
  ((K.nhds c).isOpen.eventually_mem hx).and ((K.nhds x).isOpen.eventually_mem (K.nhds x).mem')

/-- The change between two frames is locally constant. -/
theorem eventually_mul_transpose {e : M} (hc : x ∈ K.nhds c) (he : x ∈ K.nhds e) :
    ∀ᶠ y in 𝓝 x, K.change c y * (K.change e y)ᵀ = K.change c x * (K.change e x)ᵀ := by
  filter_upwards [K.eventually_change c x hc, K.eventually_change e x he, K.eventually_mem hc]
    with y hy hy' hm
  rw [hy, hy', Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (K.change x y),
    K.mul_transpose hm.2, Matrix.one_mul]

/-- The components in the frame at `c` of components in the frame at the point. -/
def act (c x : M) : (Fin d → W x) →ₗ[ℝ] (Fin d → W x) where
  toFun w a := ∑ b, K.change c x a b • w b
  map_add' w w' := funext fun a => by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r w := funext fun a => by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm r]

/-- The components in the frame at the point of components in the frame at `c`. -/
def unact (c x : M) : (Fin d → W x) →ₗ[ℝ] (Fin d → W x) where
  toFun w b := ∑ a, K.change c x a b • w a
  map_add' w w' := funext fun a => by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r w := funext fun a => by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm r]

/-- One component in the frame at `c`. -/
theorem act_apply (c x : M) (w : Fin d → W x) (a : Fin d) :
    K.act c x w a = ∑ b, K.change c x a b • w b :=
  rfl

/-- One component in the frame at the point. -/
theorem unact_apply (c x : M) (w : Fin d → W x) (b : Fin d) :
    K.unact c x w b = ∑ a, K.change c x a b • w a :=
  rfl

/-- Entries of a product, as a combination. -/
private theorem sum_smul_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A B : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → V) (a : Fin d) :
    ∑ b, A a b • ∑ e, B b e • w e = ∑ e, (A * B) a e • w e := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_smul]

/-- The identity matrix fixes every tuple. -/
private theorem one_sum_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (w : Fin d → V) (a : Fin d) :
    ∑ e, (1 : Matrix (Fin d) (Fin d) ℝ) a e • w e = w a := by
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [Matrix.one_apply_ne' hb, zero_smul]) (by simp),
    Matrix.one_apply_eq, one_smul]

/-- In the frame of a point its components are the given ones. -/
theorem act_self (x : M) (w : Fin d → W x) : K.act x x w = w :=
  funext fun a => by
    show ∑ b, K.change x x a b • w b = w a
    rw [K.change_self, one_sum_smul]

/-- Going back after changing the frame gives the components. -/
theorem unact_act (hx : x ∈ K.nhds c) (w : Fin d → W x) : K.unact c x (K.act c x w) = w :=
  funext fun b => by
    refine (sum_smul_sum (K.change c x)ᵀ (K.change c x) w b).trans ?_
    rw [K.transpose_mul c x hx, one_sum_smul]

/-- Changing the frame after going back gives the components. -/
theorem act_unact (hx : x ∈ K.nhds c) (w : Fin d → W x) : K.act c x (K.unact c x w) = w :=
  funext fun a => by
    refine (sum_smul_sum (K.change c x) (K.change c x)ᵀ w a).trans ?_
    rw [K.mul_transpose hx, one_sum_smul]

/-- The components in one frame of components in another. -/
theorem act_unact_apply (c e x : M) (w : Fin d → W x) (a : Fin d) :
    K.act c x (K.unact e x w) a = ∑ b, (K.change c x * (K.change e x)ᵀ) a b • w b :=
  sum_smul_sum (K.change c x) (K.change e x)ᵀ w a

/-- Near a point the components in a frame are fixed combinations of those in the frame there. -/
theorem eventually_act_apply (hx : x ∈ K.nhds c) (s : ∀ x, Fin d → W x) (a : Fin d) :
    ∀ᶠ y in 𝓝 x, K.act c y (s y) a = ∑ b, K.change c x a b • K.act x y (s y) b :=
  (K.eventually_change c x hx).mono fun y hy => by
    show ∑ e, K.change c y a e • s y e = ∑ b, K.change c x a b • ∑ e, K.change x y b e • s y e
    rw [sum_smul_sum, hy]

/-- An operator acting on the components in the frame of each point. -/
def twistOp (L : (∀ x, W x) → ∀ x, W x) (s : ∀ x, Fin d → W x) (x : M) : Fin d → W x :=
  fun a => L (fun y => K.act x y (s y) a) x

/-- An operator that only sees germs and keeps the combinations at a point acts on the components
in every frame. -/
theorem act_twistOp (L : (∀ x, W x) → ∀ x, W x) (hx : x ∈ K.nhds c) (s : ∀ x, Fin d → W x)
    (hcongr : ∀ {u v : ∀ x, W x}, (∀ᶠ y in 𝓝 x, u y = v y) → L u x = L v x)
    (hlin : ∀ r : Fin d → ℝ, L (∑ b, r b • fun y => K.act x y (s y) b) x =
      ∑ b, r b • L (fun y => K.act x y (s y) b) x) (a : Fin d) :
    K.act c x (K.twistOp L s x) a = L (fun y => K.act c y (s y) a) x := by
  rw [hcongr (v := ∑ b, K.change c x a b • fun y => K.act x y (s y) b)
    ((K.eventually_act_apply hx s a).mono fun y hy => by
      simp only [Finset.sum_apply, Pi.smul_apply, hy]), hlin]
  rfl

end FlatFrames

end Manifold

end
