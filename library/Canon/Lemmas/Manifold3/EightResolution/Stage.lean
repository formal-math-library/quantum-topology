/-
The stages of the resolution of `x² = y³ + z⁵`: their data and what is known about them.
-/
import Canon.Lemmas.Manifold3.EightResolution.Blowup
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The stages of the resolution

The example of an integral homology sphere with Rokhlin invariant one is the link of the
singularity `x² = y³ + z⁵`, filled by the minimal resolution of the singularity, a plumbing of
eight spheres along the tree `E₈`.  The resolution is built one sphere at a time.  A stage has a
central sphere and three arms, of lengths `m 0`, `m 1`, `m 2`, at the points `t = 0`, `t = 1`,
`t = ∞` of the central sphere; at the last stage the lengths are `1`, `2`, `4`.

The free end of every arm is a plane with coordinates `(a, b)`.  In these coordinates the
parameter `t` of the central sphere, moved to the point of the arm, is `τ = a^(m+1) b^m`
(`Manifold3.EightResolution.transverse`).  Every stage carries the flow of the weights
`(15, 10, 6)`, linear in each of these planes, and the map `(x, y, z)` to `ℂ³`, which is
homogeneous for it.

## Main definitions

* `Manifold3.EightResolution.order`, `weight`, `bound`, `transverse`, `basePoint`, `parent`,
  `crossing`: the numbers and coordinate maps of the plumbing.
* `Manifold3.EightResolution.Stage`: a stage, with its properties as fields.
* `Manifold3.EightResolution.Stage.rho`, `Stage.free`, `Stage.core`: the function
  `‖x‖⁴ + ‖y‖⁶ + ‖z‖¹⁰`, the central open piece and a sphere.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace EightResolution

/-- The weights of `x`, `y` and `z`. -/
def weight : Fin 3 → ℕ := ![15, 10, 6]

/-- The order of vanishing of `x`, `y`, `z` along the fibre over each of the three points of the
central sphere at the first stage. -/
def order : Fin 3 → Fin 3 → ℕ := ![![8, 5, 3], ![10, 7, 4], ![12, 8, 5]]

/-- The lengths of the three arms of `E₈`. -/
def bound : Fin 3 → ℕ := ![1, 2, 4]

/-- The exponent of `a` in the coordinate `j` on an arm `i` of length `m`. -/
def fstExp (i : Fin 3) (m : ℕ) (j : Fin 3) : ℕ := order i j - m * (weight j - order i j)

/-- The exponent of `b` in the coordinate `j` on an arm `i` of length `m`. -/
def sndExp (i : Fin 3) (m : ℕ) (j : Fin 3) : ℕ := weight j - m * (weight j - order i j)

/-- An arm may be prolonged while the exponents of `a` are positive; this lowers both exponents
by the same number. -/
theorem fstExp_succ {i : Fin 3} {m : ℕ} (h : m < bound i) (j : Fin 3) :
    0 < fstExp i m j ∧ sndExp i (m + 1) j = fstExp i m j ∧
      fstExp i (m + 1) j + sndExp i m j = 2 * fstExp i m j := by
  revert h
  fin_cases i <;> fin_cases j <;> simp [fstExp, sndExp, order, weight, bound] <;> omega

/-- The factor of the coordinate `j` that does not vanish on an arm `i`, as a function of `τ`. -/
def unit (i : Fin 3) (j : Fin 3) (τ : ℂ) : ℂ :=
  ![(τ - 1) ^ order 1 j, (τ + 1) ^ order 0 j, (1 - τ) ^ order 1 j] i

/-- The coordinate of the central sphere on an arm of length `m`, moved to the point of the
arm: `τ = a^(m+1) b^m`. -/
def transverse (m : ℕ) (p : ℂ × ℂ) : ℂ := p.1 ^ (m + 1) * p.2 ^ m

/-- The central coordinates (fibre, base) of the point with arm coordinates `(τ, β)` on the arm
`i` at the first stage. -/
def basePoint (i : Fin 3) (p : ℂ × ℂ) : ℂ × ℂ :=
  ![(p.2, p.1), (p.2, p.1 + 1), blowup p] i

/-- The flow of weights `k`, `l` on the plane. -/
def scale (k l : ℤ) (u : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  ((Real.exp (k * u) : ℝ) * p.1, (Real.exp (l * u) : ℝ) * p.2)

/-- A node of the plumbing: `none` is the central sphere, `some (i, k)` the sphere number `k` of
the arm `i`. -/
abbrev Node : Type := Option (Fin 3 × ℕ)

/-- The nodes of a stage whose arms have the lengths `m`. -/
def IsNode (m : Fin 3 → ℕ) : Node → Prop
  | none => True
  | some (i, k) => k < m i

/-- The node to which the sphere number `k` of the arm `i` is plumbed. -/
def parent (i : Fin 3) : ℕ → Node
  | 0 => none
  | k + 1 => some (i, k)

/-- The trace on the parent sphere of the fibre over `0` of the sphere number `k` of the arm
`i`. -/
def crossing (i : Fin 3) : ℕ → ℂ → Ruled
  | 0, a => ![Ruled.inr (0, a), Ruled.inr (0, a + 1), Ruled.inl (a, 0)] i
  | _ + 1, a => Ruled.inl (a, 0)

/-- The part of the central plane at zero away from the zero section and from the fibres over
`t = 0` and `t = 1`. -/
def centralFree : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1}

/-- A stage of the resolution of `x² = y³ + z⁵`. -/
structure Stage where
  /-- The four-manifold. -/
  carrier : Type
  /-- Its topology. -/
  [topology : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  [preconnected : PreconnectedSpace carrier]
  /-- Its atlas. -/
  [charted : ChartedSpace (EuclideanHalfSpace 4) carrier]
  [manifold : IsManifold (𝓡∂ 4) ∞ carrier]
  /-- Its complex orientation. -/
  orientation : Manifold.Orientation (𝓡∂ 4) carrier
  isInteriorPoint : ∀ x : carrier, (𝓡∂ 4).IsInteriorPoint x
  /-- The lengths of the arms. -/
  m : Fin 3 → ℕ
  m_le : ∀ i, m i ≤ bound i
  /-- The neighbourhoods of the spheres. -/
  sphere : Node → Ruled → carrier
  /-- The planes at the free ends of the arms. -/
  arm : Fin 3 → ℂ × ℂ → carrier
  /-- The flow. -/
  flow : ℝ → carrier → carrier
  /-- The map to `ℂ³`. -/
  val : carrier → Fin 3 → ℂ
  contMDiff_flow : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞
    (fun p : ℝ × carrier => flow p.1 p.2)
  flow_zero : ∀ x, flow 0 x = x
  flow_add : ∀ u v x, flow (u + v) x = flow u (flow v x)
  flow_arm : ∀ i u p, flow u (arm i p) = arm i (scale (-(m i : ℤ)) (m i + 1) u p)
  flow_free : ∀ u p, flow u (sphere none (Ruled.inr p)) = sphere none (Ruled.inr (scale 1 0 u p))
  contMDiff_val : ∀ j, ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ (fun x => val x j)
  val_flow : ∀ u x j, val (flow u x) j = (Real.exp (weight j * u) : ℝ) * val x j
  val_free : ∀ p j, val (sphere none (Ruled.inr p)) j =
    p.1 ^ weight j * p.2 ^ order 0 j * (p.2 - 1) ^ order 1 j
  val_arm : ∀ i p j, val (arm i p) j =
    p.1 ^ fstExp i (m i) j * p.2 ^ sndExp i (m i) j * unit i j (transverse (m i) p)
  val_sphere : ∀ n, IsNode m n → ∀ x ∈ Ruled.zeroSection, ∀ j, val (sphere n x) j = 0
  isLocalDiffeomorph_arm : ∀ i,
    IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ (fun p : Plane => arm i (Plane.coe p))
  preserves_arm : ∀ i, Plane.orientation.Preserves orientation (fun p => arm i (Plane.coe p))
  injective_arm : ∀ i, Function.Injective (arm i)
  isLocalDiffeomorph_sphere : ∀ n, IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ (sphere n)
  preserves_sphere : ∀ n, Ruled.orientation.Preserves orientation (sphere n)
  injective_sphere : ∀ n, Function.Injective (sphere n)
  escape : ∀ i x, ∃ N ∈ 𝓝 x, ∃ R : ℝ, ∀ p : ℂ × ℂ,
    ‖transverse (m i) p‖ ≤ 1 / 4 → R ≤ ‖p.2‖ → arm i p ∉ N
  eq_of_arm_eq_arm : ∀ i i' p p', ‖transverse (m i) p‖ ≤ 1 / 4 →
    ‖transverse (m i') p'‖ ≤ 1 / 4 → arm i p = arm i' p' → i = i'
  arm_eq : ∀ i (a b : ℂ), a ≠ 0 → b ≠ 0 → arm i (a, b) = sphere none (Ruled.inr
    (basePoint i (transverse (m i) (a, b), a ^ (-(m i : ℤ)) * b ^ (1 - (m i : ℤ)))))
  arm_zero : ∀ i a, arm i (a, 0) = sphere (parent i (m i)) (crossing i (m i) a)
  arm_axis : ∀ i b n, IsNode m n → arm i (0, b) ∈ sphere n '' Ruled.zeroSection →
    b = 0 ∧ n = parent i (m i)
  axis_notMem_free : ∀ i b p, p ∈ centralFree → arm i (0, b) ≠ sphere none (Ruled.inr p)
  sphere_notMem_free : ∀ n, IsNode m n → ∀ x ∈ Ruled.zeroSection, ∀ p ∈ centralFree,
    sphere n x ≠ sphere none (Ruled.inr p)
  sphere_crossing : ∀ i k a, k < m i →
    sphere (some (i, k)) (Ruled.inr (a, 0)) = sphere (parent i k) (crossing i k a)
  inter_spheres : ∀ n n', IsNode m n → IsNode m n' → n ≠ n' →
    ∀ x ∈ Ruled.zeroSection, ∀ x' ∈ Ruled.zeroSection, sphere n x = sphere n' x' →
      ∃ i k, sphere n x = sphere (some (i, k)) (Ruled.inr 0) ∧
        ((n = some (i, k) ∧ n' = parent i k) ∨ (n' = some (i, k) ∧ n = parent i k))
  cover : ∀ x : carrier, (∃ n, IsNode m n ∧ x ∈ sphere n '' Ruled.zeroSection) ∨
    (∃ p ∈ centralFree, x = sphere none (Ruled.inr p)) ∨ ∃ i, ∃ b ≠ 0, x = arm i (0, b)
  exists_isCompact : ∃ K : Set carrier, IsCompact K ∧ ∀ x,
    ‖val x 0‖ ^ 4 + ‖val x 1‖ ^ 6 + ‖val x 2‖ ^ 10 ≤ 1 →
      x ∈ K ∨ ∃ i p, ‖transverse (m i) p‖ ≤ 1 / 4 ∧ 1 ≤ ‖p.2‖ ∧ x = arm i p

namespace Stage

instance (S : Stage) : TopologicalSpace S.carrier := S.topology

instance (S : Stage) : T2Space S.carrier := S.t2

instance (S : Stage) : SecondCountableTopology S.carrier := S.secondCountable

instance (S : Stage) : PreconnectedSpace S.carrier := S.preconnected

instance (S : Stage) : ChartedSpace (EuclideanHalfSpace 4) S.carrier := S.charted

instance (S : Stage) : IsManifold (𝓡∂ 4) ∞ S.carrier := S.manifold

variable (S : Stage)

/-- The function `‖x‖⁴ + ‖y‖⁶ + ‖z‖¹⁰`, of weight `60`. -/
def rho (x : S.carrier) : ℝ := ‖S.val x 0‖ ^ 4 + ‖S.val x 1‖ ^ 6 + ‖S.val x 2‖ ^ 10

/-- The central open piece, away from all the spheres and axes. -/
def free : Set S.carrier := (fun p => S.sphere none (Ruled.inr p)) '' centralFree

/-- The sphere of a node. -/
def core (n : Node) : Set S.carrier := S.sphere n '' Ruled.zeroSection

/-- The neighbourhood of a sphere is an open subset. -/
theorem isOpenEmbedding_sphere (n : Node) : IsOpenEmbedding (S.sphere n) :=
  (S.isLocalDiffeomorph_sphere n).isLocalHomeomorph.isOpenEmbedding_of_injective
    (S.injective_sphere n)

/-- The plane at the free end of an arm is an open subset. -/
theorem isOpenEmbedding_arm (i : Fin 3) : IsOpenEmbedding (fun p : Plane => S.arm i (Plane.coe p)) :=
  (S.isLocalDiffeomorph_arm i).isLocalHomeomorph.isOpenEmbedding_of_injective
    ((S.injective_arm i).comp Plane.coe.injective)

/-- A sphere is compact. -/
theorem isCompact_core (n : Node) : IsCompact (S.core n) :=
  Ruled.isCompact_zeroSection.image (S.isOpenEmbedding_sphere n).continuous

/-- A time of the flow is continuous. -/
theorem continuous_flow : Continuous (fun p : ℝ × S.carrier => S.flow p.1 p.2) :=
  S.contMDiff_flow.continuous

/-- The function `rho` is multiplied by `exp (60 u)` under the flow. -/
theorem rho_flow (u : ℝ) (x : S.carrier) : S.rho (S.flow u x) = Real.exp (60 * u) * S.rho x := by
  simp only [rho, S.val_flow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    Real.abs_exp, ← Real.exp_nat_mul, weight]
  simp only [Matrix.cons_val, Nat.cast_ofNat]
  ring_nf

/-- The function `rho` is nonnegative. -/
theorem rho_nonneg (x : S.carrier) : 0 ≤ S.rho x := by unfold rho; positivity

/-- The function `rho` is continuous. -/
theorem continuous_rho : Continuous S.rho :=
  ((((S.contMDiff_val 0).continuous.norm).pow 4).add
    (((S.contMDiff_val 1).continuous.norm).pow 6)).add
    (((S.contMDiff_val 2).continuous.norm).pow 10)

end Stage

end EightResolution

end Manifold3
