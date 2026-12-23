import Canon.Lemmas.Soergel.Rasmussen.Wedge
import Mathlib.Algebra.Ring.GeomSum

/-!
# The deformed Koszul complex of a complex of bimodules

Let `M` be a complex of graded bimodules over the polynomial ring in `n` variables and `N` a
natural number. The Koszul chains of `M`, the families of elements of `M` indexed by the sets of
variables, carry three operators:

* the Koszul differential `∂` of Hochschild homology (`hochschildDiff`), the contraction with the
  operators `θ_i : m ↦ x_i m - m x_i`;
* the exterior multiplication `dMinus N` by the operators `π_i : m ↦ ∑_j x_i^j m x_i^(N - j)`,
  which satisfy `θ_i π_i m = x_i^(N+1) m - m x_i^(N+1)`;
* the differential of `M` with the sign `(-1)^|I|` at the set `I` (`vertSigned`).

The last two anticommute and square to zero, the third anticommutes with `∂`, and the second
anticommutes with `∂` when `M` is balanced: the sum of the `(N+1)`-st powers of the variables
acts alike from the left and from the right. So for a balanced `M` the sum
`dTotal N = dMinus N + vertSigned` induces a differential on the homology `HomologyPlus` of `∂`.
With the filtration by the Hochschild degree this is a filtered complex; for the Rouquier
complex of a braid word it is Rasmussen's complex of the closed braid, whose spectral sequence
starts at the triply graded homology.

## Main definitions

* `Soergel.BimoduleComplex.arcOp`, `IsBalanced`, `dMinus`, `vertSigned`, `dTotal`.
* `Soergel.BimoduleComplex.HomologyPlus`: the homology of `∂` on all Koszul chains.
* `Soergel.BimoduleComplex.HomologyPlus.map`: the map induced by a linear map of Koszul chains
  that carries cycles to cycles and boundaries to boundaries.
* `Soergel.BimoduleComplex.differentialN`: the differential induced by `dTotal N`.
* `Soergel.BimoduleComplex.chainPiece`, `filtrationN`: the trigraded pieces of the chains and
  the filtration of `HomologyPlus` by the Hochschild degree.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (N : ℕ)

/-! ### The operators `π_i` -/

/-- The operator `m ↦ ∑_{j = 0}^{N} x_i^j m x_i^(N - j)` on a bimodule: the quotient of
`x_i^(N+1) m - m x_i^(N+1)` by `x_i m - m x_i`. -/
def arcOp (i : Fin n) : M.carrier →ₗ[k] M.carrier :=
  ∑ j ∈ Finset.range (N + 1), (M.xl i) ^ j * (M.xr i) ^ (N - j)

/-- The operator `π_i` times `θ_i` is the difference of the left and the right multiplication
by `x_i^(N+1)`. -/
theorem theta_comp_arcOp (i : Fin n) :
    M.theta i ∘ₗ M.arcOp N i = (M.xl i) ^ (N + 1) - (M.xr i) ^ (N + 1) := by
  have hc : Commute (M.xl i) (M.xr i) := M.xl_xr_comm i i
  have h := hc.mul_geom_sum₂ (N + 1)
  simp only [Nat.add_sub_cancel] at h
  exact h

/-- An endomorphism that commutes with the left and the right multiplication by `x_i` commutes
with `π_i`. -/
theorem commute_arcOp {g : Module.End k M.carrier} {i : Fin n} (hl : Commute g (M.xl i))
    (hr : Commute g (M.xr i)) : Commute g (M.arcOp N i) :=
  Commute.sum_right _ _ _ fun j _ => (hl.pow_right j).mul_right (hr.pow_right _)

/-- The operators `π_i` commute with each other. -/
theorem arcOp_comm (i j : Fin n) : M.arcOp N i ∘ₗ M.arcOp N j = M.arcOp N j ∘ₗ M.arcOp N i :=
  M.commute_arcOp N
    (((M.commute_arcOp N (i := i) (M.xl_comm j i) ((M.xl_xr_comm j i))).symm))
    (((M.commute_arcOp N (i := i) ((M.xl_xr_comm i j).symm) (M.xr_comm j i)).symm))

/-- The operators `θ_i` commute with the operators `π_j`. -/
theorem theta_comp_arcOp_comm (i j : Fin n) :
    M.theta i ∘ₗ M.arcOp N j = M.arcOp N j ∘ₗ M.theta i :=
  M.commute_arcOp N
    (Commute.sub_left (M.xl_comm i j) ((M.xl_xr_comm j i).symm))
    (Commute.sub_left (M.xl_xr_comm i j) (M.xr_comm i j))

/-- A homomorphism of bimodules commutes with the operators `π_i`. -/
theorem IsHom.comp_arcOp {M M' : BimoduleComplex k n} {q : ℤ} {f : M.carrier →ₗ[k] M'.carrier}
    (hf : M.IsHom M' q f) (N : ℕ) (i : Fin n) : f ∘ₗ M.arcOp N i = M'.arcOp N i ∘ₗ f := by
  have hl : ∀ j : ℕ, (M'.xl i ^ j) ∘ₗ f = f ∘ₗ (M.xl i ^ j) := fun j =>
    Module.End.commute_pow_left_of_commute (hf.1 i).symm j
  have hr : ∀ j : ℕ, (M'.xr i ^ j) ∘ₗ f = f ∘ₗ (M.xr i ^ j) := fun j =>
    Module.End.commute_pow_left_of_commute (hf.2.1 i).symm j
  refine LinearMap.ext fun v => ?_
  simp only [arcOp, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, Module.End.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := LinearMap.congr_fun (hl j) ((M.xr i ^ (N - j)) v)
  have h2 := LinearMap.congr_fun (hr (N - j)) v
  simp only [LinearMap.comp_apply] at h1 h2
  rw [← h1, ← h2]

/-- The powers of the left multiplication by a variable raise the internal degree. -/
theorem xl_pow_mem (i : Fin n) (j : ℕ) {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b) :
    (M.xl i ^ j) m ∈ M.piece (a + 2 * j) b := by
  induction j with
  | zero => simpa using hm
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := M.xl_mem i _ _ _ ih
    rwa [show a + 2 * (j : ℤ) + 2 = a + 2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- The powers of the right multiplication by a variable raise the internal degree. -/
theorem xr_pow_mem (i : Fin n) (j : ℕ) {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b) :
    (M.xr i ^ j) m ∈ M.piece (a + 2 * j) b := by
  induction j with
  | zero => simpa using hm
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := M.xr_mem i _ _ _ ih
    rwa [show a + 2 * (j : ℤ) + 2 = a + 2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- The operator `π_i` raises the internal degree by `2 N`. -/
theorem arcOp_mem (i : Fin n) {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b) :
    M.arcOp N i m ∈ M.piece (a + 2 * N) b := by
  rw [arcOp, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Module.End.mul_apply]
  have h := M.xl_pow_mem i j (M.xr_pow_mem i (N - j) hm)
  rwa [show a + 2 * ((N - j : ℕ) : ℤ) + 2 * (j : ℤ) = a + 2 * (N : ℤ) by
    rw [Nat.cast_sub hj']; ring] at h

/-- The complex of bimodules `M` is balanced for the exponent `N + 1`: the sum of the
`(N+1)`-st powers of the variables acts on it alike from the left and from the right. -/
def IsBalanced : Prop :=
  ∑ i, ((M.xl i) ^ (N + 1) - (M.xr i) ^ (N + 1)) = 0

/-! ### The three operators on Koszul chains -/

/-- The exterior multiplication by the operators `π_i` on the Koszul chains of `M`: it raises
the Hochschild degree by one. -/
def dMinus : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n) → M.carrier) :=
  koszulWedge (M.arcOp N)

/-- The differential of `M` on the Koszul chains, with the sign `(-1)^|I|` at the set `I`. -/
def vertSigned : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n) → M.carrier) :=
  koszulTwist k n M.carrier ∘ₗ M.vert

/-- The sum of the exterior multiplication by the `π_i` and of the signed differential
of `M`. -/
def dTotal : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n) → M.carrier) :=
  M.dMinus N + M.vertSigned

theorem dMinus_apply (f : Finset (Fin n) → M.carrier) (I : Finset (Fin n)) :
    M.dMinus N f I = ∑ i ∈ I, koszulSign I i • M.arcOp N i (f (I.erase i)) :=
  koszulWedge_apply _ f I

theorem vertSigned_apply (f : Finset (Fin n) → M.carrier) (I : Finset (Fin n)) :
    M.vertSigned f I = ((-1 : ℤ) ^ I.card) • M.d (f I) := by
  rw [vertSigned, LinearMap.comp_apply, koszulTwist_apply, vert_apply]

/-- The exterior multiplication by the `π_i` squares to zero. -/
theorem dMinus_dMinus (f : Finset (Fin n) → M.carrier) : M.dMinus N (M.dMinus N f) = 0 :=
  koszulWedge_koszulWedge _ (M.arcOp_comm N) f

/-- The exterior multiplication by the `π_i` anticommutes with the Koszul differential of a
balanced complex. -/
theorem hochschildDiff_dMinus (h : M.IsBalanced N) (f : Finset (Fin n) → M.carrier) :
    M.hochschildDiff (M.dMinus N f) + M.dMinus N (M.hochschildDiff f) = 0 := by
  rw [hochschildDiff_eq, dMinus, koszulDiff_koszulWedge_add _ _ (M.theta_comp_arcOp_comm N)]
  funext I
  have h1 : ∀ i, M.theta i (M.arcOp N i (f I)) =
      ((M.xl i) ^ (N + 1) - (M.xr i) ^ (N + 1)) (f I) := fun i =>
    LinearMap.congr_fun (M.theta_comp_arcOp N i) (f I)
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← LinearMap.sum_apply, h, LinearMap.zero_apply,
    Pi.zero_apply]

/-- The signed differential of `M` squares to zero. -/
theorem vertSigned_vertSigned (f : Finset (Fin n) → M.carrier) :
    M.vertSigned (M.vertSigned f) = 0 := by
  funext I
  rw [vertSigned_apply, vertSigned_apply, map_zsmul, M.d_d_apply, smul_zero, smul_zero,
    Pi.zero_apply]

/-- The signed differential of `M` anticommutes with the Koszul differential. -/
theorem hochschildDiff_vertSigned (f : Finset (Fin n) → M.carrier) :
    M.hochschildDiff (M.vertSigned f) + M.vertSigned (M.hochschildDiff f) = 0 := by
  rw [vertSigned, LinearMap.comp_apply, LinearMap.comp_apply, hochschildDiff_eq,
    koszulDiff_koszulTwist, ← hochschildDiff_eq]
  have h := M.hochschildDiff_compLeft_d f
  change -(koszulTwist k n M.carrier (M.hochschildDiff (M.d.compLeft (Finset (Fin n)) f))) +
    koszulTwist k n M.carrier (M.d.compLeft (Finset (Fin n)) (M.hochschildDiff f)) = 0
  rw [h, neg_add_cancel]

/-- The signed differential of `M` anticommutes with the exterior multiplication by
the `π_i`. -/
theorem dMinus_vertSigned (f : Finset (Fin n) → M.carrier) :
    M.dMinus N (M.vertSigned f) + M.vertSigned (M.dMinus N f) = 0 := by
  have hd : ∀ i v, M.d (M.arcOp N i v) = M.arcOp N i (M.d v) := fun i v =>
    LinearMap.congr_fun
      (M.commute_arcOp N (g := M.d) (i := i) (M.d_xl i) (M.d_xr i)) v
  rw [vertSigned, LinearMap.comp_apply, LinearMap.comp_apply, dMinus, koszulWedge_koszulTwist]
  have h := koszulWedge_compLeft_of_comm (M.arcOp N) (M.arcOp N) M.d hd f
  change -(koszulTwist k n M.carrier (koszulWedge (M.arcOp N) (M.d.compLeft (Finset (Fin n)) f))) +
    koszulTwist k n M.carrier (M.d.compLeft (Finset (Fin n)) (koszulWedge (M.arcOp N) f)) = 0
  rw [h, neg_add_cancel]

/-- The operator `dTotal` squares to zero. -/
theorem dTotal_dTotal (f : Finset (Fin n) → M.carrier) : M.dTotal N (M.dTotal N f) = 0 := by
  simp only [dTotal, LinearMap.add_apply, map_add]
  rw [M.dMinus_dMinus, M.vertSigned_vertSigned, zero_add, add_zero, add_comm]
  exact M.dMinus_vertSigned N f

/-- The operator `dTotal` anticommutes with the Koszul differential of a balanced complex. -/
theorem hochschildDiff_dTotal (h : M.IsBalanced N) (f : Finset (Fin n) → M.carrier) :
    M.hochschildDiff (M.dTotal N f) + M.dTotal N (M.hochschildDiff f) = 0 := by
  simp only [dTotal, LinearMap.add_apply, map_add]
  have h1 := M.hochschildDiff_dMinus N h f
  have h2 := M.hochschildDiff_vertSigned f
  calc _ = (M.hochschildDiff (M.dMinus N f) + M.dMinus N (M.hochschildDiff f)) +
        (M.hochschildDiff (M.vertSigned f) + M.vertSigned (M.hochschildDiff f)) := by abel
    _ = 0 := by rw [h1, h2, add_zero]

end BimoduleComplex

end Soergel
