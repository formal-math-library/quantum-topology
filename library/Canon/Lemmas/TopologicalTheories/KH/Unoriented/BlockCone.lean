/-
The unoriented skein cone at a lattice point, in characteristic two.
-/
import Canon.Lemmas.Dowlin.CrossingCone
import Mathlib.Algebra.CharP.Two

/-!
# The unoriented skein cone at a lattice point

Over a ring in which two vanishes, let `a` be a scalar.  At a lattice point with lines `rN`, `rS`,
`cW`, `cE` the weights `(a + rS, a + cE, 1, 1)` and `(1, 1, a + rS, a + cW)` of the cells give
two boundaries with one square, and an asymmetric chain map between them whose cone reduces to
two copies of the states through the point, with the boundary `dX + centre` of the grid with the
point deleted extended by the pair `a`, `rN + rS + cW + cE`.  This is the unoriented skein
triangle: the first choice is a crossing, the second and the deleted grid its two resolutions.
No half is used.

## Main results

* `FarTopology.KH.skewMap_comm`: the map is a chain map.
* `FarTopology.KH.skewCone_skewIncl`, `FarTopology.KH.skewProj_skewIncl`,
  `FarTopology.KH.skewIncl_skewProj`: the reduction of its cone.
-/

open Finset (sum_add_distrib)

noncomputable section

namespace FarTopology.KH

variable {R : Type*} [CommRing R] [CharP R 2] {X Y : Type*} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] (B : BlockAlgebra R X Y) (a : R)

/-- A module over a ring of characteristic two has characteristic two. -/
theorem add_self_eq_zero' {M : Type*} [AddCommGroup M] [Module R M] (m : M) : m + m = 0 := by
  rw [← two_smul R, CharTwo.two_eq_zero, zero_smul]

/-- Negation in a module over a ring of characteristic two is the identity. -/
theorem neg_eq_self' {M : Type*} [AddCommGroup M] [Module R M] (m : M) : -m = m :=
  neg_eq_of_add_eq_zero_left (add_self_eq_zero' (R := R) m)

/-- The part of the skew crossing map from the states through the point to the others. -/
def skewIn : X →ₗ[R] Y := B.east ∘ₗ B.psiQ

/-- The part of the skew crossing map from the states off the point to those through it. -/
def skewOut : Y →ₗ[R] X := B.phiS ∘ₗ B.west

/-- The part of the skew crossing map between the states off the point beyond the identity. -/
def skewBend : Module.End R Y :=
  B.south ∘ₗ B.west + B.east ∘ₗ B.west + B.east ∘ₗ B.south +
    (a + B.rS) • (B.west ∘ₗ B.inner + B.east ∘ₗ B.inner)

omit [CharP R 2] in
/-- The value of `skewBend`. -/
theorem skewBend_apply (y : Y) : skewBend B a y =
    B.south (B.west y) + B.east (B.west y) + B.east (B.south y) +
      (a + B.rS) • (B.west (B.inner y) + B.east (B.inner y)) := rfl

/-- The boundary of the crossing. -/
def skewA : (X × Y) →ₗ[R] X × Y := B.boundary (a + B.rS) (a + B.cE) 1 1

/-- The boundary of the resolution on the same grid. -/
def skewB : (X × Y) →ₗ[R] X × Y := B.boundary 1 1 (a + B.rS) (a + B.cW)

/-- The skew crossing map. -/
def skewMap : (X × Y) →ₗ[R] X × Y :=
  LinearMap.prod (LinearMap.coprod (a • LinearMap.id) (skewOut B))
    (LinearMap.coprod (skewIn B) (LinearMap.id + skewBend B a))

omit [CharP R 2] in
/-- The value of `skewMap`. -/
theorem skewMap_apply (x : X) (y : Y) : skewMap B a (x, y) =
    (a • x + B.phiS (B.west y), B.east (B.psiQ x) + (y + skewBend B a y)) := rfl

/-- **The skew crossing map is a chain map.** -/
theorem skewMap_comm (v : X × Y) :
    skewB B a (skewMap B a v) = skewMap B a (skewA B a v) := by
  obtain ⟨x, y⟩ := v
  simp only [skewA, skewB, BlockAlgebra.boundary_apply, skewMap_apply, skewBend_apply,
    Prod.mk.injEq, map_add, map_smul, map_sub, map_zero, smul_add, smul_sub,
    smul_zero, one_smul, B.dY_psiP, B.dX_phiS,
    B.phiS_psiQ, B.phiS_psiP, B.dY_south, B.dY_west, B.dY_east,
    B.dY_inner, B.south_psiQ, B.west_psiQ, B.east_psiP, B.east_psiQ,
    B.inner_psiP, B.inner_psiQ, B.phiS_south, B.phiS_east, B.phiR_east,
    B.phiR_south, B.phiR_inner, B.phiS_inner, B.south_south, B.west_west,
    B.east_east, B.inner_inner, B.west_north, B.east_north, B.west_south, B.east_south,
    B.north_inner, B.south_inner, B.west_inner, B.east_inner,
    B.phiS_west_east, B.east_west_psiP,
    B.inner_south_psiP, neg_eq_self' (R := R)]
  constructor
  · match_scalars <;> rw [← sub_eq_zero] <;> ring_nf <;> simp [CharTwo.two_eq_zero]
  · match_scalars <;> rw [← sub_eq_zero] <;> ring_nf <;> simp [CharTwo.two_eq_zero]


/-- On `psiSum`, the bend acts as `swirl`. -/
theorem skewBend_psiSum (x : X) :
    skewBend B a (B.psiSum x) = B.swirl (B.psiSum x) := by
  simp only [skewBend_apply, BlockAlgebra.psiSum, BlockAlgebra.swirl_apply, LinearMap.add_apply,
    map_add, map_zero, B.inner_psiP, B.inner_psiQ, B.south_psiQ,
    B.east_psiP, B.east_psiQ, B.west_south, B.east_south, B.west_psiQ,
    B.east_west_psiP, neg_eq_self' (R := R)]
  match_scalars <;> rw [← sub_eq_zero] <;> ring_nf

/-- On `skewIn`, the bend acts as `swirl`. -/
theorem skewBend_skewIn (x : X) :
    skewBend B a (skewIn B x) = B.swirl (skewIn B x) := by
  simp only [skewBend_apply, skewIn, LinearMap.comp_apply, BlockAlgebra.swirl_apply,
    map_zero, smul_zero, add_zero, zero_add, B.east_psiP, B.inner_south_psiP, B.east_psiQ,
    B.west_south, B.east_south, B.south_south, neg_eq_self' (R := R)]

omit [CharP R 2] in
/-- The skew bend commutes with `swirl`. -/
theorem commute_swirl_skewBend : Commute B.swirl (skewBend B a) := by
  have hw := B.commute_swirl_west
  have he := B.commute_swirl_east
  have hs := B.commute_swirl_south
  have hi := B.commute_swirl_inner
  exact (((hs.mul_right hw).add_right (he.mul_right hw)).add_right (he.mul_right hs)).add_right
    (((hw.mul_right hi).add_right (he.mul_right hi)).smul_right _)

omit [CharP R 2] in
/-- `phiR + phiS` after powers of `swirl` on `skewIn`. -/
theorem phiSum_swirl_skewIn (k : ℕ) (x : X) :
    B.phiSum ((B.swirl ^ k) (skewIn B x)) = B.phiR ((B.swirl ^ k) (B.east (B.psiQ x))) := by
  simp [BlockAlgebra.phiSum, skewIn, B.phiS_swirl_east]

omit [CharP R 2] in
/-- `skewOut` after powers of `swirl` on `skewIn` vanishes. -/
theorem skewOut_swirl_skewIn (k : ℕ) (x : X) :
    skewOut B ((B.swirl ^ k) (skewIn B x)) = 0 := by
  simp only [skewOut, skewIn, LinearMap.comp_apply,
    ← B.swirl_pow_apply B.commute_swirl_west]
  rw [← B.swirl_psiQ, ← B.swirl_pow_succ_apply, B.phiS_swirl_psiQ]

omit [CharP R 2] in
/-- `skewOut` after powers of `swirl` on `psiSum`. -/
theorem skewOut_swirl_psiSum (k : ℕ) (x : X) :
    skewOut B ((B.swirl ^ k) (B.psiSum x)) = B.phiR ((B.swirl ^ k) (B.east (B.psiQ x))) := by
  simp only [skewOut, BlockAlgebra.psiSum, LinearMap.add_apply, LinearMap.comp_apply, map_add,
    ← B.swirl_pow_apply B.commute_swirl_west, B.west_psiQ, map_zero, add_zero,
    B.phiS_swirl_west_psiP]

variable (N : ℕ)

/-- The inverse of `1 + skewBend`. -/
def skewInv : Module.End R Y := ∑ i ∈ Finset.range N, (-(skewBend B a)) ^ i

variable {B a N}
variable (hK : skewBend B a ^ N = 0)
include hK

omit [CharP R 2] in
/-- `skewInv` undoes `1 + skewBend` on the left. -/
theorem skewInv_add (y : Y) : skewInv B a N (y + skewBend B a y) = y := by
  have h := geom_sum_mul_neg (-(skewBend B a)) N
  rw [sub_neg_eq_add, neg_pow, hK, mul_zero, sub_zero] at h
  simpa [skewInv, sum_add_distrib] using LinearMap.congr_fun h y

omit [CharP R 2] in
/-- `skewInv` undoes `1 + skewBend` on the right. -/
theorem add_skewInv (y : Y) : skewInv B a N y + skewBend B a (skewInv B a N y) = y := by
  have h := mul_neg_geom_sum (-(skewBend B a)) N
  rw [sub_neg_eq_add, neg_pow, hK, mul_zero, sub_zero] at h
  simpa [skewInv, sum_add_distrib] using LinearMap.congr_fun h y

omit [CharP R 2] in
/-- A map that kills the positive powers of `swirl` on `u` sees `skewInv u` as `u`, when the
bend acts on `u` as `swirl`. -/
theorem apply_skewInv (hB : B.IsShort N) (Φ : Y →ₗ[R] X) {u : Y}
    (hu : skewBend B a u = B.swirl u)
    (hΦ : ∀ k, Φ ((B.swirl ^ (k + 1)) u) = 0) : Φ (skewInv B a N u) = Φ u := by
  have hc : Commute B.swirl (skewInv B a N) :=
    Commute.sum_right _ _ _ fun i _ => ((commute_swirl_skewBend B a).neg_right).pow_right i
  refine hB.apply_eq_of_eq_add_smul_swirl Φ (-1) ?_ hΦ
  have hw : skewInv B a N u + skewInv B a N (skewBend B a u) = u := by
    rw [← map_add, skewInv_add hK u]
  rw [hu, show skewInv B a N (B.swirl u) = B.swirl (skewInv B a N u) from
    (LinearMap.congr_fun hc u).symm] at hw
  linear_combination (norm := module) hw


omit hK

variable (B a N)

/-- The cone of the skew crossing map. -/
def skewCone : ((X × Y) × (X × Y)) →ₗ[R] (X × Y) × (X × Y) :=
  LinearMap.prod (skewA B a ∘ₗ LinearMap.fst R _ _)
    (skewMap B a ∘ₗ LinearMap.fst R _ _ + skewB B a ∘ₗ LinearMap.snd R _ _)

/-- The reduced cone: the deleted grid, its centre weighted by one, extended by the pair of the
scalar and the total of the four lines. -/
def skewSmoothing : (X × X) →ₗ[R] X × X :=
  LinearMap.pairExtend (B.dX + B.centre) a B.total

/-- The inclusion of the reduced cone. -/
def skewIncl : (X × X) →ₗ[R] (X × Y) × (X × Y) :=
  LinearMap.prod
    (LinearMap.prod (LinearMap.fst R X X)
      (skewInv B a N ∘ₗ LinearMap.coprod (skewIn B) B.psiSum))
    (LinearMap.prod (LinearMap.snd R X X) 0)

/-- The projection to the reduced cone. -/
def skewProj : ((X × Y) × (X × Y)) →ₗ[R] X × X :=
  LinearMap.prod
    (LinearMap.fst R X Y ∘ₗ LinearMap.fst R _ _ +
      B.phiSum ∘ₗ skewInv B a N ∘ₗ LinearMap.snd R X Y ∘ₗ LinearMap.snd R _ _)
    (LinearMap.fst R X Y ∘ₗ LinearMap.snd R _ _ +
      skewOut B ∘ₗ skewInv B a N ∘ₗ LinearMap.snd R X Y ∘ₗ LinearMap.snd R _ _)

/-- The homotopy between the cone and the reduced cone. -/
def skewHomotopy : ((X × Y) × (X × Y)) →ₗ[R] (X × Y) × (X × Y) :=
  LinearMap.prod
    (LinearMap.prod 0 (skewInv B a N ∘ₗ LinearMap.snd R X Y ∘ₗ LinearMap.snd R _ _)) 0

omit [CharP R 2] in
/-- The projection splits the inclusion. -/
theorem skewProj_skewIncl (v : X × X) : skewProj B a N (skewIncl B a N v) = v := by
  obtain ⟨x₁, x₀⟩ := v
  simp [skewProj, skewIncl]

variable {B a N}
include hK

/-- **The inclusion of the reduced cone is a chain map.** -/
theorem skewCone_skewIncl (hB : B.IsShort N) (v : X × X) :
    skewCone B a (skewIncl B a N v) = skewIncl B a N (skewSmoothing B a v) := by
  obtain ⟨x₁, x₀⟩ := v
  have hφ₁ := apply_skewInv hK hB B.phiSum (skewBend_skewIn B a x₁) fun k => by
    rw [phiSum_swirl_skewIn, hB.phiR_swirl]
  have hφ₀ := apply_skewInv hK hB B.phiSum (skewBend_psiSum B a x₀) (B.phiSum_swirl_psiSum · x₀)
  have hf₁ := apply_skewInv hK hB (skewOut B) (skewBend_skewIn B a x₁) fun k =>
    skewOut_swirl_skewIn B (k + 1) x₁
  have hf₀ := apply_skewInv hK hB (skewOut B) (skewBend_psiSum B a x₀) fun k => by
    rw [skewOut_swirl_psiSum, hB.phiR_swirl]
  have e₁ := phiSum_swirl_skewIn B 0 x₁
  have e₂ := skewOut_swirl_skewIn B 0 x₁
  have e₃ := skewOut_swirl_psiSum B 0 x₀
  simp only [pow_zero, Module.End.one_apply] at e₁ e₂ e₃
  set z := skewInv B a N (skewIn B x₁ + B.psiSum x₀) with hz
  have hz' : z + skewBend B a z = skewIn B x₁ + B.psiSum x₀ := add_skewInv hK _
  have hd : B.defect = B.total := by
    simp only [BlockAlgebra.defect, BlockAlgebra.total, CharTwo.sub_eq_add]
  have hp : B.phiSum z = B.centre x₁ + B.total • x₀ := by
    rw [hz, map_add, map_add, hφ₁, hφ₀, e₁, B.phiSum_psiSum, hd]
    rfl
  have hq : skewOut B z = B.centre x₀ := by
    rw [hz, map_add, map_add, hf₁, hf₀, e₂, e₃, zero_add]
    rfl
  have hs : skewSmoothing B a (x₁, x₀) = (B.dX x₁ + B.centre x₁ + B.total • x₀,
      a • x₁ + (B.dX x₀ + B.centre x₀)) := by
    simp only [skewSmoothing, LinearMap.pairExtend_apply, LinearMap.add_apply,
      sub_eq_add_neg, neg_eq_self' (R := R)]
  -- the boundary of the lifted element, off the point
  have e : B.east (B.psiQ x₁) + (z + skewBend B a z) = B.psiSum x₀ := by
    simp only [skewIn, LinearMap.comp_apply] at hz'
    rw [hz', ← add_assoc, add_self_eq_zero' (R := R), zero_add]
  have hg := congrArg Prod.snd (skewMap_comm B a (x₁, z))
  rw [skewMap_apply, e] at hg
  simp only [skewA, skewB, BlockAlgebra.boundary_apply, skewMap_apply] at hg
  set u := (a + B.rS) • B.psiP x₁ + (a + B.cE) • B.psiQ x₁ +
      (B.dY z + ((a + B.rS) * 1) • B.north z + ((a + B.cE) * 1) • B.south z +
        ((a + B.cE) * 1) • B.west z + ((a + B.rS) * 1) • B.east z +
        ((a + B.rS) * (a + B.cE) * 1 * 1) • B.inner z) with hu
  have hw : skewInv B a N (skewIn B (B.dX x₁ + B.centre x₁ + B.total • x₀) +
      B.psiSum (a • x₁ + (B.dX x₀ + B.centre x₀))) = u := by
    rw [← hq, add_assoc (B.dX x₁), ← hp]
    conv_rhs => rw [← skewInv_add hK u]
    congr 1
    simp only [hu, skewOut, BlockAlgebra.phiSum, skewIn, BlockAlgebra.psiSum, LinearMap.add_apply,
      LinearMap.comp_apply, map_add, map_smul, one_smul, mul_one, one_mul, smul_add,
      B.dY_psiP, B.dY_psiQ, B.north_psiP, B.south_psiQ, B.west_psiQ, B.east_psiP, B.north_psiQ,
      B.east_psiQ, B.inner_psiP, B.inner_psiQ, neg_eq_self' (R := R)] at hg ⊢
    linear_combination (norm := (match_scalars <;> rw [← sub_eq_zero] <;> ring_nf <;>
      simp [CharTwo.two_eq_zero])) hg
  rw [hs]
  simp only [skewCone, skewIncl, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearMap.add_apply, LinearMap.zero_apply, ← hz, hw, Prod.mk_add_mk, skewMap_apply, e,
    skewA, skewB, BlockAlgebra.boundary_apply, map_zero, smul_zero, add_zero, Prod.mk.injEq]
  simp only [BlockAlgebra.phiSum, skewOut, LinearMap.add_apply, LinearMap.comp_apply] at hp hq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [one_smul]
    linear_combination (norm := module) hp
  · simp only [hu, mul_one]
  · linear_combination (norm := module) hq
  · simp only [BlockAlgebra.psiSum, LinearMap.add_apply, one_smul]
    exact add_self_eq_zero' (R := R) _


/-- The two composites differ by the homotopy. -/
theorem skewIncl_skewProj (v : (X × Y) × (X × Y)) :
    v + skewIncl B a N (skewProj B a N v) =
      skewCone B a (skewHomotopy B a N v) + skewHomotopy B a N (skewCone B a v) := by
  obtain ⟨⟨x₁, y₁⟩, x₀, y₀⟩ := v
  set z := skewInv B a N y₀ with hz
  have hz' : z + skewBend B a z = y₀ := add_skewInv hK _
  have hg := congrArg Prod.snd (skewMap_comm B a ((0 : X), z))
  simp only [skewA, skewB, BlockAlgebra.boundary_apply, skewMap_apply] at hg
  simp only [map_zero, zero_add, smul_zero, hz'] at hg
  set b := B.dY z + ((a + B.rS) * 1) • B.north z + ((a + B.cE) * 1) • B.south z +
      ((a + B.cE) * 1) • B.west z + ((a + B.rS) * 1) • B.east z +
        ((a + B.rS) * (a + B.cE) * 1 * 1) • B.inner z with hb
  set c := B.dY y₀ + (1 * (a + B.rS)) • B.north y₀ + (1 * (a + B.cW)) • B.south y₀ +
      (1 * (a + B.rS)) • B.west y₀ + (1 * (a + B.cW)) • B.east y₀ +
        (1 * 1 * (a + B.rS) * (a + B.cW)) • B.inner y₀ with hc
  have key : skewInv B a N c =
      skewInv B a N (skewIn B (B.phiSum z) + B.psiSum (skewOut B z)) + b := by
    conv_rhs => rw [← skewInv_add hK b, ← map_add]
    congr 1
    simp only [hb, hc, skewIn, BlockAlgebra.psiSum, BlockAlgebra.phiSum, skewOut,
      LinearMap.add_apply, LinearMap.comp_apply, map_add, map_smul, one_smul, one_mul, mul_one]
      at hg ⊢
    linear_combination (norm := (match_scalars <;> rw [← sub_eq_zero] <;> ring_nf <;>
      simp [CharTwo.two_eq_zero])) hg
  have hy := skewInv_add hK y₁
  simp only [skewCone, skewIncl, skewProj, skewHomotopy, LinearMap.prod_apply,
    Function.prod_apply, LinearMap.coprod_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.add_apply,
    LinearMap.zero_apply, ← hz, skewA, skewB, BlockAlgebra.boundary_apply, skewMap_apply,
    Prod.mk_add_mk, Prod.mk.injEq, map_zero, smul_zero, add_zero, zero_add]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [BlockAlgebra.phiSum, LinearMap.add_apply, one_smul]
    rw [← add_assoc, add_self_eq_zero' (R := R), zero_add]
  · simp only [one_mul, mul_one, skewIn, BlockAlgebra.psiSum, LinearMap.add_apply,
      LinearMap.comp_apply, map_add, map_smul, one_smul, hb, hc] at key hy ⊢
    linear_combination (norm := (match_scalars <;> rw [← sub_eq_zero] <;> ring_nf <;>
      simp [CharTwo.two_eq_zero])) key + hy
  · simp only [skewOut, LinearMap.comp_apply]
    rw [← add_assoc, add_self_eq_zero' (R := R), zero_add]
  · rw [hz']

end FarTopology.KH

end
