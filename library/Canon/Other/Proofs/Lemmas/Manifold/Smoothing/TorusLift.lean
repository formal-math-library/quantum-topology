import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.Quot
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Immersion
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting a homeomorphism of the torus to a bounded homeomorphism

A homeomorphism of the flat torus lifts to Euclidean space as a linear automorphism of the lattice
composed with a homeomorphism that commutes with the lattice, hence moves every point a bounded
distance.

## Main results

* `Canon.Smoothing.exists_bounded_lift`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Smoothing

variable {n : ℕ}

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem isCoveringMap_quot : IsCoveringMap (FlatTorus.quot (d := n)) :=
  FiniteGauge.TorusCover.isQuotientCoveringMap_proj.isCoveringMap.comp_homeomorph
    (PiLp.homeomorph 2 fun _ : Fin n ↦ ℝ)

theorem quot_add_latticeVec (x : E n) (k : Fin n → ℤ) :
    FlatTorus.quot (x + latticeVec k) = FlatTorus.quot x :=
  FlatTorus.quot_eq_iff.2 fun i => ⟨k i, by simp⟩

theorem exists_eq_add_latticeVec {x y : E n} (h : FlatTorus.quot x = FlatTorus.quot y) :
    ∃ k, x = y + latticeVec k := by
  choose k hk using FlatTorus.quot_eq_iff.1 h
  exact ⟨k, by ext i; simp [hk i]⟩

theorem latticeVec_injective : Function.Injective (latticeVec (n := n)) := fun k l h =>
  funext fun i => by
    have := congrArg (fun v : E n => v i) h
    simpa using this

/-- The addition of lattice vectors. -/
def latticeVecHom (n : ℕ) : (Fin n → ℤ) →+ E n where
  toFun := latticeVec
  map_zero' := by ext i; simp
  map_add' k l := by ext i; simp

@[simp]
theorem latticeVecHom_apply (k : Fin n → ℤ) : latticeVecHom n k = latticeVec k :=
  rfl

/-- Two lifts of one map differ by one lattice vector. -/
theorem exists_lift_eq_add {F G : E n → E n} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x, FlatTorus.quot (F x) = FlatTorus.quot (G x)) :
    ∃ k, ∀ x, F x = G x + latticeVec k := by
  obtain ⟨k, hk⟩ := exists_eq_add_latticeVec (h 0)
  refine ⟨k, fun x => congrFun (isCoveringMap_quot.eq_of_comp_eq hF (hG.add continuous_const)
    (funext fun y => ?_) 0 hk) x⟩
  simp [h y, quot_add_latticeVec]

/-- A continuous map of the torus lifts to a map carrying translations by lattice vectors to
translations, additively. -/
theorem exists_lift_hom {f : FlatTorus.Space n → FlatTorus.Space n} (hf : Continuous f) :
    ∃ F : E n → E n, ∃ A : (Fin n → ℤ) →+ (Fin n → ℤ), Continuous F ∧
      (∀ x, FlatTorus.quot (F x) = f (FlatTorus.quot x)) ∧
      ∀ x k, F (x + latticeVec k) = F x + latticeVec (A k) := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap_quot.existsUnique_continuousMap_lifts
    (⟨fun x => f (FlatTorus.quot x), hf.comp FlatTorus.isOpenQuotientMap_quot.continuous⟩ :
      C(E n, FlatTorus.Space n)) 0 (FlatTorus.lift (f (FlatTorus.quot 0)))
    (FlatTorus.quot_lift _)
  have hF : ∀ x, FlatTorus.quot (F x) = f (FlatTorus.quot x) := congrFun hF
  choose A hA using fun k => exists_lift_eq_add (F := fun x => F (x + latticeVec k))
    (F.continuous.comp (by fun_prop)) F.continuous fun x => by
      rw [hF, hF, quot_add_latticeVec]
  refine ⟨F, AddMonoidHom.mk' A fun k l => latticeVec_injective ?_, F.continuous, hF,
    fun x k => hA k x⟩
  have h1 := hA (k + l) 0
  have h2 := hA l (0 + latticeVec k)
  rw [add_assoc, ← latticeVecHom_apply k, ← latticeVecHom_apply l, ← map_add] at h2
  simp only [latticeVecHom_apply, h1, hA k 0] at h2
  rw [add_assoc, add_right_inj, ← latticeVecHom_apply, ← latticeVecHom_apply,
    ← latticeVecHom_apply] at h2
  rw [← latticeVecHom_apply, ← latticeVecHom_apply, h2, map_add, add_comm]

/-- The linear map extending an additive map of the lattice. -/
def extendLattice (A : (Fin n → ℤ) →+ (Fin n → ℤ)) : E n →L[ℝ] E n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ∑ i, x i • latticeVec (A (Pi.single i 1))
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.smul_sum, smul_smul] }

theorem extendLattice_apply (A : (Fin n → ℤ) →+ (Fin n → ℤ)) (k : Fin n → ℤ) :
    extendLattice A (latticeVec k) = latticeVec (A k) := by
  have hk : A k = ∑ i, k i • A (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single k, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hk, ← latticeVecHom_apply (∑ i, _), map_sum]
  simp only [extendLattice, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    latticeVecHom_apply, latticeVec_apply]
  exact Finset.sum_congr rfl fun i _ => by ext j; simp

/-- A map fixing every lattice vector and linear is the identity. -/
theorem eq_id_of_latticeVec {L : E n →L[ℝ] E n} (h : ∀ k, L (latticeVec k) = latticeVec k)
    (x : E n) : L x = x := by
  have hb : L.toLinearMap = LinearMap.id :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun i => by
      have e : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i =
          latticeVec (Pi.single i (1 : ℤ)) := by
        ext j
        simp [Pi.single_apply, apply_ite (Int.cast : ℤ → ℝ)]
      rw [e]
      exact h _
  exact LinearMap.congr_fun hb x

/-- A homeomorphism of the flat torus lifts to Euclidean space as a linear automorphism composed
with a homeomorphism that commutes with the lattice and so moves points a bounded distance. -/
theorem exists_bounded_lift (f : FlatTorus.Space n ≃ₜ FlatTorus.Space n) :
    ∃ (L : E n ≃L[ℝ] E n) (g : E n ≃ₜ E n),
      (∀ x, FlatTorus.quot (L (g x)) = f (FlatTorus.quot x)) ∧
      (∀ x k, g (x + latticeVec k) = g x + latticeVec k) ∧ ∃ C, ∀ x, ‖g x - x‖ ≤ C := by
  obtain ⟨F, A, hFc, hFq, hFA⟩ := exists_lift_hom f.continuous
  obtain ⟨G, B, hGc, hGq, hGB⟩ := exists_lift_hom f.symm.continuous
  obtain ⟨c, hc⟩ := exists_lift_eq_add (F := fun x => G (F x)) (G := id) (hGc.comp hFc)
    continuous_id fun x => by simp [hGq, hFq]
  obtain ⟨c', hc'⟩ := exists_lift_eq_add (F := fun x => F (G x)) (G := id) (hFc.comp hGc)
    continuous_id fun x => by simp [hGq, hFq]
  simp only [id_eq] at hc hc'
  have hBA : ∀ k, B (A k) = k := fun k => latticeVec_injective (by
    have h := hc (0 + latticeVec k)
    rw [hFA, hGB, hc, add_assoc, add_assoc, add_right_inj, add_comm] at h
    exact add_right_cancel h)
  have hAB : ∀ k, A (B k) = k := fun k => latticeVec_injective (by
    have h := hc' (0 + latticeVec k)
    rw [hGB, hFA, hc', add_assoc, add_assoc, add_right_inj, add_comm] at h
    exact add_right_cancel h)
  let L : E n ≃L[ℝ] E n := ContinuousLinearEquiv.equivOfInverse (extendLattice A)
    (extendLattice B)
    (fun x => eq_id_of_latticeVec (L := (extendLattice B).comp (extendLattice A))
      (fun k => by simp [extendLattice_apply, hBA]) x)
    (fun x => eq_id_of_latticeVec (L := (extendLattice A).comp (extendLattice B))
      (fun k => by simp [extendLattice_apply, hAB]) x)
  have hbij : Function.Bijective F :=
    ⟨fun x y h => by simpa [hc] using congrArg G h,
      fun y => ⟨G (y - latticeVec c'), by rw [hc', sub_add_cancel]⟩⟩
  let Fh : E n ≃ₜ E n :=
    { toEquiv := Equiv.ofBijective F hbij
      continuous_toFun := hFc
      continuous_invFun := by
        refine (hGc.sub (continuous_const (y := latticeVec c))).congr fun y => ?_
        obtain ⟨x, rfl⟩ := hbij.2 y
        simp [hc, Equiv.ofBijective_symm_apply_apply] }
  let g : E n ≃ₜ E n := Fh.trans L.symm.toHomeomorph
  have hg : ∀ x, g x = L.symm (F x) := fun x => rfl
  have hper : ∀ x k, g (x + latticeVec k) = g x + latticeVec k := fun x k => by
    rw [hg, hg, hFA, map_add]
    congr 1
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact (extendLattice_apply A k).symm
  refine ⟨L, g, fun x => by simp [hg, hFq], hper, ?_⟩
  have hK : IsCompact ((fun a => WithLp.toLp 2 a) '' Icc (0 : Fin n → ℝ) 1) :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun x => g x - x)
    (g.continuous.sub continuous_id).continuousOn
  refine ⟨C, fun x => ?_⟩
  have h := hC (x + latticeVec fun i => -⌊x i⌋) ⟨fun i => Int.fract (x i),
    ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩,
    by ext i; simp [Int.fract, sub_eq_add_neg]⟩
  simpa [hper] using h

end Canon.Smoothing

end
