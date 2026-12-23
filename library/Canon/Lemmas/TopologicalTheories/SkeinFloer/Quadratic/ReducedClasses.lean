/-
The cohomology of a sphere and of the nearby fibre of a quadratic function, modulo the classes
of a point.
-/
import Canon.Lemmas.SingularCohomology.SphereClass
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.SphereValues
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.MilnorCover

/-!
# The vanishing class of a quadratic function

Modulo the classes that come from a point, the cohomology of the unit sphere of dimension `d`,
and so of the nearby fibre of a non-degenerate quadratic function of `d + 1` variables, is free
of rank one in degree `d` and vanishes in the others, also for `d = 0`, where the sphere consists
of two points.

## Main results

* `FarTopology.SkeinFloer.IsReducedGenerator`: a class that freely spans the reduced cohomology.
-/

open AlgebraicTopology Metric

universe u w

noncomputable section

namespace FarTopology.SkeinFloer

variable (R : Type w) [CommRing R] (Z : Type u) [TopologicalSpace Z] (n : ℕ)

/-- The classes pulled back from a point. -/
def pointClasses : Submodule R (singularCohomologyB R Z R n) :=
  LinearMap.range (singularCohomologyB.map R R n (ContinuousMap.const Z PUnit.unit.{u + 1}))

variable {Z n}

/-- The class `γ` freely spans the cohomology modulo the classes of a point. -/
def IsReducedGenerator (γ : singularCohomologyB R Z R n) : Prop :=
  ∀ c, ∃! r : R, c - r • γ ∈ pointClasses R Z n

variable {R}

/-- Pull-back carries classes of a point to classes of a point. -/
theorem map_mem_pointClasses {Z' : Type u} [TopologicalSpace Z'] (f : C(Z', Z))
    {c : singularCohomologyB R Z R n} (h : c ∈ pointClasses R Z n) :
    singularCohomologyB.map R R n f c ∈ pointClasses R Z' n := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨a, ?_⟩
  rw [singularCohomologyB.map_map]
  rfl

/-- Along a bijective pull-back only classes of a point become classes of a point. -/
theorem map_mem_pointClasses_iff {Z' : Type u} [TopologicalSpace Z'] {f : C(Z', Z)}
    (hf : Function.Injective (singularCohomologyB.map R R n f))
    {c : singularCohomologyB R Z R n} :
    singularCohomologyB.map R R n f c ∈ pointClasses R Z' n ↔ c ∈ pointClasses R Z n := by
  refine ⟨fun h => ?_, map_mem_pointClasses f⟩
  obtain ⟨a, ha⟩ := h
  refine ⟨a, hf ?_⟩
  rw [singularCohomologyB.map_map]
  exact ha

/-- A bijective pull-back carries a generator to a generator. -/
theorem IsReducedGenerator.map {γ : singularCohomologyB R Z R n} (h : IsReducedGenerator R γ)
    {Z' : Type u} [TopologicalSpace Z'] {f : C(Z', Z)}
    (hf : Function.Bijective (singularCohomologyB.map R R n f)) :
    IsReducedGenerator R (singularCohomologyB.map R R n f γ) := fun c => by
  obtain ⟨c, rfl⟩ := hf.2 c
  have e : ∀ r : R, singularCohomologyB.map R R n f c - r • singularCohomologyB.map R R n f γ =
      singularCohomologyB.map R R n f (c - r • γ) := fun r => by rw [map_sub, map_smul]
  simp only [e, map_mem_pointClasses_iff hf.1]
  exact h c

section Sphere

variable {S : Type u} [TopologicalSpace S] {d : ℕ} {x : singularCohomologyB R S R d} {e : S}

/-- A space with a sphere class has a reduced generator in its degree. -/
theorem exists_isReducedGenerator_of_isSphereClass (hx : IsSphereClass R d x e) :
    ∃ γ : singularCohomologyB R S R d, IsReducedGenerator R γ := by
  let q := singularCohomologyZeroEquivOfPathConnected R PUnit.{u + 1} R
  let σ : singularCohomologyB R (PUnit.{u + 1} × S) R (0 + d) →ₗ[R]
      singularCohomologyB R S R (0 + d) :=
    singularCohomologyB.map R R (0 + d) (pointProdSection S)
  let L : singularCohomologyB R PUnit.{u + 1} R 0 →ₗ[R]
      singularCohomologyB R (PUnit.{u + 1} × S) R (0 + d) :=
    ((cupProductB (LinearMap.mul R R)).flip
      (singularCohomologyB.map R R d (prodProjSnd PUnit.{u + 1} S) x)).comp
        (singularCohomologyB.map R R 0 (prodProjFst PUnit.{u + 1} S))
  suffices h : ∃ γ : singularCohomologyB R S R (0 + d), IsReducedGenerator R γ from
    Nat.zero_add d ▸ h
  refine ⟨σ (L (q.symm 1)), fun c => ?_⟩
  have hσ : ∀ a, singularCohomologyB.map R R (0 + d) (prodProjSnd PUnit.{u + 1} S) (σ a) = a :=
    map_snd_map_pointProdSection
  have hL : ∀ r : R, r • L (q.symm 1) = L (q.symm r) := fun r => by
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
  obtain ⟨α, β, h⟩ := hx.exists_eq PUnit.{u + 1} 0
    (singularCohomologyB.map R R (0 + d) (prodProjSnd PUnit.{u + 1} S) c)
  refine ⟨q β, ⟨α, ?_⟩, fun r hr => ?_⟩
  · rw [← map_smul σ, hL, q.symm_apply_apply, eq_sub_iff_add_eq]
    have h' := congrArg σ h
    rw [map_add] at h'
    refine Eq.trans ?_ (h'.trans ?_)
    · congr 1
      rw [singularCohomologyB.map_map]
      rfl
    · rw [singularCohomologyB.map_map]
      exact LinearMap.congr_fun (singularCohomologyB.map_id R R (0 + d)) c
  · obtain ⟨a, ha⟩ := hr
    have h' := congrArg (singularCohomologyB.map R R (0 + d) (prodProjSnd PUnit.{u + 1} S)) ha
    rw [map_sub, map_smul, hσ, hL, singularCohomologyB.map_map, ← h] at h'
    have key : q.symm r - β = 0 := hx.unique PUnit.{u + 1} 0 (a - α) _ <| by
      change _ + L (q.symm r - β) = 0
      rw [map_sub, map_sub]
      have e' : (ContinuousMap.const S PUnit.unit.{u + 1}).comp (prodProjSnd PUnit.{u + 1} S) =
          prodProjFst PUnit.{u + 1} S := ContinuousMap.ext fun _ => rfl
      rw [e'] at h'
      rw [h']
      simp only [L, LinearMap.comp_apply, LinearMap.flip_apply]
      abel
    rw [← sub_eq_zero.1 key, q.apply_symm_apply]

/-- Outside the degree of a sphere class all classes come from a point. -/
theorem pointClasses_eq_top_of_isSphereClass (hx : IsSphereClass R d x e) (hn : n ≠ d) :
    pointClasses R S n = ⊤ := by
  refine eq_top_iff.2 fun c _ => ?_
  rcases eq_or_ne n 0 with rfl | h0
  · obtain ⟨α, hα⟩ := hx.low PUnit.{u + 1} 0 (Nat.pos_of_ne_zero hn.symm)
      (singularCohomologyB.map R R 0 (prodProjSnd PUnit.{u + 1} S) c)
    refine ⟨α, ?_⟩
    have h := congrArg (singularCohomologyB.map R R 0 (pointProdSection S)) hα
    rw [singularCohomologyB.map_map, singularCohomologyB.map_map] at h
    exact h.trans (LinearMap.congr_fun (singularCohomologyB.map_id R R 0) c)
  · have := subsingleton_of_isSphereClass hx h0 hn
    exact (Subsingleton.elim 0 c) ▸ zero_mem _

end Sphere

/-- The unit sphere of `ℝ^(d+1)`. -/
abbrev unitSphere (d : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- **A reflection of a sphere acts by `-1` modulo the classes of a point.** -/
theorem map_sphereReflection_add_self_mem (d : ℕ) (v : unitSphere d)
    (c : singularCohomologyB R (unitSphere d) R d) :
    singularCohomologyB.map R R d (sphereReflection v) c + c ∈
      pointClasses R (unitSphere d) d := by
  rcases d with - | d
  · have hfin : Finite (unitSphere 0) :=
      Finite.of_equiv _ (EuclideanSpace.sphereZeroHomeomorphBool v).symm.toEquiv
    have hj : ∀ x y : unitSphere 0, Joined x y → x = y := eq_of_joined_of_totallyDisconnectedSpace
    have hv : ∀ x : unitSphere 0, x = v ∨ x = -v := fun x => by
      let E := EuclideanSpace.sphereZeroHomeomorphBool v
      by_contra h
      push Not at h
      have hne : E (-v) ≠ E v := fun he => ne_neg_of_mem_unit_sphere ℝ v (E.injective he).symm
      exact h.2 (E.injective <| by
        have h1 := fun he => h.1 (E.injective he)
        revert h1 hne
        cases E x <;> cases E v <;> cases E (-v) <;> simp)
    induction c using Submodule.Quotient.induction_on with
    | _ φ =>
      let s : R := (φ : singularCochain (unitSphere 0) R 0) (SingularSimplex.vertexAt v) +
        (φ : singularCochain (unitSphere 0) R 0) (SingularSimplex.vertexAt (-v))
      refine ⟨(singularCohomologyZeroEquivOfPathConnected R PUnit.{1} R).symm s,
        (singularCohomologyZeroEquivFun R (unitSphere 0) R hj).injective (funext fun x => ?_)⟩
      obtain ⟨ψ, hψ⟩ := Submodule.Quotient.mk_surjective _
        ((singularCohomologyZeroEquivOfPathConnected R PUnit.{1} R).symm s)
      have hs : (ψ : singularCochain PUnit.{1} R 0) (SingularSimplex.vertexAt PUnit.unit) = s := by
        rw [← singularCohomologyZeroEquivOfPathConnected_mk ψ PUnit.unit, hψ,
          LinearEquiv.apply_symm_apply]
      rw [← hψ, singularCohomologyB.map_mk]
      refine (singularCohomologyZeroEquivFun_mk hj _ x).trans (hs.trans ?_)
      refine Eq.trans ?_ (singularCohomologyZeroEquivFun_mk hj
        (singularCocycleMap R R 0 (sphereReflection v) φ + φ) x).symm
      rcases hv x with rfl | rfl
      · change _ = (φ : singularCochain (unitSphere 0) R 0)
          (SingularSimplex.vertexAt (sphereReflection x x)) + _
        rw [sphereReflection_apply_self, add_comm]
      · change _ = (φ : singularCochain (unitSphere 0) R 0)
          (SingularSimplex.vertexAt (sphereReflection v (-v))) + _
        rw [show sphereReflection v (-v) = v by
          rw [← sphereReflection_apply_self v, sphereReflection_involutive v]]
  · rw [map_sphereReflection R R v c fun w => ?_, neg_add_cancel]
    · exact zero_mem _
    have := contractibleSpace_sphere_compl_singleton w
    exact subsingleton_singularCohomology_of_contractibleSpace R _ R (Nat.succ_ne_zero d)

section Cover

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : Set Y} {r : ℝ}

/-- In the other degrees all classes of the nearby fibre come from a point. -/
theorem pointClasses_quadraticCover_eq_top (hC : Convex ℝ C) {y₀ : Y} (hy₀ : y₀ ∈ C)
    (hr : 0 < r) {d n : ℕ} (hn : n ≠ d) :
    pointClasses R (quadraticCover C (EuclideanSpace ℝ (Fin (d + 1))) r) n = ⊤ := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere R d
  refine eq_top_iff.2 fun c _ => ?_
  obtain ⟨c, rfl⟩ := (bijective_map_quadraticCoverProj R R hC hy₀ hr n).2 c
  exact map_mem_pointClasses _ (pointClasses_eq_top_of_isSphereClass hx hn ▸ Submodule.mem_top)

end Cover

end FarTopology.SkeinFloer
