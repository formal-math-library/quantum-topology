/-
Real first classes under maps that are bijective on fundamental groups and under restriction to
pieces.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Topology.CircleMaps
import Canon.Other.Proofs.Manifold.RealFirstCohomology
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Real first classes of pieces

A map bijective on fundamental groups is bijective on real classes; classes of finitely many
clopen pieces are restrictions of classes of the space; a map to the circle without a lift that
is constant on a piece gives a class which dies on that piece.

## Main results

* `Canon.RealFirstCohomology.bijective_map_of_bijective`
* `Canon.RealFirstCohomology.sum_finrank_le_of_isClopen`
* `Canon.RealFirstCohomology.not_injective_map_of_circleMap`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon.RealFirstCohomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map that is bijective on fundamental groups is bijective on real first cohomology. -/
theorem bijective_map_of_bijective [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y))
    (x : X) (hf : Bijective (FundamentalGroup.map f x)) :
    Bijective (RealFirstCohomology.map f) := by
  have hab : Bijective (AbelianizedFundamentalGroup.map f x) :=
    (MulEquiv.toAdditive (MulEquiv.ofBijective _ hf).abelianizationCongr).bijective
  let e₁ := (Hurewicz.hurewiczIso x).toLinearEquiv
  let e₂ := (Hurewicz.hurewiczIso (f x)).toLinearEquiv
  have hH : Bijective (singularHomologyMap 1 f) := by
    have h : (singularHomologyMap 1 f : singularHomology 1 X → singularHomology 1 Y) =
        e₂ ∘ AbelianizedFundamentalGroup.map f x ∘ e₁.symm := funext fun a => by
      obtain ⟨b, rfl⟩ := e₁.surjective a
      simp only [Function.comp_apply, LinearEquiv.symm_apply_apply]
      exact Hurewicz.toHomology_naturality x f b
    rw [h]
    exact e₂.bijective.comp (hab.comp e₁.symm.bijective)
  let e := AddEquiv.ofBijective _ hH
  exact ⟨fun u v h => AddMonoidHom.ext fun a => by
      obtain ⟨b, rfl⟩ := hH.2 a
      exact DFunLike.congr_fun h b,
    fun w => ⟨w.comp e.symm.toAddMonoidHom, AddMonoidHom.ext fun b => congrArg w
      (e.symm_apply_apply b)⟩⟩

/-- A constant map is zero on real first cohomology. -/
theorem map_const (y : Y) : RealFirstCohomology.map (ContinuousMap.const X y) = 0 := by
  refine LinearMap.ext fun u => AddMonoidHom.ext fun a => ?_
  have : PathConnectedSpace Unit := PathConnectedSpace.mk inferInstance
    fun s t => Subsingleton.elim s t ▸ Joined.refl s
  have : Subsingleton (FundamentalGroup Unit ()) := ⟨fun p q => by
    induction p using Quotient.inductionOn with | _ p
    induction q using Quotient.inductionOn with | _ q
    exact congrArg _ (Path.ext (funext fun _ => Subsingleton.elim _ _))⟩
  have : Subsingleton (AbelianizedFundamentalGroup Unit ()) := ⟨fun a b => by
    obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective a.toMul
    obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective b.toMul
    exact congrArg Additive.ofMul
      (hp.symm.trans ((congrArg QuotientGroup.mk (Subsingleton.elim p q)).trans hq))⟩
  have : Subsingleton (singularHomology 1 Unit) :=
    ⟨fun a b => (Hurewicz.hurewiczIso ()).toLinearEquiv.symm.injective
      (Subsingleton.elim (α := AbelianizedFundamentalGroup Unit ()) _ _)⟩
  show u (singularHomologyMap 1 (ContinuousMap.const X y) a) = 0
  rw [show ContinuousMap.const X y = (ContinuousMap.const Unit y).comp (ContinuousMap.const X ())
    from rfl, singularHomologyMap_comp, Subsingleton.elim (singularHomologyMap 1
      (ContinuousMap.const X ()) a) 0, map_zero, map_zero]

/-- The classes of disjoint clopen pieces are restrictions of classes of the whole, so their
dimensions add up to at most that of the whole. -/
theorem sum_finrank_le_of_isClopen [FiniteDimensional ℝ (RealFirstCohomology X)] {ι : Type}
    [Fintype ι] (K : ι → Set X) (hK : ∀ i, IsClopen (K i)) (hne : ∀ i, (K i).Nonempty)
    (hd : Pairwise (Disjoint on K)) :
    ∑ i, Module.finrank ℝ (RealFirstCohomology (K i)) ≤
      Module.finrank ℝ (RealFirstCohomology X) := by
  classical
  let v : ∀ i, C(K i, X) := fun i => ⟨Subtype.val, continuous_subtype_val⟩
  let s : ∀ i, C(X, K i) := fun i =>
    ⟨fun y => if h : y ∈ K i then ⟨y, h⟩ else ⟨_, (hne i).choose_spec⟩, by
      refine continuous_iff_continuousAt.2 fun y => IsInducing.subtypeVal.continuousAt_iff.2 ?_
      by_cases hy : y ∈ K i
      · refine continuousAt_id.congr ?_
        filter_upwards [(hK i).2.mem_nhds hy] with z hz
        simp [hz]
      · refine (continuousAt_const (y := (hne i).choose)).congr ?_
        filter_upwards [(hK i).1.isOpen_compl.mem_nhds hy] with z hz
        simp [show z ∉ K i from hz]⟩
  let res : RealFirstCohomology X →ₗ[ℝ] ∀ i, RealFirstCohomology (K i) :=
    LinearMap.pi fun i => RealFirstCohomology.map (v i)
  have hsurj : Surjective res := fun w => by
    refine ⟨∑ i, RealFirstCohomology.map (s i) (w i), funext fun j => ?_⟩
    show RealFirstCohomology.map (v j) (∑ i, RealFirstCohomology.map (s i) (w i)) = w j
    rw [map_sum, Finset.sum_eq_single j]
    · refine AddMonoidHom.ext fun a => ?_
      show w j (singularHomologyMap 1 (s j) (singularHomologyMap 1 (v j) a)) = w j a
      rw [← singularHomologyMap_comp, show (s j).comp (v j) = ContinuousMap.id (K j) from
        ContinuousMap.ext fun y => dif_pos y.2, singularHomologyMap_id]
    · intro i _ hij
      have hc : (s i).comp (v j) = ContinuousMap.const (K j) ⟨_, (hne i).choose_spec⟩ :=
        ContinuousMap.ext fun y => dif_neg fun hy => (hd hij).le_bot ⟨hy, y.2⟩
      refine AddMonoidHom.ext fun a => ?_
      show w i (singularHomologyMap 1 (s i) (singularHomologyMap 1 (v j) a)) = 0
      rw [← singularHomologyMap_comp, hc]
      exact DFunLike.congr_fun (LinearMap.congr_fun (map_const _) (w i)) a
    · exact fun h => absurd (Finset.mem_univ j) h
  have : FiniteDimensional ℝ (∀ i, RealFirstCohomology (K i)) := Module.Finite.of_surjective _ hsurj
  have : ∀ i, FiniteDimensional ℝ (RealFirstCohomology (K i)) := fun i =>
    Module.Finite.of_surjective (LinearMap.proj i : (∀ i, RealFirstCohomology (K i)) →ₗ[ℝ] _)
      fun u => ⟨Pi.single i u, by simp⟩
  rw [← Module.finrank_pi_fintype ℝ]
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

open CircleMaps in
/-- A map to the circle that has no lift and is constant on a piece gives a non-zero class that
dies on the piece. -/
theorem not_injective_map_of_circleMap [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [PathConnectedSpace Y] (j : C(Y, X)) (f : C(X, Circle)) (hj : ∀ y, f (j y) = 1)
    (hf : ¬ ∃ θ : C(X, ℝ), ∀ x, Circle.exp (θ x) = f x) :
    ¬ Injective (RealFirstCohomology.map j) := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  have ha : Circle.exp 0 = f (j y₀) := by rw [Circle.exp_zero, hj]
  let u : RealFirstCohomology X := (circleTurns f (j y₀) 0 ha).comp
    (Hurewicz.hurewiczIso (j y₀)).toLinearEquiv.symm.toLinearMap.toAddMonoidHom
  have hu : u ≠ 0 := fun h => hf <| exists_lift_of_circleTurns_eq_zero f (j y₀) 0 ha <|
    AddMonoidHom.ext fun z => by
      have h1 : circleTurns f (j y₀) 0 ha ((Hurewicz.hurewiczIso (j y₀)).toLinearEquiv.symm
          ((Hurewicz.hurewiczIso (j y₀)).toLinearEquiv z)) = 0 :=
        DFunLike.congr_fun h ((Hurewicz.hurewiczIso (j y₀)).toLinearEquiv z)
      rwa [LinearEquiv.symm_apply_apply] at h1
  refine fun hinj => hu (hinj ?_)
  rw [map_zero]
  refine AddMonoidHom.ext fun w => ?_
  obtain ⟨z, rfl⟩ := (Hurewicz.hurewiczIso y₀).toLinearEquiv.surjective w
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (Additive.toMul z)
  obtain rfl : abelianizedClass γ = z := congrArg Additive.ofMul hγ
  obtain ⟨q, rfl⟩ := Quotient.exists_rep γ
  show circleTurns f (j y₀) 0 ha ((Hurewicz.hurewiczIso (j y₀)).toLinearEquiv.symm
    (singularHomologyMap 1 j ((Hurewicz.toHomology y₀).hom _))) = 0
  rw [Hurewicz.toHomology_naturality y₀ j]
  show circleTurns f (j y₀) 0 ha ((Hurewicz.hurewiczIso (j y₀)).toLinearEquiv.symm
    ((Hurewicz.hurewiczIso (j y₀)).toLinearEquiv
      (abelianizedClass (FundamentalGroup.fromPath ⟦q.map j.continuous⟧)))) = 0
  rw [LinearEquiv.symm_apply_apply, circleTurns_abelianizedClass f (j y₀) 0 ha
    (q.map j.continuous) (ContinuousMap.const I 0) rfl fun t => ha.trans (by
      show f (j y₀) = f (j (q t))
      rw [hj, hj])]
  simp

end Canon.RealFirstCohomology
