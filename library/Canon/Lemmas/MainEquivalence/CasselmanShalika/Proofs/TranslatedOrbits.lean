import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitPoints
import Canon.Lemmas.MainEquivalence.CasselmanShalika.ReachedPoints

/-!
# Loops off the orbits, translated

Let `u` be a loop over polynomials such that the points of the orbit of `t ^ κ` for small poles,
translated by `u`, lie in that for higher poles.  Then a loop off the second orbit, translated by
the inverse of `u`, is off the first one.

## Main results

* `MvPolynomial.exists_algEquiv_map`: isomorphisms of polynomial algebras over other rings.
* `SatakeTheory.OneLabel.mem_avoiding_of_reachedBy`: loops off an orbit.
* `SatakeTheory.OneLabel.inv_mul_orbitLoop_mem`: the universal loops, over an algebra.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra SatakeTheory.MainEquivalence
open LanglandsTheory.Kashiwara (avoiding)
open LaurentSeries (mapCoeffAlgHom)
open MvPolynomial (aevalTower mapAlgHom algHom_ext)
open Multiplicative (ofAdd)

namespace MvPolynomial

/-- Isomorphisms of polynomial algebras are kept by changes of the coefficients. -/
theorem exists_algEquiv_map {k : Type*} (R : Type*) [CommRing k] [CommRing R] [Algebra k R]
    {σ τ I : Type*} (e : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ (MvPolynomial I k)) :
    ∃ e' : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ (MvPolynomial I R), ∀ p,
      e' (mapAlgHom (Algebra.ofId k R) p) = mapAlgHom (mapAlgHom (Algebra.ofId k R)) (e p) := by
  let ν : MvPolynomial σ k →ₐ[k] MvPolynomial σ R := mapAlgHom (Algebra.ofId k R)
  let μ : MvPolynomial τ (MvPolynomial I k) →ₐ[k] MvPolynomial τ (MvPolynomial I R) :=
    mapAlgHom (mapAlgHom (Algebra.ofId k R))
  let g : MvPolynomial σ R →ₐ[R] MvPolynomial τ (MvPolynomial I R) := aeval fun a => μ (e (X a))
  let h : MvPolynomial τ (MvPolynomial I R) →ₐ[R] MvPolynomial σ R :=
    aevalTower (aeval fun i => ν (e.symm (C (X i)))) fun t => ν (e.symm (X t))
  have hg (p) : g (ν p) = μ (e p) := by
    have : (g.restrictScalars k).comp ν = μ.comp e.toAlgHom := algHom_ext fun i => by simp [g, ν]
    exact DFunLike.congr_fun this p
  have hh (q) : h (μ q) = ν (e.symm q) := by
    have : (h.restrictScalars k).comp μ = ν.comp e.symm.toAlgHom := by
      refine algHom_ext' (algHom_ext fun i => ?_) fun i => ?_
      · simp [h, μ]
      · simp [h, μ]
    exact DFunLike.congr_fun this q
  refine ⟨AlgEquiv.ofAlgHom g h ?_ ?_, hg⟩
  · refine algHom_ext' (algHom_ext fun i => ?_) fun i => ?_
    · have := hg (e.symm (C (X i)))
      simpa [h, μ] using this
    · have := hg (e.symm (X i))
      simpa [h, μ] using this
  · refine algHom_ext fun i => ?_
    have := hh (e (X i))
    simpa [g, ν] using this

end MvPolynomial

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A point of the affine Grassmannian that a loop reaches is a value of it, up to arcs. -/
theorem exists_of_mem_reachedBy {A : CommAlgCat.{u} k} {g : LoopGroup k H A} {Q : FramedChain k H 1}
    (h : Q ∈ reachedBy g) : ∃ f : A →ₐ[k] Q.base,
      (Q.loop 0)⁻¹ * pointsMap k H (mapCoeffAlgHom f) g ∈
        (ArcGroup.toLoopGroup k H Q.base).range := by
  obtain ⟨⟨R, φ⟩, ⟨m⟩⟩ := h
  refine ⟨(φ ≫ FramedChain.Hom.base m).hom, ?_⟩
  have e : (DiscChange.ofUnit (FramedChain.Hom.base m) 1).loops H
      ((LoopFamily.ofLoop g).loop ⟨R, φ⟩) =
        pointsMap k H (mapCoeffAlgHom (φ ≫ FramedChain.Hom.base m).hom) g := by
    refine (DiscChange.loops_ofUnit_one _ _).trans ?_
    exact (congrArg _ (DiscChange.loops_ofUnit_one _ _)).trans (pointsMap_pointsMap _ _ _)
  rw [← e]
  exact FramedChain.Hom.isArc m 0

/-- Values of values of a loop. -/
theorem pointsMap_mapCoeff_eq {R S T : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [CommRing T] [Algebra k T] {f : R →ₐ[k] S} {g : S →ₐ[k] T} {h : R →ₐ[k] T} (hfg : g.comp f = h)
    (x : LoopGroup k H R) : pointsMap k H (mapCoeffAlgHom g) (pointsMap k H (mapCoeffAlgHom f) x) =
      pointsMap k H (mapCoeffAlgHom h) x := by
  subst hfg
  exact pointsMap_pointsMap _ _ _

variable {ι : Type u} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y}
  {b : D.P.Base} {m m' : ι → ℤ} {κ : Y} {I : Type u} {u : LoopGroup k H (MvPolynomial I k)}
  {f : MvPolynomial (D.OrbitIndex b m' κ) k →ₐ[k]
    MvPolynomial (D.OrbitIndex b m κ) (MvPolynomial I k)}
  (hf : (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m' κ k) *
        constantLoop k H (.of k _) (D.tpow (ofAdd κ)))⁻¹ *
      (pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k (MvPolynomial I k) _)) u *
        D.orbitLoop b m κ (MvPolynomial I k) * constantLoop k H (.of k _) (D.tpow (ofAdd κ))) ∈
          (ArcGroup.toLoopGroup k H _).range)
  {B : CommAlgCat.{u} k} {g : LoopGroup k H B}

include hf in
/-- **Loops off an orbit**, translated, are off the other one. -/
theorem mem_avoiding_of_reachedBy (hg : (⟨B, fun _ => g⟩ : FramedChain k H 1) ∈
      avoiding (framedChains k H 1) {Q | ∃ z, Nonempty ((orbitPoint D b m' κ).obj z ⟶ Q)})
    {Q : (framedChains k H 1).obj} (hQ : Q ∈ reachedBy (A := .of k (MvPolynomial I B))
      ((pointsMap k H (mapCoeffAlgHom (mapAlgHom (Algebra.ofId k B))) u)⁻¹ *
        pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k B (MvPolynomial I B))) g)) :
    Q ∈ avoiding (framedChains k H 1) {Q | ∃ z, Nonempty ((orbitPoint D b m κ).obj z ⟶ Q)} := by
  intro (Q' : FramedChain k H 1) q hn hQ'
  obtain ⟨φ, hφ⟩ := exists_of_mem_reachedBy (mem_reachedBy_of_hom q hQ)
  obtain ⟨ψ, hψ⟩ := exists_of_mem_reachedBy hQ'
  let ev : MvPolynomial (D.OrbitIndex b m κ) (MvPolynomial I k) →ₐ[k] Q'.base :=
    aevalTower (φ.comp (mapAlgHom (Algebra.ofId k B))) fun t => ψ (MvPolynomial.X t)
  let χ : B →ₐ[k] Q'.base := φ.comp (IsScalarTower.toAlgHom k B (MvPolynomial I B))
  let P : FramedChain k H 1 := ⟨B, fun _ => g⟩
  let F : CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m' κ) k) ⟶ Q'.base :=
    CommAlgCat.ofHom (ev.comp f)
  refine hg (P.push (S := Q'.base) (CommAlgCat.ofHom χ)) (P.toPush _) hn ⟨⟨Q'.base, F⟩,
    LoopFamily.nonempty_point_hom _ (P.push (S := Q'.base) (CommAlgCat.ofHom χ)) F ?_⟩
  have h₁ : (P.push (S := Q'.base) (CommAlgCat.ofHom χ)).loop 0 =
    pointsMap k H (mapCoeffAlgHom χ) g := DiscChange.loops_ofUnit_one _ _
  have hC {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] (σ : A →ₐ[k] A') :
      pointsMap k H (mapCoeffAlgHom σ) (constantLoop k H (.of k A) (D.tpow (ofAdd κ))) =
        constantLoop k H (.of k A') (D.tpow (ofAdd κ)) :=
    map_constantLoop k H (CommAlgCat.ofHom σ) _
  have hN : pointsMap k H (mapCoeffAlgHom ev) (D.orbitLoop b m κ (MvPolynomial I k)) =
      pointsMap k H (mapCoeffAlgHom ψ) (D.orbitLoop b m κ k) := by
    rw [← D.map_orbitLoop_eq b m κ (f := mapAlgHom (Algebra.ofId k (MvPolynomial I k))) (by simp)]
    refine pointsMap_mapCoeff_eq ?_ _
    exact algHom_ext fun t => (congrArg ev (MvPolynomial.map_X _ t)).trans
      (MvPolynomial.aevalTower_X _ _ _)
  have hU : pointsMap k H (mapCoeffAlgHom ev)
      (pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k (MvPolynomial I k) _)) u) =
        pointsMap k H (mapCoeffAlgHom (φ.comp (mapAlgHom (Algebra.ofId k B)))) u :=
    pointsMap_mapCoeff_eq (algHom_ext fun t => MvPolynomial.aevalTower_C _ _ _) _
  have hF : pointsMap k H (mapCoeffAlgHom ev) (pointsMap k H (mapCoeffAlgHom f)
      (D.orbitLoop b m' κ k)) = pointsMap k H (mapCoeffAlgHom F.hom) (D.orbitLoop b m' κ k) :=
    pointsMap_mapCoeff_eq rfl _
  have h₂ := map_mem_range_toLoopGroup hf ev
  rw [map_mul, map_inv, map_mul, map_mul, map_mul, hF, hU, hN, hC] at h₂
  rw [map_mul, hC] at hψ
  rw [map_mul, map_inv, pointsMap_mapCoeff_eq rfl, pointsMap_mapCoeff_eq (h := χ) rfl] at hφ
  have h₃ : (pointsMap k H (mapCoeffAlgHom F.hom) (D.orbitLoop b m' κ k) *
      constantLoop k H (.of k Q'.base) (D.tpow (ofAdd κ)))⁻¹ * pointsMap k H (mapCoeffAlgHom χ) g ∈
        (ArcGroup.toLoopGroup k H Q'.base).range := by
    convert mul_mem (mul_mem h₂ (inv_mem hψ)) hφ using 1
    group
  rw [h₁, map_mul, hC]
  exact h₃

omit hf in
/-- The universal loops of the two orbits agree over each algebra, up to arcs and the
translation. -/
theorem inv_mul_orbitLoop_mem {B : Type u} [CommRing B] [Algebra k B]
    {e : MvPolynomial (D.OrbitIndex b m' κ) k →ₐ[k]
      MvPolynomial (D.OrbitIndex b m κ) (MvPolynomial I k)}
    (he : (pointsMap k H (mapCoeffAlgHom e) (D.orbitLoop b m' κ k))⁻¹ *
      (pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k (MvPolynomial I k) _)) u *
        D.orbitLoop b m κ (MvPolynomial I k)) ∈ (ArcGroup.toLoopGroup k H _).range)
    {e' : MvPolynomial (D.OrbitIndex b m' κ) B →ₐ[k]
      MvPolynomial (D.OrbitIndex b m κ) (MvPolynomial I B)}
    (he' : ∀ p, e' (mapAlgHom (Algebra.ofId k B) p) =
      mapAlgHom (mapAlgHom (Algebra.ofId k B)) (e p)) :
    (D.orbitLoop b m κ (MvPolynomial I B))⁻¹ *
        (pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k (MvPolynomial I B) _))
          (pointsMap k H (mapCoeffAlgHom (mapAlgHom (Algebra.ofId k B))) u))⁻¹ *
        pointsMap k H (mapCoeffAlgHom e') (D.orbitLoop b m' κ B) ∈
      (ArcGroup.toLoopGroup k H _).range := by
  let σ : MvPolynomial (D.OrbitIndex b m κ) (MvPolynomial I k) →ₐ[k]
    MvPolynomial (D.OrbitIndex b m κ) (MvPolynomial I B) :=
      mapAlgHom (mapAlgHom (Algebra.ofId k B))
  have h := inv_mem (map_mem_range_toLoopGroup he σ)
  have h₁ : pointsMap k H (mapCoeffAlgHom σ) (D.orbitLoop b m κ (MvPolynomial I k)) =
      D.orbitLoop b m κ (MvPolynomial I B) :=
    D.map_orbitLoop_eq b m κ fun i => MvPolynomial.map_X _ i
  have h₂ : pointsMap k H (mapCoeffAlgHom e') (D.orbitLoop b m' κ B) =
      pointsMap k H (mapCoeffAlgHom σ)
        (pointsMap k H (mapCoeffAlgHom e) (D.orbitLoop b m' κ k)) := by
    rw [← D.map_orbitLoop_eq b m' κ (f := mapAlgHom (Algebra.ofId k B)) (by simp)]
    exact (pointsMap_mapCoeff_eq (AlgHom.ext he') _).trans (pointsMap_mapCoeff_eq rfl _).symm
  have h₃ : pointsMap k H (mapCoeffAlgHom σ)
      (pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k (MvPolynomial I k) _)) u) =
        pointsMap k H (mapCoeffAlgHom (IsScalarTower.toAlgHom k (MvPolynomial I B) _))
          (pointsMap k H (mapCoeffAlgHom (mapAlgHom (Algebra.ofId k B))) u) := by
    refine (pointsMap_mapCoeff_eq ?_ _).trans (pointsMap_mapCoeff_eq rfl _).symm
    exact AlgHom.ext fun p => MvPolynomial.map_C _ p
  rw [map_mul, map_inv, map_mul, h₁, ← h₂, h₃] at h
  convert h using 1
  group

end SatakeTheory.OneLabel
