import Canon.Lemmas.MainEquivalence.HighestParts.LeviArcs
import Canon.Lemmas.MainEquivalence.HighestParts.SplitChains

/-!
# Middle bundles with small poles are bundles of the Levi subgroup

Chains of three bundles of a closed subgroup are chains with a bundle of the group in the middle,
and have the same maps.  For a Levi subgroup, a middle bundle with small poles comes locally from a
bundle of the subgroup.

## Main results

* `SatakeTheory.OneLabel.bijective_splitMiddle_map`
* `SatakeTheory.OneLabel.exists_hom_splitMiddle`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra RootPairing SatakeTheory
  SatakeTheory.Parabolic
open scoped PowerSeries LaurentSeries

namespace HopfAlgebra.Points

variable {k H L : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {π : H →ₐc[k] L} (hπ : Function.Surjective π) {R : Type*} [CommRing R] [Algebra k R]

include hπ

/-- Points of a closed subgroup are known in the group. -/
theorem comap_injective : Function.Injective (comap π : Points k L R → Points k H R) :=
  fun g g' h => Units.ext (WithConv.ext (AlgHom.ext fun x => by
    obtain ⟨a, rfl⟩ := hπ x
    exact congrArg (fun y : Points k H R => pointHom y a) h))

/-- A point that satisfies the equations of a closed subgroup is a point of the subgroup. -/
theorem exists_comap_eq {g : Points k H R} (hg : ∀ a, π a = 0 → pointHom g a = 0) :
    ∃ y : Points k L R, comap π y = g :=
  ⟨ofAlgHom k L (AlgHom.liftOfSurjective (π : H →ₐ[k] L) hπ (pointHom g) hg),
    Units.ext (WithConv.ext (AlgHom.liftOfSurjective_comp (π : H →ₐ[k] L) hπ (pointHom g) hg))⟩

end HopfAlgebra.Points

namespace SatakeTheory.OneLabel

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {π : H →ₐc[k] L}

/-- Loops of a closed subgroup that are arcs of the group are arcs of the subgroup. -/
theorem comap_mem_range_iff (hπ : Function.Surjective π) {R : CommAlgCat.{u} k}
    {g : LoopGroup k L R} : Points.comap π g ∈ (ArcGroup.toLoopGroup k H R).range ↔
      g ∈ (ArcGroup.toLoopGroup k L R).range := by
  refine ⟨?_, LoopChain.comap_mem_range π⟩
  rintro ⟨a, ha⟩
  obtain ⟨b, rfl⟩ := Points.exists_comap_eq hπ (g := a) fun x hx =>
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by
      refine (congrArg (fun y : LoopGroup k H R => pointHom y x) ha).trans ?_
      rw [map_zero]
      exact (congrArg (pointHom g) hx).trans (map_zero _)
  exact ⟨b, Points.comap_injective hπ ha⟩

section Maps

variable {x : L} (hx : IsGroupLikeElem k x) (d : ℤ)

/-- **Chains with the induced bundle in the middle** have the same maps. -/
theorem bijective_splitMiddle_map (hπ : Function.Surjective π)
    (P Q : (degreeChains hx d (2 : Fin 3) 0).obj) :
    Function.Bijective ((splitMiddle hx d π).map : (P ⟶ Q) → _) := by
  constructor
  · intro f g h
    have h' : (restrictDegree hx d ![0, 2] 1 0).map f = (restrictDegree hx d ![0, 2] 1 0).map g :=
      congrArg AddedBundle.Hom.point h
    refine ObjectProperty.hom_ext _ (LoopChain.Hom.ext ?_ ?_)
    · exact congrArg (fun m => LoopChain.Hom.change m.hom) h'
    · exact congrArg (fun m => LoopChain.Hom.shift m.hom) h'
  · intro h
    let c : LoopChain.Hom ((restrictDegree hx d ![0, 2] 1 0).obj P).obj
      ((restrictDegree hx d ![0, 2] 1 0).obj Q).obj := (AddedBundle.Hom.point h).hom
    let e : DiscChange P.obj.base Q.obj.base := c.change
    let s : LoopGroup k L Q.obj.base := c.shift
    have h₁ : (Q.obj.loop 1)⁻¹ * s * e.loops L (P.obj.loop 1) ∈
        (ArcGroup.toLoopGroup k L Q.obj.base).range := by
      refine (comap_mem_range_iff hπ).1 ?_
      rw [map_mul, map_mul, map_inv]
      exact AddedBundle.Hom.isArc h
    exact ⟨ObjectProperty.homMk (show LoopChain.Hom P.obj Q.obj from ⟨e, s, Fin.cases (c.isArc 0)
      (Fin.cases h₁ (Fin.cases (c.isArc 1) fun i => i.elim0))⟩), rfl⟩

end Maps

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {l : X →+ ℤ}
  {V : FDComod.{u, u} k H} {χ : X} {v : V} {ξ : V →ₗ[k] k} (hH : IsReductive k H)
  (B : BorelTorus k H X) (hl : B.IsDominant l)
  (hχ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c χ = 0))
  (hv : FDComod.weightSpace B.torus V χ = k ∙ v) (hξv : ξ v = 1)
  (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace B.torus V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace B.torus V ν ≠ ⊥ → l ν < l χ)
  (hπ : Function.Surjective π) (hker : RingHom.ker π = fixedIdeal (innerAction B.torus) l)
  [Simple V] (hV : B.IsHighestWeight V χ) (hx : IsGroupLikeElem k (π (FDComod.coeffMap V ξ v)))
  {a b : ℤ}

include hH hl hχ hv hξv hξ hlt hπ hker hV

/-- **Middle bundles with small poles** come locally from bundles of the Levi subgroup. -/
theorem exists_hom_splitMiddle (P : (addedBundle (induceDegree hx (a + b) π (1 : Fin 2) 0)).obj)
    (ha : LoopChain.hasPoles V a (none : Option (Fin 2)) (some 0) ((addedChain _).obj P))
    (hb : LoopChain.hasPoles V b (some 1 : Option (Fin 2)) none ((addedChain _).obj P))
    (p : PrimeSpectrum ((addedBundle (induceDegree hx (a + b) π (1 : Fin 2) 0)).p.obj P)) :
    ∃ (Q : (degreeChains hx (a + b) (2 : Fin 3) 0).obj)
      (m : P ⟶ (splitMiddle hx (a + b) π).obj Q),
        ((addedBundle _).p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap ((addedBundle _).p.map m).hom.toRingHom) := by
  let P₀ : AddedBundle (induceDegree hx (a + b) π (1 : Fin 2) 0) := P
  let Q₀ : LoopChain k L (Fin 2) := P₀.point.obj
  let w : LoopGroup k H Q₀.base := P₀.loop
  let g : LoopGroup k H Q₀.base := (Points.comap π (Q₀.loop 1))⁻¹ * w
  obtain ⟨u, hu, hu'⟩ := P₀.point.property
  obtain ⟨f, hfp, hf⟩ := MainEquivalence.exists_arc_mul_mem_levi hH B hl hχ hv hξv hξ hlt hV
    (R := Q₀.base) (g := g) (m := Points.comap π (Q₀.between 1 0)) (a := b) (b := a)
    (fun y hy => by
      rw [← hker] at hy
      exact (congrArg (pointHom (Q₀.between 1 0)) hy).trans (map_zero _)) hb (by
      have e : g⁻¹ * Points.comap π (Q₀.between 1 0) = w⁻¹ * Points.comap π (Q₀.loop 0) := by
        rw [LoopChain.between, map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc,
          mul_inv_cancel_left]
      rw [e]
      exact ha) ⟨u, hu, by
      rw [add_comm b a]
      exact hu'⟩ p
  let S : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away f)
  let φ : Q₀.base ⟶ S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k Q₀.base _)
  let c : DiscChange Q₀.base S := DiscChange.ofUnit φ 1
  obtain ⟨n, hn⟩ := hf c (IsLocalization.Away.algebraMap_isUnit f)
  obtain ⟨y, hy⟩ := Points.exists_comap_eq hπ fun y hy => hn y (hker.le hy)
  let Q : LoopChain k L (Fin 3) :=
    ⟨S, ![c.loops L (Q₀.loop 0), c.loops L (Q₀.loop 1) * y, c.loops L (Q₀.loop 1)]⟩
  have hQ : LoopChain.hasDegree (π (FDComod.coeffMap V ξ v)) (a + b) (1 : Fin 2) 0
      (LoopChain.push Q₀ φ) :=
    LoopChain.hasDegree.map hx (show Q₀ ⟶ LoopChain.push Q₀ φ from LoopChain.toPush Q₀ φ)
      P₀.point.property
  have h1 (r : LoopGroup k L S) : r⁻¹ * 1 * r ∈ (ArcGroup.toLoopGroup k L S).range := by
    rw [mul_one, inv_mul_cancel]
    exact one_mem _
  have e : Points.comap π (c.loops L (Q₀.loop 1) * y) =
      c.loops H w * ArcGroup.toLoopGroup k H S n := by
    rw [map_mul, hy, ← mul_assoc]
    change c.loops H (Points.comap π (Q₀.loop 1)) * c.loops H g * _ = _
    rw [← map_mul, mul_inv_cancel_left]
  have hn : (Points.comap π (c.loops L (Q₀.loop 1) * y))⁻¹ * Points.comap π 1 * c.loops H w ∈
      (ArcGroup.toLoopGroup k H S).range := by
    rw [e, map_one, mul_one, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact inv_mem ⟨n, rfl⟩
  refine ⟨⟨Q, hQ⟩, (⟨ObjectProperty.homMk (show LoopChain.Hom Q₀ _ from ⟨c, 1, Fin.cases (h1 _)
    (Fin.cases (h1 _) fun i => i.elim0)⟩), ?_⟩ : AddedBundle.Hom P₀ _), ?_, ?_⟩
  · exact hn
  · have h : (algebraMap Q₀.base (Localization.Away f)).Smooth :=
      RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away f)
    exact h
  · exact (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).ge hfp

end SatakeTheory.OneLabel

end
