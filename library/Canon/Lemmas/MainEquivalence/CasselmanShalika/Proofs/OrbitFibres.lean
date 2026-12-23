import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitStrata
import Canon.Lemmas.MainEquivalence.CasselmanShalika.PairPoints
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FibreDimension
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.EquivariantComplexes

/-!
# Fibres of crystals on pairs of loops at the loops in `N`

The complex of a crystal on pairs of loops at the universal loop in `N` has over a subvariety the
cohomology of its complexes at translations.

## Main definitions and results

* `SatakeTheory.MainEquivalence.unitPairComplex`: the complexes at the pairs of `1` and a loop.
* `SatakeTheory.MainEquivalence.isZero_homology_unitPairComplex`: families of translations up to arcs.
* `SatakeTheory.MainEquivalence.vanishesOver_orbitLoop`: this statement.
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry HopfAlgebra SatakeTheory.OneLabel
open DerivedCategory (homologyFunctor)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor.Joint (chartComplex derivedPullback VanishesOver
  nonempty_chartComplex_iso)

/-- The inverse image of a module that is zero. -/
theorem DerivedGeometry.SmoothCrystals.IsInverseImage.isZero {k R S : Type u} [Field k] [CommRing R]
    [Algebra k R] [Algebra.Smooth k R] [CommRing S] [Algebra k S] {φ : R →ₐ[k] S}
    {M : ModuleCat.{u} (differentialOperators k R)} {N : ModuleCat.{u} (differentialOperators k S)}
    (h : IsInverseImage φ M N) (hM : IsZero M) : IsZero N := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun c => (φ.commutes c).symm
  obtain ⟨i⟩ := h
  exact ((inverseImage k R S).map_isZero hM).of_iso i.symm

namespace SatakeTheory.MainEquivalence

/-- The affine space of a Whittaker orbit is smooth. -/
theorem smooth_orbitFunctions {k H ι X Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] [AddCommGroup Y] [Finite ι] {D : CellDatum k H ι X Y} {b : D.P.Base}
    {m : ι → ℤ} {ν : Y} : Algebra.Smooth k (MvPolynomial (D.OrbitIndex b m ν) k) :=
  ⟨inferInstance, inferInstance⟩

attribute [local instance] smooth_orbitFunctions smooth_unitPair

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {R S : Type u} [CommRing R] [Algebra k R]
  [Algebra.Smooth k R] [CommRing S] [Algebra k S] [Algebra.Smooth k S]

/-- **The complexes of crystals on pairs of loops** at the pair of `1` and the loop `u`. -/
def unitPairComplex (u : LoopGroup k H R) :
    StableHomotopy (isStableCategory_qcoh (loopPrestack k H (Fin 2)).deRham) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k R)) :=
  chartComplex (unitPair (R := .of k R) u)

/-- **Changes of the coordinate and arcs** give derived inverse images. -/
theorem nonempty_unitPairComplex_iso {σ : DiscChange (.of k R) (.of k S)} {u : LoopGroup k H R}
    {v : LoopGroup k H S} {a c : ArcGroup k H S} (h : v = ArcGroup.toLoopGroup k H S a *
      σ.loops H u * ArcGroup.toLoopGroup k H S c) :
    Nonempty (unitPairComplex u ⋙ derivedPullback σ.base.hom ≅ unitPairComplex v) := by
  obtain ⟨f, hf⟩ := exists_unitPair_hom (R := .of k R) (S := .of k S) σ h
  have := nonempty_chartComplex_iso f
  rwa [hf] at this

/-- The same for maps of algebras. -/
theorem nonempty_unitPairComplex_iso_of_map {g : R →ₐ[k] S} {u : LoopGroup k H R}
    {v : LoopGroup k H S} {a c : ArcGroup k H S} (h : v = ArcGroup.toLoopGroup k H S a *
      pointsMap k H (mapCoeffAlgHom g) u * ArcGroup.toLoopGroup k H S c) :
    Nonempty (unitPairComplex u ⋙ derivedPullback g ≅ unitPairComplex v) :=
  nonempty_unitPairComplex_iso (σ := .ofUnit (CommAlgCat.ofHom g) 1) (a := a) (c := c)
    (by rw [DiscChange.loops_ofUnit_one]; exact h)

/-- A change of the coordinate that moves a loop to its image under a map of algebras gives the same
derived inverse image as this map. -/
theorem nonempty_unitPairComplex_comp_iso {σ : DiscChange (.of k R) (.of k S)} {f g : R →ₐ[k] S}
    (hf : σ.base.hom = f) {u : LoopGroup k H R}
    (h : σ.loops H u = pointsMap k H (mapCoeffAlgHom g) u) :
    Nonempty (unitPairComplex u ⋙ derivedPullback f ≅ unitPairComplex u ⋙ derivedPullback g) := by
  subst hf
  obtain ⟨e₁⟩ := nonempty_unitPairComplex_iso (σ := σ) (u := u) (a := 1) (c := 1)
    (by rw [map_one, one_mul, mul_one])
  obtain ⟨e₂⟩ := nonempty_unitPairComplex_iso_of_map (g := g) (u := u) (a := 1) (c := 1)
    (h.trans (by rw [map_one, one_mul, mul_one]))
  exact ⟨e₁ ≪≫ e₂.symm⟩

variable (K : StableHomotopy (isStableCategory_qcoh (loopPrestack k H (Fin 2)).deRham))

/-- **The complex of a crystal at a family of translations**, up to arcs, has no cohomology in the
degrees where its complex at the translation has none. -/
theorem isZero_homology_unitPairComplex {u : LoopGroup k H R} {v : LoopGroup k H k} {g : R →ₐ[k] S}
    {a c : ArcGroup k H S} (h : pointsMap k H (mapCoeffAlgHom g) u = ArcGroup.toLoopGroup k H S a *
      constantLoop k H (.of k S) v * ArcGroup.toLoopGroup k H S c) {i : ℤ}
    (hi : IsZero ((homologyFunctor _ i).obj ((unitPairComplex v).obj K))) :
    IsZero ((homologyFunctor _ i).obj ((derivedPullback g).obj ((unitPairComplex u).obj K))) := by
  obtain ⟨e₁⟩ := nonempty_unitPairComplex_iso_of_map (g := g) (u := u) (a := 1) (c := 1)
    (by rw [map_one, one_mul, mul_one])
  obtain ⟨e₂⟩ := nonempty_unitPairComplex_iso_of_map (g := Algebra.ofId k S) (u := v) h
  exact ((SmoothCrystals.isInverseImage_homology (f := Algebra.ofId k S)
    (RingHom.flat_algebraMap_iff.2 inferInstance) _ i).isZero hi).of_iso
      ((homologyFunctor _ i).mapIso (e₁.app K ≪≫ (e₂.app K).symm))

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u}
  [Finite ι] (D : CellDatum k H ι X (X →+ ℤ)) [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base}
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hH F hroot hev htor hpos hlpos in
/-- **The fibres of a crystal at the loops in `N`** vanish below twice the dimension, if its
complexes at `t ^ μ` vanish below `⟨2ρ, μ⟩`, and where the character vanishes also in this degree,
if the complex at `1` vanishes in degree zero. -/
theorem vanishesOver_orbitLoop
    (hK : ∀ μ, P.IsDominant μ → ∀ i < μ P.twoRho,
      IsZero ((homologyFunctor _ i).obj ((unitPairComplex (P.loopPoint μ)).obj K)))
    (hK₀ : IsZero ((homologyFunctor _ 0).obj ((unitPairComplex (1 : LoopGroup k H k)).obj K)))
    (Q : Ideal (MvPolynomial (D.OrbitIndex b b.height (0 : X →+ ℤ)) k)) [Q.IsPrime] {d : ℕ}
    (hd : ringKrullDim (_ ⧸ Q) = d) :
    VanishesOver ((unitPairComplex (D.orbitLoop b b.height 0 k)).obj K) Q (2 * d) ∧
      (D.orbitCharacter b b.height 0 k ∈ Q →
        VanishesOver ((unitPairComplex (D.orbitLoop b b.height 0 k)).obj K) Q (2 * d + 1)) := by
  obtain ⟨B, hB, _, g, μ, a, c, hg, hμ, h, hd₁, hd₂⟩ :=
    exists_smooth_stratum hH D F hroot hev htor hpos hlpos Q hd
  have key {m : ℤ} (hm : ∀ i < m, IsZero ((homologyFunctor _ i).obj
      ((unitPairComplex (P.loopPoint μ)).obj K))) :
      VanishesOver ((unitPairComplex (D.orbitLoop b b.height 0 k)).obj K) Q m :=
    ⟨B, inferInstance, hB, inferInstance, g, hg, fun i hi =>
      isZero_homology_unitPairComplex K h (hm i hi)⟩
  refine ⟨key fun i hi => hK μ hμ i (hi.trans_le hd₁), fun hψ => ?_⟩
  obtain h' | h' := hd₁.lt_or_eq
  · exact key fun i hi => hK μ hμ i (by omega)
  obtain rfl := hd₂ hψ h'
  refine key fun i hi => ?_
  rw [AddMonoidHom.zero_apply] at h'
  obtain hi' | rfl := (show i ≤ 0 by omega).lt_or_eq
  · exact hK 0 hμ i hi'
  · rwa [show P.loopPoint 0 = 1 by
      rw [BorelTorus.loopPoint_eq_tpow hev htor, ofAdd_zero, map_one]]

end SatakeTheory.MainEquivalence
