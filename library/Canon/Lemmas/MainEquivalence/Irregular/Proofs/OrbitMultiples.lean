import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitCrystals
import Canon.Lemmas.MainEquivalence.Irregular.OrbitPointMaps
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.LatticeValues
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.UniversalOrbit
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PrestackMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ChainSupport

/-!
# Translated crystals on an orbit

A crystal on the affine Grassmannian with parameters is translated by a loop and multiplied by the
crystal that is the unit on an orbit and zero off it.

## Main results

* `SatakeTheory.MainEquivalence.exists_orbitMultiple`: the multiple.
* `SatakeTheory.MainEquivalence.exists_iso_translatedOrbit`: its complexes on the orbit.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra DerivedGeometry LanglandsTheory
  MonoidalCategory CartesianMonoidalCategory Opposite LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (ofFunctor deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (avoiding)
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

/-- Isomorphisms of values of functors with operators, in two steps. -/
theorem exists_iso_of_triangles {𝒜 𝒴 𝒢 𝒟 ℬ ι : Type*} [Category* 𝒜] [Category* 𝒴] [Category* 𝒢]
    [Category* 𝒟] [Category* ℬ] {τ : 𝒢 ⥤ 𝒜} {z : 𝒜 ⥤ 𝒴} {c : 𝒴 ⥤ 𝒟} {c' : 𝒢 ⥤ 𝒟}
    (l : τ ⋙ z ⋙ c ≅ c') {W : 𝒟 ⥤ ℬ} {T : 𝒴 ⥤ ℬ} (i : T ≅ c ⋙ W) {M : 𝒜} {G : 𝒢}
    (w : z.obj M ≅ z.obj (τ.obj G)) {μ : ι → (M ⟶ M)} {γ : ι → (G ⟶ G)}
    (hw : ∀ a, z.map (μ a) ≫ w.hom = w.hom ≫ z.map (τ.map (γ a))) :
    ∃ e : T.obj (z.obj M) ≅ W.obj (c'.obj G),
      ∀ a, T.map (z.map (μ a)) ≫ e.hom = e.hom ≫ W.map (c'.map (γ a)) := by
  refine ⟨i.app _ ≪≫ W.mapIso (c.mapIso w ≪≫ l.app G), fun a => ?_⟩
  have h₁ := i.hom.naturality (z.map (μ a))
  have h₂ := (c ⋙ W).congr_map (hw a)
  have h₃ := W.congr_map (l.hom.naturality (γ a))
  simp only [Functor.map_comp, Functor.comp_map] at h₁ h₂ h₃
  simp [reassoc_of% h₁, reassoc_of% h₂, h₃]

section Values

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)
  (m : ι → ℤ) (ν : Y) {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (u : LoopGroup k H S)

variable (S) in
/-- The universal point of an orbit is the point of a loop. -/
theorem exists_hom_universalOrbitPoint :
    ∃ f : framedLoop (orbitConstants D b m ν S) (D.orbitPoint b m ν S) ⟶
      (timesMap (orbitPoint D b m ν) _).obj (universalOrbitPoint D b m ν S),
        (framedLoops H S).p.IsHomLift (𝟙 (orbitAlgebra D b m ν S)) f := by
  refine exists_hom_framedLoop (A := orbitAlgebra D b m ν S)
    (P := (timesMap (orbitPoint D b m ν) _).obj (universalOrbitPoint D b m ν S)) rfl rfl ?_ rfl
  exact (DiscChange.loops_ofUnit_one _ _).trans (D.map_orbitPoint b m ν (Algebra.ofId k S))

/-- The point of the affine Grassmannian of a loop times the universal point of an orbit. -/
abbrev translatedOrbit : (framedLoops H R).obj :=
  framedLoop (φ ≫ orbitConstants D b m ν S)
    (pointsMap k H (mapCoeffAlgHom (orbitConstants D b m ν S).hom) u * D.orbitPoint b m ν S)

instance [Finite ι] [Algebra.Smooth k S] :
    Algebra.Smooth k ((framedLoops H R).p.obj (translatedOrbit D b m ν φ u)) :=
  smooth_mvPolynomial _ S

variable [CharZero k]

/-- The restriction of a translated crystal to the universal point of an orbit. -/
theorem nonempty_chartRestriction_universalOrbitPoint :
    Nonempty (hoPull (deRhamMap (translateLoops u φ)) ⋙
      hoPull (deRhamMap (timesMap (orbitPoint D b m ν) _)) ⋙
        chartRestriction (universalOrbitPoint D b m ν S) ≅
      chartRestriction (translatedOrbit D b m ν φ u)) := by
  obtain ⟨f, hf⟩ := exists_hom_universalOrbitPoint D b m ν S
  obtain ⟨i⟩ := nonempty_hoPull_chartRestriction_iso (timesMap (orbitPoint D b m ν) _)
    (x := universalOrbitPoint D b m ν S) f (φ := 𝟙 (orbitAlgebra D b m ν S)) (hφ := hf)
  obtain ⟨j⟩ := nonempty_comp_hoPull_iso (C := orbitAlgebra D b m ν S)
    (chartRestriction (framedLoop (orbitConstants D b m ν S) (D.orbitPoint b m ν S)))
  obtain ⟨l⟩ := nonempty_chartRestriction_translateLoops u φ (orbitConstants D b m ν S)
    (D.orbitPoint b m ν S)
  exact ⟨Functor.isoWhiskerLeft _ (i ≪≫ j) ≪≫ l⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [Finite ι]
  [Algebra.Smooth k S] {b m ν}
  {G : StableHomotopy (isStableCategory_qcoh (framedLoops H R).deRham)} {A : Type*} [CommRing A]
  [Algebra k A] {γ : A →ₐ[k] End G}
  {M : StableHomotopy (isStableCategory_qcoh (framedLoops H S).deRham)} {α : A →ₐ[k] End M}

/-- **The complexes of a crystal on an orbit**: if it is there a translated crystal, they are those
of that crystal at the translated orbit. -/
theorem exists_iso_translatedOrbit
    (h : IsMultiple (unitObject _)
        (((hoPull (deRhamMap (timesMap (orbitPoint D b m ν) _))).mapEndAlgHom _).comp
          (((hoPull (deRhamMap (translateLoops u φ))).mapEndAlgHom G).comp γ))
        (((hoPull (deRhamMap (timesMap (orbitPoint D b m ν) _))).mapEndAlgHom M).comp α))
    {𝒟 : Type*} [Category* 𝒟] {W : DerivedCategory (ModuleCat.{u} (differentialOperators k
      (orbitAlgebra D b m ν S))) ⥤ 𝒟} {T : _ ⥤ 𝒟}
    (i : T ≅ chartComplex (universalOrbitPoint D b m ν S) ⋙ W) :
    ∃ e : T.obj ((hoPull (deRhamMap (timesMap (orbitPoint D b m ν) _))).obj M) ≅
      W.obj ((chartComplex (translatedOrbit D b m ν φ u)).obj G), ∀ a,
        T.map ((hoPull (deRhamMap (timesMap (orbitPoint D b m ν) _))).map (α a)) ≫ e.hom =
          e.hom ≫ W.map ((chartComplex (translatedOrbit D b m ν φ u)).map (γ a)) := by
  have h' := nonempty_chartRestriction_universalOrbitPoint D b m ν φ u
  obtain ⟨l⟩ := h'
  have h' := h.exists_iso isMultiple_unitObject
  obtain ⟨w, hw⟩ := h'
  exact exists_iso_of_triangles
    (Functor.isoWhiskerRight l (moduleCrystal k (orbitAlgebra D b m ν S)).inv) i w hw

end Values

section Multiple

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (hH : IsReductive k H) {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  {m : ι → ℤ} (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l) {ν : X →+ ℤ}
  {R S : CommAlgCat.{u} k} {φ : R ⟶ S} {u : LoopGroup k H S}
  {G : StableHomotopy (isStableCategory_qcoh (framedLoops H R).deRham)} {A : Type u} [CommRing A]
  [Algebra k A] (γ : A →ₐ[k] End G)

include hH hroot hev htor hlpos hm in
/-- The unit on an orbit, zero off it. -/
theorem exists_orbitUnit (ν : X →+ ℤ) :
    ∃ K : StableHomotopy (isStableCategory_qcoh (framedChains k H 1).deRham),
      zeroColours (avoiding _ {Q | ∃ z, Nonempty ((orbitPoint D b m ν).obj z ⟶ Q)})
        ((colours _).obj K) ∧
      Nonempty ((hoPull (deRhamMap (orbitPoint D b m ν))).obj K ≅ unitObject _) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := (isEquivalenceOnto_orbitPoint_base_of_le hH F hroot hev htor hlpos hm
    ν).exists_iso (b := (colours _).obj (unitObject _)) trivial
  let i := (colours (framedChains k H 1).deRham).objObjPreimageIso K
  refine ⟨(colours _).objPreimage K, ObjectProperty.prop_of_iso _ i.symm hK,
    ⟨(colours _).preimageIso ((coloursPull _).app _ ≪≫ (colourPullback _).mapIso i ≪≫ e)⟩⟩

include hH hroot hev htor hlpos hm in
/-- The crystal of an orbit with parameters. -/
theorem exists_orbitMultiple :
    ∃ (K : StableHomotopy (isStableCategory_qcoh (framedChains k H 1).deRham))
      (M : StableHomotopy (isStableCategory_qcoh (framedLoops H S).deRham)) (α : A →ₐ[k] End M),
      IsMultiple ((hoPull (deRhamMap (prodFst (framedChains k H 1) _))).obj K)
        (((hoPull (deRhamMap (translateLoops u φ))).mapEndAlgHom G).comp γ) α ∧
      zeroColours (offOrbit D b m ν _) ((colours _).obj M) ∧
      IsMultiple (unitObject _)
        (((hoPull (deRhamMap (timesMap (orbitPoint D b m ν) _))).mapEndAlgHom _).comp
          (((hoPull (deRhamMap (translateLoops u φ))).mapEndAlgHom G).comp γ))
        (((hoPull (deRhamMap (timesMap (orbitPoint D b m ν) _))).mapEndAlgHom M).comp α) := by
  obtain ⟨K, hK, ⟨i⟩⟩ := exists_orbitUnit hH F hroot hev htor hlpos hm ν
  obtain ⟨P, -, β, -, -, hβ⟩ := exists_isMultiple
    (((hoPull (deRhamMap (translateLoops u φ))).mapEndAlgHom G).comp γ)
  let K' := (hoPull (deRhamMap (prodFst (framedChains k H 1) (ofFunctor
    ((Scheme.schemePoints (.of k)).obj (testScheme S)))))).obj K
  refine ⟨K, P.obj K', β K', hβ K', ?_, ((hβ K').pullback _).of_iso_left ?_⟩
  · obtain ⟨e, -⟩ := hβ K'
    have h := zeroColours.pullback (prodFst (framedChains k H 1) (ofFunctor
      ((Scheme.schemePoints (.of k)).obj (testScheme S))))
        (S := {Q | ∃ z, Nonempty ((orbitPoint D b m ν).obj z ⟶ Q)})
        (fun f ⟨z, ⟨g⟩⟩ => ⟨z, ⟨g ≫ f⟩⟩) hK
    exact ObjectProperty.prop_of_iso _ e.symm (zeroColours_tensor_left mem_avoiding_of_hom
      (ObjectProperty.prop_of_iso _ ((coloursPull _).app K).symm h) _)
  · let q := deRhamMap (prodFst (orbitSpace D b m ν) (ofFunctor
      ((Scheme.schemePoints (.of k)).obj (testScheme S))))
    have h₁ := hoPull_comp (deRhamMap_timesMap (orbitPoint D b m ν) (ofFunctor
      ((Scheme.schemePoints (.of k)).obj (testScheme S))))
    exact (eqToIso (h₁.trans (hoPull_comp rfl).symm)).app K ≪≫ (hoPull q).mapIso i ≪≫
      eqToIso (hoPull_obj_unitObject q)

end Multiple

end SatakeTheory.MainEquivalence

end
