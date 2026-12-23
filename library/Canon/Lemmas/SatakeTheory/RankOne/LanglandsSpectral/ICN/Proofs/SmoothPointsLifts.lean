import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteModels
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.CorepresentedLifts
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitComparison
import Canon.Lemmas.InfinityCat.FibreTransports
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SingularSupport.SmoothSquareAlgebras

/-!
# Points corepresented by a smooth algebra are determined by their images on `H₀`

In a left fibration with a strongly initial point over a smooth algebra the points over a
connective dg algebra are the homotopy classes of maps out of the resolution of that algebra, and
these are determined by their maps on `H₀`.  So two points with one image along a map that is
bijective on `H₀` are in one component.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* II.1, 7.3.

## Main results

* `LanglandsSpectral.transports_eq_of_isStronglyInitial`: transport out of a strongly initial point
  determines the class.
* `LanglandsSpectral.π₀_mk_eq_of_transports_of_nullTests`: the theorem, for an algebra with null
  tests.
* `LanglandsSpectral.π₀_mk_eq_of_transports_of_smooth`: the theorem.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SimplicialCategory InfinityCat CommDGAlgCat
open SSet (leftFibrations hoObj edgeClass)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

/-- Transports from a strongly initial point to one point go along one class. -/
theorem transports_eq_of_isStronglyInitial {B : SSet.{u}} [SSet.Quasicategory B]
    {W : Over B} {a b : B _⦋0⦌} {c c' : hoObj a ⟶ hoObj b}
    {x : (pullback W.hom (SSet.const (X := Δ[0]) a)) _⦋0⦌}
    {y : (pullback W.hom (SSet.const (X := Δ[0]) b)) _⦋0⦌} (hW : leftFibrations W.hom)
    (hx : IsStronglyInitial ((pullback.fst _ _ : _ ⟶ W.left).app _ x))
    (h : Transports c x y) (h' : Transports c' x y) : c = c' := by
  have := hW.innerFibration
  have : SSet.Quasicategory W.left := SSet.quasicategory_of_innerFibration W.hom
  obtain ⟨ε, e, he, rfl⟩ := h
  obtain ⟨ε', e', he', rfl⟩ := h'
  obtain ⟨t⟩ := hx.nonempty_compStruct ε (SSet.Edge.id _) ε'
  have key := (TwoCells.nonempty_compStruct_iff e (SSet.Edge.id _) e').1
    ⟨SSet.Edge.CompStruct.mk (W.hom.app _ t.simplex) ((t.map W.hom).d₂.trans he)
      ((t.map W.hom).d₀.trans (by rw [SSet.Edge.map_id, SSet.Edge.id_edge, hom_app_fst]; rfl))
      ((t.map W.hom).d₁.trans he')⟩
  exact ((Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _).symm)).trans key

open _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.CellExtension

variable {k : Type u} [Field k] [CharZero k] (C : Type u) [CommRing C] [Algebra k C]

/-- **Points corepresented by an algebra over a map bijective on `H₀` are determined by their
images**, if the tests of positive degree of its resolution are null. -/
theorem π₀_mk_eq_of_transports_of_nullTests
    (hC : ∀ (GA : FreeGenerators (Factorization.extension (fromGround (ofAlgebra k C))).total)
      (j : ℕ), 1 ≤ j →
        NullTests (Factorization.extension (fromGround (ofAlgebra k C))).incl GA.classZero j)
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : leftFibrations W.hom) {i : W.left _⦋0⦌}
    (hi : IsStronglyInitial i)
    (hiC : W.hom.app _ i = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k C)))
    {P P' : CommDGAlgCat.{u} k} (hP : ∀ j < 0, P.obj.deg j = ⊥)
    (hP' : ∀ j < 0, P'.obj.deg j = ⊥) {f : P ⟶ P'} (hf : Function.Bijective (homologyZeroMap f))
    {x x' : (algebraFibre W P) _⦋0⦌} {y : (algebraFibre W P') _⦋0⦌}
    (hx : Transports (resolvedClass f) x y) (hx' : Transports (resolvedClass f) x' y) :
    SSet.π₀.mk x = SSet.π₀.mk x' := by
  have := animatedAlgebras.quasicategory k
  have := hW.innerFibration
  have : SSet.Quasicategory W.left := SSet.quasicategory_of_innerFibration W.hom
  obtain ⟨i₀, hi₀⟩ := exists_fibre_point (W := W) i hiC
  subst hi₀
  have main : ∀ z : (algebraFibre W P) _⦋0⦌, ∃ α, Transports α i₀ z := fun z => by
    obtain ⟨d⟩ := hi.nonempty_edge ((pullback.fst _ _ : _ ⟶ W.left).app _ z)
    exact ⟨_, Transports.of_edge ((d.map W.hom).ofEq hiC (hom_app_fst z)) d rfl⟩
  obtain ⟨α, hα⟩ := main x
  obtain ⟨α', hα'⟩ := main x'
  have hcls := transports_eq_of_isStronglyInitial hW hi (hα.trans hW hx) (hα'.trans hW hx')
  suffices α = α' from (this ▸ hα).π₀_mk_eq hW hα'
  -- the classes are those of maps out of the resolution, determined on `H₀`
  let X := resolvedAlgebra (ofAlgebra k C)
  obtain ⟨η⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).nonempty_iso_hoFunctor
  let χ : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1}))
      ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm (CommAlgCat.of k C))) ≅
      modelled X :=
    (η.app (HomotopyCategory.mk (nerveEquiv.symm (CommAlgCat.of k C)))).symm ≪≫
      eqToIso (mk_resolvedPoints_toAnimated (CommAlgCat.of k C))
  obtain ⟨φ, hφ⟩ := exists_modelledMap_eq hT (X := X) (Y := resolvedAlgebra P) (χ.inv ≫ α)
  obtain ⟨φ', hφ'⟩ := exists_modelledMap_eq hT (X := X) (Y := resolvedAlgebra P) (χ.inv ≫ α')
  suffices modelledMap (X := X) (Y := resolvedAlgebra P) φ =
      modelledMap (X := X) (Y := resolvedAlgebra P) φ' from
    (cancel_epi χ.inv).1 (hφ.symm.trans (this.trans hφ'))
  let u := resolutionMap f
  have : (hoToAnimated k).IsEquivalence := isEquivalence_hoFunctor_map hT
  have hu : classOfHom (homOfMap (X := X) (Y := resolvedAlgebra P') (φ ≫ u)) =
      classOfHom (homOfMap (X := X) (Y := resolvedAlgebra P') (φ' ≫ u)) := by
    refine (hoToAnimated k).map_injective ?_
    change modelledMap (X := X) (Y := resolvedAlgebra P') (φ ≫ u) =
      modelledMap (X := X) (Y := resolvedAlgebra P') (φ' ≫ u)
    rw [modelledMap_comp (X := X) (Y := resolvedAlgebra P) (Z := resolvedAlgebra P') φ u,
      modelledMap_comp (X := X) (Y := resolvedAlgebra P) (Z := resolvedAlgebra P') φ' u, hφ, hφ']
    exact (Category.assoc _ _ _).trans ((congrArg (χ.inv ≫ ·) hcls).trans
      (Category.assoc _ _ _).symm)
  have hbij : RingHom.RespectsIso (fun g => Function.Bijective g) :=
    ⟨fun _ j h => j.bijective.comp h, fun _ j h => h.comp j.bijective⟩
  have hu₀ : Function.Injective (mapZeroHomology u) :=
    ((mapZeroHomology_iff_homologyZeroMap hbij u).2
      (bijective_homologyZeroMap_resolutionMap hP' hP hf)).1
  have h₀ : mapZeroHomology φ = mapZeroHomology φ' := by
    have h := mapZeroHomology_eq_of_homMk_eq (R := X) (S := resolvedAlgebra P') hu
    exact zeroHomology_hom_ext fun c => hu₀
      (AlgHom.congr_fun h (CommDGAlgCat.toZeroHomology _ c))
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree
    (isSemifree_semifreeResolution (ofAlgebra k C))
  obtain ⟨GS⟩ := FreeGenerators.nonempty_of_isSemifree (isSemifree_semifreeResolution P)
  let E := Factorization.extension (fromGround (ofAlgebra k C))
  obtain ⟨K, -, hK₀, hK₁⟩ := exists_homotopy_of_zeroHomology_eq (E := E) GA GS
    (eq_zero_of_isSemifree_of_neg (isSemifree_groundAlgebra k)) φ φ' (groundAlgebra_hom_ext _ _) h₀
    (hC GA)
  exact congrArg (hoToAnimated k).map
    (classOfHom_eq_of_path (X := X) (Z := resolvedAlgebra P) K hK₀ hK₁)

/-- **Points corepresented by a smooth algebra over a map bijective on `H₀` are determined by
their images.** -/
theorem π₀_mk_eq_of_transports_of_smooth [Algebra.Smooth k C]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : leftFibrations W.hom) {i : W.left _⦋0⦌}
    (hi : IsStronglyInitial i)
    (hiC : W.hom.app _ i = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k C)))
    {P P' : CommDGAlgCat.{u} k} (hP : ∀ j < 0, P.obj.deg j = ⊥)
    (hP' : ∀ j < 0, P'.obj.deg j = ⊥) {f : P ⟶ P'} (hf : Function.Bijective (homologyZeroMap f))
    {x x' : (algebraFibre W P) _⦋0⦌} {y : (algebraFibre W P') _⦋0⦌}
    (hx : Transports (resolvedClass f) x y) (hx' : Transports (resolvedClass f) x' y) :
    SSet.π₀.mk x = SSet.π₀.mk x' :=
  π₀_mk_eq_of_transports_of_nullTests C (fun GA _ hj =>
    nullTests_of_isFlatMap_of_smooth GA (isSemifree_groundAlgebra k) (isFlatMap_resolution_incl C)
      (smooth_mapZeroHomology_resolution_incl C) hj) hT hW hi hiC hP hP' hf hx hx'

end SatakeTheory.RankOne.LanglandsSpectral

end
