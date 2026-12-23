import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ConvolutionFunctors
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitImages
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ChainSupport

/-!
# Integrals over an orbit of loops

The integral of a sheaf of crystals on framed modifications that vanishes off the orbit of a power
of `t` is the direct image of its restriction to the orbit, an affine space.

## Main result

* `SatakeTheory.MainEquivalence.nonempty_iso_towerImage`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra LanglandsTheory SatakeTheory.OneLabel MonoidalCategory
  LanglandsStatement LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap toFinal base pointsMap)
open LanglandsTheory.Kashiwara (CutOut avoiding)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u}
  [Finite ι]
  {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
  (hroot : D.root = R.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hH hroot hev htor hlpos

variable {m : ι → ℤ} (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l)

include hm

/-- **Integrals over an orbit** are direct images along its affine space. -/
theorem nonempty_iso_towerImage {ν : X →+ ℤ} {C : sheafColours (framedChains k H 1).deRham}
    (hC : zeroColours (avoiding _ {Q | ∃ z, Nonempty ((orbitPoint D b m ν).obj z ⟶ Q)}) C)
    {E : sheafColours (base k).deRham}
    {u : C ⟶ (colourPullback (deRhamMap (framedChains k H 1).toFinal)).obj E}
    (hu : (colourPullback (deRhamMap (framedChains k H 1).toFinal)).IsUniversalArrowTo u) :
    Nonempty (E ≅ (towerImage (base k) _).obj ((colourPullback (deRhamMap
      (affineTowerSpread (base k) (Finite.equivFin (D.OrbitIndex b m ν))))).obj
        ((colourPullback (deRhamMap (timesMap (orbitPoint D b m ν) (base k)))).obj
          ((colourPullback (deRhamMap (prodFst (framedChains k H 1) (base k)))).obj C)))) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  have : (base k).p.Faithful := inferInstanceAs (𝟭 (CommAlgCat.{u} k)).Faithful
  let G := framedChains k H 1
  have hb {V : ClassicalPrestack k} (F F' : V.toBasedCategory ⥤ᵇ (base k).toBasedCategory) :
      F = F' := by
    obtain ⟨F, h⟩ := F
    obtain ⟨F', h'⟩ := F'
    obtain rfl : F = F' := h.trans h'.symm
    rfl
  have w : deRhamMap (prodFst G (base k)) ≫ deRhamMap G.toFinal =
      deRhamMap (prodSnd G (base k)) ≫ deRhamMap (base k).toFinal := by
    rw [deRhamMap_comp_eq, deRhamMap_comp_eq]
    exact congrArg deRhamMap (hb _ _)
  have sq : CategoryTheory.IsPullback (pointsMap (prodFst G (base k)))
      (pointsMap (prodSnd G (base k))) (pointsMap G.toFinal) (pointsMap (base k).toFinal) :=
    LanglandsTheory.isPullback_pointsMap_prod G (base k)
  obtain ⟨j, -, hj⟩ := exists_colourPullback_square w
  have hu' := isUniversalArrowTo_colourPullback_push w (fun ζ hζ =>
    ((isUniversallyLeftAdjointable_toFinal hH).isLeftAdjointableAt_field
      (𝟙 _)).isKeptUniversal_of_isPullback
        (ClassicalPrestack.leftFibrations_points_deRhamMap _ G.leftFibrations_pointsProjection)
        (ClassicalPrestack.isPullback_points_deRhamMap sq w) w hζ) hu hj
  have hC' := zeroColours.pullback (prodFst G (base k))
    (S := {Q | ∃ z, Nonempty ((orbitPoint D b m ν).obj z ⟶ Q)})
    (fun f ⟨z, ⟨g⟩⟩ => ⟨z, ⟨g ≫ f⟩⟩) hC
  obtain ⟨e⟩ := (hasDirectImage_orbitPoint hH R hroot hev htor hlpos hm ν (base k)).nonempty_iso
    (M := Functor.fromPUnit.{0} ((colourPullback (deRhamMap (prodFst G (base k)))).obj C))
    (fun _ => hC') (N := Functor.fromPUnit ((colourPullback (deRhamMap (base k).toFinal)).obj E))
    (η := Discrete.natTrans fun _ => _) fun _ => hu'
  exact ⟨eqToIso (colourPullback_id_obj E).symm ≪≫ e.app ⟨⟨⟩⟩⟩

end SatakeTheory.MainEquivalence

end
