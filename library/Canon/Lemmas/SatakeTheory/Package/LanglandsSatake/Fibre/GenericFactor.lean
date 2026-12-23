import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.RepresentingClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.LocalForm
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.FibreDescentDirectImage
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Level.Spreading

/-!
# Universality at the generic fibre

Let `π : S ⟶ T` be smooth, `γ : S₀ ⟶ S` and `ι : T₀ ⟶ T` closed immersions and `h : S₀ ⟶ T₀` the
projection from the product with a connected smooth affine variety of dimension `d`, with
`π γ = ι h`, as the multiplication of a generic fibre of the family of pairs on the jets beside
two lattices. Then the direct image of `γ_* h^* N` along `π` is in degrees at least `-d` with
`ι_* N` there, so the families of classes by codimension into `γ_* h^* N` are the ones of one
universal family preceded by the maps into `ι_* N`.

## Main results

* `LanglandsSatake.nonempty_lowest_push_factor_iso`
* `LanglandsSatake.exists_universal_classes_of_push_factor`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {S T S₀ T₀ : SmoothVariety k} (π : S ⟶ T) (γ : S₀ ⟶ S) (ι : T₀ ⟶ T) (h : S₀ ⟶ T₀)
  (hcomm : γ ≫ π = h ≫ ι) [IsClosedImmersion (toSchemeHom γ)] [IsClosedImmersion (toSchemeHom ι)]
  (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom h)]
  {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (q : S₀.obj.left ⟶ Spec (CommRingCat.of K))
  (hq : IsPullback (toSchemeHom h) q T₀.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)} (hN : IsHolonomicDModule N)
  {K₀ : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
  (eK : K₀ ≅ (pushforwardDModule γ.hom).obj (transferPullback h.hom N))

include hcomm ε q hq hN eK in
/-- **The lowest direct image of a generic fibre.** The direct image along `π` of `γ_* h^* N` is
bounded, in degrees at least `-d`, and is `ι_* N` there. -/
theorem nonempty_lowest_push_factor_iso
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    ((directImage π.hom).obj ((singleFunctor _ 0).obj K₀)).IsGE (-(d : ℤ)) ∧
      (∃ b, ((directImage π.hom).obj ((singleFunctor _ 0).obj K₀)).IsLE b) ∧
      Nonempty ((homologyFunctor _ (-(d : ℤ))).obj
          ((directImage π.hom).obj ((singleFunctor _ 0).obj K₀)) ≅
        (pushforwardDModule ι.hom).obj N) := zeta% clean% by
  have := S.property.1
  have := T.property.1
  have := S₀.property.1
  have := T₀.property.1
  have P : HolonomicPreservation.{w} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs (P := P)
  have : IsClosedImmersion γ.hom.left := ‹IsClosedImmersion (toSchemeHom γ)›
  have : IsClosedImmersion ι.hom.left := ‹IsClosedImmersion (toSchemeHom ι)›
  have : SmoothOfRelativeDimension d h.hom.left := ‹SmoothOfRelativeDimension d (toSchemeHom h)›
  have : Smooth h.hom.left := SmoothOfRelativeDimension.smooth d _
  let M := transferPullback h.hom N
  have hM : IsHolonomicDModule M := isHolonomicDModule_transferPullback h.hom hN
  let M' : Hol.{w} S₀ := ⟨_, holonomicComplexes_single S₀.obj hM⟩
  obtain ⟨g⟩ := nonempty_directImage_singleObj_iso γ.hom M
  obtain ⟨c₁⟩ := I.nonempty_pushComp γ π
  obtain ⟨c₂⟩ := I.nonempty_pushComp h ι
  -- the direct image along `π` is that of the one along `h` by `ι`
  let D := (directImage h.hom).obj ((singleFunctor _ 0).obj M)
  let E : (directImage π.hom).obj ((singleFunctor _ 0).obj K₀) ≅ (directImage ι.hom).obj D :=
    (directImage π.hom).mapIso ((singleFunctor _ 0).mapIso eK ≪≫ g.symm) ≪≫
      (holonomicComplexes T.obj).ι.mapIso
        ((c₁ ≪≫ eqToIso (congrArg P.holPush hcomm) ≪≫ c₂.symm).app M')
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hD⟩ : holonomicComplexes T₀.obj D := P.push h _ M'.property
  have hge : D.IsGE (-(d : ℤ)) := isGE_directImage_single h.hom d M
  have hιge := fun Y (hY : IsHolonomicDModule Y) =>
    (isGE_isLE_directImage_closedImmersion ι hY).1
  have hιle := fun Y (hY : IsHolonomicDModule Y) =>
    (isGE_isLE_directImage_closedImmersion ι hY).2
  have hzero := fun Y (hY : IsZero Y) => isHolonomicDModule_of_isZero T₀ hY
  obtain ⟨e₁⟩ := nonempty_homology_obj_iso (directImage ι.hom) (S := IsHolonomicDModule)
    hιge hιle hzero hge hb hD (-(d : ℤ))
  obtain ⟨s⟩ := nonempty_lowest_directImage_transferPullback_iso h.hom d ε q hq
  obtain ⟨f⟩ := nonempty_directImage_singleObj_iso ι.hom N
  refine ⟨?_, ?_, ⟨?_⟩⟩
  · have := isGE_obj_of_single (directImage ι.hom) IsHolonomicDModule hιge hge hb hD
    rw [add_zero] at this
    exact TStructure.t.isGE_of_iso E.symm _
  · obtain ⟨⟨-, b', hb'⟩, -⟩ := P.push ι D ⟨⟨⟨a, ha⟩, b, hb⟩, hD⟩
    exact ⟨b', TStructure.t.isLE_of_iso E.symm b'⟩
  · exact (homologyFunctor _ _).mapIso E ≪≫ e₁ ≪≫
      (homologyFunctor _ 0).mapIso
        ((directImage ι.hom).mapIso ((singleFunctor _ 0).mapIso (s.app ⟨N, hN.isQuasicoherent⟩)) ≪≫
            f) ≪≫
      (singleFunctorCompHomologyFunctorIso _ 0).app _

attribute [local instance] SheafOfModules.hasExt

variable [Smooth π.hom.left] [CompactSpace S.obj.left] [Smooth S.obj.hom] [Smooth T.obj.hom]

include hcomm ε q hq hN eK in
/-- **Universality at the generic fibre.** Following one family of classes is a bijection from the
maps into `ι_* N` to the families of classes by codimension into `γ_* h^* N`. -/
theorem exists_universal_classes_of_push_factor
    {V : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    (eV : V ≅ (pushforwardDModule ι.hom).obj N) :
    ∃ ψ ∈ codimensionClasses π.hom d V K₀, ∀ W,
      Set.BijOn (fun g : W ⟶ V => gradedPre ((modulePullback π.hom).map g) ψ) Set.univ
        (codimensionClasses π.hom d W K₀ : Set _) := by
  let : ∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨hge, ⟨b, hb⟩, ⟨e⟩⟩ := nonempty_lowest_push_factor_iso π γ ι h hcomm d ε q hq hN eK
  exact exists_universal_codimensionClasses π.hom d K₀ V (b := b) (eV ≪≫ e.symm)

end SatakePackage.LanglandsSatake

end
