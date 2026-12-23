import Canon.Lemmas.StatementNotions.WebsterWilliamson.FilteredComplexes
import Canon.StatementNotions.WebsterWilliamson.FilteredObject
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# The chromatographic complex of a filtered complex

A complex with a filtration by subcomplexes is a filtered object of the derived category.  Its
chromatographic complex consists of the quotients of neighbouring subcomplexes and the boundary maps
of short exact sequences.

## Main results

* `WebsterWilliamson.SpectralObject.exists_chromatographicComplex_iso`
-/

open CategoryTheory Limits Pretriangulated ComposableArrows Triangulated HomotopyCategory

noncomputable section

namespace WebsterWilliamson.SpectralObject

variable {A : Type*} [Category* A] [Abelian A]

/-- The quotients of subobjects `X ⊆ Y ⊆ Z` form a short exact sequence `Y / X → Z / X → Z / Y`. -/
theorem shortExact_cokernel_map {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] :
    (ShortComplex.mk (cokernel.map f (f ≫ g) (𝟙 X) g (by simp))
      (cokernel.map (f ≫ g) g f (𝟙 Z) (by simp)) (by ext; simp)).ShortExact where
  exact := (kernelCokernelCompSequence_exact f g).exact 3
  mono_f := ((kernelCokernelCompSequence_exact f g).exact 2).mono_g
    ((isZero_kernel_of_mono g).eq_of_src _ _)
  epi_g := epi_of_epi_fac (f := cokernel.π (f ≫ g)) (h := cokernel.π g) (by simp)

variable [HasDerivedCategory A]

open DerivedCategory CochainComplex.mappingCone

/-- In the derived category the cone of an inclusion of complexes is the quotient. -/
def coneIso {X Y : CochainComplex A ℤ} (f : X ⟶ Y) [Mono f] :
    (quotient A (.up ℤ) ⋙ Qh).obj (CochainComplex.mappingCone f) ≅ Q.obj (cokernel f) :=
  have := quasiIso_descShortComplex (S := .mk f (cokernel.π f) (cokernel.condition f))
    ⟨ShortComplex.exact_cokernel f⟩
  (quotientCompQhIso A).app _ ≪≫
    asIso (Q.map (descShortComplex (.mk f (cokernel.π f) (cokernel.condition f))))

theorem coneIso_hom {X Y : CochainComplex A ℤ} (f : X ⟶ Y) [Mono f] :
    (coneIso f).hom = (quotientCompQhIso A).hom.app (CochainComplex.mappingCone f) ≫
      Q.map (descShortComplex (.mk f (cokernel.π f) (cokernel.condition f))) := rfl

theorem map_commShiftIso_quotientCompQhIso {X Y : CochainComplex A ℤ} (φ : X ⟶ Y⟦(1 : ℤ)⟧) :
    Qh.map ((quotient A (.up ℤ)).map φ ≫ ((quotient A (.up ℤ)).commShiftIso 1).hom.app Y) ≫
      (Qh.commShiftIso (1 : ℤ)).hom.app ((quotient A (.up ℤ)).obj Y) ≫
        ((quotientCompQhIso A).hom.app Y)⟦(1 : ℤ)⟧' =
      (quotientCompQhIso A).hom.app X ≫ Q.map φ ≫ (Q.commShiftIso (1 : ℤ)).hom.app Y := by
  have h := NatTrans.shift_app_comm (quotientCompQhIso A).hom (1 : ℤ) Y
  rw [Functor.commShiftIso_comp_hom_app, Category.assoc] at h
  rw [Functor.map_comp, Category.assoc, h, ← quotientCompQhIso_hom_naturality_assoc]

/-- The boundary map between the cones of two inclusions is that of the quotients. -/
theorem δ_coneIso {X Y Z : CochainComplex A ℤ} (f : X ⟶ Y) (g : Y ⟶ Z) [Mono f] [Mono g] :
    ((spectralObjectMappingCone A).mapTriangulatedFunctor Qh).δ f g ≫ (coneIso f).hom⟦(1 : ℤ)⟧' =
      (coneIso g).hom ≫ triangleOfSESδ (shortExact_cokernel_map f g) := by
  have hg : (ShortComplex.mk g (cokernel.π g) (cokernel.condition g)).ShortExact :=
    ⟨ShortComplex.exact_cokernel g⟩
  have h : triangleOfSESδ hg ≫ (Q.map (cokernel.π f))⟦(1 : ℤ)⟧' =
      triangleOfSESδ (shortExact_cokernel_map f g) :=
    (triangleOfSESδ_naturality hg (shortExact_cokernel_map f g)
      { τ₁ := cokernel.π f
        τ₂ := cokernel.π (f ≫ g)
        τ₃ := 𝟙 _ }).trans ((congrArg (· ≫ _) (Q.map_id _)).trans (Category.id_comp _))
  obtain ⟨D, hD, h₃⟩ : ∃ D : CochainComplex.mappingCone f ⟶ cokernel f,
      (coneIso f).hom = (quotientCompQhIso A).hom.app (CochainComplex.mappingCone f) ≫ Q.map D ∧
        inr f ≫ D = cokernel.π f :=
    ⟨_, coneIso_hom f, inr_descShortComplex (.mk f (cokernel.π f) (cokernel.condition f))⟩
  obtain ⟨t, δ, ht, hδ, h₁⟩ : ∃ (t : CochainComplex.mappingCone g ⟶ Y⟦(1 : ℤ)⟧)
      (δ : (quotient A (.up ℤ) ⋙ Qh).obj (CochainComplex.mappingCone g) ⟶
        ((quotient A (.up ℤ) ⋙ Qh).obj (CochainComplex.mappingCone f))⟦(1 : ℤ)⟧),
      Q.map (descShortComplex (.mk g (cokernel.π g) (cokernel.condition g))) ≫
        triangleOfSESδ hg = Q.map t ≫ (Q.commShiftIso (1 : ℤ)).hom.app Y ∧
      δ = ((spectralObjectMappingCone A).mapTriangulatedFunctor Qh).δ f g ∧
      δ ≫ ((quotientCompQhIso A).hom.app (CochainComplex.mappingCone f))⟦(1 : ℤ)⟧' =
        (quotientCompQhIso A).hom.app (CochainComplex.mappingCone g) ≫
          Q.map (t ≫ (shiftFunctor _ (1 : ℤ)).map (inr f)) ≫
            (Q.commShiftIso (1 : ℤ)).hom.app (CochainComplex.mappingCone f) :=
    ⟨(triangle g).mor₃, _, descShortComplex_triangleOfSESδ hg, rfl, (Category.assoc _ _ _).trans
      (map_commShiftIso_quotientCompQhIso ((triangle g).mor₃ ≫
        (shiftFunctor _ (1 : ℤ)).map (inr f)))⟩
  have h₄ : Q.map ((shiftFunctor _ (1 : ℤ)).map (inr f)) ≫ Q.map ((shiftFunctor _ (1 : ℤ)).map D) ≫
      (Q.commShiftIso (1 : ℤ)).hom.app (cokernel f) =
        (Q.commShiftIso (1 : ℤ)).hom.app Y ≫ (Q.map (cokernel.π f))⟦(1 : ℤ)⟧' := by
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, h₃, Functor.commShiftIso_hom_naturality]
  have h₅ := Functor.commShiftIso_hom_naturality Q D (1 : ℤ)
  refine (congrArg (· ≫ _) hδ.symm).trans ?_
  change δ ≫ (coneIso f).hom⟦(1 : ℤ)⟧' = _
  rw [hD, coneIso_hom, Functor.map_comp, reassoc_of% h₁, ← h₅, ← h, Category.assoc, reassoc_of% ht,
    ← h₄, Functor.map_comp_assoc]

open Supplements.WebsterWilliamson in
/-- **The chromatographic complex of a filtered complex.**  Let the subcomplexes `K i` of a complex
`K ⊤` be a filtration, so that `K` is a filtered object of the derived category.  The term of degree
`p` of its chromatographic complex is the quotient `K (-p) / K (-p - 1)`, shifted by `p`, and the
differentials are the boundary maps of the short exact sequences
`K (-p - 1) / K (-p - 2) → K (-p) / K (-p - 2) → K (-p) / K (-p - 1)`. -/
theorem exists_chromatographicComplex_iso (K : EInt ⥤ CochainComplex A ℤ)
    [∀ {i j : EInt} (f : i ⟶ j), Mono (K.map f)] :
    let W := ((spectralObjectMappingCone A).mapTriangulatedFunctor Qh).precomp K
    let s (p : ℤ) : ((-(p + 1) : ℤ) : EInt) ⟶ ((-p : ℤ) : EInt) :=
      homOfLE (antitone_coe_neg (lt_add_one p).le)
    ∃ e : ∀ p : ℤ, (chromatographicComplex W).X p ≅ (Q.obj (cokernel (K.map (s p))))⟦p⟧,
      ∀ p, (chromatographicComplex W).d p (p + 1) ≫ (e (p + 1)).hom = (e p).hom ≫
        (triangleOfSESδ (shortExact_cokernel_map (K.map (s (p + 1))) (K.map (s p))))⟦p⟧' ≫
          (shiftFunctorAdd' _ 1 p (p + 1) (add_comm 1 p)).inv.app _ := by
  intro W s
  let u (p : ℤ) : W.quotient (antitone_coe_neg (lt_add_one p).le) ≅
      Q.obj (cokernel (K.map (s p))) :=
    ((spectralObjectMappingCone A).mapTriangulatedFunctor Qh).ω₁.mapIso
      (K.mapComposableArrowsObjMk₁Iso (s p)) ≪≫ coneIso (K.map (s p))
  have hu (p : ℤ) : gradedδ W antitone_coe_neg p ≫ (u (p + 1)).hom⟦(1 : ℤ)⟧' = (u p).hom ≫
      triangleOfSESδ (shortExact_cokernel_map (K.map (s (p + 1))) (K.map (s p))) := by
    have key {X X' X'' Y Y' Y'' : DerivedCategory A} {δ : X ⟶ Y⟦(1 : ℤ)⟧} {a : Y ⟶ Y'}
        {c : Y' ⟶ Y''} {a' : X ⟶ X'} {δ' : X' ⟶ Y'⟦(1 : ℤ)⟧} {c' : X' ⟶ X''}
        {δ'' : X'' ⟶ Y''⟦(1 : ℤ)⟧} (h : δ ≫ a⟦(1 : ℤ)⟧' = a' ≫ δ')
        (h' : δ' ≫ c⟦(1 : ℤ)⟧' = c' ≫ δ'') : δ ≫ (a ≫ c)⟦(1 : ℤ)⟧' = (a' ≫ c') ≫ δ'' := by
      rw [Functor.map_comp, reassoc_of% h, h', Category.assoc]
    exact key (precomp_δ _ K (s (p + 1)) (s p)) (δ_coneIso (K.map (s (p + 1))) (K.map (s p)))
  refine ⟨fun p ↦ (shiftFunctor _ p).mapIso (u p), fun p ↦ ?_⟩
  have key {X X' Y Y' : DerivedCategory A} {δ : X ⟶ Y⟦(1 : ℤ)⟧} {v : Y ⟶ Y'} {u : X ⟶ X'}
      {δ' : X' ⟶ Y'⟦(1 : ℤ)⟧} (h : δ ≫ v⟦(1 : ℤ)⟧' = u ≫ δ') :
      (δ⟦p⟧' ≫ (shiftFunctorAdd' _ 1 p (p + 1) (add_comm 1 p)).inv.app Y) ≫ v⟦p + 1⟧' =
        u⟦p⟧' ≫ δ'⟦p⟧' ≫ (shiftFunctorAdd' _ 1 p (p + 1) (add_comm 1 p)).inv.app Y' := by
    have nat := (shiftFunctorAdd' (DerivedCategory A) 1 p (p + 1) (add_comm 1 p)).inv.naturality v
    rw [Category.assoc, ← nat, ← Functor.map_comp_assoc, ← h, Functor.map_comp_assoc]
    rfl
  have hd : (chromatographicComplex W).d p (p + 1) = (gradedδ W antitone_coe_neg p)⟦p⟧' ≫
      (shiftFunctorAdd' _ 1 p (p + 1) (add_comm 1 p)).inv.app _ := by
    dsimp only [chromatographicComplex, gradedComplex]
    exact CochainComplex.of_d ..
  exact (congrArg (· ≫ (shiftFunctor _ (p + 1)).map (u (p + 1)).hom) hd).trans (key (hu p))

end WebsterWilliamson.SpectralObject
