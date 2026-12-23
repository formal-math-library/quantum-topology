import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Representing objects for maps out of the values of a functor

Let `K` represent the maps from the values of a functor `Φ` to an object `G`, so that it is the
value at `G` of a right adjoint of `Φ`, if there is one.  Such objects are compatible with left
adjoints, with full subcategories and with universal arrows.

## Main results

* `SatakeTheory.CoarseFunctor.representableByOfBijective`: couniversal arrows represent.
* `SatakeTheory.CoarseFunctor.representableByCompLeftAdjoint`: composition with a left adjoint.
* `SatakeTheory.CoarseFunctor.representableByOfFullyFaithful`: full subcategories.
* `SatakeTheory.CoarseFunctor.representableByOfUniversal`: functors given by universal arrows.
* `SatakeTheory.CoarseFunctor.isUniversalArrowTo_of_fullyFaithful`: universality is reflected.
-/

open CategoryTheory Functor Opposite

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {C D E C' D' : Type*} [Category* C] [Category* D] [Category* E] [Category* C']
  [Category* D'] {Φ : C ⥤ D} {K : C}

/-- A couniversal arrow out of a value of a functor represents the maps from its values. -/
def representableByOfBijective {G : D} {θ : Φ.obj K ⟶ G}
    (h : ∀ F, Function.Bijective fun φ : F ⟶ K => Φ.map φ ≫ θ) :
    (Φ.op ⋙ yoneda.obj G).RepresentableBy K where
  homEquiv := Equiv.ofBijective _ (h _)
  homEquiv_comp f g := by simp

/-- Maps from the values of a functor after a left adjoint. -/
def representableByCompLeftAdjoint {Ψ : D ⥤ E} {R : E ⥤ D} (adj : Ψ ⊣ R) {G : E}
    (r : (Φ.op ⋙ yoneda.obj (R.obj G)).RepresentableBy K) :
    ((Φ ⋙ Ψ).op ⋙ yoneda.obj G).RepresentableBy K where
  homEquiv := r.homEquiv.trans (adj.homEquiv _ _).symm
  homEquiv_comp f g := by
    simp [r.homEquiv_comp, adj.homEquiv_naturality_left_symm]

/-- Maps from the values of a functor between full subcategories. -/
def representableByOfFullyFaithful {J : C ⥤ C'} (hJ : J.FullyFaithful) {I : D ⥤ D'}
    (hI : I.FullyFaithful) {Φ' : C' ⥤ D'} (i : Φ ⋙ I ≅ J ⋙ Φ') {G : D}
    (r : (Φ'.op ⋙ yoneda.obj (I.obj G)).RepresentableBy (J.obj K)) :
    (Φ.op ⋙ yoneda.obj G).RepresentableBy K where
  homEquiv {F} := hJ.homEquiv.trans (r.homEquiv.trans
    ((i.app F).homFromEquiv.symm.trans hI.homEquiv.symm))
  homEquiv_comp f g := hI.map_injective (by
    simpa [r.homEquiv_comp] using (i.hom.naturality_assoc f (r.homEquiv (J.map g))).symm)

/-- Maps from the values of a functor that is given by universal arrows. -/
def representableByOfUniversal {T : C ⥤ E} {R : E ⥤ D} {η : Φ ⟶ T ⋙ R}
    (hη : ∀ F, R.IsUniversalArrowTo (η.app F)) {G : E}
    (r : (Φ.op ⋙ yoneda.obj (R.obj G)).RepresentableBy K) :
    (T.op ⋙ yoneda.obj G).RepresentableBy K where
  homEquiv {F} := r.homEquiv.trans (Equiv.ofBijective _ (hη F G)).symm
  homEquiv_comp {F F'} f g := (hη F G).injective (by
    have h := (Equiv.ofBijective _ (hη F' G)).apply_symm_apply (r.homEquiv g)
    have h₀ := η.naturality_assoc f (R.map ((Equiv.ofBijective _ (hη F' G)).symm (r.homEquiv g)))
    refine ((Equiv.ofBijective _ (hη F G)).apply_symm_apply (r.homEquiv (f ≫ g))).trans
      ((r.homEquiv_comp f g).trans ((congrArg (Φ.map f ≫ ·) h.symm).trans (h₀.trans ?_)))
    simp)

/-- Universality is reflected along fully faithful functors. -/
theorem isUniversalArrowTo_of_fullyFaithful {R : C ⥤ D} {R' : C' ⥤ D'} {J : C ⥤ C'}
    (hJ : J.FullyFaithful) {I : D ⥤ D'} (hI : I.FullyFaithful) (s : R ⋙ I ≅ J ⋙ R') {M : D}
    {η : M ⟶ R.obj K} (h : R'.IsUniversalArrowTo (I.map η ≫ s.hom.app K)) :
    R.IsUniversalArrowTo η := fun W => by
  refine (Function.Bijective.of_comp_iff' ((s.app W).homToEquiv.bijective.comp
    (hI.map_bijective _ _)) _).1 ?_
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp ((h _).comp (hJ.map_bijective K W))
  simpa using congrArg (I.map η ≫ ·) (s.hom.naturality φ).symm

/-- Universal arrows out of isomorphic objects have isomorphic ends. -/
theorem nonempty_iso_of_isUniversalArrowTo {R : C ⥤ D} {M M' : D} (i : M ≅ M') {K' : C}
    {η : M ⟶ R.obj K} (hη : R.IsUniversalArrowTo η) {η' : M' ⟶ R.obj K'}
    (hη' : R.IsUniversalArrowTo η') : Nonempty (K ≅ K') := by
  obtain ⟨φ, hφ : η ≫ R.map φ = i.hom ≫ η'⟩ := (hη K').2 _
  obtain ⟨φ', hφ' : η' ≫ R.map φ' = i.inv ≫ η⟩ := (hη' K).2 _
  exact ⟨⟨φ, φ', (hη K).1 (by simp [reassoc_of% hφ, hφ']),
    (hη' K').1 (by simp [reassoc_of% hφ', hφ])⟩⟩

end SatakeTheory.CoarseFunctor

end
