import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LinearStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.DirectImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionAcyclic

/-!
# Inverse images of free sheaves and of torsion sheaves

Let a smooth map of quotient stacks have fibre products with the charts of the target. The inverse
image of the free sheaf of a chart is the free sheaf of the fibre product. The torsion elements on
closed substacks of the target map to those on closed substacks of the source.

## Main definitions

* `WebsterWilliamson.QuotientStack.inverseImageFreeIso`: the inverse image of a free sheaf.
* `WebsterWilliamson.QuotientStack.torsionPullback`: the map from the inverse image of a torsion
  sheaf.
-/

open CategoryTheory Opposite StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson

theorem PowerTorsion.map_smul_map {ℓ m m' : ℕ} [Fact ℓ.Prime] {A B A' B' : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup A'] [AddCommGroup B'] (h : m' ≤ m) {e : A →+ B} {e' : A' →+ B'}
    {f : A →+ A'} {g : B →+ B'} (he : e'.comp f = g.comp e) (c : ℤ_[ℓ]) (x : PowerTorsion ℓ m A) :
    map le_rfl e' (c • map h f x) = c • map h g (map le_rfl e x) := by
  rw [map_smul, map_map, map_map, he]

namespace QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} {hφ : φ.IsSmooth}

section Free

variable (R : Type) [CommRing R] {v : Chart T F ⥤ Chart S F} (adj : chartMap hφ ⊣ v)

/-- The inverse image of a free sheaf is the free sheaf of the fibre product. -/
def inverseImageFreeIso (q : Chart T F) :
    Sheaf.freeYoneda (etaleTopology S F) (v.obj q) (ModuleCat.of R R) ≅
      (inverseImage hφ R).obj (Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of R R)) :=
  let P : Sheaf (etaleTopology S F) (ModuleCat.{0} R) ⥤ Type :=
    sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (v.obj q)) ⋙ forget _
  let h : P.CorepresentableBy (Sheaf.freeYoneda (etaleTopology S F) (v.obj q) (ModuleCat.of R R)) :=
    { homEquiv := sectionEquiv.toEquiv
      homEquiv_comp _ _ := sectionEquiv_comp _ _ }
  let a := adjointSectionsAdjunction R adj
  let h' : P.CorepresentableBy
      ((inverseImage hφ R).obj (Sheaf.freeYoneda _ q (ModuleCat.of R R))) :=
    { homEquiv {E} := (a.homEquiv _ E).trans sectionEquiv.toEquiv
      homEquiv_comp g f := (congrArg sectionEquiv (a.homEquiv_naturality_right f g)).trans
        (sectionEquiv_comp (a.homEquiv _ _ f) _) }
  h.uniqueUpToIso h'

end Free

variable {Z : Set (SemiInvariant T)} {Z' : Set (SemiInvariant S)}
  (h : ∀ c ∈ Z, c.pullback φ ∈ Z')

include h in
theorem locusIdeal_chartMap_le (p : Chart S F) :
    ((chartMap hφ).obj p).locusIdeal Z ≤ p.locusIdeal Z' := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨c, hc, rfl⟩
  exact Ideal.subset_span ⟨_, h c hc, rfl⟩

variable (hφ) in
/-- Functions on a closed substack of the target as functions on a closed substack of the source. -/
def locusPullback (p : Chart S F) : ((chartMap hφ).obj p).locusRing Z →ₐ[k] p.locusRing Z' :=
  let I : Ideal p.ring := ((chartMap hφ).obj p).locusIdeal Z
  Ideal.Quotient.factorₐ k (I := I) (locusIdeal_chartMap_le h p)

theorem surjective_locusPullback (p : Chart S F) : Function.Surjective (locusPullback hφ h p) := by
  intro a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨Ideal.Quotient.mk _ a, rfl⟩

theorem injective_locusPullback (h' : Z' ⊆ (fun c : SemiInvariant T ↦ c.pullback φ) '' Z)
    (p : Chart S F) : Function.Injective (locusPullback hφ h p) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.span_le.2 ?_ (Ideal.Quotient.eq_zero_iff_mem.1 ha))
  rintro _ ⟨c', hc', rfl⟩
  obtain ⟨c, hc, rfl⟩ := h' hc'
  exact Ideal.subset_span ⟨c, hc, rfl⟩

section LocallyConstant

variable {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)

variable (hφ) in
include h in
theorem locus_subset_locus_chartMap (p : Chart S F) :
    p.locus Z' ⊆ ((chartMap hφ).obj p).locus Z :=
  fun _ hP c hc ↦ hP _ (h c hc)

variable (hφ) in
/-- The map from the inverse image of the locally constant functions on a closed substack to those
on a closed substack. -/
def locallyConstantPullback : (inverseImage hφ R).obj (locallyConstantSheaf F M θ Z) ⟶
    locallyConstantSheaf F M θ Z' :=
  ⟨{ app p := ModuleCat.ofHom (LocallyConstant.comapₗ R
      ⟨Set.inclusion (locus_subset_locus_chartMap hφ h p.unop), continuous_inclusion _⟩)
     naturality _ _ _ := rfl }⟩

/-- It is an isomorphism if the closed substacks agree. -/
theorem isIso_locallyConstantPullback (h' : Z' ⊆ (fun c : SemiInvariant T ↦ c.pullback φ) '' Z) :
    IsIso (locallyConstantPullback hφ h M θ (F := F)) := by
  have h'' (p : Chart S F) : ((chartMap hφ).obj p).locus Z ⊆ p.locus Z' := fun P hP c' hc' ↦ by
    obtain ⟨c, hc, rfl⟩ := h' hc'
    exact hP c hc
  exact ⟨⟨{ app p := ModuleCat.ofHom (LocallyConstant.comapₗ R
      ⟨Set.inclusion (h'' p.unop), continuous_inclusion _⟩)
            naturality _ _ _ := rfl }⟩, rfl, rfl⟩

end LocallyConstant

variable (hφ) (J : FlasqueComplex.{0, 0} k) (n : ℕ) {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ)

/-- The map from the inverse image of a torsion sheaf to a torsion sheaf. -/
def torsionPullback : (inverseImage hφ ℤ_[ℓ]).obj (torsionSheaf T F Z J n u) ⟶
    torsionSheaf S F Z' J n u :=
  ⟨{ app p := ModuleCat.ofHom (PowerTorsion.map (ℓ := ℓ) (m := p.unop.level) le_rfl
      (J.map n (locusPullback hφ h p.unop)))
     naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      PowerTorsion.map_smul_map f.unop.level_le (AddMonoidHom.ext fun y ↦
        (J.map_comp _ _ _ y).symm.trans ((congrArg (J.map n · y) (AlgHom.ext fun a ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          rfl)).trans (J.map_comp _ _ _ y))) _ x }⟩

theorem torsionPullback_differential :
    (inverseImage hφ ℤ_[ℓ]).map (torsionDifferential T F Z u J n) ≫
        torsionPullback hφ h J (n + 1) u =
      torsionPullback hφ h J n u ≫ torsionDifferential S F Z' u J n := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)))
  have e : (J.map (n + 1) (locusPullback hφ h p.unop)).comp (J.d n _) =
      (J.d n _).comp (J.map n (locusPullback hφ h p.unop)) :=
    AddMonoidHom.ext fun y ↦ (J.d_map n _ y).symm
  exact (PowerTorsion.map_map (ℓ := ℓ) (m := p.unop.level) le_rfl le_rfl _ _ x).trans
    ((congrArg (PowerTorsion.map le_rfl · x) e).trans
      (PowerTorsion.map_map le_rfl le_rfl _ _ _).symm)

end QuotientStack

end WebsterWilliamson
