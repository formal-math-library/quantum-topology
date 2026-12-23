import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack
import Canon.Lemmas.LanglandsTheory.Tori.TrivialBundle
import Canon.Lemmas.SatakeTheory.Tori.IdentityLift

/-!
# Bundles induced along composites and from the trivial bundle

Inducing a bundle along two homomorphisms in turn is the same as inducing it along the composite,
and the bundle induced from the trivial one is trivial, compatibly with maps of bundles.

## Main results

* `SatakeTheory.Tori.nonempty_bunStackMap_comp`: composites of homomorphisms.
* `SatakeTheory.Tori.nonempty_trivialBundle_comp_bunStackMap`: the trivial bundle.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands DerivedGeometry LanglandsTheory
  LanglandsTheory.BunPicard
open scoped MonObj

namespace SatakeTheory.Tori

section Torsor

variable {B : Scheme.{u}} {G G₁ G₂ : Over B} [GrpObj G] [GrpObj G₁] [GrpObj G₂] (π₁ : G ⟶ G₁)
  (π₂ : G₁ ⟶ G₂) [IsMonHom π₁] [IsMonHom π₂] [IsAffineHom G₁.hom] [Flat G₁.hom]
  [LocallyOfFinitePresentation G₁.hom] [IsAffineHom G₂.hom] [Flat G₂.hom]
  [LocallyOfFinitePresentation G₂.hom] {Y Y' : Over B}

/-- The map to the torsor induced in two steps is equivariant along the composite. -/
theorem act_toInducedAlong_toInducedAlong (E : SchemeTorsor G Y) :
    E.act ≫ toInducedAlong π₁ E ≫ toInducedAlong π₂ (inducedAlong π₁ E) =
      lift (fst E.tot G ≫ toInducedAlong π₁ E ≫ toInducedAlong π₂ (inducedAlong π₁ E))
        (snd E.tot G ≫ π₁ ≫ π₂) ≫ (inducedAlong π₂ (inducedAlong π₁ E)).act := by
  rw [reassoc_of% act_toInducedAlong, act_toInducedAlong, comp_lift_assoc]
  simp

/-- The torsor induced along a composite maps to the torsor induced in two steps. -/
theorem exists_inducedComposite (E : SchemeTorsor G Y) {f : Y ⟶ Y} (hf : f = 𝟙 Y) :
    ∃ θ : MapOver f (inducedAlong (π₁ ≫ π₂) E) (inducedAlong π₂ (inducedAlong π₁ E)),
      toInducedAlong (π₁ ≫ π₂) E ≫ θ.hom =
        toInducedAlong π₁ E ≫ toInducedAlong π₂ (inducedAlong π₁ E) := by
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, -⟩ := existsUnique_induced_desc (π₁ ≫ π₂) (toInducedAlong (π₁ ≫ π₂) E)
    (toInducedAlong_proj _ E) (act_toInducedAlong _ E) (q := f)
    (F := inducedAlong π₂ (inducedAlong π₁ E))
    (toInducedAlong π₁ E ≫ toInducedAlong π₂ (inducedAlong π₁ E)) (by simp [hf])
    (act_toInducedAlong_toInducedAlong π₁ π₂ E)
  exact ⟨⟨θ, isPullback_of_equivariant θ h₂ h₃, h₃⟩, h₁⟩

omit [IsMonHom π₂] [IsAffineHom G₂.hom] [Flat G₂.hom] [LocallyOfFinitePresentation G₂.hom]
  [GrpObj G₂] in
/-- Maps out of an induced torsor are determined on the torsor. -/
theorem mapOver_ext_of_induced {E : SchemeTorsor G Y} {F : SchemeTorsor G₁ Y'} {f : Y ⟶ Y'}
    {m n : MapOver f (inducedAlong π₁ E) F}
    (h : toInducedAlong π₁ E ≫ m.hom = toInducedAlong π₁ E ≫ n.hom) : m = n :=
  MapOver.ext ((existsUnique_induced_desc π₁ (toInducedAlong π₁ E) (toInducedAlong_proj _ E)
    (act_toInducedAlong _ E) (toInducedAlong π₁ E ≫ n.hom)
    (by rw [Category.assoc, n.isPullback.w, toInducedAlong_proj_assoc])
    (by rw [reassoc_of% act_toInducedAlong, n.act_hom, comp_lift_assoc]; simp)).unique
      ⟨h, m.isPullback.w, m.act_hom⟩ ⟨rfl, n.isPullback.w, n.act_hom⟩)

omit [IsMonHom π₂] [IsAffineHom G₂.hom] [Flat G₂.hom] [LocallyOfFinitePresentation G₂.hom]
  [GrpObj G₂] in
/-- Composites out of an induced torsor are determined on the torsor. -/
theorem compOver_eq_of_induced {E : SchemeTorsor G Y} {Y₁ Y₂ : Over B} {F : SchemeTorsor G₁ Y'}
    {F₁ : SchemeTorsor G₁ Y₁} {F₂ : SchemeTorsor G₁ Y₂} {f : Y ⟶ Y'} {g₁ : Y ⟶ Y₁} {f₁ : Y₁ ⟶ Y'}
    {g₂ : Y ⟶ Y₂} {f₂ : Y₂ ⟶ Y'} {m₁ : MapOver g₁ (inducedAlong π₁ E) F₁} {n₁ : MapOver f₁ F₁ F}
    {m₂ : MapOver g₂ (inducedAlong π₁ E) F₂} {n₂ : MapOver f₂ F₂ F} (w₁ : g₁ ≫ f₁ = f)
    (w₂ : g₂ ≫ f₂ = f) (h : toInducedAlong π₁ E ≫ m₁.hom ≫ n₁.hom =
      toInducedAlong π₁ E ≫ m₂.hom ≫ n₂.hom) : m₁.compOver n₁ w₁ = m₂.compOver n₂ w₂ :=
  mapOver_ext_of_induced π₁ h

omit [IsMonHom π₂] [IsAffineHom G₂.hom] [Flat G₂.hom] [LocallyOfFinitePresentation G₂.hom]
  [GrpObj G₂] in
/-- A section of a torsor gives one of the induced torsor. -/
theorem comp_toInducedAlong_proj {E : SchemeTorsor G Y} {σ : Y ⟶ E.tot}
    (hσ : σ ≫ E.proj = 𝟙 Y) : (σ ≫ toInducedAlong π₁ E) ≫ (inducedAlong π₁ E).proj = 𝟙 Y := by
  rw [Category.assoc, toInducedAlong_proj, hσ]

end Torsor

section Stack

variable {k : CommRingCat.{u}} (X : Over (Spec k)) {G G₁ G₂ : Over (Spec k)} [GrpObj G]
  [GrpObj G₁] [GrpObj G₂] (π₁ : G ⟶ G₁) (π₂ : G₁ ⟶ G₂) [IsMonHom π₁] [IsMonHom π₂]
  [IsAffineHom G₁.hom] [Flat G₁.hom] [LocallyOfFinitePresentation G₁.hom]
  [IsAffineHom G₂.hom] [Flat G₂.hom] [LocallyOfFinitePresentation G₂.hom]

/-- **Inducing in two steps is inducing along the composite.** -/
theorem nonempty_bunStackMap_comp :
    Nonempty ((bunStackMap X π₁).comp (bunStackMap X π₂) ⟶ bunStackMap X (π₁ ≫ π₂)) := by
  have hid : ∀ A : BunPoint X G, X ◁ (algSpec k).map (𝟙 A.algebra).op = 𝟙 _ := fun A => by simp
  choose θ hθ using fun A : BunPoint X G => exists_inducedComposite π₁ π₂ A.torsor (hid A)
  let app : ∀ A : BunPoint X G, (inducedFunctor X π₂).obj ((inducedFunctor X π₁).obj A) ⟶
      (inducedFunctor X (π₁ ≫ π₂)).obj A := fun A => ⟨𝟙 A.algebra, θ A⟩
  have hnat : ∀ {A C : BunPoint X G} (m : A ⟶ C),
      (inducedFunctor X π₂).map ((inducedFunctor X π₁).map m) ≫ app C =
        app A ≫ (inducedFunctor X (π₁ ≫ π₂)).map m := fun {A C} m => by
    have h : (θ C).compOver (inducedMapOver π₂ (inducedMapOver π₁ m.torsor))
          (f' := X ◁ (algSpec k).map m.map.op) (by rw [hid, Category.id_comp]) =
        (inducedMapOver (π₁ ≫ π₂) m.torsor).compOver (θ A) (by rw [hid, Category.comp_id]) := by
      refine compOver_eq_of_induced (π₁ ≫ π₂) _ _ ?_
      rw [reassoc_of% hθ C, toInducedAlong_inducedMapOver, toInducedAlong_inducedMapOver_assoc,
        toInducedAlong_inducedMapOver_assoc, hθ A]
    exact BunPoint.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (congrArg MapOver.hom h)
  exact ⟨{ app := app
           naturality := fun A C m => hnat m
           isHomLift' := fun A => isHomLift_id_of_map_eq (bunStack X G₂) (app A) rfl rfl rfl }⟩

/-- **The bundle induced from the trivial bundle is trivial.** -/
theorem nonempty_trivialBundle_comp_bunStackMap {k : Type u} [CommRing k]
    (X : Over (Spec (CommRingCat.of k))) {G G₁ : Over (Spec (CommRingCat.of k))} [GrpObj G]
    [GrpObj G₁] (π : G ⟶ G₁) [IsMonHom π] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    [IsAffineHom G₁.hom] [Flat G₁.hom] [LocallyOfFinitePresentation G₁.hom] :
    Nonempty (trivialBundle X G₁ ⟶ (trivialBundle X G).comp (bunStackMap X π)) := by
  let Y := X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))
  let E := SchemeTorsor.trivial G Y
  exact nonempty_natTrans_trivialBundle ((trivialBundle X G).comp (bunStackMap X π))
    (q := ⟨CommAlgCat.of k k, inducedAlong π E⟩) rfl
    (comp_toInducedAlong_proj π (E := E) (σ := lift (𝟙 Y) (toUnit Y ≫ η[G])) (lift_fst _ _))

end Stack

end SatakeTheory.Tori

end
