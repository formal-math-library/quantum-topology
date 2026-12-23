import Canon.AlgebraicTopology.Quasicategory.TwoCategory
import Mathlib.CategoryTheory.Core

/-!
# The core of a nerve

For a small category `D`, the maximal Kan subcomplex `SSet.coherentCore (nerve D)` of the nerve
consists of the chains all of whose arrows are isomorphisms (`mem_of_isoEdges`,
`isoEdges_of_mem`), and it is the nerve of the groupoid core `Core D` (`iso`).
-/

universe u

namespace SSet

namespace coherentCoreNerve

open CategoryTheory Simplicial Opposite

variable {D : Type u} [SmallCategory D]

/-- A chain of composable arrows has isomorphisms as edges when the arrow it gives from any
vertex to any later vertex is an isomorphism. -/
def IsoEdges {n : ℕ} (σ : ComposableArrows D n) : Prop :=
  ∀ (i j : Fin (n + 1)) (h : i ⟶ j), IsIso (σ.map h)

/-- The map from the walking isomorphism to the nerve of `D` given by an isomorphism `e` of
`D`. -/
def ofIso {X Y : D} (e : X ≅ Y) : coherentIso.{u} ⟶ nerve D where
  app _ := TypeCat.ofHom fun x => ((WalkingIso.fromIso e).mapComposableArrows _).obj x
  naturality _ _ _ := rfl

/-- The map of an isomorphism `e` sends the forward edge of the walking isomorphism to the
edge `e.hom` of the nerve. -/
lemma ofIso_hom {X Y : D} (e : X ≅ Y) :
    (ofIso e).app (op ⦋1⦌) coherentIso.hom.edge = ComposableArrows.mk₁ e.hom :=
  ComposableArrows.ext₁ rfl rfl (by
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine Eq.trans ?_ (Category.comp_id _).symm
    rfl)

/-- A simplex of the nerve whose edges are isomorphisms lies in the core of the nerve. -/
lemma mem_of_isoEdges {m : SimplexCategoryᵒᵖ} (σ : (nerve D).obj m)
    (hσ : IsoEdges (n := m.unop.len) σ) : σ ∈ (coherentCore (nerve D)).obj m := by
  intro e
  let a : ComposableArrows D 1 := (nerve D).map e.op σ
  have : IsIso a.hom := hσ _ _ _
  refine ⟨ofIso (asIso a.hom), ?_⟩
  rw [ofIso_hom]
  exact ComposableArrows.mk₁_hom a

/-- A morphism is an isomorphism when its composite with identity casts on both sides is one. -/
lemma isIso_of_conj {X X' Y Y' : D} (f : X ⟶ Y) (p : X' = X) (q : Y = Y')
    (hf : IsIso (eqToHom p ≫ f ≫ eqToHom q)) : IsIso f := by
  subst p q
  simpa using hf

/-- A simplex in the core of the nerve has isomorphisms as edges: the inverse edge and its two
triangles are the two equations of an inverse. -/
lemma isoEdges_of_mem {m : SimplexCategoryᵒᵖ} (σ : (nerve D).obj m)
    (hσ : σ ∈ (coherentCore (nerve D)).obj m) : IsoEdges (n := m.unop.len) σ := by
  intro i j h
  obtain ⟨g, hg⟩ := hσ (SimplexCategory.mkOfLe i j (leOfHom h))
  let a : (nerve D) _⦋1⦌ := (nerve D).map (SimplexCategory.mkOfLe i j (leOfHom h)).op σ
  let E : Edge ((nerve D).δ 1 a) ((nerve D).δ 0 a) := Edge.mk a rfl rfl
  let I : E.InvStruct := coherentIso.invStructOfEqMapHom hg.symm
  have h₁ := (nerve.homEquiv_comp I.homInvId).trans (nerve.homEquiv_id _)
  have h₂ := (nerve.homEquiv_comp I.invHomId).trans (nerve.homEquiv_id _)
  have : IsIso (nerve.homEquiv E) := ⟨⟨_, h₁, h₂⟩⟩
  exact isIso_of_conj (σ.map h) _ _ this

/-- The chain of `Core D` over a chain of `D` whose edges are isomorphisms. -/
noncomputable def lift {n : ℕ} (σ : ComposableArrows D n) (hσ : IsoEdges σ) :
    ComposableArrows (Core D) n where
  obj i := ⟨σ.obj i⟩
  map {i j} h := ⟨@asIso _ _ _ _ (σ.map h) (hσ i j h)⟩
  map_id i := Core.hom_ext (by simp)
  map_comp f g := Core.hom_ext (by simp)

/-- Lifting the image of a chain of `Core D` gives the chain back. -/
lemma lift_inclusion {n : ℕ} (τ : ComposableArrows (Core D) n)
    (h : IsoEdges (((Core.inclusion D).mapComposableArrows n).obj τ)) :
    lift _ h = τ :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (Core.hom_ext rfl))

/-- The nerve of the inclusion `Core D ⥤ D`, as a map into the core of the nerve of `D`. -/
def toCore : nerve (Core D) ⟶ (coherentCore (nerve D)).toSSet :=
  Subcomplex.lift (nerveMap (Core.inclusion D)) (by
    rintro m _ ⟨τ, rfl⟩
    exact mem_of_isoEdges _ (fun i j h => (inferInstance : IsIso (τ.map h).iso.hom)))

/-- The map from the nerve of the groupoid core to the core of the nerve is an isomorphism: a
bijection in each degree. -/
theorem isIso_toCore : IsIso (toCore (D := D)) := by
  have : ∀ m, IsIso ((toCore (D := D)).app m) := fun m => by
    refine (isIso_iff_bijective _).2 ⟨fun τ τ' hh => ?_, fun σ => ?_⟩
    · have h' : (nerveMap (Core.inclusion D)).app m τ =
          (nerveMap (Core.inclusion D)).app m τ' :=
        congrArg Subtype.val hh
      have hτ : IsoEdges (((Core.inclusion D).mapComposableArrows _).obj τ) :=
        fun i j h => (inferInstance : IsIso (τ.map h).iso.hom)
      have hτ' : IsoEdges (((Core.inclusion D).mapComposableArrows _).obj τ') :=
        fun i j h => (inferInstance : IsIso (τ'.map h).iso.hom)
      rw [← lift_inclusion τ hτ, ← lift_inclusion τ' hτ']
      have key : ∀ (σ σ' : ComposableArrows D m.unop.len) (hσ : IsoEdges σ)
          (hσ' : IsoEdges σ'), σ = σ' → lift σ hσ = lift σ' hσ' := by
        rintro _ _ _ _ rfl
        rfl
      exact key _ _ _ _ h'
    · exact ⟨lift σ.1 (isoEdges_of_mem σ.1 σ.2), Subtype.ext rfl⟩
  exact NatIso.isIso_of_isIso_app _

variable (D) in
/-- The core of the nerve of a category `D` is the nerve of its groupoid core `Core D`. -/
noncomputable def iso : (coherentCore (nerve D)).toSSet ≅ nerve (Core D) :=
  have := isIso_toCore (D := D)
  (asIso (toCore (D := D))).symm

end coherentCoreNerve

end SSet
