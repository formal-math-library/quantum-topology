/-
Adjoints of bimodule functors are bimodule functors (Lemma 2.2.13 of Douglas, Schommer-Pries
and Snyder).
-/
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction
import Canon.TensorCat.BimoduleFunctorCategory

/-!
# Adjoints of bimodule functors

Let `M` and `N` be bimodule categories, with a monoidal category `C` acting on the left and
a monoidal category `D` acting on the right, and let `f` be a bimodule functor from `M` to
`N`. If the objects of `C` and `D` have duals, then an adjoint of the functor underlying
`f` is a bimodule functor, and the unit and the counit of the adjunction are bimodule
transformations.

* `rightAdjointμ_middle`, `leftAdjointδ_middle`: the structure morphisms that an adjoint
  inherits for the left and for the right actions are compatible with the middle
  associators.
* `middle_μ_iff_middle_δ`: for a functor that commutes with both actions, compatibility
  with the middle associators can be stated for the lineators or for their inverses.
* `BimoduleFunctor.rightAdjoint`, `BimoduleFunctor.leftAdjoint`: a right exact linear
  right, respectively left, adjoint of the functor underlying `f`, as a bimodule functor.
* `BimoduleFunctor.isBimoduleTransformation_unit_rightAdjoint` and the three lemmas after
  it: units and counits are bimodule transformations.

This is Lemma 2.2.13 of Douglas, Schommer-Pries and Snyder, *Dualizable tensor categories*.
Bimodule functors are right exact by convention here, so the adjoint is asked to be right
exact.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open Functor.LaxRightLinear Functor.OplaxRightLinear Functor.RightLinear

universe w v u

section Middle

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N : Type u} [Category.{v} M] [Category.{v} N]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]
  {F : M ⥤ N} {G : N ⥤ M} (adj : F ⊣ G)

omit [BimoduleCategory C D N] in
/-- The middle associator is natural in the object acted on. -/
theorem actionHomRight_actionHomLeft_comp_middleAssocIso_hom (c : C) {m m' : M} (f : m ⟶ m')
    (d : D) :
    (c ⊴ₗ f) ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso c m' d).hom =
      (BimoduleCategory.middleAssocIso c m d).hom ≫ c ⊴ₗ (f ⊵ᵣ d) := by
  have h := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) f (𝟙 d)
  simpa using h

/-- The lax structure morphisms of a right adjoint `G` of a functor `F` whose lineators for
the left and the right actions are compatible with the middle associators are compatible
with the middle associators. -/
theorem rightAdjointμ_middle [F.OplaxLeftLinear C] [F.OplaxRightLinear D]
    (hF : ∀ (c : C) (m : M) (d : D),
      F.map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫
          c ⊴ₗ δᵣ F m d =
        δᵣ F (c ⊙ₗ m) d ≫ δₗ F c m ⊵ᵣ d ≫
          (BimoduleCategory.middleAssocIso c (F.obj m) d).hom)
    (c : C) (n : N) (d : D) :
    (BimoduleCategory.middleAssocIso c (G.obj n) d).hom ≫ c ⊴ₗ rightAdjointμᵣ adj n d ≫
        rightAdjointμₗ adj c (n ⊙ᵣ d) =
      rightAdjointμₗ adj c n ⊵ᵣ d ≫ rightAdjointμᵣ adj (c ⊙ₗ n) d ≫
        G.map (BimoduleCategory.middleAssocIso c n d).hom := by
  apply (adj.homEquiv _ _).symm.injective
  rw [adj.homEquiv_counit, adj.homEquiv_counit]
  have h1 := map_rightAdjointμₗ_comp_counit adj c (n ⊙ᵣ d)
  have h2 := map_rightAdjointμᵣ_comp_counit adj n d
  have h3 := map_rightAdjointμₗ_comp_counit adj c n
  have h4 := map_rightAdjointμᵣ_comp_counit adj (c ⊙ₗ n) d
  have h5 := adj.counit_naturality (BimoduleCategory.middleAssocIso c n d).hom
  have h6 := actionHomRight_actionHomLeft_comp_middleAssocIso_hom c (adj.counit.app n) d
  have h7 := hF c (G.obj n) d
  dsimp only [Functor.id_obj, Functor.comp_obj] at h1 h2 h3 h4 h5 h6 h7 ⊢
  simp only [Functor.map_comp, Category.assoc]
  rw [h1, h5, reassoc_of% h4, δₗ_naturality_right_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, h2, MonoidalLeftAction.actionHomRight_comp,
    reassoc_of% h7, δᵣ_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    h3, MonoidalRightAction.comp_actionHomLeft_assoc, h6]

/-- The oplax structure morphisms of a left adjoint `F` of a functor `G` whose lax structure
morphisms for the left and the right actions are compatible with the middle associators are
compatible with the middle associators. -/
theorem leftAdjointδ_middle [G.LaxLeftLinear C] [G.LaxRightLinear D]
    (hG : ∀ (c : C) (n : N) (d : D),
      (BimoduleCategory.middleAssocIso c (G.obj n) d).hom ≫ c ⊴ₗ μᵣ G n d ≫
          μₗ G c (n ⊙ᵣ d) =
        μₗ G c n ⊵ᵣ d ≫ μᵣ G (c ⊙ₗ n) d ≫
          G.map (BimoduleCategory.middleAssocIso c n d).hom)
    (c : C) (m : M) (d : D) :
    F.map (BimoduleCategory.middleAssocIso c m d).hom ≫ leftAdjointδₗ adj c (m ⊙ᵣ d) ≫
        c ⊴ₗ leftAdjointδᵣ adj m d =
      leftAdjointδᵣ adj (c ⊙ₗ m) d ≫ leftAdjointδₗ adj c m ⊵ᵣ d ≫
        (BimoduleCategory.middleAssocIso c (F.obj m) d).hom := by
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_unit, adj.homEquiv_unit]
  have h1 := unit_comp_map_leftAdjointδₗ adj c (m ⊙ᵣ d)
  have h2 := unit_comp_map_leftAdjointδᵣ adj m d
  have h3 := unit_comp_map_leftAdjointδₗ adj c m
  have h4 := unit_comp_map_leftAdjointδᵣ adj (c ⊙ₗ m) d
  have h5 := adj.unit_naturality (BimoduleCategory.middleAssocIso c m d).hom
  have h6 := actionHomRight_actionHomLeft_comp_middleAssocIso_hom c (adj.unit.app m) d
  have h7 := hG c (F.obj m) d
  dsimp only [Functor.id_obj, Functor.comp_obj] at h1 h2 h3 h4 h5 h6 h7 ⊢
  simp only [Functor.map_comp]
  rw [reassoc_of% h5, reassoc_of% h1, ← μₗ_naturality_right,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, h2,
    MonoidalLeftAction.actionHomRight_comp_assoc, ← reassoc_of% h6, h7]
  rw [reassoc_of% h4, ← μᵣ_naturality_left_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc (adj.unit.app (c ⊙ₗ m)), h3,
    MonoidalRightAction.comp_actionHomLeft_assoc]

omit [BimoduleCategory C D M] in
/-- For a functor that commutes with the left and the right actions, the compatibility of
the lax structure morphisms with the middle associators is equivalent to that of the
lineators, their inverses. -/
theorem middle_μ_iff_middle_δ (G : N ⥤ M) [G.LeftLinear C] [G.RightLinear D] (c : C) (n : N)
    (d : D) [BimoduleCategory C D M] :
    (BimoduleCategory.middleAssocIso c (G.obj n) d).hom ≫ c ⊴ₗ μᵣ G n d ≫
          μₗ G c (n ⊙ᵣ d) =
        μₗ G c n ⊵ᵣ d ≫ μᵣ G (c ⊙ₗ n) d ≫
          G.map (BimoduleCategory.middleAssocIso c n d).hom ↔
      G.map (BimoduleCategory.middleAssocIso c n d).hom ≫ δₗ G c (n ⊙ᵣ d) ≫
          c ⊴ₗ δᵣ G n d =
        δᵣ G (c ⊙ₗ n) d ≫ δₗ G c n ⊵ᵣ d ≫
          (BimoduleCategory.middleAssocIso c (G.obj n) d).hom := by
  have e1 : (μₗ G c n ⊵ᵣ d ≫ μᵣ G (c ⊙ₗ n) d) ≫ δᵣ G (c ⊙ₗ n) d ≫ δₗ G c n ⊵ᵣ d = 𝟙 _ := by
    rw [Category.assoc, μᵣ_comp_δᵣ_assoc, ← MonoidalRightAction.comp_actionHomLeft,
      μₗ_comp_δₗ, MonoidalRightAction.id_actionHomLeft]
  have e2 : (δₗ G c (n ⊙ᵣ d) ≫ c ⊴ₗ δᵣ G n d) ≫ c ⊴ₗ μᵣ G n d ≫ μₗ G c (n ⊙ᵣ d) = 𝟙 _ := by
    rw [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc, δᵣ_comp_μᵣ,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp, δₗ_comp_μₗ]
  have e3 : (δᵣ G (c ⊙ₗ n) d ≫ δₗ G c n ⊵ᵣ d) ≫ μₗ G c n ⊵ᵣ d ≫ μᵣ G (c ⊙ₗ n) d = 𝟙 _ := by
    rw [Category.assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc, δₗ_comp_μₗ,
      MonoidalRightAction.id_actionHomLeft, Category.id_comp, δᵣ_comp_μᵣ]
  have e4 : (c ⊴ₗ μᵣ G n d ≫ μₗ G c (n ⊙ᵣ d)) ≫ δₗ G c (n ⊙ᵣ d) ≫ c ⊴ₗ δᵣ G n d = 𝟙 _ := by
    rw [Category.assoc, μₗ_comp_δₗ_assoc, ← MonoidalLeftAction.actionHomRight_comp,
      μᵣ_comp_δᵣ, MonoidalLeftAction.actionHomRight_id]
  let A : (c ⊙ₗ G.obj n) ⊙ᵣ d ≅ G.obj ((c ⊙ₗ n) ⊙ᵣ d) :=
    { hom := μₗ G c n ⊵ᵣ d ≫ μᵣ G (c ⊙ₗ n) d
      inv := δᵣ G (c ⊙ₗ n) d ≫ δₗ G c n ⊵ᵣ d
      hom_inv_id := e1
      inv_hom_id := e3 }
  let B : c ⊙ₗ G.obj n ⊙ᵣ d ≅ G.obj (c ⊙ₗ n ⊙ᵣ d) :=
    { hom := c ⊴ₗ μᵣ G n d ≫ μₗ G c (n ⊙ᵣ d)
      inv := δₗ G c (n ⊙ᵣ d) ≫ c ⊴ₗ δᵣ G n d
      hom_inv_id := e4
      inv_hom_id := e2 }
  have key : ∀ {X X' Y Y' : M} (A : X ≅ Y) (B : X' ≅ Y') (p : X ⟶ X') (q : Y ⟶ Y'),
      p ≫ B.hom = A.hom ≫ q ↔ q ≫ B.inv = A.inv ≫ p := by
    intro X X' Y Y' A B p q
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact eq_comm
  rw [← Category.assoc (μₗ G c n ⊵ᵣ d), ← Category.assoc (δᵣ G (c ⊙ₗ n) d)]
  exact key A B _ _

end Middle

namespace BimoduleFunctor

variable {k : Type w} [Field k]
variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N : Type u}
  [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
  [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]

section RightAdjoint

variable [RightRigidCategory C] [LeftRigidCategory D] (f : BimoduleFunctor k C D M N)
  {G : N ⥤ M} (adj : f.toFunctor ⊣ G) (hG : IsRightExactLinear k G)

/-- Lemma 2.2.13 for right adjoints: a right exact linear right adjoint `G` of the functor
underlying a bimodule functor `f` is a bimodule functor, when the objects of `C` have right
duals and those of `D` have left duals. Its lineators are the inverses of the morphisms
`rightAdjointμₗ adj c n` and `rightAdjointμᵣ adj n d`. -/
noncomputable def rightAdjoint : BimoduleFunctor k C D N M :=
  letI := rightAdjointLeftLinear (C := C) adj
  letI := rightAdjointRightLinear (D := D) adj
  { toFunctor := G
    isRightExactLinear := hG
    middle := fun c n d =>
      (middle_μ_iff_middle_δ G c n d).1 (rightAdjointμ_middle adj f.middle c n d) }

/-- The functor underlying the right adjoint bimodule functor is the given right adjoint. -/
theorem rightAdjoint_toFunctor : (f.rightAdjoint adj hG).toFunctor = G :=
  rfl

/-- The unit of the adjunction is a bimodule transformation from the identity bimodule
functor to the composite of a bimodule functor and its right adjoint. -/
theorem isBimoduleTransformation_unit_rightAdjoint :
    IsBimoduleTransformation C D (F := (BimoduleFunctor.id k C D M).toFunctor)
      (G := (f.comp (f.rightAdjoint adj hG)).toFunctor) adj.unit := by
  let _ := rightAdjointLeftLinear (C := C) adj
  let _ := rightAdjointRightLinear (D := D) adj
  constructor
  · intro c m
    have h := unit_comp_map_δₗ adj c m
    have h' : rightAdjointμₗ adj c (f.toFunctor.obj m) ≫ δₗ G c (f.toFunctor.obj m) = 𝟙 _ :=
      μₗ_comp_δₗ G c (f.toFunctor.obj m)
    change 𝟙 (c ⊙ₗ m) ≫ c ⊴ₗ adj.unit.app m =
      adj.unit.app (c ⊙ₗ m) ≫ G.map (δₗ f.toFunctor c m) ≫ δₗ G c (f.toFunctor.obj m)
    rw [reassoc_of% h, h', Category.comp_id, Category.id_comp]
  · intro m d
    have h := unit_comp_map_δᵣ adj m d
    have h' : rightAdjointμᵣ adj (f.toFunctor.obj m) d ≫ δᵣ G (f.toFunctor.obj m) d = 𝟙 _ :=
      μᵣ_comp_δᵣ G (f.toFunctor.obj m) d
    change 𝟙 (m ⊙ᵣ d) ≫ adj.unit.app m ⊵ᵣ d =
      adj.unit.app (m ⊙ᵣ d) ≫ G.map (δᵣ f.toFunctor m d) ≫ δᵣ G (f.toFunctor.obj m) d
    rw [reassoc_of% h, h', Category.comp_id, Category.id_comp]

/-- The counit of the adjunction is a bimodule transformation from the composite of the
right adjoint of a bimodule functor and the bimodule functor to the identity bimodule
functor. -/
theorem isBimoduleTransformation_counit_rightAdjoint :
    IsBimoduleTransformation C D (F := ((f.rightAdjoint adj hG).comp f).toFunctor)
      (G := (BimoduleFunctor.id k C D N).toFunctor) adj.counit := by
  let _ := rightAdjointLeftLinear (C := C) adj
  let _ := rightAdjointRightLinear (D := D) adj
  constructor
  · intro c n
    have h := map_rightAdjointμₗ_comp_counit adj c n
    have h' : δₗ G c n ≫ rightAdjointμₗ adj c n = 𝟙 _ := δₗ_comp_μₗ G c n
    change (f.toFunctor.map (δₗ G c n) ≫ δₗ f.toFunctor c (G.obj n)) ≫
      c ⊴ₗ adj.counit.app n = adj.counit.app (c ⊙ₗ n) ≫ 𝟙 (c ⊙ₗ n)
    rw [Category.assoc, ← h, ← Functor.map_comp_assoc, h', CategoryTheory.Functor.map_id,
      Category.id_comp]
    exact (Category.comp_id _).symm
  · intro n d
    have h := map_rightAdjointμᵣ_comp_counit adj n d
    have h' : δᵣ G n d ≫ rightAdjointμᵣ adj n d = 𝟙 _ := δᵣ_comp_μᵣ G n d
    change (f.toFunctor.map (δᵣ G n d) ≫ δᵣ f.toFunctor (G.obj n) d) ≫
      adj.counit.app n ⊵ᵣ d = adj.counit.app (n ⊙ᵣ d) ≫ 𝟙 (n ⊙ᵣ d)
    rw [Category.assoc, ← h, ← Functor.map_comp_assoc, h', CategoryTheory.Functor.map_id,
      Category.id_comp]
    exact (Category.comp_id _).symm

end RightAdjoint

section LeftAdjoint

variable [LeftRigidCategory C] [RightRigidCategory D] (f : BimoduleFunctor k C D M N)
  {L : N ⥤ M} (adj : L ⊣ f.toFunctor) (hL : IsRightExactLinear k L)

/-- Lemma 2.2.13 for left adjoints: a right exact linear left adjoint `L` of the functor
underlying a bimodule functor `f` is a bimodule functor, when the objects of `C` have left
duals and those of `D` have right duals. Its lineators are the morphisms
`leftAdjointδₗ adj c n` and `leftAdjointδᵣ adj n d`. -/
noncomputable def leftAdjoint : BimoduleFunctor k C D N M :=
  letI := leftAdjointLeftLinear (C := C) adj
  letI := leftAdjointRightLinear (D := D) adj
  { toFunctor := L
    isRightExactLinear := hL
    middle := fun c n d =>
      leftAdjointδ_middle adj
        (fun c m d => (middle_μ_iff_middle_δ f.toFunctor c m d).2 (f.middle c m d)) c n d }

/-- The functor underlying the left adjoint bimodule functor is the given left adjoint. -/
theorem leftAdjoint_toFunctor : (f.leftAdjoint adj hL).toFunctor = L :=
  rfl

/-- The unit of the adjunction is a bimodule transformation from the identity bimodule
functor to the composite of the left adjoint of a bimodule functor and the bimodule
functor. -/
theorem isBimoduleTransformation_unit_leftAdjoint :
    IsBimoduleTransformation C D (F := (BimoduleFunctor.id k C D N).toFunctor)
      (G := ((f.leftAdjoint adj hL).comp f).toFunctor) adj.unit := by
  let _ := leftAdjointLeftLinear (C := C) adj
  let _ := leftAdjointRightLinear (D := D) adj
  constructor
  · intro c n
    have h := unit_comp_map_leftAdjointδₗ adj c n
    change 𝟙 (c ⊙ₗ n) ≫ c ⊴ₗ adj.unit.app n =
      adj.unit.app (c ⊙ₗ n) ≫ f.toFunctor.map (leftAdjointδₗ adj c n) ≫
        δₗ f.toFunctor c (L.obj n)
    rw [reassoc_of% h, μₗ_comp_δₗ, Category.comp_id, Category.id_comp]
  · intro n d
    have h := unit_comp_map_leftAdjointδᵣ adj n d
    change 𝟙 (n ⊙ᵣ d) ≫ adj.unit.app n ⊵ᵣ d =
      adj.unit.app (n ⊙ᵣ d) ≫ f.toFunctor.map (leftAdjointδᵣ adj n d) ≫
        δᵣ f.toFunctor (L.obj n) d
    rw [reassoc_of% h, μᵣ_comp_δᵣ, Category.comp_id, Category.id_comp]

/-- The counit of the adjunction is a bimodule transformation from the composite of a
bimodule functor and its left adjoint to the identity bimodule functor. -/
theorem isBimoduleTransformation_counit_leftAdjoint :
    IsBimoduleTransformation C D (F := (f.comp (f.leftAdjoint adj hL)).toFunctor)
      (G := (BimoduleFunctor.id k C D M).toFunctor) adj.counit := by
  let _ := leftAdjointLeftLinear (C := C) adj
  let _ := leftAdjointRightLinear (D := D) adj
  constructor
  · intro c m
    have h := map_μₗ_comp_counit adj c m
    change (L.map (δₗ f.toFunctor c m) ≫ leftAdjointδₗ adj c (f.toFunctor.obj m)) ≫
      c ⊴ₗ adj.counit.app m = adj.counit.app (c ⊙ₗ m) ≫ 𝟙 (c ⊙ₗ m)
    rw [Category.assoc, ← h, ← Functor.map_comp_assoc, δₗ_comp_μₗ,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.comp_id _).symm
  · intro m d
    have h := map_μᵣ_comp_counit adj m d
    change (L.map (δᵣ f.toFunctor m d) ≫ leftAdjointδᵣ adj (f.toFunctor.obj m) d) ≫
      adj.counit.app m ⊵ᵣ d = adj.counit.app (m ⊙ᵣ d) ≫ 𝟙 (m ⊙ᵣ d)
    rw [Category.assoc, ← h, ← Functor.map_comp_assoc, δᵣ_comp_μᵣ,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.comp_id _).symm

end LeftAdjoint

end BimoduleFunctor

end TensorCat
