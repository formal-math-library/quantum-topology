/-
Composable sequences of diagrams over small open subsets of a surface and their values, for the
locality of skein categories in Cooke, Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.Transport

/-!
# Chains of diagrams over small open subsets

A chain from a boundary of `U` to another is a composable sequence of diagrams, each over a
member of a family of open subsets. It gives a morphism of the category of ribbon diagrams over
`U`, and a system on the family gives it a value.

## Main definitions

* `RibbonGraphB.SurfaceChain`
* `RibbonGraphB.SurfaceChain.toHom`
* `RibbonGraphB.SkeinSystem.base`
* `RibbonGraphB.SkeinSystem.chainValue`
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u v' u'

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}

/-- A composable sequence of diagrams over members of `P` between boundaries over `U`. -/
inductive SurfaceChain (P : Opens M → Prop) :
    SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C → Type _
  | /-- The empty sequence. -/
    nil (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) : SurfaceChain P X X
  | /-- A diagram over a member followed by a sequence. -/
    cons {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (W : Opens M) (hW : P W)
      (hX : ∀ a ∈ X.pts, a.1.proj ∈ W) (hY : ∀ a ∈ Y.pts, a.1.proj ∈ W)
      (T : SurfaceDiagram W (X.restrict W hX) (Y.restrict W hY)) (L : SurfaceChain P Y Z) :
      SurfaceChain P X Z

namespace SurfaceChain

variable {P : Opens M → Prop} {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Two sequences, one after the other. -/
def append : ∀ {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C},
    SurfaceChain P X Y → SurfaceChain P Y Z → SurfaceChain P X Z
  | _, _, _, .nil _, L' => L'
  | _, _, _, .cons W hW hX hY T L, L' => .cons W hW hX hY T (L.append L')

/-- The morphism of a sequence in the category of ribbon diagrams over `U`. -/
def toHom (k : Type w) [CommRing k] (hP : ∀ W, P W → W ≤ U) :
    ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}, SurfaceChain P X Y →
      (SurfaceRibbonCat.of k X ⟶ SurfaceRibbonCat.of k Y)
  | _, _, .nil X => 𝟙 (SurfaceRibbonCat.of k X)
  | X, _, .cons (Y := Y) W hW _ _ T L =>
    (show SurfaceRibbonCat.of k X ⟶ SurfaceRibbonCat.of k Y from
      (T.inclusion (hP W hW)).toHom k) ≫ toHom k hP L

end SurfaceChain

variable [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SkeinSystem

variable {P : Opens M → Prop} {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]
  (Ψ : SkeinSystem k θ E P) (hP : IsFineBasisOn U P)

variable (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)

/-- A member that contains a boundary. -/
def baseMember : Opens M :=
  (hP.exists_mem_boundary X le_rfl X.mem_surface).choose

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [BraidedCategory C] [Preadditive C]
  [MonoidalPreadditive C] in
theorem baseMember_mem : P (baseMember hP X) :=
  (hP.exists_mem_boundary X le_rfl X.mem_surface).choose_spec.1

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [BraidedCategory C] [Preadditive C]
  [MonoidalPreadditive C] in
theorem mem_baseMember : ∀ a ∈ X.pts, a.1.proj ∈ baseMember hP X :=
  (hP.exists_mem_boundary X le_rfl X.mem_surface).choose_spec.2.2

/-- The value of a system at a boundary over `U`. -/
abbrev base : E :=
  Ψ.val X (baseMember_mem hP X) (mem_baseMember hP X)

variable {W : Opens M} (hW : P W) (hX : ∀ a ∈ X.pts, a.1.proj ∈ W)

/-- The isomorphism between the value at a boundary over `U` and the value in a member. -/
def baseIso : Ψ.base hP X ≅ Ψ.val X hW hX where
  hom := Ψ.transport X hP (baseMember_mem hP X) hW (mem_baseMember hP X) hX
  inv := Ψ.transport X hP hW (baseMember_mem hP X) hX (mem_baseMember hP X)
  hom_inv_id := (Ψ.transport_transport X hP _ hW _ _ hX _).trans
    (Ψ.transport_self X hP _ _)
  inv_hom_id := (Ψ.transport_transport X hP hW _ hW hX _ hX).trans
    (Ψ.transport_self X hP hW hX)

/-- The isomorphisms to two members differ by the morphism between them. -/
theorem baseIso_transport {W' : Opens M} (hW' : P W') (hX' : ∀ a ∈ X.pts, a.1.proj ∈ W') :
    (Ψ.baseIso hP X hW hX).hom ≫ Ψ.transport X hP hW hW' hX hX' =
      (Ψ.baseIso hP X hW' hX').hom :=
  Ψ.transport_transport X hP _ hW hW' _ hX hX'

/-- The value of a sequence of diagrams. -/
def chainValue : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}, SurfaceChain P X Y →
    (Ψ.base hP X ⟶ Ψ.base hP Y)
  | _, _, .nil X => 𝟙 (Ψ.base hP X)
  | X, _, .cons (Y := Y) W hW hX hY T L =>
    (Ψ.baseIso hP X hW hX).hom ≫ (Ψ.app W hW).map (SkeinCat.homMk k θ T) ≫
      (Ψ.baseIso hP Y hW hY).inv ≫ chainValue L

/-- The value of two sequences one after the other is the composite of their values. -/
theorem chainValue_append : ∀ {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (L : SurfaceChain P X Y) (L' : SurfaceChain P Y Z),
    Ψ.chainValue hP (L.append L') = Ψ.chainValue hP L ≫ Ψ.chainValue hP L'
  | _, _, _, .nil _, L' => (Category.id_comp _).symm
  | _, _, _, .cons W hW hX hY T L, L' => by
    simp only [SurfaceChain.append, chainValue, chainValue_append L L', Category.assoc]

variable {X} {Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hY : ∀ a ∈ Y.pts, a.1.proj ∈ W)

/-- The value of one diagram. -/
theorem chainValue_single (T : SurfaceDiagram W (X.restrict W hX) (Y.restrict W hY)) :
    Ψ.chainValue hP (.cons W hW hX hY T (.nil Y)) =
      (Ψ.baseIso hP X hW hX).hom ≫ (Ψ.app W hW).map (SkeinCat.homMk k θ T) ≫
        (Ψ.baseIso hP Y hW hY).inv := by
  simp only [chainValue, Category.comp_id]

/-- A diagram over a member has the value of the same diagram over a larger member. -/
theorem chainValue_inclusion {W' : Opens M} (hW' : P W') (h : W ≤ W')
    (T : SurfaceDiagram W (X.restrict W hX) (Y.restrict W hY)) :
    Ψ.chainValue hP (.cons W' hW' (fun a ha => h (hX a ha)) (fun a ha => h (hY a ha))
        (T.inclusion h) (.nil Y)) =
      Ψ.chainValue hP (.cons W hW hX hY T (.nil Y)) := by
  refine (Ψ.chainValue_single hP hW' (fun a ha => h (hX a ha)) (fun a ha => h (hY a ha))
    (T.inclusion h)).trans (Eq.trans ?_ (Ψ.chainValue_single hP hW hX hY T).symm)
  rw [← cancel_mono (Ψ.baseIso hP Y hW hY).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have e : (Ψ.baseIso hP Y hW' fun a ha => h (hY a ha)).inv ≫ (Ψ.baseIso hP Y hW hY).hom =
      Ψ.transport Y hP hW' hW (fun a ha => h (hY a ha)) hY :=
    Ψ.transport_transport Y hP hW' _ hW _ _ hY
  refine ((congrArg (CategoryStruct.comp _) (congrArg (CategoryStruct.comp _) e)).trans
    (congrArg (CategoryStruct.comp _) (Ψ.map_inclusion_transport X hP hW' hW hX hY h T))).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun f => CategoryStruct.comp f _) (Ψ.baseIso_transport hP X hW' (fun a ha => h (hX a ha)) hW hX))

end SkeinSystem

end RibbonGraphB

end
