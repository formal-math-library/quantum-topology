/-
The comparisons between the values of a system of functors at the members that contain a
boundary, for the locality of skein categories in Cooke, Excision of skein categories and
factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Canon.Lemmas.RibbonGraph.Surface.Locality.System

/-!
# Values of a system at a boundary

Let `P` be a family of open subsets of `U` among which every finite subset of an open subset of
`U` has a neighbourhood inside it. The values of a system on `P` at one boundary over `U`, read
in the members that contain it, are joined by one canonical morphism.

## Main definitions

* `RibbonGraphB.IsFineBasisOn`
* `RibbonGraphB.SkeinSystem.transport`
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u v' u'

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ℝ × ℝ) M]

/-- A fine basis of the open subset `U`: members lie in `U`, and every finite subset of an open
subset of `U` lies in a member inside it. -/
structure IsFineBasisOn (U : Opens M) (P : Opens M → Prop) : Prop where
  le : ∀ W, P W → W ≤ U
  exists_mem : ∀ O : Opens M, O ≤ U → ∀ s : Set M, s.Finite → s ⊆ O →
    ∃ W, P W ∧ W ≤ O ∧ s ⊆ W

omit [ChartedSpace (ℝ × ℝ) M] in
/-- A fine basis of a surface is one of the whole surface. -/
theorem IsFineBasis.isFineBasisOn_top {P : Opens M → Prop} (hP : IsFineBasis P) :
    IsFineBasisOn ⊤ P where
  le _ _ := le_top
  exists_mem O _ s hs hsO :=
    let ⟨W, hW, hsW, hWO⟩ := hP s O hs hsO
    ⟨W, hW, hWO, hsW⟩

omit [Category.{v} C] in
/-- A boundary over `U` lies in a member of a basis inside every open subset that contains it. -/
theorem IsFineBasisOn.exists_mem_boundary {U : Opens M} {P : Opens M → Prop}
    (hP : IsFineBasisOn U P) (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) {O : Opens M} (hO : O ≤ U)
    (hX : ∀ a ∈ X.pts, a.1.proj ∈ O) :
    ∃ W, P W ∧ W ≤ O ∧ ∀ a ∈ X.pts, a.1.proj ∈ W := by
  obtain ⟨W, hW, hWO, hs⟩ := hP.exists_mem O hO ((fun a => a.1.proj) '' X.pts)
    (X.finite.image _) (by rintro _ ⟨a, ha, rfl⟩; exact hX a ha)
  exact ⟨W, hW, hWO, fun a ha => hs ⟨a, ha, rfl⟩⟩

variable [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C]
  (k : Type w) [CommRing k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C) [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

namespace SkeinSystem

variable {k θ} {U : Opens M} {P : Opens M → Prop} {E : Type u'} [Category.{v'} E] [Preadditive E]
  [Linear k E] (Ψ : SkeinSystem k θ E P) (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)

/-- The value of a system at a boundary read in a member that contains it. -/
abbrev val {W : Opens M} (hW : P W) (hX : ∀ a ∈ X.pts, a.1.proj ∈ W) : E :=
  (Ψ.app W hW).obj (SkeinCat.obj k θ (X.restrict _ hX))

/-- The isomorphism of an inclusion at the boundary. -/
abbrev down {V W : Opens M} (hV : P V) (hW : P W) (h : V ≤ W)
    (hX : ∀ a ∈ X.pts, a.1.proj ∈ V) :
    Ψ.val X hW (fun a ha => h (hX a ha)) ≅ Ψ.val X hV hX :=
  (Ψ.iso hV hW h).app (SkeinCat.obj k θ (X.restrict _ hX))

/-- The cocycle law at a boundary. -/
theorem down_comp {V W Z : Opens M} (hV : P V) (hW : P W) (hZ : P Z) (h : V ≤ W)
    (h' : W ≤ Z) (hX : ∀ a ∈ X.pts, a.1.proj ∈ V) :
    (Ψ.down X hW hZ h' fun a ha => h (hX a ha)).hom ≫ (Ψ.down X hV hW h hX).hom =
      (Ψ.down X hV hZ (h.trans h') hX).hom :=
  (Ψ.iso_trans hV hW hZ h h' (SkeinCat.obj k θ (X.restrict _ hX))).trans (Category.id_comp _)

/-- The functor of a member respects scalars. -/
theorem map_smul {W : Opens M} (hW : P W) {A B : SkeinCat k θ W} (r : k) (f : A ⟶ B) :
    (Ψ.app W hW).map (r • f) = r • (Ψ.app W hW).map f :=
  have := Ψ.additive W hW
  have := Ψ.linear W hW
  Functor.map_smul _ _ _

variable (hP : IsFineBasisOn U P) {W W' W'' : Opens M} (hW : P W) (hW' : P W')
  (hW'' : P W'') (hX : ∀ a ∈ X.pts, a.1.proj ∈ W) (hX' : ∀ a ∈ X.pts, a.1.proj ∈ W')
  (hX'' : ∀ a ∈ X.pts, a.1.proj ∈ W'')

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C]
  [MonoidalPreadditive C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
include hP hW hX hX' in
/-- Two members that contain a boundary have a common member below them that contains it. -/
theorem exists_below :
    ∃ V, ∃ _ : P V, ∃ _ : ∀ a ∈ X.pts, a.1.proj ∈ V, V ≤ W ∧ V ≤ W' := by
  obtain ⟨V, hV, hVO, hXV⟩ := hP.exists_mem_boundary X (O := W ⊓ W')
    (inf_le_left.trans (hP.le W hW)) fun a ha => ⟨hX a ha, hX' a ha⟩
  exact ⟨V, hV, hXV, hVO.trans inf_le_left, hVO.trans inf_le_right⟩

/-- The morphism between the values at a boundary in two members, through a member below both. -/
def transport : Ψ.val X hW hX ⟶ Ψ.val X hW' hX' :=
  (Ψ.down X (exists_below X hP hW hX hX').choose_spec.choose hW
      (exists_below X hP hW hX hX').choose_spec.choose_spec.choose_spec.1
      (exists_below X hP hW hX hX').choose_spec.choose_spec.choose).hom ≫
    (Ψ.down X (exists_below X hP hW hX hX').choose_spec.choose hW'
      (exists_below X hP hW hX hX').choose_spec.choose_spec.choose_spec.2
      (exists_below X hP hW hX hX').choose_spec.choose_spec.choose).inv

/-- Every member below both gives the same morphism. -/
theorem transport_eq {V : Opens M} (hV : P V) (h : V ≤ W) (h' : V ≤ W')
    (hXV : ∀ a ∈ X.pts, a.1.proj ∈ V) :
    Ψ.transport X hP hW hW' hX hX' =
      (Ψ.down X hV hW h hXV).hom ≫ (Ψ.down X hV hW' h' hXV).inv := by
  have key : ∀ {A B : Opens M} (hA : P A) (hB : P B) (hXA : ∀ a ∈ X.pts, a.1.proj ∈ A)
      (hXB : ∀ a ∈ X.pts, a.1.proj ∈ B) (hB' : B ≤ A) (h₁ : A ≤ W) (h₂ : A ≤ W'),
      (Ψ.down X hA hW h₁ hXA).hom ≫ (Ψ.down X hA hW' h₂ hXA).inv =
        (Ψ.down X hB hW (hB'.trans h₁) hXB).hom ≫
          (Ψ.down X hB hW' (hB'.trans h₂) hXB).inv := by
    intro A B hA hB hXA hXB hB' h₁ h₂
    rw [← Ψ.down_comp X hB hA hW hB' h₁ hXB, Iso.eq_comp_inv, Category.assoc,
      ← Ψ.down_comp X hB hA hW' hB' h₂ hXB, Iso.inv_hom_id_assoc]
  obtain ⟨hV₀, hXV₀, hl, hr⟩ := (exists_below X hP hW hX hX').choose_spec
  obtain ⟨D, hD, hXD, hD₁, hD₂⟩ := exists_below X hP hV₀ hXV₀ hXV
  exact (key hV₀ hD hXV₀ hXD hD₁ hl hr).trans (key hV hD hXV hXD hD₂ h h').symm

/-- The morphism from a value to itself is the identity. -/
theorem transport_self : Ψ.transport X hP hW hW hX hX = 𝟙 _ :=
  (Ψ.transport_eq X hP hW hW hX hX hW le_rfl le_rfl hX).trans (Iso.hom_inv_id _)

/-- The morphisms between the values compose. -/
theorem transport_transport :
    Ψ.transport X hP hW hW' hX hX' ≫ Ψ.transport X hP hW' hW'' hX' hX'' =
      Ψ.transport X hP hW hW'' hX hX'' := by
  obtain ⟨V, hV, hXV, hV₁, hV₂⟩ := exists_below X hP hW hX hX'
  obtain ⟨D, hD, hXD, hD₁, hD₂⟩ := exists_below X hP hV hXV hX''
  rw [Ψ.transport_eq X hP hW hW' hX hX' hD (hD₁.trans hV₁) (hD₁.trans hV₂) hXD,
    Ψ.transport_eq X hP hW' hW'' hX' hX'' hD (hD₁.trans hV₂) hD₂ hXD,
    Ψ.transport_eq X hP hW hW'' hX hX'' hD (hD₁.trans hV₁) hD₂ hXD, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- To a member below, the morphism is the isomorphism of the inclusion. -/
theorem transport_of_le (h : W' ≤ W) :
    Ψ.transport X hP hW hW' hX hX' = (Ψ.down X hW' hW h hX').hom := by
  rw [Ψ.transport_eq X hP hW hW' hX hX' hW' h le_rfl hX', Iso.comp_inv_eq,
    Ψ.down_comp X hW' hW' hW le_rfl h hX']

variable {Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hY : ∀ a ∈ Y.pts, a.1.proj ∈ W')

/-- The morphism of a diagram over a member commutes with the inclusion into a larger one. -/
theorem map_inclusion_transport (h : W' ≤ W)
    (T : SurfaceDiagram W' (X.restrict _ hX') (Y.restrict _ hY)) :
    (Ψ.app W hW).map (SkeinCat.homMk k θ (T.inclusion h)) ≫
        Ψ.transport Y hP hW hW' (fun a ha => h (hY a ha)) hY =
      Ψ.transport X hP hW hW' (fun a ha => h (hX' a ha)) hX' ≫
        (Ψ.app W' hW').map (SkeinCat.homMk k θ T) := by
  rw [Ψ.transport_of_le X hP hW hW' _ hX' h, Ψ.transport_of_le Y hP hW hW' _ hY h]
  have e := (Ψ.iso hW' hW h).hom.naturality (SkeinCat.homMk k θ T)
  simp only [Functor.comp_map, SkeinCat.inclusion_map_homMk] at e
  exact e

end SkeinSystem

end RibbonGraphB

end
