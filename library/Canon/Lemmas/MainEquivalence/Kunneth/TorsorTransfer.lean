import Canon.LanglandsStatement.CrossChain
import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscFunction

/-!
# Torsors of a second group that belong to torsors of a first

A torsor for a product of groups belongs to a torsor of the first factor if its projection to the
second factor comes from a fixed torsor on a base.  Maps of torsors extend to torsors that belong to
them.

## Main definitions

* `MainEquivalence.TorsorTransfer`: such relations between torsors of two groups.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral SatakeTheory
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- **Torsors of `G'` that belong to torsors of `G`** on schemes over `B`: they exist, and maps of
torsors over maps of bases extend to them, functorially. -/
structure TorsorTransfer (G G' B : Over (Spec (CommRingCat.of k))) [GrpObj G] [GrpObj G'] where
  /-- The structure of a torsor that belongs to a torsor of the first group. -/
  Along {Y : Over (Spec (CommRingCat.of k))} (y : Y ⟶ B) (E : SchemeTorsor G Y)
    (F : SchemeTorsor G' Y) : Type u
  exists_along {Y : Over (Spec (CommRingCat.of k))} (y : Y ⟶ B) (E : SchemeTorsor G Y) :
    ∃ F, Nonempty (Along y E F)
  /-- The extension of a map of torsors. -/
  map {Y Y' : Over (Spec (CommRingCat.of k))} {y : Y ⟶ B} {y' : Y' ⟶ B} {f : Y' ⟶ Y}
    (h : f ≫ y = y') {E : SchemeTorsor G Y} {F : SchemeTorsor G' Y} (v : Along y E F)
    {E' : SchemeTorsor G Y'} {F' : SchemeTorsor G' Y'} (v' : Along y' E' F') (m : MapOver f E' E) :
    MapOver f F' F
  hom_map_id {Y : Over (Spec (CommRingCat.of k))} {y : Y ⟶ B} {f : Y ⟶ Y} (h : f ≫ y = y)
    {E : SchemeTorsor G Y} {F : SchemeTorsor G' Y} (v : Along y E F) (m : MapOver f E E) :
    m.hom = 𝟙 _ → (map h v v m).hom = 𝟙 _
  hom_map_comp {Y Y' Y'' : Over (Spec (CommRingCat.of k))} {y : Y ⟶ B} {y' : Y' ⟶ B} {y'' : Y'' ⟶ B}
    {f : Y' ⟶ Y} {g : Y'' ⟶ Y'} {l : Y'' ⟶ Y} (hf : f ≫ y = y') (hg : g ≫ y' = y'')
    (hl : l ≫ y = y'') {E : SchemeTorsor G Y} {F : SchemeTorsor G' Y} (v : Along y E F)
    {E' : SchemeTorsor G Y'} {F' : SchemeTorsor G' Y'} (v' : Along y' E' F')
    {E'' : SchemeTorsor G Y''} {F'' : SchemeTorsor G' Y''} (v'' : Along y'' E'' F'')
    (a : MapOver g E'' E') (b : MapOver f E' E) (c : MapOver l E'' E) :
    a.hom ≫ b.hom = c.hom → (map hg v' v'' a).hom ≫ (map hf v v' b).hom = (map hl v v'' c).hom

namespace TorsorTransfer

variable {G G' B : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G']
  (𝓔 : TorsorTransfer G G' B)

/-- Commutative squares of maps of torsors go to commutative squares. -/
theorem hom_map_comp_eq {Y Y₁ Y₂ Z : Over (Spec (CommRingCat.of k))} {y : Y ⟶ B} {y₁ : Y₁ ⟶ B}
    {y₂ : Y₂ ⟶ B} {z : Z ⟶ B} {f₁ : Y₁ ⟶ Y} {f₂ : Y₂ ⟶ Y} {g₁ : Z ⟶ Y₁} {g₂ : Z ⟶ Y₂}
    (hf₁ : f₁ ≫ y = y₁) (hg₁ : g₁ ≫ y₁ = z) (hf₂ : f₂ ≫ y = y₂) (hg₂ : g₂ ≫ y₂ = z)
    {E : SchemeTorsor G Y} {E₁ : SchemeTorsor G Y₁} {E₂ : SchemeTorsor G Y₂} {D : SchemeTorsor G Z}
    {F : SchemeTorsor G' Y} {F₁ : SchemeTorsor G' Y₁} {F₂ : SchemeTorsor G' Y₂}
    {D' : SchemeTorsor G' Z} (v : 𝓔.Along y E F) (v₁ : 𝓔.Along y₁ E₁ F₁) (v₂ : 𝓔.Along y₂ E₂ F₂)
    (d : 𝓔.Along z D D') (a₁ : MapOver g₁ D E₁) (b₁ : MapOver f₁ E₁ E) (a₂ : MapOver g₂ D E₂)
    (b₂ : MapOver f₂ E₂ E) (h : a₁.hom ≫ b₁.hom = a₂.hom ≫ b₂.hom) :
    (𝓔.map hg₁ v₁ d a₁).hom ≫ (𝓔.map hf₁ v v₁ b₁).hom =
      (𝓔.map hg₂ v₂ d a₂).hom ≫ (𝓔.map hf₂ v v₂ b₂).hom :=
  have hl : (g₂ ≫ f₂) ≫ y = z := by rw [Category.assoc, hf₂, hg₂]
  (𝓔.hom_map_comp hf₁ hg₁ hl v v₁ d a₁ b₁ (a₂.comp b₂) h).trans
    (𝓔.hom_map_comp hf₂ hg₂ hl v v₂ d a₂ b₂ (a₂.comp b₂) rfl).symm

/-- Equal maps of torsors have equal extensions. -/
theorem hom_map_congr {Y Y' : Over (Spec (CommRingCat.of k))} {y : Y ⟶ B} {y' : Y' ⟶ B}
    {f g : Y' ⟶ Y} (hf : f ≫ y = y') (hg : g ≫ y = y') {E : SchemeTorsor G Y}
    {F : SchemeTorsor G' Y} (v : 𝓔.Along y E F) {E' : SchemeTorsor G Y'} {F' : SchemeTorsor G' Y'}
    (v' : 𝓔.Along y' E' F') (m : MapOver f E' E) (n : MapOver g E' E) (h : m.hom = n.hom) :
    (𝓔.map hf v v' m).hom = (𝓔.map hg v v' n).hom := by
  have h₁ := 𝓔.hom_map_comp hf (Category.id_comp y') hg v v' v' (MapOver.idMap E' rfl) m n
    ((congrArg (· ≫ m.hom) (MapOver.idMap_hom ..)).trans ((Category.id_comp _).trans h))
  rwa [𝓔.hom_map_id _ v' _ (MapOver.idMap_hom ..), Category.id_comp] at h₁

/-- Composites of three maps of torsors go to composites. -/
theorem hom_map_comp_comp {Y Y₁ Y₂ Y₃ : Over (Spec (CommRingCat.of k))} {y : Y ⟶ B} {y₁ : Y₁ ⟶ B}
    {y₂ : Y₂ ⟶ B} {y₃ : Y₃ ⟶ B} {f : Y₁ ⟶ Y} {f₁ : Y₂ ⟶ Y₁} {f₂ : Y₃ ⟶ Y₂} {l : Y₃ ⟶ Y}
    (hf : f ≫ y = y₁) (hf₁ : f₁ ≫ y₁ = y₂) (hf₂ : f₂ ≫ y₂ = y₃) (hl : l ≫ y = y₃)
    {E : SchemeTorsor G Y} {E₁ : SchemeTorsor G Y₁} {E₂ : SchemeTorsor G Y₂}
    {E₃ : SchemeTorsor G Y₃} {F : SchemeTorsor G' Y} {F₁ : SchemeTorsor G' Y₁}
    {F₂ : SchemeTorsor G' Y₂} {F₃ : SchemeTorsor G' Y₃} (v : 𝓔.Along y E F)
    (v₁ : 𝓔.Along y₁ E₁ F₁) (v₂ : 𝓔.Along y₂ E₂ F₂) (v₃ : 𝓔.Along y₃ E₃ F₃) (a : MapOver f₂ E₃ E₂)
    (b : MapOver f₁ E₂ E₁) (c : MapOver f E₁ E) (d : MapOver l E₃ E)
    (h : (a.hom ≫ b.hom) ≫ c.hom = d.hom) :
    ((𝓔.map hf₂ v₂ v₃ a).hom ≫ (𝓔.map hf₁ v₁ v₂ b).hom) ≫ (𝓔.map hf v v₁ c).hom =
      (𝓔.map hl v v₃ d).hom :=
  have hl' : (f₂ ≫ f₁) ≫ y₁ = y₃ := by rw [Category.assoc, hf₁, hf₂]
  (congrArg (· ≫ (𝓔.map hf v v₁ c).hom)
    (𝓔.hom_map_comp hf₁ hf₂ hl' v₁ v₂ v₃ a b (a.comp b) rfl)).trans
      (𝓔.hom_map_comp hf hl' hl v v₁ v₃ (a.comp b) c d h)

end TorsorTransfer

end MainEquivalence
