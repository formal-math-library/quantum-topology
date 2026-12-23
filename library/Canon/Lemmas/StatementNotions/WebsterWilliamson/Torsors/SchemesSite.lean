import Canon.Lemmas.CategoryTheory.FiberedCategory.TotalCategory
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# The lisse-étale site of a stack

Let `p` be a category fibred in groupoids over the schemes over `B`, for example a stack. The
schemes with a smooth morphism to the stack form its lisse-étale site, where the coverings are those
by étale morphisms.

## Main definitions

* `WebsterWilliamson.SmoothOver p`: the schemes with a smooth morphism to the stack.
* `WebsterWilliamson.SmoothOver.topology p`: the étale topology.

## Main results

* `WebsterWilliamson.isSchematicAt_of_hom`: what is smooth over a smooth scheme is smooth over the
  stack.
-/

open AlgebraicGeometry CategoryTheory Limits
open Functor Functor.IsFiberedInGroupoids

universe w v u

namespace WebsterWilliamson

/-- In a category fibred in groupoids two morphisms to one object have a fibre product, which lies
over the fibre product in the base. -/
theorem exists_isPullback_map {𝒮 𝒳 : Type*} [Category* 𝒮] [HasPullbacks 𝒮] [Category* 𝒳]
    (p : 𝒳 ⥤ 𝒮) [p.IsFiberedInGroupoids] {x y z : 𝒳} (f : x ⟶ z) (g : y ⟶ z) :
    ∃ (c : 𝒳) (a : c ⟶ x) (b : c ⟶ y), a ≫ f = b ≫ g ∧
      IsPullback (p.map a) (p.map b) (p.map f) (p.map g) := by
  obtain ⟨c, a, h, ha⟩ := exists_restrict p x (pullback.fst (p.map f) (p.map g))
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := existsUnique_lift (p := p) g (a ≫ f)
    (eqToHom h ≫ pullback.snd (p.map f) (p.map g))
    (by rw [Category.assoc, ← pullback.condition, p.map_comp, ha, Category.assoc])
  exact ⟨c, a, b, hb'.symm, (IsPullback.of_hasPullback _ _).of_iso (eqToIso h.symm) (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (by simp [ha]) (by simp [hb]) (by simp) (by simp)⟩

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{v} 𝒳] (p : 𝒳 ⥤ Over B)

/-- The schemes with a smooth morphism to a stack, which is given by a category fibred in groupoids.
With the étale topology this is the lisse-étale site of the stack. One may also take the algebraic
spaces with such a morphism: they have étale coverings by schemes, so the sheaves are the same. -/
abbrev SmoothOver : Type _ := ObjectProperty.FullSubcategory (p.IsSchematicAt @Smooth)

/-- A morphism between schemes over a stack is étale, if the morphism of schemes is. -/
def SmoothOver.IsEtale {p : 𝒳 ⥤ Over B} {x y : SmoothOver p} (f : x ⟶ y) : Prop :=
  Etale (p.map f.hom).left

theorem SmoothOver.IsEtale.comp {p : 𝒳 ⥤ Over B} {x y z : SmoothOver p} {f : x ⟶ y} {g : y ⟶ z}
    (hf : IsEtale f) (hg : IsEtale g) : IsEtale (f ≫ g) := by
  have : Etale (p.map f.hom).left := hf
  have : Etale (p.map g.hom).left := hg
  have h : Etale ((p.map f.hom).left ≫ (p.map g.hom).left) := inferInstance
  rwa [← Over.comp_left, ← p.map_comp] at h

variable [p.IsFiberedInGroupoids]

variable {p} in
/-- Let `P` be a property of morphisms of schemes, for example smoothness. If the morphism from a
scheme to a stack has the property, then so does its composite with a morphism of schemes that has
the property. -/
theorem isSchematicAt_of_hom {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] {x y : 𝒳} (hx : p.IsSchematicAt P x) (f : y ⟶ x)
    (hf : P (p.map f).left) : p.IsSchematicAt P y := fun t ↦ by
  obtain ⟨c, φ, ψ, hc, hψ⟩ := hx t
  rw [BinaryFan.nonempty_isLimit_iff] at hc
  obtain ⟨c', e, a, ha, H⟩ := exists_isPullback_map p φ f
  refine ⟨c', a, e ≫ ψ, BinaryFan.nonempty_isLimit_iff.2 fun z u v ↦ ?_, ?_⟩
  · obtain ⟨m, ⟨hm₁, hm₂⟩, hm⟩ := hc z (u ≫ f) v
    obtain ⟨n, ⟨hn₁, hn₂⟩, -⟩ := existsUnique_lift (p := p) e m
      (H.lift (p.map m) (p.map u) (by rw [← p.map_comp, hm₁, p.map_comp])) (H.lift_fst _ _ _)
    refine ⟨n, ⟨hom_ext (p := p) f ?_ ?_, ?_⟩, fun n' ⟨h₁, h₂⟩ ↦ ?_⟩
    · rw [p.map_comp, hn₁, H.lift_snd]
    · rw [Category.assoc, ← ha, reassoc_of% hn₂, hm₁]
    · rw [reassoc_of% hn₂, hm₂]
    · have h₃ : n' ≫ e = m := hm _ ⟨by rw [Category.assoc, ha, reassoc_of% h₁],
        by rw [Category.assoc, h₂]⟩
      refine hom_ext (p := p) e (H.hom_ext ?_ ?_) (h₃.trans hn₂.symm)
      · rw [← p.map_comp, h₃, hn₁, H.lift_fst]
      · rw [← p.map_comp, h₁, hn₁, H.lift_snd]
  · rw [p.map_comp]
    exact P.comp_mem _ _ (P.of_isPullback (H.map (Over.forget B)).flip hf) hψ

/-- The étale topology on the schemes with a smooth morphism to a stack: a sieve covers a scheme, if
every point of the scheme lies in the image of an étale morphism of the sieve. -/
def SmoothOver.topology : GrothendieckTopology (SmoothOver p) where
  sieves y := {R | ∀ P : (p.obj y.obj).left, ∃ (x : SmoothOver p) (f : x ⟶ y), R f ∧ IsEtale f ∧
    P ∈ Set.range (p.map f.hom).left}
  top_mem' y P := by
    have h : (p.map (𝟙 y : y ⟶ y).hom).left = 𝟙 _ := congr(($(p.map_id y.obj)).left)
    refine ⟨y, 𝟙 y, trivial, ?_, P, congr($h P)⟩
    rw [IsEtale, h]
    infer_instance
  pullback_stable' y x R f hR P := by
    obtain ⟨z, g, hg, hg', Q, hQ⟩ := hR ((p.map f.hom).left P)
    obtain ⟨c, a, b, h, H⟩ := exists_isPullback_map p f.hom g.hom
    have H' := H.map (Over.forget B)
    obtain ⟨W, hW, -⟩ := Scheme.exists_preimage_of_isPullback H' P Q hQ.symm
    have ha : Etale (p.map a).left := MorphismProperty.of_isPullback H'.flip hg'
    let c' : SmoothOver p := ⟨c, isSchematicAt_of_hom x.property a inferInstance⟩
    have h' : (⟨a⟩ : c' ⟶ x) ≫ f = (⟨b⟩ : c' ⟶ z) ≫ g := ObjectProperty.hom_ext _ h
    refine ⟨c', ⟨a⟩, ?_, ha, W, hW⟩
    rw [Sieve.pullback_apply, h']
    exact R.downward_closed hg _
  transitive' y R hR R' hR' P := by
    obtain ⟨x, f, hf, hf', Q, rfl⟩ := hR P
    obtain ⟨z, g, hg, hg', W, rfl⟩ := hR' hf Q
    exact ⟨z, g ≫ f, hg, hg'.comp hf', W, by simp⟩

end WebsterWilliamson
