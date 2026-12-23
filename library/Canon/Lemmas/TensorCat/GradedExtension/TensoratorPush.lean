/-
Comparisons pushed along a tensorator that is coherent up to a twist.
-/
import Canon.Lemmas.TensorCat.GradedExtension.TensoratorIncl

/-!
# Pushed comparisons

A tensorator that carries bimodule functors into one extension, with their lineators, to bimodule
functors into another carries comparisons to comparisons, and the associativity isomorphisms are
multiplied by the twist.

* `TensorCat.GradedExtension.Tensorator.pushComparisons`: the comparisons.
* `TensorCat.GradedExtension.Tensorator.assocMap_pushComparisons`: their associativity
  isomorphisms.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]

namespace GradedExtension.Tensorator

variable {E E' : GradedExtension C G} {ω : G → G → G → kˣ} (t : Tensorator ω E E')
  {M : G → FinBimodCat k C C}
  {c : ∀ {g h f : G}, g * h = f → FinBimodCat.Composite (M g) (M h) (M f)}
  {a : ∀ g, M g ⟶ E.toBimod} {a' : ∀ g, M g ⟶ E'.toBimod}
  (η : ∀ g, intoTotal (a g) ⋙ t.functor ≅ intoTotal (a' g))

/-- A comparison pushed along a twisted equivalence. -/
def pushIso
    (κ : ∀ {g h f : G} (e : g * h = f), Comparison (c e) (a g) (a h) (a f))
    {g h m : G} (p : g * h = m) (u : (M g).carrier) (v : (M h).carrier) :
    (intoTotal (a' m)).obj (((c p).functor.functor.obj u).obj v) ≅
      (intoTotal (a' g)).obj u ⊗ (intoTotal (a' h)).obj v :=
  ((η m).app _).symm ≪≫ t.functor.mapIso ((κ p).iso u v) ≪≫ (t.tensorIso _ _).symm ≪≫
    MonoidalCategory.tensorIso ((η g).app u) ((η h).app v)

theorem pushIso_hom
    (κ : ∀ {g h f : G} (e : g * h = f), Comparison (c e) (a g) (a h) (a f))
    {g h m : G} (p : g * h = m) (u : (M g).carrier) (v : (M h).carrier) :
    (t.pushIso η κ p u v).hom = (η m).inv.app _ ≫ t.functor.map ((κ p).iso u v).hom ≫
      (t.tensorIso _ _).inv ≫ ((η g).hom.app u ⊗ₘ (η h).hom.app v) :=
  rfl

theorem hom_app_pushIso
    (κ : ∀ {g h f : G} (e : g * h = f), Comparison (c e) (a g) (a h) (a f))
    {g h m : G} (p : g * h = m) (u : (M g).carrier) (v : (M h).carrier) :
    (η m).hom.app _ ≫ (t.pushIso η κ p u v).hom = t.functor.map ((κ p).iso u v).hom ≫
      (t.tensorIso _ _).inv ≫ ((η g).hom.app u ⊗ₘ (η h).hom.app v) := by
  rw [pushIso_hom, Iso.hom_inv_id_app_assoc]

variable (θ : ∀ b, t.functor.obj (E.ι.obj b).obj ≅ (E'.ι.obj b).obj)
  (hl : ∀ g b m, (η g).hom.app (b ⊙ₗ m) ≫ leftLineator (a' g) b m =
    t.functor.map (leftLineator (a g) b m) ≫
      (t.tensorIso _ _).inv ≫ ((θ b).hom ⊗ₘ (η g).hom.app m))
  (hr : ∀ g m b, (η g).hom.app (m ⊙ᵣ b) ≫ rightLineator (a' g) m b =
    t.functor.map (rightLineator (a g) m b) ≫
      (t.tensorIso _ _).inv ≫ ((η g).hom.app m ⊗ₘ (θ b).hom))
  (hmem : ∀ g u, E.grading.component g ((intoTotal (a g)).obj u))
  (hω₁ : ∀ g h, ω 1 g h = 1) (hω₂ : ∀ g h, ω g 1 h = 1) (hω₃ : ∀ g h, ω g h 1 = 1)

/-- The comparisons pushed along a twisted equivalence. -/
def pushComparisons
    (κ : ∀ {g h f : G} (e : g * h = f), Comparison (c e) (a g) (a h) (a f)) :
    ∀ {g h f : G} (e : g * h = f), Comparison (c e) (a' g) (a' h) (a' f) := fun {g h m} p =>
  { iso := t.pushIso η κ p
    naturality_left := fun {u u'} f v => by
      rw [← cancel_epi ((η m).hom.app _), ← Category.assoc]
      erw [← (η m).hom.naturality]
      rw [Category.assoc, hom_app_pushIso, ← Category.assoc ((η m).hom.app _), hom_app_pushIso,
        Functor.comp_map, ← Functor.map_comp_assoc, (κ p).naturality_left, Functor.map_comp_assoc,
        ← tensorHom_id, reassoc_of% t.tensorIso_inv_naturality, Category.assoc, Category.assoc,
        ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        CategoryTheory.Functor.map_id, ← (η g).hom.naturality f, Category.id_comp,
        Category.comp_id]
      rfl
    naturality_right := fun u {v v'} f => by
      rw [← cancel_epi ((η m).hom.app _), ← Category.assoc]
      erw [← (η m).hom.naturality]
      rw [Category.assoc, hom_app_pushIso, ← Category.assoc ((η m).hom.app _), hom_app_pushIso,
        Functor.comp_map, ← Functor.map_comp_assoc, (κ p).naturality_right,
        Functor.map_comp_assoc, ← id_tensorHom, reassoc_of% t.tensorIso_inv_naturality,
        Category.assoc, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, CategoryTheory.Functor.map_id, ← (η h).hom.naturality f,
        Category.id_comp, Category.comp_id]
      rfl
    balancing := fun u β v => by
      have hu := hmem g u
      have hv := hmem h v
      have hβ := (E.ι.obj β).property
      rw [← cancel_epi ((η m).hom.app _), ← Category.assoc]
      erw [← (η m).hom.naturality]
      rw [Category.assoc, reassoc_of% t.hom_app_pushIso η κ p u,
        reassoc_of% t.hom_app_pushIso η κ p (u ⊙ᵣ β), ← id_tensorHom, tensorHom_comp_tensorHom,
        Category.comp_id, hl, tensorIso_inv_comp_whiskerLeft, ← tensorHom_id,
        tensorHom_comp_tensorHom_assoc, hr, Category.comp_id,
        reassoc_of% t.tensorIso_inv_comp_whiskerRight, Functor.comp_map,
        ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      simp only [Category.assoc]
      rw [(κ p).balancing, Functor.map_comp_assoc, Functor.map_comp_assoc,
        t.map_associator_tensorHom hu hβ hv (hω₂ g h)]
      simp only [Functor.map_comp, Category.assoc]
    left := fun d u v => by
      have hu := hmem g u
      have hv := hmem h v
      have hd := (E.ι.obj d).property
      rw [← cancel_epi ((η m).hom.app _), ← Category.assoc]
      erw [← (η m).hom.naturality]
      rw [Category.assoc]
      erw [reassoc_of% hl (g := m)]
      simp only [Functor.flip_obj_obj]
      rw [ reassoc_of% t.hom_app_pushIso η κ p (d ⊙ₗ u),
        ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hom_app_pushIso,
        tensorIso_inv_comp_whiskerLeft, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, hl,
        Category.comp_id, reassoc_of% t.tensorIso_inv_comp_whiskerRight, Functor.comp_map,
        ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      simp only [Category.assoc]
      erw [(κ p).left]
      rw [ Functor.map_comp_assoc, Functor.map_comp_assoc,
        t.map_associator_tensorHom hd hu hv (hω₁ g h)]
      simp only [Functor.map_comp, Category.assoc]
    right := fun u v d => by
      have hu := hmem g u
      have hv := hmem h v
      have hd := (E.ι.obj d).property
      rw [← cancel_epi ((η m).hom.app _), ← Category.assoc]
      erw [← (η m).hom.naturality]
      rw [Category.assoc]
      erw [reassoc_of% hr (g := m)]
      rw [ reassoc_of% t.hom_app_pushIso η κ p u,
        ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, hom_app_pushIso,
        tensorIso_inv_comp_whiskerRight, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, hr,
        Category.comp_id, reassoc_of% t.tensorIso_inv_comp_whiskerLeft, Functor.comp_map,
        ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      simp only [Category.assoc]
      rw [(κ p).right, Functor.map_comp_assoc, Functor.map_comp_assoc,
        t.map_associator_inv_tensorHom hu hv hd (hω₃ g h)]
      simp only [Functor.map_comp, Category.assoc] }

theorem assocMap_pushComparisons
    (κ : ∀ {g h f : G} (e : g * h = f), Comparison (c e) (a g) (a h) (a f))
    {g h l gh gl m : G} (p : g * h = gh) (q : h * l = gl)
    (p' : gh * l = m) (q' : g * gl = m)
    (u : (M g).carrier) (v : (M h).carrier) (x : (M l).carrier)
    [(intoTotal (a m)).Full] [(intoTotal (a m)).Faithful]
    [(intoTotal (a' m)).Full] [(intoTotal (a' m)).Faithful] :
    (Comparison.assocMap (t.pushComparisons η θ hl hr hmem hω₁ hω₂ hω₃ κ p)
        (t.pushComparisons η θ hl hr hmem hω₁ hω₂ hω₃ κ p')
        (t.pushComparisons η θ hl hr hmem hω₁ hω₂ hω₃ κ q)
        (t.pushComparisons η θ hl hr hmem hω₁ hω₂ hω₃ κ q') u v x).hom =
      (ω g h l : k) • (Comparison.assocMap (κ p) (κ p') (κ q) (κ q') u v x).hom := by
  obtain ⟨_, _, -⟩ := t.isRightExactLinear
  obtain ⟨_, hΦ, -⟩ := (a m).isRightExactLinear
  obtain ⟨_, hΦ', -⟩ := (a' m).isRightExactLinear
  have hx := hmem g u
  have hy := hmem h v
  have hz := hmem l x
  apply (intoTotal (a' m)).map_injective
  rw [← cancel_mono (((t.pushComparisons η θ hl hr hmem hω₁ hω₂ hω₃ κ q').iso u _).hom ≫
      (intoTotal (a' g)).obj u ◁
        ((t.pushComparisons η θ hl hr hmem hω₁ hω₂ hω₃ κ q).iso v x).hom),
    Comparison.map_assocMap]
  rw [show (intoTotal (a' m)).map ((ω g h l : k) •
      (Comparison.assocMap (κ p) (κ p') (κ q) (κ q') u v x).hom) =
    (ω g h l : k) • (intoTotal (a' m)).map _ from hΦ'.map_smul _ _]
  rw [← cancel_epi ((η m).hom.app _), Linear.smul_comp, Linear.comp_smul, ← Category.assoc
    ((η m).hom.app _) ((intoTotal (a' m)).map _)]
  erw [← (η m).hom.naturality, reassoc_of% t.hom_app_pushIso η κ p']
  rw [Category.assoc]
  erw [reassoc_of% t.hom_app_pushIso η κ q']
  rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]
  erw [hom_app_pushIso, hom_app_pushIso]
  rw [tensorIso_inv_comp_whiskerLeft, reassoc_of% t.tensorIso_inv_comp_whiskerRight,
    Functor.comp_map, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, Category.assoc]
  erw [Comparison.map_assocMap]
  rw [← whiskerLeft_comp_tensorHom, ← whiskerRight_comp_tensorHom, Category.assoc,
    associator_naturality, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← reassoc_of% t.tensorIso_assoc_inv hx hy hz]
  simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc, Functor.map_comp]

end GradedExtension.Tensorator

end TensorCat

end
