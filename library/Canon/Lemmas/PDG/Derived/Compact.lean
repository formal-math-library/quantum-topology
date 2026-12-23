import Canon.Algebra.PDG.GrothendieckGroup
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Closure properties of compactness

Compactness in the sense of `PDG.IsCompact` passes to isomorphic objects
(`PDG.IsCompact.of_iso`) and along equivalences (`PDG.IsCompact.map`). In a preadditive category
with coproducts it passes to `Y` from `X` and `Z` when `Y ⟶ Z` is a weak cokernel of `X ⟶ Y`
(`PDG.IsCompact.of_weakCokernel`); this is closure under extensions in triangles, and needs no
long exact sequence.
-/

noncomputable section

open CategoryTheory Limits

namespace PDG

universe u w w' v v'

variable {C : Type v} [Category.{w} C]

/-- An object isomorphic to a compact one is compact. -/
theorem IsCompact.of_iso {X Y : C} (h : IsCompact.{u} X) (e : X ≅ Y) : IsCompact.{u} Y := by
  intro ι Z c hc f
  obtain ⟨s, c', hc', g, hg⟩ := h ι Z c hc (e.hom ≫ f)
  exact ⟨s, c', hc', e.inv ≫ g, by rw [Category.assoc, hg, Iso.inv_hom_id_assoc]⟩

/-- Factoring through finitely many summands is factoring through the inclusion of their
coproduct. -/
theorem isCompact_iff_exists_sigma [HasCoproducts.{u} C] (X : C) :
    IsCompact.{u} X ↔ ∀ (ι : Type u) (Y : ι → C) (f : X ⟶ ∐ Y),
      ∃ (s : Finset ι) (g : X ⟶ ∐ fun i : s => Y i),
        g ≫ Limits.Sigma.desc (fun i : s => Sigma.ι Y i) = f := by
  constructor
  · intro h ι Y f
    obtain ⟨s, c', hc', g, hg⟩ := h ι Y _ (colimit.isColimit (Discrete.functor Y)) f
    refine ⟨s, g ≫ Cofan.IsColimit.desc hc' (fun i => Sigma.ι (fun i : s => Y i) i), ?_⟩
    rw [Category.assoc, ← hg]
    congr 1
    refine Cofan.IsColimit.hom_ext hc' _ _ fun i => ?_
    rw [Cofan.IsColimit.fac, ← Category.assoc, Cofan.IsColimit.fac, Sigma.ι_desc]
    rfl
  · intro h ι Y c hc f
    obtain ⟨s, g, hg⟩ := h ι Y (f ≫ Cofan.IsColimit.desc hc (fun i => Sigma.ι Y i))
    refine ⟨s, _, colimit.isColimit (Discrete.functor fun i : s => Y i), g, ?_⟩
    have := congrArg (· ≫ Sigma.desc fun i => c.inj i) hg
    have e : Cofan.IsColimit.desc hc (fun i => Sigma.ι Y i) ≫ Sigma.desc (fun i => c.inj i) =
        𝟙 _ := Cofan.IsColimit.hom_ext hc _ _ fun i => by
      rw [← Category.assoc, Cofan.IsColimit.fac, Sigma.ι_desc, Category.comp_id]
    simp only [Category.assoc, e, Category.comp_id] at this
    refine Eq.trans (congrArg (g ≫ ·) ?_) this
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [← Category.assoc, Sigma.ι_desc, Sigma.ι_desc]
    exact Cofan.IsColimit.fac _ _ i

/-- An equivalence preserves compactness. -/
theorem IsCompact.map {D : Type v'} [Category.{w'} D] [HasCoproducts.{u} C] [HasCoproducts.{u} D]
    {X : C} (h : IsCompact.{u} X) (e : C ≌ D) : IsCompact.{u} (e.functor.obj X) := by
  rw [isCompact_iff_exists_sigma] at h ⊢
  intro ι Y f
  obtain ⟨s, g, hg⟩ := h ι (fun i => e.inverse.obj (Y i))
    (e.unit.app X ≫ e.inverse.map f ≫ inv (sigmaComparison e.inverse Y))
  refine ⟨s, e.functor.map (g ≫ Limits.Sigma.desc fun i : s =>
    e.inverse.map (Sigma.ι (fun i : s => Y i) i)) ≫ e.counit.app _, ?_⟩
  have hd : (Limits.Sigma.desc fun i : s => e.inverse.map (Sigma.ι (fun i : s => Y i) i)) ≫
      e.inverse.map (Limits.Sigma.desc fun i : s => Sigma.ι Y i) =
      Limits.Sigma.desc (fun i : s => Sigma.ι (fun i => e.inverse.obj (Y i)) i) ≫
        sigmaComparison e.inverse Y :=
    Sigma.hom_ext _ _ fun i => by simp [← Functor.map_comp]
  change (e.functor.map _ ≫ e.counit.app _) ≫ _ = f
  have hn := e.counit.naturality (Limits.Sigma.desc fun i : s => Sigma.ι Y i)
  simp only [Functor.comp_map, Functor.id_map] at hn
  rw [Category.assoc, ← hn, ← e.functor.map_comp_assoc, Category.assoc, hd,
    reassoc_of% hg, IsIso.inv_hom_id, Category.comp_id]
  simp

section Preadditive

variable [Preadditive C] [HasCoproducts.{u} C]

/-- If `f` vanishes after composing with the projection away from finitely many summands, it
factors through their coproduct. -/
theorem exists_factor_of_comp_proj_eq_zero {ι : Type u} [DecidableEq ι] (Y : ι → C) {W : C}
    (s : Finset ι) (f : W ⟶ ∐ Y)
    (hf : f ≫ Sigma.desc (fun i => if i ∈ s then 0 else Sigma.ι Y i) = 0) :
    ∃ g : W ⟶ ∐ fun i : s => Y i, g ≫ Sigma.desc (fun i : s => Sigma.ι Y i) = f := by
  refine ⟨f ≫ Sigma.desc fun i => if h : i ∈ s then Sigma.ι (fun i : s => Y i) ⟨i, h⟩ else 0, ?_⟩
  have h : (Sigma.desc fun i => if h : i ∈ s then Sigma.ι (fun i : s => Y i) ⟨i, h⟩ else 0) ≫
      Sigma.desc (fun i : s => Sigma.ι Y i) +
        Sigma.desc (fun i => if i ∈ s then 0 else Sigma.ι Y i) = 𝟙 _ :=
    Sigma.hom_ext _ _ fun i => by by_cases h : i ∈ s <;> simp [h]
  conv_rhs => rw [← Category.comp_id f, ← h, Preadditive.comp_add, hf, add_zero]
  rw [Category.assoc]

/-- If `v` is a weak cokernel of `u` and the source of `u` and the target of `v` are compact, so
is the middle. -/
theorem IsCompact.of_weakCokernel {X Y Z : C} (hX : IsCompact.{u} X) (hZ : IsCompact.{u} Z)
    (u : X ⟶ Y) (v : Y ⟶ Z)
    (h : ∀ {W : C} (f : Y ⟶ W), u ≫ f = 0 → ∃ g : Z ⟶ W, v ≫ g = f) : IsCompact.{u} Y := by
  classical
  rw [isCompact_iff_exists_sigma] at hX hZ ⊢
  intro ι T f
  obtain ⟨s, a, ha⟩ := hX ι T (u ≫ f)
  let e : ∐ T ⟶ ∐ T := Sigma.desc fun i => if i ∈ s then 0 else Sigma.ι T i
  have hae : Sigma.desc (fun i : s => Sigma.ι T i) ≫ e = 0 :=
    Sigma.hom_ext _ _ fun i => by simp [e, i.2]
  obtain ⟨b, hb⟩ := h (f ≫ e) (by rw [← Category.assoc, ← ha, Category.assoc, hae, comp_zero])
  obtain ⟨t, c, hc⟩ := hZ ι T b
  have he : e ≫ Sigma.desc (fun i => if i ∈ s ∪ t then 0 else Sigma.ι T i) =
      Sigma.desc (fun i => if i ∈ s ∪ t then 0 else Sigma.ι T i) :=
    Sigma.hom_ext _ _ fun i => by by_cases h : i ∈ s <;> simp [e, h]
  have ht : Sigma.desc (fun i : t => Sigma.ι T i) ≫
      Sigma.desc (fun i => if i ∈ s ∪ t then 0 else Sigma.ι T i) = 0 :=
    Sigma.hom_ext _ _ fun i => by simp [i.2]
  refine ⟨s ∪ t, exists_factor_of_comp_proj_eq_zero T (s ∪ t) f ?_⟩
  rw [← he, ← Category.assoc, ← hb, Category.assoc, ← hc, Category.assoc, ht, comp_zero,
    comp_zero]

end Preadditive

end PDG
