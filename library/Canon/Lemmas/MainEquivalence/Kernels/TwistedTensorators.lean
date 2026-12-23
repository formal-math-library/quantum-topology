import Canon.Lemmas.MainEquivalence.HighestParts.DescendedProducts
import Canon.Lemmas.MainEquivalence.Kernels.PointValuesExistence
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Products changed by an automorphism and a scalar

An automorphism of a monoidal functor changes its products.  Given maps on products may be the
changed ones up to an endomorphism of the unit.  This is kept by isomorphisms of objects and of
functors.

## Main definition

* `CategoryTheory.Functor.IsTwisted`

## Main results

* `CategoryTheory.Functor.IsTwisted.of_iso`: isomorphic objects.
* `CategoryTheory.Functor.IsTwisted.of_natIso`: isomorphic functors.
* `CategoryTheory.Functor.exists_coreMonoidal_of_comp`: products descend.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

/-- The identity of the unit acts by identities. -/
theorem unitScale_id {𝒜 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] (X : 𝒜) :
    unitScale (𝟙 (𝟙_ 𝒜)) X = 𝟙 X := by
  simp [unitScale]

namespace Functor

variable {C 𝒜 : Type*} [Category* C] [Category* 𝒜] [MonoidalCategory C] [MonoidalCategory 𝒜]
  {G : C ⥤ 𝒜} [G.Monoidal]

/-- **The map `t` on a product is the ordinary one**, changed by the automorphism `a` of the functor
and the endomorphism `r` of the unit. -/
def IsTwisted (a : G ≅ G) (r : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜) {V W : C}
    (t : G.obj V ⊗ G.obj W ⟶ G.obj (V ⊗ W)) : Prop :=
  (a.hom.app V ⊗ₘ a.hom.app W) ≫ t =
    μ G V W ≫ unitScale r (G.obj (V ⊗ W)) ≫ a.hom.app (V ⊗ W)

namespace IsTwisted

variable {a : G ≅ G} {r : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜}

/-- Isomorphic objects. -/
theorem of_iso {V V' W : C} {t : G.obj V ⊗ G.obj W ⟶ G.obj (V ⊗ W)}
    {t' : G.obj V' ⊗ G.obj W ⟶ G.obj (V' ⊗ W)} (f : V ≅ V')
    (ht : G.map f.hom ▷ G.obj W ≫ t' = t ≫ G.map (f.hom ▷ W)) (h : IsTwisted a r t') :
    IsTwisted a r t := by
  have h₂ := a.hom.naturality f.hom
  have h₃ := a.hom.naturality (f.hom ▷ W)
  have h₄ := unitScale_naturality r (G.map (f.hom ▷ W))
  have h₅ : G.map f.hom ▷ G.obj W ≫ μ G V' W = μ G V W ≫ G.map (f.hom ▷ W) := by simp
  unfold IsTwisted at h ⊢
  rw [← cancel_mono (G.map (f.hom ▷ W)), Category.assoc, Category.assoc, Category.assoc, ← ht,
    ← h₃, reassoc_of% h₄, ← reassoc_of% h₅, ← h, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, h₂, Category.id_comp, Category.comp_id]

/-- **Isomorphic functors.** -/
theorem of_natIso {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] {F : 𝒱 ⥤ C} [F.Monoidal]
    {N : 𝒱 ⥤ 𝒜} [N.Monoidal] (e : F ⋙ G ≅ N) [NatTrans.IsMonoidal e.hom] {V W : 𝒱}
    {t : G.obj (F.obj V) ⊗ G.obj (F.obj W) ⟶ G.obj (F.obj V ⊗ F.obj W)}
    {t' : N.obj V ⊗ N.obj W ⟶ N.obj (V ⊗ W)}
    (ht : t ≫ G.map (μ F V W) ≫ e.hom.app (V ⊗ W) = (e.hom.app V ⊗ₘ e.hom.app W) ≫ t')
    (h : IsTwisted a r t) : IsTwisted (e.symm ≪≫ isoWhiskerLeft F a ≪≫ e) r t' := by
  have h₁ : μ G (F.obj V) (F.obj W) ≫ G.map (μ F V W) ≫ e.hom.app (V ⊗ W) =
      (e.hom.app V ⊗ₘ e.hom.app W) ≫ μ N V W := by
    have h := NatTrans.IsMonoidal.tensor (τ := e.hom) V W
    rw [Functor.LaxMonoidal.comp_μ, Category.assoc] at h
    exact h
  have h₂ := a.hom.naturality (μ F V W)
  unfold IsTwisted at h ⊢
  rw [← cancel_epi (e.hom.app V ⊗ₘ e.hom.app W), ← reassoc_of% h₁]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, isoWhiskerLeft_hom, whiskerLeft_app,
    tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app_assoc]
  have h₃ := unitScale_naturality r (G.map (μ F V W))
  have h₄ := unitScale_naturality r (e.hom.app (V ⊗ W))
  rw [← tensorHom_comp_tensorHom_assoc, ← ht, reassoc_of% h, ← reassoc_of% h₄,
    Iso.hom_inv_id_app_assoc, ← reassoc_of% h₃]
  exact congrArg (_ ≫ _ ≫ ·) ((reassoc_of% h₂) _).symm

end IsTwisted

/-- **Products descend** along full and essentially surjective monoidal functors. -/
theorem exists_coreMonoidal_of_comp {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] (F : 𝒱 ⥤ C)
    [F.Monoidal] [F.Full] [F.EssSurj] (G : C ⥤ 𝒜) {N : 𝒱 ⥤ 𝒜} (t : N.CoreMonoidal)
    (e : F ⋙ G ≅ N) : ∃ s : G.CoreMonoidal, ∀ V W,
      (s.μIso (F.obj V) (F.obj W)).hom ≫ G.map (μ F V W) ≫ e.hom.app (V ⊗ W) =
        (e.hom.app V ⊗ₘ e.hom.app W) ≫ (t.μIso V W).hom := by
  let _ := t.toMonoidal
  obtain ⟨_, h⟩ := F.exists_monoidal_of_comp G N e
  refine ⟨.ofLaxMonoidal G, fun V W => ?_⟩
  have h₁ := h.tensor V W
  rw [Functor.LaxMonoidal.comp_μ, Category.assoc] at h₁
  exact h₁

/-- **Automorphisms and products descend**: `t` are products of the values of `E ⋙ R ⋙ U` that come
from `𝒲`, and `R` is `I` on the essential image of `F`. -/
theorem exists_coreMonoidal_forall_isTwisted {𝒱 𝒲 D : Type*} [Category* 𝒱] [Category* 𝒲]
    [Category* D] [MonoidalCategory 𝒱] [MonoidalCategory 𝒲] [MonoidalCategory D] {E : 𝒱 ⥤ 𝒲}
    {R : 𝒲 ⥤ D} {U : D ⥤ 𝒜} [E.Monoidal] [R.Monoidal] [U.Monoidal]
    {t : ∀ p q, ((E ⋙ R) ⋙ U).obj p ⊗ ((E ⋙ R) ⋙ U).obj q ≅ ((E ⋙ R) ⋙ U).obj (p ⊗ q)}
    {t' : (R ⋙ U).CoreMonoidal}
    (ht : ∀ p q, (t'.μIso (E.obj p) (E.obj q)).hom ≫ (R ⋙ U).map (μ E p q) = (t p q).hom)
    {F : 𝒲 ⥤ C} [F.Monoidal] [F.Full] [F.EssSurj] {I : C ⥤ D} [I.Monoidal] (e : F ⋙ I ≅ R)
    [NatTrans.IsMonoidal e.hom] : ∃ s : (I ⋙ U).CoreMonoidal, ∀ a : I ⋙ U ≅ I ⋙ U,
      ∃ a' : (E ⋙ R) ⋙ U ≅ (E ⋙ R) ⋙ U, ∀ {r : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜} {p q : 𝒱},
        IsTwisted a r (s.μIso (F.obj (E.obj p)) (F.obj (E.obj q))).hom →
          IsTwisted a' r (t p q).hom := by
  obtain ⟨s, hs⟩ := F.exists_coreMonoidal_of_comp (I ⋙ U) t' (isoWhiskerRight e U)
  let e' : (E ⋙ F) ⋙ I ⋙ U ≅ (E ⋙ R) ⋙ U := (associator (E ⋙ F) I U).symm ≪≫
    isoWhiskerRight (associator E F I ≪≫ isoWhiskerLeft E e) U
  have : NatTrans.IsMonoidal e'.hom := inferInstanceAs (NatTrans.IsMonoidal
    ((associator (E ⋙ F) I U).inv ≫ whiskerRight ((associator E F I).hom ≫ whiskerLeft E e.hom) U))
  refine ⟨s, fun a => ⟨_, fun {r p q} h => IsTwisted.of_natIso (F := E ⋙ F) e' ?_ h⟩⟩
  have h₁ := (isoWhiskerRight e U).hom.naturality (μ E p q)
  have h₂ (p : 𝒱) : e'.hom.app p = (isoWhiskerRight e U).hom.app (E.obj p) := by simp [e']
  rw [LaxMonoidal.comp_μ, ← ht, h₂, h₂, h₂, ← reassoc_of% hs, ← h₁, Functor.map_comp,
    Category.assoc]
  rfl

end Functor

end CategoryTheory
