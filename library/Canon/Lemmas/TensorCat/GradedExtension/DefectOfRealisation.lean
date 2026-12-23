/-
A realised lift has pentagon defect zero.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Comparison
import Canon.Lemmas.TensorCat.InducedPostcomp
import Canon.TensorCat.GradedExtension.PentagonDefect

/-!
# The pentagon defect of a realised lift

If an extension realises `T`, the tensorators of `T` transport the products of the presentation to
composites that map onto the tensor product of the extension, so the associativity isomorphisms
pulled back from the extension satisfy the pentagon.

* `TensorCat.GradedExtension.Realisation.isPentagonDefect_zero`: the defect is zero.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v₁ u₁

namespace GradedExtension.Realisation

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
variable {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}
  {E : GradedExtension C G}

/-- The tensorator of a lift, with target named by an equal degree. -/
abbrev tensoratorTo (T : MonoidalFunctor (Discrete G) P) {g h m : G} (p : g * h = m) :
    T.obj ⟨g⟩ ⊗ T.obj ⟨h⟩ ⟶ T.obj ⟨m⟩ :=
  (Functor.Monoidal.μIso T.toFunctor ⟨g⟩ ⟨h⟩).hom ≫ eqToHom (congrArg (fun j => T.obj ⟨j⟩) p)

variable (S T) in
/-- The product of two values of a lift, presented on the value at the product. -/
def liftComposite {g h m : G} (p : g * h = m) :
    FinBimodCat.Composite ((brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩)))
      ((brauerPicardClass k C).toBimod (S.obj (T.obj ⟨h⟩)))
      ((brauerPicardClass k C).toBimod (S.obj (T.obj ⟨m⟩))) :=
  (S.tensor (T.obj ⟨g⟩) (T.obj ⟨h⟩)).postcomp (S.map (tensoratorTo T p)) (S.map_isEquiv _).2

/-- The tensorator carries the product to `liftComposite`. -/
theorem isInduced_liftComposite {g h m : G} (p : g * h = m) :
    (S.tensor (T.obj ⟨g⟩) (T.obj ⟨h⟩)).IsInduced (liftComposite S T p) (𝟙 _) (𝟙 _)
      (S.map (tensoratorTo T p)) :=
  FinBimodCat.Composite.isInduced_postcomp _ _ _

theorem nonempty_comparison_of_eq (R : E.Realisation S T) (g h : G)
    (f : T.obj ⟨g⟩ ⊗ T.obj ⟨h⟩ ⟶ T.obj ⟨g * h⟩)
    (hf : f = (Functor.Monoidal.μIso T.toFunctor ⟨g⟩ ⟨h⟩).hom) :
    Nonempty (Comparison ((S.tensor (T.obj ⟨g⟩) (T.obj ⟨h⟩)).postcomp (S.map f)
      (S.map_isEquiv _).2) (R.comp g) (R.comp h) (R.comp (g * h))) := by
  subst hf
  obtain ⟨e, hn, hb, hl, hr⟩ := R.exists_tensor g h
  exact ⟨{
    iso := e
    naturality_left := fun {u u'} f v => by
      have h := hn f (𝟙 v)
      simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
      exact h.trans (congrArg _ (MonoidalCategory.tensorHom_id (C := E.total.carrier) _ _))
    naturality_right := fun u {v v'} f => by
      have h := hn (𝟙 u) f
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
      exact h.trans (congrArg _ (MonoidalCategory.id_tensorHom (C := E.total.carrier) _ _))
    balancing := hb
    left := fun d u v => by
      refine Eq.trans ?_ (hl d u v)
      refine (congrArg (· ≫ _) ((R.comp (g * h)).toFunctor.map_comp _ _)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
    right := fun u v d => by
      refine Eq.trans ?_ (hr u v d)
      refine (congrArg (· ≫ _) ((R.comp (g * h)).toFunctor.map_comp _ _)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm) }⟩

theorem nonempty_comparison (R : E.Realisation S T) {g h m : G} (p : g * h = m) :
    Nonempty (Comparison (liftComposite S T p) (R.comp g) (R.comp h) (R.comp m)) := by
  subst p
  exact R.nonempty_comparison_of_eq g h _ (by simp)

/-- The pentagon defect of a lift realised by an extension is zero. -/
theorem isPentagonDefect_zero (R : E.Realisation S T) : S.IsPentagonDefect T 0 := by
  have : ∀ g, (intoTotal (R.comp g)).Full := R.comp_full
  have : ∀ g, (intoTotal (R.comp g)).Faithful := R.comp_faithful
  let κ {g h m : G} (p : g * h = m) :
      Comparison (liftComposite S T p) (R.comp g) (R.comp h) (R.comp m) :=
    (R.nonempty_comparison p).some
  refine ⟨fun p => liftComposite S T p,
    fun p q p' q' => Comparison.assocIso (κ p) (κ p') (κ q) (κ q'), 0, map_zero _,
    fun p => isInduced_liftComposite p, fun p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s => ?_⟩
  simp only [map_zero]
  exact (Comparison.assocIso_pentagon (κ p₁) (κ p₂) (κ p₃) (κ p₄) (κ p₅) (κ p₆) (κ p₇) (κ p₈)
    (κ p₉) (κ p₁₀) u v r s).trans (one_smul k _).symm

end GradedExtension.Realisation

end TensorCat

end
