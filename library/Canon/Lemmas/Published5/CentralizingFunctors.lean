/-
Functors to a Drinfeld centre with centralizing images, one of them braided for the reversed
braiding, differ by a braided functor.
-/
import Canon.Lemmas.TensorCat.TCSep.RegularActCenterIso
import Canon.TensorCat.Centralizer

/-!
# Comparison of two centralizing functors to a centre

Let `L : Z ⥤ Z(E)` be braided and let `R : Z' ⥤ Z(E)` be braided for the reversed braiding of `Z'`,
with images that centralize each other. If `R` is faithful over `E` and `α : Z ⥤ Z'` is a monoidal
functor with `α ⋙ R ≅ L` monoidally over `E`, then `α` is braided
(`Published5.braided_of_centralize`). If `R` is an equivalence over `E`, then `L` over `E` followed
by its inverse is such an `α` (`Published5.braided_comp_inverse`).
-/

namespace Published5

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal

open TensorCat.DrinfeldCenter (forget halfBraiding halfBraiding_naturality
  halfBraiding_naturality_assoc)

universe v v' v'' u u' u''

variable {Z : Type u} [Category.{v} Z] [MonoidalCategory Z] [BraidedCategory Z]
  {Z' : Type u'} [Category.{v'} Z'] [MonoidalCategory Z'] [BraidedCategory Z']
  {E : Type u''} [Category.{v''} E] [MonoidalCategory E]

/-- Let `L` be braided, `R` braided for the reversed braiding, with centralizing images. A monoidal
functor `α` with `α ⋙ R ≅ L` monoidally over `E` preserves the braiding. -/
theorem braided_of_centralize {L : Z ⥤ DrinfeldCenter E} {R : Z' ⥤ DrinfeldCenter E}
    [L.Monoidal] [R.Monoidal] [(R ⋙ forget E).Faithful] (α : Z ⥤ Z') [α.Monoidal]
    (φ : α ⋙ R ⋙ forget E ≅ L ⋙ forget E) [NatTrans.IsMonoidal φ.hom]
    (hL : ∀ a b : Z, μ L a b ≫ L.map (β_ a b).hom = (β_ (L.obj a) (L.obj b)).hom ≫ μ L b a)
    (hR : ∀ a b : Z', μ R a b ≫ R.map (β_ b a).inv = (β_ (R.obj a) (R.obj b)).hom ≫ μ R b a)
    (hLR : ∀ (a : Z) (b : Z'), Centralize (L.obj a) (R.obj b)) (a b : Z) :
    μ α a b ≫ α.map (β_ a b).hom = (β_ (α.obj a) (α.obj b)).hom ≫ μ α b a := by
  let L' := L ⋙ forget E
  let R' := R ⋙ forget E
  let l (x : Z) := L'.obj x
  let r (x : Z') := R'.obj x
  apply R'.map_injective
  rw [← cancel_epi (μ R' (α.obj a) (α.obj b)), ← cancel_mono (φ.hom.app (b ⊗ a)),
    Functor.map_comp, Functor.map_comp]
  have tens : ∀ x y, μ R' (α.obj x) (α.obj y) ≫ R'.map (μ α x y) ≫ φ.hom.app (x ⊗ y) =
      (φ.hom.app x ⊗ₘ φ.hom.app y) ≫ μ L' x y := fun x y => by
    have := NatTrans.IsMonoidal.tensor (τ := φ.hom) x y
    simpa [L', R'] using this
  have nat := φ.hom.naturality (β_ a b).hom
  have hl : μ L' a b ≫ L'.map (β_ a b).hom =
      (halfBraiding (L.obj a) (l b)).hom ≫ μ L' b a := by
    have h := congrArg (forget E).map (hL a b)
    rw [Functor.map_comp, Functor.map_comp] at h
    refine Eq.trans ?_ (h.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm))
    exact congrArg (· ≫ _) (Category.id_comp _)
  have hr : (halfBraiding (R.obj (α.obj b)) (r (α.obj a))).hom ≫ μ R' (α.obj a) (α.obj b) =
      μ R' (α.obj b) (α.obj a) ≫ R'.map (β_ (α.obj a) (α.obj b)).inv := by
    have h := congrArg (forget E).map (hR (α.obj b) (α.obj a))
    rw [Functor.map_comp, Functor.map_comp] at h
    refine Eq.trans ?_ (h.symm.trans (congrArg (· ≫ _) (Category.id_comp _).symm))
    exact congrArg (_ ≫ ·) (Category.id_comp _)
  have hc : (halfBraiding (L.obj a) (r (α.obj b))).hom =
      (halfBraiding (R.obj (α.obj b)) (l a)).inv := by
    have h := congrArg (forget E).map (hLR a (α.obj b))
    rw [Functor.map_comp, (forget E).map_id] at h
    exact (cancel_mono (halfBraiding (R.obj (α.obj b)) (l a)).hom).1
      (Eq.trans h (Iso.inv_hom_id _).symm)
  have e : (φ.hom.app a ⊗ₘ φ.hom.app b) ≫ (halfBraiding (L.obj a) (l b)).hom =
      (halfBraiding (R.obj (α.obj b)) (r (α.obj a))).inv ≫ (φ.hom.app b ⊗ₘ φ.hom.app a) := by
    have h := halfBraiding_naturality (L.obj a) (φ.hom.app b)
    have h' := halfBraiding_naturality (R.obj (α.obj b)) (φ.hom.app a)
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def', Category.assoc]
    refine (congrArg (_ ≫ ·) h).trans ?_
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    rw [Iso.eq_inv_comp, ← Category.assoc]
    exact (congrArg (_ ≫ ·) hc).trans ((Iso.comp_inv_eq _).2 h'.symm)
  calc _ = (φ.hom.app a ⊗ₘ φ.hom.app b) ≫ μ L' a b ≫ L'.map (β_ a b).hom := by
        rw [← reassoc_of% tens]
        simp only [Category.assoc]
        exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) nat)
    _ = (halfBraiding (R.obj (α.obj b)) (r (α.obj a))).inv ≫
          (φ.hom.app b ⊗ₘ φ.hom.app a) ≫ μ L' b a := by
        rw [hl, ← Category.assoc, e, Category.assoc]
    _ = _ := by
        rw [← tens, Iso.inv_comp_eq, Category.assoc, Category.assoc, reassoc_of% hr,
          ← Functor.map_comp_assoc, Iso.inv_hom_id, R'.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
omit [BraidedCategory Z] [BraidedCategory Z'] in
/-- A monoidal functor followed by the inverse of a monoidal equivalence and the equivalence itself
is the functor, up to a monoidal isomorphism. -/
theorem exists_comp_inverse_iso (G : Z ⥤ E) (R : Z' ⥤ E) [G.Monoidal] [R.Monoidal]
    [R.IsEquivalence] :
    let e := R.asEquivalence
    letI : e.functor.Monoidal := ‹R.Monoidal›
    letI := e.inverseMonoidal
    ∃ φ : (G ⋙ e.inverse) ⋙ R ≅ G, NatTrans.IsMonoidal φ.hom := by
  intro e
  let : e.functor.Monoidal := ‹R.Monoidal›
  let := e.inverseMonoidal
  have : NatTrans.IsMonoidal e.counitIso.hom := inferInstanceAs
    (NatTrans.IsMonoidal e.toAdjunction.counit)
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G e.counitIso ≪≫ G.rightUnitor,
    inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator G e.inverse e.functor).hom ≫
      Functor.whiskerLeft G e.counitIso.hom ≫ G.rightUnitor.hom))⟩

/-- Let `L` be braided, `R` braided for the reversed braiding and an equivalence over `E`, with
centralizing images. Then `L` over `E` followed by the inverse of `R` over `E` preserves the
braiding. -/
theorem braided_comp_inverse {L : Z ⥤ DrinfeldCenter E} {R : Z' ⥤ DrinfeldCenter E}
    [L.Monoidal] [R.Monoidal] [(R ⋙ forget E).IsEquivalence]
    (hL : ∀ a b : Z, μ L a b ≫ L.map (β_ a b).hom = (β_ (L.obj a) (L.obj b)).hom ≫ μ L b a)
    (hR : ∀ a b : Z', μ R a b ≫ R.map (β_ b a).inv = (β_ (R.obj a) (R.obj b)).hom ≫ μ R b a)
    (hLR : ∀ (a : Z) (b : Z'), Centralize (L.obj a) (R.obj b)) (a b : Z) :
    let e := (R ⋙ forget E).asEquivalence
    letI : e.functor.Monoidal := (inferInstance : (R ⋙ forget E).Monoidal)
    letI := e.inverseMonoidal
    letI α := (L ⋙ forget E) ⋙ e.inverse
    μ α a b ≫ α.map (β_ a b).hom = (β_ (α.obj a) (α.obj b)).hom ≫ μ α b a := by
  intro e
  let : e.functor.Monoidal := (inferInstance : (R ⋙ forget E).Monoidal)
  let := e.inverseMonoidal
  obtain ⟨φ, hφ⟩ := exists_comp_inverse_iso (L ⋙ forget E) (R ⋙ forget E)
  exact braided_of_centralize ((L ⋙ forget E) ⋙ e.inverse) φ hL hR hLR a b

end Published5
