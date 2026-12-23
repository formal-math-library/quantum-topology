import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.DetectedProducts

/-!
# Universal pairs from universal arrows of values

A pair over two steps is the universal image of its members when its value is a universal arrow for
the pullback along the outer face.

## Main results

* `SatakeTheory.PlacedValues.DetectsArrows.exists_colourHom_eq`,
  `SatakeTheory.PlacedValues.DetectsArrows.eq_of_colourHom_eq`: maps over one step are maps of values.
* `SatakeTheory.PlacedValues.isUniversal_of_product`: **universal pairs.**
-/

noncomputable section

universe w u₁ v₁ u₂ v₂

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators LanglandsStatement
open InfinityCat.SymmetricMonoidalInfinityCategory (IsSymmetricMonoidalFunctor)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.PlacedSteps (toOperad toWhole subsingleton_hom)

namespace SatakeTheory

/-- The join of one step. -/
theorem convolveSteps_zero : convolveSteps.{w} 0 = 𝟙 (steps 1) :=
  congrArg Subtype.val (subsingleton_hom.allEq (toWhole (n := 1)
    (e := (OrderIso.refl (Fin 2)).toOrderEmbedding)
    (d := (OrderIso.refl (Fin 2)).toOrderEmbedding) rfl rfl) (𝟙 _))

namespace PlacedValues

variable {ℬ : Type u₁} [Category.{v₁} ℬ] {T : ℬ → SymmetricMonoidalInfinityCategory.{w}}
  {F : ∀ {X Y : ℬ}, (X ⟶ Y) → ((T Y).total ⟶ (T X).total)}
  {hF : ∀ {X Y : ℬ} (f : X ⟶ Y), IsSymmetricMonoidalFunctor (T Y) (T X) (F f)}
  {Q : ℕ → ℬ} {face : ∀ {n m : ℕ}, (Fin (m + 2) ↪o Fin (n + 2)) → (Q n ⟶ Q m)}
  {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {E : PlacedValues hF face P} {𝒬 : ObjectProperty 𝒳} (hE : E.DetectsArrows 𝒬)
  (h𝒬 : IsTupleClass P 𝒬) (hP : HasStepTuples P) {x y z : 𝒳} (hx : P.obj x = steps 1)
  (hy : P.obj y = steps 1) (hz : P.obj z = steps 1) (hx' : 𝒬 x) (hy' : 𝒬 y) (hz' : 𝒬 z)

section One

include hE hx' hy'

/-- Every map of values at one step is that of a map over one step. -/
theorem DetectsArrows.exists_colourHom_eq
    (g : E.colour (OrderIso.refl (Fin 2)).toOrderEmbedding hx ⟶
      E.colour (OrderIso.refl (Fin 2)).toOrderEmbedding hy) :
    ∃ f hf, E.colourHom (OrderIso.refl (Fin 2)).toOrderEmbedding hx hy f hf = g := by
  obtain ⟨f, ⟨hf, h⟩, -⟩ := hE.existsUnique (n := 0)
    (e := (OrderIso.refl (Fin 2)).toOrderEmbedding) rfl rfl hx hy hx' hy' (g := g.1)
    ((congrArg (fun f => (homotopyIndex (T (Q 0)).proj).IsHomLift f g.1)
      ((congrArg FactorisationOperad.toFinPtd.map convolveSteps_zero).trans
        (FactorisationOperad.toFinPtd.map_id _))).mpr g.2)
  have hf' : P.IsHomLift (𝟙 (steps 1)) f := convolveSteps_zero ▸ hf
  have e : (⟨𝟙 _, f, hf'⟩ : (⟨⟨1, (OrderIso.refl _).toOrderEmbedding⟩, x, hx⟩ :
      Placed (toOperad.{w} 1) P) ⟶ ⟨⟨1, (OrderIso.refl _).toOrderEmbedding⟩, y, hy⟩) =
        placedJoin hx hy rfl rfl f hf := Placed.Hom.ext (subsingleton_hom.allEq _ _) rfl
  exact ⟨f, hf', Subtype.ext ((congrArg (E.functor 0).map e).trans h)⟩

/-- Maps over one step are known from their values. -/
theorem DetectsArrows.eq_of_colourHom_eq {f g : x ⟶ y} {hf : P.IsHomLift (𝟙 (steps 1)) f}
    {hg : P.IsHomLift (𝟙 (steps 1)) g}
    (h : E.colourHom (OrderIso.refl (Fin 2)).toOrderEmbedding hx hy f hf =
      E.colourHom (OrderIso.refl (Fin 2)).toOrderEmbedding hx hy g hg) : f = g :=
  hE.hom_ext (n := 0) (e := (OrderIso.refl (Fin 2)).toOrderEmbedding) rfl rfl (hx := hx) (hy := hy)
    hx' hy' (a := ⟨𝟙 _, f, hf⟩) (b := ⟨𝟙 _, g, hg⟩) (congrArg Subtype.val h)

end One

variable {e₁ e₂ e₃ : Fin 2 ↪o Fin 3}
  (ht : IsTriangle (OrderIso.refl (Fin 3)).toOrderEmbedding e₁ e₂ e₃)

/-- The value of a product followed by a map. -/
theorem product_comp {p : StepPair P x y z} {w : 𝒳} (hw : P.obj w = steps 1) {f : z ⟶ w}
    (hf : P.IsHomLift (𝟙 (steps 1)) f) : E.product (p.comp f hf) hx hy hw ht ≫
        (E.colourFace (m := 0) e₃ (OrderIso.refl (Fin 2)).toOrderEmbedding hw).hom =
      (E.product p hx hy hz ht ≫
        (E.colourFace (m := 0) e₃ (OrderIso.refl (Fin 2)).toOrderEmbedding hz).hom) ≫
          (colourMap (hF (face (m := 0) e₃))).map
            (E.colourHom (OrderIso.refl (Fin 2)).toOrderEmbedding hz hw f hf) := by
  have h := E.colourHom_comp_product p hx hy hz ht hx hy hw (IsHomLift.id hx) (IsHomLift.id hy) hf
    (StepPair.induces_comp (p := p) hf)
  rw [colourHom_id, colourHom_id, id_tensorHom_id, Category.id_comp] at h
  refine (congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans (Eq.trans ?_
    (Category.assoc _ _ _).symm))
  exact congrArg (_ ≫ ·) (E.colourHom_comp_colourFace (m := 0) e₃
    (OrderIso.refl (Fin 2)).toOrderEmbedding hz hw f hf)

include hE h𝒬 hP hx' hy' hz'

/-- **A pair is universal when its value is.** -/
theorem isUniversal_of_product {p : StepPair P x y z}
    (hp : (colourMap (hF (face (m := 0) e₃))).IsUniversalArrowTo (E.product p hx hy hz ht ≫
      (E.colourFace (m := 0) e₃ (OrderIso.refl (Fin 2)).toOrderEmbedding hz).hom)) :
    p.IsUniversal := by
  have hpair : 𝒬 p.pair :=
    h𝒬.pair p.isStronglyCocartesian_fst p.isStronglyCocartesian_snd hx' hy'
  obtain ⟨w, φ, hφ⟩ := hP.exists_lift (convolveSteps 1) p.obj_pair
  have hw : P.obj w = steps 1 := IsHomLift.codomain_eq P (convolveSteps 1) φ
  have hw' : 𝒬 w := h𝒬.image hφ hpair
  let q : StepPair P x y w := ⟨p.pair, p.fst, p.snd, φ, p.isStronglyCocartesian_fst,
    p.isStronglyCocartesian_snd, hφ.toIsHomLift⟩
  have : q.IsUniversal := ⟨hφ⟩
  obtain ⟨g, hg⟩ := (hp _).2 (E.product q hx hy hw ht ≫
    (E.colourFace (m := 0) e₃ (OrderIso.refl (Fin 2)).toOrderEmbedding hw).hom)
  obtain ⟨d, hd, rfl⟩ := hE.exists_colourHom_eq hz hw hz' hw' g
  have hd' : p.mul ≫ d = φ := mul_eq_of_product_eq hE h𝒬 hx hy hw hx' hy' hw' ht (p := q)
    (p.comp d hd).isHomLift_mul ((Iso.cancel_iso_hom_right _ _ _).1
      ((product_comp hx hy hz ht hw hd).trans hg))
  obtain ⟨ψ, hψ, hψ'⟩ := exists_fac (f := convolveSteps 1) (φ := φ) (g := 𝟙 (steps 1)) hφ
    p.isHomLift_mul (Category.comp_id _).symm
  have hψd : ψ ≫ d = 𝟙 w := eq_of_fac (f := convolveSteps 1) (φ := φ) hφ
    (isHomLift_comp hψ hd (Category.comp_id _).symm) (IsHomLift.id hw)
    (by rw [reassoc_of% hψ', hd', Category.comp_id])
  have hdψ : d ≫ ψ = 𝟙 z := by
    have h' : P.IsHomLift (𝟙 (steps 1)) (d ≫ ψ) := isHomLift_comp hd hψ (Category.comp_id _).symm
    have h₁ : p.comp (d ≫ ψ) h' = p.comp (𝟙 z) (IsHomLift.id hz) := by
      have key {m m' : p.pair ⟶ z} (h : m = m') (hm : P.IsHomLift (convolveSteps 1) m)
          (hm' : P.IsHomLift (convolveSteps 1) m') : (⟨p.pair, p.fst, p.snd, m,
            p.isStronglyCocartesian_fst, p.isStronglyCocartesian_snd, hm⟩ : StepPair P x y z) =
              ⟨p.pair, p.fst, p.snd, m', p.isStronglyCocartesian_fst, p.isStronglyCocartesian_snd,
                hm'⟩ := by
        subst h
        rfl
      exact key (by rw [reassoc_of% hd', hψ', Category.comp_id]) _ _
    exact hE.eq_of_colourHom_eq hz hz hz' hz' ((hp _).1 ((product_comp hx hy hz ht hz h').symm.trans
      ((congrArg (fun q => E.product q hx hy hz ht ≫ _) h₁).trans
        (product_comp hx hy hz ht hz (IsHomLift.id hz)))))
  have : IsIso ψ := ⟨d, hψd, hdψ⟩
  exact ⟨(congrArg (P.IsStronglyCocartesian (convolveSteps 1)) hψ').mp
    (StepPair.isUniversal_comp (p := q) hψ).isStronglyCocartesian_mul⟩

end PlacedValues

end SatakeTheory

end
