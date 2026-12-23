import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells

/-!
# Even cells with given images

A morphism of linear Gray categories that is an equivalence on 2-morphisms determines even cells by
their objects, their multiplications and their images.

## Main results

* `StatementNotions.EvenCells.exists_map_eq`: even cells lift along such a morphism.
* `StatementNotions.EvenCells.eq_of_map_eq`: the lift is unique.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace StatementNotions

open FurtherProofs Cells GrayWords
open FurtherProofs.MultifusionClassification (IsInvertible word_fn_left word_fn_right)
open UniversalMonoid (word word_comp word_eqToHom word_injective)
open CoherentSections (cell_inv_hom isUnit_cell)

namespace EvenCells

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X Y : CentralCat.{w, u} k ι E}
  {ℓ : ZMod 2 → E}

/-- Even cells lift along morphisms that are equivalences on 2-morphisms. -/
theorem exists_map_eq (Φ : X ⟶ Y) (hΦ : ∀ i j x y, ((Φ.functor.fn i j).map x y).IsEquivalence)
    (c : EvenCells Y ℓ) {o : ∀ a b, X.toGrayCat.hom a b}
    (ho : ∀ a b, Φ.functor.obj a b (o a b) = c.obj a b) (hi : ∀ a b, IsInvertible (o a b))
    {m : ∀ a b d, X.toGrayCat.tensor (o a b) (o b d) ⟶ o a d}
    (hm : ∀ a b d, Bicategory.IsEquivalence (m a b d))
    (hw : ∀ a b d, word (((Φ.functor.fn a d).map _ _).obj (m a b d)) = word (c.mul a b d)) :
    ∃ c' : EvenCells X ℓ, c'.map Φ = c ∧ ∀ a b d, word (c'.mul a b d) = word (m a b d) := by
  obtain ⟨o', hi', m', hm', p, s⟩ := c
  obtain rfl : (fun a b => Φ.functor.obj a b (o a b)) = o' := funext fun a => funext (ho a)
  obtain rfl : (fun a b d => eqToHom (Φ.functor.obj_tensor _ _).symm ≫
      ((Φ.functor.fn a d).map _ _).obj (m a b d)) = m' :=
    funext fun a => funext fun b => funext fun d => word_injective ((word_comp _ _).trans
      ((congrArg (· * _) (word_eqToHom _)).trans ((one_mul _).trans (hw a b d))))
  let s' (a b d e : ι) := renameIso (by rw [Φ.functor.obj_tensor, Φ.functor.obj_tensor]) rfl
    (replaceLast (s a b d e) ((Y.toGrayCat.actLeft _).mapIso (compatIso Φ e (ℓ (p a b d e))).symm))
    (f' := ((Φ.functor.fn a e).map _ _).obj
      (((X.toGrayCat.right (o d e)).map _ _).obj (m a b d) ≫ m a d e))
    (g' := ((Φ.functor.fn a e).map _ _).obj (eqToHom (X.toGrayCat.tensor_assoc _ _ _) ≫
      ((X.toGrayCat.left (o a b)).map _ _).obj (m b d e) ≫ m a b e ≫
        rightValue X (o a e) (ℓ (p a b d e))))
    (by
      simp only [LinearTwoFun.map_comp, word_comp, word_eqToHom, obj_eqToHom, one_mul,
        word_fn_right])
    (by
      simp only [LinearTwoFun.map_comp, word_comp, word_eqToHom, obj_eqToHom, one_mul,
        word_fn_left]
      exact congrArg (fun f => _ * (_ * word f))
        (Functor.congr_obj (Φ.functor.actLeft_comp_fn (o a e)) _).symm)
  let c : EvenCells X ℓ :=
    ⟨o, hi, m, hm, p, fun a b d e => ((Φ.functor.fn a e).map _ _).preimageIso (s' a b d e)⟩
  refine ⟨c, ext' (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) fun a b d e => ?_,
    fun _ _ _ => rfl⟩
  rw [cell_map_assoc]
  have h : mapFun (Φ.functor.fn a e) (cell (((Φ.functor.fn a e).map _ _).preimageIso
      (s' a b d e)).hom) = cell (s' a b d e).hom :=
    (mapFun_cell _ _).trans (congrArg cell (Functor.map_preimage _ _))
  refine (congrArg (· * _) (h.trans ((cell_renameIso _ _ _ _ _).trans
    (cell_replaceLast _ _)))).trans ((mul_assoc _ _ _).trans
      ((congrArg (_ * ·) ?_).trans (mul_one _)))
  refine (congrArg (· * _) (congrArg (fun t => left _ (left _ t)) (cell_actLeft _ _ _))).trans ?_
  change (c.map Φ).lineCell a b d e (cell (compatIso Φ e (ℓ (p a b d e))).inv) *
    (c.map Φ).lineCell a b d e (cell (compatIso Φ e (ℓ (p a b d e))).hom) = 1
  rw [← map_mul, cell_inv_hom, map_one]

/-- Even cells with the same objects and multiplications are equal if their images are. -/
theorem eq_of_map_eq (Φ : X ⟶ Y) (hΦ : ∀ i j x y, ((Φ.functor.fn i j).map x y).IsEquivalence)
    {c c' : EvenCells X ℓ} (ho : ∀ a b, c.obj a b = c'.obj a b)
    (hw : ∀ a b d, word (c.mul a b d) = word (c'.mul a b d)) (h : c.map Φ = c'.map Φ) : c = c' := by
  have hp (a b d e : ι) : c.parity a b d e = c'.parity a b d e :=
    congrArg (fun c : EvenCells Y ℓ => c.parity a b d e) h
  have hs (a b d e : ι) := congrArg (fun c : EvenCells Y ℓ => cell (c.assoc a b d e).hom) h
  simp only [cell_map_assoc] at hs
  obtain ⟨o, _, m, _, p, s⟩ := c
  obtain ⟨o', _, m', _, p', s'⟩ := c'
  obtain rfl : o = o' := funext fun a => funext (ho a)
  obtain rfl : m = m' := funext fun a => funext fun b => funext fun d => word_injective (hw a b d)
  obtain rfl : p = p' := funext fun a => funext fun b => funext fun d => funext (hp a b d)
  obtain rfl : s = s' := funext fun a => funext fun b => funext fun d => funext fun e => by
    have h := ((isUnit_cell (compatIso Φ e (ℓ (p a b d e)))).map _).mul_right_cancel (hs a b d e)
    have := hΦ a e
    rw [mapFun_cell, mapFun_cell] at h
    exact Iso.ext (((Φ.functor.fn a e).map _ _).map_injective (cell_injective h))
  rfl

end EvenCells

end StatementNotions
