import Canon.Lemmas.CategoryTheory.Triangulated.FreeObject
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.CompositeImages
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineSheaves

/-!
# Direct images of free extensions

Let `S'` be an affine scheme over the affine scheme `S` whose functions are free over those of `S`.
Then the direct image of the structure sheaf of `S'` is a sum of copies of that of `S`.

## Main result

* `SatakeTheory.MainEquivalence.DirectImage.exists_isColimit`
-/

noncomputable section

universe u

namespace SatakeTheory.MainEquivalence

open CategoryTheory Limits Simplicial Opposite DerivedGeometry InfinityCat SatakeTheory.CoarseFunctor
  DerivedGeometry.Prestack Triangulated

/-- Coproducts of copies and isomorphisms. -/
private theorem nonempty_isColimit_of_iso {C J : Type*} [Category* C] {X X' Y Y' : C}
    {f : J → (X ⟶ Y)} {f' : J → (X' ⟶ Y')} (h : IsColimit (Cofan.mk Y f)) (e : X' ≅ X)
    (e' : Y' ≅ Y) (hf : ∀ j, f' j ≫ e'.hom = e.hom ≫ f j) :
    Nonempty (IsColimit (Cofan.mk Y' f')) := by
  have hfac {A : C} (g : J → (X ⟶ A)) (j) : f j ≫ Cofan.IsColimit.desc h g = g j :=
    Cofan.IsColimit.fac h g j
  refine ⟨Cofan.IsColimit.mk _ (fun s => e'.hom ≫ Cofan.IsColimit.desc h fun j => e.inv ≫ s.inj j)
    (fun s j => ?_) fun s m hm => ?_⟩
  · rw [cofan_mk_inj, ← Category.assoc, hf, Category.assoc, hfac, e.hom_inv_id_assoc]
  · refine e'.inv_comp_eq.1 (Cofan.IsColimit.hom_ext h _ _ fun j => ?_)
    have h₁ : f j ≫ e'.inv = e.inv ≫ f' j := by
      rw [e'.comp_inv_eq, Category.assoc, hf, e.inv_hom_id_assoc]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) h₁)).trans ?_
    exact (Category.assoc _ _ _).trans
      ((congrArg (e.inv ≫ ·) (hm j)).trans (hfac (fun j => e.inv ≫ s.inj j) j).symm)

/-- Maps between shifts. -/
private theorem subsingleton_shift_hom {C : Type*} [Category* C] [HasShift C ℤ] {X Y : C} (n : ℤ)
    (h : Subsingleton (X ⟶ Y⟦-n⟧)) : Subsingleton (X⟦n⟧ ⟶ Y) :=
  have : Subsingleton (X ⟶ (shiftEquiv C n).inverse.obj Y) := h
  ((shiftEquiv C n).toAdjunction.homEquiv X Y).subsingleton

variable {k : Type u} [Field k] [CharZero k] {S S' Z : Prestack k}

namespace DirectImage

variable {p : S ⟶ Z} {t : S' ⟶ S} (E : DirectImage t) {p' : S' ⟶ Z} (w : t ≫ p = p')
  {T : StableHomotopy (isStableCategory_qcoh S) ⥤ _} (adj : hoPull p ⊣ T)

/-- The map of direct images of a map of sheaves on `S`. -/
private def pushMap (u : unitObject S ⟶ E.sheaf) :
    (ofAdjunction adj).sheaf ⟶ (E.push w adj).sheaf :=
  T.map u

/-- The couniversal map after the map of direct images. -/
private theorem map_pushMap (a : End (unitObject S')) :
    (hoPull p').map (E.pushMap w adj (E.lift (eqToHom (hoPull_obj_unitObject t) ≫ a))) ≫
      (E.push w adj).counit = restrictFunctional t w (ofAdjunction adj).counit ≫ a := by
  refine (E.map_comp_counit_push w adj _).trans ?_
  rw [E.map_lift, restrictFunctional]
  simp only [Category.assoc]
  rfl

end DirectImage

variable {A A' : CommAlgCat.{u} k}
  {x : S.points _⦋0⦌} (hx : IsStronglyInitial x) (hA : S.proj.app _ x =
    (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A))
  {x' : S'.points _⦋0⦌} (hx' : IsStronglyInitial x') (hA' : S'.proj.app _ x' =
    (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A'))

include hx hA hx' hA'

/-- If the functions on the affine scheme `S'` are free over those on `S`, then its direct image to
`S` is a sum of copies of the structure sheaf. -/
private theorem DirectImage.nonempty_isColimit_lift {t : S' ⟶ S} (E : DirectImage t) {J : Type u}
    {b : J → End (unitObject S')}
    (hb : ∀ a : End (unitObject S'), ∃! r : J →₀ End (unitObject S),
      a = r.sum fun j s => pullFunction t s * b j) :
    Nonempty (IsColimit (Cofan.mk E.sheaf fun j =>
      E.lift (eqToHom (hoPull_obj_unitObject t) ≫ b j))) := by
  have hO := (factorsFiniteSums_unitObject hx hA).2
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh S) (isCocomplete_qcoh S)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh S)
    (hD := isStableCategory_qcoh S') (preservesSmallColimits_underlyingPullback_field t)
  refine nonempty_isColimit_cofan hO (fun Z hZ => isZero_of_forall_unitObject hx hA hZ)
    (fun n hn => subsingleton_shift_hom n (subsingleton_unitObject_shift hx hA (neg_ne_zero.2 hn)))
    (fun n hn => ?_) _ fun a => ?_
  · have h₁ := subsingleton_shift_hom n
      (subsingleton_unitObject_shift hx' hA' (neg_ne_zero.2 hn))
    let i : (hoPull t).obj ((unitObject S)⟦n⟧) ≅ (unitObject S')⟦n⟧ :=
      ((hoPull t).commShiftIso n).app _ ≪≫
        (shiftFunctor _ n).mapIso (eqToIso (hoPull_obj_unitObject t))
    exact ⟨fun f g => E.hom_ext ((cancel_epi i.inv).1 (Subsingleton.elim _ _))⟩
  · let e := hoPull_obj_unitObject t
    let Φ : (unitObject S ⟶ E.sheaf) →+ End (unitObject S') :=
      .mk' (fun a => eqToHom e.symm ≫ (hoPull t).map a ≫ E.counit) fun a b => by
        simp [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
    have hΦ : Function.Injective Φ := fun a b h => E.hom_ext
      ((cancel_epi (eqToHom e.symm)).1 (show eqToHom e.symm ≫ _ = eqToHom e.symm ≫ _ from h))
    have hu (s : End (unitObject S)) (j) :
        Φ (s ≫ E.lift (eqToHom e ≫ b j)) = pullFunction t s * b j := by
      rw [End.mul_def, comp_comm_unitObject]
      simp [Φ, pullFunction, pullSection]
    refine (existsUnique_congr fun r => ?_).1 (hb (Φ a))
    rw [← hΦ.eq_iff, map_finsuppSum]
    simp only [hu]

/-- **Direct images of free extensions** are sums of copies. -/
theorem DirectImage.exists_isColimit {p : S ⟶ Z} {p' : S' ⟶ Z} (D : DirectImage p)
    (D' : DirectImage p') {T : StableHomotopy (isStableCategory_qcoh S) ⥤ _} (adj : hoPull p ⊣ T)
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) T] (t : S' ⟶ S) (w : t ≫ p = p')
    {J : Type u} {b : J → End (unitObject S')}
    (hb : ∀ a : End (unitObject S'), ∃! r : J →₀ End (unitObject S),
      a = r.sum fun j s => pullFunction t s * b j) :
    Nonempty (IsColimit (Cofan.mk D'.sheaf fun j =>
      D.restrict D' t w ≫ (D'.scalar (b j)).asHom)) := by
  have := (factorsFiniteSums_unitObject hx' hA').1
  have := isLeftAdjoint_hoPull hx hA t
  let E := DirectImage.ofAdjunction (Adjunction.ofIsLeftAdjoint (hoPull t))
  obtain ⟨h⟩ := E.nonempty_isColimit_lift hx hA hx' hA' hb
  have key (j : J) : (D.restrict D' t w ≫ (D'.scalar (b j)).asHom) ≫ (D'.iso (E.push w adj)).hom =
      (D.iso (.ofAdjunction adj)).hom ≫
        E.pushMap w adj (E.lift (eqToHom (hoPull_obj_unitObject t) ≫ b j)) := by
    refine (E.push w adj).hom_ext ?_
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, map_iso_hom, map_scalar,
      ← Category.assoc, map_restrict, Functor.map_comp, Category.assoc, map_pushMap,
      ← Category.assoc, ← restrictFunctional_map_comp, map_iso_hom]
  exact nonempty_isColimit_of_iso (isColimitCofanMkObjOfIsColimit T _ _ h)
    (D.iso (.ofAdjunction adj)) (D'.iso (E.push w adj)) key

end SatakeTheory.MainEquivalence
