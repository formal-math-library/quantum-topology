import Canon.Lemmas.LanglandsSpectral.HK.RootQuotient

/-!
# Roots of an inverse image

Let a line on a prestack be the inverse image of another line.  Roots of the first at a point are
roots of the second at the image of the point, and the same holds for their maps.

## Main results

* `SatakeTheory.HeckeKernel.exists_imageMap`, `SatakeTheory.HeckeKernel.exists_hom_image`
-/

universe u

open CategoryTheory TensorProduct DerivedGeometry LanglandsStatement LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace SatakeTheory.HeckeKernel

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k} {L : StackLine X} {L' : StackLine Y}
  (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) (e : StackLine.Iso L' (L.pullback F))

/-- A map of images of roots over that of a map of points is one of roots. -/
theorem exists_imageMap {P Q : SquareRootPoint L'} (χ : P.point ⟶ Q.point)
    (m : SquareRootPoint.image F e P ⟶ SquareRootPoint.image F e Q) (hm : m.point = F.map χ) :
    ∃ n : P ⟶ Q, n.point = χ ∧ SquareRootPoint.imageMap F e n = m := by
  let f : P.root →+ Q.root := m.root
  have hf : ∀ (r : Y.p.obj P.point) (x : P.root), f (r • x) = (Y.p.map χ).hom r • f x :=
    smul_of_transportMap_smul (F.w_obj P.point) (F.w_obj Q.point) f (map_eq_conj F χ)
      fun r x => by
        have := m.root_smul r x
        rw [hm] at this
        exact this
  have hsq : ∀ x y, L'.map χ (P.square x y) = Q.square (f x) (f y) := fun x y => by
    refine (e.app Q.point).injective ((e.naturality χ _).trans ?_)
    have := m.map_square x y
    rw [hm] at this
    exact this
  obtain ⟨n, hn, hn'⟩ := exists_squareRootPoint_hom (P := P) (Q := Q) χ f hf hsq
  exact ⟨n, hn, SquareRootPoint.Hom.ext ((congrArg (fun z => F.map z) hn).trans hm.symm) hn'⟩

/-- **Every root at the image of a point is that of a root there.** -/
theorem exists_hom_image (P : SquareRootPoint L) (y : Y.obj) (ν : P.point ⟶ F.obj y) :
    ∃ (Q : SquareRootPoint L') (h : Q.point = y) (m : P ⟶ SquareRootPoint.image F e Q),
      (show P.point ⟶ F.obj Q.point from m.point) ≫ F.map (eqToHom h) = ν := by
  obtain ⟨N, hN, sq, hs, m, rfl⟩ := exists_squareRootPoint_push P ν
  have h : X.p.obj (F.obj y) = Y.p.obj y := F.w_obj y
  let toPull : L.module (F.obj y) →ₗ[X.p.obj (F.obj y)]
      transportModule h ((L.pullback F).module y) :=
    { toFun := fun z => z
      map_add' := fun _ _ => rfl
      map_smul' := fun r z => by
        change r • z = (eqToHom h.symm).hom ((eqToHom h).hom r) • z
        rw [← CommAlgCat.comp_apply, eqToHom_trans, eqToHom_refl]
        rfl }
  let N' := transportModule h.symm N
  have : Module.Invertible (Y.p.obj y) N' := invertible_transportModule _ _
  let sq' : N' →ₗ[Y.p.obj y] N' →ₗ[Y.p.obj y] L'.module y :=
    (transportPairing h.symm (sq.compr₂ toPull)).compr₂ (e.app y).symm.toLinearMap
  have hs' : Function.Surjective (TensorProduct.lift sq') := fun z => by
    obtain ⟨w, hw⟩ := transportPairing_surjective h.symm (sq.compr₂ toPull) (fun y => by
      obtain ⟨w, hw⟩ := hs y
      refine ⟨w, ?_⟩
      rw [show TensorProduct.lift (sq.compr₂ toPull) = toPull ∘ₗ TensorProduct.lift sq from
        TensorProduct.ext' fun _ _ => rfl]
      exact hw) (e.app y z)
    refine ⟨w, ?_⟩
    rw [show TensorProduct.lift sq' = (e.app y).symm.toLinearMap ∘ₗ
      TensorProduct.lift (transportPairing h.symm (sq.compr₂ toPull)) from
        TensorProduct.ext' fun _ _ => rfl, LinearMap.comp_apply, hw]
    exact (e.app y).symm_apply_apply z
  let Q : SquareRootPoint L' := ⟨y, N', this, sq', hs'⟩
  let f : N →+ (SquareRootPoint.image F e Q).root := AddMonoidHom.id N
  have hf : ∀ (r : X.p.obj (F.obj y)) (x : N), f (r • x) = (X.p.map (𝟙 (F.obj y))).hom r • f x :=
    fun r x => by
      rw [X.p.map_id]
      change r • x = (eqToHom h.symm).hom ((eqToHom h).hom r) • x
      rw [← CommAlgCat.comp_apply, eqToHom_trans, eqToHom_refl]
      rfl
  have hsq : ∀ x z, L.map (𝟙 (F.obj y)) (sq x z) =
      (SquareRootPoint.image F e Q).square (f x) (f z) := fun x z => by
    rw [L.map_id]
    exact ((e.app y).apply_symm_apply _).symm
  obtain ⟨n, hn, -⟩ := exists_squareRootPoint_hom
    (P := (⟨F.obj y, N, hN, sq, hs⟩ : SquareRootPoint L)) (Q := SquareRootPoint.image F e Q)
    (𝟙 (F.obj y)) f hf hsq
  refine ⟨Q, rfl, m ≫ n, ?_⟩
  change (m.point ≫ n.point) ≫ F.map (eqToHom rfl) = m.point
  rw [hn, eqToHom_refl, F.map_id, Category.comp_id]
  exact Category.comp_id m.point

end SatakeTheory.HeckeKernel

end
