import Canon.Lemmas.MainEquivalence.LeviTwist.LineIsos
import Canon.Lemmas.MainEquivalence.Lines.Transformations
import Canon.MainEquivalence.CentralCovering
import Canon.MainEquivalence.GerbePullback

/-!
# Central coverings of gerbes of square roots

A central covering of a prestack pulls a line on the target back to the source.  The gerbe of square
roots of the pullback is a central covering of the gerbe of square roots of the line, with the same
central group and the same translations.

## Main results

* `SatakeTheory.MainEquivalence.exists_imageMap_eq`: maps of images of square roots.
* `SatakeTheory.MainEquivalence.gerbeTransformation`: translations of square roots.
* `SatakeTheory.MainEquivalence.IsCentralCovering.exists_gerbe`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {W V : ClassicalPrestack k} {L : StackLine V} {M : StackLine W}

/-- A map of images of square roots comes from a map of square roots if its map of points does. -/
theorem exists_imageMap_eq (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory)
    (e : StackLine.Iso M (L.pullback F)) {P Q : SquareRootPoint M} (g : P.point ⟶ Q.point)
    (h : SquareRootPoint.Hom (SquareRootPoint.image F e P) (SquareRootPoint.image F e Q))
    (hg : F.map g = h.point) : ∃ m : SquareRootPoint.Hom P Q,
      m.point = g ∧ SquareRootPoint.imageMap F e m = h := by
  let f : P.root →+ Q.root := h.root
  have hs (x : (SquareRootPoint.image F e Q).root)
      (hx : x ∈ Submodule.span (V.p.obj (SquareRootPoint.image F e Q).point) (Set.range h.root)) :
      (show Q.root from x) ∈ Submodule.span (W.p.obj Q.point) (Set.range f) := by
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul a y _ hy => exact Submodule.smul_mem _ _ hy
  refine ⟨{
    point := g
    root := f
    root_smul := fun r x => ?_
    span_range_root := Submodule.eq_top_iff'.2 fun x => hs x (h.span_range_root ▸ Submodule.mem_top)
    map_square := fun x y => (e.app Q.point).injective ((e.naturality g _).trans
      ((congrArg (fun ψ => L.map ψ (e.app P.point (P.square x y))) hg).trans
        (h.map_square x y))) }, rfl, SquareRootPoint.Hom.ext hg rfl⟩
  have a : (eqToHom (F.w_obj P.point)).hom ((eqToHom (F.w_obj P.point).symm).hom r) = r := by
    rw [← CommAlgCat.comp_apply, eqToHom_trans, eqToHom_refl, CommAlgCat.id_apply]
  refine (congrArg (fun r => f (r • x)) a.symm).trans
    ((h.root_smul ((eqToHom (F.w_obj P.point).symm).hom r) x).trans ?_)
  rw [map_eq_conj F g, hg]
  rfl

section Translation

variable {T : W.toBasedCategory ⥤ᵇ V.toBasedCategory} (e : StackLine.Iso M (L.pullback T))
  {t : W.toBasedCategory ⥤ᵇ W.toBasedCategory} (α : T ⟶ t.comp T)

/-- The inverse image of a line is isomorphic to its translates. -/
def translatedIso : StackLine.Iso M (M.pullback t) :=
  e.trans ((L.pullbackTransform α).trans ((L.pullbackCompIso t T).symm.trans (e.pullback t).symm))

/-- The map of images from a square root to its translate. -/
def toTranslatedRoot (P : SquareRootPoint M) : (SquareRootPoint.image T e P).Hom
    (SquareRootPoint.image T e (SquareRootPoint.image t (translatedIso e α) P)) where
  point := α.toNatTrans.app P.point
  root := AddMonoidHom.id P.root
  root_smul r x := by
    have h : eqToHom (T.w_obj P.point) = V.p.map (α.toNatTrans.app P.point) ≫
        eqToHom (T.w_obj (t.obj P.point)) ≫ eqToHom (t.w_obj P.point) := by
      rw [IsHomLift.fac' V.p (𝟙 (W.p.obj P.point)) (α.toNatTrans.app P.point), Category.id_comp,
        eqToHom_trans]
      exact ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).symm
    exact congrArg (fun f : V.p.obj (T.obj P.point) ⟶ W.p.obj P.point =>
      f.hom r • (show P.root from x)) h
  span_range_root := top_unique fun x _ => Submodule.subset_span ⟨x, rfl⟩
  map_square x y := ((e.app _).apply_symm_apply _).symm

/-- **The translation of a square root has the same image.** -/
def gerbeTransformation : squareRootGerbeMap T e ⟶
    (squareRootGerbeMap t (translatedIso e α)).comp (squareRootGerbeMap T e) where
  app P := toTranslatedRoot e α P
  naturality _ _ m := SquareRootPoint.Hom.ext (α.toNatTrans.naturality m.point) rfl
  isHomLift' P := IsHomLift.of_fac' (SquareRootPoint.base L) _ _ _
    ((T.w_obj (t.obj P.point)).trans (t.w_obj P.point))
    (IsHomLift.fac' V.p (𝟙 (W.p.obj P.point)) (α.toNatTrans.app P.point))

/-- Translations do not change the image up to isomorphism. -/
theorem isIso_gerbeTransformation (P : (squareRootGerbe M).obj) :
    IsIso ((gerbeTransformation e α).toNatTrans.app P) := by
  let β := (gerbeTransformation e α).toNatTrans.app P
  have : IsIso ((squareRootGerbe L).p.map β) := by
    rw [IsHomLift.fac' (squareRootGerbe L).p (𝟙 ((squareRootGerbe M).p.obj P)) β]
    infer_instance
  have := (squareRootGerbe L).isStronglyCocartesian β
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (squareRootGerbe L).p
    ((squareRootGerbe L).p.map β) β

end Translation

variable {T : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {Γ : Type*} [Group Γ] {ρ : Γ →* W.baseCenter}
  {Ξ : Type*} {t : Ξ → W.toBasedCategory ⥤ᵇ W.toBasedCategory} {θ : ∀ ξ, T ⟶ (t ξ).comp T}

/-- **Central coverings pass to gerbes of square roots**, and so do isomorphisms of translations
with the identity. -/
theorem IsCentralCovering.exists_gerbe (hT : IsCentralCovering ρ θ)
    (e : StackLine.Iso M (L.pullback T)) :
    ∃ (hρ : ∀ z, ρ z ∈ lineStabiliser M) (e' : ∀ ξ, StackLine.Iso M (M.pullback (t ξ)))
      (θ' : ∀ ξ, squareRootGerbeMap T e ⟶
        (squareRootGerbeMap (t ξ) (e' ξ)).comp (squareRootGerbeMap T e)),
      IsCentralCovering ((rootCentre M).comp (ρ.codRestrict _ hρ)) θ' ∧
      ∀ ξ (σ : BasedFunctor.id W.toBasedCategory ⟶ t ξ),
        (∀ a, T.map (σ.toNatTrans.app a) = (θ ξ).toNatTrans.app a) →
          ∃ σ' : BasedFunctor.id (squareRootGerbe M).toBasedCategory ⟶
              squareRootGerbeMap (t ξ) (e' ξ),
            ∀ P, (squareRootGerbeMap T e).map (σ'.toNatTrans.app P) = (θ' ξ).toNatTrans.app P := by
  have hρ (z : Γ) : ρ z ∈ lineStabiliser M := fun a x => (e.app a).injective
    ((e.naturality _ x).trans ((congrArg (fun ψ => L.map ψ (e.app a x)) (hT.map_centre z a)).trans
      (L.map_id _ _)))
  refine ⟨hρ, fun ξ => translatedIso e (θ ξ), fun ξ => gerbeTransformation e (θ ξ),
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun ξ σ hσ => ?_⟩
  · exact fun z P => SquareRootPoint.Hom.ext (hT.map_centre z P.point) rfl
  · exact fun ξ z P => SquareRootPoint.Hom.ext (hT.map_translation ξ z P.point) rfl
  · exact fun hP _ h => hT.eq_one hP (congrArg SquareRootPoint.Hom.point h)
  · intro P Q g g' h
    obtain ⟨n, f, z, hf, hz⟩ := hT.exists_idempotents (congrArg SquareRootPoint.Hom.point h)
    exact ⟨n, f, z, hf, fun i Y φ hφ => SquareRootPoint.Hom.ext (hz i _ hφ)
      (AddMonoidHom.ext fun x => congrArg (SquareRootPoint.Hom.root φ)
        (DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root h) x).symm)⟩
  · intro P Q Q₀ p hp hp₀ g₀ h hh
    obtain ⟨g, hg, hg'⟩ := hT.exists_lift _ hp hp₀ _ _ (congrArg SquareRootPoint.Hom.point hh)
    obtain ⟨m, rfl, rfl⟩ := exists_imageMap_eq T e g h hg'
    exact ⟨m, SquareRootPoint.Hom.ext hg (AddMonoidHom.ext fun x =>
      DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root hh) x), rfl⟩
  · intro P Q hQ n
    obtain ⟨ξ, ⟨g, hg⟩, hξ⟩ := hT.existsUnique_translation hQ (SquareRootPoint.Hom.point n)
    refine ⟨ξ, ?_, fun ξ' ⟨m, hm⟩ =>
      hξ ξ' ⟨SquareRootPoint.Hom.point m, congrArg SquareRootPoint.Hom.point hm⟩⟩
    let β := (gerbeTransformation e (θ ξ)).toNatTrans.app P
    have := isIso_gerbeTransformation e (θ ξ) P
    have hβ : 𝟙 (T.obj ((t ξ).obj P.point)) =
        SquareRootPoint.Hom.point (inv β) ≫ (θ ξ).toNatTrans.app P.point :=
      (congrArg SquareRootPoint.Hom.point (IsIso.inv_hom_id β)).symm
    obtain ⟨m, -, hm⟩ := exists_imageMap_eq T e g (inv β ≫ n)
      ((Category.id_comp (T.map g)).symm.trans ((congrArg (· ≫ T.map g) hβ).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hg))))
    exact ⟨m, (congrArg (β ≫ ·) hm).trans (IsIso.hom_inv_id_assoc _ _)⟩
  · choose m hm hm' using fun P : SquareRootPoint M => exists_imageMap_eq T e
      (Q := SquareRootPoint.image (t ξ) (translatedIso e (θ ξ)) P) (σ.toNatTrans.app P.point)
      (toTranslatedRoot e (θ ξ) P) (hσ P.point)
    have hr (P : SquareRootPoint M) (x : P.root) : (m P).root x = x :=
      DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root (hm' P)) x
    refine ⟨{ app := m, naturality := fun P Q f => SquareRootPoint.Hom.ext ?_
                (AddMonoidHom.ext fun x => (hr Q _).trans
                  (congrArg (SquareRootPoint.Hom.root f) (hr P x)).symm),
              isHomLift' := fun P => IsHomLift.of_fac' (SquareRootPoint.base M) _ _ _
                ((t ξ).w_obj P.point) ((congrArg W.p.map (hm P)).trans
                  (IsHomLift.fac' W.p (𝟙 (W.p.obj P.point)) (σ.toNatTrans.app P.point))) }, hm'⟩
    exact (congrArg (SquareRootPoint.Hom.point f ≫ ·) (hm Q)).trans
      ((σ.toNatTrans.naturality (SquareRootPoint.Hom.point f)).trans
        (congrArg (· ≫ (t ξ).map (SquareRootPoint.Hom.point f)) (hm P).symm))

end SatakeTheory.MainEquivalence

end
