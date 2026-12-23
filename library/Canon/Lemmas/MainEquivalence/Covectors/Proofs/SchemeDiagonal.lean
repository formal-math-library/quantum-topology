import Canon.Lemmas.MainEquivalence.Covectors.AffineDiagonal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.CoverCharts
import Canon.Lemmas.MainEquivalence.Covectors.SmoothLocal

/-!
# Separated schemes have affine diagonal

Affine schemes over a separated scheme have affine fibre products.  If a prestack has affine
diagonal, then its charts have smooth fibre products.

## Main results

* `DerivedGeometry.ClassicalPrestack.hasAffineDiagonal_scheme`: separated schemes.
* `DerivedGeometry.ClassicalPrestack.HasAffineDiagonal.haveSmoothCoproduct`: charts.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace DerivedGeometry.ClassicalPrestack

/-- **Separated schemes have affine diagonal.** -/
theorem hasAffineDiagonal_scheme {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    [IsSeparated X.hom] :
    (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)).HasAffineDiagonal := by
  intro a b
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).faithful
  change ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements at a b
  obtain ⟨A, x⟩ := a
  obtain ⟨B, y⟩ := b
  change (algSpec (CommRingCat.of k)).obj (op A) ⟶ X at x
  change (algSpec (CommRingCat.of k)).obj (op B) ⟶ X at y
  have sq : IsPullback (pullback.fst x y).left (pullback.snd x y).left x.left y.left :=
    (IsPullback.of_hasPullback x y).map (Over.forget _)
  have hx : IsAffineHom (x.left ≫ X.hom) := by
    rw [Over.w]
    exact inferInstanceAs (IsAffineHom (Spec.map _))
  have := IsAffineHom.of_comp x.left X.hom
  have h₁ : IsAffineHom (pullback.snd x y).left := MorphismProperty.of_isPullback sq ‹_›
  have : IsAffine ((algSpec (CommRingCat.of k)).obj (op B)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  have := isAffine_of_isAffineHom (pullback.snd x y).left
  obtain ⟨⟨C⟩, ⟨e⟩⟩ := essImage_algSpec.2 this
  obtain ⟨m, hm⟩ := (algSpec (CommRingCat.of k)).map_surjective (e.hom ≫ pullback.fst x y)
  obtain ⟨n, hn⟩ := (algSpec (CommRingCat.of k)).map_surjective (e.hom ≫ pullback.snd x y)
  have w : (algSpec (CommRingCat.of k)).map m ≫ x = (algSpec (CommRingCat.of k)).map n ≫ y := by
    rw [hm, hn, Category.assoc, Category.assoc, pullback.condition]
  let a : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements := ⟨A, x⟩
  let b : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements := ⟨B, y⟩
  let c : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements :=
    ⟨C, (algSpec (CommRingCat.of k)).map m ≫ x⟩
  let m' : a ⟶ c := CategoryOfElements.homMk _ _ m.unop rfl
  let n' : b ⟶ c := CategoryOfElements.homMk _ _ n.unop w.symm
  have h {z : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements} (f : a ⟶ z) (g : b ⟶ z) :
      ∃! t : c ⟶ z, m' ≫ t = f ∧ n' ≫ t = g := by
    obtain ⟨D, z⟩ := z
    change (algSpec (CommRingCat.of k)).obj (op D) ⟶ X at z
    have hf : (algSpec (CommRingCat.of k)).map f.val.op ≫ x = z := f.2
    have hg : (algSpec (CommRingCat.of k)).map g.val.op ≫ y = z := g.2
    obtain ⟨t, ht⟩ := (algSpec (CommRingCat.of k)).map_surjective
      (pullback.lift _ _ (hf.trans hg.symm) ≫ e.inv)
    have h₁ : m.unop ≫ t.unop = f.val := Quiver.Hom.op_inj
      ((algSpec (CommRingCat.of k)).map_injective (by
        rw [op_comp, Quiver.Hom.op_unop, Quiver.Hom.op_unop, Functor.map_comp, ht, hm,
          Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]))
    have h₂ : n.unop ≫ t.unop = g.val := Quiver.Hom.op_inj
      ((algSpec (CommRingCat.of k)).map_injective (by
        rw [op_comp, Quiver.Hom.op_unop, Quiver.Hom.op_unop, Functor.map_comp, ht, hn,
          Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]))
    refine ⟨CategoryOfElements.homMk _ _ t.unop ?_, ⟨CategoryOfElements.ext _ _ _ h₁,
      CategoryOfElements.ext _ _ _ h₂⟩, fun s ⟨h₃, h₄⟩ => CategoryOfElements.ext _ _ _ ?_⟩
    · change (algSpec (CommRingCat.of k)).map t ≫ (algSpec (CommRingCat.of k)).map m ≫ x = z
      rw [← Functor.map_comp_assoc, ← hf, ← h₁]
      rfl
    · have h₅ : m.unop ≫ s.val = f.val := congrArg Subtype.val h₃
      have h₆ : n.unop ≫ s.val = g.val := congrArg Subtype.val h₄
      refine Quiver.Hom.op_inj ((algSpec (CommRingCat.of k)).map_injective
        ((cancel_mono e.hom).1 (pullback.hom_ext ?_ ?_)))
      · rw [Category.assoc, Category.assoc, ← hm, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (fun r => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op r))
          (h₅.trans h₁.symm)
      · rw [Category.assoc, Category.assoc, ← hn, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (fun r => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op r))
          (h₆.trans h₂.symm)
  refine ⟨c, m', n', h, fun hA hB => ?_⟩
  change Algebra.FiniteType k A at hA
  change Algebra.FiniteType k B at hB
  have hft (D : CommAlgCat.{u} k) [Algebra.FiniteType k D] :
      LocallyOfFiniteType ((algSpec (CommRingCat.of k)).obj (op D)).hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2
      (inferInstanceAs (Algebra.FiniteType k D)))
  have hy : LocallyOfFiniteType (y.left ≫ X.hom) := by
    rw [Over.w]
    exact hft B
  have := locallyOfFiniteType_of_comp y.left X.hom
  have h₂ : LocallyOfFiniteType (pullback.fst x y).left :=
    MorphismProperty.of_isPullback sq.flip ‹_›
  have hC : LocallyOfFiniteType ((algSpec (CommRingCat.of k)).obj (op C)).hom := by
    have := hft A
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    rw [← Over.w (e.hom ≫ pullback.fst x y), Over.comp_left]
    infer_instance
  exact RingHom.finiteType_algebraMap.1 (HasRingHomProperty.Spec_iff.1 hC)

/-- **Charts of a prestack with affine diagonal** have smooth fibre products. -/
theorem HasAffineDiagonal.haveSmoothCoproduct {k : Type u} [Field k] {Y : ClassicalPrestack k}
    (hY : Y.HasAffineDiagonal) {a b : Y.obj} (ha : Y.HasInfinitesimalLifting a)
    (hb : Y.HasInfinitesimalLifting b) [Algebra.Smooth k (Y.p.obj a)]
    [Algebra.Smooth k (Y.p.obj b)] : HaveSmoothCoproduct a b := by
  obtain ⟨c, m, n, h, hc⟩ := hY a b
  have := hc inferInstance inferInstance
  exact ⟨c, m, n, h, SatakeTheory.CoarseFunctor.smooth_of_coproduct hb h,
    SatakeTheory.CoarseFunctor.smooth_of_coproduct ha fun f g => by
      simpa only [and_comm] using h g f⟩

end DerivedGeometry.ClassicalPrestack

end
