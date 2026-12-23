import Canon.Lemmas.DerivedGeometry.SmoothPointLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeDegrees

/-!
# Degrees of crystals that are given by modifications

A crystal that is locally the tensor product of inverse images of crystals in degrees at most `n`
and `m` is in degrees at most `n + m`.  The degrees of a crystal on a scheme are read on open
subschemes.

## Main results

* `SatakeTheory.Transforms.IsModified.isLE`: crystals that are given by modifications.
* `SatakeTheory.Transforms.Crystals.isLE_of_forall_isOpenImmersion`: open subschemes.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open AlgebraicGeometry (Spec algSpec IsOpenImmersion)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {W E : ClassicalPrestack k}

namespace Crystals

/-- The degrees of a crystal at a point are those of its restriction to the point. -/
theorem isLE_pointComplex_of_pointPrestack {w : E.obj} [Algebra.Smooth k (E.p.obj w)]
    {M : Crystals E} {n : ℤ} (h : ((Crystals.pull (pointPrestack w)).obj M).IsLE n) :
    ((pointComplex w).obj M).IsLE n := by
  obtain ⟨j⟩ := nonempty_affineComplex_pointPrestack w
  obtain ⟨l⟩ := nonempty_chartComplex_universalPoint (E.p.obj w)
  have : Algebra.Smooth k ((affinePoints (E.p.obj w)).p.obj (universalPoint _)) := ‹_›
  exact (h (universalPoint _)).of_iso (l.app _ ≪≫ j.symm.app M)

/-- The degrees of a crystal at the image of a point are those of its restriction. -/
theorem isLE_pointComplex_of_atPoint (F : W.toBasedCategory ⥤ᵇ E.toBasedCategory) {w : W.obj}
    [Algebra.Smooth k (E.p.obj (F.obj w))] {M : Crystals E} {n : ℤ}
    (h : ((atPoint F w).obj M).IsLE n) : ((pointComplex (F.obj w)).obj M).IsLE n := by
  obtain ⟨m, hm⟩ := exists_hom_pointPrestack (F.obj w) (universalPoint (E.p.obj (F.obj w)))
  obtain ⟨i⟩ := nonempty_pull_iso_atPoint (pointPrestack (F.obj w)) F m
    (φ := eqToHom (F.w_obj w).symm) (hm.trans ((universalHom_universalPoint _).trans
      ((eqToHom_trans _ _).trans (eqToHom_refl _ _)).symm))
  exact isLE_pointComplex_of_pointPrestack
    ((h.pull (affineMap (eqToHom (F.w_obj w).symm))).of_iso (i.symm.app M))

/-- Degrees of crystals whose product with an invertible crystal is bounded. -/
theorem IsLE.of_tensor {D D' M : Crystals E} (i : D ⊗ D' ≅ 𝟙_ _) {a n : ℤ} (hD : D'.IsLE a)
    (hM : (D ⊗ M).IsLE n) : M.IsLE (a + n) :=
  (hD.tensor hM).of_iso ((α_ _ _ _).symm ≪≫ ((β_ _ _ ≪≫ i) ⊗ᵢ Iso.refl M) ≪≫ λ_ M)

/-- Degrees of summands of finite sums. -/
theorem IsLE.of_sum_eq_id {J : Type*} [Fintype J] {M : Crystals E} {N : J → Crystals E}
    {π : ∀ j, M ⟶ N j} {ι : ∀ j, N j ⟶ M} (h : ∑ j, π j ≫ ι j = 𝟙 M) {n : ℤ}
    (hN : ∀ j, (N j).IsLE n) : M.IsLE n := fun w _ => by
  refine (DerivedCategory.isLE_iff _ n).2 fun i hi => ?_
  let G := toStable E ⋙ CoarseFunctor.Joint.chartCohomology w i
  refine (Limits.IsZero.iff_id_eq_zero (G.obj M)).2 ?_
  rw [← G.map_id, ← h, G.map_sum]
  have h0 (j : J) : Limits.IsZero (G.obj (N j)) := (DerivedCategory.isLE_iff _ n).1 (hN j w) i hi
  exact Finset.sum_eq_zero fun j _ => by
    rw [G.map_comp, (h0 j).eq_zero_of_tgt (G.map (π j)), Limits.zero_comp]

/-- **Degrees are read on open subschemes.** -/
theorem isLE_of_forall_isOpenImmersion {Y : Over (Spec (.of k))} {M : Crystals (schemePoints Y)}
    {n : ℤ} (h : ∀ y : Y.left, ∃ (Z : Over (Spec (.of k))) (j : Z ⟶ Y) (_ : IsOpenImmersion j.left),
      y ∈ Set.range j.left ∧ ((Crystals.pull (schemeMap j)).obj M).IsLE n) : M.IsLE n := by
  rintro ⟨A, τ⟩ hA
  refine isLE_pointComplex_of_cover fun p => ?_
  change (algSpec (.of k)).obj (op A) ⟶ Y at τ
  change PrimeSpectrum A at p
  obtain ⟨Z, j, _, hj, hM⟩ := h (τ.left p)
  obtain ⟨⟨B, τ'⟩, m, hm, hp, hB⟩ := (schemePoints Y).exists_smooth_away ⟨A, τ⟩
    (U := τ.left ⁻¹' Set.range j.left) (j.left.isOpenEmbedding.isOpen_range.preimage
      τ.left.continuous) (p := p) hj
  change (algSpec (.of k)).obj (op B) ⟶ Y at τ'
  have : Algebra.Smooth k ((schemePoints Y).p.obj ⟨B, τ'⟩) := smooth_of_smooth_map hm
  have : Algebra.Smooth k B := this
  refine ⟨⟨B, τ'⟩, m, ‹_›, hm, hp, ?_⟩
  have h1 : (algSpec (.of k)).map m.1.op ≫ τ = τ' := m.2
  have h2 : Set.range τ'.left ⊆ Set.range j.left := by
    rw [← h1]
    rintro _ ⟨q, rfl⟩
    exact hB ⟨q, rfl⟩
  let g : (algSpec (.of k)).obj (op B) ⟶ Z :=
    Over.homMk (IsOpenImmersion.lift j.left τ'.left h2) (by
      rw [← Over.w j, IsOpenImmersion.lift_fac_assoc, Over.w τ'])
  have hg : g ≫ j = τ' := Over.OverMorphism.ext (IsOpenImmersion.lift_fac j.left τ'.left h2)
  refine (isLE_pointComplex_schemePoint_iff τ').2 ?_
  rw [← hg, ← schemeMap_comp, Crystals.pull_comp]
  exact hM.pull _

end Crystals

variable {X Y B : ClassicalPrestack k} {A : Type u} [CommRing A] [Algebra k A] {N : Crystals B}
  {P : Crystals E} {r : W.toBasedCategory ⥤ᵇ E.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory} {q : W.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {K : Crystals Y} {ν : A →ₐ[k] End N} {π : A →ₐ[k] End P}

/-- **Degrees of crystals that are given by modifications.** -/
theorem IsModified.isLE (h : IsModified r t q K ν π) {n m : ℤ} (hK : K.IsLE n) (hN : N.IsLE m) :
    P.IsLE (n + m) := fun e _ => Crystals.isLE_pointComplex_of_cover fun p => by
  obtain ⟨w, f, hf, hp, i, -⟩ := h.exists_iso e inferInstance p
  have := smooth_of_smooth_map hf
  exact ⟨r.obj w, f, this, hf, hp, Crystals.isLE_pointComplex_of_atPoint r
    (((hK.pull _).tensor (hN.pull _)).of_iso i.symm)⟩

end SatakeTheory.Transforms

end
