import Canon.Lemmas.Checks.InfinityCat.SymmetricMonoidalOperad
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs

/-!
# The tensor functor of a symmetric monoidal ∞-category

`SSet.TensorFunctor` reads the tensor product off a map to pointed finite sets by transport along
coCartesian edges.  It is the pointwise tensor product of the two projections, so a symmetric
monoidal ∞-category has one, and any two are naturally equivalent.

## Main results

* `Supplements.StablyMonoidal.nonempty_tensorFunctor`
* `Supplements.StablyMonoidal.areNaturallyEquivalent_tensor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace Supplements.StablyMonoidal

variable {O A : SSet.{u}} (p : O ⟶ finPointedNerve.{u})

/-- The inverse isomorphism sends the vertex `⟨n⟩` to the vertex `⟨n⟩`. -/
theorem nfinIso_inv_pt (n : ℕ) : nfinIso.{u}.inv.app _ (finStarVertex n) = NFin.pt n := by
  rw [← nfinIso_hom_pt, inv_hom_app]

/-- The underlying ∞-category as a simplicial subset. -/
def underlyingIso : underlyingCategory p ≅ (underlying (p ≫ nfinIso.inv) : SSet.{u}) where
  hom := Subcomplex.lift (underlyingι p) (range_le_fibre _ _ _ (by
    rw [← Category.assoc, pullback.condition, Category.assoc, const_comp, nfinIso_inv_pt,
      comp_const]))
  inv := pullback.lift (underlying (p ≫ nfinIso.inv)).ι (stdSimplex.isTerminalObj₀.from _) (by
    rw [← cancel_mono nfinIso.inv, Category.assoc, fibre_ι_comp, comp_const, const_comp,
      nfinIso_inv_pt])
  hom_inv_id := pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι, Category.id_comp])
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  inv_hom_id := by
    rw [← cancel_mono (underlying (p ≫ nfinIso.inv)).ι, Category.assoc, Subcomplex.lift_ι,
      pullback.lift_fst, Category.id_comp]

/-- The isomorphism carries the inclusion of the subset to that of the fibre. -/
theorem underlyingIso_hom_ι :
    (underlyingIso p).hom ≫ (underlying (p ≫ nfinIso.inv)).ι = underlyingι p := by
  rw [underlyingIso, Subcomplex.lift_ι]

/-- The two notions of transport along an edge of pointed finite sets agree. -/
theorem isCocartesianTransport_iff {g : finPointedNerve.{u} _⦋1⦌} {g' : NFin.{u} _⦋1⦌}
    (hg : nfinIso.hom.app _ g' = g) {F₀ F₁ : A ⟶ O} {H : A ⊗ Δ[1] ⟶ O} :
    IsCocartesianTransport p g F₀ F₁ H ↔ ι₀ ≫ H = F₀ ∧ ι₁ ≫ H = F₁ ∧
      IsCoCartesianTransformation (p ≫ nfinIso.inv) g' H := by
  have w : (Iso.refl O).hom ≫ p = (p ≫ nfinIso.inv) ≫ nfinIso.hom := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]; exact Category.id_comp _
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_
    (forall_congr' fun k => ⟨isCoCartesianEdge_of_iso (Iso.refl O) nfinIso w,
      isCocartesianEdge_of_iso (Iso.refl O) nfinIso w⟩)
  have e : SSet.yonedaEquiv.symm g ≫ nfinIso.inv = SSet.yonedaEquiv.symm g' := by
    rw [← hg, SSet.yonedaEquiv_symm_comp, inv_hom_app]
  rw [← cancel_mono nfinIso.inv, Category.assoc, Category.assoc, e]

/-- The isomorphism sends the fold `⟨n⟩ → ⟨1⟩` to the fold. -/
theorem nfinIso_hom_fold (n : ℕ) : nfinIso.{u}.hom.app _ (NFin.fold n).edge =
    finStarEdge (FinPointed.ofPartial (m := n) (n := 1) fun _ => some 0) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl rfl)

variable {p}

/-- A tensor functor is the pointwise tensor product of the two projections. -/
theorem exists_isPointwiseTensorOf (T : TensorFunctor p) :
    ∃ r t, IsPointwiseTensorOf (p ≫ nfinIso.inv)
      ![fst _ _ ≫ (underlyingIso p).hom, snd _ _ ≫ (underlyingIso p).hom] T.pair r
      (T.tensor ≫ (underlyingIso p).hom) t := by
  obtain ⟨H₀, h₀⟩ := T.transport_fst
  obtain ⟨H₁, h₁⟩ := T.transport_snd
  obtain ⟨H, h⟩ := T.transport_tensor
  rw [isCocartesianTransport_iff p (nfinIso_hom_rho 2 0)] at h₀
  rw [isCocartesianTransport_iff p (nfinIso_hom_rho 2 1)] at h₁
  rw [isCocartesianTransport_iff p (nfinIso_hom_fold 2)] at h
  refine ⟨![H₀, H₁], H, ⟨?_, ?_, ?_, ?_⟩, ⟨h.1, ?_, h.2.2.1⟩, h.2.2⟩
  · rw [← h.1, Category.assoc, h.2.2.1, ← Category.assoc, ι₀_snd, const_comp,
      yonedaEquiv_symm_app_zero, (NFin.fold 2).src_eq]
  · exact Fin.forall_fin_two.2 ⟨h₀.1, h₁.1⟩
  · refine Fin.forall_fin_two.2 ⟨h₀.2.1.trans ?_, h₁.2.1.trans ?_⟩ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Category.assoc, underlyingIso_hom_ι]
  · exact Fin.forall_fin_two.2 ⟨h₀.2.2, h₁.2.2⟩
  · rw [h.2.1, Category.assoc, underlyingIso_hom_ι]

/-- A symmetric monoidal ∞-category over the other nerve of pointed finite sets. -/
theorem isSymmetricMonoidal (hp : IsSymmetricMonoidalInfinityCategory p) :
    IsSymmetricMonoidal (p ≫ nfinIso.inv) :=
  Checks.SymmetricMonoidalOperad.isSymmetricMonoidal_iff.2 (by
    rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- **Any two tensor functors of a symmetric monoidal ∞-category are naturally equivalent.** -/
theorem areNaturallyEquivalent_tensor (hp : IsSymmetricMonoidalInfinityCategory p)
    (T T' : TensorFunctor p) : AreNaturallyEquivalent T.tensor T'.tensor := by
  have := isSymmetricMonoidal hp
  obtain ⟨r, t, h⟩ := exists_isPointwiseTensorOf T
  obtain ⟨r', t', h'⟩ := exists_isPointwiseTensorOf T'
  have := this.isCoCartesianFibration.1
  have : Quasicategory (underlying (p ≫ nfinIso.inv) : SSet.{u}) := quasicategory_fibre _ _
  have e := (h.areNaturallyEquivalent h' fun _ => areNaturallyEquivalent_refl _).comp_right
    (underlyingIso p).inv
  simpa using e

/-- **A symmetric monoidal ∞-category has a tensor functor.** -/
theorem nonempty_tensorFunctor (hp : IsSymmetricMonoidalInfinityCategory p) :
    Nonempty (TensorFunctor p) := by
  have hq := isSymmetricMonoidal hp
  obtain ⟨x, r, h⟩ := SatakeTheory.exists_tupleTransports (p ≫ nfinIso.inv)
    ![fst _ _ ≫ (underlyingIso p).hom, snd _ _ ≫ (underlyingIso p).hom]
  obtain ⟨b, t, ht⟩ := SatakeTheory.exists_isTransport hq.isCoCartesianFibration (NFin.fold 2) x
  refine ⟨⟨x ≫ (fibre _ _).ι, b ≫ (underlyingIso p).inv, ⟨r 0, ?_⟩, ⟨r 1, ?_⟩, ⟨t, ?_⟩⟩⟩
  · rw [isCocartesianTransport_iff p (nfinIso_hom_rho 2 0)]
    exact ⟨(h 0).2.1, (h 0).2.2.trans (by simp [underlyingIso_hom_ι]), (h 0).1⟩
  · rw [isCocartesianTransport_iff p (nfinIso_hom_rho 2 1)]
    exact ⟨(h 1).2.1, (h 1).2.2.trans (by simp [underlyingIso_hom_ι]), (h 1).1⟩
  · rw [isCocartesianTransport_iff p (nfinIso_hom_fold 2)]
    exact ⟨ht.2.1, ht.2.2.trans (by simp [← underlyingIso_hom_ι]), ht.1⟩

end Supplements.StablyMonoidal
