import Canon.Lemmas.SatakeTheory.MainEquivalence.ChartImages.Proofs.ChartFunctors

/-!
# Direct images of half-twisted crystals

Every crystal on the gerbe of square roots has a half-twisted summand through which all maps from
half-twisted crystals factor.  For the direct image of a crystal on a chart this summand is the
direct image among half-twisted crystals.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_retract_directImage`: the summand.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

/-- Let `M` represent the maps to `K` after `R`, let `F` be fully faithful, and let an object from
the source of `F` be a summand of `M` through which all maps from such objects factor.  Then the
value at `K` of a right adjoint of `F ⋙ R` is a summand of `M`. -/
private theorem nonempty_retract_of_summand {C D E : Type*} [Category C] [Category D] [Category E]
    {F : C ⥤ D} [F.Full] [F.Faithful] {R : D ⥤ E} {g : E ⥤ C} (adj : F ⋙ R ⊣ g) {K : E} {M : D}
    (ε : R.obj M ⟶ K) (hε : ∀ Q, Function.Surjective fun φ : Q ⟶ M => R.map φ ≫ ε) {N : C}
    (r : Retract (F.obj N) M) (hr : ∀ (Q : C) (f : F.obj Q ⟶ M), (f ≫ r.r) ≫ r.i = f) :
    Nonempty (Retract (F.obj (g.obj K)) M) := by
  obtain ⟨i, hi⟩ := hε (F.obj (g.obj K)) (adj.counit.app K)
  set h : N ⟶ g.obj K := adj.homEquiv N K (R.map r.i ≫ ε) with hh
  have hR : R.map (F.map h) ≫ adj.counit.app K = R.map r.i ≫ ε := by
    have := (adj.homEquiv_counit (g := h)).symm
    rwa [hh, Equiv.symm_apply_apply] at this
  refine ⟨⟨i, r.r ≫ F.map h, ?_⟩⟩
  obtain ⟨e, he⟩ := F.map_surjective (i ≫ r.r ≫ F.map h)
  rw [← he, ← F.map_id]
  congr 1
  apply (adj.homEquiv _ _).symm.injective
  rw [adj.homEquiv_counit, adj.homEquiv_counit]
  show R.map (F.map e) ≫ _ = R.map (F.map (𝟙 _)) ≫ _
  rw [he, F.map_id, R.map_id, Category.id_comp, R.map_comp, R.map_comp, Category.assoc,
    Category.assoc, hR, ← R.map_comp_assoc, ← R.map_comp_assoc, hr]
  exact hi

variable {k : Type u} [Field k] [CharZero k] {V : ClassicalPrestack k} {L : StackLine V}

/-- **Half-twisted direct images** are summands of direct images of crystals on the gerbe. -/
theorem nonempty_retract_directImage {w : (squareRootGerbe L).obj}
    {g : PointCrystals w ⥤ HoHalfTwisted L} (adj : onChart L w ⊣ g) {K : PointCrystals w}
    {M : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)}
    (ε : (chartRestriction w).obj M ⟶ K)
    (hε : ∀ Q, Function.Bijective fun φ : Q ⟶ M => (chartRestriction w).map φ ≫ ε) :
    Nonempty (Retract ((onGerbe L).obj (g.obj K)) M) := by
  have := (isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  obtain ⟨hE, hE'⟩ : (onGerbe L).Full ∧ (onGerbe L).Faithful :=
    OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨G, r, hG, h⟩ := exists_halfTwisted_summand L M.as.as
  exact nonempty_retract_of_summand adj ε (fun Q => (hε Q).2) (N := SSet.hoObj ⟨G, hG⟩) r
    fun Q => (h Q.as.as.1 Q.as.as.2).1

end SatakeTheory.MainEquivalence

end
