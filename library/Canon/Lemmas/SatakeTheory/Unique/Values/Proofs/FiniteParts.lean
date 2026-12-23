import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.EvaluationHomology
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.CrystalBounds
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.Gluing
import Canon.Lemmas.SatakeTheory.Unique.Values.FiniteParts

/-!
# Coproducts of perverse crystals are seen on finite parts

Consider crystals without maps to crystals with a bound at smooth charts.  A family of maps between
them to one of them, `B`, exhibits `B` as their coproduct as soon as, at each smooth chart,
arbitrarily large finite parts of the family have a cone with this bound there.  For then the cone
of the whole coproduct has this bound, as homology at a chart commutes with coproducts.

## Main results

* `SatakeTheory.exists_isColimit_of_finiteParts`.
-/

universe u

open CategoryTheory Limits Pretriangulated Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement
open Triangulated.CompactLocalizing (proj)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}

instance : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh P.deRham)) :=
  have := (isStableCategory_qcoh P.deRham).quasicategory
  DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh P.deRham)

/-- The vanishing of a value is that of a homological functor whose elements at coproducts are
supported on finitely many summands. -/
theorem exists_finitelySupported_valueVanishes (z : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ H : StableHomotopy (isStableCategory_qcoh P.deRham) ⥤ AddCommGrpCat.{u + 1},
      H.IsHomological ∧
      (∀ (A : StableHomotopy (isStableCategory_qcoh P.deRham)) (n : ℤ),
        ValueVanishes P A.as.as z n ↔ IsZero (H.obj (A⟦-n⟧))) ∧
      ∀ (J : Type u) (Y : J → StableHomotopy (isStableCategory_qcoh P.deRham)) (x : H.obj (∐ Y)),
        ∃ s : Finset J, x = ∑ i ∈ s, H.map (proj Y i ≫ Sigma.ι Y i) x := by
  have hC := isStableCategory_qcoh P.deRham
  have hM := isStableCategory_underlying_modProj (v := (dgPoints.algebra P.deRham).app _ z)
  have hcM : SSet.IsCocomplete.{u}
      (underlying (modProj ((dgPoints.algebra P.deRham).app _ z)) : SSet.{u + 1}) := by
    obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra P.deRham).app _ z = algebraVertex R :=
      ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
    rw [hR]
    exact fun K hK p => moduleCategory_exists_isColimitCocone R K hK p
  have := hC.quasicategory
  have := hM.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  let := hoPreadditive hM
  let := suspensionHasShift hM
  have := hasZeroObject_hoFunctor hM.exists_zero
  have := additive_shiftFunctor_hoFunctor hM
  let := cofiberPretriangulated hM (suspensionShiftIso hM)
  have : HasCoproducts.{u} (hoFunctor.obj (QCoh P.deRham : SSet.{u + 1})) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh P.deRham)
  obtain ⟨H, hH, hv, hs, -⟩ := exists_evaluationHomology (Z := P.deRham) (y := z)
    (suspensionShiftIso hC) (fun _ => Iff.rfl) (suspensionShiftIso hM) (fun _ => Iff.rfl) hC
    (isCocomplete_qcoh P.deRham) hM hcM (preservesSmallColimits_underlyingEvaluation P.deRham z)
  refine ⟨H, hH, fun A n => ?_, hs⟩
  have hval (F : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌) : ValueVanishes P F z n ↔
      ∀ a, ((valueTuple P.deRham F z).obj a).toDGModule.HomologyVanishes n := by
    unfold ValueVanishes
    rw [LanglandsTheory.tupleOf_sectionValue]
  have h := hv A.as.as (-n)
  rw [neg_neg] at h
  exact (hval _).trans h.symm

/-- **Coproducts of perverse crystals are seen on finite parts.** -/
theorem exists_isColimit_of_finiteParts [IsAlgClosed k] {J : Type u}
    {T : J → StableHomotopy (isStableCategory_qcoh P.deRham)}
    {B : StableHomotopy (isStableCategory_qcoh P.deRham)} (φ : ∀ j, T j ⟶ B) {s : ℤ}
    (hT : ∀ j K, HasChartBound P s K → Subsingleton (T j ⟶ hoObj K))
    (hB : ∀ K, HasChartBound P s K → Subsingleton (B ⟶ hoObj K))
    (h : ∀ d z, IsSmoothQuasiFiniteChart P d z → ∀ r : Finset J, ∃ t, r ⊆ t ∧
      ∀ (C D : StableHomotopy (isStableCategory_qcoh P.deRham)) (c : ∀ j : t, T j ⟶ C) (ψ : C ⟶ B)
        (g : B ⟶ D) (δ : D ⟶ C⟦(1 : ℤ)⟧), Nonempty (IsColimit (Cofan.mk C c)) →
          (∀ j, c j ≫ ψ = φ j) → Triangle.mk ψ g δ ∈ distTriang _ →
            ∀ n : ℤ, s - d < n → ValueVanishes P D.as.as z n) :
    Nonempty (IsColimit (Cofan.mk B φ)) := by
  obtain ⟨D, g, δ, hD⟩ := distinguished_cocone_triangle (Sigma.desc φ)
  have hDv : HasChartBound P s D.as.as := fun d z hz n hn => by
    obtain ⟨H, _, hv, hs⟩ := exists_finitelySupported_valueVanishes (P := P) z
    refine (hv D n).2 (isZero_map_shift_of_finiteParts H (hs J) φ hD (-n) fun r => ?_)
    obtain ⟨t, hst, ht⟩ := h d z hz r
    exact ⟨t, hst, fun C' D' c ψ g' δ' hc hcψ hT' =>
      (hv D' n).1 (ht C' D' c ψ g' δ' hc hcψ hT' n hn)⟩
  have hg : g = 0 := (hB _ hDv).elim _ _
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₃ _ hD (𝟙 D) ((Category.comp_id g).trans hg)
  have hDs : HasChartBound P s (D⟦(-1 : ℤ)⟧).as.as :=
    ((chartBounded.shift_iff (-1)).2 hDv).mono (by lia)
  have hr0 : r = 0 := (shiftFunctor _ (-1 : ℤ)).map_injective
    ((cancel_epi (shiftShiftNeg (∐ T) (1 : ℤ)).inv).1 (Sigma.hom_ext _ _ fun j =>
      (hT j _ hDs).elim _ _))
  have hDz : IsZero D := (IsZero.iff_id_eq_zero _).2 (hr.trans ((congrArg _ hr0).trans comp_zero))
  have : IsIso (Sigma.desc (Cofan.mk B φ).inj) := (Triangle.isZero₃_iff_isIso₁ _ hD).1 hDz
  exact ⟨Cofan.isColimitOfIsIsoSigmaDesc _⟩

end SatakeTheory
