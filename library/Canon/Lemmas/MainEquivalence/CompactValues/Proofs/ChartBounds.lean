import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.StepHomology
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.StepVanishing
import Canon.Lemmas.MainEquivalence.PrincipalSteps.Proofs.BundleBound

/-!
# Truncations are left exact up to a shift on each chart

Let the half-twisted crystals that vanish on an open part be the upper half of a t-structure.  The
open part meets a smooth chart in finitely many principal open sets, so what the truncation splits
off is bounded below on the chart, up to the number of these sets.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_isZero_stepHomology`
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated Triangulated
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {L : StackLine X} {U : ObjectProperty (squareRootGerbe L).obj}

/-- **On each chart truncations are left exact up to a shift.** -/
theorem exists_forall_isZero_stepHomology (hU : (squareRootGerbe L).IsOpenPart U)
    {t τ : TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
    (hτ : ∀ n F, τ.ge n F ↔ ZeroOver {a | U a} ((ofHalfTwisted L).obj F))
    (ht : IsReadOn t fun w => ofHalfTwisted L ⋙ chartHomology w) (w : Chart (squareRootGerbe L))
    (hw : ∀ x : (squareRootGerbe L).obj, ∃ (b : (squareRootGerbe L).obj) (m : x ⟶ b) (n : w.1 ⟶ b),
      ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : (squareRootGerbe L).obj} (f : x ⟶ y) (g : w.1 ⟶ y),
          ∃! s : b ⟶ y, m ≫ s = f ∧ n ≫ s = g) :
    ∃ r : ℕ, ∀ n F, t.ge n F → ∀ j < n - r, IsZero ((stepHomology τ w).obj (F⟦j⟧)) := by
  have := w.2.1
  have : IsNoetherianRing ((squareRootGerbe L).p.obj w.1) := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨I, hI⟩ := hU.exists_ideal w.1
  obtain ⟨r, f, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
  have h₀ (n : ℤ) : τ.ge n = τ.ge 0 := by
    ext F
    exact (hτ n F).trans (hτ 0 F).symm
  have := isTriangulated_ge_zero h₀
  refine ⟨r, fun n F hF j hj => ?_⟩
  have hF' (v : Chart (squareRootGerbe L)) (m : ℤ) (hm : m < n - j) :
      IsZero ((ofHalfTwisted L ⋙ chartHomology v).obj (F⟦j⟧⟦m⟧)) :=
    ((ht.ge_iff n F).1 hF v (j + m) (by lia)).of_iso
      ((ofHalfTwisted L ⋙ chartHomology v).mapIso ((shiftFunctorAdd _ j m).app F).symm)
  let Y := (τ.truncLE 0).obj (F⟦j⟧)
  let Z := (τ.truncGE 1).obj (F⟦j⟧)
  have hT := τ.triangleLEGE_distinguished 0 1 rfl (F⟦j⟧)
  have hZ : τ.ge 0 Z := h₀ 1 ▸ (τ.isGE_truncGE_obj _ 1 1 le_rfl).ge
  have hY : IsCarriedBy (restrictPointsι (squareRootGerbe L) (differencePart ⊥ U)
      (differencePart_of_hom hU.of_hom)) ((ofHalfTwisted L).obj Y) := fun N hN f => by
    refine eq_zero_of_halfTwisted L (O := {a | U a}) (fun W hW g => ?_) (fun y hy =>
      (isZero_pullback_iff _ _).1 hN y ⟨⟨_, ⟨fun _ _ _ h => h, hy⟩⟩, rfl⟩) f
    have : τ.IsGE W 1 := ⟨(hτ 1 W).2 hW⟩
    have := τ.isLE_truncLE_obj (F⟦j⟧) 0 0 le_rfl
    exact τ.zero g 0 1
  have e (v : Chart (squareRootGerbe L)) (m : ℤ) :=
    (chartHomology v).mapIso (((ofHalfTwisted L).commShiftIso m).app Y)
  have h₁ := isZero_chartModule_of_away hU.of_hom hY w.2.2 hw (f := f) (c := n - j) (m := 1)
    (fun y g i hi => (hI y g).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _
      (Ideal.subset_span ⟨i, rfl⟩)) hi)) (fun y g hy => (hI y g).1 hy.2)
    (fun v hv hv' hUv m hm => ?_) (by lia)
  · have h₂ := ((isZero_chartHomology_iff w.1 w.2.2 _).2 h₁).of_iso (e w 1)
    exact ((ofHalfTwisted L ⋙ chartHomology w).map_distinguished_exact _
      (rot_of_distTriang _ hT)).isZero_of_both_zeros
        (((ht.ge_iff n F).1 hF w j (by lia)).eq_of_src _ _) (h₂.eq_of_tgt _ _)
  · let v' : Chart (squareRootGerbe L) := ⟨v, hv, hv'⟩
    have hz (m : ℤ) : IsZero ((ofHalfTwisted L ⋙ chartHomology v').obj (Z⟦m⟧)) :=
      isZero_chartHomology_of_zeroOver hU ((hτ 0 _).1 ((τ.ge 0).le_shift m _ hZ)) hUv
    have h := isIso_map_mor₁ (ofHalfTwisted L ⋙ chartHomology v') hT (hz (m - 1)) (hz m)
    exact (isZero_chartHomology_iff v hv' _).1 (((hF' v' m hm).of_iso
      (@asIso _ _ _ _ _ h)).of_iso (e v' m).symm)

end SatakeTheory.MainEquivalence

end
