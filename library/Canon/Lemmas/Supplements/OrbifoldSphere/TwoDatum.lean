/-
The 3-sphere in the orbifold by the functions on the group of order two.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.GroupDatum
import Canon.Lemmas.DefectTQFT.Orbifold.PointedRibbonisation
import Canon.Lemmas.FurtherTheory.FRSCorrelator.ClosedNetwork
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereDrawing
import Canon.Lemmas.FurtherTheory.Orbifold.GroupWeights
import Canon.Lemmas.Supplements.OrbifoldSphere.Count
import Canon.Lemmas.Supplements.OrbifoldSphere.Ribbonised
import Canon.Lemmas.Supplements.StateSum.OneColour

/-!
# The 3-sphere in the orbifold by the group of order two

A Reshetikhin–Turaev theory on the finite matrices gives the foam of the group of order two, dual to
the boundary of the 4-simplex, half of the number of the 3-sphere.

## Main results

* `Supplements.exists_map_sphere_twoDatum`.
-/

open BordismB CategoryTheory DGGPR RibbonGraphB Set
open DefectTQFT DefectTQFT.RelationModel DefectTQFT.SphereDual DefectTQFT.SpecialOrbifoldDatum

noncomputable section

namespace Supplements

attribute [local instance] braided rightRigid

/-- The lines and points of the foam of the group of order two as a colouring. -/
theorem exists_colouring_twoDatum : ∃ K : (graph (coloured fun _ => some twoLine)).Colouring HMat,
    (∀ r, K.ribbon r = twoLine) ∧
      ∀ c, Arrow.mk (K.coupon c) = twoDatum.pointLabel SphereModel.bordism (cell c) := by
  have h : ∀ s, ∃ f : tensorList (((legFaces (SphereModel.bordism.sign s) false).map
      s.face).filterMap fun _ => some twoLine) ⟶ tensorList (((legFaces
        (SphereModel.bordism.sign s) true).map s.face).filterMap fun _ => some twoLine),
      Arrow.mk f = twoDatum.pointLabel SphereModel.bordism s := fun s => by
    unfold pointLabel
    rcases Int.units_eq_one_or (SphereModel.bordism.sign s) with h | h <;> rw [h]
    exacts [⟨twoDatum.alpha, rfl⟩, ⟨twoDatum.alphaBar, rfl⟩]
  choose f hf using h
  obtain ⟨K, hK, hc⟩ := exists_colouring _ f
  exact ⟨K, fun r => congrFun hK r, fun c => (hc c).trans (hf _)⟩

theorem pointLabel_cell (c : Fin 5) :
    twoDatum.pointLabel SphereModel.bordism (cell c) = Arrow.mk (pointEntry c) := by
  rw [pointLabel, sign_cell, pointEntry, apply_ite Arrow.mk]
  rfl

/-- **The value of the lines and points of the foam.** -/
theorem presentedVal_twoDatum {I : Finset (Fin 10)} (hI : ∀ r, r ∈ I)
    {K : (graph I).Colouring HMat} (hK : ∀ r, K.ribbon r = twoLine)
    (hc : ∀ c, Arrow.mk (K.coupon c) = twoDatum.pointLabel SphereModel.bordism (cell c)) :
    (diagram K).presentedVal isRibbon_refl Boundary.isCentred_empty Boundary.isCentred_empty =
      (16 : ℂ) • 𝟙 _ := by
  let e : Fin I.card ≃ Fin 10 := Equiv.ofBijective (I.orderEmbOfFin rfl)
    ⟨(I.orderEmbOfFin rfl).injective, fun r => by
      have h : r ∈ range (I.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hI r
      exact h⟩
  let p : Fin 5 → Bool → Fin I.card × Fin I.card := fun c top =>
    (e.symm (ports c top).headI, e.symm (ports c top).tail.headI)
  have hp : ∀ c top, ((graph I).legs c top).map Prod.fst = [(p c top).1, (p c top).2] :=
    fun c top => by
      have h := congrArg (List.map fun b => e.symm b.1) (map_legs (I := I) c top)
      rw [List.filter_eq_self.2 fun r _ => decide_eq_true (hI r), List.map_map, List.map_map] at h
      refine ((List.map_congr_left fun b _ => (e.symm_apply_apply b.1).symm).trans h).trans ?_
      rw [(by decide : ∀ c top, ports c top = [(ports c top).headI, (ports c top).tail.headI])
        c top]
      rfl
  rw [Diagram.presentedVal_eq_val _ _ _ fun _ => rfl,
    StateSum.val_eq_of_colour (D := diagram K) (fun _ => rfl) hK (g := pointEntry) (fun c => ?_)
      (p := p) hp fun c top b hb => ?_]
  · refine congrArg (· • 𝟙 _) (Eq.trans ?_ sum_prod_pointEntry)
    exact Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ fun _ => rfl
  · exact (hc c).trans (pointLabel_cell c)
  · have h := (mem_legs_iff.1 hb).2
    change ((b.2 == true) == !top) = true
    rw [h]
    cases top <;> rfl

/-- The five regions of the foam have the weight `1 / 32`. -/
theorem volumeFactor_twoDatum : twoDatum.volumeFactor SphereModel.bordism = 32⁻¹ := by
  have h : ∑ v, dualWeight SphereModel.bordism {v} = 10 :=
    (Finset.sum_congr rfl fun v _ => SpecialDatumSanity.dualWeight_sphere {v}).trans
      (by simp; rfl)
  rw [volumeFactor, h, show 10 = 2 * 5 from rfl, pow_mul, Units.val_pow_eq_pow_val,
    FurtherTheory.phi_two_sq]
  norm_num

/-- **The 3-sphere in the orbifold by the group of order two.**  The foam dual to the boundary of
the 4-simplex has a ribbonisation to which every theory gives half of the number of the 3-sphere. -/
theorem exists_map_sphere_twoDatum {r : ℂ} (Z : RTTheory ℂ (Iso.refl (𝟭 HMat)) r)
    (A A' : Set (MarkedPoint HMat ExtendedSurface.empty.surface)) :
    ∃ G : CobordismGraph (S := emptySurface A) (S' := emptySurface A') (BordismB.sphere 2),
      twoDatum.IsRibbonisation (R := emptySurface A) (R' := emptySurface A') SphereModel.bordism
        (fun _ => ⟨twoDatum.T, twoDatum.bimodule⟩) (twoDatum.discLabel SphereModel.bordism)
        (twoDatum.pointLabel SphereModel.bordism) G ∧
      ∀ (h : (DecoratedSurface.empty : DecoratedSurface HMat) = emptySurface A)
        (h' : (DecoratedSurface.empty : DecoratedSurface HMat) = emptySurface A'),
        twoDatum.volumeFactor SphereModel.bordism • (Z.unit.hom ≫ eqToHom (congrArg Z.obj h) ≫
          Z.map (⟨BordismB.sphere 2, G, 0⟩ :
            DecoratedCobordism (emptySurface A) (emptySurface A')) ≫
              eqToHom (congrArg Z.obj h'.symm) ≫ Z.unit.inv) = (2 * r)⁻¹ • 𝟙 _ := by
  obtain ⟨K, hK, hc⟩ := exists_colouring_twoDatum
  have hI : ∀ r, r ∈ coloured (C := HMat) fun _ => some twoLine := fun r =>
    (mem_coloured _).2 rfl
  obtain ⟨T, hT, hv⟩ := exists_isRibbonisation_presentedVal_eq twoDatum isRibbon_refl A A'
    (m := fun _ => ⟨twoDatum.T, twoDatum.bimodule⟩) hI K hK hc
  refine ⟨inSphere A A' T, ?_, fun h h' => ?_⟩
  · rwa [show twoDatum.discLabel SphereModel.bordism = fun _ => 𝟙 twoDatum.A from
      funext fun _ => one_pow (M := End twoAlg) _]
  · obtain ⟨E, hP, hE⟩ := FurtherTheory.FRSCorrelator.exists_isPresentedBy isRibbon_refl
      (hv.trans (presentedVal_twoDatum hI hK hc))
    have he : ∀ B : Set (MarkedPoint HMat ExtendedSurface.empty.surface), B = ∅ := fun B =>
      eq_empty_of_forall_notMem fun p _ =>
        isEmptyElim (α := ExtendedSurface.empty.surface.carrier) p.pt
    obtain rfl := he A
    obtain rfl := he A'
    have hz := FurtherTheory.FRSCorrelator.closedValue_sphere Z
      FurtherTheory.DualSphere.contMDiff_chart FurtherTheory.DualSphere.injective_chart
      FurtherTheory.DualSphere.preserves_chart (inSphere ∅ ∅ T) (figure_inSphere ∅ ∅ T) hP hE
    refine (congrArg (twoDatum.volumeFactor SphereModel.bordism • ·) (ModuleCat.hom_ext
      (LinearMap.ext_ring (hz.trans (mul_one _).symm)) : _ = (r⁻¹ * 16) • 𝟙 _)).trans ?_
    rw [volumeFactor_twoDatum, smul_smul, mul_inv]
    congr 1
    ring

end Supplements

end
