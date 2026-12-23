/-
The value of the exterior of the trefoil from that of a pair of pants times a circle.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricFillPath
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Value
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Trefoil.Piece

/-!
# The value of the trefoil

On the meridians and the axes of the trefoil the class one on its meridian is `2` and `3` on the
cores of the axes and `6` on the fibre.  So the chain of the fillings of the axes starts at a
piece of value a unit times `t⁶ - 1` and has cores of class two and three; the same equation
holds on every piece matched with the exterior of the trefoil.

## Main results

* `SeibergWitten.TorsionSide.Trefoil.exists_fillPath`: the chain, its cores and the value.
* `SeibergWitten.TorsionSide.Trefoil.exists_seriesAction_valueAlong`: the equation on matched
  pieces.
-/

open scoped Manifold ContDiff
open Set GroupRing AddMonoidAlgebra SingularHomology
open Manifold3.EightResolution (torusAxisFst torusAxisSnd)

noncomputable section

namespace SeibergWitten.TorsionSide.Trefoil

attribute [local instance] TorusSystem.addCommGroupH Manifold.fact_finrank_euclideanSpace_succ

instance : PathConnectedSpace drilled.carrier :=
  inferInstanceAs (PathConnectedSpace Pants.piece.carrier)

/-- A loop on an end at an axis, through the coordinates of the trefoil. -/
private theorem apply_drillingIncl_axis (c : piece.H →+ ℤ) (i : Fin 2) (γ : C(Circle, Torus))
    (s r : ℤ) (h : ∀ w, endSlope (Pants.endIndex (Sum.inr i)) (γ w) = (w ^ s, w ^ r)) :
    c (TorusManifold.mapH drilling.incl (Pants.piece.classMap
      (integralH1.map (Pants.piece.torus (Pants.endIndex (Sum.inr i)))
        (integralH1.map γ integralH1.circleGenerator)))) =
      s * c (TorusManifold.coreClass (axisTubes.tube i)) := by
  have e : (Pants.piece.torus (Pants.endIndex (Sum.inr i))).comp γ =
      (drilled.torus (drilling.endEquiv (Sum.inl i))).comp ⟨fun w => (w ^ s, w ^ r), by fun_prop⟩ :=
    ContinuousMap.ext fun w => by
      show Pants.piece.torusEnd _ (γ w, 0) = Pants.piece.torusEnd _
        ((endSlope (Pants.endIndex (Sum.inr i))).symm (w ^ s, w ^ r), 0)
      rw [← h w, Diffeomorph.symm_apply_apply]
      rfl
  have hd : Pants.piece.classMap (integralH1.map (Pants.piece.torus (Pants.endIndex (Sum.inr i)))
      (integralH1.map γ integralH1.circleGenerator)) =
        drilled.classMap (integralH1.map (drilled.torus (drilling.endEquiv (Sum.inl i)))
          (integralH1.map ⟨fun w => (w ^ s, w ^ r), by fun_prop⟩ integralH1.circleGenerator)) := by
    rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply, e]
    rfl
  rw [hd, map_monomialLoop]
  simp only [map_add, map_zsmul, smul_eq_mul]
  rw [← drilling.coreClass_tube i, drilling.mapH_meridian i]
  simp

/-- The torus about the circle over `1` goes to that of the knot. -/
private theorem drillingIncl_comp_tubeEnd :
    drilling.incl.comp (Pants.piece.torus (Pants.endIndex (Sum.inl 0))) =
      piece.torus (0 : Fin 1) := by
  refine ContinuousMap.ext fun q => ?_
  have h : endSlope (Pants.endIndex (Sum.inl 0)) q = q := by
    rw [endSlope_endIndex, Sum.elim_inl]
    show (q.1 ^ (1 : ℤ) * q.2 ^ (0 : ℤ), q.1 ^ (0 : ℤ) * q.2 ^ (1 : ℤ)) = q
    simp
  have h' := (endSlope (Pants.endIndex (Sum.inl 0))).symm_apply_apply q
  rw [h] at h'
  refine Eq.trans ?_ (drilledIncl_torusEnd (Sum.inr 0) (q, 0))
  show drilledIncl (Pants.piece.torusEnd (Pants.endIndex (Sum.inl 0)) (q, 0)) =
    drilledIncl (Pants.piece.torusEnd (Pants.endIndex (Sum.inl 0))
      ((endSlope (Pants.endIndex (Sum.inl 0))).symm q, 0))
  rw [h']

/-- A class of the torus about the circle over `1`, in the exterior of the trefoil. -/
private theorem mapH_tubeEnd (d : integralH1 Torus) :
    TorusManifold.mapH drilling.incl
        (Pants.piece.classMap (integralH1.map (Pants.piece.torus (Pants.endIndex (Sum.inl 0))) d)) =
      piece.classMap (integralH1.map (piece.torus (0 : Fin 1)) d) := by
  refine (TorusManifold.mapH_classMap (E := drilled) drilling.incl _).trans ?_
  refine congrArg piece.classMap ((integralH1.map_comp_apply _ _ _).symm.trans ?_)
  exact congrArg (fun f : C(Torus, piece.carrier) => integralH1.map f d) drillingIncl_comp_tubeEnd

/-- The class one on the meridian, on the axes and on the fibre. -/
theorem apply_cores {c : piece.H →+ ℤ} (hc : c (tube.pieceMeridian 0) = 1) :
    (c (TorusManifold.mapH drilling.incl (Pants.homologyEquiv.symm (0, 0, 1))) = 6 ∧
      c (TorusManifold.coreClass (axisTubes.tube 0)) = 2) ∧
      c (TorusManifold.coreClass (axisTubes.tube 1)) = 3 := by
  let φ : Pants.piece.H →+ ℤ := c.comp (TorusManifold.mapH drilling.incl)
  set A := c (TorusManifold.coreClass (axisTubes.tube 0))
  set B := c (TorusManifold.coreClass (axisTubes.tube 1))
  have hy : φ (Pants.homologyEquiv.symm (0, 1, 0)) = 1 := by
    refine Eq.trans ?_ hc
    rw [← Pants.classMap_tubeEnd_torusAxisSnd, Pants.circleGenerator_eq,
      Knot.Tube.pieceMeridian_eq]
    exact congrArg c (mapH_tubeEnd _)
  have hx : φ (Pants.homologyEquiv.symm (1, 0, 0)) = A := by
    rw [← Pants.classMap_zeroEnd_torusAxisSnd, Pants.circleGenerator_eq]
    refine (apply_drillingIncl_axis c 0 torusAxisSnd 1 1 fun w => ?_).trans (one_mul A)
    rw [endSlope_endIndex]
    show ((1 : Circle) ^ (3 : ℤ) * w ^ (1 : ℤ), (1 : Circle) ^ (2 : ℤ) * w ^ (1 : ℤ)) = _
    simp
  have hz : φ (Pants.homologyEquiv.symm (0, 0, 1)) = 3 * A := by
    rw [← Pants.classMap_zeroEnd_torusAxisFst, Pants.circleGenerator_eq]
    refine apply_drillingIncl_axis c 0 torusAxisFst 3 2 fun w => ?_
    rw [endSlope_endIndex]
    show (w ^ (3 : ℤ) * (1 : Circle) ^ (1 : ℤ), w ^ (2 : ℤ) * (1 : Circle) ^ (1 : ℤ)) = _
    simp
  have hz' : φ (Pants.homologyEquiv.symm (0, 0, 1)) = 2 * B := by
    rw [← Pants.classMap_farEnd_torusAxisSnd, Pants.circleGenerator_eq]
    refine apply_drillingIncl_axis c 1 torusAxisSnd 2 3 fun w => ?_
    rw [endSlope_endIndex]
    show ((1 : Circle) ^ (1 : ℤ) * w ^ (2 : ℤ), (1 : Circle) ^ (1 : ℤ) * w ^ (3 : ℤ)) = _
    simp
  have hxy : φ (Pants.homologyEquiv.symm (1, 1, 0)) = B := by
    rw [← Pants.classMap_farEnd_torusAxisFst, Pants.circleGenerator_eq]
    refine (apply_drillingIncl_axis c 1 torusAxisFst 1 1 fun w => ?_).trans (one_mul B)
    rw [endSlope_endIndex]
    show (w ^ (1 : ℤ) * (1 : Circle) ^ (2 : ℤ), w ^ (1 : ℤ) * (1 : Circle) ^ (3 : ℤ)) = _
    simp
  have hadd : φ (Pants.homologyEquiv.symm (1, 1, 0)) =
      φ (Pants.homologyEquiv.symm (1, 0, 0)) + φ (Pants.homologyEquiv.symm (0, 1, 0)) := by
    rw [← map_add, ← map_add]
    rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show φ (Pants.homologyEquiv.symm (0, 0, 1)) = 6
    omega
  all_goals omega

variable {K : Comparison} {J : Valuation (geometricSystem K)} {Z : Centring (geometricSystem K)}

/-- **The fillings of the axes**: they end at the exterior of the trefoil, their cores have class
two and three, and the value they start from is a unit times `t⁶ - 1`. -/
theorem exists_fillPath (hK : K.Restricts)
    (hinv : IsEndMatchingInvariant J Z Pants.piece Pants.piece)
    (hinvD : IsEndMatchingInvariant J Z drilled Pants.piece)
    (b₁ : K.Base Pants.piece) {e : ℤ} {ε : ℤˣ}
    (hbase : J.valueAlong (K.piece Pants.piece b₁) Pants.fibreClass =
      ⇑(single e (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff)
    (b : K.Base piece) {c : piece.H →+ ℤ} (hc : c (tube.pieceMeridian 0) = 1) :
    ∃ (b₀ : K.Base drilled) (p : FillPath (geometricSystem K) (K.piece drilled b₀)
      (K.piece piece b)),
      drilled.IsAdmissible (c.comp p.incl) ∧ p.cores.map c = [2, 3] ∧
      ∃ (e' : ℤ) (ε' : ℤˣ), J.valueAlong (K.piece drilled b₀) (c.comp p.incl) =
        ⇑(single e' (ε' : ℤ) * (single 6 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff := by
  obtain ⟨b₀, p, hincl, hcores⟩ := exists_fillPath_drilling K hK b axisTubes drilling
  obtain ⟨⟨h6, h2⟩, h3⟩ := apply_cores hc
  let φ : drilled.H →+ ℤ := c.comp (TorusManifold.mapH drilling.incl)
  have hfib : φ (matching.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) = 6 := by
    obtain ⟨d, hd⟩ := Pants.piece.surjective_classMap (Pants.homologyEquiv.symm (0, 0, 1))
    rw [← hd] at h6 ⊢
    refine Eq.trans (congrArg c (congrArg (TorusManifold.mapH drilling.incl) ?_)) h6
    show TorusManifold.mapH matching.invMap (Pants.piece.classMap d) = _
    rw [TorusManifold.mapH_classMap]
    exact congrArg _ (LinearMap.congr_fun (integralH1.map_id (X := Pants.piece.carrier)) d)
  obtain ⟨e', ε', hv⟩ := Pants.exists_valueAlong_eq_of_endMatching matching isLinear_matching
    hinvD hinv b₁ hbase b₀ φ (by rw [hfib]; norm_num)
  rw [hfib] at hv
  have hadm : drilled.IsAdmissible φ :=
    (TorusManifold.isAdmissible_reparam_iff _ _ _).2 (Pants.isAdmissible_of_fibre_ne_zero
      (show c (TorusManifold.mapH drilling.incl (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0 by
        rw [h6]; norm_num))
  have hcomp : c.comp p.incl = φ :=
    AddMonoidHom.ext fun x => congrArg c (DFunLike.congr_fun hincl x)
  refine ⟨b₀, p, hcomp.symm ▸ hadm, ?_, e', ε', (congrArg (J.valueAlong _) hcomp).trans hv⟩
  rw [hcores, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [List.map_cons, List.map_nil, h2, Fin.succ_zero_eq_one, h3]

/-- **The equation of the trefoil on matched pieces**: where the class is one on the carried
meridian, the value times `(t² - 1) (t³ - 1)` is a unit times `t⁶ - 1`. -/
theorem exists_seriesAction_valueAlong (hK : K.Restricts)
    (hinv : IsEndMatchingInvariant J Z Pants.piece Pants.piece)
    (hinvD : IsEndMatchingInvariant J Z drilled Pants.piece)
    (b₁ : K.Base Pants.piece) {e : ℤ} {ε : ℤˣ}
    (hbase : J.valueAlong (K.piece Pants.piece b₁) Pants.fibreClass =
      ⇑(single e (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff)
    (bV : K.Base piece) {M : TorusManifold} (F : EndMatching piece M) (hF : ∃ L, F.IsLinear L)
    (hinvM : IsEndMatchingInvariant J Z piece M) (b : K.Base M) {c : M.H →+ ℤ}
    (hc : c (TorusManifold.mapH F.map (tube.pieceMeridian 0)) = 1) :
    ∃ (e' : ℤ) (ε' : ℤˣ), seriesAction (listDenominator [2, 3])
        (J.valueAlong (K.piece M b) c) =
      ⇑(single e' (ε' : ℤ) * (single 6 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff := by
  obtain ⟨b₀, p, hadm, hcores, e', ε', hv⟩ := exists_fillPath hK hinv hinvD b₁ hbase bV
    (c := c.comp (TorusManifold.mapH F.map)) hc
  obtain ⟨hV, -, s, τ, hp⟩ := p.exists_valueAlong_eq (J := J) _ hadm
  obtain ⟨s', σ, hs, -⟩ := hinvM F hF bV b c ((F.isAdmissible_comp_iff c).1 hV)
  replace hp := hv.symm.trans (hp.trans (congrArg (fun L => seriesAction
    (single s (τ : ℤ) * listDenominator L) (J.valueAlong (K.piece piece bV)
      (c.comp (TorusManifold.mapH F.map)))) hcores))
  refine ⟨s' + -s + e', σ * τ * ε', ?_⟩
  have h := congrArg (seriesAction (single (s' + -s) ((σ * τ : ℤˣ) : ℤ))) hp
  rw [seriesAction_coeff, ← mul_assoc, single_mul_single, ← Units.val_mul,
    ← Module.End.mul_apply, ← map_mul, ← mul_assoc, single_mul_single, ← Units.val_mul,
    mul_assoc σ τ τ, Int.units_mul_self, mul_one, neg_add_cancel_right, mul_comm (single s' _),
    map_mul, Module.End.mul_apply] at h
  rw [h]
  exact congrArg (seriesAction (listDenominator [2, 3])) hs

end SeibergWitten.TorsionSide.Trefoil

end
