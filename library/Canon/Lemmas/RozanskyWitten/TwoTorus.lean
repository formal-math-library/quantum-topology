import Canon.RozanskyWitten.WeightSystem
import Canon.Lemmas.RozanskyWitten.Existence
import Canon.Lemmas.RozanskyWitten.Ihx
import Canon.Lemmas.RozanskyWitten.ProductWeightSystem
import Mathlib.Topology.Instances.AddCircle.Real
import Canon.Lemmas.Manifold.FlatTorus

/-!
# The complex torus `ℂ² / ℤ[i]²`

A compact complex manifold of positive dimension with a holomorphic symplectic form: its changes
of coordinates are translations, the zero symbols are a connection, so `Θ` is zero and a weight
system kills every diagram with a vertex.
-/

open Set Filter Topology
open scoped Manifold ContDiff DirectSum
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace RozanskyWitten

/-- The complex torus `ℂ² / ℤ[i]²`, each factor `ℂ / ℤ[i]` written as two circles. -/
def TwoTorus : Type := Fin 2 → AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

namespace TwoTorus

instance : TopologicalSpace TwoTorus :=
  inferInstanceAs (TopologicalSpace (Fin 2 → AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

instance : CompactSpace TwoTorus :=
  inferInstanceAs (CompactSpace (Fin 2 → AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

instance : T2Space TwoTorus :=
  inferInstanceAs (T2Space (Fin 2 → AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

/-- The covering projection. -/
def proj (z : Coord 2) : TwoTorus := fun i =>
  (((z i).re : AddCircle (1 : ℝ)), ((z i).im : AddCircle (1 : ℝ)))

/-- A section of the covering projection. -/
def lift (q : TwoTorus) : Coord 2 :=
  WithLp.toLp 2 fun i =>
    ⟨AddCircle.equivIco (1 : ℝ) 0 (q i).1, AddCircle.equivIco (1 : ℝ) 0 (q i).2⟩

theorem proj_lift : Function.RightInverse lift proj := fun _ =>
  funext fun _ => Prod.ext AddCircle.coe_equivIco AddCircle.coe_equivIco

theorem proj_translate {x y : Coord 2} (h : proj x = proj y) (z : Coord 2) :
    proj (z + (y - x)) = proj z := by
  refine funext fun i => ?_
  have hi := congrFun h i
  simp only [proj, Prod.mk.injEq] at hi
  simp [proj, hi.1, hi.2]

theorem isLocalHomeomorph_proj : IsLocalHomeomorph proj := by
  have h1 : IsLocalHomeomorph fun (x : Fin 2 → ℝ × ℝ) =>
      (fun i => (((x i).1 : AddCircle (1 : ℝ)), ((x i).2 : AddCircle (1 : ℝ))) : TwoTorus) := by
    intro x
    choose e he1 he2 using fun i : Fin 2 => AddCircle.isLocalHomeomorph_coe (1 : ℝ) (x i).1
    choose f hf1 hf2 using fun i : Fin 2 => AddCircle.isLocalHomeomorph_coe (1 : ℝ) (x i).2
    refine ⟨OpenPartialHomeomorph.pi fun i => (e i).prod (f i), ?_, ?_⟩
    · simp only [OpenPartialHomeomorph.pi, PartialEquiv.pi_source, mem_univ_pi]
      exact fun i => ⟨he1 i, hf1 i⟩
    · funext y i
      exact Prod.ext (congrFun (he2 i) (y i).1) (congrFun (hf2 i) (y i).2)
  exact h1.comp ((EuclideanSpace.equiv (Fin 2) ℂ).toHomeomorph.trans
    (Homeomorph.piCongrRight fun _ => Complex.equivRealProdCLM.toHomeomorph)).isLocalHomeomorph

instance : ChartedSpace (Coord 2) TwoTorus :=
  isLocalHomeomorph_proj.chartedSpaceOfRightInverse proj_lift

instance : IsManifold 𝓘(ℂ, Coord 2) ω TwoTorus :=
  isLocalHomeomorph_proj.isManifold_chartedSpaceOfRightInverse proj_lift fun x y h =>
    ⟨fun z => z + (y - x), (contDiff_id.add contDiff_const).contMDiff.contMDiffAt, by simp,
      Eventually.of_forall (proj_translate h)⟩

theorem extChartAt_symm_apply (q : TwoTorus) (z : Coord 2) :
    (extChartAt 𝓘(ℂ, Coord 2) q).symm z = proj z := by
  have h : chartAt (Coord 2) q = (isLocalHomeomorph_proj.localInverseAt (lift q)).trans
      (OpenPartialHomeomorph.refl (Coord 2)) := rfl
  simp only [extChartAt, h, mfld_simps]
  rw [isLocalHomeomorph_proj.localInverseAt_symm]

/-- Near a point the change of coordinates between two charts is a translation. -/
theorem chartChange_eventuallyEq {a b : TwoTorus} {z : Coord 2} (h : z ∈ chartOverlap a b) :
    ∃ c, chartChange a b =ᶠ[𝓝 z] fun w => w + c := by
  have hb : proj z ∈ (extChartAt 𝓘(ℂ, Coord 2) b).source := extChartAt_symm_apply a z ▸ h.2
  have hc : ∀ p : TwoTorus,
      extChartAt 𝓘(ℂ, Coord 2) b p = isLocalHomeomorph_proj.localInverseAt (lift b) p := by
    intro p
    have h' : chartAt (Coord 2) b = (isLocalHomeomorph_proj.localInverseAt (lift b)).trans
        (OpenPartialHomeomorph.refl (Coord 2)) := rfl
    simp only [extChartAt, h', mfld_simps]
  have hs : proj z ∈ (isLocalHomeomorph_proj.localInverseAt (lift b)).source := by
    have h' : chartAt (Coord 2) b = (isLocalHomeomorph_proj.localInverseAt (lift b)).trans
        (OpenPartialHomeomorph.refl (Coord 2)) := rfl
    simpa only [extChartAt, h', mfld_simps] using hb
  refine ⟨isLocalHomeomorph_proj.localInverseAt (lift b) (proj z) - z, ?_⟩
  have key := isLocalHomeomorph_proj.localInverseAt_comp_eventuallyEq (x := z)
    (φ := fun w => w + (isLocalHomeomorph_proj.localInverseAt (lift b) (proj z) - z))
    (continuous_id.add continuous_const).continuousAt (by simp)
    (Eventually.of_forall (proj_translate
      (isLocalHomeomorph_proj.apply_localInverseAt_of_mem hs).symm))
    ((isLocalHomeomorph_proj.localInverseAt (lift b)).map_source hs)
  filter_upwards [key] with w hw
  show extChartAt 𝓘(ℂ, Coord 2) b ((extChartAt 𝓘(ℂ, Coord 2) a).symm w) = _
  rw [extChartAt_symm_apply, hc, hw]

theorem tangentCoordChange_eq {a b : TwoTorus} {z : Coord 2} (h : z ∈ chartOverlap a b)
    (v : Coord 2) :
    tangentCoordChange 𝓘(ℂ, Coord 2) a b ((extChartAt 𝓘(ℂ, Coord 2) a).symm z) v = v := by
  obtain ⟨c, hc⟩ := chartChange_eventuallyEq h
  have := DFunLike.congr_fun (fderiv_chartChange h) v
  rw [hc.fderiv_eq] at this
  simpa [chartChangeDeriv] using this.symm

/-- The zero symbols are a connection. -/
theorem christoffelInChart_zero {a : TwoTorus} {z : Coord 2}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord 2) a).target) :
    christoffelInChart (fun _ : TwoTorus => (0 : Coord 2 →L[ℂ] Coord 2 →L[ℂ] Coord 2)) a z = 0 := by
  obtain ⟨c, hc⟩ := chartChange_eventuallyEq (mem_chartOverlap_self hz)
  have hd : fderiv ℂ (chartChange a ((extChartAt 𝓘(ℂ, Coord 2) a).symm z)) =ᶠ[𝓝 z]
      fun _ => ContinuousLinearMap.id ℂ (Coord 2) :=
    hc.fderiv.trans (Filter.Eventually.of_forall fun w => by simp)
  ext u v : 2
  rw [christoffelInChart_apply, hd.fderiv_eq]
  simp

theorem isConnectionOneZero_zero :
    IsConnectionOneZero fun _ : TwoTorus => (0 : Coord 2 →L[ℂ] Coord 2 →L[ℂ] Coord 2) := fun a => by
  rw [extChartAt_real_eq]
  exact (contDiffOn_const (c := (0 : Coord 2 →L[ℂ] Coord 2 →L[ℂ] Coord 2))).congr
    fun _ hz => christoffelInChart_zero hz

/-- A constant form is holomorphic symplectic as soon as it is nondegenerate. -/
theorem twoFormInChart_const (s : Coord 2 [⋀^Fin 2]→L[ℂ] ℂ) {a : TwoTorus} {z : Coord 2}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord 2) a).target) :
    twoFormInChart a (fun _ => s) z = s := by
  ext v
  show s (fun i => tangentCoordChange 𝓘(ℂ, Coord 2) a _ _ (v i)) = _
  exact congrArg s (funext fun i => tangentCoordChange_eq (mem_chartOverlap_self hz) (v i))

theorem isHolomorphicSymplecticForm_const {s : Coord 2 [⋀^Fin 2]→L[ℂ] ℂ}
    (hs : ∀ v, (∀ w, s ![v, w] = 0) → v = 0) :
    IsHolomorphicSymplecticForm (X := TwoTorus) fun _ => s := by
  refine ⟨⟨fun a => (contDiffOn_const (c := s)).congr fun _ hz => twoFormInChart_const s hz,
    fun _ v h => hs v h⟩, fun x => ?_⟩
  have hev : twoFormInChart x (fun _ => s) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, Coord 2) x x)] fun _ => s :=
    Filter.eventually_of_mem
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, Coord 2)) x).mem_nhds (mem_extChartAt_target x))
      fun _ hw => twoFormInChart_const s hw
  rw [hev.extDeriv_eq]
  ext v
  simp [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- The zero form represents `Θ`. -/
theorem thetaForm_zero (s : Coord 2 [⋀^Fin 2]→L[ℂ] ℂ) :
    thetaForm (X := TwoTorus) (fun _ => s) (fun _ => 0) = 0 := by
  funext x
  refine ContinuousAlternatingMap.ext (M := Coord 2) fun v => ?_
  have hev : christoffelInChart (fun _ : TwoTorus => (0 : Coord 2 →L[ℂ] Coord 2 →L[ℂ] Coord 2)) x
      =ᶠ[𝓝 (extChartAt 𝓘(ℂ, Coord 2) x x)] fun _ => 0 :=
    Filter.eventually_of_mem
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, Coord 2)) x).mem_nhds (mem_extChartAt_target x))
      fun _ hw => christoffelInChart_zero hw
  have h0 : fderiv ℝ (christoffelInChart
      (fun _ : TwoTorus => (0 : Coord 2 →L[ℂ] Coord 2 →L[ℂ] Coord 2)) x)
      (extChartAt 𝓘(ℂ, Coord 2) x x) = 0 := by
    rw [hev.fderiv_eq]
    simp
  show lowerIndex s (antilinearPart (E := Coord 2) (V := Coord 2 →L[ℂ] Coord 2 →L[ℂ] Coord 2)
    (ContinuousAlternatingMap.ofSubsingleton ℝ (Coord 2) _ (0 : Fin 1)
      (fderiv ℝ (christoffelInChart (fun _ : TwoTorus => 0) x) _)) v) = 0
  rw [h0]
  have hz : (ContinuousAlternatingMap.ofSubsingleton ℝ (Coord 2)
      (Coord 2 →L[ℂ] Coord 2 →L[ℂ] Coord 2) (0 : Fin 1) 0) = 0 :=
    ContinuousAlternatingMap.ext fun _ => rfl
  rw [hz, antilinearPart_apply]
  simp

/-- A torus has a weight system, and it sends every diagram with a vertex to zero. -/
theorem weightSystem {s : Coord 2 [⋀^Fin 2]→L[ℂ] ℂ} (hs : ∀ v, (∀ w, s ![v, w] = 0) → v = 0) :
    ∃ W, IsWeightSystem (Y := TwoTorus) (fun _ => s) W ∧
      ∀ (k : ℕ) (D : Jacobi.Diagram (Fin (2 * (k + 1))) Empty),
        W (Jacobi.Space.of ℂ (2 * (k + 1)) D) = 0 := by
  have hσ := (isHolomorphicSymplecticForm_const hs).1
  obtain ⟨W, hW⟩ := exists_isWeightSystem_of_ihx hσ fun Γ hΓ hsym {k} D {v w} hvw h c c' c'' =>
    orderedField_ihx hσ hΓ hsym D hvw h c c' c''
  have h0 : IsThetaRepresentative (fun _ : TwoTorus => s) 0 :=
    thetaForm_zero s ▸ isThetaRepresentative_thetaForm hσ isConnectionOneZero_zero
  refine ⟨W, hW, fun k D => ?_⟩
  obtain ⟨c⟩ := nonempty_choices D
  obtain ⟨a, ha, hWa⟩ := hW (k + 1) D 0 c h0
  have hw : weightForm (fun _ : TwoTorus => s) 0 D c = 0 := by
    refine (weightForm_eq_orderedField _ D c).trans ?_
    refine form_ext fun x v => ?_
    refine (orderedField_apply _ c.edge c.vertexSlot x v).trans ?_
    refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun g _ => ?_)).trans rfl
    have h : ∀ u : Coord 2, slotOfForm (X := TwoTorus) (r := 3) 0 x u = 0 := fun _ => rfl
    refine (congrArg _ (Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (2 * (k + 1)))) ?_))).trans (smul_zero _)
    rw [h]
    rfl
  rw [hw] at ha
  obtain ⟨_, _, hmk⟩ := ha
  rw [hWa, ← hmk]
  exact (congrArg _ (map_zero _)).trans (map_zero _)

/-- The value on the empty diagram is the class of `1`, which is not zero. -/
theorem weightSystem_one_ne_zero {s : Coord 2 [⋀^Fin 2]→L[ℂ] ℂ}
    (hs : ∀ v, (∀ w, s ![v, w] = 0) → v = 0)
    {W : Jacobi.Space ℂ Empty →ₗ[ℂ] ⨁ k : ℕ, DolbeaultCohomology (Coord 2) TwoTorus (2 * k)}
    (hW : IsWeightSystem (Y := TwoTorus) (fun _ => s) W) : W 1 ≠ 0 := by
  have h0 : IsThetaRepresentative (fun _ : TwoTorus => s) 0 :=
    thetaForm_zero s ▸
      isThetaRepresentative_thetaForm (isHolomorphicSymplecticForm_const hs).1
        isConnectionOneZero_zero
  obtain ⟨a, hcls, ha⟩ := hW.exists_apply_one ⟨_, h0⟩
  intro hzero
  have ha0 : a = 0 := DirectSum.of_injective 0 ((ha.symm.trans hzero).trans (map_zero _).symm)
  subst ha0
  have key : ∀ η : (x : TwoTorus) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 0]→L[ℝ] ℂ,
      DolbeaultCohomology.IsClassOf η 0 → η = 0 := fun η h => by
    obtain ⟨_, _, hmk⟩ := h
    have h2 := (Submodule.Quotient.mk_eq_zero _).1 hmk
    exact (Submodule.mem_bot ℂ).1 h2
  have hv := congrFun (key _ hcls) (TwoTorus.proj 0)
  exact one_ne_zero (α := ℂ) (DFunLike.congr_fun hv Fin.elim0)

end TwoTorus

end RozanskyWitten

end
