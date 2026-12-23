/-
The linearised equation of a graph over a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure
import Canon.Lemmas.EmbeddedContact.Nearby.GraphSmooth
import Canon.Lemmas.EmbeddedContact.Nearby.NormalStructure
import Canon.Lemmas.EmbeddedContact.Nearby.OnlySolution
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxStructures
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxTangent
import Canon.Lemmas.SeibergWitten.VortexPosition.NormalFunction
import Canon.Lemmas.SeibergWitten.VortexSurface.Ambient

/-!
# Normal fields of graphs over a curve

Let a surface be a graph over a holomorphic curve. A normal field of the surface is a function on
the curve, by the normal discs. If the field solves the linearised equation in coordinates along the
surface, the function solves the linearisation of the equation of graphs.

## Main result

* `SeibergWitten.VortexPosition.IsNormalSolution.surfaceOperator_eq`
-/

open Complex EmbeddedContact EmbeddedContact.Ends FarFloer.Taubes Filter Function Manifold
open Manifold3 Metric SeibergWitten.LargeField Set
open SeibergWitten.VortexSurface (leftMul tangentVector)
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion Topology

noncomputable section

universe u

namespace EmbeddedContact

/-- A coordinate near a point, in which the vector field is one there. -/
theorem exists_isCoordinate_eq_one {M : Type u} {C : Parametrisation M} {X : C.Domain → ℂ}
    {κ : ℂ → C.Domain} {β : ℂ → ℂ} {U : Set ℂ} (hκ : IsCoordinate C X κ β U) {ζ : ℂ} (hζ : ζ ∈ U) :
    ∃ (a : ℂ) (β' : ℂ → ℂ) (U' : Set ℂ), IsCoordinate C X (fun x => κ (ζ + x * a)) β' U' ∧
      0 ∈ U' ∧ (∀ x ∈ U', ζ + x * a ∈ U) ∧ β' 0 = 1 := by
  set a := (conj (β ζ))⁻¹ with ha
  have h0 : conj (β ζ) ≠ 0 := (map_ne_zero conj).2 (hκ.ne_zero hζ)
  have hE (x : ℂ) : HasDerivAt (fun x => ζ + x * a) a x := by
    simpa using ((hasDerivAt_id x).mul_const a).const_add ζ
  refine ⟨a, _, _, hκ.comp (E := fun x => ζ + x * a)
    (hκ.isOpen.preimage (continuous_const.add (continuous_id.mul continuous_const)))
    (fun x _ => (hE x).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [(hE x).deriv]; exact inv_ne_zero h0) fun _ hx => hx, by simpa using hζ,
    fun x hx => hx, ?_⟩
  simp only [(hE 0).deriv, zero_mul, add_zero]
  rw [ha, map_inv₀, conj_conj, inv_mul_cancel₀ (hκ.ne_zero hζ)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Φ : ℂ × ℂ → ℝ × M} {p : ℂ × ℂ}

/-- **Immersions are coordinates**, for each almost complex structure. -/
theorem IsInvariantStructure.exists_isBox_boxStructure (hX : IsInvariantStructure X)
    {W : Set (ℂ × ℂ)} (hW : IsOpen W) (hp : p ∈ W)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W)
    (hi : ∀ q ∈ W, Injective (boxDeriv Φ q)) :
    ∃ W' ⊆ W, IsOpen W' ∧ p ∈ W' ∧ IsBox X W' Φ (boxStructure X Φ) := by
  obtain ⟨Ψ, -, hΨ⟩ :=
    (exists_leftInverse_and_map_nhds (hΦ.contMDiffAt (hW.mem_nhds hp)) (hi p hp)).1
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 hΨ
  have h1 : IsBox (M := M) (fun _ => 0) (W ∩ U) Φ fun _ => 0 :=
    { contMDiffOn := hΦ.mono inter_subset_left
      injOn := fun q hq q' hq' h => by rw [← hU q hq.2, h, hU q' hq'.2]
      injective_boxDeriv := fun q hq => hi q hq.1
      contDiffOn := contDiffOn_const
      boxDeriv_apply := fun q hq u => map_zero _ }
  exact ⟨W ∩ U, inter_subset_left, hW.inter hUo, ⟨hp, hpU⟩, h1.isBox_boxStructure (hW.inter hUo) hX⟩

end EmbeddedContact

namespace SeibergWitten.VortexPosition

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}

section Discs

variable {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {C : Parametrisation Y}
  {b : C.Domain → ℝ × Space} {X : C.Domain → ℂ} {E : TangentBundle (𝓡 3) Y → Y} {r : ℝ}
  (hC : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ C.map C.interior)

include hC in
/-- **The normal discs of a curve** are coordinates near each of their points. -/
theorem exists_isBox_normalDiscs {S : Y → ℝ × Space →L[ℝ] ℝ × Space} (hS : IsInvariantStructure S)
    {x₁ : Y} {κ : ℂ → C.Domain} {U : Set ℂ} (hbox : IsNormalBox α J E C b X r x₁ κ U) {ζ w : ℂ}
    (hζ : ζ ∈ U) (hw : ‖w‖ < r) : ∃ (k : ℂ → C.Domain) (β : ℂ → ℂ) (Ω : Set ℂ) (W : Set (ℂ × ℂ)),
      IsCoordinate C X k β Ω ∧ 0 ∈ Ω ∧ k 0 = κ ζ ∧ β 0 = 1 ∧ IsOpen W ∧ (0, w) ∈ W ∧
        let Q := fun q : ℂ × ℂ => (constantMove α J E C b q.2).map (k q.1)
        IsBox S W Q (boxStructure S Q) ∧ ∀ q ∈ W, q.1 ∈ Ω ∧ ∀ x,
          boxDeriv Q q x = normalDeriv α J E C b X (k q.1) q.2 (conj (β q.1) * x.1, x.2) := by
  obtain ⟨β₀, hκ, -⟩ := hbox.exists_isCoordinate
  obtain ⟨a, β, Ω, hk, h0, hΩ, hβ⟩ := exists_isCoordinate_eq_one hκ hζ
  set k : ℂ → C.Domain := fun x => κ (ζ + x * a) with hkd
  have hG (q : ℂ × ℂ) (hq : q ∈ Ω ×ˢ ball (0 : ℂ) r) :=
    hbox.contMDiffAt_constantMove hC (hΩ _ hq.1) (mem_ball_zero_iff.1 hq.2)
  set Q : ℂ × ℂ → ℝ × Y := fun q => (constantMove α J E C b q.2).map (k q.1) with hQ
  have hd (q : ℂ × ℂ) (hq : q ∈ Ω ×ˢ ball (0 : ℂ) r) (x : ℂ × ℂ) :
      boxDeriv Q q x = normalDeriv α J E C b X (k q.1) q.2 (conj (β q.1) * x.1, x.2) :=
    modelDeriv_constantMove hk hq.1 ((hG q hq).mdifferentiableAt (by simp)) x
  have hs : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Q (Ω ×ˢ ball (0 : ℂ) r) := fun q hq =>
    (ContMDiffAt.comp (f := fun q : ℂ × ℂ => (k q.1, q.2)) q (hG q hq)
      (((hk.contMDiffOn.contMDiffAt (hk.isOpen.mem_nhds hq.1)).comp q
        contDiff_fst.contMDiff.contMDiffAt).prodMk
          contDiff_snd.contMDiff.contMDiffAt)).contMDiffWithinAt
  obtain ⟨W, hW, hWo, h0W, h1⟩ := hS.exists_isBox_boxStructure (hk.isOpen.prod isOpen_ball)
    (p := (0, w)) ⟨h0, mem_ball_zero_iff.2 hw⟩ hs fun q hq x y hxy => by
      rw [hd q hq, hd q hq] at hxy
      have h2 := Prod.ext_iff.1 ((hbox.isInvertible_normalDeriv (hΩ _ hq.1)
        (mem_ball_zero_iff.1 hq.2)).injective hxy)
      exact Prod.ext (mul_left_cancel₀ ((map_ne_zero conj).2 (hk.ne_zero hq.1)) h2.1) h2.2
  exact ⟨k, β, Ω, W, hk, h0, by simp [hkd], hβ, hWo, h0W, h1,
    fun q hq => ⟨(hW hq).1, hd q (hW hq)⟩⟩

variable {v : Y → Fin 3 → ℝ} [T1Space C.Domain] {ι : Type*} {x₀ : ι → Y} {κ : ι → ℂ → C.Domain}
  {U : ι → Set ℂ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hbox : ∀ j, IsNormalBox α J E C b X r (x₀ j) (κ j) (U j))
  (hcover : C.interior ⊆ ⋃ j, κ j '' U j) {f : C.Domain → ℂ}
  (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f C.interior) (hfr : ∀ z ∈ C.interior, ‖f z‖ < r)

include hC hv hv1 hbox hcover hf hfr

/-- **The linearised equation of a graph over a curve**: a normal field that solves it along the
surface given by `f` is a function on the curve, and this function solves the linear equation. -/
theorem IsNormalSolution.surfaceOperator_eq {W : C.Domain → ℝ × Y}
    (hW : W = (moved E C (frameSection α J C b f ())).map) {Z : Set (ℝ × Y)}
    (hWZ : ∀ z ∈ C.interior, W z ∈ Z) {V : ℝ × Y → ℍ[ℝ]} (hV : IsNormalSolution he v Z V)
    {h : C.Domain → ℂ} (hh : ∀ z ∈ C.interior, ∃ c, normalDeriv α J E C b X z (f z)
      (c, (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (X z * c) + h z) =
        tangentVector e (W z) (V (W z))) {z : C.Domain} (hz : z ∈ C.interior) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h z ∧ surfaceOperator C X 0 h z =
      fderiv ℝ (graphTerm α J (leftMul he v) E C b X z) (fieldJet X f z) (fieldJet X h z) := by
  obtain ⟨j, ζ, hζ, hζz⟩ := mem_iUnion.1 (hcover hz)
  obtain ⟨k, β, Ω, W', hk, h0, hk0, hβ, hWo, h0W, hQ, hd⟩ :=
    exists_isBox_normalDiscs hC (Flat.isInvariantStructure_leftMul_of_dotProduct (he := he) hv hv1)
      (hbox j) hζ (hfr _ (hζz ▸ hz))
  rw [hζz] at hk0 h0W
  subst hk0
  set Q : ℂ × ℂ → ℝ × Y := fun q => (constantMove α J E C b q.2).map (k q.1) with hQd
  obtain ⟨K, Ψ, J', g, hΨ0, hax, hg⟩ := hV (W (k 0)) (hWZ _ hz)
  have hQW (y : ℂ) : Q (y, f (k y)) = W (k y) := by rw [hW]; rfl
  have hΩ : ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ Ω := hk.isOpen.mem_nhds h0
  have hfk (y : ℂ) (hy : y ∈ Ω) := hf.contMDiffAt (isOpen_punctured.mem_nhds (hk.mem_interior hy))
  have hkd (y : ℂ) (hy : y ∈ Ω) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ k y :=
    hk.contMDiffOn.contMDiffAt (hk.isOpen.mem_nhds hy)
  have hfs (y : ℂ) (hy : y ∈ Ω) : ContDiffAt ℝ ∞ (fun y => f (k y)) y :=
    ((hfk y hy).comp y (hkd y hy)).contDiffAt
  have hdk {F : C.Domain → ℂ} {y : ℂ} (hy : y ∈ Ω)
      (hF : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (k y)) (a : ℂ) : fderiv ℝ (fun y => F (k y)) y a =
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (k y)) (X (k y) * (conj (β y) * a)) := by
    rw [← mfderiv_eq_fderiv]
    refine (DFunLike.congr_fun (mfderiv_comp y hF ((hkd y hy).mdifferentiableAt (by simp)))
      a).trans (congrArg (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (k y)) ?_)
    exact (hk.mfderiv_apply hy a).trans (by ring)
  have hW' : ∀ᶠ y in 𝓝 (0 : ℂ), (y, f (k y)) ∈ W' :=
    (continuousAt_id.prodMk (hfs 0 h0).continuousAt).eventually_mem (hWo.mem_nhds h0W)
  have h1 := hg.fderiv_add_eq hax hQ hWo (fun _ _ => hv1 _) hQ.contDiffOn
    (fun _ => boxQuaternion_apply hQ) (f := fun y => f (k y)) (η := fun y => h (k y)) h0W
    (hΨ0.trans (hQW 0).symm) (hΩ.mono hfs)
    (hΩ.mono fun y hy => by rw [hQW]; exact hWZ _ (hk.mem_interior hy)) (by
      filter_upwards [hΩ, hW'] with y hy hyW
      obtain ⟨c, hc⟩ := hh (k y) (hk.mem_interior hy)
      have k1 : conj (β y) ≠ 0 := (map_ne_zero conj).2 (hk.ne_zero hy)
      refine ⟨c / conj (β y), VortexSurface.injective_tangentVector he (p := Q (y, f (k y))) ?_⟩
      rw [tangentVector_boxQuaternion, (hd _ hyW).2]
      dsimp only
      rw [hdk hy ((hfk y hy).mdifferentiableAt (by simp)), mul_div_cancel₀ _ k1, hc, hQW])
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h (k 0) := hk.contMDiffAt h0 h1.1.self_of_nhds
  refine ⟨h2, ?_⟩
  have hjet {F : C.Domain → ℂ} (hF : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (k 0)) :
      (F (k 0), fderiv ℝ (fun y => F (k y)) 0 1, fderiv ℝ (fun y => F (k y)) 0 I) =
        fieldJet X F (k 0) := by
    rw [hdk h0 hF, hdk h0 hF, hβ, map_one, one_mul, one_mul, mul_one, mul_comm (X (k 0)) I]
    rfl
  have h3 : (fun q : ℂ × ℂ × ℂ => planeTerm (boxStructure (leftMul he v) Q (0, q.1)) q.2) =ᶠ[
      𝓝 (fieldJet X f (k 0))] graphTerm α J (leftMul he v) E C b X (k 0) := by
    have k1 : ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (fieldJet X f (k 0)), ((0 : ℂ), q.1) ∈ W' :=
      (continuousAt_const.prodMk continuousAt_fst).eventually_mem (hWo.mem_nhds h0W)
    filter_upwards [k1] with q hq
    have k2 : boxDeriv Q (0, q.1) = normalDeriv α J E C b X (k 0) q.1 :=
      ContinuousLinearMap.ext fun x => by
        rw [(hd _ hq).2]
        simp only [hβ, map_one, one_mul]
    rw [boxStructure, k2]
    rfl
  have h4 := h1.2
  rw [hjet (h2.mdifferentiableAt (by simp)), hjet ((hfk 0 h0).mdifferentiableAt (by simp)),
    h3.fderiv_eq] at h4
  rw [← h4]
  obtain ⟨L, hL, h5⟩ := surfaceOperator_of_mem (X := X) (T := 0) (f := h) hz
  rw [h5, hL, hdk h0 (h2.mdifferentiableAt (by simp)), hdk h0 (h2.mdifferentiableAt (by simp)), hβ,
    map_one, one_mul, one_mul, mul_one, mul_comm (X (k 0)) I]
  exact add_zero _

end Discs

end SeibergWitten.VortexPosition
