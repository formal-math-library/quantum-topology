/-
The slices of a family of propagators.
-/
import Canon.Lemmas.Manifold3.KKT.Families.OfPropagator

/-!
# Slices of families

The form of a family at one value of the parameter is smooth, closed, antisymmetric and has the
boundary values of a propagator at infinity.  If at that value the data on the diagonal is the
solid angle of the direction read in a second framing `τ'`, it is a propagator for `τ'`.

## Main definitions

* `Manifold3.KKT.frameChange τ τ'`: the direction read in `τ'` of one read in `τ`.

## Main results

* `Manifold3.KKT.contMDiffAt_frameChange`: it is smooth.
* `Manifold3.KKT.isPropagator_slice`: the slice is a propagator.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The coordinates in `τ'` of the vector with coordinates `p.2` in `τ` at `p.1`. -/
def frameChange (τ τ' : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (p : M × E₃) : E₃ :=
  (τ' p.1).symm (τ p.1 p.2)

variable {τ τ' : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The derivative of the inclusion of the pairs at one value of the parameter. -/
theorem mfderiv_atParameter (u : ℝ) (p : M × M) :
    (mfderiv ((𝓡 3).prod (𝓡 3)) familyModel (fun x : M × M => (u, x)) p :
        E₃ × E₃ →L[ℝ] ℝ × (E₃ × E₃)) = ContinuousLinearMap.inr ℝ ℝ (E₃ × E₃) :=
  ((hasMFDerivAt_const (I := (𝓡 3).prod (𝓡 3)) (I' := 𝓘(ℝ, ℝ)) u p).prodMk
    (hasMFDerivAt_id p)).mfderiv

/-- The slice is the pull-back to one value of the parameter. -/
theorem slice_eq_pullback (Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)
    (u : ℝ) :
    slice Ω u = Manifold.pullback ((𝓡 3).prod (𝓡 3)) familyModel (fun p : M × M => (u, p)) Ω := by
  funext p
  exact (congrArg (fun L : E₃ × E₃ →L[ℝ] ℝ × (E₃ × E₃) =>
    (show (ℝ × (E₃ × E₃)) [⋀^Fin 2]→L[ℝ] ℝ from Ω (u, p)).compContinuousLinearMap L)
      (mfderiv_atParameter u p)).symm

/-- The value of a slice. -/
theorem slice_apply (Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ) (u : ℝ)
    (p : M × M) (v w : E₃ × E₃) : slice Ω u p ![v, w] = Ω (u, p) ![(0, v), (0, w)] :=
  congrArg (Ω (u, p)) (funext fun i => by fin_cases i <;> rfl)

/-- A boundary value of a family gives one of its slice, if the value at that parameter is the
solid angle of a direction on the faces. -/
theorem ExtendsAs.hasBoundaryValue_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
    {Q : P → M × M} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ}
    {B : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ} {G : P → E₃} {u : ℝ}
    (h : ExtendsAs Ω Q dom depth B)
    (hB : ∀ i, ∀ q ∈ dom, depth i q = 0 → ∀ a b : P, depth i a = 0 → depth i b = 0 →
      B (u, q) ![(0, a), (0, b)] = solidAngleForm (G q) ![fderiv ℝ G q a, fderiv ℝ G q b]) :
    HasBoundaryValue (slice Ω u) Q dom depth G := by
  obtain ⟨F, hF, hint, hface⟩ := h
  let π : ((ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] P [⋀^Fin 2]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ P)
  have hval : ∀ (α : (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ) (a b : P), π α ![a, b] = α ![(0, a), (0, b)] :=
    fun α a b => congrArg α (funext fun i => by fin_cases i <;> rfl)
  refine ⟨fun q => π (F (u, q)), ?_, fun q hq hpos => ?_, fun i q hq h0 a b ha hb => ?_⟩
  · exact π.contDiff.comp_contDiffOn (hF.comp (contDiff_prodMk_right u).contDiffOn
      fun q hq => ⟨mem_univ _, hq⟩)
  · refine ContinuousAlternatingMap.ext_fin_two fun a b => ?_
    rw [hval, hint (u, q) hq hpos]
    show Ω (u, Q q) (fun j => mfderiv 𝓘(ℝ, ℝ × P) familyModel (fun w : ℝ × P => (w.1, Q w.2))
        (u, q) (![(0, a), (0, b)] j)) =
      slice Ω u (Q q) (fun j => mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q (![a, b] j))
    have key : ∀ c : P, (mfderiv 𝓘(ℝ, ℝ × P) familyModel (fun w : ℝ × P => (w.1, Q w.2)) (u, q)
        (0, c) : ℝ × (E₃ × E₃)) =
          ((0 : ℝ), (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q c : E₃ × E₃)) := by
      intro c
      by_cases hQ : MDifferentiableAt 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q
      · exact congrArg (fun L : ℝ × P →L[ℝ] ℝ × (E₃ × E₃) => L (0, c))
          (mfderiv_fst_comp_snd (q := (u, q)) hQ)
      · have h' : ¬ MDifferentiableAt 𝓘(ℝ, ℝ × P) familyModel (fun w : ℝ × P => (w.1, Q w.2))
            (u, q) := by
          intro hd
          refine hQ ?_
          have hi : MDifferentiableAt 𝓘(ℝ, P) 𝓘(ℝ, ℝ × P) (fun x : P => (u, x)) q :=
            mdifferentiableAt_iff_differentiableAt.2
              ((differentiableAt_const _).prodMk differentiableAt_id)
          exact mdifferentiableAt_snd.comp q (hd.comp q hi)
        rw [mfderiv_zero_of_not_mdifferentiableAt h', mfderiv_zero_of_not_mdifferentiableAt hQ]
        rfl
    refine Eq.trans ?_ (congrArg (slice Ω u (Q q))
      (funext fun j => by fin_cases j <;> rfl :
        ![(mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q a : E₃ × E₃),
          (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q b : E₃ × E₃)] = _))
    refine Eq.trans ?_ (slice_apply Ω u (Q q) _ _).symm
    refine congrArg (Ω (u, Q q)) (funext fun j => ?_)
    fin_cases j <;> exact key _
  · rw [hval, hface i (u, q) hq h0 (0, a) (0, b) ha hb, hB i q hq h0 a b ha hb]

/-- The boundary value at infinity at one value of the parameter. -/
theorem constantDirectionValue_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (G : P → E₃) (u : ℝ) (q a b : P) :
    constantDirectionValue G (u, q) ![(0, a), (0, b)] =
      solidAngleForm (G q) ![fderiv ℝ G q a, fderiv ℝ G q b] :=
  congrArg (solidAngleForm (G q)) (funext fun i => by fin_cases i <;> rfl)

variable [IsManifold (𝓡 3) ∞ M]

/-- The change of frame is smooth where both frames are. -/
theorem contMDiffAt_frameChange {U : Set M} (hU : IsOpen U)
    (h : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) U)
    (h' : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ' p (EuclideanSpace.single i 1)) U)
    {p : M × E₃} (hp : p.1 ∈ U) :
    ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ (frameChange τ τ') p := by
  set x₀ := p.1 with hx₀
  set c : Fin 3 → M → E₃ := fun i y =>
    tangentCoordChange (𝓡 3) y x₀ y (τ y (EuclideanSpace.single i 1)) with hc
  have hci : ∀ i, ContMDiffAt (𝓡 3) 𝓘(ℝ, E₃) ∞ (c i) x₀ := by
    intro i
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
        (fun y => (⟨y, τ y (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) M)) x₀ :=
      (h.contMDiffOn i).contMDiffAt (hU.mem_nhds hp)
    exact (Bundle.Trivialization.contMDiffAt_section_iff
      (trivializationAt E₃ (TangentSpace (𝓡 3)) x₀)
      (by simp [TangentBundle.trivializationAt_baseSet])).1 h1
  set C : M × E₃ → E₃ := fun y => ∑ i, y.2 i • c i y.1 with hC
  have hCs : ContMDiffAt ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, E₃) ∞ C p :=
    ContMDiffAt.sum fun i _ =>
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp contMDiff_snd) p).smul
        ((hci i).comp p contMDiffAt_fst)
  have hφ : ContMDiffAt ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, E₃) ∞
      (fun y : M × E₃ => extChartAt (𝓡 3) x₀ y.1) p :=
    contMDiffAt_extChartAt.comp p contMDiffAt_fst
  have hF : ContDiffAt ℝ ∞ (framedDirection x₀ τ') (extChartAt (𝓡 3) x₀ p.1, C p) :=
    contDiffAt_framedDirection hU h' x₀ (mem_extChartAt_target x₀)
      (by rwa [extChartAt_to_inv])
  have hmain : ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞
      (fun y : M × E₃ => framedDirection x₀ τ' (extChartAt (𝓡 3) x₀ y.1, C y)) p :=
    ContDiffAt.comp_contMDiffAt (g := framedDirection x₀ τ') (x := p) hF (hφ.prodMk_space hCs)
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 3) x₀)]
    with y hy
  have hCy : C y = tangentCoordChange (𝓡 3) y.1 x₀ y.1 (τ y.1 y.2) := by
    let A : E₃ →ₗ[ℝ] E₃ :=
      (tangentCoordChange (𝓡 3) y.1 x₀ y.1).toLinearMap.comp (τ y.1).toLinearMap
    show ∑ i, y.2 i • A (EuclideanSpace.single i 1) = A y.2
    rw [Finset.sum_congr rfl fun i _ => (A.map_smul (y.2 i) _).symm, ← map_sum]
    exact congrArg A (by simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y.2)
  show (τ' y.1).symm (τ y.1 y.2) = _
  rw [hCy, framedDirection, (extChartAt (𝓡 3) x₀).left_inv hy]
  refine congrArg (τ' y.1).symm ?_
  exact ((tangentCoordChange_comp ⟨⟨mem_extChartAt_source y.1, hy⟩, mem_extChartAt_source y.1⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source y.1))).symm

/-- The framed direction read in the second framing. -/
theorem frameChange_framedDirection (x₀ : M) (w : E₃ × E₃) :
    frameChange τ τ' ((extChartAt (𝓡 3) x₀).symm w.1, framedDirection x₀ τ w) =
      framedDirection x₀ τ' w :=
  congrArg (τ' ((extChartAt (𝓡 3) x₀).symm w.1)).symm
    ((τ ((extChartAt (𝓡 3) x₀).symm w.1)).apply_symm_apply _)

variable [T2Space M] {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {B : (q : ℝ × (M × E₃)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}

/-- **A slice of a family is a propagator** for the framing `τ'` in which the data at that value
of the parameter is the solid angle of the direction. -/
theorem isPropagator_slice (h : IsFamily o e r τ B Ω) (hτ' : IsStandardAtInfinity o e r τ') {u : ℝ}
    (hB : ∀ (x : M) (d : E₃), x ≠ e 0 → d ≠ 0 → ∀ a a' v v' : E₃,
      B (u, x, d) ![(0, a, v), (0, a', v')] = solidAngleForm (frameChange τ τ' (x, d))
        ![mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3) (frameChange τ τ') (x, d) (a, v),
          mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3) (frameChange τ τ') (x, d) (a', v')]) :
    IsPropagator o e r τ' (slice Ω u) := by
  have hfr : IsOpen ({e 0}ᶜ : Set M) := isOpen_compl_singleton
  set U : Set (M × M) := {p | p.1 ≠ p.2 ∧ p.1 ≠ e 0 ∧ p.2 ≠ e 0} with hUdef
  have hU : IsOpen U := isOpen_pairs (e 0)
  have hV : IsOpen (Prod.snd ⁻¹' U : Set (ℝ × (M × M))) := hU.preimage continuous_snd
  have hΩ : IsSmoothFormOn familyModel (Prod.snd ⁻¹' U) Ω := fun q hq =>
    contDiffWithinAt_formInChartB_of_contDiffOn hV hq (h.smooth q)
  have hι : ∀ p ∈ U, ContMDiffAt ((𝓡 3).prod (𝓡 3)) familyModel ∞ (fun x : M × M => (u, x)) p :=
    fun p _ => (contMDiff_const.prodMk contMDiff_id) p
  have hmap : MapsTo (fun x : M × M => (u, x)) U (Prod.snd ⁻¹' U) := fun _ hp => hp
  refine ⟨hτ', ?_, ?_, ?_, fun x₀ => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [slice_eq_pullback]
    exact contDiffOn_formInChartB_of_forall (hΩ.pullback hU hι hmap)
  · intro p h1 h2 h3
    rw [slice_eq_pullback, hΩ.extDeriv_pullback hU hι hmap (show p ∈ U from ⟨h1, h2, h3⟩)]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, h.closed (u, p) h1 h2 h3]
    rfl
  · intro x y h1 h2 h3 a b a' b'
    rw [slice_apply, slice_apply]
    exact h.antisymm u x y h1 h2 h3 0 0 a b a' b'
  · refine (h.diagonal x₀).hasBoundaryValue_slice fun _ q hq _ a b _ _ => ?_
    have hz := hq.1.1
    have hne : (extChartAt (𝓡 3) x₀).symm q.1 ≠ e 0 := hq.2.1
    let Ψ : E₃ × ℝ × E₃ → M × E₃ := fun x =>
      ((extChartAt (𝓡 3) x₀).symm x.1, framedDirection x₀ τ (x.1, x.2.2))
    have hd0 : framedDirection x₀ τ (q.1, q.2.2) ≠ 0 := by
      intro h0
      refine hq.1.2.2.2 ?_
      have hs := (extChartAt (𝓡 3) x₀).map_target hz
      have h1 := (τ ((extChartAt (𝓡 3) x₀).symm q.1)).symm.map_eq_zero_iff.1 h0
      have h2 := congrArg (fun v => tangentCoordChange (𝓡 3) ((extChartAt (𝓡 3) x₀).symm q.1) x₀
        ((extChartAt (𝓡 3) x₀).symm q.1) v) h1
      rw [← tangentCoordChange_self (I := 𝓡 3) (v := q.2.2) hs]
      exact ((tangentCoordChange_comp
        ⟨⟨hs, mem_extChartAt_source _⟩, hs⟩).symm.trans (h2.trans (map_zero _)))
    have hdd : ContDiffAt ℝ ∞ (fun x : E₃ × ℝ × E₃ => framedDirection x₀ τ (x.1, x.2.2)) q :=
      ContDiffAt.comp (g := framedDirection x₀ τ) q
        (contDiffAt_framedDirection hfr h.frame.2.2.2.1 x₀ hz hne)
        (contDiffAt_fst.prodMk (contDiffAt_snd.comp q contDiffAt_snd))
    have hsymm : MDifferentiableAt 𝓘(ℝ, E₃ × ℝ × E₃) (𝓡 3)
        (fun x : E₃ × ℝ × E₃ => (extChartAt (𝓡 3) x₀).symm x.1) q :=
      (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz)).mdifferentiableAt (by simp)).comp q
          (mdifferentiableAt_iff_differentiableAt.2 differentiableAt_fst)
    have hΨ : MDifferentiableAt 𝓘(ℝ, E₃ × ℝ × E₃) ((𝓡 3).prod (𝓡 3)) Ψ q :=
      hsymm.prodMk (mdifferentiableAt_iff_differentiableAt.2 (hdd.differentiableAt (by simp)))
    have hD := (contMDiffAt_frameChange hfr h.frame.2.2.2.1 hτ'.2.2.2.1 (p := Ψ q)
      hne).mdifferentiableAt (by simp)
    have hcomp : frameChange τ τ' ∘ Ψ =
        fun x : E₃ × ℝ × E₃ => framedDirection x₀ τ' (x.1, x.2.2) :=
      funext fun x => frameChange_framedDirection x₀ (x.1, x.2.2)
    have key : ∀ c : E₃ × ℝ × E₃,
        mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3) (frameChange τ τ') (Ψ q)
            (mfderiv 𝓘(ℝ, E₃ × ℝ × E₃) ((𝓡 3).prod (𝓡 3)) Ψ q c) =
          fderiv ℝ (fun x : E₃ × ℝ × E₃ => framedDirection x₀ τ' (x.1, x.2.2)) q c := by
      intro c
      rw [← hcomp, ← mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun (mfderiv_comp q hD hΨ) c).symm
    have hp : ∀ c : E₃ × ℝ × E₃,
        (mfderiv 𝓘(ℝ, ℝ × E₃ × ℝ × E₃) familyModel (framedPoint τ x₀) (u, q) (0, c) :
            ℝ × (E₃ × E₃)) =
          ((0 : ℝ), (mfderiv 𝓘(ℝ, E₃ × ℝ × E₃) ((𝓡 3).prod (𝓡 3)) Ψ q c : E₃ × E₃)) := fun c =>
      congrArg (fun L : ℝ × (E₃ × ℝ × E₃) →L[ℝ] ℝ × (E₃ × E₃) => L (0, c))
        (mfderiv_fst_comp_snd (q := (u, q)) hΨ)
    have hb := hB (Ψ q).1 (Ψ q).2 hne hd0
      (mfderiv 𝓘(ℝ, E₃ × ℝ × E₃) ((𝓡 3).prod (𝓡 3)) Ψ q a : E₃ × E₃).1
      (mfderiv 𝓘(ℝ, E₃ × ℝ × E₃) ((𝓡 3).prod (𝓡 3)) Ψ q b : E₃ × E₃).1
      (mfderiv 𝓘(ℝ, E₃ × ℝ × E₃) ((𝓡 3).prod (𝓡 3)) Ψ q a : E₃ × E₃).2
      (mfderiv 𝓘(ℝ, E₃ × ℝ × E₃) ((𝓡 3).prod (𝓡 3)) Ψ q b : E₃ × E₃).2
    refine Eq.trans ?_ (hb.trans ?_)
    · refine congrArg (B (framedPoint τ x₀ (u, q))) (funext fun j => ?_)
      fin_cases j <;> exact hp _
    · exact congrArg₂ (fun (y : E₃) (v : Fin 2 → E₃) => solidAngleForm y v)
        (congrFun hcomp q) (funext fun j => by fin_cases j <;> exact key _)
  · exact (h.firstInfinity x₀).hasBoundaryValue_slice fun _ q _ _ a b _ _ =>
      constantDirectionValue_slice _ u q a b
  · exact h.infinity.hasBoundaryValue_slice fun _ q _ _ a b _ _ =>
      constantDirectionValue_slice _ u q a b
  · exact h.fasterInfinity.hasBoundaryValue_slice fun _ q _ _ a b _ _ =>
      constantDirectionValue_slice _ u q a b

end Manifold3.KKT

end
