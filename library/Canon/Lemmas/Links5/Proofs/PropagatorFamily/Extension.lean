/-
Boundary values of forms with a parameter, in other coordinates.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Propagator.BoundaryValue
import Canon.Lemmas.Manifold3.KKT.Transport.Extension
import Canon.Manifold.SolidAngle

/-!
# Boundary values in other coordinates

A two-form with a parameter, given where some linear forms are positive, may extend smoothly to the
domain where they are not negative, and have the solid angle of a direction as value on the faces.
This is kept by smooth changes of coordinates which respect the faces.

## Main definitions

* `Links5.PropagatorFamily.HasExtension f dom depth G`: the extension.

## Main results

* `Links5.PropagatorFamily.HasExtension.of_lifts`: the change of coordinates.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Links5.PropagatorFamily

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {k k' : ℕ}

/-- The form `f` extends smoothly from the points of `ℝ × dom` where the linear forms `depth` are
positive to `ℝ × dom`, and on the kernel of one which vanishes the extension is the solid angle of
the direction `G`. -/
def HasExtension (f : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ) (dom : Set P)
    (depth : Fin k → P →L[ℝ] ℝ) (G : ℝ × P → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ F : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ F (univ ×ˢ dom) ∧
    (∀ q : ℝ × P, q.2 ∈ dom → (∀ i, 0 < depth i q.2) → F q = f q) ∧
    ∀ i, ∀ q : ℝ × P, q.2 ∈ dom → depth i q.2 = 0 → ∀ a b : ℝ × P, depth i a.2 = 0 →
      depth i b.2 = 0 →
        F q ![a, b] = Manifold.solidAngleForm (G q) ![fderiv ℝ G q a, fderiv ℝ G q b]

/-- The differential of a change of coordinates, together with the parameter. -/
def liftDeriv (Ψ : P' → P) (y : P') : ℝ × P' →L[ℝ] ℝ × P :=
  (ContinuousLinearMap.fst ℝ ℝ P').prod ((fderiv ℝ Ψ y).comp (ContinuousLinearMap.snd ℝ ℝ P'))

/-- The change of coordinates with the parameter has this differential. -/
theorem hasFDerivAt_lift {Ψ : P' → P} {q : ℝ × P'} (h : DifferentiableAt ℝ Ψ q.2) :
    HasFDerivAt (fun q : ℝ × P' => (q.1, Ψ q.2)) (liftDeriv Ψ q.2) q :=
  hasFDerivAt_fst.prodMk (h.hasFDerivAt.comp q hasFDerivAt_snd)

variable {f : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ}
  {G : ℝ × P → EuclideanSpace ℝ (Fin 3)} {f' : ℝ × P' → (ℝ × P') [⋀^Fin 2]→L[ℝ] ℝ}
  {dom' : Set P'} {depth' : Fin k' → P' →L[ℝ] ℝ} {G' : ℝ × P' → EuclideanSpace ℝ (Fin 3)}

/-- **Change of coordinates**: a form which near every point is pulled back from one with an
extension, by a smooth map which respects the faces and their directions, has an extension. -/
theorem HasExtension.of_lifts (h : HasExtension f dom depth G)
    (hdense : dom' ⊆ closure {x | x ∈ dom' ∧ ∀ i, 0 < depth' i x})
    (hlift : ∀ x ∈ dom', ∃ (U : Set P') (Ψ : P' → P), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ Ψ U ∧
      MapsTo Ψ (dom' ∩ U) dom ∧
      (∀ y ∈ dom' ∩ U, (∀ i, 0 < depth' i y) → (∀ i, 0 < depth i (Ψ y)) ∧
        ∀ t, f' (t, y) = (f (t, Ψ y)).compContinuousLinearMap (liftDeriv Ψ y)) ∧
      ∀ i, depth' i x = 0 → ∀ t, DifferentiableAt ℝ G (t, Ψ x) ∧ DifferentiableAt ℝ G' (t, x) ∧
        ∃ j, ∀ᶠ q in 𝓝 (t, x), depth' i q.2 = 0 →
          depth j (Ψ q.2) = 0 ∧ G (q.1, Ψ q.2) = G' q) :
    HasExtension f' dom' depth' G' := by
  obtain ⟨F, hF, hint, hface⟩ := h
  choose! U Ψ hU hxU hΨ hmaps hΨf hΨG using hlift
  let S : Set (ℝ × P') := univ ×ˢ dom'
  let T : Set (ℝ × P') := univ ×ˢ {x | x ∈ dom' ∧ ∀ i, 0 < depth' i x}
  let A (q y : ℝ × P') : (ℝ × P') [⋀^Fin 2]→L[ℝ] ℝ :=
    (F (y.1, Ψ q.2 y.2)).compContinuousLinearMap (liftDeriv (Ψ q.2) y.2)
  have hST : S ⊆ closure T := by
    rw [closure_prod_eq, closure_univ]
    exact prod_mono_right hdense
  have hAf : ∀ q ∈ S, ∀ᶠ y in 𝓝[S] q, y ∈ T → A q y = f' y := fun q hq => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_univ.prod (hU q.2 hq.2)).mem_nhds
      (⟨trivial, hxU q.2 hq.2⟩ : q ∈ univ ×ˢ U q.2))] with y hy hyT
    have h2 := hΨf q.2 hq.2 y.2 ⟨hyT.2.1, hy.2⟩ hyT.2.2
    exact (congrArg (fun a => a.compContinuousLinearMap (liftDeriv (Ψ q.2) y.2))
      (hint (y.1, Ψ q.2 y.2) (hmaps q.2 hq.2 ⟨hyT.2.1, hy.2⟩) h2.1)).trans (h2.2 y.1).symm
  have hA : ∀ q ∈ S, ∃ V, IsOpen V ∧ q ∈ V ∧ ContDiffOn ℝ ∞ (A q) (S ∩ V) := fun q hq => by
    refine ⟨univ ×ˢ U q.2, isOpen_univ.prod (hU q.2 hq.2), ⟨trivial, hxU q.2 hq.2⟩, ?_⟩
    have h1 : ContDiffOn ℝ ∞ (fun y : ℝ × P' => (y.1, Ψ q.2 y.2)) (univ ×ˢ U q.2) :=
      contDiffOn_fst.prodMk ((hΨ q.2 hq.2).comp contDiffOn_snd fun y hy => hy.2)
    have h2 : ContDiffOn ℝ ∞ (fun y : ℝ × P' => fderiv ℝ (Ψ q.2) y.2) (univ ×ˢ U q.2) :=
      ((hΨ q.2 hq.2).fderiv_of_isOpen (hU q.2 hq.2) (by simp)).comp contDiffOn_snd fun y hy => hy.2
    have h3 : ContDiffOn ℝ ∞ (fun y : ℝ × P' => liftDeriv (Ψ q.2) y.2) (univ ×ˢ U q.2) := by
      refine (contDiffOn_const.add (contDiffOn_const.clm_comp (h2.clm_comp contDiffOn_const))).congr
        (f := fun y => (ContinuousLinearMap.inl ℝ ℝ P).comp (ContinuousLinearMap.fst ℝ ℝ P') +
          (ContinuousLinearMap.inr ℝ ℝ P).comp ((fderiv ℝ (Ψ q.2) y.2).comp
            (ContinuousLinearMap.snd ℝ ℝ P'))) fun y _ => ?_
      ext <;> simp [liftDeriv]
    refine Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      (f := fun y : ℝ × P' => (F (y.1, Ψ q.2 y.2), liftDeriv (Ψ q.2) y.2))
      ((hF.comp (h1.mono fun y hy => hy.2) fun y hy => ?_).prodMk (h3.mono fun y hy => hy.2))
    exact ⟨trivial, hmaps q.2 hq.2 ⟨hy.1.2, hy.2.2⟩⟩
  obtain ⟨F', hF', hFT, hFG⟩ := Manifold.exists_extension_of_local hST
    (prod_mono_right fun x hx => hx.1) f' (G := A) hAf hA
  refine ⟨F', hF', fun q hq hpos => hFT q ⟨trivial, hq, hpos⟩, fun i q hq h0 a b ha hb => ?_⟩
  obtain ⟨hG, hG', j, hj⟩ := hΨG q.2 hq i h0 q.1
  have hΨd : DifferentiableAt ℝ (Ψ q.2) q.2 :=
    ((hΨ q.2 hq).contDiffAt ((hU q.2 hq).mem_nhds (hxU q.2 hq))).differentiableAt (by simp)
  have hL := hasFDerivAt_lift (q := q) hΨd
  have hjq := hj.self_of_nhds h0
  let l : ℝ × P' →L[ℝ] ℝ := (depth' i).comp (ContinuousLinearMap.snd ℝ ℝ P')
  have hl : l q = 0 := h0
  -- the differential respects the face
  have hker : ∀ v : ℝ × P', depth' i v.2 = 0 → depth j (liftDeriv (Ψ q.2) q.2 v).2 = 0 :=
    fun v hv => by
      have h1 := (depth j).hasFDerivAt.comp q hL.snd
      have h2 := Manifold.fderiv_apply_eq_of_eventually_eq_on_ker h1.differentiableAt
        (differentiableAt_const (0 : ℝ)) hl (hj.mono fun x hx h0 => (hx h0).1) (a := v) hv
      rw [h1.fderiv] at h2
      simpa using h2
  have hder : ∀ v : ℝ × P', depth' i v.2 = 0 →
      fderiv ℝ G (q.1, Ψ q.2 q.2) (liftDeriv (Ψ q.2) q.2 v) = fderiv ℝ G' q v := fun v hv => by
    have h1 := hG.hasFDerivAt.comp q hL
    rw [← Manifold.fderiv_apply_eq_of_eventually_eq_on_ker h1.differentiableAt hG' hl
      (hj.mono fun x hx h0 => (hx h0).2) (a := v) hv, h1.fderiv]
    rfl
  rw [hFG q ⟨trivial, hq⟩]
  have h3 := hface j (q.1, Ψ q.2 q.2) (hmaps q.2 hq ⟨hq, hxU q.2 hq⟩) hjq.1 _ _ (hker a ha)
    (hker b hb)
  rw [hder a ha, hder b hb, hjq.2] at h3
  rw [← h3]
  exact congrArg (F (q.1, Ψ q.2 q.2)) (funext fun i => by fin_cases i <;> rfl)

/-- Only the values of the form where the linear forms are positive matter. -/
theorem HasExtension.congr {f' : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : HasExtension f dom depth G)
    (hf : ∀ q : ℝ × P, q.2 ∈ dom → (∀ i, 0 < depth i q.2) → f' q = f q) :
    HasExtension f' dom depth G := by
  obtain ⟨F, hF, hint, hface⟩ := h
  exact ⟨F, hF, fun q hq hpos => (hint q hq hpos).trans (hf q hq hpos).symm, hface⟩

/-- **Linear change of coordinates.** -/
theorem HasExtension.comp_linear (h : HasExtension f dom depth G) (T : P' ≃L[ℝ] P)
    {depth' : Fin k → P' →L[ℝ] ℝ} (hT : MapsTo T dom' dom)
    (hdepth : ∀ i x, depth i (T x) = depth' i x)
    (hf : ∀ q : ℝ × P', q.2 ∈ dom' → (∀ i, 0 < depth' i q.2) →
      f' q = (f (q.1, T q.2)).compContinuousLinearMap (liftDeriv T q.2))
    (hG : ∀ q, G' q = G (q.1, T q.2)) : HasExtension f' dom' depth' G' := by
  obtain ⟨F, hF, hint, hface⟩ := h
  let T' : (ℝ × P') ≃L[ℝ] ℝ × P := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr T
  have hT' : ∀ y, liftDeriv T y = (T' : ℝ × P' →L[ℝ] ℝ × P) := fun y => by
    rw [liftDeriv, T.fderiv]
    rfl
  have hm : MapsTo T' (univ ×ˢ dom') (univ ×ˢ dom) := fun q hq => ⟨trivial, hT hq.2⟩
  refine ⟨fun q => (F (T' q)).compContinuousLinearMap (T' : ℝ × P' →L[ℝ] ℝ × P), ?_,
    fun q hq hpos => ?_, fun i q hq h0 a b ha hb => ?_⟩
  · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (T' : ℝ × P' →L[ℝ] ℝ × P)).contDiff.comp_contDiffOn
        (hF.comp T'.contDiff.contDiffOn hm)
  · rw [hf q hq hpos, hT', ← hint _ (hT hq) fun i => (hdepth i _).symm ▸ hpos i]
    rfl
  · have h1 := hface i (T' q) (hT hq) ((hdepth i _).trans h0) (T' a) (T' b)
      ((hdepth i _).trans ha) ((hdepth i _).trans hb)
    have h2 : G' = G ∘ T' := funext hG
    rw [h2, T'.comp_right_fderiv]
    refine Eq.trans ?_ h1
    exact congrArg (F (T' q)) (funext fun i => by fin_cases i <;> rfl)

end Links5.PropagatorFamily
