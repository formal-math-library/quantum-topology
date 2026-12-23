/-
The continuation map of a short step counts the monopoles of one equation.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NearForms
import Canon.Lemmas.MonopoleFloer.Lines.ShortMaps
import Canon.Lemmas.MonopoleFloer.Lines.ShortStepMaps
import Canon.Lemmas.MonopoleFloer.Lines.SlowFlows
import Canon.Lemmas.MonopoleFloer.Lines.StepCounts

/-!
# Equations of short steps

A short step along a path of data of monopole Floer theory joins data with perturbations near the
one-forms of the path.  The metric may move.  We show that its continuation map counts the monopoles
of a regular equation on the moving cylinder, which is the one of the path with a small one-form. So
its entries come from flows with limits at both ends and with bounded energy.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_isNearTerm_equation_add`: **small forms** keep the
  equations of short steps near those of the path.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isShortMap_equation`: **the equation of a
  short step.**
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isShortMap`: **the map of a short step.**
-/

open Filter Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot SpincBundle.Continuation

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] (P : DataPath Y T)

variable {P} in
/-- The equation of a short step with a small one-form. -/
private theorem term_add_formPath [MeasurableSpace Y] [BorelSpace Y] {s s' : T}
    {c : (P.datum s).Change} {c' : (P.datum s').Change}
    {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : c.perturbation = q)
    (hq' : c'.perturbation = q') (b : ℝ → Y → Fin 3 → ℝ) (v : ℝ × Y → PairSpace) :
    let L : TimeLine s s' := .step s s'
    (((P.toLine L).change c c').equation 1).term v + formPath P L b =
      ((P.comp L.contDiff).datum 0).pathEquiv (0, fun τ =>
        P.stepPerturbation s s' q q' b τ ((P.comp L.contDiff).slice v τ)) := by
  intro L
  have h1 : L.bound + 21 = 22 := by norm_num [L, TimeLine.step]
  have h2 := term_equation (L := L) hq hq' (p := fun τ x => (P.form (L.toFun τ), 0) +
    (Real.smoothTransition (-22 - τ) • (q x - (P.form s, 0)) +
      Real.smoothTransition (τ - 22) • (q' x - (P.form s', 0)))) (fun τ x => by rw [h1]) v
  exact (congrArg (· + _) h2).trans
    ((map_add ((P.comp L.contDiff).datum 0).pathLinear _ _).symm.trans
      (congrArg ((P.comp L.contDiff).datum 0).pathLinear (Prod.ext (add_zero _) rfl)))

/-- The core of a line of length one lies over two intervals of length one. -/
private theorem core_subset {s s' : T} {L : TimeLine s s'} (hL : L.bound = 1) : (P.toLine L).core ⊆
    (⋃ i : Fin 2, Icc ((![-1, 0] : Fin 2 → ℝ) i) (![-1, 0] i + 1)) ×ˢ univ := by
  rintro x ⟨hx : x.1 ∈ Icc (-L.bound) L.bound, -⟩
  rw [hL] at hx
  refine ⟨mem_iUnion.2 ?_, trivial⟩
  rcases le_total x.1 0 with h | h
  · exact ⟨0, hx.1, h.trans_eq (neg_add_cancel 1).symm⟩
  · exact ⟨1, h, hx.2.trans_eq (zero_add 1).symm⟩

/-- **The equations of short steps** with one more small form are near those of the path. -/
theorem exists_isNearTerm_equation_add (t : T) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ {s s'} {L : TimeLine s s'}, L.bound = 1 → L.IsSlow t δ 1 →
      ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change}, P.IsNearChange δ c →
        P.IsNearChange δ c' → ∀ {ζ : ℝ × Y → PairSpace}, (P.line L).IsForm ζ →
        tsupport ζ ⊆ (P.toLine L).core → (∀ x, ‖ζ x‖ ≤ δ) →
        P.IsNearTerm L c.perturbation c'.perturbation ρ 5
          ((((P.toLine L).change c c').equation 1).add fun _ => ζ).term := by
  obtain ⟨δ, hδ, h⟩ := P.exists_isNearTerm_add_of_subset (Λ := Unit) t 2 (half_pos hρ)
  refine ⟨min (ρ / 2) δ, by positivity, ?_⟩
  intro s s' L hL1 hL c c' hc hc' ζ hζ hζ' hζδ
  obtain ⟨Q, -, -, -, hQ⟩ :=
    SpincBundle.Ends.exists_equation_eq ((P.toLine L).change c c').ends (P.toLine L).isForm_base
  have h1 : Q.equation () = ((P.toLine L).change c c').equation 1 := hQ
  have h2 := isNearTerm_equation hL hc hc'
  rw [← h1] at h2 ⊢
  exact (h (fun τ => (hL.norm_sub_le τ).trans (min_le_right _ _)) h2 hζ
    (hζ'.trans (core_subset P hL1)) fun x => (hζδ x).trans (min_le_right _ _)).mono
      (by linarith [min_le_left (ρ / 2) δ]) le_rfl

/-- **The equation of a short step**: its continuation map counts the monopoles of one regular
equation.  The perturbations at the ends, the one-forms of the path and a small one-form act. -/
theorem exists_forall_isShortMap_equation [MeasurableSpace Y] [BorelSpace Y] (t : T) {ρ₀ η : ℝ}
    (hρ₀ : 0 < ρ₀) (hη : 0 < η) : ∃ δ > 0, ∀ ρ > 0, ρ ≤ δ → ∀ {s s'}, ‖s - t‖ ≤ δ →
      ‖s' - s‖ ≤ ρ / 4 → ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change},
      P.IsNearChange ρ c → P.IsNearChange ρ c' → P.KeepsNear t ρ₀ 98 c c' →
      ∀ (hr : c.datum.IsRegular) d (hr' : c'.datum.IsRegular) d' {ε : ℝ}, 0 < ε →
        let L : TimeLine s s' := .step s s'
        let W : (P.line L).Continuation (hr.counted d) (hr'.counted d') :=
          ((P.toLine L).change c c').ends
        ∃ F, P.IsShortMap s ρ hr d hr' d' F ∧ ∃ (e : ℤˣ) (b : _) (Q : (P.line L).Family Unit)
          (hQ : Q.IsRegularOver W (fun _ _ => ()) univ 2), W.IsComplexSign e ∧
          IsSmallForm (P.frame t) ε ![-1, 0] b ∧ Q.metric () = 1 ∧
          P.IsNearTerm L c.perturbation c'.perturbation η 5 (Q.term ()) ∧
          (∀ v, Q.term () v = ((P.comp L.contDiff).datum 0).pathEquiv (0, fun r =>
            P.stepPerturbation s s' c.perturbation c'.perturbation b r
              ((P.comp L.contDiff).slice v r))) ∧
          e • W.map hQ.hasRegularEnds.toIsCylindrical = F := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  borelize Y
  obtain ⟨ρ₂, hρ₂, -, h₂⟩ := exists_keeps_equation P t (m := 2) (by norm_num) hρ₀
  obtain ⟨ρ₃, hρ₃, h₃⟩ := P.exists_isNearTerm_equation_add t hη
  obtain ⟨δ, hδ, e2, e3⟩ : ∃ δ > 0, δ ≤ ρ₂ ∧ δ ≤ ρ₃ :=
    ⟨min ρ₂ ρ₃, by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨δ / 5, by positivity, ?_⟩
  intro ρ hρ hρδ s s' hs hs' c c' hc hc' hk hr d hr' d' ε hε L W
  have hρδ' : ρ ≤ δ := by linarith
  have hL : L.IsSlow t δ 1 := TimeLine.isSlow_step (by linarith)
    ((norm_sub_le_norm_sub_add_norm_sub s' s t).trans (by linarith))
  let V := (P.toLine L).change c c'
  have hS₀ := isFormRange_inter_image (P := P) (L := L) (P.isLocalFrameOn t) (core_subset P rfl)
    (V.bundle.isFormRange_norm_le V.core hρ) hε
  obtain ⟨F, hF⟩ := SliceDatum.Line.exists_isMapOf (N := hr.counted d) (N' := hr'.counted d')
    (V := V) (C := univ) hS₀.two_smul fun ζ hζ => h₂ (L := L) (by norm_num [L, TimeLine.step])
      (hL.mono e2) (hk.of_le (by norm_num)) (hc.mono (hρδ'.trans e2))
      (hc'.mono (hρδ'.trans e2)) hr d hr' d' hζ.1.1 hζ.1.2.1
      fun x => (hζ.1.2.2 x).trans (hρδ'.trans e2)
  obtain ⟨e, he⟩ := P.exists_isComplexSign (L := L) (hr := hr) (d := d) (hr' := hr') (d' := d')
  refine ⟨e • F, .of_isMapOf (L := L) rfl (TimeLine.isSlow_step (by simp; positivity) hs') he
    (hF.mono fun ζ hζ => (mem_of_two_smul_mem hS₀ (mem_of_two_smul_mem hS₀ hζ)).1), ?_⟩
  obtain ⟨Q, hQ, -, ⟨ζ, hζ, h4⟩, rfl⟩ := hF
  obtain ⟨hζ', b, hb, rfl⟩ := mem_of_two_smul_mem hS₀ (mem_of_two_smul_mem hS₀ hζ)
  refine ⟨e, b, Q, hQ, he, hb, congrArg Equation.metric h4, ?_, fun v =>
    (congrFun (congrArg Equation.term h4) v).trans
      (term_add_formPath (c := c) (c' := c') rfl rfl b v), rfl⟩
  exact (congrArg (P.IsNearTerm L _ _ η 5) (congrArg Equation.term h4)).mpr (h₃ rfl (hL.mono e3)
    (hc.mono (hρδ'.trans e3)) (hc'.mono (hρδ'.trans e3)) hζ'.1 hζ'.2.1
      fun x => (hζ'.2.2 x).trans (hρδ'.trans e3))

/-- The entries of the map of a near equation come from flows on the moving cylinder. -/
private theorem exists_isLineFlow_of_map_ne_zero [MeasurableSpace Y] [BorelSpace Y] (t : T)
    (n : ℕ) : ∃ ρ > 0, ∀ {s s'} {L : TimeLine s s'}, L.bound = 1 → L.IsSlow t ρ 1 →
      ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change} {hr : c.datum.IsRegular} {d}
        {hr' : c'.datum.IsRegular} {d'}
        {W : (P.line L).Continuation (hr.counted d) (hr'.counted d')},
        ((P.toLine L).change c c').cylinders.IsShift W → ∀ {Q : (P.line L).Family Unit}
        (hQ : Q.IsRegularOver W (fun _ _ => ()) univ 2), Q.metric () = 1 →
        P.IsNearTerm L c.perturbation c'.perturbation ρ n (Q.term ()) →
        ∀ {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y},
        (∀ v, Q.term () v = ((P.comp L.contDiff).datum 0).pathEquiv
          (0, fun r => p r ((P.comp L.contDiff).slice v r))) → ∀ {g g'},
          W.map hQ.hasRegularEnds.toIsCylindrical (single g 1) g' ≠ 0 →
            ∃ z x y, (P.comp L.contDiff).IsLineFlow p univ z ∧
              TendsToField (P.frame s) atBot z x ∧ TendsToField (P.frame s') atTop z y ∧
              g.IsRepresentedBy x ∧ g'.IsRepresentedBy y ∧
              (∀ k, c.datum.HasDegree x k → c'.datum.HasDegree y k) ∧
              ∀ a b, a ≤ b → ∫ r in a..b, fieldNorm (P.frame t) 0
                (timeDeriv 1 (fun r => P.transfer (L.toFun r) t (z r)) r) ^ 2 ≤
                  64 * (c.datum.value x 0 - c'.datum.value y 0) + 64 := by
  obtain ⟨ρ, hρ, h⟩ := P.exists_forall_isLineFlow t n
  refine ⟨ρ, hρ, ?_⟩
  intro s s' L hL1 hL c c' hr d hr' d' W hW Q hQ hQ1 hQn p hQp g g' hg
  have : Finite (hr'.counted d').CriticalClass :=
    (hr'.counted d').isRegular.finite_criticalClass
  obtain ⟨l, v, hv, hz, hd⟩ := exists_isSolution_of_entries_ne_zero
    (hP := hQ.hasRegularEnds.toIsCylindrical) (U := univ) (a := g) (b := g') fun h2 => hg
      ((AdmissibleFloer.mapOfMatrix_single_apply _ _ _ _).trans ((one_mul _).trans h2))
  obtain ⟨z, x, y, h1, h2, h3, h4, h5, h6, h7⟩ := h hL1 hL hW hQ1
    hQ.hasRegularEnds.toIsCylindrical hQn (fun v _ => hQp v) hv hz (j := 0) (by rwa [neg_zero])
  exact ⟨z, x, y, h1, h2, h3, h4, h5, fun k hk => add_zero k ▸ h6 k hk, h7⟩

/-- **The map of a short step** counts the monopoles of one equation, and comes from flows on the
moving cylinder. -/
theorem exists_forall_isShortMap [MeasurableSpace Y] [BorelSpace Y] (t : T) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) : ∃ δ > 0, ∀ ρ > 0, ρ ≤ δ → ∀ {s s'}, ‖s - t‖ ≤ δ → ‖s' - s‖ ≤ ρ / 4 →
      ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change}, P.IsNearChange ρ c →
      P.IsNearChange ρ c' → P.KeepsNear t ρ₀ 98 c c' →
      ∀ (hr : c.datum.IsRegular) d (hr' : c'.datum.IsRegular) d' {ε : ℝ}, 0 < ε →
        ∃ F, P.IsShortMap s ρ hr d hr' d' F ∧ P.IsStepCount t ε hr d hr' d' F ∧ ∀ g g',
          F (single g 1) g' ≠ 0 → ∃ b z x y, IsSmallForm (P.frame t) ε ![-1, 0] b ∧
            (P.comp (TimeLine.step s s').contDiff).IsLineFlow
              (P.stepPerturbation s s' c.perturbation c'.perturbation b) univ z ∧
            TendsToField (P.frame s) atBot z x ∧ TendsToField (P.frame s') atTop z y ∧
            g.IsRepresentedBy x ∧ g'.IsRepresentedBy y ∧
            (∀ k, c.datum.HasDegree x k → c'.datum.HasDegree y k) ∧
            ∀ a b, a ≤ b → ∫ r in a..b, fieldNorm (P.frame t) 0
              (timeDeriv 1 (fun r => P.transfer ((TimeLine.step s s').toFun r) t (z r)) r) ^ 2 ≤
                64 * (c.datum.value x 0 - c'.datum.value y 0) + 64 := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  borelize Y
  obtain ⟨ρ₁, hρ₁, h₁⟩ := P.exists_isLineFlow_of_map_ne_zero t 5
  obtain ⟨ρ₂, hρ₂, h₂⟩ := P.exists_forall_isShortMap_equation t hρ₀ hρ₁
  refine ⟨min (ρ₁ / 5) ρ₂, by positivity, ?_⟩
  intro ρ hρ hρδ s s' hs hs' c c' hc hc' hk hr d hr' d' ε hε
  obtain ⟨e1, e2⟩ := le_min_iff.1 hρδ
  obtain ⟨e3, e4⟩ := le_min_iff.1 hs
  obtain ⟨F, hF, e, b, Q, hQ, he, hb, hQ1, hQn, hQp, hQF⟩ :=
    h₂ ρ hρ e2 e4 hs' hc hc' hk hr d hr' d' hε
  refine ⟨F, hF, ⟨e, b, Q, hQ, he, hb, hQ1, hQp, hQF.symm⟩, fun g g' hg => ?_⟩
  obtain ⟨z, x, y, h⟩ := h₁ (L := .step s s') rfl (TimeLine.isSlow_step (by linarith)
    ((norm_sub_le_norm_sub_add_norm_sub s' s t).trans (by linarith)))
    (SpincBundle.Ends.isShift_late _ _) hQ hQ1 hQn hQp (g := g) (g' := g')
    fun h => hg (hQF ▸ (congrArg (e • ·) h).trans (smul_zero _))
  exact ⟨b, z, x, y, hb, h⟩

end FurtherProofs.MonopoleKnot.DataPath
