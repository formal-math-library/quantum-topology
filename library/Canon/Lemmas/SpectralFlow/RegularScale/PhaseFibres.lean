/-
Solutions of a semilinear equation modulo phases and a discrete group.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Rotation
import Canon.Lemmas.SpectralFlow.RegularScale.SmoothSolutions

/-!
# Quotients of solutions by phases and affine symmetries

Let `J` generate phase rotations on the unknowns of a semilinear equation and let `R` relate each
solution to its rotations.  Suppose that related solutions whose parts fixed by the rotations are
close differ by a rotation only, and that any two related solutions are exchanged by an affine map
bounded in order four that keeps solutions and their relation class.  For a map `q` of the zeros in
order four that identifies exactly the related ones this gives the hypotheses of
`SpectralFlow.SemilinearEquation.exists_isManifold_solutions` on fibres and on neighbouring points
of one fibre.

## Main results

* `SpectralFlow.SemilinearEquation.domMap_fibre`: fibres are locally orbits.
* `SpectralFlow.SemilinearEquation.domMap_deck`: smooth maps between points of one fibre.
-/

open Module Filter Topology UniformSpace
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace SpectralFlow.SemilinearEquation

open ParametrisedTransversality (rotatePhase)

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} (D : SemilinearEquation hT) {J : S →ₗ[ℝ] S}
  (hJb : hT.IsScaleBounded (3 + 1) (3 + 1) J) (hPJ : ∀ u, D.P (J u) = J u)
  (hJ3 : ∀ u, J (J (J u)) = -J u)

/-- A smooth section of unknowns in order four. -/
abbrev point {p : S} (hp : D.P p = p) : D.dom 3 :=
  ⟨hT.embed (3 + 1) p, SolvableOperator.embed_mem_part _ hp⟩

include hPJ in
/-- A rotation of a section of unknowns lies in the unknowns. -/
theorem apply_P_rotate {p : S} (hp : D.P p = p) (c : ℂ) :
    D.P (p + c.im • J p + (1 - c.re) • J (J p)) = p + c.im • J p + (1 - c.re) • J (J p) := by
  simp [hp, hPJ]

/-- A rotation of a smooth section. -/
theorem rotatePhase_point {p : S} (hp : D.P p = p) (c : ℂ) :
    rotatePhase (D.domMap hJb hPJ) c (D.point hp) = D.point (D.apply_P_rotate hPJ hp c) :=
  Subtype.ext (D.coe_rotatePhase_domMap hJb hPJ rfl c)

/-- A zero in order four is a smooth solution. -/
theorem exists_point_eq {x : D.dom 3} (hx : D.eqMap le_rfl x = 0) :
    ∃ p, ∃ hp : D.P p = p, x = D.point hp ∧ T p + D.B p p + D.src = 0 := by
  obtain ⟨⟨hp, h0⟩, hpx⟩ := D.solution_spec ⟨x, hx⟩
  exact ⟨_, hp, Subtype.ext hpx.symm, h0⟩

/-- A smooth solution is a zero in order four. -/
theorem eqMap_point {p : S} (hp : D.P p = p) (h0 : T p + D.B p p + D.src = 0) :
    D.eqMap le_rfl (D.point hp) = 0 :=
  (D.solutionPoint ⟨hp, h0⟩).2

variable {R : S → S → Prop} {N : Type*}
  {q : {x // D.domMap hJb hPJ x ≠ 0 ∧ D.eqMap le_rfl x = 0} → N}
  (hq : ∀ y z p p' (hp : D.P p = p) (hp' : D.P p' = p'), y.1 = D.point hp → z.1 = D.point hp' →
    (q y = q z ↔ R p p'))

include hJ3 hq in
/-- **Fibres are locally orbits.** -/
theorem domMap_fibre
    (hrot : ∀ p, D.P p = p → T p + D.B p p + D.src = 0 → ∀ c : ℂ, ‖c‖ = 1 →
      R p (p + c.im • J p + (1 - c.re) • J (J p)))
    (hdisc : ∃ δ > (0 : ℝ), ∀ p p', D.P p = p → D.P p' = p' → T p + D.B p p + D.src = 0 →
      T p' + D.B p' p' + D.src = 0 → R p p' →
      ‖hT.embed (3 + 1) ((p' + J (J p')) - (p + J (J p)))‖ < δ →
      ∃ c : ℂ, ‖c‖ = 1 ∧ p' = p + c.im • J p + (1 - c.re) • J (J p))
    (x : {x // D.domMap hJb hPJ x ≠ 0 ∧ D.eqMap le_rfl x = 0}) :
    ∃ W : Set (D.dom 3), IsOpen W ∧ x.1 ∈ W ∧
      (∀ y : {x // D.domMap hJb hPJ x ≠ 0 ∧ D.eqMap le_rfl x = 0}, y.1 ∈ W → ∀ c : ℂ, ‖c‖ = 1 →
        rotatePhase (D.domMap hJb hPJ) c y.1 ∈ W) ∧
      ∀ y z : {x // D.domMap hJb hPJ x ≠ 0 ∧ D.eqMap le_rfl x = 0}, y.1 ∈ W → z.1 ∈ W →
        (q y = q z ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ z.1 = rotatePhase (D.domMap hJb hPJ) c y.1) := by
  obtain ⟨δ, hδ, hdisc⟩ := hdisc
  let K : D.dom 3 →L[ℝ] D.dom 3 :=
    ContinuousLinearMap.id ℝ _ + (D.domMap hJb hPJ).comp (D.domMap hJb hPJ)
  have hK : ∀ c y, K (rotatePhase (D.domMap hJb hPJ) c y) = K y := fun c y => by
    simp only [K, rotatePhase, _root_.add_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
      D.domMap_cube hJb hPJ hJ3, map_neg]
    module
  have hKp : ∀ {p} (hp : D.P p = p),
      (K (D.point hp) : Completion S) = hT.embed (3 + 1) (p + J (J p)) := fun {p} hp => by
    simp [K, coe_domMap, SolvableOperator.scaleMap_embed]
  refine ⟨{y | ‖K y - K x.1‖ < δ / 2}, isOpen_lt (by fun_prop) continuous_const,
    by simpa using half_pos hδ, fun y hy c _ => by simpa [hK] using hy, fun y z hy hz => ?_⟩
  obtain ⟨p, hp, hyp, hp0⟩ := D.exists_point_eq y.2.2
  obtain ⟨p', hp', hzp, hp0'⟩ := D.exists_point_eq z.2.2
  rw [hq y z p p' hp hp' hyp hzp, hyp, hzp]
  simp only [D.rotatePhase_point hJb hPJ hp, Subtype.mk.injEq, (hT.embed_injective _).eq_iff]
  refine ⟨fun h => hdisc p p' hp hp' hp0 hp0' h ?_, fun ⟨c, hc, he⟩ => he ▸ hrot p hp hp0 c hc⟩
  rw [map_sub, ← hKp hp, ← hKp hp', ← Submodule.coe_sub, ← Submodule.coe_norm, ← hyp, ← hzp]
  calc ‖K z.1 - K y.1‖ = ‖(K z.1 - K x.1) - (K y.1 - K x.1)‖ := by congr 1; abel
    _ ≤ ‖K z.1 - K x.1‖ + ‖K y.1 - K x.1‖ := norm_sub_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add hz hy
    _ = δ := add_halves δ

include hq in
/-- **Points of one fibre are related nearby by smooth maps.** -/
theorem domMap_deck
    (hdeck : ∀ p p', D.P p = p → D.P p' = p' → T p + D.B p p + D.src = 0 →
      T p' + D.B p' p' + D.src = 0 → R p p' →
      ∃ (L : S →ₗ[ℝ] S) (v : S), hT.IsScaleBounded (3 + 1) (3 + 1) L ∧
        (∀ u, D.P (L u) = L u) ∧ D.P v = v ∧ p' = L p + v ∧
        ∀ w, D.P w = w → T w + D.B w w + D.src = 0 →
          T (L w + v) + D.B (L w + v) (L w + v) + D.src = 0 ∧ R (L w + v) w ∧
            (J w ≠ 0 → J (L w + v) ≠ 0))
    (y z : {x // D.domMap hJb hPJ x ≠ 0 ∧ D.eqMap le_rfl x = 0}) (h : q y = q z) :
    ∃ F : D.dom 3 → D.dom 3, ContDiffAt ℝ ∞ F y.1 ∧ F y.1 = z.1 ∧
      ∀ᶠ w : {x // D.domMap hJb hPJ x ≠ 0 ∧ D.eqMap le_rfl x = 0} in 𝓝 y,
        ∃ h : D.domMap hJb hPJ (F w.1) ≠ 0 ∧ D.eqMap le_rfl (F w.1) = 0,
          q ⟨F w.1, h⟩ = q w := by
  obtain ⟨p, hp, hyp, hp0⟩ := D.exists_point_eq y.2.2
  obtain ⟨p', hp', hzp, hp0'⟩ := D.exists_point_eq z.2.2
  obtain ⟨L, v, hL, hPL, hv, he, hmap⟩ :=
    hdeck p p' hp hp' hp0 hp0' ((hq y z p p' hp hp' hyp hzp).1 h)
  have hLv : ∀ w, D.P (L w + v) = L w + v := fun w => by rw [map_add, hv, hPL]
  let F : D.dom 3 → D.dom 3 := fun x =>
    D.domMap hL hPL x + D.point hv
  have hF : ∀ {w} (hw : D.P w = w), F (D.point hw) = D.point (hLv w) := fun {w} hw =>
    Subtype.ext (by simp [F, coe_domMap, SolvableOperator.scaleMap_embed])
  refine ⟨F, (ContinuousLinearMap.contDiff _).contDiffAt.add contDiffAt_const, ?_,
    Eventually.of_forall fun w => ?_⟩
  · rw [hyp, hzp, hF hp]
    exact Subtype.ext (congrArg (hT.embed (3 + 1)) he.symm)
  obtain ⟨r, hr, hwr, hr0⟩ := D.exists_point_eq w.2.2
  obtain ⟨hz0, hR, hne⟩ := hmap r hr hr0
  have hFw : F w.1 = D.point (hLv r) := by rw [hwr, hF hr]
  have hmem : D.domMap hJb hPJ (F w.1) ≠ 0 ∧ D.eqMap le_rfl (F w.1) = 0 := by
    rw [hFw]
    exact ⟨fun h0 => hne (fun hJ0 => w.2.1 (hwr ▸ (D.domMap_eq_zero_iff hJb hPJ rfl).2 hJ0))
      ((D.domMap_eq_zero_iff hJb hPJ rfl).1 h0), D.eqMap_point _ hz0⟩
  exact ⟨hmem, (hq ⟨F w.1, hmem⟩ w _ r (hLv r) hr hFw hwr).2 hR⟩

end SpectralFlow.SemilinearEquation
