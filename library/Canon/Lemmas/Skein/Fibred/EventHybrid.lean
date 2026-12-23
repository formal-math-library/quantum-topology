/-
The hybrid germ at an event of the shadows of a family of band germs.
-/
import Canon.Lemmas.Skein.Fibred.ShadowIsotopy
import Canon.Lemmas.Skein.Fibred.HybridFamily

/-!
# The hybrid germ at an event

* `Skein.Fibred.IsLocalFamily.exists_hybrid_localEq`: let a smooth family of band germs move only
  over a disc of the base chart of a fibre chart, with regular shadows of the cores at all times
  of `[a, b]` except one time `c`, at which the shadows are regular away from one point.  For
  times `a' < c < b'` close to `c` the hybrid germ, which is the germ of the time `b'` near the
  point and the germ of the time `a'` away from it, is a band germ with regular shadows; shadow
  diagrams at the times `a` and `a'` are locally equal in the domain of the chart, and so are
  shadow diagrams of the hybrid and at the time `b`.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

/-- **The hybrid germ at an event.**  Let
a smooth family of band germs move only over a disc of the base chart `e` of a fibre chart, with
regular shadows of the cores at all times of `[a, b]` except one time `c` strictly in between,
at which the shadows are regular away from the point `e.symm x₀`.  Then for every `ρ > 0` there
are a smooth slope function `σ` of period `1` on the parameter lines, with values in `[0, 1]`,
equal to `1` where the shadow of the core at the time `c` lies within `ρ / 2` of `x₀` in the
chart and to `0` where it does not lie within `ρ`, and `δ > 0` such that for all times
`c - δ < a' < c < b' < c + δ`: the hybrid `H i (s, t) = G (a' + (b' - a') σ i s) i (s, t)`, which
is the germ of the time `b'` near the point and the germ of the time `a'` away from it, is a
band germ whose cores have regular shadows; shadow diagrams at the times `a` and `a'` are
locally equal in the domain of the chart, with factor `1`, for the diagrams of the marked
surface `(F, B)`; and so are shadow diagrams of the hybrid and at the time `b`. -/
theorem IsLocalFamily.exists_hybrid_localEq [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) {B : Set F} (hB : B ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {r : ℝ} {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1)
    (hreg : ∀ u ∈ Set.Icc a b, u ≠ c → IsRegularOver o p (fun i s => G u i (s, 0)) Set.univ)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hc : IsRegularOver o p (fun i s => G c i (s, 0)) {e.symm x₀}ᶜ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (σ : Fin n → ℝ → ℝ) (δ : ℝ), 0 < δ ∧ (∀ i, ContDiff ℝ ∞ (σ i)) ∧
      (∀ i s, σ i (s + 1) = σ i s) ∧ (∀ i s, σ i s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i s, p (G c i (s, 0)) ∈ e.symm '' Metric.closedBall x₀ (ρ / 2) → σ i s = 1) ∧
      (∀ i s, p (G c i (s, 0)) ∉ e.symm '' Metric.ball x₀ ρ → σ i s = 0) ∧
      ∀ a' b' : ℝ, c - δ < a' → a' < c → c < b' → b' < c + δ →
        a ≤ a' ∧ b' ≤ b ∧
        IsBandGerm I (fun i (q : ℝ × ℝ) => G (a' + (b' - a') * σ i q.1) i q) ∧
        IsRegularOver o p (fun i s => G (a' + (b' - a') * σ i s) i (s, 0)) Set.univ ∧
        (∀ Da Da' : SurfaceDiagram (∅ : Set F),
          IsShadowDiagram o p (fun i s => G a i (s, 0)) Da →
          IsShadowDiagram o p (fun i s => G a' i (s, 0)) Da' →
          LocalEq T R A B e.source 0 Da Da') ∧
        ∀ DH Db : SurfaceDiagram (∅ : Set F),
          IsShadowDiagram o p (fun i s => G (a' + (b' - a') * σ i s) i (s, 0)) DH →
          IsShadowDiagram o p (fun i s => G b i (s, 0)) Db →
          LocalEq T R A B e.source 0 DH Db := by
  obtain ⟨σ, δ, hδ, hσsm, hσper, hσ01, hσ1, hσ0, hfam⟩ :=
    hloc.exists_hybrid_family hp.1 hψ hG ha hac hcb hb hreg hc hρ
  refine ⟨σ, δ, hδ, hσsm, hσper, hσ01, hσ1, hσ0, fun a' b' ha' ha'c hcb' hb' => ?_⟩
  obtain ⟨haa', hb'b, hG'fam, hG'loc, hregG'⟩ := hfam a' b' ha' ha'c hcb' hb'
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hb'01 : b' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- the family starts at the hybrid and ends at the germ of the time `b'`
  have e0 : (fun i (q : ℝ × ℝ) => G (a' + (b' - a') * (σ i q.1 + 0 * (1 - σ i q.1))) i q) =
      fun i q => G (a' + (b' - a') * σ i q.1) i q := by
    funext i q
    simp only [zero_mul, add_zero]
  have e0' : (fun i s => G (a' + (b' - a') * (σ i s + 0 * (1 - σ i s))) i (s, 0)) =
      fun i s => G (a' + (b' - a') * σ i s) i (s, 0) := by
    funext i s
    simp only [zero_mul, add_zero]
  have e1' : (fun i s => G (a' + (b' - a') * (σ i s + 1 * (1 - σ i s))) i (s, 0)) =
      fun i s => G b' i (s, 0) := by
    funext i s
    congr 1
    ring
  have hregb' : IsRegularOver o p (fun i s => G b' i (s, 0)) univ :=
    hreg b' ⟨by linarith, hb'b⟩ (ne_of_gt hcb')
  refine ⟨haa', hb'b, ?_, ?_, fun Da Da' hDa hDa' => ?_, fun DH Db hDH hDb => ?_⟩
  · have h1 : IsBandGerm I
        fun i (q : ℝ × ℝ) => G (a' + (b' - a') * (σ i q.1 + 0 * (1 - σ i q.1))) i q :=
      hG'fam.2 0 h01
    rwa [e0] at h1
  · have h1 := hregG' 0 h01
    rwa [e0'] at h1
  · exact localEq_of_forall_isRegularOver hp hB hψ hG.isCoreFamily hloc.isLocalCoreFamily ha haa'
      (by linarith) (fun u hu => hreg u ⟨hu.1, by linarith [hu.2]⟩
        (ne_of_lt (lt_of_le_of_lt hu.2 ha'c))) hDa hDa'
  · obtain ⟨Db', hDb'⟩ := exists_isShadowDiagram hp (hG.2 b' hb'01).isCoreSystem hregb'
    have h1 : LocalEq T R A B e.source 0 DH Db' := by
      refine localEq_of_forall_isRegularOver hp hB hψ hG'fam.isCoreFamily
        hG'loc.isLocalCoreFamily
        le_rfl zero_le_one le_rfl (fun v hv => hregG' v hv) ?_ ?_
      · show IsShadowDiagram o p
          (fun i s => G (a' + (b' - a') * (σ i s + 0 * (1 - σ i s))) i (s, 0)) DH
        rw [e0']
        exact hDH
      · show IsShadowDiagram o p
          (fun i s => G (a' + (b' - a') * (σ i s + 1 * (1 - σ i s))) i (s, 0)) Db'
        rw [e1']
        exact hDb'
    have h2 : LocalEq T R A B e.source 0 Db' Db :=
      localEq_of_forall_isRegularOver hp hB hψ hG.isCoreFamily hloc.isLocalCoreFamily
        (by linarith)
        hb'b hb (fun u hu => hreg u ⟨by linarith [hu.1], hu.2⟩
          (ne_of_gt (lt_of_lt_of_le hcb' hu.1))) hDb' hDb
    exact (h1.trans e.open_source h2).congr (add_zero 0)

end Skein.Fibred
