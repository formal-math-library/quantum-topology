/-
The Tait numbers of a diagram are determined by the ambient isotopy class of its bands.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.StrandCount
import Canon.Lemmas.Skein.MarkedReidemeister.Carried
import Canon.Lemmas.Skein.MarkedReidemeister.Symmetry
import Canon.Lemmas.Skein.SameBands.CollarSwitch
import Canon.Lemmas.Diagram.MarkedShadow.Reorient
import Canon.Lemmas.Skein.Fibred.CoreFamilyOps
import Canon.Lemmas.Skein.MarkedReidemeister.CoreFamilyMoves

/-!
# The Tait numbers are invariants of the bands

Let the bands `b₀` realise the marked diagram `D₀` and the bands `b₁` the marked diagram `D₁`,
and let a diffeotopy of the manifold carry the `i`-th band of `b₀` onto the `i'`-th band of
`b₁`.  Then the Tait numbers of the two components agree
(`Diagram.MarkedDiagram.tait_eq_of_image_eq`).

The Tait number of a component is read off the band: two parallel strands of a thin band cross
each other, with signs, `2 k²` times the Tait number (`k` the number of turns of a strand;
`Diagram.MarkedDiagram.eventually_mixedTait_strand`).  The two strands of the first band are
joined to two strands of the second by a family of core systems: thin strands are widened
(`Skein.IsTwistedBandFamily.isCoreFamily_levelStrand`), carried along by the diffeotopy
(`Skein.Fibred.IsCoreSystem.isCoreFamily_stage`) and moved inside the common band from the
levels of one parametrisation to the levels of the other
(`Skein.IsTwistedBandFamily.exists_isCoreFamily_collar`).  Along a family of core systems the
marked shadows change by isotopies and moves
(`Diagram.MarkedDiagram.exists_moveChain_of_isCoreFamily`), which do not change the signed count
of the crossings of two different curves (`Diagram.MarkedDiagram.MoveChain.mixedTait_eq`).
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {b : Fin n → ℝ × ℝ → M}

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- An injective map does not change the number of turns of the level curves of a band. -/
theorem turns_comp_of_injective {N : Type*} {f : M → N} (hf : Injective f)
    (b : Fin n → ℝ × ℝ → M) (i : Fin n) : turns (fun j q => f (b j q)) i = turns b i := by
  have h : (∀ s u, f (b i (s + 2 * Real.pi, u)) = f (b i (s, u))) ↔
      ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u) :=
    ⟨fun h s u => hf (h s u), fun h s u => congrArg f (h s u)⟩
  unfold turns
  classical exact if_congr h rfl rfl

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- Running bands through backwards does not change the number of turns of their level
curves. -/
theorem turns_flipParam (b : Fin n → ℝ × ℝ → M) (ε : Fin n → Bool) (i : Fin n) :
    turns (fun j (q : ℝ × ℝ) => b j (Diagram.PlaneDiagram.flipParam (ε j) q.1, q.2)) i =
      turns b i := by
  have h : (∀ s u, b i (Diagram.PlaneDiagram.flipParam (ε i) (s + 2 * Real.pi), u) =
      b i (Diagram.PlaneDiagram.flipParam (ε i) s, u)) ↔
      ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u) := by
    cases ε i
    · exact Iff.rfl
    · simp only [Diagram.PlaneDiagram.flipParam, cond_true]
      constructor
      · intro h s u
        have h1 := h (-(s + 2 * Real.pi)) u
        have e1 : -(-(s + 2 * Real.pi) + 2 * Real.pi) = s := by ring
        rw [e1, neg_neg] at h1
        exact h1.symm
      · intro h s u
        have h1 := h (-(s + 2 * Real.pi)) u
        have e1 : -(s + 2 * Real.pi) + 2 * Real.pi = -s := by ring
        rw [e1] at h1
        exact h1.symm
  unfold turns
  classical exact if_congr h rfl rfl

namespace Fibred

/-- **A core system along a diffeotopy.**  The stages of a diffeomorphism of `ℝ × M` which
preserves the time carry a core system through a smooth family of core systems. -/
theorem IsCoreSystem.isCoreFamily_stage {m : ℕ} {c : Fin m → ℝ → M} (hc : IsCoreSystem I c)
    (Φ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M)) (h1 : ∀ q, (Φ q).1 = q.1) :
    IsCoreFamily I fun u k s => (Φ (u, c k s)).2 := by
  refine ⟨fun k => ?_, fun u _ => ?_⟩
  · have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) ∞ fun q : ℝ × ℝ => (q.1, c k q.2) :=
      contDiff_fst.contMDiff.prodMk ((hc.1 k).comp contDiff_snd.contMDiff)
    exact contMDiff_snd.comp (Φ.contMDiff.comp h)
  · obtain ⟨ψ, hψ⟩ := exists_diffeomorph_forall_apply_eq_snd Φ h1 u
    have h := hc.comp_diffeomorph ψ
    simp only [hψ] at h
    exact h

end Fibred

variable [T2Space M] [IsManifold I ∞ M]

/-- **Widening level strands.**  The level curves of the `i`-th band at the levels `ρ u · ℓ k`,
for a smooth factor `ρ` with values in `(0, 1]`, form a smooth family of core systems. -/
theorem IsTwistedBandFamily.isCoreFamily_levelStrand (hb : IsTwistedBandFamily I b) (i : Fin n)
    {ℓ : Fin 2 → ℝ} (h0 : ∀ k, ℓ k ≠ 0) (h1 : ∀ k, |ℓ k| ≤ 1) (hne : |ℓ 0| ≠ |ℓ 1|)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ01 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < ρ u ∧ ρ u ≤ 1) :
    Fibred.IsCoreFamily I fun u k s => b i (turns b i * (2 * Real.pi * s), ρ u * ℓ k) := by
  refine ⟨fun k => ?_, fun u hu => ?_⟩
  · have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => (turns b i * (2 * Real.pi * q.2), ρ q.1 * ℓ k) :=
      (contDiff_const.mul (contDiff_const.mul contDiff_snd)).prodMk
        ((hρ.comp contDiff_fst).mul contDiff_const)
    exact (hb.1 i).comp h.contMDiff
  · obtain ⟨hpos, hle⟩ := hρ01 u hu
    refine hb.isCoreSystem_levelStrand i (ℓ := fun k => ρ u * ℓ k)
      (fun k => mul_ne_zero hpos.ne' (h0 k)) (fun k => ?_) ?_
    · rw [abs_mul, abs_of_pos hpos]
      calc ρ u * |ℓ k| ≤ 1 * 1 := mul_le_mul hle (h1 k) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [abs_mul, abs_mul]
      exact fun h => hne (mul_left_cancel₀ (abs_ne_zero.2 hpos.ne') h)

end Skein

namespace Diagram.MarkedDiagram

open Skein Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace H' F] [IsManifold J ∞ F] {n n' : ℕ}

/-- **The Tait numbers are invariants of the bands.**  Let `p : M → F` be the projection of a
smooth `I`-bundle with zero section.  If the bands `b₀` realise the marked diagram `D₀`, the
bands `b₁` realise `D₁`, and the time one map of a diffeotopy carries the `i`-th band of `b₀`
onto the `i'`-th band of `b₁`, then the `i`-th curve of `D₀` and the `i'`-th curve of `D₁` have
the same Tait number. -/
theorem tait_eq_of_image_eq (hE : Module.finrank ℝ E = 3) (hE' : Module.finrank ℝ E' = 2)
    (o : Manifold.Orientation I M) {p : M → F} {sec : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p sec)
    {D₀ : MarkedDiagram J F n} {D₁ : MarkedDiagram J F n'} {b₀ : Fin n → ℝ × ℝ → M}
    {b₁ : Fin n' → ℝ × ℝ → M} (h₀ : IsRealizationBand D₀ o p b₀)
    (h₁ : IsRealizationBand D₁ o p b₁)
    (Φ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M)) (hΦ1 : ∀ q, (Φ q).1 = q.1)
    (hΦ0 : ∀ x, Φ (0, x) = (0, x)) {i : Fin n} {i' : Fin n'}
    (h : (fun x => (Φ (1, x)).2) '' Skein.band b₀ i = Skein.band b₁ i') :
    D₀.tait i = D₁.tait i' := by
  have hp : IsFibred o p := isFibred_of_isIBundleWithZeroSection hE hE' hps o
  have hsec := hps.isSectioned
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the image of the first family under the time one map
  obtain ⟨ψ, hψ⟩ := exists_diffeomorph_forall_apply_eq_snd Φ hΦ1 1
  have hbΦ : IsTwistedBandFamily I fun j q => (Φ (1, b₀ j q)).2 := h₀.1.stage Φ hΦ1 1
  have hband : band (fun j q => (Φ (1, b₀ j q)).2) i = band b₁ i' :=
    (band_comp (fun x => (Φ (1, x)).2) b₀ i).trans h
  obtain ⟨l, l', ε, C₂, hl, hl01, hl', hl'01, hC₂, hC₂0, hC₂1⟩ :=
    hbΦ.exists_isCoreFamily_collar h₁.1 hband
  have hTΦ : turns (fun j q => (Φ (1, b₀ j q)).2) i = turns b₀ i :=
    turns_comp_of_injective (f := fun x => (Φ (1, x)).2)
      (fun x y hxy => ψ.injective ((hψ x).trans (hxy.trans (hψ y).symm))) b₀ i
  have hT₁ : turns b₁ i' = turns b₀ i :=
    (hbΦ.turns_eq_of_band_eq h₁.1 hband).symm.trans hTΦ
  -- the second family run through in the direction of the collar switch
  have h₁' : IsRealizationBand ((D₁.reindex (Equiv.refl _)).reorient fun _ => ε) o p
      fun j q => b₁ j (PlaneDiagram.flipParam ε q.1, q.2) :=
    h₁.reorient_reindex (Equiv.refl _) fun _ => ε
  have hT₁' : turns (fun j (q : ℝ × ℝ) => b₁ j (PlaneDiagram.flipParam ε q.1, q.2)) i' =
      turns b₀ i := (turns_flipParam b₁ (fun _ => ε) i').trans hT₁
  have htait : ((D₁.reindex (Equiv.refl _)).reorient fun _ => ε).tait i' = D₁.tait i' := by
    rw [tait_reorient', tait_reindex']
    rfl
  -- thin strands of the two families, with their marked shadows and crossing counts
  obtain ⟨w₀, hw₀, hw₀1, ⟨-, X₀, hX₀⟩, hcount₀⟩ : ∃ w : ℝ, 0 < w ∧ w < 1 ∧
      (IsCoreSystem I (fun k s => b₀ i (turns b₀ i * (2 * Real.pi * s), w * l k)) ∧
        ∃ X : MarkedDiagram J F 2,
          X.IsMarkedShadow o p fun k s => b₀ i (turns b₀ i * s, w * l k)) ∧
      ∀ X : MarkedDiagram J F 2,
        X.IsMarkedShadow o p (fun k s => b₀ i (turns b₀ i * s, w * l k)) →
        X.mixedTait 0 1 = 2 * (turns b₀ i : ℤ) ^ 2 * D₀.tait i := by
    obtain ⟨w, hw, ⟨h1, h2⟩, h3⟩ :=
      (((eventually_exists_isMarkedShadow_strand hE' hp hsec h₀ i (fun k => (hl k).1) hl01).and
        (eventually_mixedTait_strand hp hsec h₀ i (fun k => (hl k).1) hl01)).and
        (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))).exists_gt
    exact ⟨w, hw, h3, h1 hw.ne', h2 hw.ne'⟩
  obtain ⟨w₁, hw₁, hw₁1, ⟨-, X₁, hX₁⟩, hcount₁⟩ : ∃ w : ℝ, 0 < w ∧ w < 1 ∧
      (IsCoreSystem I (fun k s => b₁ i' (PlaneDiagram.flipParam ε
          (turns (fun j (q : ℝ × ℝ) => b₁ j (PlaneDiagram.flipParam ε q.1, q.2)) i' *
            (2 * Real.pi * s)), w * l' k)) ∧
        ∃ X : MarkedDiagram J F 2,
          X.IsMarkedShadow o p fun k s => b₁ i' (PlaneDiagram.flipParam ε
            (turns (fun j (q : ℝ × ℝ) => b₁ j (PlaneDiagram.flipParam ε q.1, q.2)) i' * s),
            w * l' k)) ∧
      ∀ X : MarkedDiagram J F 2,
        X.IsMarkedShadow o p (fun k s => b₁ i' (PlaneDiagram.flipParam ε
            (turns (fun j (q : ℝ × ℝ) => b₁ j (PlaneDiagram.flipParam ε q.1, q.2)) i' * s),
            w * l' k)) →
        X.mixedTait 0 1 =
          2 * (turns (fun j (q : ℝ × ℝ) => b₁ j (PlaneDiagram.flipParam ε q.1, q.2)) i' : ℤ) ^ 2 *
            ((D₁.reindex (Equiv.refl _)).reorient fun _ => ε).tait i' := by
    obtain ⟨w, hw, ⟨h1, h2⟩, h3⟩ :=
      (((eventually_exists_isMarkedShadow_strand hE' hp hsec h₁' i' (fun k => (hl' k).1)
          hl'01).and
        (eventually_mixedTait_strand hp hsec h₁' i' (fun k => (hl' k).1) hl'01)).and
        (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))).exists_gt
    exact ⟨w, hw, h3, h1 hw.ne', h2 hw.ne'⟩
  -- the four families of core systems
  have hG₁ : IsCoreFamily I fun u k s =>
      b₀ i (turns b₀ i * (2 * Real.pi * s), ((1 - u) * w₀ + u) * l k) :=
    h₀.1.isCoreFamily_levelStrand i (fun k => (hl k).1) (fun k => (hl k).2) hl01
      (ρ := fun u => (1 - u) * w₀ + u) (by fun_prop) fun u hu => by
        have h1 : 0 ≤ u * (1 - w₀) := mul_nonneg hu.1 (by linarith)
        have h2 : u * (1 - w₀) ≤ 1 * (1 - w₀) :=
          mul_le_mul_of_nonneg_right hu.2 (by linarith)
        constructor <;> nlinarith
  have hG₂ : IsCoreFamily I fun u k s =>
      (Φ (u, b₀ i (turns b₀ i * (2 * Real.pi * s), l k))).2 :=
    (h₀.1.isCoreSystem_levelStrand i (fun k => (hl k).1) (fun k => (hl k).2)
      hl01).isCoreFamily_stage Φ hΦ1
  have hG₃ : IsCoreFamily I fun u k s => C₂ u k (2 * Real.pi * s) := hC₂
  have hG₄ : IsCoreFamily I fun u k s => b₁ i' (PlaneDiagram.flipParam ε
      (turns (fun j (q : ℝ × ℝ) => b₁ j (PlaneDiagram.flipParam ε q.1, q.2)) i' *
        (2 * Real.pi * s)), ((1 - u) + u * w₁) * l' k) :=
    h₁'.1.isCoreFamily_levelStrand i' (fun k => (hl' k).1) (fun k => (hl' k).2) hl'01
      (ρ := fun u => (1 - u) + u * w₁) (by fun_prop) fun u hu => by
        have h1 : 0 ≤ (1 - u) * (1 - w₁) := mul_nonneg (by linarith [hu.2]) (by linarith)
        have h2 : 0 ≤ u * w₁ := mul_nonneg hu.1 hw₁.le
        constructor <;> nlinarith
  have hflip : ∀ (a x : ℝ), PlaneDiagram.flipParam ε (a * x) =
      a * PlaneDiagram.flipParam ε x := by
    intro a x
    cases ε
    · rfl
    · simp only [PlaneDiagram.flipParam, cond_true]
      ring
  -- they fit together
  obtain ⟨G₁₂, hG₁₂, h₁₂0, h₁₂1⟩ := hG₁.trans hG₂ (by
    funext k s
    show b₀ i (_, ((1 - 1) * w₀ + 1) * l k) = (Φ (0, b₀ i (_, l k))).2
    rw [hΦ0, sub_self, zero_mul, zero_add, one_mul])
  obtain ⟨G₁₃, hG₁₃, h₁₃0, h₁₃1⟩ := hG₁₂.trans hG₃ (by
    rw [h₁₂1]
    funext k s
    show (Φ (1, b₀ i (_, l k))).2 = C₂ 0 k (2 * Real.pi * s)
    rw [hC₂0, hTΦ])
  obtain ⟨G, hG, hG0, hG1⟩ := hG₁₃.trans hG₄ (by
    rw [h₁₃1]
    funext k s
    show C₂ 1 k (2 * Real.pi * s) = b₁ i' (PlaneDiagram.flipParam ε _, ((1 - 0) + 0 * w₁) * l' k)
    rw [hC₂1, hT₁', hT₁, hflip (turns b₀ i : ℝ) (2 * Real.pi * s), sub_zero, zero_mul, add_zero,
      one_mul])
  rw [h₁₃0, h₁₂0] at hG0
  -- in the parameter of period `2π`
  have hC : IsCoreFamily2π I fun u k s => G u k (s / (2 * Real.pi)) := by
    have e : (fun u k s => G u k (2 * Real.pi * s / (2 * Real.pi))) = G := by
      funext u k s
      rw [mul_div_cancel_left₀ _ hpi.ne']
    show IsCoreFamily I fun u k s => G u k (2 * Real.pi * s / (2 * Real.pi))
    rw [e]
    exact hG
  have hC0 : (fun k s => G 0 k (s / (2 * Real.pi))) =
      fun k s => b₀ i (turns b₀ i * s, w₀ * l k) := by
    funext k s
    rw [hG0]
    show b₀ i (turns b₀ i * (2 * Real.pi * (s / (2 * Real.pi))), ((1 - 0) * w₀ + 0) * l k) = _
    rw [mul_div_cancel₀ _ hpi.ne', sub_zero, one_mul, add_zero]
  have hC1 : (fun k s => G 1 k (s / (2 * Real.pi))) =
      fun k s => b₁ i' (PlaneDiagram.flipParam ε
        (turns (fun j (q : ℝ × ℝ) => b₁ j (PlaneDiagram.flipParam ε q.1, q.2)) i' * s),
        w₁ * l' k) := by
    funext k s
    rw [hG1]
    show b₁ i' (PlaneDiagram.flipParam ε (_ * (2 * Real.pi * (s / (2 * Real.pi)))),
      ((1 - 1) + 1 * w₁) * l' k) = _
    rw [mul_div_cancel₀ _ hpi.ne', sub_self, zero_add, one_mul]
  obtain ⟨X, hchain, hflipX⟩ := exists_moveChain_of_isCoreFamily hE hE' o hps hC
    (D₀ := X₀) (D₁ := X₁) (by rw [hC0]; exact hX₀) (by rw [hC1]; exact hX₁)
  have e1 : X₀.mixedTait 0 1 = X₁.mixedTait 0 1 :=
    (hchain.mixedTait_eq (by decide : (0 : Fin 2) ≠ 1)).trans (hflipX.mixedTait_eq 0 1)
  rw [hcount₀ X₀ hX₀, hcount₁ X₁ hX₁, hT₁', htait] at e1
  have hne : (2 * (turns b₀ i : ℤ) ^ 2) ≠ 0 := by
    have := turns_pos b₀ i
    positivity
  exact mul_left_cancel₀ hne e1

end Diagram.MarkedDiagram
