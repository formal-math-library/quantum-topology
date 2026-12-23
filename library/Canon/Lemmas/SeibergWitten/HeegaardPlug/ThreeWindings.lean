/-
The still field that three windings have carried is the next still field near its lines.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CalmPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WindingPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WoundStill

/-!
# The end of the closed way

Three isotopies, one after another, turn a handle once. They carry a still field to a field that is
the next still field near the lines of the latter.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsStill.eventually_field_eq`
-/

open Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **Three windings carry a still field to the next one**, up to changes far from its lines. -/
theorem AlignedField.IsStill.eventually_field_eq [T2Space M] (N : AlignedField F A H P ν ε δ μ B)
    {η κ l C₀ : ℝ} (hw : 0 < w) (hμ : 0 < μ) (hd : 2 < d) (hη : η ∈ Ioc 0 1)
    (hl : H.radius 0 < 2 * l)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hC₀ : C₀ < B) (hδ : 0 < δ) (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hN : ∀ j, ∀ p ∈ N.strip η j, p ∈ lineDomain δ μ (-δ) (N.delay j)) {j : Fin g ⊕ Fin g}
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) {y : SymmetricProductSpace S g}
    {x : Fin g ⊕ Fin g → ℝ} {G₀ G₁ G' : ExactField o} (hG₀ : N.IsStill η x G₀)
    (hG₁ : N.IsStill η (Function.update x j (x j + w)) G₁) (hG' : G'.frame = N.frame)
    {α : Fin 3 → ℝ → ℝ}
    {ψ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hψ : ∀ i, IsWindingPath (H.radius 1) l C₀ (α i) (ψ i)) (hα : α 0 1 + α 1 1 + α 2 1 = 1)
    (hκ : 0 < κ) (hψκ : ∀ (z : ℂ) (t : ℝ), 0 ≤ t → |z.im| ≤ κ →
      let c (t : ℝ) : ℝ := Real.smoothTransition ((t - 1) / (d - 2))
      let k (y : ℝ) : ℝ := √(1 + (y * deriv c t) ^ 2)
      ψ 2 1 (ψ 1 1 (ψ 0 1 (neckPoint w H.radius (z, t)))) =
        neckPoint w H.radius (⟨z.re + w * (1 - c t), k (x j) / k (x j + w) * z.im⟩, t))
    {Φ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : ∀ i s, ∀ p ∈ ball 0 B, Φ i s (N.handle j p) = N.handle j (ψ i s p))
    (hΦ' : ∀ i s, ∀ x ∉ (N.handle j).target, Φ i s x = x) {Ξ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΞ : ⇑Ξ = Φ 2 1 ∘ Φ 1 1 ∘ Φ 0 1)
    (hG : pullback (𝓡 3) (𝓡 3) Ξ (extDeriv (𝓡 3) G'.form) = extDeriv (𝓡 3) G₁.form) :
    ∀ᶠ z in 𝓝ˢ (N.calm y x j), G'.field z = G₀.field z := by
  have hl0 : 0 < l := by linarith [H.radius_pos le_rfl]
  have hB0 : H.radius 0 < B := (H.radius_le_norm_neckPoint 0 le_rfl).trans_lt
    (hB (0, 0) (by simp) ⟨le_rfl, by linarith⟩)
  have hψ' : IsWindingPath (H.radius 1) l C₀ (fun s => α 0 s + α 1 s + α 2 s)
      fun s => ((ψ 0 s).trans (ψ 1 s)).trans (ψ 2 s) :=
    ((hψ 0).trans (hψ 1) contDiff_id contDiff_id rfl rfl).trans (hψ 2) contDiff_id contDiff_id
      rfl rfl
  have hb (i : Fin 3) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) :=
    (hψ i).apply_mem_ball hC₀.le 1 hp
  refine AlignedField.eventually_field_eq hδ hB0 hε hF hline (hG'.trans hG₀.frame_eq.symm) hl
    (hG₀.exists_extDeriv_eq N hw hμ hd hη hl0 hB hC₀ hN hG₁
      (Ψ := ((ψ 0 1).trans (ψ 1 1)).trans (ψ 2 1)) (fun p hp => ?_) hκ hψκ (Φ := Ξ)
      (fun p hp => ?_) (fun x hx => ?_) fun x u => ?_)
  · refine hp.elim (fun hp => (hψ'.apply_eq 1 p hp.1 hp.2).trans ?_) (hψ'.apply_of_le 1 p)
    rw [hα, mul_one, Real.cos_two_pi, Real.sin_two_pi]
    ext i
    fin_cases i <;> simp
  · rw [hΞ]
    refine (congrArg (fun q => Φ 2 1 (Φ 1 1 q)) (hΦ 0 1 p hp)).trans ?_
    refine (congrArg (Φ 2 1) (hΦ 1 1 _ (hb 0 hp))).trans (hΦ 2 1 _ (hb 1 (hb 0 hp)))
  · rw [hΞ]
    simp only [Function.comp_apply, hΦ' _ _ _ hx]
  · exact congrArg (fun η => η u) (congrFun hG x)

end SeibergWitten.HeegaardPlug
