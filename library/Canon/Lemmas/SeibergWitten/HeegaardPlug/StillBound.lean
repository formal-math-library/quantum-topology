/-
The surfaces of generators are invertible with one bound for all heights of the barriers.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.DiscClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RegularSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillField

/-!
# A bound for the surfaces of generators

The surface of a constant disc does not move. If the constant disc is regular, the linearised
equation along this surface can be solved, without clocks. The norm of the solution has a bound that
does not depend on the height of the barriers on the handles.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isInvertibleWith_const`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Metric Set
open SeibergWitten.VortexEnd SeibergWitten.VortexLine SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w κ ℓ δ₀ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {z : SymmetricProductSpace S g}

/-- **The surface of a generator is invertible**, without clocks. The bound does not depend on the
height of the barriers. -/
theorem exists_isInvertibleWith_const (hD : IsPlugDiagram a b c T)
    (D : RegularDisc p a b (c.symm 0) z z (.const _ z) 0) (hw : 0 < w) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hδ₀ : 0 < δ₀) (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧
      IsSqueeze w δ₀ (P j) (ν j) ∧ ∀ z : ℂ, |z.im| < δ₀ → P j z ∉ c.symm '' closedBall 0 1)
    {z' : Fin g ⊕ Fin g → ℝ} (hz' : ∀ j, P j (z' j) ∈ points z) :
    ∃ l₀ d₀ : ℝ, ∀ {d : ℝ} {H : Handle w d} {l a₀ a₁ b₁ : ℝ}, d₀ ≤ d → H.HasLongRay l a₀ a₁ b₁ →
      l₀ ≤ l → ∀ {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {ε δ : ℝ},
      ε ∈ Ioc 0 (1 / 4) → δ ∈ Ioc 0 δ₀ → (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
        F.toExactField.IsProductAt F.height F.page x ∧
          F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1) →
      (∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2) →
      ∃ K₂, ∃ t > 0, ∀ {A : Set M} {H' : Handle w d} {B : ℝ}, H.IsRaised H' a₁ b₁ →
        t⁻¹ ≤ ∫ x in a₁..b₁, H'.rate x → H.radius (d + 1) + 1 ≤ B →
        (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
        ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0, ∀ {N : AlignedField F A H' P ν ε δ μ B},
          (∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖) →
          ∀ (hFN : ∀ y ∈ F.short.image F.short.radius, ∀ k, N.frame k y = F.frame k y)
            {G : ExactField o}, N.IsStill η z' G →
          ∀ {u : (y : M) → TangentSpace (𝓡 3) y} {St : StillSet N.isFrame u (Fin g ⊕ Fin g)}
            {χ : Fin g ⊕ Fin g → M → ℝ} {V W : Set M} {v : M → Fin 3 → ℝ} {h : M → ℝ} {ρ : ℝ}
            {hρ : 0 < ρ} {hρF : ρ ≤ F.short.radius} {k : ℕ} {σ : M → ℍ[ℝ]},
          let X := N.surface (fun _ => z) fun j p => (N.guide j fun _ => z' j).curve (0, p.2)
          G.IsFilled V v h → IsOpen W → St.carrier ⊆ W →
          (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ W) →
          (∀ p ∈ X, p.2 ∈ W → ∃ j, ∃ r ∈ Icc 0 a₀, N.handle j (spacePoint (r, 0)) = p.2) →
          (∀ j, (∀ y ∉ A, χ j y = 0) ∧
            ∀ r ∈ Icc 0 (a₀ + l), ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), χ j y = 1) →
          let T' (_ : Unit) : LinearTube N.frame := (F.short.congr hFN).shrink hρ hρF
          St.HasSurface (fun _ => v) (fun _ => h) T' (fun _ => k) (fun _ => k) (fun _ => k)
            (fun _ => F.short.rotation 0) V X (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => σ) →
          St.IsInvertibleWith χ (fun _ => v) T' (fun _ => k) (fun _ => k) (fun _ => k) (fun _ => σ)
            ![] ![] K₂ := by
  have hz : z ∈ torus (range ∘ a) ∩ torus (range ∘ b) :=
    ⟨D.isWhitneyDisk.2.2.1 ⟨I, by simp⟩ (by simp) (by simp),
      D.isWhitneyDisk.2.2.2 ⟨I, by simp⟩ (by simp) (by simp)⟩
  obtain ⟨hzn, hzc⟩ := hD.nodup_points hz
  have h12 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
  have hKc : IsClosed (c.symm '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn
      (c.continuousOn_symm.mono (h12.trans hD.closedBall_subset))).isClosed
  obtain ⟨C', hC'⟩ := D.exists_areClocks hKc hzn fun s hs h => hzc s hs (image_mono h12 h)
  obtain ⟨l₀, hinv⟩ := exists_isInvertible_disc M S g p
  obtain ⟨d₂, hstill⟩ := exists_isStill (o := o) (ι := ι) (L := L) hD hz hw hδ₀
    (fun j => ⟨(hP j).1, (hP j).2.1⟩) hz' hκ hℓ
  obtain ⟨C, hC⟩ := Finite.exists_le fun j => |z' j|
  have hc (q : ℝ × ℝ) : stripForm (.const (closedBall (0 : ℂ) 1) z) q = z := by
    rw [stripForm, diskExtension]
    split_ifs <;> rfl
  refine ⟨l₀, max d₂ 3, fun {d H l a₀ a₁ b₁} hd hH hl {thin F ε δ} hε hδ hF hshort => ?_⟩
  obtain ⟨K, hK⟩ := hstill d ((le_max_left _ _).trans hd) H
  obtain ⟨K₂, t, ht, hinv⟩ := hinv hD D hC' hw hκ hℓ (C := fun _ => |C|) (f := fun j _ => z' j) hP
    (fun j => isEdge_const ((hC j).trans (le_abs_self C)) fun _ => abs_nonneg C)
    (fun j _ _ _ => by rw [hc]; exact hz' j) hε hδ hF hshort
    (by linarith [(le_max_right _ _).trans hd]) hH hl K
  refine ⟨K₂, t, ht, fun {A H' B} hH' ht' hB hA => ?_⟩
  obtain ⟨η₁, hη₁, hs⟩ := hK H' hH'.stretch_eq hH'.radius_eq thin F A ε δ B hδ hB
  refine ⟨η₁, hη₁, fun η hη => ?_⟩
  filter_upwards [hs η hη, Ioc_mem_nhdsGT ht, Ioc_mem_nhdsGT (mul_pos ht hη.1),
    Ioc_mem_nhdsGT hε.1] with μ hsμ hμt hμη hμε N hN hFN G hG u St χ V W v h ρ hρ hρF k σ X hfill hW
      hSW hWF hWs hχ T' hSt
  obtain ⟨θ, -, hinv⟩ := hinv μ hμt
  simp only [hc] at hinv
  obtain ⟨ξ, Y, hξ, -, hξe⟩ := (hsμ N).2 G hG
  obtain rfl : ξ = fun j p => (N.guide j fun _ => z' j).curve (0, p.2) :=
    funext₂ fun j p => (hξe j p.1 p.2).2
  convert hinv hH' ht' hμη.2 hμε.2 hη.1 hB hA hN hFN (G := fun _ => G) hξ
    (fun j s t ht => N.curve_guide hμt.1 j _ 0 (ht.2.trans (by linarith [hμt.1])))
    (fun _ => hfill) hW hSW hWF hWs hχ hSt

end SeibergWitten.HeegaardPlug
