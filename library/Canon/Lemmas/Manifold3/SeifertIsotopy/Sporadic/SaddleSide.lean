/-
A chord at a saddle beside meridian discs joins arcs of one cycle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Cases
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SaddleLift

/-!
# The side of a chord at a saddle

A path of the trace between two lifted arcs puts the two arcs beside one face. Where every face of
the side is a disc for one cycle the two arcs are then in one cycle, so they have one parity when
the shift and the number of arcs are even; so the chord between the neighbouring arcs at a saddle
is not on that side.

## Main results

* `Manifold3.SeifertIsotopy.IsGraphSide.exists_eq_add_of_path`
* `Manifold3.SeifertIsotopy.IsStripSide.even_sub_of_chord`
-/

open Set Function Filter Topology Port Surface
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- **Arcs joined in the trace of a side with meridian discs are in one cycle.** -/
theorem IsGraphSide.exists_eq_add_of_path {S : Type} [TopologicalSpace S] [T2Space S] {M : Type*}
    [TopologicalSpace M] [T2Space M] {n : ℕ} [NeZero n] {j : C(S, M)} {P : Finset S}
    {c : ZMod n → C(I, S)} {U : Set M} {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)} {sh q t : ℤ}
    (h : IsGraphSide j P c U Φ b sh q t) (hP : IsArcGraph P c) (hj : IsEmbedding j)
    (hends : ∀ v ∈ P, ∃ l, c l 0 = v) (hd : IsMeridianDiscSide j (graph P c) Φ b sh n)
    {l l' : ℤ} {s₁ s₂ : I} (X : Path (b l s₁) (b l' s₂))
    (hX : ∀ s, 0 < s → s < 1 → X s ∈ sideTrace j Φ) : ∃ i m : ℤ, l' = l + i * sh + m * n := by
  obtain ⟨y, -, hf⟩ := h.exists_isAdjacentFace hP hj hends l
  obtain ⟨y', -, hf'⟩ := h.exists_isAdjacentFace hP hj hends l'
  refine (hd l l' y y' hf hf').2 ?_
  set A := X '' Ioo (0 : I) 1
  have hA : IsPreconnected A := isPreconnected_Ioo.image _ X.continuous.continuousOn
  have hAT : A ⊆ sideTrace j Φ := by
    rintro _ ⟨s, hs, rfl⟩
    exact hX s hs.1 hs.2
  have hclose : ∀ e : I, X e ∈ closure A := fun e => by
    refine (image_closure_subset_closure_image X.continuous) (mem_image_of_mem X ?_)
    rw [closure_Ioo (zero_ne_one' I)]
    exact ⟨e.2.1, e.2.2⟩
  have hmeet : ∀ (m : ℤ) (s : I) (z : S),
      IsAdjacentFace j Φ b m (connectedComponentIn (graph P c)ᶜ z) → b m s ∈ closure A →
      ∃ x ∈ A, Φ (coverMap x) ∈ j '' connectedComponentIn (graph P c)ᶜ z := fun m s z hz hcl => by
    obtain ⟨W, hWo, hbW, hW⟩ := mem_nhdsWithin.1 (hz s)
    obtain ⟨x, hxW, hxA⟩ := mem_closure_iff.1 hcl W hWo hbW
    exact ⟨x, hxA, hW ⟨hxW, hAT hxA⟩⟩
  obtain ⟨x, hxA, w, hw, hwx⟩ := hmeet l s₁ y hf (X.source ▸ hclose 0)
  obtain ⟨x', hxA', w', hw', hwx'⟩ := hmeet l' s₂ y' hf' (X.target ▸ hclose 1)
  obtain ⟨z, -, hz⟩ := h.exists_face_of_isPreconnected hj hends hA ⟨x, hxA⟩ hAT
  obtain ⟨v, hv, hvx⟩ := hz x hxA
  obtain ⟨v', hv', hvx'⟩ := hz x' hxA'
  obtain rfl := hj.injective (hvx.trans hwx.symm)
  obtain rfl := hj.injective (hvx'.trans hwx'.symm)
  exact ((connectedComponentIn_eq hw).trans (connectedComponentIn_eq hv).symm).trans
    ((connectedComponentIn_eq hv').trans (connectedComponentIn_eq hw').symm)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ}
  {U U' : Set M} {Φ Φ' : C(SolidTorus, M)} {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ}
  {q q' t₀ t₀' : ℤ} {t : ℝ} {n : ℕ} {τ : ℤ} {θ θ' : ℤ → ℝ} {w : ℤ → ℝ → ℝ × ℝ}
  {P : Finset {y : M // h y = t}} {c : ZMod n → C(I, {y : M // h y = t})}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A chord on the side of the meridian discs joins arcs of one parity**, when the shift and the
number of arcs are even. -/
theorem IsStripSide.even_sub_of_chord [NeZero n] (hS : IsStripSide a U Φ ψ δ q t₀)
    (hS' : IsStripSide a U' Φ' ψ' δ' q' t₀') (G : IsBandGraph γ a h t τ θ θ' w P c)
    (B : IsBandMap γ α a) (hh : Continuous h) (hUU : Disjoint U U')
    (hcompl : U ∪ U' = (a '' strip)ᶜ) {e : ℤ} (he : ∀ i, θ' i + δ = θ (i + e))
    (hP : IsArcGraph P c)
    (hd : IsMeridianDiscSide ⟨Subtype.val, continuous_subtype_val⟩ (graph P c) Φ
      (IsStripSide.liftArc ψ G.family.arc) (τ + e) n)
    (hsh : Even (τ + e)) (hn : Even n) {l l' : ℤ} {s₁ s₂ : I}
    (z : Path (w l (2 * (s₁ : ℝ) - 1)) (w l' (2 * (s₂ : ℝ) - 1))) (hz : ∀ s, |(z s).1| < 1)
    (H : C(I × I, M)) (hzero : ∀ s, h (H (0, s)) = t)
    (hside : ∀ s, 0 < s → s < 1 → H (0, s) ∈ U) (hone : ∀ s, H (1, s) = a (z s))
    (hends : ∀ r, H (r, 0) = a (w l (2 * (s₁ : ℝ) - 1)) ∧ H (r, 1) = a (w l' (2 * (s₂ : ℝ) - 1)))
    (hor : ∀ r s, H (r, s) ∈ U ∨ H (r, s) = a (z s)) : Even (l' - l) := by
  obtain ⟨X, hX, -, hXe, hXo⟩ := hS.exists_squareLift B
    (disjoint_left.2 fun x hx hb => hcompl.subset (Or.inl hx) hb) H z hz hone hends hor
  obtain ⟨i, m, hl⟩ := (hS.isGraphSide hS' G B hh hUU hcompl he).exists_eq_add_of_path hP
    IsEmbedding.subtypeVal (fun v hv => (G.exists_start B hv).elim fun i hi => ⟨_, hi⟩) hd
    (s₁ := s₁) (s₂ := s₂) ⟨⟨fun s => X (0, s), by fun_prop⟩, (hXe 0).1, (hXe 0).2⟩
    fun s h0 h1 => ⟨hXo _ (hside s h0 h1), ⟨H (0, s), hzero s⟩, (hX _).symm⟩
  rw [hl, show l + i * (τ + e) + m * n - l = i * (τ + e) + m * n by ring]
  exact (hsh.mul_left i).add ((Int.even_coe_nat n |>.2 hn).mul_left m)

end Manifold3.SeifertIsotopy

end
