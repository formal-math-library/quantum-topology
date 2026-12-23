/-
Joined one-forms whose derivatives are positive behind the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarDomain
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsJoinedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedPositive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativePositive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeSmooth

/-!
# Positive joined one-forms exist

A field that follows a holomorphic disc leads its edges to the zeros. If there is a barrier behind
the pages, then there are joined one-forms whose derivatives are positive: near the curves of the
diagram we know such forms in the coordinates of the lines, and elsewhere the barrier gives one.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isPositiveAt_isJoinedForm`
-/

open Filter Manifold Set SeibergWitten.MovingPath Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

/-- **Positive joined one-forms** exist if there is a barrier. -/
theorem exists_isPositiveAt_isJoinedForm {δ₀ κ ℓ : ℝ} (hw : 0 < w) (hδ₀ : 0 < δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) :
    ∃ d₀, ∀ d ≥ d₀, ∀ (H : Handle w d) (thin : Set (S × ℝ)) (F : PlugField o ι a b c thin T L)
      (A : Set M) (ε δ B r δ₁ ℓ₁ κ₁ k : ℝ)
      (φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M), ε ∈ Ioo 0 (1 / 4) →
      δ ∈ Ioc 0 (1 / 4) → δ ≤ δ₀ → H.radius (d + 1) + 1 ≤ B →
      (∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A) → 0 < ℓ₁ → 0 < k →
      ∃ B₁ > 0, ∀ᶠ η in 𝓝[>] 0, ∃ C₁, ∃ C₂ > 0, ∃ k₁ > 0, ∀ᶠ ℓ' in 𝓝[>] 0, ∀ᶠ μ in 𝓝[>] 0,
        ∀ (N : AlignedField F A H P ν ε δ μ B) (e : ℝ → ℝ) (m : Fin g ⊕ Fin g → ℝ → ℝ) (h : M → ℝ)
          (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
          (f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (K : ℝ) (q : ℂ → SymmetricProductSpace S g)
          (G : ℝ → ExactField o), N.IsBarrier r δ₁ ℓ₁ φ κ₁ (k * μ) C₁ e m h β →
        (∀ j, IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) (f j)) →
        let ξ j := (N.guide j (f j)).curve
        N.IsGuided K κ ℓ η q G ξ (fun j => curlField (N.edgeForm η j (f j))) →
        N.IsBarrier r δ₁ ℓ₁ φ κ₁ (k₁ * μ) C₂ e m h β ∧
        (∀ j, N.collar η (4 * (2 * ℓ')) j ⊆ lineDomain δ μ (-min δ ℓ₁) (N.delay j)) ∧
        (∀ j, ContDiffOn ℝ ∞ (N.relativeForm B₁ η (k₁ * μ) (m j) j (f j))
          (univ ×ˢ N.collar η (4 * (2 * ℓ')) j)) ∧
        N.IsSteep B₁ η (2 * ℓ') (k₁ * μ) m f ∧
        ∃ (φ' : ℝ → M → ℝ) (α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
          N.IsJoinedForm (N.back r ℓ' φ) B₁ η (2 * ℓ') (k₁ * μ) m h β f φ' α ∧
          ∃ γ > 0, ∀ k, |k| ≤ γ → ∀ s, ∀ x ∈ N.back r ℓ' φ,
            let θ := PathForm.ofSlowForm N.frame (fun _ => k) φ' α
            IsPositiveAt ((G s).field x) (θ.1 s x) (θ.2 s x) ∧
              ((s, x) ∉ N.surface q ξ ∪ N.planes (H.radius 1) →
                IsStrictlyPositiveAt ((G s).field x) (θ.1 s x) (θ.2 s x)) := by
  have key {p : ℝ → Prop} : (∃ x > 0, ∀ y ∈ Ioc 0 x, p y) ↔ ∀ᶠ y in 𝓝[>] 0, p y :=
    mem_nhdsGT_iff_exists_Ioc_subset.symm
  have hσ (j : Fin g ⊕ Fin g) : zeroSign j = 1 ∨ zeroSign j = -1 := by
    cases j
    exacts [.inl rfl, .inr rfl]
  have hℓ2 : 0 < 2 * ℓ := mul_pos two_pos hℓ
  obtain ⟨C₀, C₃, hC₃, hsteep⟩ := exists_isSteepAt (M := M) (o := o) (ι := ι) (a := a) (b := b)
    (c := c) (T := T) (L := L) hδ₀ fun j => (hP j).2
  choose d₁ hpos using fun j => (hP j).2.exists_isPositiveForm (hP j).1.injective_mfderiv hw hδ₀
    (hσ j) hκ hℓ2 C
  choose d₂ hsm using fun j => (hP j).2.exists_contDiffOn_relativeForm (hP j).1.injective_mfderiv hw
    hδ₀ (hσ j) hκ hℓ2 C
  obtain ⟨d₀, hd₀⟩ := Finite.exists_le fun j => max (d₁ j) (d₂ j)
  refine ⟨max d₀ 3, fun d hd H thin F A ε δ B r δ₁ ℓ₁ κ₁ k φ hε hδ hδδ₀ hB hF hℓ₁ hk => ?_⟩
  have hd0 : 0 < d := by linarith [(le_max_right d₀ 3).trans hd]
  have hdj (j) : max (d₁ j) (d₂ j) ≤ d := (hd₀ j).trans ((le_max_left d₀ 3).trans hd)
  have hν (j) : IsSqueeze w δ (P j) (ν j) := (hP j).2.mono hδδ₀
  choose B₀ hB₀ using fun j => hpos j d ((le_max_left _ _).trans (hdj j)) H
  obtain ⟨B₁, hB₁0, hB₁⟩ : ∃ B₁ > 0, ∀ j, B₀ j ≤ B₁ := by
    obtain ⟨B₁, hB₁⟩ := Finite.exists_le B₀
    exact ⟨max B₁ 1, by positivity, fun j => (hB₁ j).trans (le_max_left _ _)⟩
  have hpos := eventually_all.2 fun j => key.1 (hB₀ j B₁ (hB₁ j))
  have hsm := eventually_all.2 fun j => key.1 (hsm j d ((le_max_right _ _).trans (hdj j)) H B₁)
  have hdom := key.1 (AlignedField.exists_abs_im_lt (F := F) (A := A) (ε := ε) hw hδ.1 hν hB)
  refine ⟨B₁, hB₁0, ?_⟩
  filter_upwards [hpos, hsm, hdom, self_mem_nhdsWithin] with η hpos hsm hdom hη
  replace hη : 0 < η := hη
  choose C₀' hC₀' C₁ ℓ₃ hℓ₃ hpos using hpos
  choose ℓ₄ hℓ₄ hsm using hsm
  obtain ⟨C₄, hC₄⟩ := Finite.exists_le C₁
  obtain ⟨k', hk', hk'₁⟩ : ∃ k' : ℝ, 1 ≤ k' ∧ ∀ j, C₀ / k' ≤ C₀' j := by
    obtain ⟨k', hk'⟩ := Finite.exists_le fun j => C₀ / C₀' j
    have h1 : 0 < max k' 1 := by positivity
    refine ⟨max k' 1, le_max_right _ _, fun j => (div_le_comm₀ h1 (hC₀' j)).2 ?_⟩
    exact (hk' j).trans (le_max_left _ _)
  have hk'₀ : 0 < k' := by linarith
  obtain ⟨ℓ₅, hℓ₅, hsteep⟩ := hsteep d H k hk (k' * max C₄ 1) (by positivity)
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, k₁ = k' * k := ⟨_, rfl⟩
  have hk₁₀ : 0 < k₁ := hk₁ ▸ mul_pos hk'₀ hk
  have small {x : ℝ} (hx : 0 < x) : ∀ᶠ y in 𝓝[>] (0 : ℝ), 8 * y < x := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < x / 8)] with y hy
    linarith [hy.2]
  refine ⟨C₃ * (k' * max C₄ 1), C₃ * (k' * max C₄ 1) / k', by positivity, k₁, hk₁₀, ?_⟩
  filter_upwards [eventually_all.2 fun j => small (hℓ₃ j), eventually_all.2 fun j => small (hℓ₄ j),
    small hℓ₅, small hδ.1, small hℓ₁, small hℓ, small (x := 1 / 4) (by norm_num),
    self_mem_nhdsWithin] with ℓ' h3 h4 h5 h6 h7 h8 h9 hℓ'
  replace hℓ' : 0 < ℓ' := hℓ'
  filter_upwards [eventually_all.2 hpos, eventually_all.2 hsm, hsteep, hdom, self_mem_nhdsWithin]
    with μ hpos hsm hsteep hdom hμ N e m h β f K q G hb hf ξ hG
  replace hμ : 0 < μ := hμ
  have hN (j) := N.isNeck hδ.1 j
  have hb' : N.IsBarrier r δ₁ ℓ₁ φ κ₁ (k₁ * μ) (C₃ * (k' * max C₄ 1) / k') e m h β := by
    rw [hk₁, mul_assoc]
    exact hb.const_mul hν le_rfl hμ (mul_pos hk hμ) hk'
  have hD (j) : N.collar η (4 * (2 * ℓ')) j ⊆ lineDomain δ μ (-min δ ℓ₁) (N.delay j) := fun p hp =>
    ⟨⟨(neg_le_neg (by rw [le_min_iff]; constructor <;> linarith)).trans_lt hp.1.1, hp.1.2⟩,
      hdom N j p.1 p.2 hp.1.2 hp.2.le⟩
  have hst (j) (p : ℂ × ℝ) (hp : p ∈ N.collar η (2 * ℓ') j) (ht : p.2 < N.delay j - μ) :
      IsSteepAt (C₀' j) (C₁ j) η μ (N.turn j) (N.height j) (fun t => m j t / (2 * (k₁ * μ)))
        p.2 := by
    have h1 := (hsteep thin F A ε δ B hδ.1 N r δ₁ ℓ₁ κ₁ φ e m h β hb η j p.2 ⟨by
      refine (neg_le_neg ?_).trans_lt hp.1.1
      rw [le_min_iff]
      constructor <;> linarith, ht⟩ fun z hz => ⟨⟨by linarith [hp.1.1], ht⟩,
        hdom N j z p.2 hp.1.2 hz⟩).div_const (by positivity) hk'
    have h2 : (fun t => m j t / (2 * (k * μ)) / k') = fun t => m j t / (2 * (k₁ * μ)) :=
      funext fun t => by
        rw [hk₁, div_div]
        ring_nf
    rw [h2, mul_div_cancel_left₀ _ hk'₀.ne'] at h1
    exact h1.mono (hk'₁ j) ((hC₄ j).trans (le_max_left _ _))
  have hS : N.IsSteep B₁ η (2 * ℓ') (k₁ * μ) m f := fun j s p hp ht =>
    hpos j (N.delay j) (f j) (hf j) (hN j) _ s p.2 p.1 ⟨by linarith [hp.1.1, h3 j], ht⟩ hp.2.le
      (hst j p hp ht)
  have hA (j) := hsm j (N.delay j) (f j) (hf j) (hN j) _
    ((hb.contDiff_factor j).div_const (2 * (k₁ * μ)))
  have hU (j) (p : ℂ × ℝ) (hp : p ∈ N.collar η (4 * (2 * ℓ')) j) : p.2 ∈ Ioo (-ℓ₄ j) (N.delay j) ∧
      |p.1.im| < η * collarHeight μ (N.height j) p.2 :=
    ⟨⟨by linarith [hp.1.1, h4 j], hp.1.2⟩, hp.2⟩
  have hεℓ : ε + 2 * (2 * ℓ') < 1 / 2 := by linarith [hε.2]
  have hδε : δ + 2 * ε + ℓ' < 1 := by linarith [hδ.2, hε.2]
  have hℓ'' : ℓ' < 2 * ℓ' := by linarith
  obtain ⟨φ', α, hJ⟩ := AlignedField.exists_isJoinedForm hb' hw hμ hη hℓ' hℓ'' hεℓ hD
    (B₀ := B₁) (f := f) (fun j => (hA j).1.mono (prod_mono_right (hU j)))
    (fun j s p hp => (hA j).2.1 s p (hU j p hp)) fun j => (hA j).2.2.imp fun K' hK' s p hp ht =>
      hK' s p (hU j p hp) ⟨by linarith [ht.1, h4 j], ht.2⟩
  obtain ⟨γ, hγ, hγ'⟩ := hJ.exists_isPositiveAt hb' hμ (mul_pos hk₁₀ hμ) hη hℓ' hℓ'' hεℓ hD hδε
    hF (fun j => (hA j).1.mono (prod_mono_right (hU j))) hS hd0 hB (by linarith) hG
  exact ⟨hb', hD, fun j => (hA j).1.mono (prod_mono_right (hU j)), hS, φ', α, hJ, γ, hγ, hγ'⟩

end SeibergWitten.HeegaardPlug
