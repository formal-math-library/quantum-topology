/-
The points of the surface of a holomorphic disc in the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExactField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowPage

/-!
# Points of the pages

The surface of a holomorphic disc between the pages is the image of the tuples of the disc.  There
its normal section is zero, and the moving field is that of the plug.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.page_notMem`: the pages do not meet the other parts.
* `SeibergWitten.HeegaardPlug.AlignedField.IsDiscSection.page_props`: the surface in the pages.
-/

open Complex Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The points behind the pages are not in the pages. -/
theorem AlignedField.page_notMem (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ)
    (hA : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) {x : S × ℝ}
    (hx : x ∈ F.page.source) (hx2 : x.2 ∈ Ioo (1 + ε) (2 - ε)) (j : Fin g ⊕ Fin g) :
    F.page x ∉ (N.handle j).target ∪
      N.line j '' {y ∈ lineDomain δ μ (-δ) (N.delay j) | 0 ≤ y.2} := by
  rintro (h | ⟨y, ⟨hy, hy0⟩, h⟩)
  · exact hA x hx hx2 (N.handle_subset j h)
  rcases hy0.eq_or_lt with h0 | h0
  · have h1 : |y.1.im| < δ := by simpa [← h0] using hy.2
    have h2 : (0 : ℝ) ∈ Ioo (-δ) (μ / 16) := ⟨by linarith [abs_nonneg y.1.im], by positivity⟩
    have h3 := N.line_eq_page j y.1 0 h1 h2
    rw [show (y.1, (0 : ℝ)) = y from Prod.ext rfl h0, h] at h3
    have h4 : x.2 = 3 / 2 - zeroSign j * (1 / 2 - ε + 0) :=
      congrArg Prod.snd (F.page.injOn hx (N.page_mem j y.1 0 h1 h2) h3)
    rcases j with j | j <;> simp only [zeroSign, Sum.elim_inl, Sum.elim_inr] at h4 <;>
      linarith [hx2.1, hx2.2]
  · exact hA x hx hx2 (h ▸ N.line_mem j y hy h0)

/-- **The surface of a disc in the pages.** -/
theorem AlignedField.IsDiscSection.page_props {N : AlignedField F A H P ν ε δ μ B}
    {K κ ℓ η r : ℝ} {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}
    {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} {u : (y : M) → TangentSpace (𝓡 3) y}
    {v : ℝ → M → Fin 3 → ℝ} {Ω : Set (ℝ × M)} {σ P' B' : ℝ → M → ℍ[ℝ]} {d' : ℝ}
    {foot : ℝ × M → ℝ × M} {R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hN : N.IsDiscSection K κ ℓ η r q X G ξ V u v Ω σ P' B' d' foot R) (hr : r < B)
    (hB : H.radius (d + 1) + 1 ≤ B) (hd : 0 < d) (hε : ε ∈ Ioc 0 (1 / 4)) (hμ : 0 < μ)
    (hA : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page x ∉ A ∧ F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1) {ζ : ℂ}
    (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)) {s : S} (hs : s ∈ points (q ζ))
    (hsc : s ≠ c.symm 0) : let p := F.pageMap (narrowPoint ε μ (ζ, s))
    p ∈ N.surface q ξ ∧ (∀ i, p.2 ∉ N.handle i '' closedBall 0 r) ∧ F.winding p.2 ≠ 0 ∧
      (p ∈ interior Ω → σ p.1 p.2 = 0) ∧
      ∀ᶠ x in 𝓝 p, v x.1 x.2 = F.field x.2 ∧ ∀ k, N.frame k x.2 = F.frame k x.2 := by
  intro p
  obtain ⟨h1, h2⟩ := F.mem_source_narrowPoint hε (x := (ζ, s)) ⟨hζ, hsc⟩
  have h3 : p ∈ N.surface q ξ := by
    refine .inl (.inl ⟨(narrowPoint ε μ (ζ, s)).1, ⟨by linarith [h2.2], by linarith [h2.1]⟩, s, ?_,
      hsc, rfl⟩)
    rwa [narrowDisc, narrowPoint, add_sub_cancel_left, mul_div_cancel_left₀ _ (ofReal_ne_zero.2
      (by linarith [hε.2] : 0 < 1 - 2 * ε + 2 * μ).ne')]
  have hAr (i : Fin g ⊕ Fin g) {r : ℝ} (hr : r < B) : N.handle i '' closedBall 0 r ⊆ A :=
    (image_mono ((closedBall_subset_ball hr).trans (N.isScaled i).source_eq.ge)).trans
      ((N.handle i).image_source_eq_target.trans_subset (N.handle_subset i))
  have h4 (i : Fin g ⊕ Fin g) : p.2 ∉ N.handle i '' closedBall 0 r :=
    fun h => (hA _ h1 h2).1 (hAr i hr h)
  have h5 : F.winding p.2 ≠ 0 := F.winding_page _ h1 ▸ exp_ne_zero _
  refine ⟨h3, h4, h5, fun h => (hN.eq_zero_iff p h h5).2 h3, ?_⟩
  -- the fields are equal in the pages
  let O : Set M := F.page '' (F.page.source ∩ {x | x.2 ∈ Ioo (1 + ε) (2 - ε)})
  have hO : IsOpen O := F.page.isOpen_image_source_inter (isOpen_Ioo.preimage continuous_snd)
  have hOA {y : M} (hy : y ∈ O) : y ∉ A ∧ F.field y ⬝ᵥ F.field y = 1 := by
    obtain ⟨x, hx, rfl⟩ := hy
    exact hA x hx.1 hx.2
  have h6 (t : ℝ) {y : M} (hy : y ∈ O) : (G t).form y = F.form y := by
    refine (hN.isGuided.form_eq t y ?_).trans (N.form_eq y fun j h => (hOA hy).1 (hAr j
      (by linarith [H.le_radius (d + 1) (by linarith)]) h))
    rintro j p hp - rfl
    exact (hOA hy).1 (N.line_mem j p (hN.isGuided.mem_lineDomain j p hp.1 hp.2.le) hp.1.1)
  have h7 (t : ℝ) {y : M} (hy : y ∈ O) : (G t).field y = F.field y := funext fun k => by
    rw [ExactField.field_apply, ExactField.field_apply, hN.isGuided.frame_eq,
      extDeriv_congr_of_eventuallyEq (eventually_of_mem (hO.mem_nhds hy) fun z hz => h6 t hz),
      N.frame_eq _ (hOA hy).1, N.frame_eq _ (hOA hy).1]
  filter_upwards [hN.eventually_field_eq p h3 h4,
    continuous_snd.continuousAt.eventually (hO.mem_nhds ⟨_, ⟨h1, h2⟩, rfl⟩)] with x hx hxO
  obtain ⟨k, hk, hkv⟩ := hx
  refine ⟨?_, N.frame_eq _ (hOA hxO).1⟩
  rw [h7 _ hxO] at hkv
  have h8 := (hOA hxO).2
  rw [hkv, smul_dotProduct, dotProduct_smul, hN.isCurveSetting.dotProduct_self] at h8
  have h9 : k = 1 := by nlinarith [show k * (k * 1) = 1 from h8]
  rw [hkv, h9, one_smul]

end SeibergWitten.HeegaardPlug
