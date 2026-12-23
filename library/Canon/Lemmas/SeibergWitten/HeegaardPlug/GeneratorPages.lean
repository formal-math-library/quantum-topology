/-
The lines of a generator in the pages of an aligned field with a barrier.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClockChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSlide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticPages

/-!
# Generators in the pages

The lines of a generator cross the pages over its points. Near these points the collars of two
curves give the same area in the surface, and the functions of static fields at the edges grow with
the distance from the curves.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsBarrier.im_conj_mul_eq`: the areas.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.pageLine_mem_iff`: the lines in the pages.
* `SeibergWitten.HeegaardPlug.AlignedField.IsJoinedForm.sub_le_mul_function`: the functions.
-/

open Complex Manifold Set SymmetricProductSpace Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {r δ₀ δ₁ ℓ₁ κ K C : ℝ}
  {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {e : ℝ → ℝ} {m : Fin g ⊕ Fin g → ℝ → ℝ}
  {h : M → ℝ} {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ℓ' : ℝ}

/-- The collars of two curves give the same area in the surface. -/
theorem AlignedField.IsBarrier.im_conj_mul_eq (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β)
    (hδ₁ : δ₁ ≤ δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    (hμ : 0 < μ) (hε : 0 < ε) (hℓ' : 0 < ℓ') (hεℓ : ε + 2 * ℓ' < 1 / 2) (hℓ₁ : ℓ' ≤ ℓ₁)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q)
    (hh : ∀ j, ∀ z : ℂ, |z.im| < δ₁ → F.height (P j z) = 0) (hB : H.radius 0 < B)
    {i j : Fin g ⊕ Fin g} {z z' : ℂ} (hz : |z.im| < δ₁) (hz' : |z'.im| < δ₁) (hzz : P i z = P j z')
    {u v u' v' : ℂ} (hu : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P i) z u) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z' u')
    (hv : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P i) z v) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z' v') : (conj u * v).im = (conj u' * v').im := by
  -- the area in the surface at the time `3 / 2`
  let D (q : S × ℝ) : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page q
  let W (p : S) (u v : ℂ) : ℝ :=
    extDeriv (𝓡 3) N.form (F.page (p, 3 / 2)) ![D (p, 3 / 2) (u, 0), D (p, 3 / 2) (v, 0)]
  have key {j : Fin g ⊕ Fin g} {z : ℂ} (hz : |z.im| < δ₁) (u v : ℂ) :
      W (P j z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z u) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z v) =
        (conj u * v).im := by
    have ht : -(1 / 2 - ε) ∈ Ioo (-(1 - 2 * ε)) 0 := ⟨by linarith, by linarith⟩
    have ht₀ : -ℓ' / 2 ∈ Ioo (-ℓ') 0 := ⟨by linarith, by linarith⟩
    have hPz : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z := (hP j).1.contMDiffOn.contMDiffAt
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (hz.trans_le hδ₁))
    have hhz : ∀ᶠ y in 𝓝 z, F.height (P j y) = 0 := by
      filter_upwards [(isOpen_lt (f := fun z : ℂ => |z.im|) (by fun_prop)
        continuous_const).mem_nhds hz] with y hy using hh j y hy
    obtain ⟨h1, h2⟩ := N.isLineMap_pageLine (G := N.toExactField) rfl (fun _ _ => rfl) hB hε hF hhz
      hPz ⟨by linarith [ht₀.1], ht₀.2⟩ ht
      (hb.page_mem_back j z hz (-ℓ' / 2) ⟨by linarith, by linarith⟩).1
      ((hP j).2.mfderiv_apply z 0 (hz.trans_le hδ₁) (by norm_num))
      (hb.isLineMap_pageLine (j := j) hδ₁ hP hμ hεℓ hℓ₁ hF hh hB hz ht₀)
    have h3 := (N.mfderiv_pageLine (p := (z, -(1 / 2 - ε))) hPz h1).2
    have h4 : N.edgePoint j (P j z) (-(1 / 2 - ε)) = (P j z, 3 / 2) :=
      Prod.ext rfl (by simp [AlignedField.edgePoint])
    let E : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) (z, -(1 / 2 - ε))
    let W' (q : S × ℝ) (u v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
      extDeriv (𝓡 3) N.form (F.page q) ![u, v]
    have h5 (u : ℂ) : E (u, 0) = D (P j z, 3 / 2) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z u, 0) := by
      have h5 : E (u, 0) = D (N.edgePoint j (P j z) (-(1 / 2 - ε)))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z u, -(zeroSign j * 0)) := h3 (u, 0)
      rw [h5, h4, mul_zero, neg_zero]
    have h6 : W' (N.edgePoint j (P j z) (-(1 / 2 - ε))) (E (u, 0)) (E (v, 0)) = (conj u * v).im :=
      h2.extDeriv_eq (u, 0) (v, 0)
    rw [h4, h5, h5] at h6
    exact h6
  have h1 := key (j := j) hz' u' v'
  rw [← hzz] at h1
  rw [← key (j := i) hz, ← h1]
  exact congrArg₂ (W (P i z)) hu hv

omit [RiemannSurface S] in
/-- The points of the pages near the curves. -/
theorem AlignedField.IsBarrier.edgePoint_mem (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β)
    (hμ : 0 < μ) (hε : 0 < ε) (hℓ₁ : 0 ≤ ℓ₁) {j : Fin g ⊕ Fin g} {z : ℂ} (hz : |z.im| < δ₁) {t : ℝ}
    (ht : t ∈ Ioo (-(1 - 2 * ε)) 0) : N.edgePoint j (P j z) t ∈ F.page.source ∧
      (N.edgePoint j (P j z) t).2 ∈ Ioo (1 + ε) (2 - ε) := by
  have h1 : (N.edgePoint j (P j z) t).2 ∈ Ioo (1 + ε) (2 - ε) := by
    cases j <;> simp only [AlignedField.edgePoint, zeroSign, Sum.elim_inl, Sum.elim_inr] <;>
      constructor <;> linarith [ht.1, ht.2]
  have h2 := (hb.page_mem_back j z hz 0 ⟨by linarith, by positivity⟩).1
  rw [F.page_source] at h2
  exact ⟨F.mem_page_source_of_mem_Ioo (fun h => h2.1 h)
    ⟨by linarith [h1.1], by linarith [h1.2]⟩, h1⟩

omit [RiemannSurface S] in
/-- In the pages the lines of a generator are those of its points. -/
theorem AlignedField.IsGuided.pageLine_mem_iff {K' κ' ℓ η : ℝ} {x : SymmetricProductSpace S g}
    {G : ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (hG : N.IsGuided K' κ' ℓ η (fun _ => x) (fun _ => G) ξ V)
    (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β) (hμ : 0 < μ) (hε : ε ∈ Ioo 0 (1 / 2)) (hℓ₁ : 0 ≤ ℓ₁)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A)
    (hh : ∀ j, ∀ z : ℂ, |z.im| < δ₁ → F.height (P j z) = 0) (hd : 0 ≤ d) (hB : H.radius 0 < B)
    {R : ℝ} (hR : R < B) {j : Fin g ⊕ Fin g} {z : ℂ} (hz : |z.im| < δ₁) {t : ℝ}
    (ht : t ∈ Ioo (-(1 - 2 * ε)) 0) :
    (0, N.pageLine j (z, t)) ∈ N.surface (fun _ => x) ξ ∪ N.planes R ↔ P j z ∈ points x := by
  obtain ⟨h2, h3⟩ := hb.edgePoint_mem hμ hε.1 hℓ₁ (j := j) hz ht
  obtain ⟨u, hu⟩ : ∃ u, u = (N.edgePoint j (P j z) t).2 := ⟨_, rfl⟩
  rw [← hu] at h3
  have h4 : P j z ≠ c.symm 0 := by
    rw [F.page_source] at h2
    exact fun h => h2.1 h
  have h5 := hG.discMap_mem_surface_iff hμ hd hB hε hF (ζ := ((2 - u : ℝ) : ℂ))
    (by rw [ofReal_re]; constructor <;> linarith [h3.1, h3.2]) h4
  have h6 : discMap F.height F.page (((2 - u : ℝ) : ℂ), P j z) = (0, N.pageLine j (z, t)) := by
    refine Prod.ext ?_ ?_
    · simp only [discMap, ofReal_im, hh j z hz, sub_zero]
    · simp only [discMap, ofReal_re, sub_sub_cancel, hu]
      rfl
  rw [h6] at h5
  refine Iff.trans ⟨fun h => h.resolve_right ?_, Or.inl⟩ h5
  rintro ⟨i, p, -, hp, h7⟩
  replace h7 : N.handle i p = N.pageLine j (z, t) := h7
  refine hF _ h2 (hu ▸ h3) (h7 ▸ N.handle_subset i ((N.handle i).map_source ?_) :
    N.pageLine j (z, t) ∈ A)
  rw [(N.isScaled i).source_eq, mem_ball_zero_iff]
  exact hp.trans_lt hR

omit [RiemannSurface S] in
/-- **Near a point of the generator** in the pages, the functions of static fields grow with the
distance from the curve, up to the distance from the point. -/
theorem AlignedField.IsJoinedForm.sub_le_mul_function {B₀ η M₀ k : ℝ} {x' : Fin g ⊕ Fin g → ℝ}
    {φ' : ℝ → M → ℝ} {α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hJ : N.IsJoinedForm (N.back r ℓ' φ) B₀ η (2 * ℓ') (k * μ) m h β (fun j _ => x' j) φ' α)
    (hδ₁ : δ₁ ≤ δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    (hb : N.IsBarrier r δ₁ ℓ₁ φ κ (k * μ) C e m h β) (hκ : 0 < κ) (hμ : 0 < μ) (hμℓ : 4 * μ ≤ ℓ')
    (hk : 0 < k) (hη : 0 < η) (hεℓ : ε + 2 * (2 * ℓ') < 1 / 2)
    (hD : ∀ j, N.collar η (4 * (2 * ℓ')) j ⊆ lineDomain δ μ (-min δ ℓ₁) (N.delay j))
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A) (hd : 0 < d)
    (hηκ : ∀ j, (η * N.height j 0) ^ 2 ≤ κ)
    (hM : ∀ j, ∀ t ∈ Ioo (-ℓ') 0, |collarWeight B₀ μ d (N.delay j) (N.height j) t| ≤ M₀)
    {j : Fin g ⊕ Fin g} {z : ℂ} {y : ℝ} (hz : |z.im| < δ₁) (hy : ∃ k : ℤ, (x' j : ℂ) = y + k * w)
    {t : ℝ} (ht : t ∈ Ioo (-ℓ') 0) :
    z.im ^ 2 / ((1 + δ₁ ^ 2 / κ) * (k * ℓ')) - 20 * M₀ / w ^ 2 * ‖z - y‖ ^ 2 ≤
      zeroSign j * φ' 0 (N.pageLine j (z, t)) := by
  have hℓ' : 0 < ℓ' := by linarith
  have hkμ : 0 < k * μ := mul_pos hk hμ
  obtain ⟨n, hn⟩ := hy
  have h2 := hJ.le_mul_function hδ₁ hP hb hμ hkμ hη hℓ' (by linarith) hεℓ hD hF hd hηκ hM j 0 t ht
    (z + n * w) (by simpa using hz)
  have h3 : N.pageLine j (z + n * w, t) = N.pageLine j (z, t) := by
    have h3 : P j (z + n * w) = P j z :=
      (((hP j).1.mono hδ₁).eq_iff _ _ hz (by simpa using hz)).2 ⟨n, rfl⟩ |>.symm
    simp only [AlignedField.pageLine, h3]
  have h4 : (z + n * w).im = z.im := by simp
  have h5 : z + n * w - x' j = z - y := by
    rw [hn]
    ring
  have h6 : 1 / (k * ℓ') ≤ m j t / (2 * (k * μ)) := by
    have h6 : 0 < 4 * μ - t := by linarith [ht.2]
    rw [hb.factor_eq j t ht.2.le, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h7 : 4 * μ - t ≤ 2 * ℓ' := by linarith [ht.1]
    nlinarith [mul_le_mul_of_nonneg_left h7 hkμ.le]
  obtain ⟨h7, h8⟩ := hb.sq_le_mul_square hκ hz
  rw [h3, h4, h5] at h2
  refine le_trans (sub_le_sub_right ?_ _) h2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h6 h7)
  rw [one_div_mul_eq_div, ← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rwa [div_le_iff₀' (by positivity)]

end SeibergWitten.HeegaardPlug
