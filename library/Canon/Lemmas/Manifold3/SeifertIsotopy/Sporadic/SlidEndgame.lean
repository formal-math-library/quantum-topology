/-
A slid stretch and a cap whose classes make a run.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RunClass
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.StretchEndgame
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Chain

/-!
# A slid stretch and a cap

An isotopy parks the knot without raising its width, so that the segment of the left edge between
two times becomes stretches over an embedded curve of the level, whose class is known. If this
class and that of a cap on the other side make a run of different arcs between two crossings, in
either order, the knot gets thinner.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.isImprovable_of_slid_stretch`
-/

open Set Function Filter Topology Port Surface
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M}
  {α : ℕ} {a : ℝ × ℝ → M} {S S' : Set M} {Φ Φ' : C(SolidTorus, M)} {ψ ψ' : C(ℝ × ℝ, Cover)}
  {δ δ' : ℝ} {q q' κ κ' : ℤ} {c c' d d' T ta t₀ t₁ : ℝ} {η : I} {n N : ℕ} [NeZero n] {τ : ℤ}
  {θ θ' : ℤ → ℝ} {u : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = ta}}
  {cc : ZMod n → C(I, {y : M // h y = ta})} {K : Type*} [Group K]

/-- **A slid stretch and a cap with a run improve the knot.** -/
theorem IsBandPushed.isImprovable_of_slid_stretch (B : IsBandMap γ α a)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η)
    (hS : IsStripSide a S Φ ψ δ q κ) (hS' : IsStripSide a S' Φ' ψ' δ' q' κ')
    (hSS : Disjoint S S') (hcompl : S ∪ S' = (a '' strip)ᶜ)
    (G : IsBandGraph γ a h ta τ θ θ' u P cc) {e : ℤ} (he : ∀ i, θ' i + δ = θ (i + e))
    (hP : IsArcGraph P cc) (hθ : StrictMono θ) (hN : n = α * N) (hta : ta ∈ Icc c' d')
    (hta₀ : ta ∈ Icc c d) (hdom : ∀ x, h (Φ (coverMap x)) = ta → pushDomain h Φ c d η ∈ 𝓝 x)
    (ht : t₀ < t₁) (hc : c ≤ t₀) (hd : t₁ ≤ d) (hT : 2 * T = t₀ + t₁)
    (hfin : (range γ ∩ h ⁻¹' {T}).Finite) {U : Set ℝ}
    (V : ∀ {x y : LevelOff h γ T}, Path.Homotopic.Quotient x y → K)
    (hmul : ∀ {x y z : LevelOff h γ T} (p : Path.Homotopic.Quotient x y)
      (p' : Path.Homotopic.Quotient y z), V (p.trans p') = V p * V p')
    (hinj : ∀ {x y : LevelOff h γ T} (p p' : Path.Homotopic.Quotient x y), V p = V p' → p = p')
    {f₀ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hf₀ : Homeomorph.IsotopicThrough ⊤ f₀.toHomeomorph 1)
    {Θ₁ : ℝ → M → M} (hΘ₁ : IsKnotFlow h (f₀ ∘ γ) Θ₁ c d)
    (hK : ∀ y, h y = T → (y ∈ range (f₀ ∘ γ) ↔ y ∈ range γ))
    (hfin₁ : ∀ v ∈ Icc c d, (range (f₀ ∘ γ) ∩ h ⁻¹' {v}).Finite)
    (hext : HasFiniteExtrema (h ∘ f₀ ∘ γ))
    (hnc : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (f₀ (γ s)) ≠ 0)
    (hknot : ∀ s, h (f₀ (γ s)) ∈ Icc t₀ t₁ → deriv (h ∘ f₀ ∘ γ) s ≠ 0)
    (hwidth : pairWidth (h ∘ f₀ ∘ γ) ≤ pairWidth (h ∘ γ))
    (hstay : ∀ s, t₁ ≤ h (γ s) ∨ t₁ ≤ h (f₀ (γ s)) → f₀ (γ s) = γ s)
    (hagree : ∀ x, h x = t₁ → levelProj h Θ₁ T x = levelProj h Θ T x)
    {pA pB : ℝ} (hgap : pA < pB ∧ ∀ z ∈ Ioo pA pB, h (a (-1, z)) < t₀)
    (hpA : h (a (-1, pA)) = t₀) (hpB : h (a (-1, pB)) = t₀)
    (hkeep : ∀ s ∈ Icc ((α : ℝ) * pA) (α * pB), f₀ (γ s) = γ s)
    {W : ℝ → M} (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W)
    (hWt : ∀ r ∈ Icc (-1 : ℝ) 1, h (W r) = T) (hWi : InjOn W (Icc (-1) 1))
    (hWv : ∀ r ∈ Icc (-1 : ℝ) 1, curveVelocity W r ≠ 0)
    (hWoff : ∀ r ∈ Ioo (-1 : ℝ) 1, W r ∉ range (f₀ ∘ γ))
    (hWA : W (-1) = levelProj h Θ₁ T (a (-1, pA))) (hWB : W 1 = levelProj h Θ₁ T (a (-1, pB)))
    {i i₁ j' l D : ℤ} {pL : Path (hp.push (G.bandCorner hta i)) (hp.push (G.bandCorner hta i₁))}
    {X : Path (hp.foot (G.bandCorner hta i)) (hp.foot (G.bandCorner hta i₁))}
    (hX : ∀ s : I, (X s : M) = W (2 * s - 1))
    (hXoff : IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ} X
      (((hp.germ (G.bandCorner hta i)).trans (pL.map continuous_subtype_val)).trans
        (hp.germ (G.bandCorner hta i₁)).symm))
    {e₁ p₁ q₁ : ℝ} {wh : ℝ → ℝ × ℝ} (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e₁ p₁ q₁ wh)
    {R : Path.Homotopic.Quotient (hp.push (G.bandCorner hta j')) (hp.push (G.bandCorner hta l))}
    (hR : hp.IsArcClass wh (G.bandCorner hta j') (G.bandCorner hta l) R)
    (hstr : ∀ ν A B' : ℝ, (∀ s : ℝ, a (e₁, (α : ℝ)⁻¹ * s + ν) = γ s) →
      (α : ℝ)⁻¹ * A + ν = p₁ → (α : ℝ)⁻¹ * B' + ν = q₁ →
      ∀ (k : ℤ) (ρ : ℝ), 0 < ρ → (α : ℝ) * pB + 5 * ρ ≤ A + k →
        B' + k + 5 * ρ ≤ α * pA + 1 → t₀ + 2 * ρ < t₁ →
      ∃ (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (y r y' r' : ℝ → ℝ) (p₂ q₂ η₂ m₂ p₃ q₃ η₃ m₃ : ℝ),
        Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
        IsLowStretch h (f₀ ∘ γ) Θ₁ f t₀ t₁ T W (α * pA) (α * pB) ρ y r p₂ q₂ η₂ m₂ ∧
        IsHighStretch h (f₀ ∘ γ) Θ₁ f t₀ t₁ T (fun r => levelProj h Θ₁ T (a (wh r))) (A + k)
          (B' + k) ρ y' r' p₃ q₃ η₃ m₃ ∧
        ∀ s ∈ Ico ((α : ℝ) * pA - 2 * ρ) (α * pA - 2 * ρ + 1), s ∉ Ioo p₂ q₂ → s ∉ Ioo p₃ q₃ →
          f (f₀ (γ s)) = f₀ (γ s))
    (hD : D ≠ 0) (hdist : ∀ x : ℕ, 0 < x → x < D.natAbs → ¬(n : ℤ) ∣ x * (τ + e))
    (hND : ¬(N : ℤ) ∣ D * (τ + e))
    (hord : ((n : ℤ) ∣ j' - i₁ ∧ (n : ℤ) ∣ l - (i + D * (τ + e)) ∧
        V (Path.Homotopic.Quotient.mk pL) * V R = arcRun (fun m => V (Path.Homotopic.Quotient.mk
          ((hp.isPushed hS G he hta).arc m))) (τ + e) i D) ∨
      ((n : ℤ) ∣ i - l ∧ (n : ℤ) ∣ i₁ - (j' + D * (τ + e)) ∧
        V R * V (Path.Homotopic.Quotient.mk pL) = arcRun (fun m => V (Path.Homotopic.Quotient.mk
          ((hp.isPushed hS G he hta).arc m))) (τ + e) j' D)) :
    IsImprovable h γ U := by
  set γ₁ : ℝ → M := f₀ ∘ γ
  have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
  have hαp : (0 : ℝ) < α := Nat.cast_pos.2 (by have := B.two_le; omega)
  have hNn : (N : ℤ) ∣ n := ⟨α, by rw [hN]; push_cast; ring⟩
  -- the parked knot
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ₁ := f₀.contMDiff.comp B.knot_smooth
  have hγv : ∀ s, curveVelocity γ₁ s ≠ 0 := fun s h0 => by
    refine B.knot_immersed s ((f₀.mfderivToContinuousLinearEquiv (by simp) (γ s)).injective
      (Eq.trans ?_ (map_zero _).symm))
    have hc' := mfderiv_comp s (f₀.mdifferentiable (by simp) (γ s))
      (B.knot_smooth.mdifferentiableAt (x := s) (by simp))
    exact ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) hc').symm).trans h0
  have hleft : ∀ z, γ ((α : ℝ) * z) = a (-1, z) := fun z => (B.left_edge z).symm
  have hγ₁left : ∀ z ∈ Icc pA pB, γ₁ ((α : ℝ) * z) = a (-1, z) := fun z hz =>
    (hkeep _ ⟨mul_le_mul_of_nonneg_left hz.1 hαp.le, mul_le_mul_of_nonneg_left hz.2 hαp.le⟩).trans
      (hleft z)
  have hlA := hγ₁left pA (left_mem_Icc.2 hgap.1.le)
  have hlB := hγ₁left pB (right_mem_Icc.2 hgap.1.le)
  have hbelow : ∀ s ∈ Ioo ((α : ℝ) * pA) (α * pB), h (γ₁ s) < t₀ := fun s hs => by
    have hz : s / α ∈ Ioo pA pB := ⟨(lt_div_iff₀ hαp).2 (by linarith [hs.1]),
      (div_lt_iff₀ hαp).2 (by linarith [hs.2])⟩
    have h1 := hγ₁left _ (Ioo_subset_Icc_self hz)
    rw [mul_div_cancel₀ _ hα] at h1
    rw [h1]
    exact hgap.2 _ hz
  -- the segment above
  obtain ⟨ν, hν⟩ := B.exists_edgeLine hhigh.edge_eq
  set A := (p₁ - ν) * α
  set B' := (q₁ - ν) * α
  have hAν : (α : ℝ)⁻¹ * A + ν = p₁ := by simp only [A]; field_simp; ring
  have hBν : (α : ℝ)⁻¹ * B' + ν = q₁ := by simp only [B']; field_simp; ring
  have hAB : A < B' := mul_lt_mul_of_pos_right (by linarith [hhigh.lt]) hαp
  have hγA : γ A = a (wh (-1)) := by rw [hhigh.left, ← hAν, hν]
  have hγB : γ B' = a (wh 1) := by rw [hhigh.right, ← hBν, hν]
  have hwlev : IsBandArc (h ∘ a) t₁ wh := by simpa [comp_def] using hhigh.arc.neg
  have hlev : ∀ r ∈ Icc (-1 : ℝ) 1, h (a (wh r)) = t₁ := hwlev.level
  have hhA : h (γ A) = t₁ := by rw [hγA]; exact hlev _ (left_mem_Icc.2 (by norm_num))
  have hhB : h (γ B') = t₁ := by rw [hγB]; exact hlev _ (right_mem_Icc.2 (by norm_num))
  have h₁A : γ₁ A = a (wh (-1)) := (hstay A (Or.inl hhA.ge)).trans hγA
  have h₁B : γ₁ B' = a (wh 1) := (hstay B' (Or.inl hhB.ge)).trans hγB
  have habove' : ∀ s ∈ Ioo A B', t₁ < h (γ s) := fun s hs => by
    rw [← hν s]
    refine neg_lt_neg_iff.1 (hhigh.below _ ⟨?_, ?_⟩)
    · rw [← hAν]
      linarith [mul_lt_mul_of_pos_left hs.1 (inv_pos.2 hαp)]
    · rw [← hBν]
      linarith [mul_lt_mul_of_pos_left hs.2 (inv_pos.2 hαp)]
  have habove : ∀ s ∈ Ioo A B', t₁ < h (γ₁ s) := fun s hs => by
    show t₁ < h (f₀ (γ s))
    rw [hstay s (Or.inl (habove' s hs).le)]
    exact habove' s hs
  have hdiff : γ A ≠ γ B' := fun he' => by
    obtain ⟨k, hk⟩ := B.knot_injective A B' he'
    have hk1 : 1 ≤ k := by
      have : (0 : ℝ) < k := by linarith
      exact_mod_cast this
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    -- the knot would stay above the slab
    obtain ⟨j, hj1, hj2⟩ : ∃ j : ℤ, A ≤ α * pA + j ∧ (α : ℝ) * pA + j < A + 1 :=
      ⟨⌈A - α * pA⌉, by linarith [Int.le_ceil (A - α * pA)],
        by linarith [Int.ceil_lt_add_one (A - α * pA)]⟩
    have hlo : h (γ ((α : ℝ) * pA + j)) = t₀ := by
      rw [show γ ((α : ℝ) * pA + j) = γ (α * pA) by
        simpa using B.knot_period.int_mul j (α * pA), hleft, hpA]
    rcases hj1.eq_or_lt with h1 | h1
    · rw [← h1, hhA] at hlo
      exact ht.ne' hlo
    · exact (habove' _ ⟨h1, by linarith⟩).not_gt (hlo ▸ ht)
  set Wh : ℝ → M := fun r => levelProj h Θ₁ T (a (wh r))
  have hTI : T ∈ Icc c d := ⟨by linarith, by linarith⟩
  obtain ⟨hWhs, hWht, hWhv⟩ :=
    hΘ₁.levelProj_arc hh B hwlev ⟨hc.trans ht.le, hd⟩ hTI
  have hends : ∀ {r : ℝ}, r ∈ Icc (-1 : ℝ) 1 → r ∉ Ioo (-1 : ℝ) 1 → r = -1 ∨ r = 1 := fun hr hI =>
    hr.1.eq_or_lt.imp Eq.symm fun h1 => hr.2.eq_or_lt.resolve_right fun h2 => hI ⟨h1, h2⟩
  have hWhi : InjOn Wh (Icc (-1) 1) := fun r hr s hs he' => by
    have he'' := hΘ₁.eq_of_levelProj_eq ((hlev r hr).trans (hlev s hs).symm) he'
    by_cases hrI : r ∈ Ioo (-1 : ℝ) 1
    · by_cases hsI : s ∈ Ioo (-1 : ℝ) 1
      · obtain ⟨k, hk⟩ := B.interior_injective _ _ (hwlev.inside r hrI) (hwlev.inside s hsI) he''
        exact (hwlev.injOn s hs r hr k hk).1.symm
      · refine absurd (edge_mem_range B ?_) (he'' ▸ B.interior_off _ (hwlev.inside r hrI))
        rcases hends hs hsI with rfl | rfl
        exacts [hwlev.start, hwlev.finish]
    · by_cases hsI : s ∈ Ioo (-1 : ℝ) 1
      · refine absurd (edge_mem_range B ?_) (he''.symm ▸ B.interior_off _ (hwlev.inside s hsI))
        rcases hends hr hrI with rfl | rfl
        exacts [hwlev.start, hwlev.finish]
      rcases hends hr hrI with rfl | rfl <;>
        rcases hends hs hsI with rfl | rfl
      · rfl
      · exact absurd (hγA.trans (he''.trans hγB.symm)) hdiff
      · exact absurd (hγA.trans (he''.symm.trans hγB.symm)) hdiff
      · rfl
  have hWhoff : ∀ r ∈ Ioo (-1 : ℝ) 1, Wh r ∉ range γ₁ := fun r hr hm => by
    obtain ⟨s, hs⟩ := (hΘ₁.levelProj_mem_range_iff hTI (by
      rw [hlev r (Ioo_subset_Icc_self hr)]; exact ⟨hc.trans ht.le, hd⟩)).1 hm
    have hge : t₁ ≤ h (γ₁ s) := by rw [hs, hlev r (Ioo_subset_Icc_self hr)]
    exact B.interior_off _ (hwlev.inside r hr) ⟨s, (hstay s (Or.inr hge)).symm.trans hs⟩
  -- both orders
  have hfinish : (∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      HasFiniteExtrema (h ∘ f ∘ γ₁) ∧ pairWidth (h ∘ f ∘ γ₁) < pairWidth (h ∘ γ₁) ∧
      ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (f (γ₁ s)) ≠ 0) → IsImprovable h γ U := by
    rintro ⟨f, hf, hext', hlt, hnc'⟩
    refine ⟨f₀.trans f, ?_, Or.inl ⟨hext', hlt.trans_le hwidth, hnc'⟩⟩
    have h' := hf.mul hf₀
    rw [mul_one] at h'
    exact h'
  have hper : Periodic γ₁ 1 := B.knot_period.comp f₀
  have hγi : ∀ s r, γ₁ s = γ₁ r → ∃ k : ℤ, r = s + k := fun s r he' =>
    B.knot_injective s r (f₀.injective he')
  have hneN : ∀ {x y : ℤ}, (n : ℤ) ∣ y - (x + D * (τ + e)) →
      hp.foot (G.bandCorner hta x) ≠ hp.foot (G.bandCorner hta y) := fun {x y} hxy he' => by
    refine hND ?_
    have h1 := (hp.foot_bandCorner_eq_iff G B hθ hta hN x y).1 he'
    have h2 := h1.sub (hNn.trans hxy)
    rwa [show y - x - (y - (x + D * (τ + e))) = D * (τ + e) by ring] at h2
  have hside : ∀ y ∈ Ioo (-1 : ℝ) 1, |(wh y).1| < 1 := hwlev.inside
  rcases hord with ⟨hj, hl, hV⟩ | ⟨hj, hl, hV⟩
  · have hcopy := (G.coverMap_bandCorner hS hta hj).symm
    set R' := R.cast (hp.push_congr hcopy) rfl
    have hR' : hp.IsArcClass wh (G.bandCorner hta i₁) (G.bandCorner hta l) R' := hR.congr hcopy rfl
    obtain ⟨r, x, hr, hx, hxoff, hrx⟩ := hp.exists_simpleFoot hS hS' B hSS hcompl G he hP hta hta₀
      hdom V hmul hinj hD hl hdist ((Path.Homotopic.Quotient.mk pL).trans R')
      (by rw [hmul, gauge_cast V R, hV])
    obtain ⟨pH, X', hpH, hX', hXoff'⟩ := hR'.exists_foot B hfin hside
    refine hfinish (hp.exists_pairWidth_lt_of_stretches hh ht hc hd hT hγ hper hγi hγv hΘ₁ hK hfin₁
      hext hnc hknot (mul_lt_mul_of_pos_left hgap.1 hαp) (by rw [hlA, hpA]) (by rw [hlB, hpB])
      hbelow hAB (by rw [h₁A, hlev _ (left_mem_Icc.2 (by norm_num))])
      (by rw [h₁B, hlev _ (right_mem_Icc.2 (by norm_num))]) habove hW hWt hWi hWv hWoff hWhs hWht
      hWhi hWhv hWhoff (by rw [hlA, hWA]) (by rw [hlB, hWB]) (by rw [h₁A]) (by rw [h₁B])
      (hstr ν A B' hν hAν hBν) hX (fun s => ?_) ?_ hXoff hXoff' (hneN hl) x hx hxoff hrx)
    · rw [hX', hagree _ (hlev _ ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)]
    · exact Path.Homotopic.Quotient.exact (by
        rw [Path.Homotopic.Quotient.mk_trans, ← hpH]
        exact hr)
  · have hcopy := G.coverMap_bandCorner hS hta hj
    set R' := R.cast rfl (hp.push_congr hcopy)
    have hR' : hp.IsArcClass wh (G.bandCorner hta j') (G.bandCorner hta i) R' := hR.congr rfl hcopy
    obtain ⟨r, x, hr, hx, hxoff, hrx⟩ := hp.exists_simpleFoot hS hS' B hSS hcompl G he hP hta hta₀
      hdom V hmul hinj hD hl hdist (R'.trans (Path.Homotopic.Quotient.mk pL))
      (by rw [hmul, gauge_cast V R, hV])
    obtain ⟨pH, X', hpH, hX', hXoff'⟩ := hR'.exists_foot B hfin hside
    refine hfinish (hp.exists_pairWidth_lt_of_stretches_reversed hh ht hc hd hT hγ hper hγi hγv hΘ₁
      hK hfin₁ hext hnc hknot (mul_lt_mul_of_pos_left hgap.1 hαp) (by rw [hlA, hpA])
      (by rw [hlB, hpB]) hbelow hAB (by rw [h₁A, hlev _ (left_mem_Icc.2 (by norm_num))])
      (by rw [h₁B, hlev _ (right_mem_Icc.2 (by norm_num))]) habove hW hWt hWi hWv hWoff hWhs hWht
      hWhi hWhv hWhoff (by rw [hlA, hWA]) (by rw [hlB, hWB]) (by rw [h₁A]) (by rw [h₁B])
      (hstr ν A B' hν hAν hBν) (fun s => ?_) hX ?_ hXoff' hXoff (hneN hl) x hx hxoff hrx)
    · rw [hX', hagree _ (hlev _ ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)]
    · exact Path.Homotopic.Quotient.exact (by
        rw [Path.Homotopic.Quotient.mk_trans, ← hpH]
        exact hr)

end Manifold3.SeifertIsotopy

end
