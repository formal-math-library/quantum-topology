import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.GraphFixed
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.StripPush
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels

/-!
# Curves in a band straightened

A closed curve which follows a circle of a necklace near the two vertices and runs between them
over the two half turns of a band is carried onto the circle by an isotopy fixing all other
circles.

## Main results

* `Canon.Necklace.IsCircleBand.exists_reaches_of_strips`: the straightened curve.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {n : ℕ} {N : Necklace F n}

/-- A curve through the two vertices which follows the circle near them and lies over one half turn
between them and over the other one after them is carried onto the circle. -/
theorem IsCircleBand.exists_reaches_of_strips [IsManifold (𝓡 2) ∞ F] {e : ℝ × ℝ → F} {i : ZMod n}
    (he : N.IsCircleBand e i) {P : Set F} (hP : P ⊆ ⋃ k ∈ ({i}ᶜ : Set (ZMod n)), N.core k)
    {δ : SimpleClosedCurve (𝓡 2) F} {τ₀ τ₁ : ℝ} (h₀ : τ₀ < τ₁) (h₁ : τ₁ < τ₀ + 1)
    (hδa : δ τ₀ = e (0, 0)) (hδb : δ τ₁ = e (1 / 2, 0))
    (hga₀ : ∀ᶠ s in 𝓝 τ₀, δ s ∈ range fun x => e (x, 0))
    (hgb₀ : ∀ᶠ s in 𝓝 τ₁, δ s ∈ range fun x => e (x, 0))
    (hA₀ : ∀ s ∈ Ioo τ₀ τ₁, δ s ∈ e '' (Ioo 0 (1 / 2) ×ˢ univ))
    (hA₁ : ∀ s ∈ Ioo τ₁ (τ₀ + 1), δ s ∈ e '' (Ioo (1 / 2) 1 ×ˢ univ)) :
    ∃ ρ : SimpleClosedCurve (𝓡 2) F, Reaches P δ ρ ∧ range ρ = N.core i := by
  have hπ := Real.pi_pos
  have hband := he.isAnnularBand
  have hcore : ∀ x, x ∈ N.core i → x ∈ range fun x => e (x, 0) := fun _ hx =>
    he.range_axis.symm ▸ hx
  set e₂ : ℝ × ℝ → F := fun q => e (q.1 + 1 / 2, q.2) with he₂'
  have he₂ : N.IsCircleBand e₂ i := he.half_turn
  have hS₂ : e₂ '' (Ioo 0 (1 / 2) ×ˢ univ) = e '' (Ioo (1 / 2) 1 ×ˢ univ) := by
    rw [image_half_turn, zero_add, add_halves]
  have hper : ∀ y : ℝ, e (1, y) = e (0, y) := fun y => by
    rw [show ((1 : ℝ), y) = ((0 : ℝ) + ((1 : ℤ) : ℝ), y) by simp, hband.apply_add_int]
  have hsub : ∀ {a b : ℝ}, a < b →
      ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (fun r => δ (a + r * (b - a))) ∧
      ∀ r, mfderiv 𝓘(ℝ) (𝓡 2) (fun r => δ (a + r * (b - a))) r (1 : ℝ) ≠ 0 := by
    intro a b hab
    have hl : ∀ r : ℝ, HasDerivAt (fun r => a + r * (b - a)) (b - a) r := fun r => by
      simpa using ((hasDerivAt_id r).mul_const (b - a)).const_add a
    refine ⟨δ.contMDiff_toFun.comp (ContDiff.contMDiff (by fun_prop)), fun r h => ?_⟩
    have hm := mfderiv_comp r ((δ.contMDiff_toFun.mdifferentiable (by simp)) (a + r * (b - a)))
      (hl r).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    rw [(hl r).hasFDerivAt.hasMFDerivAt.mfderiv] at hm
    rw [show (fun r => δ (a + r * (b - a))) = δ.toFun ∘ fun r => a + r * (b - a) from rfl, hm] at h
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ) (𝓡 2) δ.toFun (a + r * (b - a))
    have h' : L ((1 : ℝ) • (b - a)) = 0 := h
    have h'' : (b - a) • L 1 = 0 := by
      rw [← map_smul, smul_eq_mul, mul_one]
      rwa [one_smul] at h'
    exact δ.immersion (a + r * (b - a)) ((smul_eq_zero.1 h'').resolve_left (by linarith))
  have hre : ∀ {a b : ℝ}, a < b → (fun r => δ (a + r * (b - a))) '' Ioo 0 1 =
      δ.toFun '' Ioo a b := by
    intro a b hab
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨_, ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨(s - a) / (b - a), ⟨div_pos (by linarith [hs.1]) (by linarith),
        by rw [div_lt_one (by linarith)]; linarith [hs.2]⟩, ?_⟩
      show δ (a + (s - a) / (b - a) * (b - a)) = δ s
      rw [div_mul_cancel₀ _ (by linarith), add_sub_cancel]
  have hstraight : ∀ {f : ℝ × ℝ → F}, N.IsCircleBand f i → ∀ {a b : ℝ}, a < b → b < a + 1 →
      (∀ x, x ∈ range (fun x => e (x, 0)) → x ∈ range fun x => f (x, 0)) →
      (∀ s ∈ Ioo a b, δ s ∈ f '' (Ioo 0 (1 / 2) ×ˢ univ)) → δ a = f (0, 0) → δ b = f (1 / 2, 0) →
      (∀ᶠ s in 𝓝 a, δ s ∈ range fun x => e (x, 0)) →
      (∀ᶠ s in 𝓝 b, δ s ∈ range fun x => e (x, 0)) →
      ∃ g : F → F, IsIsotopicToIdIn (𝓡 2) (f '' (Ioo 0 (1 / 2) ×ˢ univ)) g ∧
        g '' (δ.toFun '' Ioo a b) = (fun x => f (x, 0)) '' Ioo 0 (1 / 2) := by
    intro f hf a b hab hab1 hfe hmem h0 h1' hga hgb
    obtain ⟨g, hg, himg⟩ := hf.isAnnularBand.exists_isotopy_strip_arc (hsub hab).1
      (fun r _ => (hsub hab).2 r)
      (fun r hr r' hr' h => mul_right_cancel₀ (sub_ne_zero.2 hab.ne')
        (add_left_cancel ((δ.injOn_Ico a).mono (Icc_subset_Ico_right hab1)
          ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
          ⟨by nlinarith [hr'.1], by nlinarith [hr'.2]⟩ h)))
      (fun r hr => hmem _ ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩) (by simpa using h0)
      (by simpa using h1')
      (((continuous_const.add (continuous_id.mul continuous_const)).tendsto' 0 a
        (by simp)).eventually
        (hga.mono fun s => hfe _))
      (((continuous_const.add (continuous_id.mul continuous_const)).tendsto' 1 b
        (by simp)).eventually
        (hgb.mono fun s => hfe _))
    exact ⟨g, hg, by rw [← hre hab]; exact himg⟩
  have hδ1 : δ (τ₀ + 1) = e₂ (1 / 2, 0) := by
    show _ = e (1 / 2 + 1 / 2, _)
    rw [δ.periodic τ₀, hδa, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, hper]
  obtain ⟨f₀, hf₀, hF₀⟩ := hstraight he h₀ h₁ (fun _ h => h)
    (fun s hs => hA₀ s hs) (hδa) (hδb) (hga₀) (hgb₀)
  obtain ⟨f₁, hf₁, hF₁⟩ := hstraight he₂ h₁ (by linarith)
    (fun x ⟨r, hr⟩ => ⟨r - 1 / 2, by rw [← hr]; simp [he₂']⟩)
    (fun s hs => hS₂.symm ▸ hA₁ s hs)
    (by rw [hδb]; show e (1 / 2, 0) = e (0 + 1 / 2, 0); rw [zero_add]) hδ1 (hgb₀)
    (by
      have hp : ∀ s, δ (s - 1) = δ s := fun s => by
        simpa using (δ.periodic (s - 1)).symm
      refine ((tendsto_id.sub_const (1 : ℝ)).eventually
        (p := fun r => δ r ∈ range fun x => e (x, 0)) ?_).mono fun s hs => hp s ▸ hs
      simpa using hga₀)
  have hdS : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → (1 / 2 ≤ a ∨ b ≤ 1 / 2) →
      Disjoint (e '' (Ioo a b ×ˢ univ)) P := fun a b ha hb hab => disjoint_left.2 <| by
    rintro _ ⟨q, hq, rfl⟩ hx
    obtain ⟨k, hk, hkm⟩ := mem_iUnion₂.1 (hP hx)
    have hs := he.sin_eq_zero_of_mem_core (x := q.1) (y := q.2) hkm hk
    obtain ⟨m, hm | hm⟩ := sin_two_pi_mul_eq_zero_iff.1 hs
    · have u1 : (0 : ℝ) < m := by linarith [hq.1.1]
      have u2 : (m : ℝ) < 1 := by linarith [hq.1.2]
      norm_cast at u1 u2; omega
    · have u1 : (-1 : ℝ) < m := by linarith [hq.1.1]
      have u2 : (m : ℝ) < 1 := by linarith [hq.1.2]
      norm_cast at u1 u2
      obtain rfl : m = 0 := by omega
      rcases hab with h | h <;> simp at hm <;> linarith [hq.1.1, hq.1.2]
  rw [hS₂] at hf₁
  have hdis : Disjoint (e '' (Ioo 0 (1 / 2) ×ˢ univ)) (e '' (Ioo (1 / 2) 1 ×ˢ univ)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    obtain ⟨-, m, hm⟩ := hband.injective_mod _ _ hqp
    have u1 : (-1 : ℝ) < m := by linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
    have u2 : (m : ℝ) < 0 := by linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
    norm_cast at u1 u2; omega
  obtain ⟨ρ, hρ, hρs⟩ := exists_reaches δ
    ((hf₁.isSmoothlyIsotopicToId (hdS _ _ (by norm_num) le_rfl (.inl le_rfl))).comp
      (hf₀.isSmoothlyIsotopicToId (hdS _ _ le_rfl (by norm_num) (.inr le_rfl))))
  -- the points of the curve
  have hax : ∀ b : Bool, ρ (bif b then τ₁ else τ₀) = e (bif b then 1 / 2 else 0, 0) := fun b => by
    have hn : ∀ a c : ℝ, 0 ≤ a → c ≤ 1 → (1 / 2 ≤ a ∨ c ≤ 1 / 2) →
        e (bif b then 1 / 2 else 0, 0) ∉ e '' (Ioo a c ×ˢ univ) :=
          fun a c ha hc hac ⟨q, hq, hqe⟩ => by
      obtain ⟨-, m, hm⟩ := hband.injective_mod _ _ hqe
      have hq1 : Real.sin (2 * π * q.1) = 0 := by
        rw [show q.1 = (bif b then 1 / 2 else 0) - m by simp only at hm; linarith,
          show 2 * π * ((bif b then (1 / 2 : ℝ) else 0) - m) =
            2 * π * (bif b then 1 / 2 else 0) - m * (2 * π) by ring, Real.sin_sub_int_mul_two_pi]
        cases b <;> simp [show 2 * π * (2⁻¹ : ℝ) = π by ring]
      rcases hac with h | h
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt
          (show 2 * π * q.1 - 2 * π < 0 by nlinarith [hq.1.2])
          (by nlinarith [hq.1.1])).ne (by rw [Real.sin_sub_two_pi, hq1])
      · exact (Real.sin_pos_of_pos_of_lt_pi (show 0 < 2 * π * q.1 by nlinarith [hq.1.1])
          (by nlinarith [hq.1.2])).ne' hq1
    rw [hρs, comp_apply, show δ (bif b then τ₁ else τ₀) = e (bif b then 1 / 2 else 0, 0) by
      cases b; exacts [hδa, hδb], hf₀.apply_of_notMem (hn _ _ le_rfl (by norm_num) (.inr le_rfl)),
      hf₁.apply_of_notMem (hn _ _ (by norm_num) le_rfl (.inl le_rfl))]
  have hax0 : ρ τ₀ = e (0, 0) := hax false
  have hax1 : ρ τ₁ = e (1 / 2, 0) := hax true
  have hfull₀ : ρ.toFun '' Ioo (τ₀) (τ₁) = (fun x => e (x, 0)) '' Ioo 0 (1 / 2) := by
    rw [← hF₀, image_image]
    refine image_congr fun s hs => ?_
    rw [show ρ.toFun s = f₁ (f₀ (δ s)) from hρs s]
    exact hf₁.apply_of_notMem
      (disjoint_left.1 hdis (hf₀.mapsTo (hA₀ s hs)))
  have hfull₁ : ρ.toFun '' Ioo (τ₁) (τ₀ + 1) = (fun x => e (x, 0)) '' Ioo (1 / 2) 1 := by
    have h : (fun x => e₂ (x, 0)) '' Ioo 0 (1 / 2) = (fun x => e (x, 0)) '' Ioo (1 / 2) 1 := by
      rw [show (fun x => e₂ (x, 0)) = (fun x => e (x, 0)) ∘ fun x => x + 1 / 2 from rfl, image_comp,
        image_add_const_Ioo]
      norm_num
    rw [← h, ← hF₁, image_image]
    refine image_congr fun s hs => ?_
    rw [show ρ.toFun s = f₁ (f₀ (δ s)) from hρs s,
      hf₀.apply_of_notMem fun h => disjoint_left.1 hdis h (hA₁ s hs)]
  refine ⟨ρ, hρ, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, rfl⟩
    set r := τ₀ + Int.fract (s - τ₀)
    have hr : ρ s = ρ r := by
      have := (ρ.periodic).int_mul ⌊s - τ₀⌋ r
      rw [mul_one] at this
      rw [← this]
      exact congrArg ρ.toFun (by simp only [r, Int.fract]; ring)
    have h01 : τ₀ ≤ r ∧ r < τ₀ + 1 :=
      ⟨by linarith [Int.fract_nonneg (s - τ₀)], by linarith [Int.fract_lt_one (s - τ₀)]⟩
    rw [hr]
    rcases h01.1.eq_or_lt with h | h
    · rw [← h, hax0]; exact he.apply_mem_core _
    rcases lt_trichotomy r (τ₁) with h' | h' | h'
    · obtain ⟨x, -, hx⟩ := hfull₀.subset (mem_image_of_mem ρ.toFun ⟨h, h'⟩)
      exact hx ▸ he.apply_mem_core x
    · rw [h', hax1]; exact he.apply_mem_core _
    · obtain ⟨x, -, hx⟩ := hfull₁.subset (mem_image_of_mem ρ.toFun ⟨h', h01.2⟩)
      exact hx ▸ he.apply_mem_core x
  · intro z hz
    obtain ⟨x, rfl⟩ := hcore z hz
    simp only
    rw [← hband.apply_fract x 0]
    rcases (Int.fract_nonneg x).eq_or_lt with h | h
    · exact ⟨τ₀, by rw [← h, hax0]⟩
    rcases lt_trichotomy (Int.fract x) (1 / 2) with h' | h' | h'
    · exact image_subset_range _ _ (hfull₀.superset ⟨_, ⟨h, h'⟩, rfl⟩)
    · exact ⟨τ₁, by rw [h', hax1]⟩
    · exact image_subset_range _ _ (hfull₁.superset ⟨_, ⟨h', Int.fract_lt_one x⟩, rfl⟩)

end Canon.Necklace

end
