/-
The relative vanishing cycles of a collision for a path of potentials and for different times.
-/
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Lines
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.TransportPath
import Canon.Lemmas.SymplecticKhovanov.Potential.Collision

/-!
# Vanishing cycles of a collision at different times

The relative vanishing cycles of a collision at two times are joined by the submanifolds through
which transport carries them, and these are exact.  At late times they are also joined to the
vanishing cycles for other potentials.

## Main results

* `KahlerPotential.IsRelativeVanishingCycle.exists_isPotentialPath`
* `KahlerPotential.exists_isPotentialPath_collision`
* `FurtherTheory.SymplecticKhovanov.exists_isExactPath_collision`
-/

open EmbeddedKahler Filter FurtherTheory.SymplecticKhovanov Function Set SymplecticKhovanov Topology
open SeidelSmith SeidelSmith.Transport
open scoped ContDiff

noncomputable section

namespace KahlerPotential

section Tame

variable {B W : Type*} {E : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {G : B × E → W} {O : Set B} (hG : IsTameFamily G O) {β : ℝ → B} (hβ : ContDiff ℝ ∞ β)
  {Φ : E → ℝ} (hc : ∀ a, IsCompact {y | Φ y ≤ a})
include hG hβ hc

/-- **The vanishing cycles at two times** are joined by exact submanifolds. -/
theorem IsRelativeVanishingCycle.exists_isPotentialPath {K V : Set E} {s₀ : ℝ}
    (hβO : ∀ s ∈ Ico s₀ 1, β s ∈ O)
    (hV : IsRelativeVanishingCycle Φ (fun s => level G (β s)) K s₀ V) {s₁ : ℝ} (hs₁ : s₁ ∈ Ico s₀ 1)
    {d : ℕ} (hd : IsPotentialPath d (fun _ => level G (β s₁)) (fun _ => Φ)
      (vanishingSet Φ (fun s => level G (β s)) K s₁) fun _ => id) :
    ∃ f, IsPotentialPath d (fun r => level G (β (s₁ + r * (s₀ - s₁)))) (fun _ => Φ)
      (vanishingSet Φ (fun s => level G (β s)) K s₁) f ∧
        f 1 '' vanishingSet Φ (fun s => level G (β s)) K s₁ = V := by
  have hΦ := hV.isKahlerPotential
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ht : MapsTo (fun r => s₁ + r * (s₀ - s₁)) (Icc 0 1) (Ico s₀ 1) := fun r hr =>
    ⟨by nlinarith [hr.2, hs₁.1], by nlinarith [hr.1, hs₁.1, hs₁.2]⟩
  choose! u hu₁ hu using hV.exists_isTransportLine s₁ hs₁
  obtain ⟨f, hf, hfu⟩ := exists_isPotentialPath_transport hG
    (β := fun r => β (s₁ + r * (s₀ - s₁))) (hβ.comp (by fun_prop)) (fun r hr => hβO _ (ht hr)) hc
    (by simpa using hd) hΦ (u := fun y r => u y (s₁ + r * (s₀ - s₁))) (fun y hy =>
      IsTransportLine.comp_affine (contDiff_infty.1 hΦ.contDiff 2) (hu y hy) ht)
    fun y hy => by simp [hu₁ y hy]
  refine ⟨f, hf, ?_⟩
  rw [hV.eq_vanishingSet]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨v, hv₁, hv, k, hk, hlim⟩ := id hy
    rw [hfu y hy 1 h1]
    refine ⟨u y, by simp, hu y hy, k, hk, hlim.congr' ?_⟩
    filter_upwards [Ico_mem_nhdsLT hs₁.2] with s hs
    have hI : Icc s₁ s ⊆ Ico s₁ 1 := fun t ht => ⟨ht.1, ht.2.trans_lt hs.2⟩
    exact IsTransportLine.eqOn hG hΦ hc hβ (fun t ht => hβO t ⟨hs₁.1.trans ht.1, (hI ht).2⟩)
      (IsTransportLine.mono hv hI) (IsTransportLine.mono (hu y hy)
        (hI.trans (Ico_subset_Ico_left hs₁.1))) (left_mem_Icc.2 hs.1) (hv₁.trans (hu₁ y hy).symm)
      (right_mem_Icc.2 hs.1)
  · rintro _ ⟨w, rfl, hw, k, hk, hlim⟩
    have hy : w s₁ ∈ vanishingSet Φ (fun s => level G (β s)) K s₁ :=
      ⟨w, rfl, IsTransportLine.mono hw (Ico_subset_Ico_left hs₁.1), k, hk, hlim⟩
    refine ⟨w s₁, hy, ?_⟩
    rw [hfu _ hy 1 h1]
    have hI : Icc s₀ s₁ ⊆ Ico s₀ 1 := fun t ht => ⟨ht.1, ht.2.trans_lt hs₁.2⟩
    have h2 := IsTransportLine.eqOn hG hΦ hc hβ (fun t ht => hβO t (hI ht))
      (IsTransportLine.mono (hu _ hy) hI) (IsTransportLine.mono hw hI) (right_mem_Icc.2 hs₁.1)
      (hu₁ _ hy) (left_mem_Icc.2 hs₁.1)
    simpa using h2

end Tame

variable {n : ℕ} {δ : Fin (n + 1) → ℝ → ℂ} {Φ : ℝ → Slice (n + 1) → ℝ} {K : Set (Slice (n + 1))}
  {f : ℝ → Slice (n + 1) → Slice (n + 1)}

/-- **The vanishing cycles of a path of exact submanifolds**, for a path of potentials, form a path
at each late time, and the last of them is joined to the vanishing cycle at an earlier time. -/
theorem exists_isPotentialPath_collision (hδ : IsCrossinglessMatching δ)
    (hΦ : ContDiff ℝ ∞ (uncurry Φ)) (hpos : ∀ r ∈ Icc (0 : ℝ) 1, IsKahlerPotential (Φ r))
    (hc : ∀ a, IsCompact {y | Φ 1 y ≤ a})
    (hf : IsPotentialPath (2 * n) (fun _ => lociPath δ 1) Φ K f) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    {V : Set (Slice (n + 1))} (hV : IsRelativeVanishingCycle (Φ 1)
      (fun s => fibre (n + 1) (collision δ s)) (f 1 '' K) s₀ V) :
    ∃ e ∈ Ico s₀ 1, ∀ s₁ ∈ Ico e 1,
      (∃ g, IsPotentialPath (2 * (n + 1)) (fun _ => fibre (n + 1) (collision δ s₁)) Φ
        (vanishingSet (Φ 0) (fun s => fibre (n + 1) (collision δ s)) K s₁) g ∧
        g 1 '' vanishingSet (Φ 0) (fun s => fibre (n + 1) (collision δ s)) K s₁ =
          vanishingSet (Φ 1) (fun s => fibre (n + 1) (collision δ s)) (f 1 '' K) s₁) ∧
      ∃ g, IsPotentialPath (2 * (n + 1))
        (fun r => fibre (n + 1) (collision δ (s₁ + r * (s₀ - s₁)))) (fun _ => Φ 1)
        (vanishingSet (Φ 1) (fun s => fibre (n + 1) (collision δ s)) (f 1 '' K) s₁) g ∧
        g 1 '' vanishingSet (Φ 1) (fun s => fibre (n + 1) (collision δ s)) (f 1 '' K) s₁ = V := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨ε, hε⟩ := exists_isMatchingFamily hδ
  obtain ⟨e, he, hcyc⟩ := hε.isCollisionFamily.exists_isPotentialPath hΦ hf fun r hr y _ v hv => by
    rw [← kahlerForm_self_smul_I (contDiff_infty.1 (hpos r hr).contDiff 2)]
    exact (hpos r hr).pos _ v hv
  refine ⟨max s₀ e, ⟨le_max_left _ _, max_lt hV.lt_one he.2⟩, fun s₁ hs₁ => ?_⟩
  obtain ⟨⟨g, hg, hg'⟩, -⟩ := hcyc s₁ ⟨(le_max_right _ _).trans hs₁.1, hs₁.2⟩
  refine ⟨⟨g, hg, hg' 1 h1⟩, ?_⟩
  have hn := Nat.le_add_left 1 n
  have hT := isTameFamily_fibreEquation hn
  have hβ : ContDiff ℝ ∞ (collision δ) := hε.contDiff_collision.comp (contDiff_prodMk_right 0)
  have hl : ∀ μ, level (FurtherProofs.SeidelSmith.fibreEquation (n + 1)) μ = fibre (n + 1) μ :=
    level_fibreEquation hn
  have hd := hg.member h1
  rw [hg' 1 h1] at hd
  simp only [← hl] at hV hd ⊢
  exact hV.exists_isPotentialPath hT hβ hc
    (fun s hs => injective_collision hδ ⟨hs₀.trans hs.1, hs.2⟩)
    ⟨(le_max_left _ _).trans hs₁.1, hs₁.2⟩ hd

end KahlerPotential

namespace FurtherTheory.SymplecticKhovanov

/-- **The flat vanishing cycles at two times** of a collision are joined by exact submanifolds. -/
theorem exists_isExactPath_collision {n : ℕ} {δ : Fin (n + 1) → ℝ → ℂ}
    (hδ : IsCrossinglessMatching δ) {K : Set (Slice (n + 1))}
    (hK : IsExactPath (2 * n) (fun _ => lociPath δ 1) K fun _ => id) {a b : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) :
    ∃ g, IsExactPath (2 * (n + 1)) (fun r => fibre (n + 1) (collision δ (a + r * (b - a))))
      (vanishingSet (fun s => fibre (n + 1) (collision δ s)) K a) g ∧
      g 1 '' vanishingSet (fun s => fibre (n + 1) (collision δ s)) K a =
        vanishingSet (fun s => fibre (n + 1) (collision δ s)) K b := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨ε, hε⟩ := exists_isMatchingFamily hδ
  obtain ⟨g, hg, hg'⟩ := hε.isCollisionFamily.exists_isExactPath hK
  have hn := Nat.le_add_left 1 n
  have hT := isTameFamily_fibreEquation hn
  have hβ : ContDiff ℝ ∞ (collision δ) := hε.contDiff_collision.comp (contDiff_prodMk_right 0)
  have hl : ∀ μ, level (FurtherProofs.SeidelSmith.fibreEquation (n + 1)) μ = fibre (n + 1) μ :=
    level_fibreEquation hn
  have hO : ∀ s ∈ Ico (0 : ℝ) 1, Injective (collision δ s) := fun s hs => injective_collision hδ hs
  have hJ : ∀ s ∈ Icc 0 (max a b), s ∈ Ico (0 : ℝ) 1 := fun s hs =>
    ⟨hs.1, hs.2.trans_lt (max_lt ha.2 hb.2)⟩
  obtain ⟨φ, hφ⟩ := hT.exists_isEvolution (isCompact_Icc.image hβ.continuous)
    (image_subset_iff.2 fun s hs => hO s (hJ s hs)) (b := fun p : ℝ × ℝ => collision δ p.2)
    (hβ.comp contDiff_snd) (σ := fun _ => 0) contDiff_const (S := univ) ordConnected_Icc
    fun _ _ s hs => mem_image_of_mem (collision δ) hs
  have hV : ∀ (q : ℝ), ∀ s ∈ Icc 0 (max a b),
      φ q 0 s '' vanishingSet (fun s => fibre (n + 1) (collision δ s)) K 0 =
        vanishingSet (fun s => fibre (n + 1) (collision δ s)) K s := fun q s hs => by
    have h1 := hφ.image_vanishingSet hT (q := q) trivial rfl hβ hs.1 (hJ s hs).2
      (Icc_subset_Icc_right hs.2) hO K
    simpa only [hl] using h1
  have h0 : (0 : ℝ) ∈ Icc 0 (max a b) := ⟨le_rfl, ha.1.trans (le_max_left a b)⟩
  have ht : ∀ r ∈ Icc (0 : ℝ) 1, a + r * (b - a) ∈ Icc 0 (max a b) := fun r hr =>
    ⟨by nlinarith [hr.1, hr.2, ha.1, hb.1], by
      nlinarith [hr.1, hr.2, le_max_left a b, le_max_right a b]⟩
  have h1 := (hg.start.congr fun _ _ => (hl (collision δ 0)).symm).evolution
    (b := fun p => collision δ p.2) (p := fun _ => 0) (q := fun r => a + r * (b - a)) hT
    contDiff_const (subset_univ _) ordConnected_Icc hφ contDiff_const (by fun_prop)
    (fun _ _ => h0) ht fun _ _ => hO 0 (hJ 0 h0)
  have ha' : a + 0 * (b - a) = a := by ring
  simp only [ha', id] at h1
  rw [hV 0 a ⟨ha.1, le_max_left a b⟩] at h1
  refine ⟨_, h1.congr fun r _ => hl _, ?_⟩
  rw [← hV 0 a ⟨ha.1, le_max_left a b⟩, ← hV 1 b ⟨hb.1, le_max_right a b⟩, image_image]
  simp only [hφ.comp, hφ.self, one_mul, add_sub_cancel]

end FurtherTheory.SymplecticKhovanov

end
