/-
Limits of solutions that follow a holomorphic disc.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.FloerAnalysis.SheetCurves.NearbyMultiplicity
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarLift
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.InnerPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearbyLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearbyPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OuterZeros

/-!
# Limits near a disc

Let solutions follow a holomorphic disc. We move them in time and choose a subsequence whose zeros
converge. The pages of the limit are holomorphic maps to the symmetric product near the moved disc.
Outside the plug and near the short orbit there are no other zeros, except for the orbit itself.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_exists_pages`: the pages of a limit.
* `SeibergWitten.HeegaardPlug.exists_forall_exists_limit`: limits of moved solutions.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace Topology Uniformity
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] {g : ℕ} {a b : Fin g → Circle → S}

/-- The moved maps of a disc tend to its ends. -/
theorem tendsto_stripForm_add {x : Fin 2 → SymmetricProductSpace S g}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) (x 0) (x 1) u)
    {s : ℕ → ℝ} {i : Fin 2} (hs : Tendsto s atTop (![atBot, atTop] i)) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    Tendsto (fun n => stripForm u (r, t + s n)) atTop (𝓝 (x i)) := by
  fin_cases i
  · exact (GLUB.tendsto_stripForm_atBot hu).comp (tendsto_inf.2 ⟨tendsto_comap_iff.2
      (tendsto_atBot_add_const_left atTop t hs), tendsto_principal.2 (.of_forall fun n =>
        ⟨hr, trivial⟩)⟩)
  · exact (GLUB.tendsto_stripForm_atTop hu).comp (tendsto_inf.2 ⟨tendsto_comap_iff.2
      (tendsto_atTop_add_const_left atTop t hs), tendsto_principal.2 (.of_forall fun n =>
        ⟨hr, trivial⟩)⟩)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [ChartedSpace ℂ S] {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

section

variable {P : PathSequence o} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}

/-- Subsequences have the same limit. -/
theorem HasFieldLimit.comp [IsManifold 𝓘(ℂ) ω S] {ε : ℝ} {N : ℂ → S → ℕ∞}
    {B E : ℂ → ℂ → ℕ∞} (h : HasFieldLimit P F ε N B E) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    HasFieldLimit (P.comp hφ) F ε N B E where
  page q hq ht := PathSequence.TendstoAt.comp (hφ := strictMono_id) (h.page q hq ht) hφ hφ .rfl
  back q hq := PathSequence.TendstoAt.comp (hφ := strictMono_id) (h.back q hq) hφ hφ .rfl
  short q hq := PathSequence.TendstoAt.comp (hφ := strictMono_id) (h.short q hq) hφ hφ .rfl

/-- The labels of a moved sequence at early and late times. -/
theorem eventually_isNearLabel_shift {x : Fin 2 → SymmetricProductSpace S g} {k : Fin 2 → ℕ}
    {ε R : ℝ} (h : ∀ᶠ n in atTop, ∀ t, (t < -R → IsNearLabel P F ε (x 0) (k 0) n t) ∧
      (R < t → IsNearLabel P F ε (x 1) (k 1) n t)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {s : ℕ → ℝ}
    {i j : Fin 2} (hs : s = 0 ∧ i = 0 ∧ j = 1 ∨ Tendsto s atTop (![atBot, atTop] i) ∧ j = i)
    (t : ℝ) : ∀ᶠ n in atTop,
      (∀ t' ∈ Ioo t (-R), IsNearLabel ((P.comp hφ).shift s) F ε (x i) (k i) n t') ∧
        ∀ t' ∈ Ioo R t, IsNearLabel ((P.comp hφ).shift s) F ε (x j) (k j) n t' := by
  simp only [isNearLabel_shift_iff, isNearLabel_comp_iff]
  have h1 := hφ.tendsto_atTop.eventually h
  obtain ⟨rfl, rfl, rfl⟩ | ⟨hs, rfl⟩ := hs
  · filter_upwards [h1] with n hn
    exact ⟨fun t' ht => (hn _).1 (by simpa using ht.2), fun t' ht => (hn _).2 (by simpa using ht.1)⟩
  · fin_cases j
    · filter_upwards [h1, (hs : Tendsto s atTop atBot).eventually_lt_atBot (-|t| - |R|)]
        with n hn hs
      have h2 := neg_abs_le t
      have h3 := le_abs_self t
      have h4 := neg_abs_le R
      have h5 := le_abs_self R
      exact ⟨fun t' ht => (hn _).1 (by linarith [ht.2, abs_nonneg t]),
        fun t' ht => (hn _).1 (by linarith [ht.2])⟩
    · filter_upwards [h1, (hs : Tendsto s atTop atTop).eventually_gt_atTop (|t| + |R|)] with n hn hs
      have h2 := neg_abs_le t
      have h3 := le_abs_self t
      have h4 := neg_abs_le R
      have h5 := le_abs_self R
      exact ⟨fun t' ht => (hn _).2 (by linarith [ht.1]),
        fun t' ht => (hn _).2 (by linarith [ht.1, abs_nonneg t])⟩

end

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [CompactSpace S] [ConnectedSpace S]

open Classical in
/-- **The pages of the limits**, also of moved sequences, are near the disc, and near the short
orbit and outside the plug there are no other zeros. -/
theorem exists_forall_exists_pages (hD : IsPlugDiagram a b c T)
    {x : Fin 2 → SymmetricProductSpace S g}
    (hx : ∀ i, x i ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) (x 0) (x 1) u)
    {O : Set (SymmetricProductSpace S g × SymmetricProductSpace S g)}
    (hO : O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g))) :
    ∃ O₁ ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)), ∃ r ∈ Ioc (0 : ℝ) 1, ∃ s₁ > 0,
      ∀ (thin : Set (S × ℝ)) (F : PlugField o ι a b c thin T L) (P : PathSequence o) (ε s₀ : ℝ)
        (W : Fin g ⊕ Fin g → Set S) (Z : Set M), P.StaysNear F u ε r s₀ O₁ W Z → s₀ ∈ Ioo 0 s₁ →
        ε ∈ Ioo 0 s₀ → (∀ j, Disjoint (W j) (c.symm '' closedBall 0 1)) →
      ∀ (ε₁ R : ℝ) (k : Fin 2 → ℕ), F.IsFine ε₁ → (∀ i, k i < T) →
        HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
          (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) ((k 1 : ℤ) - k 0) →
        (∀ᶠ n in atTop, ∀ t, (t < -R → IsNearLabel P F ε₁ (x 0) (k 0) n t) ∧
          (R < t → IsNearLabel P F ε₁ (x 1) (k 1) n t)) →
      ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ) (A : Set M) (D : ℝ) (N : ℂ → S → ℕ∞)
        (B E : ℂ → ℂ → ℕ∞), IsFieldSequence F A ε D ((P.comp hφ).shift s) →
        HasFieldLimit ((P.comp hφ).shift s) F ε N B E →
      ∀ (i j : Fin 2) (u' : ℂ → SymmetricProductSpace S g),
        (s = 0 ∧ i = 0 ∧ j = 1 ∧ (u' = fun ζ => stripForm u (ζ.re, ζ.im)) ∨
          Tendsto s atTop (![atBot, atTop] i) ∧ j = i ∧ u' = fun _ => x i) →
      ∃ U : ℂ → SymmetricProductSpace S g, (∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
        (ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ ∧
          ∀ p ≠ c.symm 0, N ζ p = (points (U ζ)).count p) ∧
        (ζ.re ∈ Icc s₀ (1 - s₀) → (U ζ, u' ζ) ∈ O) ∧
        (ζ.re < s₀ → U ζ ∈ SymmetricProductSpace.mk '' univ.pi fun j => W (.inr j)) ∧
        (1 - s₀ < ζ.re → U ζ ∈ SymmetricProductSpace.mk '' univ.pi fun j => W (.inl j))) ∧
      ∀ p : ℝ × M, p.2 ∈ F.short.image (F.short.radius / 2) ∪
          F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)} →
        (∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ∀ q ∈ points (U ζ), q ≠ c.symm 0 → F.pageMap (ζ, q) ≠ p) →
        (k i ≠ 0 → ∀ t, F.short (t, 0) ≠ p.2) →
        ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∉ ((P.comp hφ).shift s).smallSet q.1 := by
  set z := c.symm 0
  have hz0 : z ∈ c.symm '' closedBall 0 1 := ⟨0, by simp, rfl⟩
  have hz2 : z ∈ c.symm '' closedBall 0 2 := ⟨0, by simp, rfl⟩
  have hza (j) : z ∉ range (a j) := fun h => (hD.disjoint_lower j).notMem_of_mem_left h hz2
  have hzb (j) : z ∉ range (b j) := fun h => (hD.disjoint_upper j).notMem_of_mem_left h hz2
  -- near the ends there are no points over the basepoint
  have hW : IsOpen {w : SymmetricProductSpace S g | z ∉ points w} := by
    convert isOpen_setOf_forall_mem (d := g) (isOpen_compl_singleton (x := z)) using 3 with w
    exact ⟨fun h p hp hpz => h (hpz ▸ hp), fun h hz => h z hz rfl⟩
  have hO₂ : {p : SymmetricProductSpace S g × SymmetricProductSpace S g | ∀ i, p.2 = x i →
      z ∉ points p.1} ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)) := by
    refine mem_nhdsSet_iff_forall.2 ?_
    rintro ⟨w, w'⟩ hw'
    obtain rfl : w = w' := hw'
    refine eventually_all.2 fun i => ?_
    by_cases hw : w = x i
    · refine (continuous_fst.continuousAt.eventually_mem (hW.mem_nhds ?_)).mono fun p hp _ => hp
      exact hw ▸ Stab.notMem_points_of_mem_torus hza (hx i).1
    · exact (continuous_snd.continuousAt.eventually_ne hw).mono fun p hp h => (hp h).elim
  obtain ⟨O₃, hO₃, s₃, hs₃, h₃⟩ : ∃ O₃ ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)), ∃ s₁ > 0,
      ∀ s₀ ∈ Ioo 0 s₁, ∀ ε ∈ Ioo 0 s₀, ∀ U : ℂ → SymmetricProductSpace S g,
      (∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ) →
      (∀ ζ : ℂ, ζ.re ∈ Icc s₀ (1 - s₀) → (U ζ, stripForm u (ζ.re, ζ.im)) ∈ O₃) →
      (∀ ζ : ℂ, ζ.re ∈ Ioo ε s₀ ∪ Ioo (1 - s₀) (1 - ε) → z ∉ points (U ζ)) → ∀ n : ℤ,
      HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j)) z
        (Quot.mk _ ⟨u, hu⟩) n → ∃ m : ℂ → ℕ, (∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
          MeetsPlaneAt (fun ζ p => ((points (U ζ)).count p : ℕ∞)) (ζ, z) (m ζ)) ∧
        ∑ᶠ ζ ∈ {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)}, m ζ = n := by
    by_cases h : ∃ n, HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
      (fun j => range (b j)) z (Quot.mk _ ⟨u, hu⟩) n
    · obtain ⟨n, hn⟩ := h
      obtain ⟨O₃, hO₃, s₃, hs₃, h₃⟩ := exists_forall_finsum_eq hza hzb hu hn
      refine ⟨O₃, hO₃, s₃, hs₃, fun s₀ hs₀ ε hε U h1 h2 h3 n' hn' => ?_⟩
      rw [DiagramClasses.hasClassMultiplicity_unique hza hzb hn' hn]
      exact h₃ s₀ hs₀ ε hε U h1 h2 h3
    · exact ⟨univ, univ_mem, 1, one_pos, fun _ _ _ _ _ _ _ _ n hn => (h ⟨n, hn⟩).elim⟩
  obtain ⟨O₁, hO₁, r, hr, h₁⟩ := exists_forall_exists_near (o := o) (ι := ι) (L := L) hD
    (inter_mem (inter_mem hO hO₂) hO₃)
  refine ⟨O₁, hO₁, r, hr, min s₃ (1 / 8), by positivity, ?_⟩
  intro thin F P ε s₀ W Z hP hs₀ hε hW' ε₁ R k hF hk hkc hl φ hφ s A D N B E h hL i j u' hs
  have hs₀3 : s₀ < s₃ := hs₀.2.trans_le (min_le_left _ _)
  have hs₀8 : s₀ < 1 / 8 := hs₀.2.trans_le (min_le_right _ _)
  have hlab := eventually_isNearLabel_shift hl hφ (s := s) (i := i) (j := j)
    (hs.imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) fun h => ⟨h.1, h.2.1⟩)
  obtain ⟨U, hU⟩ := h₁ thin F P u ε s₀ W Z hP ⟨hε.1, hε.2.trans hs₀8⟩ hW' φ hφ s A D N B E h hL ε₁
    (x j) (k j) R hF (hx j) (hk j) (fun t => (hlab t).mono fun n hn => hn.2) u' (fun ζ hζ => by
      obtain ⟨rfl, -, -, rfl⟩ | ⟨hs, -, rfl⟩ := hs
      · simp
      · exact tendsto_stripForm_add hu hs ⟨hε.1.le.trans hζ.1.le, by linarith [hζ.2, hε.1]⟩ _)
  refine ⟨U, fun ζ hζ => ⟨(hU ζ hζ).1, fun h => ((hU ζ hζ).2.1 h).1.1, (hU ζ hζ).2.2⟩, ?_⟩
  have hUW (ζ : ℂ) (hζ : ζ.re ∈ Ioo ε s₀ ∪ Ioo (1 - s₀) (1 - ε)) (p) (hp : p ∈ points (U ζ)) :
      p ∉ c.symm '' closedBall 0 1 := by
    have h1 {V : Fin g → Set S} (hV : ∀ j, Disjoint (V j) (c.symm '' closedBall 0 1))
        (h : U ζ ∈ SymmetricProductSpace.mk '' univ.pi V) : p ∉ c.symm '' closedBall 0 1 := by
      obtain ⟨p', hp', h2⟩ := h
      obtain ⟨l, rfl⟩ := mem_points_mk.1 (h2 ▸ hp)
      exact (hV l).notMem_of_mem_left (hp' l trivial)
    obtain hζ | hζ := hζ
    · exact h1 (fun j => hW' _) ((hU ζ ⟨hζ.1, by linarith [hζ.2, hε.2]⟩).2.2.1 hζ.2)
    · exact h1 (fun j => hW' _) ((hU ζ ⟨by linarith [hζ.1, hε.2], hζ.2⟩).2.2.2 hζ.1)
  obtain ⟨m, hm, hmk⟩ : ∃ m : ℂ → ℕ, (∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
      MeetsPlaneAt (fun ζ p => ((points (U ζ)).count p : ℕ∞)) (ζ, z) (m ζ)) ∧
        k j ≤ k i + ∑ᶠ ζ ∈ {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)}, m ζ := by
    obtain ⟨rfl, rfl, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩ := hs
    · obtain ⟨m, hm, hmn⟩ := h₃ s₀ ⟨hs₀.1, hs₀3⟩ ε hε U (fun ζ hζ => (hU ζ hζ).1.1)
        (fun ζ hζ => ((hU ζ ⟨by linarith [hζ.1, hε.2], by linarith [hζ.2, hε.2]⟩).2.1 hζ).2)
        (fun ζ hζ hz => hUW ζ hζ z hz hz0) _ hkc
      exact ⟨m, hm, by omega⟩
    · refine ⟨0, fun ζ hζ => meetsPlaneAt_count_zero (hU ζ hζ).1.1 fun hz => ?_, by simp⟩
      by_cases h1 : ζ.re ∈ Icc s₀ (1 - s₀)
      · exact ((hU ζ hζ).2.1 h1).1.2 j rfl hz
      · refine hUW ζ ?_ z hz hz0
        rw [mem_Icc, not_and_or, not_le, not_le] at h1
        exact h1.imp (fun h => ⟨hζ.1, h⟩) fun h => ⟨h, hζ.2⟩
  intro p hp hpU hp0
  exact hL.eventually_notMem_smallSet hD h (fun ζ hζ => (hU ζ hζ).1) hε hs₀8 hUW (x := ![x i, x j])
    (fun l => by fin_cases l; exacts [hx i, hx j]) (k := ![k i, k j]) (hk j) hF hlab hm hmk hp hpU
      hp0

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

open Classical in
/-- **Limits of lines that follow a disc.** -/
theorem exists_forall_exists_limit {J : Type*} {q : J → SymmetricProductSpace S g}
    (hD : IsPlugDiagram a b c T) (hF : IsThinning F) {w δ₀ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} (hA : IsAligning F w A P ν ε δ δ₀)
    {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) {x y : J}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) (q x) (q y) u)
    (hu' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u) (C : PageFunction c → ℝ) :
    ∃ ε₁ > 0, ∀ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)), ∀ ε' ∈ Ioc 0 δ₀, ∃ s₁ > 0,
    ∀ s₀ ∈ Ioo 0 s₁, ∀ Z : Set M, IsCompact Z → Z ⊆ (F 0).page.target →
      Disjoint Z (closure {x | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t, ∃ p ∈ points (stripForm u (s, t)),
        p ≠ c.symm 0 ∧ (F 0).page (p, 2 - s) = x}) →
    ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D : ℝ, (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
      ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ), ∀ᶠ n in atTop, ∀ (k : Fin 2 → ℕ)
        (E : Fin 2 → ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ)
        (Q : Fin 2 → PathSequence o),
        HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
          (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) ((k 1 : ℤ) - k 0) →
        (∀ l, (F n).FollowDisc (A n) d ε₀ c₀ D (E l) q C V u (x, k 0) (y, k 1) (Q l)) →
      ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ) (i : Fin 2)
        (u' : ℂ → SymmetricProductSpace S g),
        (s = 0 ∧ i = 0 ∧ (u' = fun ζ => stripForm u (ζ.re, ζ.im)) ∨
          Tendsto s atTop (![atBot, atTop] i) ∧ u' = fun _ => q (![x, y] i)) →
      ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ), ∀ l, let R := ((Q l).comp (hφ.comp hψ)).shift (s ∘ ψ)
        IsFieldSequence (F n) ((F n).inner (ε n))ᶜ (ε n) D R ∧
        ∃ (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞) (U : ℂ → SymmetricProductSpace S g),
          HasFieldLimit R (F n) (ε n) N B E ∧
        (∀ ζ : ℂ, ζ.re ∈ Ioo (ε n) (1 - ε n) →
          (ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ ∧
            ∀ p ≠ c.symm 0, N ζ p = (points (U ζ)).count p) ∧
          (ζ.re ∈ Icc s₀ (1 - s₀) → (U ζ, u' ζ) ∈ O) ∧
          (ζ.re < s₀ → U ζ ∈
            SymmetricProductSpace.mk '' univ.pi fun j => P (.inr j) '' {z | |z.im| < ε'}) ∧
          (1 - s₀ < ζ.re → U ζ ∈
            SymmetricProductSpace.mk '' univ.pi fun j => P (.inl j) '' {z | |z.im| < ε'})) ∧
        (∀ x ∈ Z, ∀ t, ∀ᶠ q in atTop ×ˢ 𝓝 (t, x), q.2 ∉ R.smallSet q.1) ∧
        ∀ p : ℝ × M, p.2 ∈ (F n).short.image ((F n).short.radius / 2) ∪
            (F n).back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)} →
          (∀ ζ : ℂ, ζ.re ∈ Ioo (ε n) (1 - ε n) → ∀ q ∈ points (U ζ), q ≠ c.symm 0 →
            (F n).pageMap (ζ, q) ≠ p) → (k i ≠ 0 → ∀ t, (F n).short (t, 0) ≠ p.2) →
          ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∉ R.smallSet q.1 := by
  have hprod : ∀ᶠ n in atTop, 0 < ε n ∧
      ∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + ε n) (2 - ε n) → (F 0).page q ∉ A n :=
    hA.eventually_isProductAt.mono fun n h => ⟨hA.pos_left n, fun q hq ht => (h q hq ht).1⟩
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_followDisc hD hF hA.toIsShrinking hd hd1 hqT hu hu' C hprod
  refine ⟨ε₁, hε₁, fun O hO ε' hε' => ?_⟩
  let x' (i : Fin 2) : SymmetricProductSpace S g := q (![x, y] i)
  obtain ⟨O₁, hO₁, r, hr, s₁, hs₁, h2⟩ := exists_forall_exists_pages (o := o) (ι := ι) (L := L)
    (x := x') hD (fun i => hqT _) hu hO
  have hP (j) := (hA.isCollar j).mono hε'.2
  let W (j : Fin g ⊕ Fin g) : Set S := P j '' {z | |z.im| < ε'}
  obtain ⟨s₂, hs₂, h1⟩ := h1 r hr O₁ (fun w => mem_nhdsSet_iff_forall.1 hO₁ (w, w) rfl) W
    fun j => ⟨(hP j).isOpen_image, (hP j).subset.trans (image_mono fun z (hz : z.im = 0) => by
      simpa [hz] using hε'.1)⟩
  refine ⟨min s₁ s₂, lt_min hs₁ hs₂, fun s₀ hs₀ Z hZ hZF hZu ε₀ hε₀ hfine c₀ D hc₀ => ?_⟩
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨Z', hZ', hZZ', hZ'F⟩ := exists_compact_between hZ
    ((F 0).page.open_target.inter isClosed_closure.isOpen_compl)
    (subset_inter hZF hZu.subset_compl_right)
  obtain ⟨V, hV, R, h1⟩ := h1 s₀ ⟨hs₀.1, hs₀.2.trans_le (min_le_right _ _)⟩ Z' hZ'
    (hZ'F.trans (inter_subset_left.trans subset_union_left))
    (disjoint_left.2 fun x hx => (hZ'F hx).2) ε₀ hε₀ hfine c₀ D hc₀
  refine ⟨V, hV, ?_⟩
  filter_upwards [h1, hA.tendsto.eventually_lt_const (lt_min hs₀.1 (by norm_num : (0 : ℝ) < 3 / 8)),
    hA.toIsShrinking.eventually_disjoint_inner hF hD hshort (hprod.mono fun n h => h.2),
    hA.eventually_isProductAt] with n h1 hεn hdis hprod k E Q hk hQ φ hφ s i u' hs
  rw [lt_min_iff] at hεn
  have hfine' := (hF.isFine_iff n).2 hfine
  have h1 (l) := h1 k (E l) (Q l) hk (hQ l)
  have hkT := (h1 0).1
  have hlab (l) : ∀ᶠ i in atTop, ∀ t, (t < -R → IsNearLabel (Q l) (F n) ε₀ (x' 0) (k 0) i t) ∧
      (R < t → IsNearLabel (Q l) (F n) ε₀ (x' 1) (k 1) i t) :=
    (h1 l).2.2.mono fun i hi t => ⟨fun h => (hF.isNearLabel_iff n).2 ((hi t).1 h),
      fun h => (hF.isNearLabel_iff n).2 ((hi t).2 h)⟩
  have h3 (l) := (hQ l).exists_forall_isFieldSequence (ε := ε n) (hA.isClosed n)
    ((hA.handles_subset n).trans interior_subset) hdis (fun q hq ht => by
      rw [hF.page_eq] at hq ⊢
      rw [hF.height_eq]
      exact (hprod q hq ht).2) hD hεn.2 hfine' (hqT _) (hqT _) (hlab l)
  choose N hN using h3
  -- a subsequence for both lines
  let ψ₀ (i : ℕ) : ℕ := i + (N 0 + N 1)
  have hψ₀ : StrictMono ψ₀ := fun i j h => Nat.add_lt_add_right h _
  have hN' (l) (χ : ℕ → ℕ) (hχ : StrictMono χ) := hN l (φ ∘ ψ₀ ∘ χ) (hφ.comp (hψ₀.comp hχ))
    (s ∘ ψ₀ ∘ χ) fun i => by
      have h4 : ψ₀ (χ i) ≤ φ (ψ₀ (χ i)) := hφ.le_apply
      have h5 : N l ≤ N 0 + N 1 := by
        fin_cases l
        exacts [Nat.le_add_right _ _, Nat.le_add_left _ _]
      exact h5.trans ((Nat.le_add_left _ _).trans h4)
  obtain ⟨χ₀, hχ₀, N₀, B₀, E₀, hL₀⟩ := (hN' 0 id strictMono_id).exists_hasFieldLimit (hA.pos_left n)
  obtain ⟨χ₁, hχ₁, N₁, B₁, E₁, hL₁⟩ := (hN' 1 χ₀ hχ₀).exists_hasFieldLimit (hA.pos_left n)
  have hψ := hψ₀.comp (hχ₀.comp hχ₁)
  refine ⟨ψ₀ ∘ χ₀ ∘ χ₁, hψ, fun l => ⟨hN' l _ (hχ₀.comp hχ₁), ?_⟩⟩
  obtain ⟨N', B, E', hL⟩ : ∃ N B E, HasFieldLimit
      (((Q l).comp (hφ.comp hψ)).shift (s ∘ ψ₀ ∘ χ₀ ∘ χ₁)) (F n) (ε n) N B E := by
    fin_cases l
    exacts [⟨N₀, B₀, E₀, hL₀.comp hχ₁⟩, ⟨N₁, B₁, E₁, hL₁⟩]
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, s ∘ ψ₀ ∘ χ₀ ∘ χ₁ = 0 ∧ i = 0 ∧ j = 1 ∧
      (u' = fun ζ => stripForm u (ζ.re, ζ.im)) ∨
        Tendsto (s ∘ ψ₀ ∘ χ₀ ∘ χ₁) atTop (![atBot, atTop] i) ∧ j = i ∧ u' = fun _ => x' i := by
    obtain ⟨rfl, rfl, rfl⟩ | ⟨hs, rfl⟩ := hs
    exacts [⟨1, .inl ⟨rfl, rfl, rfl, rfl⟩⟩, ⟨i, .inr ⟨hs.comp hψ.tendsto_atTop, rfl, rfl⟩⟩]
  obtain ⟨U, hU, hU'⟩ := h2 (thin n) (F n) (Q l) (ε n) s₀ W Z' (h1 l).2.1
    ⟨hs₀.1, hs₀.2.trans_le (min_le_left _ _)⟩ ⟨hA.pos_left n, hεn.1⟩ (fun j => disjoint_left.2 <| by
      rintro _ ⟨z, hz, rfl⟩
      exact hA.notMem j z (hz.trans_le hε'.2)) ε₀ R k hfine' hkT hk (hlab l) _ _ _ _ _ _ _ _
    (hN' l _ (hχ₀.comp hχ₁)) hL i j u' hj
  refine ⟨N', B, E', U, hL, hU, fun x hx t => ?_, hU'⟩
  have h5 : ∀ᶠ p in 𝓝 (t, x), p.2 ∈ Z' :=
    continuous_snd.continuousAt.eventually_mem (mem_interior_iff_mem_nhds.1 (hZZ' hx))
  exact eventually_prod_iff.2 ⟨_, (hφ.comp hψ).tendsto_atTop.eventually
    (h1 l).2.1.eventually_notMem, _, h5, fun hn' _ hp => hn' _ _ hp⟩

end SeibergWitten.HeegaardPlug
