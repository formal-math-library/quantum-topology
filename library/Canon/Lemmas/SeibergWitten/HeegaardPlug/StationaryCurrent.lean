/-
The limits of stationary solutions on a manifold with a Heegaard plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryLines

/-!
# Limits of stationary solutions

Let `G` be a field that is equal to the field of a plug off the handles. We consider stationary
solutions of bounded energy for larger and larger multiples of `G`. A subsequence has limits: the
numbers of zeros near the points of the plug, and a current. The multiplicities of the current are
these numbers.

## Main definitions

* `SeibergWitten.HeegaardPlug.PathSequence.HasMultiplicities`: sequences with these limits.
* `SeibergWitten.HeegaardPlug.PathSequence.HasCurrent`: solutions on the whole manifold.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.hasMultiplicities`: the multiplicities of a limit.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.exists_hasCurrent`: subsequences with limits.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Set Topology
open SeibergWitten.LargeField (IsPath IsVacuumData)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- Over the open set `V` the constant paths `x n` solve the equations for larger and larger
multiples of the field `G`, and they have limits. The middle of the plug `F` lies in `V`. There
their zeros tend to `N` over the pages, to `B` outside the plug, and to `K` near the short orbit.
These numbers are the multiplicities of the current `Λ`. -/
structure PathSequence.HasMultiplicities (P : PathSequence o) (F : PlugField o ι a b c thin T L)
    (G : ExactField o) (V : Set M) (x : ℕ → MonopoleFloer.Field M) (N : ℂ → S → ℕ∞)
    (B K : ℂ → ℂ → ℕ∞) (Λ : (M → Fin 3 → ℝ) → ℝ) : Prop where
  middle_subset : F.middle ⊆ V
  isStationaryOn : P.IsStationaryOn G V x
  hasScreenLimit : P.HasScreenLimit F 0 N B K
  isCurrent : G.IsCurrent (fun i => F.lower i 0) (fun i => F.upper i 0) Λ
  exists_hasMultiplicity (z : M) (hz : z ∈ F.middle) : ∃ m : ℕ, G.HasMultiplicity Λ m z
  page_eq (q : S × ℝ) (hq : q ∈ F.page.source) (ht : q.2 ∈ Ioo (5 / 4) (7 / 4)) (m : ℕ)
    (hm : G.HasMultiplicity Λ m (F.page q)) (s : ℝ) : N (2 - q.2 + s * I) q.1 = m
  back_eq (q : ℂ × ℝ) (hq : q ∈ F.back.source) (ht : q.2 ∈ Ioo (5 / 2) (T + 1 / 2)) (m : ℕ)
    (hm : G.HasMultiplicity Λ m (F.back q)) (s : ℝ) : B (2 - q.2 + s * I) q.1 = m
  short_eq (q : ℂ × ℂ) (hq : ‖q.2‖ ≤ F.short.radius / 2) (m : ℕ)
    (hm : G.HasMultiplicity Λ m (F.tubeMap q).2) : K q.1 q.2 = m

/-- The stationary solutions `x n` for the field `G` have limits, and along the ultrafilter `U`
their energies tend to the current `Λ`. -/
structure PathSequence.HasCurrent (P : PathSequence o) (F : PlugField o ι a b c thin T L)
    (G : ExactField o) (W : M → Fin 3 → ℝ) (x : ℕ → MonopoleFloer.Field M) (N : ℂ → S → ℕ∞)
    (B K : ℂ → ℂ → ℕ∞) (U : Ultrafilter ℕ) (Λ : (M → Fin 3 → ℝ) → ℝ) : Prop
    extends P.HasMultiplicities F G univ x N B K Λ where
  isStationary : P.IsStationary G x
  tendsto_energy (η : M → Fin 3 → ℝ) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) : Tendsto (fun n =>
    VortexLine.energy G.isFrame (fun y => G.vector (P.direction y) y) η W (x n)) U (𝓝 (Λ η))

variable [T2Space M] [CompactSpace M] [CompactSpace S] {E μ : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {G : ExactField o} {W : M → Fin 3 → ℝ}
  {τ : M → Fin 3 → Fin 3 → ℝ}

omit [CompactSpace S] in
/-- **The multiplicities of the limit current** are the numbers of zeros. -/
theorem PlugField.IsVariant.hasMultiplicities (h : F.IsVariant A G E μ) {P : PathSequence o}
    {V : Set M} {x : ℕ → MonopoleFloer.Field M} (hP : P.IsStationaryOn G V x) (hV : F.middle ⊆ V)
    (hW : IsVacuumData G.isFrame (fun y => G.vector (P.direction y) y) G.field W τ)
    {N : ℂ → S → ℕ∞} {B K : ℂ → ℂ → ℕ∞} (hL : P.HasScreenLimit F 0 N B K)
    (hN : ∀ q : ℂ × S, (q.2, 2 - q.1.re) ∈ F.page.source → 2 - q.1.re ∈ Ioo (5 / 4) (7 / 4) →
      P.IsBoxAt F.pageMap q ∧ P.TendstoAt F.pageMap N q)
    (hB : ∀ q : ℂ × ℂ, (q.2, 2 - q.1.re) ∈ F.back.source → 2 - q.1.re ∈ Ioo (5 / 2) (T + 1 / 2) →
      P.IsBoxAt F.backMap q ∧ P.TendstoAt F.backMap B q) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) {Λ : (M → Fin 3 → ℝ) → ℝ}
    (hΛ : G.IsCurrent (fun i => F.lower i 0) (fun i => F.upper i 0) Λ)
    (hΛt : ∀ η, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η → tsupport η ⊆ V → Tendsto (fun n =>
      VortexLine.energy G.isFrame (fun y => G.vector (P.direction y) y) η W (x n)) U (𝓝 (Λ η))) :
    P.HasMultiplicities F G V x N B K Λ := by
  have h1 {z : M} (hz : z ∈ F.middle) : ∀ᶠ w in 𝓝 z, G.field w ⬝ᵥ G.field w = 1 :=
    (h.eventually_eq hz).mono fun w hw => hw.2.2.2
  -- the multiplicities at the points of the middle
  have hpage (q : S × ℝ) (hq : q ∈ F.page.source) (ht : q.2 ∈ Ioo (5 / 4) (7 / 4)) (s : ℝ) :
      ∃ m : ℕ, N (2 - q.2 + s * I) q.1 = m ∧ G.HasMultiplicity Λ m (F.page q) := by
    have h2 : (F.pageMap (2 - q.2 + s * I, q.1)).2 = F.page q := by
      simp [PlugField.pageMap, discMap]
    have h3 : 2 - (2 - q.2 + s * I : ℂ).re = q.2 := by simp
    obtain ⟨h4, h5⟩ := hN (2 - q.2 + s * I, q.1) (by rwa [h3]) (by rwa [h3])
    have h6 := h2.symm ▸ F.page_mem_middle hq ht
    exact h2 ▸ hP.exists_hasMultiplicity (hV h6) hW (h1 h6) h4 (fun ζ p t => by
      simp [PlugField.pageMap, discMap, raise, sub_add_eq_add_sub]) h5 hU hΛt
  have hbm (q : ℂ × ℝ) (ht : q.2 ∈ Ioo (5 / 2) (T + 1 / 2)) : F.back q ∈ F.middle :=
    .inl (.inr ⟨q, ⟨trivial, ht⟩, rfl⟩)
  have hback (q : ℂ × ℝ) (hq : q ∈ F.back.source) (ht : q.2 ∈ Ioo (5 / 2) (T + 1 / 2)) (s : ℝ) :
      ∃ m : ℕ, B (2 - q.2 + s * I) q.1 = m ∧ G.HasMultiplicity Λ m (F.back q) := by
    have h2 : (F.backMap (2 - q.2 + s * I, q.1)).2 = F.back q := by
      simp [PlugField.backMap, discMap]
    have h3 : 2 - (2 - q.2 + s * I : ℂ).re = q.2 := by simp
    obtain ⟨h4, h5⟩ := hB (2 - q.2 + s * I, q.1) (by rwa [h3]) (by rwa [h3])
    have h6 := h2.symm ▸ hbm q ht
    exact h2 ▸ hP.exists_hasMultiplicity (hV h6) hW (h1 h6) h4 (fun ζ p t => by
      simp [PlugField.backMap, discMap, raise, sub_add_eq_add_sub]) h5 hU hΛt
  have he (t : ℝ) (w : ℂ) : ‖exp (-(t * F.short.rotation 0) * I) * w‖ = ‖w‖ := by
    have h2 := norm_exp_ofReal_mul_I (-(t * F.short.rotation 0))
    push_cast at h2
    rw [norm_mul, h2, one_mul]
  have hsm (q : ℂ × ℂ) (hq : ‖q.2‖ ≤ F.short.radius / 2) : (F.tubeMap q).2 ∈ F.middle :=
    .inr ⟨_, (he _ q.2).trans_le hq, rfl⟩
  have hshort (q : ℂ × ℂ) (hq : ‖q.2‖ ≤ F.short.radius / 2) : ∃ m : ℕ, K q.1 q.2 = m ∧
      G.HasMultiplicity Λ m (F.tubeMap q).2 := by
    obtain ⟨-, h2, h3⟩ := hL.short q hq
    exact hP.exists_hasMultiplicity (hV (hsm q hq)) hW (h1 (hsm q hq)) h2
      (fun ζ p t => by simp [PlugField.tubeMap, raise]) h3 hU hΛt
  refine ⟨hV, hP, hL, hΛ, fun z hz => ?_, fun q hq ht m hm s => ?_, fun q hq ht m hm s => ?_,
    fun q hq m hm => ?_⟩
  · obtain (⟨q, ⟨hq, ht⟩, rfl⟩ | ⟨q, ⟨-, ht⟩, rfl⟩) | ⟨p, hp, rfl⟩ := hz
    · exact (hpage q hq ht 0).imp fun m h => h.2
    · exact (hback q (F.back_source ▸ ⟨⟨by linarith [ht.1], ht.2⟩, fun h2 =>
        absurd ht.1 h2.not_gt⟩) ht 0).imp fun m h => h.2
    · let w : ℂ := exp (-(p.1 * F.short.rotation 0) * I) * p.2
      have h2 : (F.tubeMap (I * (p.1 * I), w)).2 = F.short p := by
        have h3 : (I * (p.1 * I) : ℂ).re = -p.1 := by simp
        change F.short (_, exp (-(((I * (p.1 * I) : ℂ).re : ℂ) * F.short.rotation 0) * I) * w) = _
        rw [h3, neg_neg, ← mul_assoc, ← exp_add]
        simp
      exact h2 ▸ (hshort (I * (p.1 * I), w) ((he _ _).trans_le hp)).imp fun m h => h.2
  · obtain ⟨k, h2, h3⟩ := hpage q hq ht s
    rw [h2, h3.eq hm (h.field_ne_zero (F.page_mem_middle hq ht))]
  · obtain ⟨k, h2, h3⟩ := hback q hq ht s
    rw [h2, h3.eq hm (h.field_ne_zero (hbm q ht))]
  · obtain ⟨k, h2, h3⟩ := hshort q hq
    rw [h2, h3.eq hm (h.field_ne_zero (hsm q hq))]

/-- **Limits of stationary solutions** of bounded energy. -/
theorem PlugField.IsVariant.exists_hasCurrent (h : F.IsVariant A G E μ) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    (hW : IsVacuumData G.isFrame (fun x => G.vector (n x) x) G.field W τ)
    (hWi : Integrable W (frameVolume G.frame)) {r : ℕ → ℝ} (hr : ∀ i : ℕ, i + 1 ≤ r i)
    {x : ℕ → MonopoleFloer.Field M} (hx : ∀ i, IsPath G.isFrame (fun y => G.vector (n y) y) G.field
      0 (r i) fun _ => x i) {C : ℝ} (hC : ∀ i, VortexLine.energy G.isFrame
      (fun y => G.vector (n y) y) (fun y k => G.form y fun _ => G.frame k y) W (x i) ≤ C)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ (P : PathSequence o) (φ : ℕ → ℕ), StrictMono φ ∧ P.direction = n ∧
      ∃ N B K Λ, P.HasCurrent F G W (fun i => x (φ i)) N B K U Λ := by
  have hdir : SeibergWitten.direction G.isFrame (fun x => G.vector (n x) x) = n :=
    funext fun x => direction_sum_smul _ (by simpa only [dotProduct, ← sq] using hn1 x)
  choose σ hσ using fun i => LargeField.exists_isWindingForm (he := G.isFrame)
    (u := fun x => G.vector (n x) x) (v := G.field) (hdir.symm ▸ hn)
    (fun y => by rw [hdir, hn1]) G.contMDiff (hx i).smooth
  let P : PathSequence o :=
    { field := fun _ => G
      direction := n
      strength := r
      path := fun i _ => x i
      form := σ
      contMDiff_direction := hn
      direction_self := hn1
      tendsto_strength := tendsto_atTop_mono (fun i => (lt_add_one (i : ℝ)).le.trans (hr i))
        tendsto_natCast_atTop_atTop
      isWindingForm := hσ }
  obtain ⟨D, hD⟩ := h.hasMildZeros.exists_integral_le hn hn1 hWi C
  have hD (i : ℕ) := hD (r i) ((le_add_of_nonneg_left i.cast_nonneg).trans (hr i)) (x i) (hx i)
    (hC i)
  obtain ⟨φ, hφ, N, B, K, hL, hN, hB⟩ := h.exists_hasScreenLimit (P := P) (x := x)
    ⟨fun _ => rfl, fun _ => rfl, hx, D, hD⟩
  have hP : (P.comp hφ).IsStationary G fun i => x (φ i) :=
    ⟨fun _ => rfl, fun _ => rfl, fun i => hx (φ i), D, fun i => hD (φ i)⟩
  obtain ⟨Λ, hΛ, hΛt⟩ := hP.exists_isCurrent h.hasMildZeros h.isSimpleZero_lower
    h.isSimpleZero_upper h.injective_zero h.eq_of_field_eq_zero hW hWi hU
  exact ⟨P.comp hφ, φ, hφ, rfl, N, B, K, Λ, h.hasMultiplicities (hP.isStationaryOn isOpen_univ)
    (subset_univ _) hW hL hN hB hU hΛ fun η hη _ => hΛt η hη, hP, hΛt⟩

end SeibergWitten.HeegaardPlug
