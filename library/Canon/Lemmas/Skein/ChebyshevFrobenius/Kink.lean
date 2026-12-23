/-
Threading the Chebyshev polynomial along a framed link with a twisted band: the framing relation.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.AdaptedTubeExists
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadLink
import Canon.Lemmas.Skein.ChebyshevFrobenius.TwistFrame
import Canon.Lemmas.Skein.FramingTwist
import Canon.Lemmas.Skein.TwicePuncturedDisc.ChebyshevAssembly

/-!
# Threading the Chebyshev polynomial along a twisted band

At a root of unity `ξ` with `ξ⁴` a primitive `N`-th root of unity, threading the Chebyshev
polynomial `T_N` along the components of a framed link satisfies the framing relation at the
parameter `ε = ξ ^ N²`: a positive twist of the framing of one component
(`Skein.IsFramingTwist`) multiplies the threading by `-ε³`.

For `N = 1` this is the framing relation of the skein module.  For `N ≥ 2` the twisted band is
seen in a tube around the band, adapted to the ball of the twist
(`Skein.KCF.exists_isAdaptedTube_alongFirst`): there it is a band which turns once about the axis,
and the twist formula in a tube (`Skein.KCF.thread_chebyshev_twistLift`) gives the factor
`(-1)^N ξ^(N² + 2N) = -ε³`.

## Main results

* `Skein.KCF.thread_strip_twistedStrip_eq_smul`: a linear relation between the threadings along
  the turning band and the flat band of every tube holds between the threadings along a family
  of bands with a flat strip replaced by the twisted strip and along the family itself.
* `Skein.KCF.threadLink_chebyshev_of_isFramingTwist`: threading `T_N` satisfies the framing
  relation at `ε = ξ ^ N²`.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein.KCF

open StripSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **The twisted strip of a wide band.**  Let the band `b i₀` have a wide flat strip in the ball
`φ`.  If in every tube of every open subset threading `p` along the image of the turning band is
`μ` times threading `p` along the image of the flat band, then threading `p` along the bands with
the flat strip replaced by the twisted strip is `μ` times threading `p` along the bands `b`. -/
theorem thread_strip_twistedStrip_eq_smul (hE : Module.finrank ℝ E = 3)
    {o : Manifold.Orientation I M} {R : Type*} [CommRing R] (A : Rˣ) (p : R[X]) {μ : R}
    (hμ : ∀ (U : TopologicalSpace.Opens M) (π : EuclideanSpace ℝ (Fin 3) → U) (a : ℝ),
      IsLatticeCover I π axisLattice →
      (Manifold.Orientation.euclidean 3).Preserves (o.restrictOpens U) π → a ≠ 0 →
      threadFamily (o.restrictOpens U) A (fun _ : Fin 1 => p) (fun _ q => π (twistLift a q)) =
        μ • threadFamily (o.restrictOpens U) A (fun _ : Fin 1 => p) (fun _ q => π (flatLift a q)))
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n}
    {t₀ c e : ℝ} (h : IsWide I o b φ i₀ t₀ c e) :
    threadFamily o A (fun _ => p) (StripSurgery.strip b φ i₀ t₀ c e twistedStrip) =
      μ • threadFamily o A (fun _ => p) b := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i₀.pos; omega⟩
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hb := h.isBandFamily
  have hrest : IsBandFamily I fun j => b (i₀.succAbove j) :=
    hb.reindex Fin.succAbove_right_injective
  set Lrest : FramedLink I M := ⟨bandSet fun j => b (i₀.succAbove j), m, _, hrest, rfl⟩
    with hLrest
  have hcV : ∀ s, b i₀ (s, 0) ∈ (Lrest : Set M)ᶜ := by
    rintro s ⟨j, s', t', ht', hh⟩
    exact Fin.succAbove_ne i₀ j (hb.2.2.2.1 _ _ s' t' s 0 ht' h0 hh).1
  obtain ⟨S, r, π, ht, hπV, hS⟩ := exists_isAdaptedTube_alongFirst o hE h.isOrientedBall
    (hb.1 i₀) (hb.2.1 i₀) (fun s => hb.2.2.1 i₀ s 0 h0)
    (fun s s' hh => (hb.2.2.2.1 i₀ i₀ s 0 s' 0 h0 h0 hh).2.2) (fun s => hb.2.2.2.2 i₀ s 0 h0)
    h.c_ne h.abs_e (h := fun _ => 0) contDiff_const (fun _ => by simp) h.strip
    (fun s hs => by
      have h3 := (h.of_mem_image h0 hs).2
      rw [abs_coord, div_le_iff₀ (abs_pos.2 h.c_ne)] at h3
      exact ⟨round (s - t₀), h3⟩)
    Lrest.isClosed_coe.isOpen_compl hcV
  refine thread_strip_twistedStrip_eq_smul_of_isAdaptedTube A p hμ h ht hS
    fun q i s t hi ht' hq => ?_
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
  exact hπV (mem_range_self q) ⟨j, s, t, ht', hq.symm⟩

/-- The scalar of the twist at a root of unity: `(-1)^N ξ^(N² + 2N) = -(ξ^(N²))³` when `ξ⁴` is a
primitive `N`-th root of unity. -/
private theorem neg_one_pow_mul_pow_twist {N : ℕ} (hN : 0 < N) {ξ : ℂ}
    (hξ : IsPrimitiveRoot (ξ ^ 4) N) :
    (-1) ^ N * ξ ^ (N ^ 2 + 2 * N) = -(ξ ^ N ^ 2) ^ 3 := by
  have h := Skein.TwicePuncturedDisc.neg_one_pow_mul_pow_eq hN hξ
  have h2 : ((-1 : ℂ) ^ N) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have e1 : ξ ^ (N ^ 2 + 2 * N) = ξ ^ (N ^ 2) * ξ ^ (2 * N) := pow_add _ _ _
  have e2 : (ξ ^ N ^ 2) ^ 3 = ξ ^ (N ^ 2) * ξ ^ (2 * N ^ 2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [e1, e2]
  linear_combination ((-1 : ℂ) ^ N * ξ ^ N ^ 2) * h + (-(ξ ^ N ^ 2 * ξ ^ (2 * N ^ 2))) * h2

/-- **The framing relation for the threading of `T_N`.**  Let `ξ⁴` be a primitive `N`-th root of
unity and `ε = ξ ^ N²`.  If the framed link `L'` is the framed link `L` with one positive twist
of the framing of a component, then threading the Chebyshev polynomial `T_N` along `L'` is
`-ε³` times threading it along `L`. -/
theorem threadLink_chebyshev_of_isFramingTwist (hE : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) {L L' : FramedLink I M} (h : IsFramingTwist o L L') :
    threadLink o ξ (Chebyshev.C ℂ N) L' =
      -(((ξ ^ N ^ 2 : ℂˣ) : ℂ) ^ 3 • threadLink o ξ (Chebyshev.C ℂ N) L) := by
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · obtain rfl : N = 1 := by omega
    obtain ⟨n, b, hb, hL⟩ := L.exists_bands
    obtain ⟨n', b', hb', hL'⟩ := L'.exists_bands
    have hX : Chebyshev.C ℂ ((1 : ℕ) : ℤ) = X := by simp
    rw [hX, threadLink_eq o ξ _ hb hL, threadLink_eq o ξ _ hb' hL', thread_X o ξ hb L hL,
      thread_X o ξ hb' L' hL', SkeinModule.mk_eq_neg_pow_three_smul_of_isFramingTwist o ℂ ξ h]
    simp
  · obtain ⟨φ, hφ, ⟨n, b, hb, hL, hstrip⟩, hin, hin', hout⟩ := h
    obtain ⟨b', i₀, t₀, c, e, hw, hset⟩ := exists_isWide hb hφ hstrip (hL ▸ hin)
    have hS := isBandFamily_surgery hw (isStripOn_twistedStrip Fin.elim0)
    have hS' : IsBandFamily I (StripSurgery.strip b' φ i₀ t₀ c e twistedStrip) := by
      have := hS.reindex (σ := Fin.castAdd 0) (Fin.castAdd_injective _ _)
      simpa only [surgery_castAdd] using this
    have e1 : (L : Set M) = bandSet b' := by rw [hset, hL]
    have e2 : (L' : Set M) = bandSet (StripSurgery.strip b' φ i₀ t₀ c e twistedStrip) := by
      have h3 : (L' : Set M) =
          (surgeryLink hw (isStripOn_twistedStrip Fin.elim0) : Set M) := by
        rw [coe_surgeryLink, stripSet, iUnion_of_empty, union_empty, ← twistedStrip_image_inter,
          ← hin', hset, ← hL, hout]
        exact (sdiff_union_inter _ _).symm
      rw [h3]
      change bandSet (surgery b' φ i₀ t₀ c e twistedStrip Fin.elim0) = _
      rw [surgery, bandSet_append]
      have : bandSet (fun (j : Fin 0) (p : ℝ × ℝ) =>
          φ ((Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) j p)) = ∅ := by
        ext x
        simp only [bandSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨j, -⟩
        exact j.elim0
      rw [this, union_empty]
    have hξ4 : (ξ : ℂ) ^ (4 * N) = 1 := by
      rw [pow_mul]
      exact hξ.pow_eq_one
    have hne1 : (ξ : ℂ) ^ 4 - 1 ≠ 0 := sub_ne_zero.2 (hξ.ne_one (by omega))
    rw [threadLink_eq o ξ _ hS' e2, threadLink_eq o ξ _ hw.isBandFamily e1,
      thread_strip_twistedStrip_eq_smul hE ξ (Chebyshev.C ℂ N)
        (μ := (-1) ^ N * (ξ : ℂ) ^ (N ^ 2 + 2 * N))
        (fun U π a hπ ho ha => thread_chebyshev_twistLift (o.restrictOpens U) ξ hπ ho ha hξ4
          fun y hy => (smul_eq_zero.1 hy).resolve_left hne1) hw,
      neg_one_pow_mul_pow_twist hN hξ, neg_smul, Units.val_pow_eq_pow_val]

end Skein.KCF
