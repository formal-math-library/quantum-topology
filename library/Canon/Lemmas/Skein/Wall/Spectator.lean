/-
Spectators next to a tangle, and next to the thin bands of a family of germs of tangles.
-/
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Lemmas.Skein.Wall.ThinBand

/-!
# Spectators next to a tangle

A relation picture of the stated skein module adds to a stated tangle a component which stays
where it is while the tangle is moved: the trivial loop of the loop relation, the trivial arc of
the arc relations.  This file collects what is needed to carry such a *spectator* along an
isotopy of the tangle.

## Main statements

* `Skein.IsTangleParam.append_closed`: pairwise disjoint embedded closed bands which do not meet
  a boundary tangle form, together with its bands, a boundary tangle.
* `Skein.IsSmoothBandDeformation.append_closed`: a smooth family of closed bands put beside a
  smooth deformation of bands is a smooth deformation.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_disjoint_thinBand`: a closed set which the
  cores of a family of germs of tangles miss at all times is missed by the thin bands of the
  family, of one width for all times.
* `Skein.IsVerticalCrossing.thinBand`, `Skein.StatedTangle.isWallTransverse_ofParam_thinBand`,
  `Skein.StatedTangle.isWallTransverse_ofParam_append_thinBand`: bands which cross the wall
  vertically and transversally, made thinner, still do so, also beside a tangle with no point
  over the wall.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

section Sets

variable {M : Type*} {n k m : ℕ}

/-- The bands of a system with more closed bands put beside it sweep out the union of the two
sets. -/
theorem bandSystemSet_append_closed (c : Fin n → ℝ × ℝ → M) (ℓ : Fin k → ℝ × ℝ → M)
    (a : Fin m → ℝ × ℝ → M) :
    bandSystemSet (Fin.append c ℓ) a = bandSystemSet c a ∪ bandSet ℓ := by
  rw [bandSystemSet, bandSystemSet, bandSet_append, union_right_comm]

/-- Thinner bands sweep out a subset. -/
theorem bandSystemSet_thinBand_subset {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) :
    bandSystemSet (thinBand w c) (thinBand w a) ⊆ bandSystemSet c a := by
  have habs : ∀ t : ℝ, |t| ≤ 1 → |w * t| ≤ 1 := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le ht).trans hw1
  rintro x (⟨i, s, t, ht, rfl⟩ | hx)
  · rw [thinBand_apply]
    exact Or.inl ⟨i, s, w * t, habs t ht, rfl⟩
  · obtain ⟨j, ⟨t, s⟩, hp, rfl⟩ := mem_iUnion.1 hx
    rw [thinBand_apply]
    exact Or.inr (mem_iUnion.2 ⟨j, (t, w * s), ⟨hp.1, abs_le.1 (habs s (abs_le.2 hp.2))⟩, rfl⟩)

end Sets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*} {n k m : ℕ}

/-- **Closed bands beside a tangle.**  Pairwise disjoint embedded closed bands in the interior
which do not meet a boundary tangle form, together with its bands, a boundary tangle with the
same ends. -/
theorem IsTangleParam.append_closed {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    {ℓ : Fin k → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a)
    (hℓ : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) ℓ) (hd : Disjoint (bandSystemSet c a) (bandSet ℓ)) :
    IsTangleParam I X (Fin.append c ℓ) a := by
  obtain ⟨⟨hc, hsm, hder, hinj, hbd, hdisj⟩, hends, hmono, hheight⟩ := h
  have key : ∀ p ∈ bandSet ℓ, p ∉ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
    rintro p ⟨i, s, t, ht, rfl⟩
    exact ((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hℓ.2.2.2.2 i s t ht)
  refine ⟨⟨hc.append hℓ (hd.mono_left subset_union_left), hsm, hder, hinj, hbd, ?_⟩, hends,
    hmono, ?_⟩
  · rw [bandSet_append]
    exact hdisj.union_left (hd.mono_left subset_union_right).symm
  · rw [bandSystemSet_append_closed]
    rintro p (hp | hp) q (hq | hq) hpb hqb hpq hh
    · exact hheight p hp q hq hpb hqb hpq hh
    · exact absurd hqb (key q hq)
    · exact absurd hpb (key p hp)
    · exact absurd hpb (key p hp)

/-- A smooth family of closed bands put beside a smooth deformation of bands is a smooth
deformation of bands. -/
theorem IsSmoothBandDeformation.append_closed {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {J : ModelWithCorners ℝ E H} {c : ℝ → Fin n → ℝ × ℝ → M} {a : ℝ → Fin m → ℝ × ℝ → M}
    {ℓ : ℝ → Fin k → ℝ × ℝ → M} (h : IsSmoothBandDeformation J c a)
    (hℓ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ fun p : ℝ × ℝ × ℝ => ℓ p.1 i p.2) :
    IsSmoothBandDeformation J (fun u => Fin.append (c u) (ℓ u)) a := by
  refine ⟨fun i => ?_, h.2⟩
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact h.1 i
  | right i =>
    simp only [Fin.append_right]
    exact hℓ i

/-! ### Thin bands miss a closed set missed by the cores -/

namespace KRel

/-- **Thin bands of a family miss what the cores miss.**  Let `K` be a closed set which the
cores of a family of germs of tangles do not meet at any time of `[0, 1]`.  Then there is
`ε > 0` such that, at every time of `[0, 1]`, the thin bands of every width `0 < w ≤ ε` do not
meet `K`. -/
theorem IsTangleGermFamily.exists_pos_forall_disjoint_thinBand
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGermFamily I X C A) {K : Set (S × ℝ)} (hK : IsClosed K)
    (hmiss : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core (C u) (A u) k s ∉ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ w : ℝ, 0 < w → w ≤ ε →
      Disjoint (bandSystemSet (thinBand w (C u)) (thinBand w (A u))) K := by
  -- the tube lemma over the square of the times and the parameters of the cores
  have tube : ∀ g : (ℝ × ℝ) × ℝ → S × ℝ, Continuous g →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, g ((u, s), 0) ∉ K) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, |t| ≤ ε →
        g ((u, s), t) ∉ K := by
    intro g hg hg0
    have hU : IsOpen (g ⁻¹' Kᶜ) := hK.isOpen_compl.preimage hg
    have hsub : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ ({0} : Set ℝ) ⊆ g ⁻¹' Kᶜ := by
      rintro ⟨⟨u, s⟩, t⟩ ⟨⟨hu, hs⟩, ht⟩
      rw [mem_singleton_iff] at ht
      subst ht
      exact hg0 u hu s hs
    obtain ⟨V, W, -, hW, hV, hW0, hVW⟩ :=
      generalized_tube_lemma (isCompact_Icc.prod isCompact_Icc) isCompact_singleton hU hsub
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW 0 (hW0 rfl)
    refine ⟨ε / 2, by positivity, fun u hu s hs t ht => ?_⟩
    have htW : t ∈ W := hεW (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      linarith)
    exact hVW (mk_mem_prod (hV (mk_mem_prod hu hs)) htW)
  -- the closed components, by periodicity
  have hclosed : ∀ i : Fin n, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t : ℝ, |t| ≤ ε →
      C u i (s, t) ∉ K := by
    intro i
    obtain ⟨ε, hε, hεK⟩ := tube (fun q => C q.1.1 i (q.1.2, q.2))
      ((h.contMDiff i).continuous.comp
        (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, (q.1.2, q.2))) (by fun_prop))
      (fun u hu s _ => hmiss u hu (Sum.inl i) s (mem_univ _))
    refine ⟨ε, hε, fun u hu s t ht => ?_⟩
    have hper := (h.isTangleGerm hu).closed.2.1 i
    have h2 := apply_add_int_of_periodic hper ⌊s⌋ (Int.fract s) t
    rw [Int.fract_add_floor] at h2
    rw [h2]
    exact hεK u hu (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ t ht
  -- the components with ends, the parameter of the core clamped into `[0, 1]`
  have harc : ∀ j : Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t : ℝ, |t| ≤ ε → A u j (s, t) ∉ K := by
    intro j
    have hcont : Continuous fun q : (ℝ × ℝ) × ℝ => A q.1.1 j (max 0 (min 1 q.1.2), q.2) :=
      (h.contMDiffOn j).continuousOn.comp_continuous
        (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, (max 0 (min 1 q.1.2), q.2))) (by fun_prop)
        fun q => ⟨mem_univ _, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
          mem_univ _⟩
    have hclamp : ∀ s ∈ Icc (0 : ℝ) 1, max 0 (min 1 s) = s := fun s hs => by
      rw [min_eq_right hs.2, max_eq_right hs.1]
    obtain ⟨ε, hε, hεK⟩ := tube _ hcont (fun u hu s hs => by
      show A u j (max 0 (min 1 s), 0) ∉ K
      rw [hclamp s hs]
      exact hmiss u hu (Sum.inr j) s hs)
    refine ⟨ε, hε, fun u hu s hs t ht => ?_⟩
    have h3 : A u j (max 0 (min 1 s), t) ∉ K := hεK u hu s hs t ht
    rwa [hclamp s hs] at h3
  choose εc hεc hεcK using hclosed
  choose εa hεa hεaK using harc
  obtain ⟨ε₁, hε₁, hε₁le⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ εc i := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min εc
      exact ⟨εc i₀, hεc i₀, hi₀⟩
  obtain ⟨ε₂, hε₂, hε₂le⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ j, ε ≤ εa j := by
    rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min εa
      exact ⟨εa j₀, hεa j₀, hj₀⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun u hu w hw hwε => disjoint_left.2 ?_⟩
  have habs : ∀ t : ℝ, |t| ≤ 1 → |w * t| ≤ w := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le ht
  rintro x (⟨i, s, t, ht, rfl⟩ | hx)
  · rw [thinBand_apply]
    exact hεcK i u hu s (w * t)
      ((habs t ht).trans (hwε.trans ((min_le_left _ _).trans (hε₁le i))))
  · obtain ⟨j, ⟨t, s⟩, hp, rfl⟩ := mem_iUnion.1 hx
    rw [thinBand_apply]
    exact hεaK j u hu t hp.1 (w * s)
      ((habs s (abs_le.2 hp.2)).trans (hwε.trans ((min_le_right _ _).trans (hε₂le j))))

end KRel

/-! ### Thin bands of bands which cross the wall vertically -/

/-- A band which crosses the wall vertically and transversally at a parameter does so, made
thinner, at the corresponding parameter. -/
theorem IsVerticalCrossing.thinBand {W : Set S} {b : Fin n → ℝ × ℝ → S × ℝ} {i : Fin n} {w : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) {p : ℝ × ℝ}
    (h : IsVerticalCrossing I W (b i) (p.1, w * p.2)) :
    IsVerticalCrossing I W (Skein.thinBand w b i) p := by
  obtain ⟨t, s⟩ := p
  obtain ⟨h1, h2, h3⟩ := h
  have hmaps : MapsTo (fun s' : ℝ => w * s') (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
    intro s' hs'
    have : |w * s'| ≤ 1 := by
      rw [abs_mul, abs_of_pos hw]
      exact (mul_le_of_le_one_right hw.le (abs_le.2 hs')).trans hw1
    exact abs_le.1 this
  refine ⟨fun s' hs' => ?_, ?_, ?_⟩
  · rw [thinBand_apply, thinBand_apply]
    exact h1 (w * s') (hmaps hs')
  · have := h2.comp ((strictMono_mul_left_of_pos hw).strictMonoOn _) hmaps
    refine this.congr fun s' _ => ?_
    rw [thinBand_apply]
    rfl
  · have e : (fun t' => (Skein.thinBand w b i (t', s)).1) = fun t' => (b i (t', w * s)).1 := by
      funext t'
      rw [thinBand_apply]
    show IsTransverseAtB I W (fun t' => (Skein.thinBand w b i (t', s)).1) t
    rw [e]
    exact h3

namespace StatedTangle

variable [IsManifold I ∞ S] {W : Set S} {cl : Fin n → ℝ × ℝ → S × ℝ}
  {al : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → ℤˣ} {k' : ℕ} {sc : Fin k → ℝ × ℝ → S × ℝ}
  {sa : Fin k' → ℝ × ℝ → S × ℝ} {τ : Fin k' → Bool → ℤˣ}

/-- **Thin bands beside a tangle off the wall.**  Let the bands `cl`, `al` cross the wall
vertically and transversally, with distinct heights over each component of the wall, and let
the bands `sc`, `sa` have no point over the wall.  A stated tangle made of the bands `cl`, `al`
made thinner and of the bands `sc`, `sa` is transverse to the wall. -/
theorem isWallTransverse_ofParam_append_thinBand
    (hvc : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
      IsVerticalCrossing I W (cl i) p)
    (hva : ∀ j, ∀ p ∈ bandRect, (al j p).1 ∈ W → IsVerticalCrossing I W (al j) p)
    (hh : ∀ p ∈ bandSystemSet cl al, ∀ q ∈ bandSystemSet cl al, p.1 ∈ W → q.1 ∈ W →
      connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q)
    (hs : ∀ x ∈ bandSystemSet sc sa, x.1 ∉ W) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hp : IsTangleParam I (I.boundary S) (Fin.append (thinBand w cl) sc)
      (Fin.append (thinBand w al) sa)) :
    (StatedTangle.ofParam hp (Fin.append σ τ)).IsWallTransverse W := by
  have hsub := bandSystemSet_thinBand_subset hw hw1 cl al
  have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, w * t ∈ Icc (-1 : ℝ) 1 := fun t ht => by
    have : |w * t| ≤ 1 := by
      rw [abs_mul, abs_of_pos hw]
      exact (mul_le_of_le_one_right hw.le (abs_le.2 ht)).trans hw1
    exact abs_le.1 this
  refine ⟨n + k, m + k', Fin.append (thinBand w cl) sc, Fin.append (thinBand w al) sa,
    Fin.append σ τ, hp, rfl, fun i p hp2 hpW => ?_, fun j p hpr hpW => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left] at hpW ⊢
      obtain ⟨t, s⟩ := p
      rw [thinBand_apply] at hpW
      exact IsVerticalCrossing.thinBand hw hw1 (hvc i (t, w * s) (hmem s hp2) hpW)
    | right i =>
      rw [Fin.append_right] at hpW
      exact absurd hpW (hs _ (Or.inl ⟨i, p.1, p.2, abs_le.2 hp2, rfl⟩))
  · induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left] at hpW ⊢
      obtain ⟨t, s⟩ := p
      rw [thinBand_apply] at hpW
      exact IsVerticalCrossing.thinBand hw hw1 (hva j (t, w * s) ⟨hpr.1, hmem s hpr.2⟩ hpW)
    | right j =>
      rw [Fin.append_right] at hpW
      exact absurd hpW (hs _ (Or.inr (mem_iUnion.2 ⟨j, p, hpr, rfl⟩)))
  · rw [ofParam_val, TangleStack.bandSystemSet_append]
    rintro p (hp' | hp') q (hq' | hq') hpW hqW
    · exact hh p (hsub hp') q (hsub hq') hpW hqW
    · exact absurd hqW (hs q hq')
    · exact absurd hpW (hs p hp')
    · exact absurd hpW (hs p hp')

/-- **Thin bands of bands which cross the wall vertically.**  Let the bands `cl`, `al` cross the
wall vertically and transversally, with distinct heights over each component of the wall.  A
stated tangle made of these bands made thinner is transverse to the wall. -/
theorem isWallTransverse_ofParam_thinBand
    (hvc : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
      IsVerticalCrossing I W (cl i) p)
    (hva : ∀ j, ∀ p ∈ bandRect, (al j p).1 ∈ W → IsVerticalCrossing I W (al j) p)
    (hh : ∀ p ∈ bandSystemSet cl al, ∀ q ∈ bandSystemSet cl al, p.1 ∈ W → q.1 ∈ W →
      connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q)
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hp : IsTangleParam I (I.boundary S) (thinBand w cl) (thinBand w al)) :
    (StatedTangle.ofParam hp σ).IsWallTransverse W := by
  have hsub := bandSystemSet_thinBand_subset hw hw1 cl al
  have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, w * t ∈ Icc (-1 : ℝ) 1 := fun t ht => by
    have : |w * t| ≤ 1 := by
      rw [abs_mul, abs_of_pos hw]
      exact (mul_le_of_le_one_right hw.le (abs_le.2 ht)).trans hw1
    exact abs_le.1 this
  refine ⟨n, m, thinBand w cl, thinBand w al, σ, hp, rfl, fun i p hp2 hpW => ?_,
    fun j p hpr hpW => ?_, fun p hp' q hq' => hh p (hsub hp') q (hsub hq')⟩
  · obtain ⟨t, s⟩ := p
    rw [thinBand_apply] at hpW
    exact IsVerticalCrossing.thinBand hw hw1 (hvc i (t, w * s) (hmem s hp2) hpW)
  · obtain ⟨t, s⟩ := p
    rw [thinBand_apply] at hpW
    exact IsVerticalCrossing.thinBand hw hw1 (hva j (t, w * s) ⟨hpr.1, hmem s hpr.2⟩ hpW)

end StatedTangle

end Skein
