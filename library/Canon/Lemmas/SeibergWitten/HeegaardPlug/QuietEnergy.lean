/-
Limits of solutions on a manifold with a plug whose energies tend to zero.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovedSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.QuietLimit

/-!
# Limits without energy

If the energies of the solutions tend to zero, the limit curve does not move with the time, and
neither along the lines of the field. So it contains only the lines of the points in which the
curves of the Heegaard diagram meet, if it has no points before and behind the surface.

## Main result

* `SeibergWitten.HeegaardPlug.IsPlugSequence.eq_zero_of_tendsto_energy`: such limits.
-/

open Complex EmbeddedContact Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {o : Manifold.Orientation (𝓡 3) M} {P : PathSequence o}
  {D T L : ℝ} {N : ℂ → S → ℕ∞} {B : ℂ → ℂ → ℕ∞}

/-- **Limits without energy** do not move along the lines of the field. -/
theorem PathSequence.eq_of_tendsto_energy [T2Space M] [IsManifold 𝓘(ℂ) ω S] {h : S → ℝ}
    {f : S × ℝ → M} {p : S} {I : Set ℝ} (hI : I.OrdConnected)
    (hN : ∀ ζ : ℂ, 2 - ζ.re ∈ I → P.TendstoAt (discMap h f) N (ζ, p))
    (hΦ : ∀ ζ : ℂ, 2 - ζ.re ∈ I → P.IsBoxAt (discMap h f) (ζ, p))
    (hs : ∀ t ∈ I, P.IsSteadyAt D (f (p, t))) (hb : ∀ t ∈ I, P.IsBoundedAt (f (p, t)))
    (hE : ∀ t ∈ I, ∃ U ∈ 𝓝 (f (p, t)), ∀ S, Tendsto (fun n => P.energy n (-S) S U) atTop (𝓝 0))
    {ζ ζ' : ℂ} (hζ : 2 - ζ.re ∈ I) (hζ' : 2 - ζ'.re ∈ I) : N ζ p = N ζ' p := by
  have h₁ : Convex ℝ {ζ : ℂ | 2 - ζ.re ∈ I} :=
    (hI.preimage_anti fun s t hst => sub_le_sub_left hst 2 :
      ((2 - ·) ⁻¹' I).OrdConnected).convex.linear_preimage reLm
  refine h₁.isPreconnected.induction₂ (fun ζ ζ' => N ζ p = N ζ' p) (fun ζ hζ => ?_)
    (fun _ _ _ _ _ _ => .trans) (fun _ _ _ _ => .symm) hζ hζ'
  obtain ⟨U, hU, h₂⟩ := hE _ hζ
  have h₃ := (hN ζ hζ).eventually_eq_of_energy (hΦ ζ hζ) (fun ζ p t => by
    simp [discMap, raise, add_sub_right_comm]) (hs _ hζ) (hb _ hζ) hU h₂
  exact nhdsWithin_le_nhds (((continuous_id.prodMk continuous_const).tendsto ζ).eventually
    (h₃.mono fun _ h => h.2.symm))

variable {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

/-- **Limits without energy** contain only lines of crossings. -/
theorem IsPlugSequence.eq_zero_of_tendsto_energy [T2Space M] [RiemannSurface S] [CompactSpace S]
    (h : IsPlugSequence F A D P) (hT : 5 / 2 < T)
    (hb : ∀ y ∈ (F 0).page.target ∪ (F 0).back.target, P.IsBoundedAt y)
    (hE : ∀ S, Tendsto (fun n => P.energy n (-S) S (A n)ᶜ) atTop (𝓝 0)) :
    ((∀ q : ℂ × S, (q.2, 2 - q.1.re) ∈ (F 0).page.source → P.TendstoAt (F 0).pageMap N q) →
      (∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source → ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0) →
        ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source →
          p ∉ Manifold3.circleSet a ∩ Manifold3.circleSet b → N ζ p = 0) ∧
    ((∀ q : ℂ × ℂ, (q.2, 2 - q.1.re) ∈ (F 0).back.source → P.TendstoAt (F 0).backMap B q) →
      (∀ (s : ℝ) w, B (-1 + s * I) w = 0) →
        ∀ ζ w, (w, 2 - ζ.re) ∈ (F 0).back.source → B ζ w = 0) := by
  refine ⟨fun hN h0 ζ p hζ hp => ?_, fun hB h0 ζ w hζ => ?_⟩
  · have hI : OrdConnected {t | (p, t) ∈ (F 0).page.source} := by
      rw [(F 0).page_source]
      exact ⟨fun s hs t ht u hu => ⟨hs.1, ⟨hs.2.1.1.trans_le hu.1, hu.2.trans_lt ht.2.1.2⟩,
        fun h => hs.2.2.1 (hu.1.trans h), fun h => ht.2.2.2 (h.trans hu.2)⟩⟩
    have hv (t : ℝ) (ht : (p, t) ∈ (F 0).page.source) : (F 0).page (p, t) ∈ (F 0).page.target :=
      (F 0).page.map_source ht
    have h₁ {ζ' : ℂ} (hζ' : (p, 2 - ζ'.re) ∈ (F 0).page.source) : N ζ p = N ζ' p :=
      PathSequence.eq_of_tendsto_energy hI (fun ζ hζ => hN (ζ, p) hζ)
        (fun ζ hζ => h.isBoxAt_pageMap hζ) (fun t ht => h.isSteadyAt (.inl (.inl (hv t ht))))
        (fun t ht => hb _ (.inl (hv t ht)))
        (fun t ht => h.exists_tendsto_energy hE (.inl (.inl (hv t ht)))) hζ hζ'
    by_cases hpb : p ∈ Manifold3.circleSet b
    · have h₂ : (p, 2 - (9 / 8 : ℂ).re) ∈ (F 0).page.source := by
        rw [(F 0).page_source] at hζ ⊢
        refine ⟨hζ.1, by norm_num, fun _ i hi => hp ⟨?_, hpb⟩, fun h => absurd h (by norm_num)⟩
        exact mem_iUnion.2 ⟨i, hi⟩
      exact (h₁ h₂).trans (h0 _ _ h₂ (.inr (by norm_num)))
    · have h₂ : (p, 2 - (-(1 / 8) : ℂ).re) ∈ (F 0).page.source := by
        rw [(F 0).page_source] at hζ ⊢
        refine ⟨hζ.1, by norm_num, fun h => absurd h (by norm_num), fun _ i hi => hpb ?_⟩
        exact mem_iUnion.2 ⟨i, hi⟩
      exact (h₁ h₂).trans (h0 _ _ h₂ (.inl (by norm_num)))
  · have hI : OrdConnected {t | (w, t) ∈ (F 0).back.source} := by
      rw [(F 0).back_source]
      exact ⟨fun s hs t ht u hu => ⟨⟨hs.1.1.trans_le hu.1, hu.2.trans_lt ht.1.2⟩,
        fun h => hs.2 (hu.1.trans h)⟩⟩
    have hv (t : ℝ) (ht : (w, t) ∈ (F 0).back.source) : (F 0).back (w, t) ∈ (F 0).back.target :=
      (F 0).back.map_source ht
    refine (PathSequence.eq_of_tendsto_energy hI (fun ζ hζ => hB (ζ, w) hζ)
      (fun ζ hζ => h.isBoxAt_backMap hζ) (fun t ht => h.isSteadyAt (.inl (.inr (hv t ht))))
      (fun t ht => hb _ (.inr (hv t ht)))
      (fun t ht => h.exists_tendsto_energy hE (.inl (.inr (hv t ht)))) hζ ?_).trans (h0 0 w)
    change (w, 2 - (-1 + ((0 : ℝ) : ℂ) * I).re) ∈ (F 0).back.source
    rw [(F 0).back_source]
    constructor <;> norm_num
    linarith

end SeibergWitten.HeegaardPlug
