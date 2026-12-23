/-
Surfaces in a plug that are invertible because their parts are.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugParts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvablePunctures
import Canon.Lemmas.SeibergWitten.VortexEnd.StillPieces
import Canon.Lemmas.SeibergWitten.VortexSurface.InvertiblePart
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableCurrent

/-!
# Surfaces far from the short orbit

Let a surface in a plug stay away from the short orbit, for a moving field in any frame. If the
linearised equation can be solved on an open part that contains the surface off the zeros of the
field, then the surface is invertible. It may have a multiple of the short orbit as another
component.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_isInvertibleWith`
-/

open Manifold Metric SeibergWitten.VortexEnd SeibergWitten.VortexLine SeibergWitten.VortexSurface
open Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- **Surfaces far from the short orbit**, in any frame: if the linearised equation can be solved on
an open part that contains the surface off the zeros of the field, then the surface is invertible.
Along the short orbit the equation can always be solved. -/
theorem PlugField.exists_isInvertibleWith (F : PlugField o ι a b c thin T L) (hT : 1 < T)
    (hF : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2) : ∃ K₁ : ℝ, ∀
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (hFe : ∀ y ∈ F.short.image F.short.radius, ∀ k, e k y = F.frame k y)
    {u : (y : M) → TangentSpace (𝓡 3) y} {I : Type*} {St : StillSet he u I} {χ : I → M → ℝ}
    {V W : Set M} {X E : Set (ℝ × M)} {v : ℝ → M → Fin 3 → ℝ} {h : ℝ → M → ℝ} {ρ : ℝ} {hρ : 0 < ρ}
    {hρF : ρ ≤ F.short.radius} {k : ℕ} {σ : ℝ → M → ℍ[ℝ]} {K : ℝ},
    IsOpen W → St.carrier ⊆ W → 0 ≤ K → IsInvertiblePart he u v {p ∈ X | p.2 ∉ W} E K (1 / 16) →
    (∀ p ∈ X, 1 / 2 ≤ ‖F.winding p.2‖ ∧ ((∃ j, ∀ᶠ y in 𝓝 p.2, χ j y = 1) ∨ p.2 ∉ W ∧ p ∈ E)) →
    let T' (_ : Unit) : LinearTube e := (F.short.congr hFe).shrink hρ hρF
    St.HasSurface v h T' (fun _ => k) (fun _ => k) (fun _ => k) (fun _ => F.short.rotation 0) V X
      (fun _ _ _ => 0) (fun _ _ _ => 0) σ →
    St.IsInvertibleWith χ v T' (fun _ => k) (fun _ => k) (fun _ => k) σ ![] ![] (K + K₁) := by
  have hT0 : 0 < T := one_pos.trans hT
  obtain ⟨K₁, hK₁⟩ := exists_isSolvablePart_of_graph (Y := M) (F.isNondegenerate_short hT)
  obtain ⟨L₀, hL₀, hK₁⟩ := hK₁ (1 / 16) (by norm_num)
  refine ⟨|K₁|, fun {e he} hFe {u I St χ V W X E v h ρ hρ hρF k σ₀ K} hW hStW hK hE hX => ?_⟩
  intro T' hσ₀
  have hw0 (s : ℝ) : F.winding (F.short (s, 0)) = 0 := (F.winding_eq_zero_iff _).2 ⟨s, rfl⟩
  have hσ₀' (p : ℝ × M) (hp : p.2 ∉ V) : σ₀ p.1 p.2 = 0 ↔ p ∈ X ∨ k ≠ 0 ∧ F.winding p.2 = 0 := by
    rw [F.winding_eq_zero_iff]
    exact (hσ₀.isMovingSectionAt p hp).eventually_eq_zero_iff.self_of_nhds.trans (or_congr_right
      ⟨fun ⟨_, s, h1, h2⟩ => ⟨h1, s, h2⟩, fun ⟨h1, s, h2⟩ => ⟨(), s, h1, h2⟩⟩)
  obtain ⟨l₁, h1⟩ := PlugField.exists_hasParts (χ := χ) (v := v) (b₀ := ![]) (θ := ![]) (St := St)
    (hρ := hρ) (hρF := hρF) (k := k) (k' := k) (Γ := X) (R := 0) hT0 hF hFe id hW hStW
    (((hσ₀.disjoint_domain ()).mono_left subset_union_right).mono_left St.carrier_subset_domain)
    (fun p hp hpw => absurd hpw (hX p hp).1.not_gt)
    (fun p hp hpW => (hX p hp).2.resolve_right fun h2 => h2.1 hpW) (fun i => i.elim0)
    (one_half_pos (α := ℝ)) L₀
  refine ⟨l₁, fun l L hl hL => ?_⟩
  obtain ⟨S₀, h1⟩ := h1 l L hl hL
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨r₀, hr₀, h1⟩ := h1 S hS
  refine ⟨r₀, hr₀, fun r c d σ P B foot R hr hr' => ?_⟩
  intro Ω hσ hσσ₀
  obtain ⟨J, W', Z, Z', hJ, hJ', -, -, hZX, hZs, hZL, hZc, hZ⟩ := h1 r hr hr'
  have hσ0 (p : ℝ × M) (hp : p ∈ Ω) : σ p.1 p.2 = 0 ↔ p ∈ X ∨ k ≠ 0 ∧ F.winding p.2 = 0 :=
    (hσσ₀.eq_zero_iff hp).trans (hσ₀' p fun h1 => hp.2 (hσ₀.subset_interior h1))
  have hZ := hZ σ fun p hp h0 => ((hσ0 p hp).1 h0).imp_right And.right
  have hZΩ := hZ.subset_interior
  have hZΩ' (p : ℝ × M) (hp : p ∈ Z') : p ∈ Ω := interior_subset (hZΩ hp)
  obtain ⟨h2, h3⟩ := hE hσ hZ.isClosed hZΩ fun p hp =>
    have h2 := hZX p hp.1 hp.2 (hX p hp.1).1
    ⟨h2, (hσ0 p (hZΩ' p h2)).2 (.inl hp.1)⟩
  -- the short orbit
  have h9 : |(1 / 16 : ℝ)| = 1 / 16 := abs_of_pos (by norm_num)
  obtain ⟨E₁, h4, h5, h6⟩ : ∃ E₁, IsSolvablePart he u v σ P B d foot E₁ Z' |K₁| (1 / 16) ∧
      (∀ q : Fin 0 → ℝ → M → ℍ[ℝ], IsDualSolvablePart he u v σ P B d foot q E₁ Z' |K₁| (1 / 16)) ∧
      ∀ p ∈ Z, k ≠ 0 → F.winding p.2 = 0 → p ∈ E₁ := by
    by_cases hk : k = 1
    swap
    · refine ⟨∅, ?_, fun q => ?_, fun p hp hk0 h0 => ?_⟩
      · simpa using (IsSolvablePart.iUnion (ι := Empty) (E := Empty.rec) (K := Empty.rec)
          (δ := Empty.rec) hσ hZ.isClosed hZΩ (fun i => i.elim) fun i => i.elim).mono hσ hZΩ
            (K' := |K₁|) (δ' := 1 / 16) (by simp) (by simp) (by simp) (by simp)
      · simpa using (IsDualSolvablePart.iUnion (ι := Empty) (E := Empty.rec) (K := Empty.rec)
          (δ := Empty.rec) (q := q) hσ hZ.isClosed hZΩ (fun i => i.elim0) (fun i => i.elim)
            fun i => i.elim).mono hσ hZ.isClosed hZΩ (K' := |K₁|) (δ' := 1 / 16) (by simp) (by simp)
              (by simp) (by simp)
      · obtain ⟨s, h7⟩ := (F.winding_eq_zero_iff _).1 h0
        exact absurd (h7 ▸ hZ.subset hp : (p.1, F.short (s, 0)) ∈ Z')
          ((hZs.resolve_right fun h4 => by omega).2 s p.1)
    have h4 := (hZs.resolve_left fun h4 => by omega).2
    have h5 (s t : ℝ) (ht : t ∈ J) : σ t (F.short (s, 0)) = 0 :=
      (hσ0 _ (hZΩ' _ (h4 s t ht))).2 (.inr ⟨by omega, hw0 s⟩)
    have h7 (s t : ℝ) : ∀ᶠ p : ℝ × M in 𝓝 (t, F.short (s, 0)), v p.1 p.2 = ![1, 0, 0] := by
      filter_upwards [continuousAt_snd.eventually_mem (((T' ()).isOpen_image he le_rfl).mem_nhds
        ⟨(s, 0), norm_zero.trans_lt hρ, rfl⟩)] with p ⟨y, hy, hyp⟩
      exact hyp ▸ (hσ₀.isAdapted () p.1).field_eq y hy
    obtain ⟨h5, h6⟩ := hK₁ (T := F.short.congr hFe) (a := fun _ => 0) hσ rfl rfl rfl rfl hJ hJ hJ'
      Subset.rfl contDiffOn_const (fun _ => rfl) (fun z hz => ⟨norm_zero.trans_lt
        F.short.radius_pos, by simp, hZΩ (h4 _ _ hz), h5 _ _ hz, h7 _ _⟩) hZ.isClosed hZΩ
          fun z hz => h4 _ _ hz
    refine ⟨_, ⟨h5.eventually_mem, fun Z hZ hZZ hZE => (h5.isSolvable Z hZ hZZ hZE).of_le hσ
      ⟨hZ, hZZ.trans hZΩ⟩ le_rfl h9.le⟩, fun q => ⟨h5.eventually_mem, fun Z₁ hZ₁ hZZ hZE =>
        ((h6 (q := q) fun i => i.elim0).isDualSolvable Z₁ hZ₁ hZZ hZE).mono hσ ⟨hZ₁, hZZ.trans hZΩ⟩
          ⟨hZ.isClosed, hZΩ⟩ le_rfl h9.le⟩, fun p hp _ h0 => ?_⟩
    obtain ⟨s, h7⟩ := (F.winding_eq_zero_iff _).1 h0
    exact ⟨(hZL p hp (.inr h0)).2 ⟨(s, 0), by simpa using F.short.radius_pos, h7.symm⟩, s, h7.symm⟩
  have hZE (p : ℝ × M) (hp : p ∈ Z) (h0 : σ p.1 p.2 = 0) : p ∈ ⋃ i, cond i E E₁ := by
    obtain h7 | ⟨h7, h8⟩ := (hσ0 p (hZΩ' p (hZ.subset hp))).1 h0
    · exact mem_iUnion.2 ⟨true, ((hX p h7).2.resolve_left fun ⟨j, h8⟩ =>
        (hZL p hp (.inl h7)).1 j h8).2⟩
    · exact mem_iUnion.2 ⟨false, h6 p hp h7 h8⟩
  have hK' : ∀ i, 0 ≤ cond i K |K₁| ∧ (0 : ℝ) ≤ 1 / 16 :=
    Bool.forall_bool.2 ⟨⟨abs_nonneg _, by norm_num⟩, hK, by norm_num⟩
  have h7 : ∑ i, cond i K |K₁| = K + |K₁| := Fintype.sum_bool _
  have h8 : ∑ _ : Bool, (1 / 16 : ℝ) = 1 / 8 := by norm_num
  refine ⟨W', Z, Z', hZ, by positivity, fun w c hw hws hwc => ?_, ?_⟩
  · obtain ⟨x, w', e1, e2, e3, e4, e5, e6, e7⟩ := (IsSolvablePart.iUnion hσ hZ.isClosed hZΩ hK'
      (Bool.forall_bool.2 ⟨h4, h2⟩)).isSolvable Z hZc hZ.subset hZE w hw hws hwc
    rw [h7] at e6
    rw [h8] at e7
    exact ⟨x, w', e1, e2, e3, e4, e5, by simpa using e6, by simpa using e7⟩
  · refine ((IsDualSolvablePart.iUnion hσ hZ.isClosed hZΩ (fun i => i.elim0) hK'
      (Bool.forall_bool.2 ⟨h5 _, h3 fun i => i.elim0⟩)).isDualSolvable Z hZc hZ.subset hZE).mono hσ
        ⟨hZc, hZ.subset.trans hZΩ⟩ ⟨hZ.isClosed, hZΩ⟩ ?_ (by norm_num)
    rw [h7, abs_of_nonneg (by positivity)]

end SeibergWitten.HeegaardPlug
