/-
The zeros of solutions that follow a holomorphic disc in a Heegaard plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscAlone
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ZerosNearDisc

/-!
# Zeros that stay near a disc

Sequences of solutions that follow a holomorphic disc in the mean have their zeros near this disc at
all times. There are no other zeros on the pages and outside the plug, and at early and late times
the solutions are near the ends of the disc.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_staysNear`: the zeros.
* `SeibergWitten.HeegaardPlug.exists_forall_isNearLabel`: the ends.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Metric Set
open SymmetricProductSpace Topology Uniformity
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] {J : Type*} {q : J → SymmetricProductSpace S g}

namespace PlugField.FollowDisc

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M} {d : M → Fin 3 → ℝ}
  {ε c₀ D : ℝ} {E : ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ}
  {C : PageFunction c → ℝ}
  {V V' : Set ((Weight × PageFunction c → ℝ) × (Weight × PageFunction c → ℝ))}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {x y : J × ℕ} {P : PathSequence o}

/-- Solutions that follow a disc closely follow it less closely. -/
theorem mono (h : F.FollowDisc A d ε c₀ D E q C V u x y P) (hV : V ⊆ V') :
    F.FollowDisc A d ε c₀ D E q C V' u x y P := by
  obtain ⟨h1, h2, f, hf, κ, h3⟩ := h
  refine ⟨h1, h2, f, hf, κ, fun i => ?_⟩
  obtain ⟨v, z, h4, h5, h6, h7, h8, h9⟩ := h3 i
  exact ⟨v, z, h4, h5, h6, h7, h8, fun τ => hV (h9 τ)⟩

/-- Subsequences. -/
theorem comp (h : F.FollowDisc A d ε c₀ D E q C V u x y P) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    F.FollowDisc A d ε c₀ D E q C V u x y (P.comp hφ) := by
  obtain ⟨h1, h2, f, hf, κ, h3⟩ := h
  exact ⟨fun i => h1 _, h2, f, hf, κ, fun i => h3 _⟩

end PlugField.FollowDisc

/-- The pairs of means which are near in the first `m` places. -/
private def nearMeans (Y : ℕ → Weight × PageFunction c) (m : ℕ) :
    Set ((Weight × PageFunction c → ℝ) × (Weight × PageFunction c → ℝ)) :=
  ⋂ i ∈ Finset.range (m + 1), {f | dist (f.1 (Y i)) (f.2 (Y i)) < 1 / (m + 1)}

private theorem nearMeans_mem (Y : ℕ → Weight × PageFunction c) (m : ℕ) :
    nearMeans Y m ∈ 𝓤 (Weight × PageFunction c → ℝ) := by
  refine (biInter_finset_mem _).2 fun i _ => ?_
  have h := Pi.uniformContinuous_proj (fun _ : Weight × PageFunction c => ℝ) (Y i)
  exact h (dist_mem_uniformity Nat.one_div_pos_of_nat)

private theorem nearMeans_anti (Y : ℕ → Weight × PageFunction c) : Antitone (nearMeans Y) := by
  refine fun m m' hm f hf => mem_iInter₂.2 fun i hi => ?_
  have h1 : dist (f.1 (Y i)) (f.2 (Y i)) < 1 / (m' + 1) :=
    mem_iInter₂.1 hf i (Finset.range_mono (Nat.succ_le_succ hm) hi)
  exact h1.trans_le (Nat.one_div_le_one_div hm)

variable [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {d : M → Fin 3 → ℝ}

/-- **Sequences that follow a disc** more and more closely in the mean: members of them form
sequences that are near the disc at all times. -/
theorem exists_forall_hasDiagonals (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) :
    ∃ V : ℕ → Set ((Weight × PageFunction c → ℝ) × (Weight × PageFunction c → ℝ)),
      (∀ m, V m ∈ 𝓤 (Weight × PageFunction c → ℝ)) ∧ ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε →
    ∀ c₀ D : ℝ, (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
      ∀ (C : PageFunction c → ℝ) (x y : J × ℕ)
        (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
        (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) (q x.1)
          (q y.1) u),
        IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j))
          (c.symm 0) (Quot.mk _ ⟨u, hu⟩) ((y.2 : ℤ) - x.2) →
        HasDiagonals F A D ε (Ioo (5 / 2) (T + 1 / 2)) u (q x.1, x.2) (q y.1, y.2) fun m n P =>
          ∃ E, (F n).FollowDisc (A n) d ε c₀ D E q C (V m) u x y P := by
  obtain ⟨Y, ε₁, hε₁, hX⟩ := exists_forall_isLevelChain_of_followsMeans hD hF hA hd hd1
  obtain ⟨ε₂, hε₂, hN⟩ :=
    exists_forall_isNearDisc_of_isLevelChain (L := L) (o := o) (ι := ι) hD
  have hAF (n : ℕ) : (F n).handles ⊆ A n := (hA.handles_subset n).trans interior_subset
  -- the means of the paths, which are read backwards
  let Y' (i : ℕ) : Weight × PageFunction c := (⟨fun t => (Y i).1.1 (-t),
    (Y i).1.2.1.comp contDiff_neg, (Y i).1.2.2.comp_homeomorph (Homeomorph.neg ℝ)⟩, (Y i).2)
  refine ⟨nearMeans Y', nearMeans_mem Y', min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hfine c₀ D hc₀ C x y
    u hu hJ hn => ⟨fun hm ⟨E, hP⟩ => ⟨E, hP.mono (nearMeans_anti Y' hm)⟩, fun ⟨E, hP⟩ φ hφ =>
      ⟨E, hP.comp hφ⟩, fun ⟨E, hP⟩ s z hz => PathSequence.isSteadyAt_shift hP.field_eq
        (hP.eventually_isPathOn (hA.isClosed _) (hAF _)) (hA.isClosed _) (hAF _) s hz,
          fun φ P B hφ hP hB => ?_⟩⟩
  choose E hP using hP
  obtain ⟨R, hR⟩ := hX ε (hε.trans_le (min_le_left _ _)) hfine D
  have hy₀ : (F 0).short (0, 0) ∈ (F 0).visible :=
    .inr ⟨(0, 0), by simpa using (F 0).short.radius_pos, rfl⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 ((hF.eventually_isThin hD.lt).and
    (hA.eventually_notMem _ hy₀).curry)
  have hM (m : ℕ) := hM₀ (φ (m + M₀)) ((Nat.le_add_left M₀ m).trans hφ.le_apply)
  have hχ : StrictMono fun m => φ (m + M₀) := hφ.comp (strictMono_id.add_const M₀)
  obtain ⟨k, Q, rfl, hk, hQ⟩ := exists_isStripSequence hD hF hA hd hd1 hfine D hχ
    (fun m => (hP (m + M₀)).field_eq) (fun m => (hP (m + M₀)).direction_eq)
    (fun m => (hP (m + M₀)).eventually_isPathOn (hA.isClosed _) (hAF _)) (fun m => hB (m + M₀))
    fun m => R (φ (m + M₀))
  choose f hf κ v z hv hz hPz hzD hl hzV using fun m => (hP (m + M₀)).exists_isFlowOn
  choose l l' hly hlx hll hlb hlt using fun m => hl m (k m)
  have hQz (m : ℕ) (t : ℝ) : Q.path m t =
      (-(z m (k m) (-t)).1, (√(Q.strength m))⁻¹ • (z m (k m) (-t)).2) := by
    rw [(hk m).2.2.1, (hk m).2.1]
    exact hPz m (k m) t
  -- the labels
  have hlab {m : ℕ} {s : ℝ}
      {l₀ : GradedLabel fun p : J × ℕ => (F (φ (m + M₀))).action (q p.1) + p.2}
      (h2 : ∀ t, |t - s| ≤ 1 → z m (k m) (-t) ∈ (F (φ (m + M₀))).gradedSet Q.direction ε
        ((P (m + M₀)).strength (k m)) c₀ (E (m + M₀) ((P (m + M₀)).strength (k m))) q l₀) :
      IsNearLabel Q (F 0) ε (q l₀.label.1) l₀.label.2 m s := by
    refine (hF.isNearLabel_iff _).1 ((hM m).1.isNearLabel_of_hasLabel hD
      ((hF.isFine_iff _).2 hfine) (hqT _) (hQ.field_eq m) ((hQ.isPathOn m 1).isPathAt 0 (by simp) _
        (hM m).2.self_of_nhds).smooth fun t ht => ?_)
    obtain ⟨-, ⟨w, h3, h4, h5⟩, -⟩ := h2 t ht
    refine ⟨w, h3, h4, fun y => ?_⟩
    rw [hQz, (hk m).2.1]
    exact (h5 y).le.trans (by norm_num)
  have hyT : (y.2 : ℝ) < T := by
    obtain ⟨t, ht⟩ := (hlb 0).exists
    refine hc₀ y.1 _ ?_
    rw [← hly 0, ← hF.action_eq (φ (0 + M₀))]
    exact ht.1
  obtain ⟨ψ, hψ, h2⟩ := hR (fun m => φ (m + M₀)) Q C (q x.1, x.2) (q y.1, y.2) u hu hJ hn hχ rfl
    (fun m => (hk m).2.2.2.2) hQ.toIsPlugSequence (hqT _) (hqT _) hyT
    (fun m => by
      obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hlt m)
      filter_upwards [eventually_le_atBot (-t₀ - 1)] with s hs
      rw [← hlx m]
      exact hlab fun t ht => ht₀ (-t) (by linarith [(abs_le.1 ht).2]))
    (fun m => by
      obtain ⟨t₀, ht₀⟩ := eventually_atBot.1 (hlb m)
      filter_upwards [eventually_ge_atTop (-t₀ + 1)] with s hs
      rw [← hly m]
      exact hlab fun t ht => ht₀ (-t) (by linarith [(abs_le.1 ht).1]))
    fun i => Metric.tendstoUniformly_iff.2 fun δ hδ => by
      filter_upwards [hχ.tendsto_atTop.eventually (hA.eventually_pageMeans_eq hF hd1
        (Y' i).2.2.2.1 (Y' i).2.2.2.2), eventually_ge_atTop i,
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with n h2 h4 h3 τ
      have h5 : dist (discMeans C u (-τ) (Y' i)) _ < 1 / ((n + M₀ : ℕ) + 1 : ℝ) :=
        mem_iInter₂.1 (hzV n (k n) (-τ)) i (Finset.mem_range_succ_iff.2 (h4.trans (by omega)))
      refine lt_of_eq_of_lt (congrArg₂ dist ?_ ?_)
        ((h5.trans_le (Nat.one_div_le_one_div (by omega))).trans h3)
      · refine (integral_neg_eq_self _ volume).symm.trans
          (integral_congr_ae (.of_forall fun t => ?_))
        simp only [Y', neg_add, neg_neg]
      · refine (integral_neg_eq_self _ volume).symm.trans (Eq.trans (integral_congr_ae
          (.of_forall fun t => ?_)) (h2 (f n) (hf n) (hv n (k n)).frame_eq _ subset_rfl _).symm)
        have h6 : (Q.path n (-t + τ)).1 = (oppositeField (z n (k n) (t + -τ))).1 := by
          rw [hQz]
          exact congrArg (fun t => -(z n (k n) t).1) (by ring)
        simp only [PlugField.curvature, h6, hQ.field_eq n]
        rfl
  refine ⟨fun m => ψ m + M₀, fun m => k (ψ m), Q.comp hψ, hψ.add_const M₀, fun m =>
    ⟨(hk (ψ m)).1, (hk (ψ m)).2.2.2.1⟩, fun m => hQ.strength_pos _, hQ.toIsPlugSequence.comp hψ,
      (hF.isNearDisc_iff _).1 (hN (hQ.comp hψ) (hε.trans_le (min_le_right _ _)) hu hyT ?_)⟩
  refine h2.imp (fun h2 => ?_) fun ⟨w, hw, s, σ, N, h2, h3, h4, h5⟩ =>
    ⟨w, hw, s, σ, N, h2, h3, h4, (hF.isLevelChain_iff _).2 h5⟩
  exact ⟨h2.1, h2.2.1, h2.2.2.mono fun n hn t => (hF.isNearLabel_iff _).2 (hn t)⟩

section Follow

variable (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hA : IsShrinking F A)
  (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
  (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {x y : J × ℕ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) (q x.1) (q y.1) u)
  (hu' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
  (hn : HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j))
    (c.symm 0) (Quot.mk _ ⟨u, hu⟩) ((y.2 : ℤ) - x.2)) (C : PageFunction c → ℝ)
include hD hF hA hd hd1 hqT hu hu' hn

/-- **The zeros stay near a disc**, if the means of the curvature follow this disc. -/
theorem exists_forall_staysNear {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n ∧
      ∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + δ n) (2 - δ n) → (F 0).page q ∉ A n) : ∃ ε₁ > 0,
    ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ O : Set (SymmetricProductSpace S g × SymmetricProductSpace S g),
      (∀ w, O ∈ 𝓝 (w, w)) → ∀ W : Fin g ⊕ Fin g → Set S,
      (∀ j, IsOpen (W j) ∧ range (Sum.elim a b j) ⊆ W j) → ∃ s₁ > 0, ∀ s₀ ∈ Ioo 0 s₁,
    ∀ Z : Set M, IsCompact Z →
    Z ⊆ (F 0).page.target ∪ (F 0).back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)} →
    Disjoint Z (closure {x | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t, ∃ p ∈ points (stripForm u (s, t)),
      p ≠ c.symm 0 ∧ (F 0).page (p, 2 - s) = x}) →
    ∀ ε < ε₁, (F 0).IsFine ε → ∀ c₀ D : ℝ, (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
      ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ), ∀ᶠ n in atTop, ∀ E P,
        (F n).FollowDisc (A n) d ε c₀ D E q C V u x y P →
          P.StaysNear (F n) u (δ n) ρ s₀ O W Z := by
  obtain ⟨V, hV, ε₁, hε₁, hN⟩ := exists_forall_hasDiagonals hD hF hA hd hd1 hqT
  refine ⟨ε₁, hε₁, fun ρ hρ O hO W hW => ?_⟩
  obtain ⟨s₁, hs₁, h⟩ := hD.exists_forall_staysNear (M := M) (o := o) (ι := ι) (L := L)
    (x := (q x.1, x.2)) (y := (q y.1, y.2)) hu hρ hO hW
  refine ⟨s₁, hs₁, fun s₀ hs₀ Z hZ hZv hZu ε hε hfine c₀ D hc₀ => ?_⟩
  obtain ⟨m, hm⟩ := h s₀ hs₀ (hN ε hε hfine c₀ D hc₀ C x y u hu hu' hn) hF subset_rfl hδ hZ hZv hZu
  exact ⟨V m, hV m, hm.mono fun n hn E P hP => hn P ⟨E, hP⟩⟩

/-- **At early and late times** the lines are near their labels. -/
theorem exists_forall_isNearLabel : ∃ ε₁ > 0,
    ∀ ε < ε₁, (F 0).IsFine ε → ∀ c₀ D : ℝ, (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
      ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ), ∃ R, ∀ᶠ n in atTop, ∀ E P,
        (F n).FollowDisc (A n) d ε c₀ D E q C V u x y P →
          ∀ᶠ i in atTop, ∀ t, (t < -R → IsNearLabel P (F 0) ε (q x.1) x.2 i t) ∧
            (R < t → IsNearLabel P (F 0) ε (q y.1) y.2 i t) := by
  obtain ⟨V, hV, ε₁, hε₁, hN⟩ := exists_forall_hasDiagonals hD hF hA hd hd1 hqT
  refine ⟨ε₁, hε₁, fun ε hε hfine c₀ D hc₀ => ?_⟩
  obtain ⟨m, R, hm⟩ := (hN ε hε hfine c₀ D hc₀ C x y u hu hu' hn).exists_forall_isNearLabel
  exact ⟨V m, hV m, R, hm.mono fun n hn E P hP => hn P ⟨E, hP⟩⟩

end Follow

end SeibergWitten.HeegaardPlug
