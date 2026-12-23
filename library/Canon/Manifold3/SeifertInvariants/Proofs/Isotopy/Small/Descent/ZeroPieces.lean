/-
The zero pieces of a top circle in essential position catch the pieces of higher winding.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Pieces
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.WaveStep

/-!
# Two zero pieces

The circle of a top disc in essential position at the dividing circle has two pieces of winding
zero. In the torus of its part such a piece is an essential simple loop, so a piece of another
circle of winding at least two meets it inside.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_zero_data`
-/

open Set Function Topology Metric MarkedSurface
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' D F E E' : Set M}

namespace LevelBlocks

omit [CompactSpace M] in
/-- **Two zero pieces.** A top circle in essential position at the dividing circle has, for every
circle of the level, two disjoint pieces that meet each of its pieces of winding two or more in
their part. -/
theorem exists_zero_data (X : LevelBlocks o L A A') (hE' : IsSideDisc L A' E')
    (Φ : LevelFrame L A A' D F X.α X.β) (hfin : (F ∩ E' ∩ L).Finite)
    (htr : Transverse ∅ (Subtype.val ⁻¹' E' : Set L) (Subtype.val ⁻¹' F))
    (hne : (F ∩ E' ∩ L).Nonempty)
    (hess : ∀ i, i ≠ 0 → ∀ G : M → Circle × Circle, ContinuousOn G (Φ.part i ∩ L) →
      (∀ x ∈ Φ.part i ∩ L, G x = 1 ↔ x ∈ F) → InjOn G ((Φ.part i ∩ L) \ F) →
      G '' (Φ.part i ∩ L) = univ → (∀ x ∈ Φ.part i ∩ D ∩ L, (G x).1 = 1) →
      ∀ (e : ℝ → M) (a b : ℝ), Φ.IsPiece e i a b → ContinuousOn e (Icc a b) → InjOn e (Ioo a b) →
        MapsTo e (Icc a b) E' → ∀ θ : ℝ → ℂ, ContinuousOn θ (Icc a b) →
          (∀ t ∈ Icc a b,
            G (e t) = (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im))) → θ a ≠ θ b) :
    ∀ γ : ℝ → M, Continuous γ → Periodic γ 1 → InjOn γ (Ico 0 1) →
      range γ = E ∩ L → ∃ (γ' : ℝ → M) (u v u' v' : ℝ) (i i' : Fin 3) (W W' : M → Circle),
        range γ' ⊆ E' ∧ i ≠ 0 ∧ i' ≠ 0 ∧ Φ.IsPartTurn i W ∧ Φ.IsPartTurn i' W' ∧
        Disjoint (γ' '' Ioo u v) (γ' '' Ioo u' v') ∧
        (∀ t₁ t₂ k, 2 ≤ |k| → Φ.IsPiece γ i t₁ t₂ → HasWinding W γ t₁ t₂ k →
          (γ '' Ioo t₁ t₂ ∩ γ' '' Ioo u v).Nonempty) ∧
        ∀ t₁ t₂ k, 2 ≤ |k| → Φ.IsPiece γ i' t₁ t₂ → HasWinding W' γ t₁ t₂ k →
          (γ '' Ioo t₁ t₂ ∩ γ' '' Ioo u' v').Nonempty := by
  intro γ _ hper hinj hrange
  obtain ⟨g, k, hg, hkE, hr, hi⟩ := exists_circle_param hE'.1.1
  have hL : ∀ t, k (g t) ∈ L := fun t => (hr.le (mem_range_self t)).2
  have hperk : Periodic (k ∘ g) 1 := fun t => congrArg k (hg t)
  have hFc : Continuous (k ∘ g) := k.continuous.comp g.continuous
  choose W G R hW hG hG1 hGi hGu hGD hR hR0 hWR using fun (i : Fin 3) (hi : i ≠ 0) =>
    show ∃ (W : M → Circle) (G : M → Circle × Circle) (R : M → ℝ), Φ.IsPartTurn i W ∧
        ContinuousOn G (Φ.part i ∩ L) ∧ (∀ x ∈ Φ.part i ∩ L, G x = 1 ↔ x ∈ F) ∧
        InjOn G ((Φ.part i ∩ L) \ F) ∧ G '' (Φ.part i ∩ L) = univ ∧
        (∀ x ∈ Φ.part i ∩ D ∩ L, (G x).1 = 1) ∧ ContinuousOn R (Φ.part i ∩ L) ∧
        (∀ x ∈ Φ.part i ∩ F ∩ L, R x = 0) ∧ ∀ x ∈ Φ.part i ∩ L,
          W x = Circle.exp (2 * π * R x) * (G x).1 ^ X.α i * (G x).2 ^ X.β i by
      obtain ⟨W, G, R, hW, hW1, hG, hG1, hGi, hGu, hGD, hR, hR0, hWR, hlift⟩ := Φ.exists_partMap hi
      exact ⟨W, G, R, ⟨hW, hW1, hlift⟩, hG, hG1, hGi, hGu, hGD, hR, hR0, hWR⟩
  classical
  set V : Fin 3 → M → Circle := fun i => if h : i ≠ 0 then W i h else fun _ => 1
  have hVW : ∀ i (h : i ≠ 0), V i = W i h := fun i h => dif_pos h
  -- the cuts of the top circle
  have hfinT : {t ∈ Ico (0 : ℝ) 1 | (k ∘ g) t ∈ F}.Finite := by
    refine Finite.of_finite_image (hfin.subset ?_) ((hi 0).mono fun t ht => by simpa using ht.1)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨ht.2, hkE _⟩, hL t⟩
  have hneT : ∃ t, (k ∘ g) t ∈ F := by
    obtain ⟨x, ⟨hxF, hxE⟩, hxL⟩ := hne
    obtain ⟨t, rfl⟩ := hr.ge ⟨hxE, hxL⟩
    exact ⟨t, hxF⟩
  obtain ⟨n, ν, hn, hν, hνn, -, -, -, hνD, hνoff⟩ := exists_cut_times hperk hfinT hneT
  obtain ⟨j, j', hj, hj', hjj, hzero⟩ := Φ.exists_zero_pieces V (fun i h => hVW i h ▸ (hW i h).1)
    (fun i h => hVW i h ▸ (hW i h).2.1) g k hg (fun z => hE'.2 (hkE z)) hL (fun t => hkE _)
    (by simpa using hi 0) (fun x hxE hxD => htr.1 x ⟨hxE, hxD⟩ (notMem_empty _)) hn hν hνn hνD
    hνoff
  obtain ⟨i, hi0, hp, ht⟩ := hzero j (Or.inl rfl)
  obtain ⟨i', hi0', hp', ht'⟩ := hzero j' (Or.inr rfl)
  rw [hVW _ hi0] at ht
  rw [hVW _ hi0'] at ht'
  have hin : ∀ {q}, q < n → Ioo (ν q) (ν (q + 1)) ⊆ Ico (ν 0) (ν 0 + 1) := fun {q} hq t ht =>
    ⟨(hν.monotone (Nat.zero_le q)).trans ht.1.le,
      ht.2.trans_le (hνn 0 ▸ hν.monotone (by omega))⟩
  have hdisj : Disjoint ((k ∘ g) '' Ioo (ν j) (ν (j + 1)))
      ((k ∘ g) '' Ioo (ν j') (ν (j' + 1))) := by
    refine disjoint_left.2 fun _ ⟨s, hs, hse⟩ ⟨t, ht, hte⟩ => ?_
    obtain rfl := hi (ν 0) (hin hj hs) (hin hj' ht) (hse.trans hte.symm)
    rcases Nat.lt_or_ge j j' with h | h
    · linarith [hν.monotone (show j + 1 ≤ j' by omega), hs.2, ht.1]
    · linarith [hν.monotone (show j' + 1 ≤ j by omega), hs.1, ht.2]
  -- a piece lies in one period
  have hone : ∀ {e : ℝ → M} {j : Fin 3} {a b : ℝ}, Periodic e 1 →
      (∀ x, InjOn e (Ico x (x + 1))) → Φ.IsPiece e j a b → InjOn e (Ioo a b) := by
    intro e j a b he hei h
    refine (hei a).mono (show Ioo a b ⊆ Ico a (a + 1) from fun t ht =>
      ⟨ht.1.le, ht.2.trans_le <| not_lt.1 fun hb => ?_⟩)
    exact h.notMem (a + 1) ⟨by linarith, hb⟩ (he a ▸ h.start_mem)
  have hinjx : ∀ x, InjOn γ (Ico x (x + 1)) := by
    intro x s hs t ht hst
    have hfr : ∀ r, γ (Int.fract r) = γ r := fun r => by
      have := hper.sub_int_mul_eq ⌊r⌋ (x := r)
      rwa [mul_one, Int.self_sub_floor] at this
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 (hinj ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ ((hfr s).trans (hst.trans (hfr t).symm)))
    have : z = 0 := Int.abs_lt_one_iff.1 (by
      exact_mod_cast (show |(z : ℝ)| < 1 by
        rw [← hz, abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]))
    rw [this, Int.cast_zero] at hz
    linarith
  have hmeet : ∀ {j} (hj : j ≠ 0) {p q : ℝ}, Φ.IsPiece (k ∘ g) j p q →
      HasWinding (W j hj) (k ∘ g) p q 0 → ∀ t₁ t₂ n, 2 ≤ |n| → Φ.IsPiece γ j t₁ t₂ →
      HasWinding (W j hj) γ t₁ t₂ n → (γ '' Ioo t₁ t₂ ∩ (k ∘ g) '' Ioo p q).Nonempty := by
    intro j hj p q hpq h0 t₁ t₂ n hn hpiece hturn
    have hGc := (hG j hj).comp hFc.continuousOn hpq.mapsTo
    obtain ⟨φ, hφ, h1⟩ := exists_real_lift hpq.lt.le hGc.fst
    obtain ⟨ψ, hψ, h2⟩ := exists_real_lift hpq.lt.le hGc.snd
    set θ : ℝ → ℂ := fun t => ⟨φ t, ψ t⟩
    have hθ : ContinuousOn θ (Icc p q) :=
      Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hφ.prodMk hψ)
    have hθG : ∀ t ∈ Icc p q, G j hj ((k ∘ g) t) =
        (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im)) := fun t ht =>
      Prod.ext (h1 t ht) (h2 t ht)
    have hb := Φ.natAbs_winding_le_encard_inter_add_one (hG j hj) (hG1 j hj) (hGi j hj) (hR j hj)
      (hR0 j hj) (hWR j hj) (X.blocks.isCoprime j) hpq (hone hperk hi hpq) h0 hθ hθG
      (hess j hj _ (hG j hj) (hG1 j hj) (hGi j hj) (hGu j hj) (hGD j hj) (k ∘ g) p q hpq
        hFc.continuousOn (hone hperk hi hpq) (fun t _ => hkE (g t)) θ hθ hθG)
      hpiece (hone hper hinjx hpiece) hturn
    rw [inter_comm, nonempty_iff_ne_empty]
    intro hem
    rw [hem, encard_empty, zero_add, ← Nat.cast_one, Nat.cast_le] at hb
    rw [Int.abs_eq_natAbs] at hn
    omega
  exact ⟨k ∘ g, ν j, ν (j + 1), ν j', ν (j' + 1), i, i', W i hi0, W i' hi0',
    range_subset_iff.2 fun t => hkE _, hi0, hi0', hW i hi0, hW i' hi0', hdisj, hmeet hi0 hp ht,
    hmeet hi0' hp' ht'⟩

end LevelBlocks

end Manifold3.SeifertIsotopy

end
