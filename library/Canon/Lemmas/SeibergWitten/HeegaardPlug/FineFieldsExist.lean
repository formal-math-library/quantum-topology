/-
Fine fields exist, with their static fields and directions.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExists
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayBarrier
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallShort
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedDirection

/-!
# Fine fields exist

There are handles with long rays, with a rate that is as large as one likes. So there are fields
that have all properties of fine fields. They have static fields for all generators, and the
directions of the spinors can be turned until they are constant on the handles.

## Main results

* `SeibergWitten.HeegaardPlug.HoldsForFineFields.eventually_exists`: fine fields.
* `SeibergWitten.HeegaardPlug.IsAligning.holds_isStill`: static fields.
* `SeibergWitten.HeegaardPlug.IsThinning.exists_forall_isFitting`: directions.
-/

open Filter Manifold Set Topology
open SeibergWitten.VortexSurface (IsUnitHomotopic)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section

variable {w d : ℝ}

/-- **Handles with a long ray** exist. -/
theorem exists_hasLongRay (hw : 0 < w) {ε l : ℝ} (hε : 0 < ε) (hl : 9 ≤ l) (d : ℝ) :
    ∃ (H : Handle w d) (a₀ a₁ b₁ : ℝ), H.HasLongRay l a₀ a₁ b₁ ∧ H.tubeWidth = 1 / 2 ∧
      ∀ t, deriv H.speed t ≤ ε * H.rate t := by
  obtain ⟨H, h1, h2, a, ha, h3, h4, h5⟩ :=
    exists_handle (s := 3 * l + 1) d hw hε (by linarith)
  exact ⟨H, a, a + 2 * l, a + 2 * l + 1, ⟨ha, hl, le_rfl, lt_add_one _, by linarith, h4,
    fun t ht => h5 t (by linarith)⟩, h1, h2⟩

/-- **High barriers** on a long ray. -/
theorem Handle.HasLongRay.exists_isRaised {H : Handle w d} {l a₀ a₁ b₁ : ℝ}
    (h : H.HasLongRay l a₀ a₁ b₁) (α : ℝ) :
    ∃ H', H.IsRaised H' a₁ b₁ ∧ α ≤ ∫ t in a₁..b₁, H'.rate t := by
  have h1 := h.nine_le
  have h2 := h.one_le
  have h3 := h.add_le
  obtain ⟨H', h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := H.exists_barrier (a := a₁)
    (b := b₁) (by linarith) h.lt (by linarith [h.add_le_tubeLength])
    (fun t ht => h.speed_eq t (by linarith [ht.1]))
    (fun t ht => (h.rate_eq_of_le t (by linarith [ht.2])).ge) α one_pos
  refine ⟨H', ⟨h4, h5, h6, h7, h8, h9, h10, h11, fun p hp => h13 p fun h => absurd h hp,
    fun p hp hm h₁ h₂ => ?_⟩, h12⟩
  by_cases h15 : p.1.re ∈ Icc a₁ b₁
  · obtain hp | hp := hp
    · have h16 : ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 := hp
      nlinarith [p.1.re_le_norm, h15.1, sq_nonneg p.2]
    · exact h14 (spacePoint p) h15 hp.2.1 hp.2.2 h₁ h₂
  · have h16 : H'.field (spacePoint p) = H.field (spacePoint p) := by
      refine ExactField.field_eq_of_eventually (E := H'.toExactField) (G := H.toExactField) ?_
        fun k => by rw [h4]
      have h17 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 3) => x 0) (spacePoint p) := by
        fun_prop
      filter_upwards [h17.preimage_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds h15)] with x hx
      exact h13 x fun h => absurd h hx
    rw [h16] at h₁ h₂
    exact H.eq_zero_of_field hp hm h₁ h₂

end

section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}
  {Q : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, ℝ →
    AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}
  {R : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ},
    AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}

/-- **Fine fields exist**, if there are aligned fields with barriers for all handles. -/
theorem HoldsForFineFields.eventually_exists (h : HoldsForFineFields F w A P ν ε δ Q) (hw : 0 < w)
    (hR : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ δ₁ in 𝓝[>] 0, ∀ d > 0, ∀ H : Handle w d, ∀ᶠ n in atTop,
      ∀ H' : Handle w d, H'.stretch = H.stretch → H'.radius = H.radius → H'.core = H.core →
        ∃ᶠ B in atTop, ∃ ℓ > 0, ∃ κ > 0, ∃ k > 0, ∀ C, ∀ᶠ μ in 𝓝[>] (0 : ℝ),
          ∃ N : AlignedField (F n) (A n) H' P ν (ε n) (δ n) μ B,
            N.HasBarrier r δ₁ ℓ (F 0).scale (Sum.elim (F 0).lower (F 0).upper) κ (k * μ) C ∧
              R N) :
    ∀ᶠ n in atTop, ∃ (d : ℝ) (H : Handle w d) (μ B η : ℝ)
      (N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B), 0 < η ∧ 0 < μ ∧ R N ∧ Q η N := by
  obtain ⟨r, h, hR⟩ := (Eventually.and h hR).exists
  obtain ⟨δ₁, ⟨l₀, d₀, ε₀, hε₀, h⟩, hR⟩ := (h.and hR).exists
  have hd : 0 < max d₀ 1 := lt_max_of_lt_right one_pos
  obtain ⟨H, a₀, a₁, b₁, hH, hHw, hHs⟩ :=
    exists_hasLongRay hw hε₀ (le_max_right l₀ 9) (max d₀ 1)
  filter_upwards [h _ _ H a₀ a₁ b₁ (le_max_left _ _) (le_max_left _ _) hH hHw hHs,
    hR _ hd H] with n h1 h2
  obtain ⟨α, h3⟩ := h1.exists
  obtain ⟨H', hH', hα⟩ := hH.exists_isRaised α
  obtain ⟨B, ⟨ℓ, hℓ, κ, hκ, k, hk, h4⟩, h5⟩ :=
    ((h2 H' hH'.stretch_eq hH'.radius_eq hH'.core_eq).and_eventually (h3 H' hH' hα)).exists
  obtain ⟨η, h5, hη⟩ := ((h5 ℓ hℓ κ hκ k hk).and self_mem_nhdsWithin).exists
  obtain ⟨C, h5⟩ := h5.exists
  obtain ⟨μ, ⟨h6, N, hN, hRN⟩, hμ⟩ := ((h5.and (h4 C)).and self_mem_nhdsWithin).exists
  exact ⟨_, H', μ, B, η, N, hη, hμ, hRN, h6 N hN⟩

/-- **Static fields** exist for all generators. -/
theorem IsAligning.holds_isStill [RiemannSurface S] [CompactSpace S] [Nonempty S] [T2Space M]
    [CompactSpace M] {δ₀ : ℝ} (hA : IsAligning F w A P ν ε δ δ₀) (hD : IsPlugDiagram a b c T)
    (hw : 0 < w) {J : Type*} [Finite J] {x : J → SymmetricProductSpace S g}
    (hx : ∀ j, x j ∈ HeegaardFloer.torus (range ∘ a) ∩ HeegaardFloer.torus (range ∘ b))
    {x' : J → Fin g ⊕ Fin g → ℝ} (hx' : ∀ i j, P j (x' i j) ∈ SymmetricProductSpace.points (x i)) :
    HoldsForFineFields F w A P ν ε δ fun η N =>
      ∃ G : J → ExactField o, ∀ i, N.IsStill η (x' i) (G i) := by
  suffices h : HoldsForFineFields F w A P ν ε δ fun η N => ∀ i, ∃ G, N.IsStill η (x' i) G from
    h.mono fun η N _ h => ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩
  refine .finite_forall fun i => ?_
  obtain ⟨d₀, h⟩ := exists_isStill (o := o) (ι := ι) (L := L) hD (hx i) hw hA.pos
    (fun j => ⟨hA.isCollar j, hA.isSqueeze j⟩) (hx' i) one_pos one_pos
  refine .of_isFlat ⟨0, d₀, 1, one_pos, fun l d H a₀ a₁ b₁ _ hd _ _ _ => ?_⟩
  obtain ⟨K, h⟩ := h d hd H
  filter_upwards [hA.eventually_le] with n hn
  refine .of_forall fun α H' hH' _ => ?_
  filter_upwards [eventually_ge_atTop (H.radius (d + 1) + 1)] with B hB
  obtain ⟨η₁, hη₁, h⟩ := h H' hH'.stretch_eq hH'.radius_eq (thin n) (F n) (A n) (ε n) (δ n) B
    ⟨hA.pos_right n, hn⟩ hB
  filter_upwards [Ioc_mem_nhdsGT hη₁] with η hη
  filter_upwards [h η hη] with μ h N _ using (h N).1

end

/-- **Every direction** can be turned, once for all fine fields, until it is constant on the handles
and standard near the short orbit. The tube about the short orbit has to be a part of a larger one.
-/
theorem IsThinning.exists_forall_isFitting {M : Type} {S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} (hF : IsThinning F) {r : ℝ} (h0 : 0 < r)
    (hr : ∀ n, r < (F n).short.radius) {m : M → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    ∃ (h : M → ℍ[ℝ]) (m' : M → Fin 3 → ℝ), IsUnitHomotopic h ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m' ∧ (∀ y, m' y ⬝ᵥ m' y = 1) ∧
      (∀ y, imQ (m' y) = star (h y) * imQ (m y) * h y) ∧
      (∀ y ∈ (F 0).short.image r, m' y = ![-1, 0, 0]) ∧
      ∀ (w : ℝ) (A : ℕ → Set M) (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ)
        (ε δ : ℕ → ℝ), HoldsForFineFields (fun n => (F n).shrink h0 (hr n).le) w A P ν ε δ
          fun _ N => N.IsFitting m' := by
  obtain ⟨h, m', hh, hm', hm1, hhm, h1, h2⟩ := (F 0).exists_isUnitHomotopic (hr 0) hm hm1
  refine ⟨h, m', hh, hm', hm1, hhm, h1, fun w A P ν ε δ => .of_isFlat ⟨0, 0, 1, one_pos,
    fun l d H a₀ a₁ b₁ _ _ _ _ _ => .of_forall fun n => .of_forall fun α H' _ _ =>
      .of_forall fun B => .of_forall fun η => ?_⟩⟩
  filter_upwards [h2 B] with μ h2 N hN
  refine ⟨hm1, h2 N hN, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact h1 _ ⟨p, hp, ((hF.short_eq n).2 p).symm⟩

end SeibergWitten.HeegaardPlug
