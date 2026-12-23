/-
The errors of approximate solutions that are carried from handle to handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RoomStart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedErrors

/-!
# Errors of pairs that are carried from handle to handle

The approximate solutions along a surface are at rest at late times. There their pairs may be
carried from one handle to another one. We bound the errors in the Seiberg-Witten equations.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.AreStarts.eventually_end`: the error at
  late times.
* `SeibergWitten.HeegaardPlug.AlignedField.RoomStart.exists_error_le`: the errors of pairs that are
  carried from other handles.
* `SeibergWitten.HeegaardPlug.AlignedField.RoomStart.exists_extension`: such pairs extend to the
  whole manifold.
-/

open Filter Manifold Metric Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}

omit [T2Space M] [CompactSpace M] in
/-- After the time `ρ ^ τ` the perturbation is that of the end. -/
private theorem eventually_forall_perturbation_eq
    (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ ρ in atTop, ∀ t, ρ ^ τ ≤ t →
      R.perturbation (ρ ^ 2) (-t) = ρ ^ 2 • G₁.field ∧
        R.perturbation (ρ ^ 2) t = ρ ^ 2 • G₂.field := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 hτ).bound (c := 1 / 8) (by norm_num),
    (tendsto_rpow_atTop hτ).eventually_ge_atTop 2, eventually_gt_atTop 0] with ρ h1 h2 hρ t ht
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hρ.le _)] at h1
  have h3 : Real.log (ρ ^ 2) ^ 2 + 1 ≤ t := by
    rw [Real.log_pow]
    push_cast
    linarith
  have h4 := stoppedField_of_le (F := R.field) (G := G₁) (G' := G₂) (sq_nonneg _) h3
  exact ⟨congrArg (ρ ^ 2 • ·) h4.1, congrArg (ρ ^ 2 • ·) h4.2⟩

omit [T2Space M] in
/-- **The error at late times**, where nothing moves. -/
theorem AlignedField.SolvableSurface.AreStarts.eventually_end
    {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {f : ℂ → ℝ} {ε₀ l ε' S r K τ C : ℝ}
    {σ P B : ℝ → M → ℍ[ℝ]} {A φ : ℝ → ℝ → M → ℍ[ℝ]}
    (h : R.AreStarts f ε₀ l ε' S r K τ C σ P B A φ) : ∀ᶠ ρ in atTop,
      (∃ t, R.perturbation (ρ ^ 2) t = ρ ^ 2 • G₂.field) ∧
      let E := pathError he u (fun _ => ρ ^ 2 • G₂.field) (fun _ => A ρ (ρ ^ τ))
        fun _ => φ ρ (ρ ^ τ)
      (∀ t y, ‖E t y‖ ≤ C) ∧ ∀ s, windowMean e E s ≤ C / ρ := by
  filter_upwards [h, eventually_forall_perturbation_eq R one_pos] with ρ ⟨h1, _, h2, h3⟩ h4
  rw [Real.rpow_one] at h4
  obtain ⟨T, hT, hT'⟩ : ∃ T, ρ ≤ T ∧ ρ ^ τ ≤ T := ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨⟨T, (h4 _ hT).2⟩, ?_⟩
  intro E
  have hs : (1 : ℝ) ∈ ({-1, 1} : Set ℝ) := by simp
  have h5 (t : ℝ) (ht : T < t) (t' : ℝ) :
      pathError he u (R.perturbation (ρ ^ 2)) (A ρ) (φ ρ) (1 * t) = E t' := by
    have h6 := pathError_end (he := he) (u := u) (w := R.perturbation (ρ ^ 2)) (A := A ρ) (φ := φ ρ)
      (S := T) (v := 0) (m := 0) (χ := 0) (fun s hs t ht => ⟨by
        rcases hs with rfl | rfl
        · rw [neg_one_mul, neg_one_mul, (h4 t (hT.trans ht)).1, (h4 _ hT).1]
        · rw [one_mul, one_mul, (h4 t (hT.trans ht)).2, (h4 _ hT).2], rfl, rfl, rfl,
        (h1 s hs t (hT'.trans ht)).1.trans (h1 s hs T hT').1.symm,
        (h1 s hs t (hT'.trans ht)).2.trans (h1 s hs T hT').2.symm⟩) hs ht t'
    rw [h6, (h1 1 hs T hT').1, (h1 1 hs T hT').2]
    simp only [one_mul, (h4 _ hT).2, E]
  refine ⟨fun t y => ?_, fun s => ?_⟩
  · rw [← h5 (T + 1) (by linarith) t]
    exact (h2 _ y).2.2
  · have h6 := windowMean_comp_add he s E 0
    have h7 : (fun t => E (s + t)) = E :=
      funext fun t => (h5 _ (lt_add_one _) _).symm.trans (h5 _ (lt_add_one _) _)
    rw [h7, add_zero] at h6
    exact h6 ▸ windowMean_end_le he hs h5 h3

omit [T2Space M] in
/-- **Fields near the exchange of two copies** that are bounded by fields near other handles. -/
theorem AlignedField.windowMean_roomCutoff_smul_le {s : FineScale w d}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {e' : Fin g ⊕ Fin g → Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he' : ∀ j, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e' j) univ)
    {i : Fin g ⊕ Fin g → Fin g ⊕ Fin g}
    (hi : ∀ j, IsFrameIdentification e (e' j) (N.exchange j (i j) (s.right + s.room)))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {D : ℝ → M → W}
    {E : Fin g ⊕ Fin g → ℝ → M → W} {C : ℝ} (hC : 0 ≤ C)
    (hD : Continuous fun p : ℝ × M => N.roomCutoff s p.2 • D p.1 p.2)
    (hE : ∀ j, Continuous fun p : ℝ × M => E j p.1 p.2)
    (h : ∀ j t p, s.roomPart p ≠ 0 → ‖D t (N.handle j p)‖ ≤ ‖E j t (N.handle (i j) p)‖)
    (hEC : ∀ j t y, ‖E j t y‖ ≤ C) : (∀ t y, ‖N.roomCutoff s y • D t y‖ ≤ C) ∧ ∀ r,
      windowMean e (fun t y => N.roomCutoff s y • D t y) r ≤ ∑ j, windowMean (e' j) (E j) r := by
  have h1 (t : ℝ) (y : M) : N.roomCutoff s y • D t y = 0 ∨ ∃ j,
      y ∈ (N.exchange j (i j) (s.right + s.room)).source ∧
        ‖N.roomCutoff s y • D t y‖ ≤ ‖E j t (N.exchange j (i j) (s.right + s.room) y)‖ := by
    obtain h0 | h0 := eq_or_ne (N.roomCutoff s y) 0
    · exact .inl (by rw [h0, zero_smul])
    obtain ⟨j, p, hp, hp0, rfl⟩ := N.exists_of_roomCutoff_ne_zero s h0
    refine .inr ⟨j, N.mem_source_exchange.2 ⟨p, hp, s.roomBox_subset
      (s.tsupport_roomPart_subset (subset_tsupport _ hp0)), rfl⟩, ?_⟩
    rw [N.exchange_handle _ hp, norm_smul, Real.norm_of_nonneg (N.roomCutoff_mem s _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (N.roomCutoff_mem s _).2).trans (h j t p hp0)
  refine ⟨fun t y => ?_, windowMean_le_of_isFrameIdentification he' he hi hD hE h1⟩
  obtain h2 | ⟨j, -, h2⟩ := h1 t y
  · rwa [h2, norm_zero]
  · exact h2.trans (hEC j t _)

/-- **The errors of carried pairs.** In the handle `j` the pair `Y`, `ψ` is that of the approximate
solutions `Λ' j` in the handle `i j`, at late times. -/
theorem AlignedField.RoomStart.exists_error_le {s : FineScale w d} {f : ℂ → ℝ} {ε₁ : ℝ}
    (hμ : 0 < μ) (hB : s.right + s.room ≤ B) (Λ : N.RoomStart s f ε₁)
    {Λ' : Fin g ⊕ Fin g → N.RoomStart s f ε₁}
    {i : Fin g ⊕ Fin g → Fin g ⊕ Fin g} (hi : ∀ j, (i j).isLeft = j.isLeft)
    (hn : ∀ j, direction (Λ' j).he (Λ' j).u (N.handle (i j) 0) =
      direction Λ.he Λ.u (N.handle j 0)) :
    ∃ C : ℝ, ∀ᶠ ρ in atTop, ∀ {Y ψ : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Y →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → (∀ j, ∀ p ∈ s.roomBox,
        Y (N.handle j p) = (Λ' j).A ρ (ρ ^ (Λ' j).τ) (N.handle (i j) p) ∧
        ψ (N.handle j p) = (Λ' j).φ ρ (ρ ^ (Λ' j).τ) (N.handle (i j) p)) →
      let E (t : ℝ) (y : M) := N.roomCutoff s y • pathError Λ.he Λ.u (fun _ => ρ ^ 2 • N.field)
        (fun _ => Y) (fun _ => ψ) t y
      (∀ t y, ‖E t y‖ ≤ C) ∧ ∀ t, windowMean Λ.e E t ≤ C / ρ := by
  refine ⟨∑ j, |(Λ' j).C|, ?_⟩
  filter_upwards [eventually_all.2 fun j => (Λ' j).areStarts.eventually_end,
    eventually_all.2 fun j => (Λ' j).areStarts, eventually_gt_atTop 0]
    with ρ h1 h2 hρ Y ψ hY hψ h3 E
  have hdir (Λ : N.RoomStart s f ε₁) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction Λ.he Λ.u) :=
    contMDiff_direction Λ.he Λ.u Λ.isSection.isCurveSetting.contMDiff_field
      Λ.isSection.isCurveSetting.field_ne_zero
  have h4 (j) (p : EuclideanSpace ℝ (Fin 3)) (hp : s.roomPart p ≠ 0) (t : ℝ) :
      pathError Λ.he Λ.u (fun _ => ρ ^ 2 • N.field) (fun _ => Y) (fun _ => ψ) t (N.handle j p) =
        pathError (Λ' j).he (Λ' j).u (fun _ => ρ ^ 2 • (Λ' j).G₂.field)
          (fun _ => (Λ' j).A ρ (ρ ^ (Λ' j).τ)) (fun _ => (Λ' j).φ ρ (ρ ^ (Λ' j).τ)) t
            (N.handle (i j) p) := by
    have hp1 : p ∈ s.roomBox := s.tsupport_roomPart_subset (subset_tsupport _ hp)
    have hp2 := s.roomBox_subset hp1
    have hp3 : p ∈ ball 0 B := ball_subset_ball hB hp2
    have hs (j) : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
    have k1 : ρ ^ 2 • N.field (N.handle j p) = ρ ^ 2 • (Λ' j).G₂.field (N.handle (i j) p) := by
      obtain ⟨t₀, ht₀⟩ := (h1 j).1
      have k3 : spacePoint (⟨p 0, p 1⟩, p 2) = p := by
        ext k
        fin_cases k <;> rfl
      have k4 := ((Λ' j).hasRoom.eventually_eq (i j) (⟨p 0, p 1⟩, p 2)
        ⟨by linarith [hp1.1.1], by linarith [hp1.1.2]⟩ (hp1.2.trans (by norm_num))).self_of_nhds.1
      rw [k3] at k4
      have k5 : (zeroSign (i j) : ℝ) = zeroSign j := by
        have := hi j
        revert this
        cases i j <;> cases j <;> simp [zeroSign]
      have k6 := (Λ' j).surface.isMovingField.stoppedField_mem (convex_singleton _)
        isClosed_singleton k4 (sq_nonneg (Real.log (ρ ^ 2))) t₀
      rw [(N.isScaled j).field_apply p hp3, ← k5, ← (N.isScaled (i j)).field_apply p hp3, ← k6]
      exact congrFun ht₀ _
    have k2 {f f' : M → ℍ[ℝ]} (hf : ∀ᶠ q in 𝓝 p, f (N.handle j q) = f' (N.handle (i j) q)) :
        ∀ᶠ q : ℝ × M in 𝓝 (t, N.handle j p),
          f q.2 = f' (N.exchange j (i j) (s.right + s.room) q.2) := by
      have k3 : Tendsto (fun q : ℝ × M => q.2) (𝓝 (t, N.handle j p)) (𝓝 (N.handle j p)) :=
        continuousAt_snd
      have k4 : N.handle j p ∈ (N.handle j).target := (N.handle j).map_source (hs j ▸ hp3)
      filter_upwards [k3.eventually ((N.handle j).open_target.mem_nhds k4),
        k3.eventually (((N.handle j).tendsto_symm (hs j ▸ hp3)).eventually hf)] with q hq k5
      rwa [(N.handle j).right_inv hq] at k5
    have k3 : ∀ᶠ q in 𝓝 p, Y (N.handle j q) = (Λ' j).A ρ (ρ ^ (Λ' j).τ) (N.handle (i j) q) ∧
        ψ (N.handle j q) = (Λ' j).φ ρ (ρ ^ (Λ' j).τ) (N.handle (i j) q) :=
      (s.contDiff_roomPart.continuous.continuousAt.eventually_ne hp).mono fun q hq =>
        h3 j q (s.tsupport_roomPart_subset (subset_tsupport _ hq))
    have k4 := pathError_eq_of_isFrameIdentification (t := t) (A' := fun _ => Y) (φ' := fun _ => ψ)
      (w := fun _ => ρ ^ 2 • (Λ' j).G₂.field) (w' := fun _ => ρ ^ 2 • N.field)
      (A := fun _ => (Λ' j).A ρ (ρ ^ (Λ' j).τ)) (φ := fun _ => (Λ' j).φ ρ (ρ ^ (Λ' j).τ))
      (Λ.isFrameIdentification (Λ' j) hμ hB j (i j))
      (N.mem_source_exchange.2 ⟨p, hp3, hp2, rfl⟩) (fun y hy => by
        obtain ⟨q, hq, -, rfl⟩ := N.mem_source_exchange.1 hy
        rw [N.exchange_handle _ hq]
        exact Λ.direction_eq (Λ' j) (hn j).symm hq) (by rw [N.exchange_handle _ hp3]; exact k1)
      (k2 (k3.mono fun q hq => hq.1)) (k2 (k3.mono fun q hq => hq.2))
    rwa [N.exchange_handle _ hp3] at k4
  have h5 (j) : Continuous fun p : ℝ × M => pathError (Λ' j).he (Λ' j).u
      (fun _ => ρ ^ 2 • (Λ' j).G₂.field) (fun _ => (Λ' j).A ρ (ρ ^ (Λ' j).τ))
        (fun _ => (Λ' j).φ ρ (ρ ^ (Λ' j).τ)) p.1 p.2 :=
    continuous_pathError (hdir _)
      (((Λ' j).G₂.contMDiff.continuous.comp continuous_snd).const_smul _)
      ((h2 j).2.1.contMDiff_form.comp (contMDiff_const.prodMk contMDiff_snd))
      ((h2 j).2.1.contMDiff_spinor.comp (contMDiff_const.prodMk contMDiff_snd))
  have h6 : Continuous fun p : ℝ × M => N.roomCutoff s p.2 • pathError Λ.he Λ.u
      (fun _ => ρ ^ 2 • N.field) (fun _ => Y) (fun _ => ψ) p.1 p.2 :=
    ((N.contMDiff_roomCutoff s hB).continuous.comp continuous_snd).smul
      (continuous_pathError (hdir _) ((N.contMDiff.continuous.comp continuous_snd).const_smul _)
        (hY.comp contMDiff_snd) (hψ.comp contMDiff_snd))
  have h7 (j) : |(Λ' j).C| ≤ ∑ j, |(Λ' j).C| :=
    Finset.single_le_sum (f := fun j => |(Λ' j).C|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  obtain ⟨h8, h9⟩ := N.windowMean_roomCutoff_smul_le (s := s) Λ.he (fun j => (Λ' j).he)
    (fun j => Λ.isFrameIdentification (Λ' j) hμ hB j (i j))
    (Finset.sum_nonneg fun j _ => abs_nonneg _) h6 h5
    (fun j t p hp => (congrArg norm (h4 j p hp t)).le) fun j t y =>
      (((h1 j).2.1 t y).trans (le_abs_self _)).trans (h7 j)
  refine ⟨h8, fun t => (h9 t).trans ?_⟩
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun j _ => ((h1 j).2.2 t).trans (by gcongr; exact le_abs_self _)

/-- **Carried pairs extend** to smooth pairs on the whole manifold. -/
theorem AlignedField.RoomStart.exists_extension {s : FineScale w d} {f : ℂ → ℝ} {ε₁ : ℝ}
    (hμ : 0 < μ) (hB : s.right + s.room ≤ B) (Λ : Fin g ⊕ Fin g → N.RoomStart s f ε₁)
    (i : Fin g ⊕ Fin g → Fin g ⊕ Fin g) :
    ∃ (Y ψ : ℝ → M → ℍ[ℝ]) (C : ℝ), (∀ ρ j, ∀ p ∈ s.roomBox,
        Y ρ (N.handle j p) = (Λ j).A ρ (ρ ^ (Λ j).τ) (N.handle (i j) p) ∧
        ψ ρ (N.handle j p) = (Λ j).φ ρ (ρ ^ (Λ j).τ) (N.handle (i j) p)) ∧
      ∀ᶠ ρ in atTop, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (Y ρ) ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (ψ ρ) ∧ ∀ y, ‖Y ρ y‖ ≤ C * ρ ∧ ‖ψ ρ y‖ ≤ C * ρ := by
  let J (j) := N.exchange j (i j) (s.right + s.room)
  have hs (j) : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
  have hK : IsCompact s.roomBox := by
    refine isCompact_of_isClosed_isBounded ?_ (isBounded_ball.subset s.roomBox_subset)
    exact (isClosed_Icc.preimage
      (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0)).inter
        (isClosed_Iic.preimage
          (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 ^ 2 + p 2 ^ 2))
  have hKB : s.roomBox ⊆ ball 0 B := s.roomBox_subset.trans (ball_subset_ball hB)
  have h1 (j) : ∃ χ : C^∞⟮𝓡 3, M; 𝓘(ℝ), ℝ⟯, (∀ᶠ x in 𝓝ˢ (J j).sourceᶜ, χ x = 0) ∧
      (∀ᶠ x in 𝓝ˢ (N.handle j '' s.roomBox), χ x = 1) ∧ ∀ x, χ x ∈ Icc 0 1 := by
    refine exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (J j).open_source.isClosed_compl
      (hK.image_of_continuousOn ((N.handle j).continuousOn.mono (hs j ▸ hKB))).isClosed ?_
    rw [disjoint_compl_left_iff_subset]
    rintro _ ⟨p, hp, rfl⟩
    exact N.mem_source_exchange.2 ⟨p, hKB hp, s.roomBox_subset hp, rfl⟩
  choose χ hχ0 hχ1 hχ using h1
  let L (A : Fin g ⊕ Fin g → M → ℍ[ℝ]) (y : M) : ℍ[ℝ] := ∑ j, χ j y • A j (J j y)
  have h2 (A : Fin g ⊕ Fin g → M → ℍ[ℝ]) (j) (p) (hp : p ∈ s.roomBox) :
      L A (N.handle j p) = A j (N.handle (i j) p) := by
    refine (Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)).trans ?_
    · rw [(hχ0 k).self_of_nhdsSet _ fun h => ?_, zero_smul]
      obtain ⟨q, hq, -, h'⟩ := N.mem_source_exchange.1 h
      exact disjoint_left.1 (N.disjoint hk) (.inl ((N.handle k).map_source (hs k ▸ hq)))
        (h' ▸ .inl ((N.handle j).map_source (hs j ▸ hKB hp)))
    · rw [(hχ1 j).self_of_nhdsSet _ (mem_image_of_mem _ hp), one_smul, N.exchange_handle _ (hKB hp)]
  have h3 {A : Fin g ⊕ Fin g → M → ℍ[ℝ]} (hA : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A j)) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (L A) := by
    refine contMDiff_finsetSum fun j _ => FarTopology.InstantonClosed.contMDiff_piece
      ((Λ j).isFrameIdentification (Λ j) hμ hB j (i j)).contMDiffOn (χ j).contMDiff
        (fun x hx => by_contra fun h => ?_) (hA j)
    exact notMem_tsupport_iff_eventuallyEq.2 ((hχ0 j).filter_mono (nhds_le_nhdsSet h)) hx
  have h4 {A : Fin g ⊕ Fin g → M → ℍ[ℝ]} {C : Fin g ⊕ Fin g → ℝ} (hA : ∀ j y, ‖A j y‖ ≤ C j)
      (y : M) : ‖L A y‖ ≤ ∑ j, C j :=
    norm_sum_le_of_le _ fun j _ => by
      rw [norm_smul, Real.norm_of_nonneg (hχ j y).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ j y).2).trans (hA j _)
  refine ⟨fun ρ => L fun j => (Λ j).A ρ (ρ ^ (Λ j).τ), fun ρ => L fun j => (Λ j).φ ρ (ρ ^ (Λ j).τ),
    ∑ j, (Λ j).C, fun ρ j p hp => ⟨h2 _ j p hp, h2 _ j p hp⟩, ?_⟩
  filter_upwards [eventually_all.2 fun j => (Λ j).areStarts] with ρ h5
  refine ⟨h3 fun j => ?_, h3 fun j => ?_, fun y => ?_⟩
  · exact (h5 j).2.1.contMDiff_form.comp (contMDiff_const.prodMk contMDiff_id)
  · exact (h5 j).2.1.contMDiff_spinor.comp (contMDiff_const.prodMk contMDiff_id)
  · rw [Finset.sum_mul]
    exact ⟨h4 (fun j y => ((h5 j).2.2.1 _ y).1) y, h4 (fun j y => ((h5 j).2.2.1 _ y).2.1) y⟩

end SeibergWitten.HeegaardPlug
