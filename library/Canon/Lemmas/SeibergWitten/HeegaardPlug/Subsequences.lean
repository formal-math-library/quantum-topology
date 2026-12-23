/-
Subsequences of the sequences of solutions on a manifold with a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Visible
import Canon.Lemmas.SeibergWitten.LargeField.SlabDerivative

/-!
# Subsequences and moved times

For the subsequences of a sequence of solutions on a manifold with a plug, and after the times are
moved, the same holds as for the sequence. The members of a sequence of fields of the plug may be
exchanged, because they have the same lines.

## Main results

* `SeibergWitten.HeegaardPlug.IsPlugSequence.comp`, `SeibergWitten.HeegaardPlug.HasLimit.comp`:
  subsequences.
* `SeibergWitten.HeegaardPlug.IsPlugSequence.shift`: moved times.
* `SeibergWitten.HeegaardPlug.IsPlugSequence.exists_energy_eq`: the energy up to a time.
* `SeibergWitten.HeegaardPlug.IsThinning.isNearLabel_iff`,
  `SeibergWitten.HeegaardPlug.IsThinning.hasLimit_iff`: other members of the sequence of fields.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {φ : ℕ → ℕ}

/-! ### The fields -/

namespace IsThinning

theorem short_toFun_eq (h : IsThinning F) (n : ℕ) : (F n).short.toFun = (F 0).short.toFun :=
  funext (h.short_eq n).2

theorem visible_eq (h : IsThinning F) (n : ℕ) : (F n).visible = (F 0).visible := by
  simp only [PlugField.visible, VortexLine.LinearTube.image, h.page_eq n, h.back_eq n,
    (h.short_eq n).1, h.short_toFun_eq n]

theorem screen_eq (h : IsThinning F) (n : ℕ) : (F n).screen = (F 0).screen := by
  simp only [PlugField.screen, PlugField.slab, PlugField.slice, h.winding_eq n, (h.short_eq n).1,
    h.short_toFun_eq n]

theorem tubeMap_eq (h : IsThinning F) (n : ℕ) : (F n).tubeMap = (F 0).tubeMap := by
  funext q
  simp only [PlugField.tubeMap, h.rotation_eq n, h.short_toFun_eq n]

theorem pageMap_eq (h : IsThinning F) (n : ℕ) : (F n).pageMap = (F 0).pageMap := by
  rw [PlugField.pageMap, h.height_eq n, h.page_eq n, PlugField.pageMap]

theorem backMap_eq (h : IsThinning F) (n : ℕ) : (F n).backMap = (F 0).backMap := by
  rw [PlugField.backMap, h.backHeight_eq n, h.back_eq n, PlugField.backMap]

/-- Small numbers are the same for all fields. -/
theorem isFine_iff (h : IsThinning F) (n : ℕ) {ε : ℝ} : (F n).IsFine ε ↔ (F 0).IsFine ε := by
  have h1 (m n : ℕ) (hF : (F m).IsFine ε) : (F n).IsFine ε := by
    refine { hF with mem_short := fun x hx => ?_ }
    have h2 := hF.mem_short x (by rwa [h.winding_eq m, ← h.winding_eq n])
    simp only [VortexLine.LinearTube.image, (h.short_eq m).1, h.short_toFun_eq m] at h2
    simpa only [VortexLine.LinearTube.image, (h.short_eq n).1, h.short_toFun_eq n] using h2
  exact ⟨h1 n 0, h1 0 n⟩

/-- A subsequence of the fields. -/
theorem comp (h : IsThinning F) (hφ : StrictMono φ) : IsThinning fun n => F (φ n) where
  form_eq n := (h.form_eq _).trans (h.form_eq _).symm
  page_eq n := (h.page_eq _).trans (h.page_eq _).symm
  height_eq n := (h.height_eq _).trans (h.height_eq _).symm
  back_eq n := (h.back_eq _).trans (h.back_eq _).symm
  backHeight_eq n := (h.backHeight_eq _).trans (h.backHeight_eq _).symm
  winding_eq n := (h.winding_eq _).trans (h.winding_eq _).symm
  short_eq n := ⟨(h.short_eq _).1.trans (h.short_eq _).1.symm,
    fun p => ((h.short_eq _).2 p).trans ((h.short_eq _).2 p).symm⟩
  eventually_notMem q hq :=
    hφ.tendsto_atTop.eventually (h.eventually_notMem q (h.page_eq (φ 0) ▸ hq))
  exists_frame_eq x hx := by
    obtain ⟨N, hN⟩ := h.exists_frame_eq x (h.visible_eq (φ 0) ▸ hx : x ∈ (F 0).visible)
    refine ⟨N, hN.mono fun y hy n hn k => ?_⟩
    exact (hy _ (hn.trans hφ.le_apply) k).trans (hy _ hφ.le_apply k).symm
  eventually_notMem_handles x hx := (hφ.tendsto_atTop.prodMap tendsto_id).eventually
    (h.eventually_notMem_handles x (h.visible_eq (φ 0) ▸ hx : x ∈ (F 0).visible))
  handles_subset n := by
    rw [h.winding_eq]
    exact h.handles_subset _
  eventually_handles ε hε := by
    rw [h.winding_eq]
    exact hφ.tendsto_atTop.eventually (h.eventually_handles ε hε)

end IsThinning

/-! ### The paths -/

section Paths

variable {P : PathSequence o} {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞} {ε : ℝ}
  {x : SymmetricProductSpace S g} {k : ℕ}

/-- A subsequence has the same limit. -/
theorem HasLimit.comp {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
    (h : HasLimit P F N B E) (hφ : StrictMono φ) : HasLimit (P.comp hφ) F N B E where
  page q hq := .comp (hφ := strictMono_id) (h.page q hq) hφ hφ .rfl
  back q hq := .comp (hφ := strictMono_id) (h.back q hq) hφ hφ .rfl
  short q hq := .comp (hφ := strictMono_id) (h.short q hq) hφ hφ .rfl

/-- The limits are the same for all fields. -/
theorem IsThinning.hasLimit_iff (h : IsThinning F) (n : ℕ) :
    HasLimit P (F n) N B E ↔ HasLimit P (F 0) N B E := by
  have h1 (m n : ℕ) (hF : HasLimit P (F m) N B E) : HasLimit P (F n) N B E := by
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
    · rw [h.pageMap_eq, ← h.pageMap_eq m]
      exact hF.page q (by rwa [h.page_eq, ← h.page_eq n])
    · rw [h.backMap_eq, ← h.backMap_eq m]
      exact hF.back q (by rwa [h.back_eq, ← h.back_eq n])
    · rw [h.tubeMap_eq, ← h.tubeMap_eq m]
      exact hF.short q (by rwa [(h.short_eq m).1, ← (h.short_eq n).1])
  exact ⟨h1 n 0, h1 0 n⟩

/-- The generators are the same for all fields. -/
theorem IsThinning.isNearLabel_iff (h : IsThinning F) (n : ℕ) {m : ℕ} {s : ℝ} :
    IsNearLabel P (F n) ε x k m s ↔ IsNearLabel P (F 0) ε x k m s := by
  have h1 (i j : ℕ) (hF : IsNearLabel P (F i) ε x k m s) : IsNearLabel P (F j) ε x k m s := by
    refine ⟨fun t ht y hy h0 hx => ?_, ?_, ?_⟩
    · refine hF.notMem t ht y ?_ ?_ fun p hp q hq t' ht' => ?_
      · rwa [h.screen_eq, ← h.screen_eq j]
      · rwa [h.winding_eq, ← h.winding_eq j]
      · rw [h.page_eq, ← h.page_eq j]
        exact hx p hp q hq t' ht'
    · rw [h.page_eq, ← h.page_eq i]
      exact hF.integral_page
    · have h2 := hF.integral_short
      rw [(h.short_eq i).1, h.short_toFun_eq i] at h2
      rwa [(h.short_eq j).1, h.short_toFun_eq j]
  exact ⟨h1 n 0, h1 0 n⟩

/-- A subsequence of paths near a generator. -/
theorem isNearLabel_comp_iff {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
    {hφ : StrictMono φ} {n : ℕ} {s : ℝ} :
    IsNearLabel (P.comp hφ) F ε x k n s ↔ IsNearLabel P F ε x k (φ n) s :=
  ⟨fun h => ⟨h.notMem, h.integral_page, h.integral_short⟩,
    fun h => ⟨h.notMem, h.integral_page, h.integral_short⟩⟩

/-- Paths whose times are moved by zero. -/
theorem PathSequence.shift_zero (P : PathSequence o) : P.shift 0 = P := by
  cases P
  simp [PathSequence.shift, raise]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The density of a moved form. -/
theorem discDensity_comp_raise (τ : ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ) (s : ℝ)
    (D : ℂ → ℝ × M) (z : ℂ) :
    discDensity (fun p => τ (raise s p)) D z = discDensity τ (fun z => raise s (D z)) z := by
  have h1 (v : ℂ) : pairDeriv (fun z => raise s (D z)) z v = pairDeriv D z v :=
    Prod.ext (by simp [pairDeriv, raise]) rfl
  exact congrArg (τ (raise s (D z))) (congrArg₂ (fun u v => ![u, v]) (h1 1).symm (h1 I).symm)

/-- Paths near a generator, after the times are moved. -/
theorem isNearLabel_shift_iff {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {r : ℕ → ℝ}
    {n : ℕ} {s : ℝ} : IsNearLabel (P.shift r) F ε x k n s ↔ IsNearLabel P F ε x k n (s + r n) := by
  have h1 {t : ℝ} {y : M} : (t, y) ∈ (P.shift r).smallSet n ↔ (t + r n, y) ∈ P.smallSet n := .rfl
  have h2 (D : ℂ → ℝ × M) (w : ℂ) : discDensity ((P.shift r).form n) D w =
    discDensity (P.form n) (fun z => raise (r n) (D z)) w := discDensity_comp_raise _ _ _ _
  refine ⟨fun h => ⟨fun t ht y hy h0 hx => ?_, fun p hp => ?_, ?_⟩, fun h =>
    ⟨fun t ht y hy h0 hx => ?_, fun p hp => ?_, ?_⟩⟩
  · have h3 := h.notMem (t - r n) (by rwa [sub_sub, add_comm]) y hy h0 hx
    rwa [h1, sub_add_cancel] at h3
  · simpa only [h2, raise] using h.integral_page p hp
  · simpa only [h2, raise] using h.integral_short
  · rw [h1]
    exact h.notMem _ (by rwa [add_sub_add_right_eq_sub]) y hy h0 hx
  · simpa only [h2, raise] using h.integral_page p hp
  · simpa only [h2, raise] using h.integral_short

end Paths

/-! ### Sequences on a manifold with a plug -/

variable [MeasurableSpace M] [BorelSpace M] {P : PathSequence o} {A : ℕ → Set M} {D : ℝ}

/-- A subsequence of a sequence of solutions. -/
theorem IsPlugSequence.comp (h : IsPlugSequence F A D P) (hφ : StrictMono φ) :
    IsPlugSequence (fun n => F (φ n)) (fun n => A (φ n)) D (P.comp hφ) where
  isThinning := h.isThinning.comp hφ
  field_eq n := h.field_eq _
  isClosed n := h.isClosed _
  handles_subset n := h.handles_subset _
  eventually_notMem x hx := by
    rw [h.isThinning.visible_eq] at hx
    exact (hφ.tendsto_atTop.prodMap tendsto_id).eventually (h.eventually_notMem x hx)
  eventually_time ε hε := by
    rw [h.isThinning.winding_eq]
    exact hφ.tendsto_atTop.eventually (h.eventually_time ε hε)
  isPathOn n := h.isPathOn _

/-- A subsequence of a sequence that leaves a generator. -/
theorem IsLevelSequence.comp {ε : ℝ} {x : SymmetricProductSpace S g} {k : ℕ}
    (h : IsLevelSequence F A D P ε x k) (hφ : StrictMono φ) :
    IsLevelSequence (fun n => F (φ n)) (fun n => A (φ n)) D (P.comp hφ) ε x k where
  toIsPlugSequence := h.toIsPlugSequence.comp hφ
  isFine := (h.isThinning.isFine_iff _).2 h.isFine
  mem_torus := h.mem_torus
  lt := h.lt
  exists_isNearLabel := by
    obtain ⟨ρ, hρ, h1⟩ := h.exists_isNearLabel
    refine ⟨ρ ∘ φ, hρ.comp hφ.tendsto_atTop, ?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually h1] with n hn s hs
    exact (h.isThinning.isNearLabel_iff _).2 (isNearLabel_comp_iff.2 (hn s hs))

/-- The energy of moved paths. -/
theorem PathSequence.energy_shift (a : ℕ → ℝ) (n : ℕ) (s t : ℝ) (U : Set M) :
    (P.shift a).energy n s t U = P.energy n (s + a n) (t + a n) U := by
  refine congrArg (· / P.strength n) (Eq.trans ?_ (intervalIntegral.integral_comp_add_right _ _))
  refine intervalIntegral.integral_congr fun t _ => integral_congr_ae (.of_forall fun y => ?_)
  have h1 : (fun k => deriv (fun s => (P.path n (s + a n)).1 y k) t) =
      fun k => deriv (fun s => (P.path n s).1 y k) (t + a n) :=
    funext fun k => deriv_comp_add_const (fun s => (P.path n s).1 y k) _ t
  exact congrArg₂ (fun u v => ‖SeibergWitten.imQ u‖ ^ 2 + P.strength n * ‖v‖ ^ 2) h1
    (deriv_comp_add_const (fun s => (P.path n s).2 y) (a n) t)

variable [CompactSpace M]

/-- **The energy up to a time**: it grows, and is at most `D`. -/
theorem IsPlugSequence.exists_energy_eq (h : IsPlugSequence F A D P) {n : ℕ}
    (hn : 0 < P.strength n) : ∃ e : ℝ → ℝ, Monotone e ∧ (∀ s, e s ∈ Icc 0 D) ∧
      ∀ s t, P.energy n s t (A n)ᶜ = e t - e s := by
  set f : ℝ × M → ℝ := fun p => ‖SeibergWitten.imQ fun k =>
    deriv (fun s => (P.path n s).1 p.2 k) p.1‖ ^ 2 +
      P.strength n * ‖deriv (fun s => (P.path n s).2 p.2) p.1‖ ^ 2
  have hf0 (p : ℝ × M) : 0 ≤ f p := by positivity
  set g : ℝ → ℝ := fun t => ∫ y in (A n)ᶜ, f (t, y) ∂frameVolume (P.field n).frame
  have hg0 (t : ℝ) : 0 ≤ g t := integral_nonneg fun _ => hf0 _
  have hg : Continuous g := by
    obtain hA | ⟨y, hy⟩ := (A n)ᶜ.eq_empty_or_nonempty
    · simpa [g, hA] using continuous_const
    · exact LargeField.continuous_setIntegral_frameVolume (P.field n).isFrame _
        ⟨f, LargeField.continuous_energyDensity ((h.isPathOn n 1).isPathAt 0 (by simp) y hy).smooth⟩
  have hS (S : ℝ) : ∫ t in (-S)..S, g t ≤ D * P.strength n := (h.isPathOn n S).integral_le
  have hgi : Integrable g := integrable_of_intervalIntegral_norm_bounded (D * P.strength n)
    (fun _ => (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self) tendsto_neg_atTop_atBot tendsto_id
    (.of_forall fun S => by simpa only [id, Real.norm_of_nonneg (hg0 _)] using hS S)
  have hgD : ∫ t, g t ≤ D * P.strength n :=
    le_of_tendsto (intervalIntegral_tendsto_integral hgi tendsto_neg_atTop_atBot tendsto_id)
      (.of_forall hS)
  refine ⟨fun s => (∫ t in Iic s, g t) / P.strength n, fun s t hst => ?_, fun s => ⟨?_, ?_⟩,
    fun s t => ?_⟩
  · exact div_le_div_of_nonneg_right (setIntegral_mono_set hgi.integrableOn (ae_of_all _ hg0)
      (Iic_subset_Iic.2 hst).eventuallyLE) hn.le
  · exact div_nonneg (integral_nonneg hg0) hn.le
  · exact (div_le_iff₀ hn).2 ((setIntegral_le_integral hgi (ae_of_all _ hg0)).trans hgD)
  · rw [← sub_div, intervalIntegral.integral_Iic_sub_Iic hgi.integrableOn hgi.integrableOn]
    rfl

/-- **Moved times**: nothing changes. -/
theorem IsPlugSequence.shift (h : IsPlugSequence F A D P) (hP : ∀ n, 0 < P.strength n)
    (a : ℕ → ℝ) : IsPlugSequence F A D (P.shift a) where
  isThinning := h.isThinning
  field_eq := h.field_eq
  isClosed := h.isClosed
  handles_subset := h.handles_subset
  eventually_notMem := h.eventually_notMem
  eventually_time := h.eventually_time
  isPathOn n S := by
    have h1 (t : ℝ) := h.isPathOn n (|t| + 1)
    refine ⟨fun t _ y hy => ?_, fun t _ y hy => ?_, ?_⟩
    · exact ((h1 (t + a n)).isPathAt _ (by linarith) y hy).comp_add_const
    · exact (h1 (t + a n)).norm_le _ (by linarith) y hy
    · obtain ⟨e, -, he, h2⟩ := h.exists_energy_eq (hP n)
      refine (div_le_iff₀ (hP n)).1 ((P.energy_shift a n (-S) S (A n)ᶜ).trans_le ?_)
      rw [h2]
      linarith [(he (-S + a n)).1, (he (S + a n)).2]

end SeibergWitten.HeegaardPlug
