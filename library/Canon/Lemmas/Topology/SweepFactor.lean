/-
Maps that run along the paths of a family factor through the map that the family sweeps out.
-/
import Canon.Lemmas.Topology.HomotopyFiberFibre

/-!
# Maps that run along the paths of a family

A map of the boundary of a cube to the space of the paths from `y₀` to `f x` sweeps out a map of the
boundary of a cube of one more dimension.  This map is universal up to homotopy: every map whose
value at each point is taken at some time on one of the paths factors through it, if the time is
continuous and the path is continuous away from the common ends.

## Main results

* `FibrewiseMap.continuous_of_constant_ends`: such a map is continuous.
* `FibrewiseMap.exists_comp_sweep_homotopic`: the factorisation.
-/

open DeltaGeneratedQuillen Filter Topology unitInterval

noncomputable section

namespace FibrewiseMap

/-- Let `ψ` be a family of paths with common ends.  A height function and a choice of paths that is
continuous off the ends give a continuous map. -/
theorem continuous_of_constant_ends {S W Z : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace W] [TopologicalSpace Z] (ψ : C(S × I, W)) {w₀ w₁ : W}
    (h₀ : ∀ s, ψ (s, 0) = w₀) (h₁ : ∀ s, ψ (s, 1) = w₁) {G : Z → S} {H : Z → I} (hH : Continuous H)
    (hG : ContinuousOn G {z | H z ≠ 0 ∧ H z ≠ 1}) : Continuous fun z => ψ (G z, H z) := by
  have key : ∀ (w : W) (t₀ : I), (∀ s, ψ (s, t₀) = w) → ∀ z, H z = t₀ →
      ContinuousAt (fun z => ψ (G z, H z)) z := by
    rintro w _ h z rfl
    rw [ContinuousAt, h]
    intro N hN
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := H z)
      (P := fun t s => ψ (s, t) ∈ N) fun s _ =>
        (ψ.continuous.comp continuous_swap).continuousAt (x := (H z, s))
          (show N ∈ 𝓝 (ψ (s, H z)) from (h s).symm ▸ hN)
    exact mem_map.2 ((hH.continuousAt.eventually this).mono fun y hy => hy _ trivial)
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : H z ≠ 0 ∧ H z ≠ 1
  · have hU : IsOpen {z | H z ≠ 0 ∧ H z ≠ 1} :=
      (isOpen_ne_fun hH continuous_const).inter (isOpen_ne_fun hH continuous_const)
    exact ψ.continuous.continuousAt.comp
      ((hG.continuousAt (hU.mem_nhds hz)).prodMk hH.continuousAt)
  · rcases not_and_or.1 hz with h | h
    exacts [key w₀ 0 h₀ z (not_not.1 h), key w₁ 1 h₁ z (not_not.1 h)]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {y₀ : Y} {x : X}
  {m : ℕ}

/-- **A map that runs along the paths of a family** factors, up to homotopy, through the map that
the family sweeps out. -/
theorem exists_comp_sweep_homotopic {Z : Type*} [TopologicalSpace Z]
    (a : C(Cube.boundary (Fin m), {z : f.HomotopyFiberOver y₀ // z.1.2 = x})) (h : C(Z, I))
    {g : Z → Cube.boundary (Fin m)} (hg : ContinuousOn g {z | h z ≠ 0 ∧ h z ≠ 1}) {v : C(Z, Y)}
    (hv : ∀ z, v z = (a (g z)).1.1.1 (h z)) :
    ∃ κ : C(Z, Cube.boundary (Fin (m + 1))), ((sweep a).comp κ).Homotopic v := by
  have : CompactSpace (Cube.boundary (Fin m)) :=
    isCompact_iff_compactSpace.1 (isClosed_boundary m).isCompact
  -- the times are reparametrised to pause at the ends, where the boundary of the cube is contracted
  let scale : C(I, I) := ⟨fun t => clamp (6 * (t * (1 - t))), by fun_prop⟩
  let time : C(I, I) := ⟨fun t => clamp (2 * t - 1 / 2), by fun_prop⟩
  have hclamp0 : ∀ r : ℝ, r ≤ 0 → clamp r = 0 := fun r hr => Set.projIcc_of_le_left zero_le_one hr
  have hclamp1 : ∀ r : ℝ, 1 ≤ r → clamp r = 1 := fun r hr => Set.projIcc_of_right_le zero_le_one hr
  have hscale0 : scale 0 = 0 := hclamp0 _ (by simp)
  have hscale1 : scale 1 = 0 := hclamp0 _ (by simp)
  have htime0 : time 0 = 0 := hclamp0 _ (by norm_num)
  have htime1 : time 1 = 1 := hclamp1 _ (by norm_num)
  have htime : ∀ t : I, time t = 0 ∨ time t = 1 ∨ scale t = 1 := fun t => by
    rcases le_total (t : ℝ) (1 / 4) with h | h
    · exact Or.inl (hclamp0 _ (by linarith))
    · rcases le_total (3 / 4) (t : ℝ) with h' | h'
      · exact Or.inr (Or.inl (hclamp1 _ (by linarith)))
      · exact Or.inr (Or.inr (hclamp1 _ (by nlinarith)))
  let cone : C(Cube.boundary (Fin m) × I, I^(Fin m)) :=
    ⟨fun p i => clamp (1 / 2 + scale p.2 * (p.1.1 i - 1 / 2)), continuous_pi fun i =>
      clamp.continuous.comp (continuous_const.add ((continuous_subtype_val.comp
        (scale.continuous.comp continuous_snd)).mul ((continuous_subtype_val.comp
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))).sub
            continuous_const)))⟩
  have hcone : ∀ s t, scale t = 1 → cone (s, t) = s := fun s t ht => funext fun i => by
    change clamp (1 / 2 + scale t * (s.1 i - 1 / 2)) = s.1 i
    rw [ht, Set.Icc.coe_one, one_mul, add_sub_cancel, clamp_val]
  let ψ : C(Cube.boundary (Fin m) × I, Cube.boundary (Fin (m + 1))) :=
    ⟨fun p => ⟨cubeCons (time p.2) (cone p), (mem_boundary_succ_iff _).2 <| by
      rcases htime p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ((hcone p.1 p.2 h).symm ▸ p.1.2)⟩,
      ((continuous_cubeCons m).comp (by fun_prop :
        Continuous fun p : Cube.boundary (Fin m) × I => (time p.2, cone p))).subtype_mk _⟩
  have hψ : ∀ s t, sweep a (ψ (s, t)) = (a s).1.1.1 (time t) := by
    intro s t
    rcases htime t with h | h | h
    · rw [sweep_zero (w := ψ (s, t)) h, h, (a s).1.2.1]
    · rw [sweep_one (w := ψ (s, t)) h, h, (a s).1.2.2, (a s).2]
    · have hs : cubeTail (ψ (s, t)).1 = s := hcone s t h
      rw [sweep_of_mem (w := ψ (s, t)) (hs.symm ▸ s.2)]
      exact congrArg (fun s => (a s).1.1.1 (time t)) (Subtype.ext hs)
  have hcone' : ∀ s t, scale t = 0 → cone (s, t) = fun _ => clamp (1 / 2) :=
    fun s t ht => funext fun i => by
      change clamp (1 / 2 + scale t * (s.1 i - 1 / 2)) = clamp (1 / 2)
      rw [ht, Set.Icc.coe_zero, zero_mul, add_zero]
  refine ⟨⟨fun z => ψ (g z, h z), continuous_of_constant_ends ψ
    (w₀ := ⟨cubeCons 0 fun _ => clamp (1 / 2), (mem_boundary_succ_iff _).2 (Or.inl (Or.inl rfl))⟩)
    (w₁ := ⟨cubeCons 1 fun _ => clamp (1 / 2), (mem_boundary_succ_iff _).2 (Or.inl (Or.inr rfl))⟩)
    (fun s => Subtype.ext (congrArg₂ cubeCons htime0 (hcone' s 0 hscale0)))
    (fun s => Subtype.ext (congrArg₂ cubeCons htime1 (hcone' s 1 hscale1)))
    h.continuous hg⟩, ?_⟩
  -- the pauses are removed
  let mix : C(I × I, I) := ⟨fun p => clamp ((1 - p.1) * time p.2 + p.1 * p.2),
    clamp.continuous.comp (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (time.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd)))⟩
  have hmix0 : ∀ τ, mix (τ, 0) = 0 := fun τ => hclamp0 _ (by simp [htime0])
  have hmix1 : ∀ τ, mix (τ, 1) = 1 := fun τ => hclamp1 _ (by simp [htime1])
  let Ψ : C((Cube.boundary (Fin m) × I) × I, Y) :=
    ⟨fun p => (a p.1.1).1.1.1 (mix (p.1.2, p.2)), (continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp (a.continuous.comp (continuous_fst.comp continuous_fst))))).eval
        (mix.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  refine ⟨⟨⟨fun p => Ψ ((g p.2, p.1), h p.2), continuous_of_constant_ends Ψ (w₀ := y₀) (w₁ := f x)
    (fun s => ?_) (fun s => ?_) (h.continuous.comp continuous_snd) ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · exact (congrArg _ (hmix0 _)).trans (a s.1).1.2.1
  · exact (congrArg _ (hmix1 _)).trans ((a s.1).1.2.2.trans (congrArg f (a s.1).2))
  · exact (hg.comp continuousOn_snd fun p hp => hp).prodMk continuousOn_fst
  · refine Eq.trans (congrArg (a (g z)).1.1.1 ?_) (hψ (g z) (h z)).symm
    change clamp ((1 - ((0 : I) : ℝ)) * time (h z) + ((0 : I) : ℝ) * h z) = time (h z)
    rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, clamp_val]
  · refine Eq.trans (congrArg (a (g z)).1.1.1 ?_) (hv z).symm
    change clamp ((1 - ((1 : I) : ℝ)) * time (h z) + ((1 : I) : ℝ) * h z) = h z
    rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, clamp_val]

end FibrewiseMap
