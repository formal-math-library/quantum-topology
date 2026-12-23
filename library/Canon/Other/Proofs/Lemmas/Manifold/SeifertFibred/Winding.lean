import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred.Covering

/-!
# Winding numbers of the fibres of a Seifert fibration

For maps to the circle the winding numbers of the fibres, up to positive rational multiples, are
the same for all fibres of a connected space.

## Main results

* `Canon.SeifertWinding.fibreWindings_eq`: the rays of windings are the same at all points.
-/

noncomputable section

open Set Topology Filter Function

namespace Canon.SeifertWinding

variable {M : Type*} [TopologicalSpace M] {ι : Type*}

/-- A loop parametrised by the line winds `v i` times under the `i`-th map to the circle. -/
def HasWinding (f : ι → C(M, Circle)) (β : C(ℝ, M)) (v : ι → ℤ) : Prop :=
  Periodic β (2 * Real.pi) ∧ ∀ i, ∃ l : C(ℝ, ℝ),
    (∀ θ, Circle.exp (l θ) = f i (β θ)) ∧ l (2 * Real.pi) = l 0 + v i * (2 * Real.pi)

/-- Two lifts to the line differ by a constant. -/
theorem lifts_sub_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {l l' : X → ℝ}
    (hl : Continuous l) (hl' : Continuous l') (h : ∀ x, Circle.exp (l x) = Circle.exp (l' x))
    (x y : X) : l x - l' x = l y - l' y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h y)
  have := congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := l)
    (g₂ := fun z => l' z + m * (2 * Real.pi)) hl (hl'.add continuous_const)
    (funext fun z => by simp [h z, Circle.exp_add]) y hm) x
  simp only [this, hm, add_sub_cancel_left]

/-- A loop has one winding vector. -/
theorem HasWinding.unique {f : ι → C(M, Circle)} {β : C(ℝ, M)} {v w : ι → ℤ}
    (hv : HasWinding f β v) (hw : HasWinding f β w) : v = w := funext fun i => by
  obtain ⟨l, hl, hl1⟩ := hv.2 i
  obtain ⟨l', hl', hl1'⟩ := hw.2 i
  have h := lifts_sub_eq l.continuous l'.continuous (fun θ => (hl θ).trans (hl' θ).symm)
    (2 * Real.pi) 0
  have h2 : ((v i : ℝ) - w i) * (2 * Real.pi) = 0 := by linarith
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (by positivity))

/-- The vectors a positive multiple of which is the winding of a loop in the fibre of `z`. -/
def fibreWindings (f : ι → C(M, Circle)) (F : Set (Set M)) (z : M) : Set (ι → ℤ) :=
  {v | ∃ n : ℕ, 0 < n ∧ ∃ C ∈ F, z ∈ C ∧ ∃ β : C(ℝ, M), (∀ θ, β θ ∈ C) ∧
    HasWinding f β fun i => n * v i}

/-- The rays of windings are locally constant along a Seifert fibration. -/
theorem isLocallyConstant_fibreWindings (f : ι → C(M, Circle)) {F : Set (Set M)}
    (hF : IsSeifertFibration F) : IsLocallyConstant (fibreWindings f F) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
  obtain ⟨C₀, hC₀, hz⟩ := (hF.1.2 z).exists
  obtain ⟨p, k, φ, hk, -, hφ, hn, hfib⟩ := hF.2.2 C₀ hC₀
  have hzr : range φ ∈ 𝓝 z := mem_nhdsSet_iff_forall.1 hn z hz
  have : SimplyConnectedSpace (ℝ × ClosedDisc) := inferInstance
  have hlift : ∀ i, ∃ g : C(ℝ × ClosedDisc, ℝ), ∀ v,
      Circle.exp (g v) = f i (φ (SeifertCovering.torusCover v)) := fun i => by
    let v₀ : ℝ × ClosedDisc := (0, ⟨0, by simp⟩)
    obtain ⟨s, hs⟩ := Circle.exp_surjective (f i (φ (SeifertCovering.torusCover v₀)))
    obtain ⟨g, ⟨-, hg⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      ⟨fun v => f i (φ (SeifertCovering.torusCover v)),
        (f i).continuous.comp (hφ.continuous.comp SeifertCovering.continuous_torusCover)⟩ v₀ s hs
    exact ⟨g, fun v => congrFun hg v⟩
  choose g hg using hlift
  have hturn : ∀ i, ∃ d : ℤ, ∀ v : ℝ × ClosedDisc,
      g i (v.1 + 2 * Real.pi, v.2) = g i v + d * (2 * Real.pi) := fun i => by
    let v₀ : ℝ × ClosedDisc := (0, ⟨0, by simp⟩)
    have he : ∀ v : ℝ × ClosedDisc,
        Circle.exp (g i (v.1 + 2 * Real.pi, v.2)) = Circle.exp (g i v) := fun v => by
      rw [hg, hg]
      simp [SeifertCovering.torusCover]
    obtain ⟨d, hd⟩ := Circle.exp_eq_exp.1 (he v₀)
    refine ⟨d, fun v => ?_⟩
    have h := lifts_sub_eq (l := fun v : ℝ × ClosedDisc => g i (v.1 + 2 * Real.pi, v.2))
      ((g i).continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
      (g i).continuous he v v₀
    linarith
  choose d hd using hturn
  have hint : ∀ i (j : ℤ) s w, g i (s + j * (2 * Real.pi), w) = g i (s,
    w) + j * d i * (2 * Real.pi) := by
    intro i j
    induction j using Int.induction_on with
    | zero => simp
    | succ m ih =>
      intro s w
      have h := hd i (s + (m : ℤ) * (2 * Real.pi), w)
      rw [ih] at h
      push_cast at h ⊢
      rw [show s + ((m : ℝ) + 1) * (2 * Real.pi) = s + m * (2 * Real.pi) + 2 * Real.pi by ring, h]
      ring
    | pred m ih =>
      intro s w
      have h := hd i (s + (-(m : ℤ) - 1 : ℤ) * (2 * Real.pi), w)
      push_cast at h ⊢
      have h' := ih s w
      push_cast at h'
      rw [show s + (-(m : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = s + -(m : ℝ) * (2 * Real.pi) by
        ring, h'] at h
      linarith
  have key : ∀ z' ∈ range φ, fibreWindings f F z' =
      {v | ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, ∀ i, n * v i = j * d i} := by
    rintro _ ⟨t, rfl⟩
    set C := φ '' fibredSolidTorusFiber p k t
    have hC : C ∈ F := hfib t
    have htC : φ t ∈ C := mem_image_of_mem _ (self_mem_fibredSolidTorusFiber t)
    ext v
    constructor
    · rintro ⟨n, hn0, C', hC', hz', β, hβC, hper, hw⟩
      obtain rfl : C' = C := (hF.1.2 (φ t)).unique ⟨hC', hz'⟩ ⟨hC, htC⟩
      have hr : ∀ θ, β θ ∈ range φ := fun θ => image_subset_range φ _ (hβC θ)
      let b : C(ℝ, SolidTorus) := ⟨fun θ => hφ.toHomeomorph.symm ⟨β θ, hr θ⟩,
        hφ.toHomeomorph.symm.continuous.comp (β.continuous.subtype_mk _)⟩
      have hb : ∀ θ, φ (b θ) = β θ := fun θ =>
        congrArg Subtype.val (hφ.toHomeomorph.apply_symm_apply ⟨β θ, hr θ⟩)
      obtain ⟨s, hs⟩ := Circle.exp_surjective (b 0).1
      obtain ⟨r, ⟨-, hr'⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
        ⟨fun θ => (b θ).1, continuous_fst.comp b.continuous⟩ 0 s hs
      have hb1 : b (2 * Real.pi) = b 0 := hφ.injective (by rw [hb, hb, hper.eq])
      obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (show Circle.exp (r (2 * Real.pi)) = Circle.exp (r 0) by
        rw [show Circle.exp (r _) = (b (2 * Real.pi)).1 from congrFun hr' _,
          show Circle.exp (r _) = (b 0).1 from congrFun hr' _, hb1])
      refine ⟨n, hn0, j, fun i => ?_⟩
      obtain ⟨l, hl, hl1⟩ := hw i
      have he : ∀ θ, Circle.exp (l θ) = Circle.exp (g i (r θ, (b θ).2)) := fun θ => by
        rw [hl, hg, SeifertCovering.torusCover,
          show Circle.exp (r θ) = (b θ).1 from congrFun hr' θ, hb]
      have h := lifts_sub_eq l.continuous ((g i).continuous.comp
        (r.continuous.prodMk (continuous_snd.comp b.continuous))) he (2 * Real.pi) 0
      simp only [Function.comp_apply, hb1, hj, hint] at h
      have h' : (((n * v i : ℤ) : ℝ) - ((j * d i : ℤ) : ℝ)) * (2 * Real.pi) = 0 := by
        push_cast at hl1 ⊢
        linarith
      exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right (by positivity))
    · rintro ⟨n, hn0, j, hj⟩
      obtain ⟨s, hs⟩ := Circle.exp_surjective t.1
      refine ⟨n * k, Nat.mul_pos hn0 hk, C, hC, htC, ?_⟩
      let line : ℝ → ℝ × ClosedDisc := fun θ =>
        (s + k * (j * θ), rotateDisc (Circle.exp (j * θ) ^ (-p)) t.2)
      have hline : Continuous line :=
        (continuous_const.add (continuous_const.mul (continuous_const.mul continuous_id))).prodMk
          (continuous_rotateDisc.comp (((continuous_zpow (-p)).comp (Circle.exp.continuous.comp
            (continuous_const.mul continuous_id))).prodMk continuous_const))
      refine ⟨⟨fun θ => φ (SeifertCovering.torusCover (line θ)),
        hφ.continuous.comp (SeifertCovering.continuous_torusCover.comp hline)⟩, fun θ => ?_,
        fun θ => ?_, fun i => ⟨⟨fun θ => g i (line θ), (g i).continuous.comp hline⟩,
          fun θ => hg i _, ?_⟩⟩
      · refine mem_image_of_mem _ (mem_fibredSolidTorusFiber.2 ⟨Circle.exp (j * θ), ?_, rfl⟩)
        simp only [SeifertCovering.torusCover, line, Circle.exp_add, hs]
        rw [mul_comm, ← Circle.exp_nsmul, nsmul_eq_mul]
      · simp only [ContinuousMap.coe_mk, SeifertCovering.torusCover, line]
        have h1 : Circle.exp (j * (θ + 2 * Real.pi)) = Circle.exp (j * θ) :=
          Circle.exp_eq_exp.2 ⟨j, by ring⟩
        have h2 : Circle.exp (s + k * (j * (θ + 2 * Real.pi))) = Circle.exp (s + k * (j * θ)) :=
          Circle.exp_eq_exp.2 ⟨k * j, by push_cast; ring⟩
        rw [h1, h2]
      · have e1 : line (2 * Real.pi) = (s + ((k * j : ℤ) : ℝ) * (2 * Real.pi), t.2) := by
          simp only [line, Circle.exp_int_mul_two_pi, one_zpow, rotateDisc_one]
          push_cast
          congr 1
          ring
        have e0 : line 0 = (s, t.2) := by simp [line, rotateDisc_one]
        simp only [ContinuousMap.coe_mk, e0, e1, hint]
        have h : ((k * j * d i : ℤ) : ℝ) = ((n * k * v i : ℤ) : ℝ) :=
          congrArg _ (by rw [mul_comm (n : ℤ) k, mul_assoc, mul_assoc, ← hj i])
        push_cast at h ⊢
        rw [h]
  filter_upwards [hzr] with z' hz'
  rw [key z' hz', key z (mem_of_mem_nhds hzr)]

/-- All fibres of a Seifert fibration of a connected space have the same rays of windings. -/
theorem fibreWindings_eq [PreconnectedSpace M] (f : ι → C(M, Circle)) {F : Set (Set M)}
    (hF : IsSeifertFibration F) (x y : M) : fibreWindings f F x = fibreWindings f F y :=
  (isLocallyConstant_fibreWindings f hF).apply_eq_of_preconnectedSpace x y

end Canon.SeifertWinding

end
