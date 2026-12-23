/-
The Alexander trick on the square `|re z| + |im z| ≤ 1` of the plane.
-/
import Canon.Lemmas.MarkedSurface.ArcSystem
import Canon.Lemmas.Topology.AlexanderTrick

/-!
# The Alexander trick on the square

The closed square `|re z| + |im z| ≤ 1` is the closed unit ball of the plane for the norm
`max |x| |y|` in the coordinates `x = re z + im z`, `y = re z - im z`.  The Alexander trick in
that normed space shows that a homeomorphism of the square which fixes its boundary pointwise is
the time-one map of an isotopy of the plane that never moves a point outside the square.

* `MarkedSurface.exists_isotopy_diamond`: the isotopy.
-/

open Set Topology Complex

namespace MarkedSurface

/-- The coordinates `z ↦ (re z + im z, re z - im z)`: the square becomes the unit ball of `ℝ²`. -/
private def toBox (z : ℂ) : ℝ × ℝ := (z.re + z.im, z.re - z.im)

/-- The inverse of the coordinates `toBox`. -/
private noncomputable def ofBox (x : ℝ × ℝ) : ℂ := ⟨(x.1 + x.2) / 2, (x.1 - x.2) / 2⟩

/-- The coordinates `toBox` are continuous. -/
private theorem continuous_toBox : Continuous toBox := by
  unfold toBox
  fun_prop

/-- The inverse coordinates `ofBox` are continuous. -/
private theorem continuous_ofBox : Continuous ofBox := by
  have h : ofBox = fun x : ℝ × ℝ =>
      (((x.1 + x.2) / 2 : ℝ) : ℂ) + (((x.1 - x.2) / 2 : ℝ) : ℂ) * I := by
    funext x
    apply Complex.ext <;> simp [ofBox]
  rw [h]
  fun_prop

/-- `ofBox` is a left inverse of `toBox`. -/
private theorem ofBox_toBox (z : ℂ) : ofBox (toBox z) = z := by
  apply Complex.ext <;> simp [ofBox, toBox]

/-- `ofBox` is a right inverse of `toBox`. -/
private theorem toBox_ofBox (x : ℝ × ℝ) : toBox (ofBox x) = x := by
  apply Prod.ext <;> simp [ofBox, toBox] <;> ring

/-- The maximum norm of `toBox z` is `|re z| + |im z|`. -/
private theorem norm_toBox (z : ℂ) : ‖toBox z‖ = |z.re| + |z.im| := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  show max |z.re + z.im| |z.re - z.im| = |z.re| + |z.im|
  rcases abs_cases (z.re + z.im) with h1 | h1 <;>
    rcases abs_cases (z.re - z.im) with h2 | h2 <;>
    rcases abs_cases z.re with h3 | h3 <;>
    rcases abs_cases z.im with h4 | h4 <;>
    rcases max_cases |z.re + z.im| |z.re - z.im| with h5 | h5 <;>
    rw [h5.1] <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.2]

/-- **The Alexander trick on the square.**  A map `H` that is continuous and injective on the
closed square `|re z| + |im z| ≤ 1`, maps it onto itself and fixes every point of its boundary,
is the time-one map, on the square, of a continuous family `G t`, `0 ≤ t ≤ 1`, of bijections of
the plane with continuous inverses `G' t`, which starts at the identity and never moves a point
outside the square. -/
theorem exists_isotopy_diamond {H : ℂ → ℂ} (hc : ContinuousOn H (diamond 1))
    (hinj : InjOn H (diamond 1)) (himg : H '' diamond 1 = diamond 1)
    (hfix : ∀ z : ℂ, |z.re| + |z.im| = 1 → H z = z) :
    ∃ G G' : unitInterval → ℂ → ℂ, Continuous (fun x : unitInterval × ℂ => G x.1 x.2) ∧
      (∀ t, Continuous (G' t)) ∧ (∀ t z, G' t (G t z) = z) ∧ (∀ t z, G t (G' t z) = z) ∧
      (∀ t z, z ∉ diamond 1 → G t z = z) ∧ (∀ z, G 0 z = z) ∧ ∀ z ∈ diamond 1, G 1 z = H z := by
  have hmem : ∀ z : ℂ, z ∈ diamond 1 ↔ ‖toBox z‖ ≤ 1 := fun z => by
    rw [norm_toBox]
    rfl
  have hHmem : ∀ z ∈ diamond 1, H z ∈ diamond 1 := fun z hz => himg ▸ mem_image_of_mem H hz
  have hofBox : ∀ x : Metric.closedBall (0 : ℝ × ℝ) 1, ofBox x ∈ diamond 1 := fun x => by
    rw [hmem, toBox_ofBox]
    exact mem_closedBall_zero_iff.1 x.2
  -- the map `H` in the coordinates `toBox`, as a self-map of the closed unit ball
  let k : Metric.closedBall (0 : ℝ × ℝ) 1 → Metric.closedBall (0 : ℝ × ℝ) 1 := fun x =>
    ⟨toBox (H (ofBox x)), mem_closedBall_zero_iff.2 ((hmem _).1 (hHmem _ (hofBox x)))⟩
  have hkc : Continuous k :=
    (continuous_toBox.comp (hc.comp_continuous (continuous_ofBox.comp continuous_subtype_val)
      hofBox)).subtype_mk _
  have hkinj : Function.Injective k := by
    intro x y hxy
    have h1 : toBox (H (ofBox x)) = toBox (H (ofBox y)) := congrArg Subtype.val hxy
    have h2 : H (ofBox x) = H (ofBox y) := by
      rw [← ofBox_toBox (H (ofBox x)), h1, ofBox_toBox]
    have h3 := hinj (hofBox x) (hofBox y) h2
    apply Subtype.ext
    rw [← toBox_ofBox x, h3, toBox_ofBox]
  have hksurj : Function.Surjective k := by
    intro y
    have hy : ofBox y ∈ H '' diamond 1 := himg.symm ▸ hofBox y
    obtain ⟨z, hz, hzy⟩ := hy
    refine ⟨⟨toBox z, mem_closedBall_zero_iff.2 ((hmem z).1 hz)⟩, Subtype.ext ?_⟩
    show toBox (H (ofBox (toBox z))) = y
    rw [ofBox_toBox, hzy, toBox_ofBox]
  have hkfix : ∀ x : Metric.closedBall (0 : ℝ × ℝ) 1, ‖(x : ℝ × ℝ)‖ = 1 → k x = x := by
    intro x hx
    apply Subtype.ext
    show toBox (H (ofBox x)) = x
    have h1 : |(ofBox x).re| + |(ofBox x).im| = 1 := by
      rw [← norm_toBox, toBox_ofBox, hx]
    rw [hfix _ h1, toBox_ofBox]
  -- a continuous bijection of the compact ball has a continuous inverse
  have : CompactSpace (Metric.closedBall (0 : ℝ × ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let e : Metric.closedBall (0 : ℝ × ℝ) 1 ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1 :=
    hkc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k ⟨hkinj, hksurj⟩)
  let k' : Metric.closedBall (0 : ℝ × ℝ) 1 → Metric.closedBall (0 : ℝ × ℝ) 1 := e.symm
  have hk'c : Continuous k' := e.symm.continuous
  have hkk' : k ∘ k' = id := funext fun x => e.apply_symm_apply x
  have hk'k : k' ∘ k = id := funext fun x => e.symm_apply_apply x
  have hk'fix : ∀ x : Metric.closedBall (0 : ℝ × ℝ) 1, ‖(x : ℝ × ℝ)‖ = 1 → k' x = x := by
    intro x hx
    calc k' x = k' (k x) := by rw [hkfix x hx]
      _ = x := e.symm_apply_apply x
  -- the Alexander family of the identity is the identity
  have hid : ∀ (t : ℝ) (x : ℝ × ℝ), AlexanderTrick.family
      (id : Metric.closedBall (0 : ℝ × ℝ) 1 → Metric.closedBall (0 : ℝ × ℝ) 1) (t, x) = x := by
    intro t x
    rcases eq_or_ne t 0 with rfl | ht
    · rw [AlexanderTrick.family_zero]
    · rw [AlexanderTrick.family_of_ne_zero _ ht, AlexanderTrick.ext_id, smul_smul,
        mul_inv_cancel₀ ht, one_smul]
  refine ⟨fun t z => ofBox (AlexanderTrick.family k ((t : ℝ), toBox z)),
    fun t z => ofBox (AlexanderTrick.family k' ((t : ℝ), toBox z)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_ofBox.comp ((AlexanderTrick.continuous_family hkc).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_toBox.comp continuous_snd)))
  · intro t
    exact continuous_ofBox.comp ((AlexanderTrick.continuous_family hk'c).comp
      (continuous_const.prodMk continuous_toBox))
  · intro t z
    show ofBox (AlexanderTrick.family k' ((t : ℝ),
      toBox (ofBox (AlexanderTrick.family k ((t : ℝ), toBox z))))) = z
    rw [toBox_ofBox, AlexanderTrick.family_comp hk'fix hkfix, hk'k, hid, ofBox_toBox]
  · intro t z
    show ofBox (AlexanderTrick.family k ((t : ℝ),
      toBox (ofBox (AlexanderTrick.family k' ((t : ℝ), toBox z))))) = z
    rw [toBox_ofBox, AlexanderTrick.family_comp hkfix hk'fix, hkk', hid, ofBox_toBox]
  · intro t z hz
    have hz1 : 1 < ‖toBox z‖ := not_le.1 fun h => hz ((hmem z).2 h)
    show ofBox (AlexanderTrick.family k ((t : ℝ), toBox z)) = z
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · rw [← h0, AlexanderTrick.family_zero, ofBox_toBox]
    · have hy : 1 ≤ ‖(t : ℝ)⁻¹ • toBox z‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le]
        have h1 : 1 ≤ (t : ℝ)⁻¹ := (one_le_inv₀ h0).2 t.2.2
        nlinarith
      rw [AlexanderTrick.family_of_ne_zero k h0.ne', AlexanderTrick.ext_of_one_le hkfix hy,
        smul_smul, mul_inv_cancel₀ h0.ne', one_smul, ofBox_toBox]
  · intro z
    show ofBox (AlexanderTrick.family k ((0 : ℝ), toBox z)) = z
    rw [AlexanderTrick.family_zero, ofBox_toBox]
  · intro z hz
    have hz1 : ‖toBox z‖ ≤ 1 := (hmem z).1 hz
    show ofBox (AlexanderTrick.family k ((1 : ℝ), toBox z)) = H z
    rw [AlexanderTrick.family_one, AlexanderTrick.ext_of_norm_le k hz1]
    show ofBox (toBox (H (ofBox (toBox z)))) = H z
    rw [ofBox_toBox, ofBox_toBox]

end MarkedSurface
