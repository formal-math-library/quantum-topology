/-
The walls behind the edges of the pages, on a wide strip.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StripWalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarDomain
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideLift

/-!
# The walls of a wide strip

Behind the edges of the pages the linearised equation of a holomorphic disc has walls, which stand
in thin layers and move slowly. We write their coefficients as bounded functions on a wide strip.

## Main results

* `SeibergWitten.HeegaardPlug.exists_isSlowWall`: the walls.
* `SeibergWitten.HeegaardPlug.exists_neg_le_back`: the strip is nearly the unit strip.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideLift.norm_sub_wallMap_le`: the linearised equation.
-/

open Complex FloerAnalysis FloerAnalysis.TR HeegaardFloer MeasureTheory Metric Set Topology
open SeibergWitten.DiscSurface
open FurtherProofs.InstantonKnot (IsSlowWall)
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A function whose growth rate can be integrated is bounded by its value at zero. -/
private theorem le_of_abs_deriv_le {u u' : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu0 : ∀ t, 0 ≤ u t) {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ)
    (h : ∀ t, |u' t| ≤ K * Real.exp (-κ * |t|) * u t) (t : ℝ) :
    u t ≤ Real.exp (K / κ) * u 0 := by
  have key {u u' : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (u' t) t) (hu0 : ∀ t, 0 ≤ u t)
      (h : ∀ t, |u' t| ≤ K * Real.exp (-κ * |t|) * u t) {t : ℝ} (ht : 0 ≤ t) :
      u t ≤ Real.exp (K / κ) * u 0 := by
    let q (t : ℝ) : ℝ := K / κ * (1 - Real.exp (-κ * t))
    have h1 (t : ℝ) : HasDerivAt (fun t => u t * Real.exp (-q t))
        ((u' t - K * Real.exp (-κ * t) * u t) * Real.exp (-q t)) t := by
      have h2 : HasDerivAt q (K * Real.exp (-κ * t)) t := by
        have h2 := ((((hasDerivAt_id t).const_mul (-κ)).exp.const_sub 1).const_mul (K / κ))
        refine h2.congr_deriv ?_
        simp only [id_eq]
        field_simp
      refine ((hu t).fun_mul h2.fun_neg.exp).congr_deriv ?_
      ring
    have h2 : AntitoneOn (fun t => u t * Real.exp (-q t)) (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun t _ => (h1 t).continuousAt.continuousWithinAt)
        (fun t _ => (h1 t).differentiableAt.differentiableWithinAt) fun t ht => by
          rw [interior_Ici, mem_Ioi] at ht
          rw [(h1 t).deriv]
          have h3 := (le_abs_self _).trans (h t)
          rw [abs_of_pos ht] at h3
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)
    have h3 := h2 self_mem_Ici ht ht
    simp only [q, mul_zero, Real.exp_zero, sub_self, neg_zero, mul_one] at h3
    calc u t = u t * Real.exp (-q t) * Real.exp (q t) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ u 0 * Real.exp (K / κ) := mul_le_mul h3 (Real.exp_le_exp.2
          (mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-κ * t)])))
            (Real.exp_nonneg _) (hu0 0)
      _ = _ := mul_comm _ _
  rcases le_total 0 t with ht | ht
  · exact key hu hu0 h ht
  · have h1 := key (u := fun t => u (-t)) (u' := fun t => -u' (-t)) (fun t =>
      ((hu (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)) (fun t => hu0 (-t))
        (fun t => by simpa using h (-t)) (neg_nonneg.2 ht)
    simpa using h1

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ} {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t}
  {K₁ h r₀ : ℝ}

omit [T2Space M] [CompactSpace M] in
/-- The bounds of a wall at one place. -/
private theorem DiscSetting.EdgeSheet.wall_le {R : RaySheet w d} {j : Fin g ⊕ Fin g}
    (Z : D.EdgeSheet R K₁ h r₀ j) (hK₁ : 0 ≤ K₁) (hκ : 0 < κ) {z : ℂ}
    (hz : (edgeCoord (zeroSign j) z).re < ℓ / 4) :
    let A : ℝ := Z.layer.indicator (fun _ => K₁ / (4 * D.μ)) z.re
    let k : ℝ := K₁ * Real.exp (κ / 4) * Real.exp (-(κ / 4) * |z.im|)
    0 ≤ A + Z.mass z ∧ |Z.shear z| ≤ A ∧ |fderiv ℝ Z.mass z I| ≤ k * (A + |Z.mass z|) ∧
      |fderiv ℝ Z.shear z I| ≤ k * A ∧ (z.re ∈ Icc 0 1 → Z.mass z = 0 ∧ Z.shear z = 0 ∧
        fderiv ℝ Z.mass z I = 0 ∧ fderiv ℝ Z.shear z I = 0) := by
  intro A k
  have hμ := D.pos
  obtain ⟨S, hS⟩ := Z.isWalled (Ioo (z.im - 1) (z.im + 1)) k isOpen_Ioo (by positivity)
    fun x hx => by
      have h1 : |z.im| - |x| ≤ 1 := (abs_sub_abs_le_abs_sub _ _).trans
        (abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      change _ ≤ K₁ * _ * _
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK₁
      nlinarith
  have hzU : z ∈ {z | z.im ∈ Ioo (z.im - 1) (z.im + 1) ∧ (edgeCoord (zeroSign j) z).re < ℓ / 4} :=
    ⟨⟨by linarith, by linarith⟩, hz⟩
  have hk : 0 ≤ k := by positivity
  have hA : 0 ≤ A := indicator_nonneg (fun _ _ => by positivity) _
  by_cases h1 : z.re ∈ Icc 0 1
  · -- on the page
    obtain ⟨h2, h3, -⟩ := hS.page z hzU h1
    have hU : IsOpen {z' : ℂ | z'.im ∈ Ioo (z.im - 1) (z.im + 1) ∧
        (edgeCoord (zeroSign j) z').re < ℓ / 4} := (isOpen_Ioo.preimage continuous_im).inter
      (isOpen_Iio.preimage (continuous_re.comp (contDiff_edgeCoord _).continuous))
    have h4 : ∀ᶠ t : ℝ in 𝓝 0, z + t * I ∈ {z' : ℂ | z'.im ∈ Ioo (z.im - 1) (z.im + 1) ∧
        (edgeCoord (zeroSign j) z').re < ℓ / 4} ∧ (z + t * I).re ∈ Icc 0 1 := by
      have h4 : Continuous fun t : ℝ => z + t * I := by fun_prop
      filter_upwards [h4.continuousAt.eventually (hU.mem_nhds (x := z + (0 : ℝ) * I)
        (by simpa using hzU))] with t ht
      exact ⟨ht, by simpa using h1⟩
    have h5 {f : ℂ → ℝ} (hf : DifferentiableAt ℝ f z) (hf' : ∀ᶠ t : ℝ in 𝓝 0, f (z + t * I) = 0) :
        fderiv ℝ f z I = 0 := by
      have h5 : HasDerivAt (fun t : ℝ => z + t * I) I 0 := by
        simpa using ((ofRealCLM.hasDerivAt (x := 0)).mul_const I).const_add z
      have h6 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => z + t * I) 0
        (l := f) (l' := fderiv ℝ f z) (by simpa using hf.hasFDerivAt) h5
      exact h6.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hf')
    have h6 := h5 ((hS.contDiffOn_mass.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp))
      (h4.mono fun t ht => (hS.page _ ht.1 ht.2).1)
    have h7 := h5 ((hS.contDiffOn_shear.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp))
      (h4.mono fun t ht => (hS.page _ ht.1 ht.2).2.1)
    rw [h2, h3, h6, h7, abs_zero, add_zero]
    exact ⟨hA, hA, by positivity, by positivity, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  by_cases h2 : z.re ∈ Z.layer
  · have h3 : A = K₁ / (4 * D.μ) := indicator_of_mem h2 _
    obtain ⟨h4, h5, h6, h7⟩ := hS.layer z hzU h2
    rw [h3]
    exact ⟨by linarith, h5, h6, h7.trans_eq (mul_div_assoc _ _ _), fun h => absurd h h1⟩
  · have h3 : A = 0 := indicator_of_notMem h2 _
    obtain ⟨h4, h5, h6, h7⟩ := hS.mass z hzU h2 h1
    have h8 : 0 ≤ Z.mass z := le_trans (by positivity) h4
    rw [h3, zero_add, zero_add, abs_of_nonneg h8, h5, h7, abs_zero, mul_zero]
    exact ⟨h8, le_rfl, h6, le_rfl, fun h => absurd h h1⟩

private theorem hasDerivAt_mk (x t : ℝ) : HasDerivAt (fun t => (⟨x, t⟩ : ℂ)) I t := by
  have h1 : (fun t => (⟨x, t⟩ : ℂ)) = fun t : ℝ => (x : ℂ) + t * I := funext fun t => by
    apply Complex.ext <;> simp
  rw [h1]
  simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (x : ℂ)

omit [T2Space M] [CompactSpace M] in
/-- The coefficients of a wall as bounded functions. -/
private theorem DiscSetting.EdgeSheet.exists_bounded {R : RaySheet w d} {j : Fin g ⊕ Fin g}
    (Z : D.EdgeSheet R K₁ h r₀ j) (hK₁ : 0 ≤ K₁) (hκ : 0 < κ) {α β : ℝ}
    (hαβ : ∀ x ∈ Icc α β, ∀ t : ℝ, (edgeCoord (zeroSign j) ⟨x, t⟩).re < ℓ / 4) {k : ℝ → ℝ}
    (hk : Continuous k) (hk' : ∀ s, k s ∈ Icc α β) : ∃ m m' s s' : ℝ × ℝ →ᵇ ℝ, ∀ x t : ℝ,
      (m (x, t) = Z.mass ⟨k x, t⟩ ∧ m' (x, t) = fderiv ℝ Z.mass ⟨k x, t⟩ I ∧
        s (x, t) = Z.shear ⟨k x, t⟩ ∧ s' (x, t) = fderiv ℝ Z.shear ⟨k x, t⟩ I) ∧
      HasDerivAt (fun t => m (x, t)) (m' (x, t)) t ∧
        HasDerivAt (fun t => s (x, t)) (s' (x, t)) t := by
  have hμ := D.pos
  set A : ℝ := K₁ / (4 * D.μ)
  have hA : 0 ≤ A := by positivity
  obtain ⟨S, hS⟩ := Z.isWalled univ K₁ isOpen_univ hK₁ fun x _ =>
    mul_le_of_le_one_right hK₁ (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x]))
  set U : Set ℂ := {z | z.im ∈ univ ∧ (edgeCoord (zeroSign j) z).re < ℓ / 4}
  have hU : IsOpen U := (isOpen_univ.preimage continuous_im).inter
    (isOpen_Iio.preimage (continuous_re.comp (contDiff_edgeCoord _).continuous))
  have hkc : Continuous fun p : ℝ × ℝ => (⟨k p.1, p.2⟩ : ℂ) := by
    refine equivRealProdCLM.symm.continuous.comp (?_ : Continuous fun p : ℝ × ℝ => (k p.1, p.2))
    fun_prop
  have hkU (p : ℝ × ℝ) : (⟨k p.1, p.2⟩ : ℂ) ∈ U := ⟨mem_univ _, hαβ _ (hk' _) _⟩
  have hA' (z : ℂ) : Z.layer.indicator (fun _ => A) z.re ∈ Icc 0 A :=
    ⟨indicator_nonneg (fun _ _ => hA) _, indicator_le_self' (fun _ _ => hA) _⟩
  have hx (x : ℝ) (hx : x ∈ Icc α β) (t : ℝ) : (⟨x, t⟩ : ℂ) ∈ U := ⟨mem_univ _, hαβ x hx t⟩
  have hd {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f U) {x : ℝ} (hx' : x ∈ Icc α β) (t : ℝ) :
      HasDerivAt (fun t => f ⟨x, t⟩) (fderiv ℝ f ⟨x, t⟩ I) t :=
    ((hf.contDiffAt (hU.mem_nhds (hx x hx' t))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_mk x t)
  -- the masses are bounded
  set k₁ : ℝ := K₁ * Real.exp (κ / 4)
  have hk₁ : 0 ≤ k₁ := by positivity
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc α β)
    (f := fun x => Z.mass ⟨x, 0⟩) (hS.contDiffOn_mass.continuousOn.comp
      (Continuous.continuousOn (by
        have h1 : (fun x => (⟨x, 0⟩ : ℂ)) = fun x : ℝ => (x : ℂ) := rfl
        rw [h1]
        fun_prop)) fun x hx' => hx x hx' 0)
  have hm (x : ℝ) (hx' : x ∈ Icc α β) (t : ℝ) :
      |Z.mass ⟨x, t⟩| ≤ Real.exp (2 * k₁ / (κ / 4)) * (C₀ + 2 * A) + 2 * A := by
    have h0 (t : ℝ) := Z.wall_le hK₁ hκ (z := ⟨x, t⟩) (hαβ x hx' t)
    have h1 (t : ℝ) : 0 ≤ Z.mass ⟨x, t⟩ + 2 * A := by
      linarith [(h0 t).1, (hA' ⟨x, t⟩).2]
    have h2 := le_of_abs_deriv_le (u := fun t => Z.mass ⟨x, t⟩ + 2 * A)
      (u' := fun t => fderiv ℝ Z.mass ⟨x, t⟩ I) (K := 2 * k₁) (κ := κ / 4)
      (fun t => (hd hS.contDiffOn_mass hx' t).add_const _) h1 (by positivity) (by positivity)
      (fun t => ?_) t
    · have h3 := (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hC₀ x hx'))).2
      have h4 : |Z.mass ⟨x, t⟩| ≤ Z.mass ⟨x, t⟩ + 2 * A + 2 * A :=
        abs_le.2 ⟨by linarith [h1 t], by linarith⟩
      have h5 := mul_le_mul_of_nonneg_left (add_le_add_left h3 (2 * A))
        (Real.exp_nonneg (2 * k₁ / (κ / 4)))
      linarith
    · refine (h0 t).2.2.1.trans ?_
      have h3 : Z.layer.indicator (fun _ => A) x + |Z.mass ⟨x, t⟩| ≤
          2 * (Z.mass ⟨x, t⟩ + 2 * A) := by
        have h4 := (h0 t).1
        have h5 := hA' ⟨x, t⟩
        change 0 ≤ Z.layer.indicator (fun _ => A) x + Z.mass ⟨x, t⟩ at h4
        change Z.layer.indicator (fun _ => A) x ∈ Icc 0 A at h5
        rcases abs_cases (Z.mass ⟨x, t⟩) with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> linarith [h5.1, h5.2]
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
      ring
  set C : ℝ := Real.exp (2 * k₁ / (κ / 4)) * (C₀ + 2 * A) + 2 * A
  have hk₂ (t : ℝ) : k₁ * Real.exp (-(κ / 4) * |t|) ≤ k₁ :=
    mul_le_of_le_one_right hk₁ (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t]))
  have h0 (p : ℝ × ℝ) := Z.wall_le hK₁ hκ (hkU p).2
  have hc {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
      Continuous (fun p : ℝ × ℝ => f ⟨k p.1, p.2⟩) ∧
        Continuous fun p : ℝ × ℝ => fderiv ℝ f ⟨k p.1, p.2⟩ I :=
    ⟨hf.continuousOn.comp_continuous hkc hkU, ((hf.continuousOn_fderiv_of_isOpen hU
      (by simp)).comp_continuous hkc hkU).clm_apply continuous_const⟩
  obtain ⟨h1, h2⟩ := hc hS.contDiffOn_mass
  obtain ⟨h3, h4⟩ := hc hS.contDiffOn_shear
  refine ⟨.ofNormedAddCommGroup _ h1 C fun p => hm _ (hk' _) _,
    .ofNormedAddCommGroup _ h2 (k₁ * (A + C)) fun p => (h0 p).2.2.1.trans
      (mul_le_mul (hk₂ _) (add_le_add (hA' _).2 (hm _ (hk' _) _))
        (add_nonneg (hA' _).1 (abs_nonneg _)) hk₁),
    .ofNormedAddCommGroup _ h3 A fun p => (h0 p).2.1.trans (hA' _).2,
    .ofNormedAddCommGroup _ h4 (k₁ * A) fun p => (h0 p).2.2.2.1.trans
      (mul_le_mul (hk₂ _) (hA' _).2 (hA' _).1 hk₁), fun x t => ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩⟩
  · exact hd hS.contDiffOn_mass (hk' x) t
  · exact hd hS.contDiffOn_shear (hk' x) t

omit [T2Space M] [CompactSpace M] in
/-- **The walls of a wide strip**: the coefficients of the sheets behind the edges of the pages are
those of walls that move slowly. -/
theorem exists_isSlowWall {R : Fin g ⊕ Fin g → RaySheet w d} (Z : ∀ j, D.EdgeSheet (R j) K₁ h r₀ j)
    (hK₁ : 0 ≤ K₁) (hκ : 0 < κ) (hℓ : ℓ ∈ Ioc 0 1) {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β) :
    ∃ m m' s s' : Fin g → ℝ × ℝ →ᵇ ℝ,
      (∀ i, IsSlowWall (2 * K₁) (3 * (K₁ * Real.exp (κ / 4))) (4 * D.μ) α β
        ((Z (.inr i)).layer ∪ (Z (.inl i)).layer) (m i) (m' i) (s i) (s' i)) ∧
      ∀ j (z : ℂ), z.re ∈ Icc α β → (edgeCoord (zeroSign j) z).re < ℓ / 4 →
        m (j.elim id id) (z.re, z.im) = -zeroSign j * (Z j).mass z ∧
          s (j.elim id id) (z.re, z.im) = (Z j).shear z := by
  have hμ := D.pos
  have hl' (i : Fin g) (z : ℂ) : (edgeCoord (zeroSign (.inr i)) z).re = z.re := by
    change 1 / 2 + -1 * (1 / 2 - z.re) = _
    ring
  have hr' (i : Fin g) (z : ℂ) : (edgeCoord (zeroSign (.inl i)) z).re = 1 - z.re := by
    change 1 / 2 + 1 * (1 / 2 - z.re) = _
    ring
  choose ml ml' sl sl' hl using fun i => (Z (.inr i)).exists_bounded hK₁ hκ (α := α) (β := 0)
    (fun x hx t => (hl' i _).trans_lt (by linarith [hx.2, hℓ.1])) (k := fun s => max α (min s 0))
    (by fun_prop) fun s => ⟨le_max_left _ _, max_le hα (min_le_right _ _)⟩
  choose mr mr' sr sr' hr using fun i => (Z (.inl i)).exists_bounded hK₁ hκ (α := 1) (β := β)
    (fun x hx t => (hr' i _).trans_lt (by linarith [hx.1, hℓ.1])) (k := fun s => min β (max s 1))
    (by fun_prop) fun s => ⟨le_min hβ (le_max_right _ _), min_le_left _ _⟩
  -- the left and the right part
  have hl0 (i : Fin g) (s t : ℝ) (hs : 0 ≤ s) :
      ml i (s, t) = 0 ∧ ml' i (s, t) = 0 ∧ sl i (s, t) = 0 ∧ sl' i (s, t) = 0 := by
    obtain ⟨h1, h2, h3, h4⟩ := (hl i s t).1
    have h5 : max α (min s 0) = 0 := by rw [min_eq_right hs, max_eq_right hα]
    obtain ⟨-, -, -, -, h6⟩ := (Z (.inr i)).wall_le hK₁ hκ (z := ⟨0, t⟩)
      ((hl' i _).trans_lt (by simpa using hℓ.1))
    obtain ⟨h6, h7, h8, h9⟩ := h6 (by simp)
    rw [h5] at h1 h2 h3 h4
    exact ⟨h1.trans h6, h2.trans h8, h3.trans h7, h4.trans h9⟩
  have hr0 (i : Fin g) (s t : ℝ) (hs : s ≤ 1) :
      mr i (s, t) = 0 ∧ mr' i (s, t) = 0 ∧ sr i (s, t) = 0 ∧ sr' i (s, t) = 0 := by
    obtain ⟨h1, h2, h3, h4⟩ := (hr i s t).1
    have h5 : min β (max s 1) = 1 := by rw [max_eq_right hs, min_eq_right hβ]
    obtain ⟨-, -, -, -, h6⟩ := (Z (.inl i)).wall_le hK₁ hκ (z := ⟨1, t⟩)
      ((hr' i _).trans_lt (by simpa using hℓ.1))
    obtain ⟨h6, h7, h8, h9⟩ := h6 (by simp)
    rw [h5] at h1 h2 h3 h4
    exact ⟨h1.trans h6, h2.trans h8, h3.trans h7, h4.trans h9⟩
  have hlz (i : Fin g) (z : ℂ) (hz : α ≤ z.re) (hz' : z.re < ℓ / 4) :
      ml i (z.re, z.im) = (Z (.inr i)).mass z ∧
        ml' i (z.re, z.im) = fderiv ℝ (Z (.inr i)).mass z I ∧
        sl i (z.re, z.im) = (Z (.inr i)).shear z ∧
          sl' i (z.re, z.im) = fderiv ℝ (Z (.inr i)).shear z I := by
    rcases le_total z.re 0 with h1 | h1
    · have h2 := (hl i z.re z.im).1
      rwa [min_eq_left h1, max_eq_right hz] at h2
    · obtain ⟨-, -, -, -, h2⟩ := (Z (.inr i)).wall_le hK₁ hκ ((hl' i z).trans_lt hz')
      obtain ⟨h2, h3, h4, h5⟩ := h2 ⟨h1, by linarith [hℓ.2]⟩
      rw [h2, h3, h4, h5]
      obtain ⟨h2, h3, h4, h5⟩ := hl0 i z.re z.im h1
      exact ⟨h2, h3, h4, h5⟩
  have hrz (i : Fin g) (z : ℂ) (hz : z.re ≤ β) (hz' : 1 - z.re < ℓ / 4) :
      mr i (z.re, z.im) = (Z (.inl i)).mass z ∧
        mr' i (z.re, z.im) = fderiv ℝ (Z (.inl i)).mass z I ∧
        sr i (z.re, z.im) = (Z (.inl i)).shear z ∧
          sr' i (z.re, z.im) = fderiv ℝ (Z (.inl i)).shear z I := by
    rcases le_total 1 z.re with h1 | h1
    · have h2 := (hr i z.re z.im).1
      rwa [max_eq_left h1, min_eq_right hz] at h2
    · obtain ⟨-, -, -, -, h2⟩ := (Z (.inl i)).wall_le hK₁ hκ ((hr' i z).trans_lt hz')
      obtain ⟨h2, h3, h4, h5⟩ := h2 ⟨by linarith [hℓ.2], h1⟩
      rw [h2, h3, h4, h5]
      obtain ⟨h2, h3, h4, h5⟩ := hr0 i z.re z.im h1
      exact ⟨h2, h3, h4, h5⟩
  refine ⟨fun i => ml i - mr i, fun i => ml' i - mr' i, fun i => sl i + sr i,
    fun i => sl' i + sr' i, fun i => ?_, fun j z hz hzj => ?_⟩
  · obtain ⟨Sl, hSl⟩ := (Z (.inr i)).isWalled univ K₁ isOpen_univ hK₁ fun x _ =>
      mul_le_of_le_one_right hK₁ (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x]))
    obtain ⟨Sr, hSr⟩ := (Z (.inl i)).isWalled univ K₁ isOpen_univ hK₁ fun x _ =>
      mul_le_of_le_one_right hK₁ (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x]))
    set B : Set ℝ := (Z (.inr i)).layer ∪ (Z (.inl i)).layer with hB
    have hA : 0 ≤ K₁ / (4 * D.μ) := by positivity
    have hB' {B' : Set ℝ} (h : B' ⊆ B) (s : ℝ) : B'.indicator (fun _ => K₁ / (4 * D.μ)) s ≤
        B.indicator (fun _ => 2 * K₁ / (4 * D.μ)) s :=
      (indicator_le_indicator_of_subset h (fun _ => hA) s).trans
        (indicator_le_indicator (by gcongr; linarith))
    have hB0 (s : ℝ) : 0 ≤ B.indicator (fun _ => 2 * K₁ / (4 * D.μ)) s :=
      indicator_nonneg (fun _ _ => by positivity) s
    set k : ℝ := K₁ * Real.exp (κ / 4)
    have hk : 0 ≤ k := by positivity
    have hk' (t : ℝ) : k * Real.exp (-(κ / 4) * |t|) ≤ k :=
      mul_le_of_le_one_right hk (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t]))
    have key (s t : ℝ) (hs : s ∈ Icc α β) : let A := B.indicator (fun _ => 2 * K₁ / (4 * D.μ)) s
        let x := ml i (s, t) - mr i (s, t)
        (s ≤ 0 → 0 ≤ A + x) ∧ (1 ≤ s → x ≤ A) ∧ |sl i (s, t) + sr i (s, t)| ≤ A ∧
          |ml' i (s, t) - mr' i (s, t)| + 2 * |sl' i (s, t) + sr' i (s, t)| ≤
            3 * k * (|x| + A) := by
      intro A x
      have hA0 : 0 ≤ A := hB0 s
      have hle {A' y y' y'' : ℝ} (h1 : |y'| ≤ k * Real.exp (-(κ / 4) * |t|) * (A' + |y|))
          (h2 : |y''| ≤ k * Real.exp (-(κ / 4) * |t|) * A') (h3 : A' ≤ A) (h4 : 0 ≤ A') :
          |y'| + 2 * |y''| ≤ 3 * k * (|y| + A) := by
        have h5 := h1.trans (mul_le_mul_of_nonneg_right (hk' t) (by positivity))
        have h6 := h2.trans (mul_le_mul_of_nonneg_right (hk' t) h4)
        have h7 := mul_le_mul_of_nonneg_left h3 hk
        nlinarith [mul_nonneg hk (abs_nonneg y)]
      rcases le_total s 0 with h | h
      · obtain ⟨h1, h2, h3, h4⟩ := hr0 i s t (by linarith)
        obtain ⟨h5, h6, h7, h8⟩ := hlz i ⟨s, t⟩ hs.1 (h.trans_lt (by linarith [hℓ.1]))
        obtain ⟨k1, k2, k3, k4, -⟩ := (Z (.inr i)).wall_le hK₁ hκ (z := ⟨s, t⟩)
          ((hl' i _).trans_lt (h.trans_lt (by linarith [hℓ.1])))
        have k5 := hB' (B' := (Z (.inr i)).layer) subset_union_left s
        have k6 : 0 ≤ (Z (.inr i)).layer.indicator (fun _ => K₁ / (4 * D.μ)) s :=
          indicator_nonneg (fun _ _ => hA) s
        have hx : x = (Z (.inr i)).mass ⟨s, t⟩ := (congrArg₂ (· - ·) h5 h1).trans (sub_zero _)
        simp only [h2, h3, h4, sub_zero, add_zero]
        rw [h6, h7, h8, hx]
        exact ⟨fun _ => k1.trans (add_le_add_left k5 _), fun h' => by linarith, k2.trans k5,
          hle k3 k4 k5 k6⟩
      rcases le_total s 1 with h' | h'
      · obtain ⟨h1, h2, h3, h4⟩ := hr0 i s t h'
        obtain ⟨h5, h6, h7, h8⟩ := hl0 i s t h
        have hx : x = 0 := (congrArg₂ (· - ·) h5 h1).trans (sub_zero 0)
        simp only [h2, h3, h4, h6, h7, h8, hx, sub_zero, add_zero, abs_zero, mul_zero, zero_add]
        exact ⟨fun _ => hA0, fun _ => hA0, hA0, by positivity⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hl0 i s t h
        obtain ⟨h5, h6, h7, h8⟩ := hrz i ⟨s, t⟩ hs.2
          (by linarith [hℓ.1, h', show (⟨s, t⟩ : ℂ).re = s from rfl])
        obtain ⟨k1, k2, k3, k4, -⟩ := (Z (.inl i)).wall_le hK₁ hκ (z := ⟨s, t⟩)
          ((hr' i _).trans_lt (by linarith [hℓ.1, h', show (⟨s, t⟩ : ℂ).re = s from rfl]))
        have k5 := hB' (B' := (Z (.inl i)).layer) subset_union_right s
        have k6 : 0 ≤ (Z (.inl i)).layer.indicator (fun _ => K₁ / (4 * D.μ)) s :=
          indicator_nonneg (fun _ _ => hA) s
        have hx : x = -(Z (.inl i)).mass ⟨s, t⟩ := (congrArg₂ (· - ·) h1 h5).trans (zero_sub _)
        simp only [h2, h3, h4, zero_sub, zero_add, abs_neg]
        rw [h6, h7, h8, hx, abs_neg]
        exact ⟨fun h' => by linarith, fun _ => by linarith, k2.trans k5, hle k3 k4 k5 k6⟩
    refine ⟨fun t => ⟨hSl.measurableSet.union hSr.measurableSet, ?_, fun {s} hs => ?_,
      fun {s} hs => ?_, fun {s} hs => ?_, fun {s} hs => ?_⟩, fun {s} _ t => ?_, fun {s} _ t => ?_,
      fun {s} hs t => ?_⟩
    · refine ((measure_union_le _ _).trans (add_le_add hSl.volume_le hSr.volume_le)).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    · obtain ⟨h1, -, h2, -⟩ := hl0 i s t hs.1
      obtain ⟨h3, -, h4, -⟩ := hr0 i s t hs.2
      change ml i (s, t) - mr i (s, t) = 0 ∧ sl i (s, t) + sr i (s, t) = 0
      rw [h1, h2, h3, h4]
      simp
    · exact neg_le_iff_add_nonneg'.2 ((key s t ⟨hs.1, by linarith [hs.2]⟩).1 hs.2)
    · exact (key s t ⟨by linarith [hs.1], hs.2⟩).2.1 hs.1
    · exact (key s t hs).2.2.1
    · exact ((hl i s t).2.1.sub (hr i s t).2.1)
    · exact ((hl i s t).2.2.add (hr i s t).2.2)
    · exact (key s t hs).2.2.2
  · obtain i | i := j
    · have h1 : 1 - z.re < ℓ / 4 := (hr' i z).symm.trans_lt hzj
      have h2 : 0 ≤ z.re := by linarith [hℓ.2]
      change ml i _ - mr i _ = -1 * (Z (.inl i)).mass z ∧ sl i _ + sr i _ = _
      rw [(hl0 i _ z.im h2).1, (hl0 i _ z.im h2).2.2.1, (hrz i z hz.2 h1).1,
        (hrz i z hz.2 h1).2.2.1]
      exact ⟨by ring, zero_add _⟩
    · have h1 : z.re < ℓ / 4 := (hl' i z).symm.trans_lt hzj
      have h2 : z.re ≤ 1 := by linarith [hℓ.2]
      change ml i _ - mr i _ = - -1 * (Z (.inr i)).mass z ∧ sl i _ + sr i _ = _
      rw [(hr0 i _ z.im h2).1, (hr0 i _ z.im h2).2.2.1, (hlz i z hz.1 h1).1,
        (hlz i z hz.1 h1).2.2.1]
      exact ⟨by ring, add_zero _⟩

omit [T2Space M] [CompactSpace M] in
/-- If the handles are small, the sheets end near the edges of the pages. -/
theorem exists_neg_le_back (F : PlugField o ι a b c thin T L) (H : Handle w d) (hδ : 0 < δ)
    (hν : ∀ j, IsSqueeze w δ (P j) (ν j)) (hε : ε ≤ 1 / 4) (R : Fin g ⊕ Fin g → RaySheet w d)
    (r₀ : ℝ) {L₀ : ℝ} (hL₀ : 0 < L₀) : ∃ t₀ > 0, ∀ {K κ ℓ a₀ a₁ b₁ t K₁ h : ℝ}
      {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}
      {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t}, t ≤ t₀ →
      ∀ j (Z : D.EdgeSheet (R j) K₁ h r₀ j), -L₀ ≤ Z.back - 8 * D.μ := by
  have h1 (j : Fin g ⊕ Fin g) : ∃ τ₀, ∀ τ, (R j).radius τ = r₀ → τ = τ₀ := by
    by_cases h1 : ∃ τ₀, (R j).radius τ₀ = r₀
    · obtain ⟨τ₀, h1⟩ := h1
      exact ⟨τ₀, fun τ h2 => (R j).strictMono_radius.injective (h2.trans h1.symm)⟩
    · exact ⟨0, fun τ h2 => absurd ⟨τ, h2⟩ h1⟩
  choose τ₀ hτ₀ using h1
  obtain ⟨C, hC⟩ := Finite.exists_le fun j => |τ₀ j|
  obtain ⟨t₁, ht₁, h2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (AlignedField.eventually_delay_le (F := F) (ε := ε) hδ hν H (by positivity : 0 < L₀ / 8))
  replace ht₁ : 0 < t₁ := ht₁
  refine ⟨min t₁ (L₀ / (4 * (|C| + 4))), by positivity,
    fun {K κ ℓ a₀ a₁ b₁ t K₁ h q X D} ht j Z => ?_⟩
  have hμ := D.pos
  have h3 := h2 ⟨hμ, D.le.trans (ht.trans (min_le_left _ _))⟩ D.field D.isRaised.stretch_eq j
  have h4 := hτ₀ j _ Z.radius_back
  rw [div_eq_iff hμ.ne'] at h4
  have h5 : D.μ * (4 * (|C| + 4)) ≤ L₀ :=
    (le_div_iff₀ (by positivity)).1 (D.le.trans (ht.trans (min_le_right _ _)))
  have h6 : -(|C| * D.μ) ≤ τ₀ j * D.μ := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [neg_abs_le (τ₀ j), hC j, le_abs_self C]) hμ.le
  have h7 : Z.back ≤ 0 := Z.isBarrier.le.trans Z.isBarrier.nonpos
  nlinarith

/-- The coefficients of the linearised equation behind the edges of the pages are those of the
walls, up to bounded terms. -/
theorem DiscSetting.IsWideLift.norm_sub_wallMap_le {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {F : PlugField o ι a b c thin T L} [RiemannSurface S] [CompactSpace S] [Nonempty S]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g} {ξ : StripSections g p}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X t}
    {R : Fin g ⊕ Fin g → RaySheet w d} {Z : ∀ j, D.EdgeSheet (R j) K₁ h r₀ j}
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {ℓ' ρ N : ℝ} {K' : ℝ → ℝ} {π : ℝ × M → ℂ}
    {Λ Λ' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {A C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hD : D.IsWideLift Z Φ ξ G ℓ' ρ N K' π Λ Λ' A C) (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') {s : ℝ}
    {i : Fin g} {z : ℂ} (hz : z ∈ D.stripPart Z s i) (hz' : z.re ∉ Icc 0 1) {m c' : Fin g → ℝ}
    (hm : ∀ j : Fin g ⊕ Fin g, j.elim id id = i → (edgeCoord (zeroSign j) z).re < ℓ / 4 →
      m i = -zeroSign j * (Z j).mass z ∧ c' i = (Z j).shear z) (b : EuclideanSpace ℂ (Fin g)) :
    ‖A z b i - b i‖ ≤ ‖b i‖ / 8 ∧ ‖C z b i - wallMap m c' b i‖ ≤ K₁ * ‖b i‖ := by
  have key (j : Fin g ⊕ Fin g) (hj : j.elim id id = i)
      (hj' : (edgeCoord (zeroSign j) z).re ∈ Ioo ((Z j).back - 8 * D.μ) 0) :
      ‖A z b i - b i‖ ≤ ‖b i‖ / 8 ∧ ‖C z b i - wallMap m c' b i‖ ≤ K₁ * ‖b i‖ := by
    obtain ⟨-, -, -, h1, h2⟩ := hD.sheet_eq j z ⟨hj'.1, hj'.2.trans hℓ'⟩ b
    have h3 : (edgeCoord (zeroSign j) z).re ∈ Ioo ((Z j).back - 8 * D.μ) (ℓ / 4) :=
      ⟨hj'.1, by linarith [hj'.2]⟩
    obtain ⟨h4, h5⟩ := hm j hj h3.2
    rw [hj] at h1 h2
    rw [h1, h2, wallMap_apply, h4, h5]
    refine ⟨?_, (congrArg norm ?_).trans_le ((Z j).norm_term_sub_le z h3 (b i))⟩
    · rw [← sub_one_mul, norm_mul]
      linarith [mul_le_mul_of_nonneg_right ((Z j).norm_turn_sub_le z h3).1 (norm_nonneg (b i))]
    · push_cast
      ring
  rcases lt_or_ge z.re 0 with h1 | h1
  · refine key (.inr i) rfl ?_
    have h2 : (edgeCoord (zeroSign (.inr i)) z).re = z.re := by
      change 1 / 2 + -1 * (1 / 2 - z.re) = _
      ring
    exact h2 ▸ ⟨hz.1.1, h1⟩
  · refine key (.inl i) rfl ?_
    have h2 : (edgeCoord (zeroSign (.inl i)) z).re = 1 - z.re := by
      change 1 / 2 + 1 * (1 / 2 - z.re) = _
      ring
    have h3 : 1 < z.re := not_le.1 fun h3 => hz' ⟨h1, h3⟩
    have h4 : z.re < 1 - ((Z (.inl i)).back - 8 * D.μ) := hz.1.2
    exact h2 ▸ ⟨by linarith, by linarith⟩

end SeibergWitten.HeegaardPlug
