/-
A fibre chart in which a given crossing of regular cores is standard, over a given neighbourhood.
-/
import Canon.Lemmas.Skein.Fibred.StandardChart

/-!
# A standard chart at a given crossing, over a given neighbourhood

Let `p : M → F` be a fibred map from an oriented three-manifold and let `c` be a system of core
curves whose shadows are regular.  At every crossing `y₀` of the shadows and for every
neighbourhood `U` of `y₀` in `F`, there is a fibre chart in which the two branches through `y₀`
are the two cores of the standard crossing of the skein relation
(`Skein.Fibred.IsStandardCores`) and whose square `|x| ≤ 4`, `|y| ≤ 4` lies over `U`.  So the
two smoothings of the crossing change the curves only over `U`.

The construction is that of `Skein.Fibred.exists_isStandardCores`, at the given crossing; the
scale of the chart is chosen so small that the square lies over `U`.

## Main results

* `Skein.Fibred.exists_isStandardCores_near`: a standard chart at a given crossing whose square
  lies over a given neighbourhood of the crossing.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- **A standard chart at a given crossing, over a given neighbourhood.**  A core system with
regular shadows is standard at any given crossing `y₀` of its shadows in some fibre chart, and
for every neighbourhood `U` of `y₀` the chart can be chosen so that its square `|x| ≤ 4`,
`|y| ≤ 4` lies over `U`.  Nothing is moved: the chart is a fibre chart at the crossing followed
by a map of `ℝ³` over a diffeomorphism of the plane which carries the two coordinate axes, near
the origin, to the shadows of the two branches, and which on every vertical line is affine; the
scale of the diffeomorphism is small. -/
theorem exists_isStandardCores_near [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c univ) {y₀ : F} (hy : y₀ ∈ crossingSet p c) {U : Set F}
    (hU : U ∈ 𝓝 y₀) :
    ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 3) → M) (i₁ i₂ : Fin n) (t₁ c₁ t₂ c₂ : ℝ),
      IsStandardCores o p c e φ i₁ i₂ t₁ c₁ t₂ c₂ ∧ p (c i₁ t₁) = y₀ ∧
        ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 4 → |q 1| ≤ 4 → p (φ q) ∈ U := by
  obtain ⟨i₁, i₂, s₁, s₂, h1, h2, hne⟩ := hy
  have h12 : p (c i₁ s₁) = p (c i₂ s₂) := h1.trans h2.symm
  obtain ⟨e, ψ, hψ, hsrc⟩ := hp _ (hc.2.2.2.2 i₁ s₁)
  have hsrc₂ : p (c i₂ s₂) ∈ e.source := h12 ▸ hsrc
  -- the two branches in the chart, as smooth curves of `ℝ³`
  have hbranch : ∀ (i : Fin n) (s : ℝ), p (c i s) ∈ e.source →
      ∃ (g : ℝ → EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r ∧ ContDiff ℝ ∞ g ∧
        ∀ x, |x| ≤ r → ψ (g x) = c i (s + x) ∧
          Reidemeister.shadowL (g x) = e (p (c i (s + x))) := by
    intro i s hs
    have hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun x : ℝ => c i (s + x) :=
      (hc.1 i).comp (contMDiff_const.add contMDiff_id)
    have hU : IsOpen {x : ℝ | c i (s + x) ∈ range ψ} :=
      hψ.isOpen_range.preimage hsm.continuous
    have h0 : (0 : ℝ) ∈ {x : ℝ | c i (s + x) ∈ range ψ} := by
      rw [mem_ofPred_eq, add_zero]
      exact hψ.mem_range _ (hc.2.2.2.2 i s) hs
    obtain ⟨g, r, hr, hg, heq⟩ := exists_contDiff_eq_of_abs_le hU h0
      fun x hx => (hψ.deriv_chart_shadow hsm.contMDiffAt hx).1
    refine ⟨g, r, hr, hg, fun x hx => ?_⟩
    obtain ⟨hxU, hgx⟩ := heq x hx
    rw [hgx]
    exact ⟨hψ.apply_fibreInv hxU, (hψ.chart_proj_fibreInv hxU).symm⟩
  obtain ⟨g₁, r₁, hr₁, hg₁, hb₁⟩ := hbranch i₁ s₁ hsrc
  obtain ⟨g₂, r₂, hr₂, hg₂, hb₂⟩ := hbranch i₂ s₂ hsrc₂
  have hb₁0 := hb₁ 0 (by simpa using hr₁.le)
  have hb₂0 := hb₂ 0 (by simpa using hr₂.le)
  rw [add_zero] at hb₁0 hb₂0
  -- the shadows of the two branches, and their straightening
  have hσ₁ : ContDiff ℝ ∞ fun x => Reidemeister.shadowL (g₁ x) :=
    Reidemeister.shadowL.contDiff.comp hg₁
  have hσ₂ : ContDiff ℝ ∞ fun x => Reidemeister.shadowL (g₂ x) :=
    Reidemeister.shadowL.contDiff.comp hg₂
  have h0 : Reidemeister.shadowL (g₁ 0) = Reidemeister.shadowL (g₂ 0) := by
    rw [hb₁0.2, hb₂0.2, h12]
  have hderiv : ∀ (i : Fin n) (s : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r →
      (∀ x, |x| ≤ r → ψ (g x) = c i (s + x) ∧
        Reidemeister.shadowL (g x) = e (p (c i (s + x)))) →
      deriv (fun x => Reidemeister.shadowL (g x)) 0 = deriv (fun s => e (p (c i s))) s := by
    intro i s g r hr hb
    have heq : (fun x => Reidemeister.shadowL (g x)) =ᶠ[𝓝 0] fun x => e (p (c i (s + x))) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      exact (hb x hx.le).2
    rw [heq.deriv_eq, deriv_comp_const_add (fun s => e (p (c i s))) s 0, add_zero]
  have hdet : Diagram.planeDet (deriv (fun x => Reidemeister.shadowL (g₁ x)) 0)
      (deriv (fun x => Reidemeister.shadowL (g₂ x)) 0) ≠ 0 := by
    rw [hderiv i₁ s₁ g₁ r₁ hr₁ hb₁, hderiv i₂ s₂ g₂ r₂ hr₂ hb₂]
    exact Diagram.planeDet_ne_zero_of_linearIndependent
      (hreg.2.1 e ψ hψ i₁ i₂ s₁ s₂ (mem_univ _) hsrc h12 hne)
  obtain ⟨ψs, ρ, v₁, v₂, σ, -, -, hρ, hv₁, hv₂, hσ, hst₁, hst₂⟩ :=
    Diagram.exists_diffeomorph_family_straighten hσ₁ hσ₂ h0 hdet
  have hσσ : σ * σ = 1 := by
    rcases (abs_eq (zero_le_one' ℝ)).1 hσ with h | h <;> rw [h] <;> norm_num
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = Reidemeister.shadowL (g₁ 0) := ⟨_, rfl⟩
  rw [← ha₀] at hst₁ hst₂
  have ha₀e : a₀ = e (p (c i₁ s₁)) := ha₀.trans hb₁0.2
  have hDa : ψs 1 a₀ = a₀ := by
    have h := hst₁ 0 (by simpa using hρ.le)
    rw [← ha₀, mul_zero] at h
    rw [h]
    have hz : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext i
      fin_cases i <;> simp
    rw [hz, add_zero]
  have hDsa : (ψs 1).symm a₀ = a₀ := by
    rw [← hDa, (ψs 1).symm_apply_apply, hDa]
  -- the scale
  obtain ⟨δ, hδ, hδ₁, hδ₂, hδρ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ r₁ ∧ δ ≤ r₂ ∧ δ ≤ ρ :=
    ⟨min (min r₁ r₂) ρ, lt_min (lt_min hr₁ hr₂) hρ, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  obtain ⟨rc, hrc, hcol⟩ := hreg.exists_pos_column hp hc hψ hsrc h12 hne hδ
  obtain ⟨η, hη, hηD⟩ := Metric.continuousAt_iff.1
    ((ψs 1).symm.continuous.continuousAt (x := a₀)) rc hrc
  rw [hDsa] at hηD
  -- the points of the plane near `a₀` lie over the neighbourhood `U`
  obtain ⟨θ, hθ, hθU⟩ : ∃ θ : ℝ, 0 < θ ∧
      ∀ w : EuclideanSpace ℝ (Fin 2), dist w a₀ < θ → e.symm ((ψs 1).symm w) ∈ U := by
    have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) => e.symm ((ψs 1).symm w)) a₀ :=
      (hψ.continuous_symm.comp (ψs 1).symm.continuous).continuousAt
    have hval : e.symm ((ψs 1).symm a₀) = y₀ := by rw [hDsa, ha₀e, e.left_inv hsrc, h1]
    have hmem : (fun w : EuclideanSpace ℝ (Fin 2) => e.symm ((ψs 1).symm w)) ⁻¹' U ∈ 𝓝 a₀ :=
      hcont.preimage_mem_nhds (by rw [hval]; exact hU)
    obtain ⟨θ, hθ, hball⟩ := Metric.mem_nhds_iff.1 hmem
    exact ⟨θ, hθ, fun w hw => hball (Metric.mem_ball.2 hw)⟩
  obtain ⟨l, hl, hl₁, hl₂, hlη, hlθ⟩ : ∃ l : ℝ, 0 < l ∧ 4 * l ≤ δ * v₁ ∧ 4 * l ≤ δ * v₂ ∧
      8 * l < η ∧ 8 * l < θ := by
    refine ⟨min (δ * v₁ / 4) (min (δ * v₂ / 4) (min (η / 16) (θ / 16))), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
        (by positivity)))
    · linarith [min_le_left (δ * v₁ / 4) (min (δ * v₂ / 4) (min (η / 16) (θ / 16)))]
    · linarith [(min_le_right (δ * v₁ / 4) (min (δ * v₂ / 4) (min (η / 16) (θ / 16)))).trans
        (min_le_left _ _)]
    · linarith [((min_le_right (δ * v₁ / 4) (min (δ * v₂ / 4) (min (η / 16) (θ / 16)))).trans
        (min_le_right _ _)).trans (min_le_left _ _)]
    · linarith [((min_le_right (δ * v₁ / 4) (min (δ * v₂ / 4) (min (η / 16) (θ / 16)))).trans
        (min_le_right _ _)).trans (min_le_right _ _)]
  -- the map of the plane, the slope and the height function
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = (g₁ 0 2 - g₂ 0 2) / 2 := ⟨_, rfl⟩
  have hβ : β ≠ 0 := by
    rw [hβdef]
    intro h
    have h2 : g₁ 0 2 = g₂ 0 2 := by linarith
    have hg : g₁ 0 = g₂ 0 := by
      ext i
      fin_cases i
      · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h0
      · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h0
      · exact h2
    have hcc : c i₁ s₁ = c i₂ s₂ := by rw [← hb₁0.1, ← hb₂0.1, hg]
    exact hne (hc.2.2.2.1 i₁ i₂ s₁ s₂ hcc)
  obtain ⟨k, hkdef⟩ : ∃ k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      k = fun z => (ψs 1).symm (a₀ + l • z) := ⟨_, rfl⟩
  obtain ⟨k', hk'def⟩ : ∃ k' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      k' = fun w => l⁻¹ • (ψs 1 w - a₀) := ⟨_, rfl⟩
  obtain ⟨α, hαdef⟩ : ∃ α : EuclideanSpace ℝ (Fin 2) → ℝ,
      α = fun z => g₁ (l * z 0 / v₁) 2 - β * hill (z 0) +
        (g₂ (σ * l * z 1 / v₂) 2 + β * hill (z 1)) - (g₁ 0 2 - β) := ⟨_, rfl⟩
  have hk : ContDiff ℝ ∞ k := by
    rw [hkdef]
    exact (ψs 1).symm.contDiff.comp (contDiff_const.add (contDiff_id.const_smul l))
  have hk' : ContDiff ℝ ∞ k' := by
    rw [hk'def]
    exact ((ψs 1).contDiff.sub contDiff_const).const_smul l⁻¹
  have hkk' : ∀ z, k' (k z) = z := by
    intro z
    rw [hkdef, hk'def]
    simp only [Diffeomorph.apply_symm_apply, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hl.ne', one_smul]
  have hk'k : ∀ w, k (k' w) = w := by
    intro w
    rw [hkdef, hk'def]
    simp only [smul_smul, mul_inv_cancel₀ hl.ne', one_smul, add_sub_cancel,
      Diffeomorph.symm_apply_apply]
  have hcoord : ∀ j : Fin 2, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => z j :=
    fun j => contDiff_euclidean.1 contDiff_id j
  have hthird : ∀ {g : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun x => g x 2 := fun hg => contDiff_euclidean.1 hg 2
  have hα : ContDiff ℝ ∞ α := by
    rw [hαdef]
    exact ((((hthird hg₁).comp ((contDiff_const.mul (hcoord 0)).div_const v₁)).sub
      (contDiff_const.mul (contDiff_hill.comp (hcoord 0)))).add
      (((hthird hg₂).comp ((contDiff_const.mul (hcoord 1)).div_const v₂)).add
        (contDiff_const.mul (contDiff_hill.comp (hcoord 1))))).sub contDiff_const
  have hα_apply : ∀ a b : ℝ, α !₂[a, b] = g₁ (l * a / v₁) 2 - β * hill a +
      (g₂ (σ * l * b / v₂) 2 + β * hill b) - (g₁ 0 2 - β) := by
    intro a b
    rw [hαdef]
    simp
  obtain ⟨τ, e', hτ, hchart⟩ := hψ.exists_comp_fibreShift hk hk' hkk' hk'k hα hβ
  have hττ : τ * τ = 1 := by
    rcases (abs_eq (zero_le_one' ℝ)).1 hτ with h | h <;> rw [h] <;> norm_num
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hττ; norm_num at hττ
  have hhillτ : ∀ y : ℝ, hill (τ * y) = hill y := by
    intro y
    rcases (abs_eq (zero_le_one' ℝ)).1 hτ with h | h
    · rw [h, one_mul]
    · rw [h, neg_one_mul, hill_neg]
  -- the two strands in the new chart
  have hover : ∀ x : ℝ, |x| ≤ 4 → ψ (fibreShift k α β !₂[x, 0, hill x]) =
      c i₁ (s₁ + l / v₁ * x) := by
    intro x hx
    have hϑ : |l * x / v₁| ≤ δ := by
      rw [abs_div, abs_mul, abs_of_pos hl, abs_of_pos hv₁, div_le_iff₀ hv₁]
      nlinarith
    have hD := hst₁ (l * x / v₁) (hϑ.trans hδρ)
    have hkx : k !₂[x, 0] = Reidemeister.shadowL (g₁ (l * x / v₁)) := by
      rw [hkdef]
      show (ψs 1).symm (a₀ + l • (!₂[x, 0] : EuclideanSpace ℝ (Fin 2))) = _
      have e1 : a₀ + l • (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) =
          a₀ + !₂[v₁ * (l * x / v₁), 0] := by
        congr 1
        ext i
        fin_cases i
        · simp
          field_simp
        · simp
      rw [e1, ← hD, (ψs 1).symm_apply_apply]
    have hpt : fibreShift k α β !₂[x, 0, hill x] = g₁ (l * x / v₁) := by
      ext i
      fin_cases i
      · simp [fibreShift, hkx]
      · simp [fibreShift, hkx]
      · simp [fibreShift, hα_apply, hill_zero, hβdef]
        ring
    rw [hpt, (hb₁ _ (hϑ.trans hδ₁)).1]
    congr 2
    ring
  have hunder : ∀ y : ℝ, |y| ≤ 4 → ψ (fibreShift k α β !₂[0, τ * y, -hill y]) =
      c i₂ (s₂ + σ * τ * l / v₂ * y) := by
    intro y hy
    have hϑ : |σ * τ * l * y / v₂| ≤ δ := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, hσ, hτ, abs_of_pos hl, abs_of_pos hv₂,
        div_le_iff₀ hv₂]
      nlinarith
    have hD := hst₂ (σ * τ * l * y / v₂) (hϑ.trans hδρ)
    have e2 : σ * v₂ * (σ * τ * l * y / v₂) = l * (τ * y) := by
      have h : σ * v₂ * (σ * τ * l * y / v₂) = σ * σ * (τ * l * y) := by
        field_simp
      rw [h, hσσ]
      ring
    have hky : k !₂[0, τ * y] = Reidemeister.shadowL (g₂ (σ * τ * l * y / v₂)) := by
      rw [hkdef]
      show (ψs 1).symm (a₀ + l • (!₂[0, τ * y] : EuclideanSpace ℝ (Fin 2))) = _
      have e1 : a₀ + l • (!₂[0, τ * y] : EuclideanSpace ℝ (Fin 2)) =
          a₀ + !₂[0, σ * v₂ * (σ * τ * l * y / v₂)] := by
        congr 1
        ext i
        fin_cases i
        · simp
        · simp [e2]
      rw [e1, ← hD, (ψs 1).symm_apply_apply]
    have hpt : fibreShift k α β !₂[0, τ * y, -hill y] = g₂ (σ * τ * l * y / v₂) := by
      ext i
      fin_cases i
      · simp [fibreShift, hky]
      · simp [fibreShift, hky]
      · have e3 : σ * l * (τ * y) / v₂ = σ * τ * l * y / v₂ := by ring
        simp [fibreShift, hα_apply, hill_zero, hhillτ, e3]
    rw [hpt, (hb₂ _ (hϑ.trans hδ₂)).1]
    congr 2
    ring
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσσ; norm_num at hσσ
  have hφ : ∀ q : EuclideanSpace ℝ (Fin 3),
      p (ψ (fibreShift k α β !₂[q 0, τ * q 1, q 2])) = e.symm (k !₂[q 0, τ * q 1]) := by
    intro q
    rw [hψ.proj, shadow_fibreShift]
    simp
  have hvec3 : ∀ a b d : ℝ,
      (!₂[(!₂[a, b, d] : EuclideanSpace ℝ (Fin 3)) 0,
        τ * (!₂[a, b, d] : EuclideanSpace ℝ (Fin 3)) 1,
        (!₂[a, b, d] : EuclideanSpace ℝ (Fin 3)) 2] : EuclideanSpace ℝ (Fin 3)) =
        !₂[a, τ * b, d] := by
    intro a b d
    ext j
    fin_cases j <;> simp
  have hnorm : ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 4 → |q 1| ≤ 4 →
      ‖(!₂[q 0, τ * q 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ 8 := by
    intro q hq0 hq1
    have hsplit : (!₂[q 0, τ * q 1] : EuclideanSpace ℝ (Fin 2)) =
        !₂[q 0, 0] + !₂[0, τ * q 1] := by
      ext j
      fin_cases j <;> simp
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [Diagram.norm_vec_zero_right, Diagram.norm_vec_zero_left, abs_mul, hτ, one_mul]
    linarith
  refine ⟨e', _, i₁, i₂, s₁, l / v₁, s₂, σ * τ * l / v₂, ⟨hchart, (div_pos hl hv₁).ne',
    div_ne_zero (mul_ne_zero (mul_ne_zero hσ0 hτ0) hl.ne') hv₂.ne', fun x hx => ?_,
    fun y hy => ?_, fun i s q hq0 hq1 hpq => ?_⟩, h1, fun q hq0 hq1 => ?_⟩
  · show c i₁ _ = ψ (fibreShift k α β _)
    rw [hvec3, mul_zero]
    exact (hover x (abs_le.2 hx)).symm
  · show c i₂ _ = ψ (fibreShift k α β _)
    rw [hvec3]
    exact (hunder y (abs_le.2 hy)).symm
  · have hpq' : p (c i s) = e.symm (k !₂[q 0, τ * q 1]) := hpq.trans (hφ q)
    have htar : k !₂[q 0, τ * q 1] ∈ e.target := by
      rw [hψ.target_eq]
      trivial
    have hs : p (c i s) ∈ e.source := by
      rw [hpq']
      exact e.map_target htar
    have hw : e (p (c i s)) = k !₂[q 0, τ * q 1] := by rw [hpq', e.right_inv htar]
    have hnorm := hnorm q hq0 hq1
    have hdist : dist (e (p (c i s))) (e (p (c i₁ s₁))) ≤ rc := by
      rw [hw, ← ha₀e, hkdef]
      refine (hηD ?_).le
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]
      exact (mul_le_mul_of_nonneg_left hnorm hl.le).trans_lt ((mul_comm l 8).trans_lt hlη)
    have hDw : ∀ w : EuclideanSpace ℝ (Fin 2), w = k !₂[q 0, τ * q 1] →
        ψs 1 w = a₀ + l • (!₂[q 0, τ * q 1] : EuclideanSpace ℝ (Fin 2)) := by
      intro w hw'
      rw [hw', hkdef]
      exact (ψs 1).apply_symm_apply _
    rcases hcol i s hs hdist with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩
    · left
      have hper : c i s = c i (s₁ + (s - s₁ - m)) := by
        rw [← hc.apply_add_intCast i (s₁ + (s - s₁ - m)) m]
        congr 1
        ring
      have hsh := (hb₁ _ (hm.le.trans hδ₁)).2
      rw [← hper, hw] at hsh
      have hvec : (!₂[v₁ * (s - s₁ - m), 0] : EuclideanSpace ℝ (Fin 2)) =
          l • (!₂[q 0, τ * q 1] : EuclideanSpace ℝ (Fin 2)) :=
        add_left_cancel ((hst₁ _ (hm.le.trans hδρ)).symm.trans (hDw _ hsh))
      have e0 : v₁ * (s - s₁ - m) = l * q 0 := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hvec
      have e1 : (0 : ℝ) = l * (τ * q 1) := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hvec
      have hq1' : q 1 = 0 := by
        rcases mul_eq_zero.1 e1.symm with h | h
        · exact absurd h hl.ne'
        · exact (mul_eq_zero.1 h).resolve_left hτ0
      refine ⟨hq1', ?_⟩
      show c i s = ψ (fibreShift k α β _)
      rw [hvec3, mul_zero, hover (q 0) hq0, hper]
      congr 2
      field_simp
      linarith
    · right
      have hper : c i s = c i (s₂ + (s - s₂ - m)) := by
        rw [← hc.apply_add_intCast i (s₂ + (s - s₂ - m)) m]
        congr 1
        ring
      have hsh := (hb₂ _ (hm.le.trans hδ₂)).2
      rw [← hper, hw] at hsh
      have hvec : (!₂[0, σ * v₂ * (s - s₂ - m)] : EuclideanSpace ℝ (Fin 2)) =
          l • (!₂[q 0, τ * q 1] : EuclideanSpace ℝ (Fin 2)) :=
        add_left_cancel ((hst₂ _ (hm.le.trans hδρ)).symm.trans (hDw _ hsh))
      have e0 : (0 : ℝ) = l * q 0 := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hvec
      have e1 : σ * v₂ * (s - s₂ - m) = l * (τ * q 1) := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hvec
      have hq0' : q 0 = 0 := (mul_eq_zero.1 e0.symm).resolve_left hl.ne'
      refine ⟨hq0', ?_⟩
      show c i s = ψ (fibreShift k α β _)
      have hpar : (s - s₂ - m) * v₂ = σ * τ * l * q 1 := by
        linear_combination σ * e1 - v₂ * (s - s₂ - m) * hσσ
      rw [hvec3, hunder (q 1) hq1, hper]
      congr 2
      rw [div_mul_eq_mul_div, eq_div_iff hv₂.ne']
      exact hpar
  · rw [hφ q, hkdef]
    refine hθU _ ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]
    exact (mul_le_mul_of_nonneg_left (hnorm q hq0 hq1) hl.le).trans_lt
      ((mul_comm l 8).trans_lt hlθ)

end Skein.Fibred
