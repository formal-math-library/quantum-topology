/-
The class of a pointed torus as a function of the modulus and the points.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.PointedTorus
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.TorusBallFamily
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Atlas
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Exports

/-!
# The classes of pointed tori

The class of the pointed torus with given modulus and points is a function of these.  Along
analytic parameters it lifts holomorphically to the charts, so it is continuous, and where it is
injective it is open and counts the centre with the weight there.

## Main definitions

* `IsAdmissibleTorus τ a`: the points are distinct on the torus of modulus `τ`.
* `torusClass τ a`: the class.

## Main results

* `exists_torusClass_lift`, `continuousOn_torusClass`, `isOpen_image_torusClass`.
* `exists_openEmbedding_torusClass`: the open embeddings and their lifts.
-/

open Filter Topology Set Metric Function
open scoped ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {n : ℕ} {τ : ℂ} {a : Fin (n + 1) → ℂ}

/-- The modulus is in the upper half plane and the points are distinct modulo its periods. -/
def IsAdmissibleTorus (τ : ℂ) (a : Fin (n + 1) → ℂ) : Prop :=
  0 < τ.im ∧ ∀ i j, IsPeriod τ (a j - a i) → i = j

/-- Admissible points make a pointed torus. -/
theorem IsAdmissibleTorus.exists_isPointedTorus (h : IsAdmissibleTorus τ a) :
    ∃ C, IsPointedTorus τ a C :=
  Moduli.exists_isPointedTorus n.succ_pos h.1 h.2

/-- There are curves of genus one with any positive number of marks. -/
theorem nonempty_moduli_one (n : ℕ) : Nonempty (StableNodalCurve.Moduli 1 (n + 1)) := by
  obtain ⟨C, -⟩ := (show IsAdmissibleTorus Complex.I fun j : Fin (n + 1) => (j : ℂ) / (n + 1) from
    ⟨by simp, fun i j h => by
      have hn : (0 : ℝ) < n + 1 := by positivity
      have hlt : |(j : ℝ) - i| < n + 1 := by
        have hi : (i : ℝ) < n + 1 := by exact_mod_cast i.2
        have hj : (j : ℝ) < n + 1 := by exact_mod_cast j.2
        have : (0 : ℝ) ≤ i := by positivity
        have : (0 : ℝ) ≤ j := by positivity
        rw [abs_lt]
        constructor <;> linarith
      have hnorm : ‖((j : ℂ) / (n + 1) - (i : ℂ) / (n + 1))‖ < 1 := by
        rw [← sub_div, norm_div, show ((j : ℂ) - i) = ((((j : ℝ) - i : ℝ)) : ℂ) by simp,
          show ((n : ℂ) + 1) = (((n + 1 : ℝ)) : ℂ) by simp, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn, div_lt_one hn]
        exact hlt
      have := h.eq_zero_of_norm_lt hnorm (by simpa using hnorm)
      rw [sub_eq_zero, div_left_inj' (by exact_mod_cast hn.ne')] at this
      exact (Fin.ext (by exact_mod_cast this)).symm⟩).exists_isPointedTorus
  exact ⟨.mk C⟩

/-- The class of the torus of modulus `τ` with the points `a j`. -/
def torusClass (τ : ℂ) (a : Fin (n + 1) → ℂ) : StableNodalCurve.Moduli 1 (n + 1) :=
  @Classical.epsilon _ (nonempty_moduli_one n)
    fun x => ∃ C, IsPointedTorus τ a C ∧ StableNodalCurve.Moduli.mk C = x

/-- It is the class of every such pointed torus. -/
theorem torusClass_eq {C : StableNodalCurve 1 (n + 1)} (h : IsPointedTorus τ a C) :
    torusClass τ a = StableNodalCurve.Moduli.mk C := by
  obtain ⟨D, hD, hDx⟩ := @Classical.epsilon_spec _
    (fun x => ∃ C, IsPointedTorus τ a C ∧ StableNodalCurve.Moduli.mk C = x) ⟨_, C, h, rfl⟩
  exact hDx.symm.trans (hD.mk_eq h)

/-- The curves in the class of an admissible torus are smooth. -/
theorem nodes_eq_zero_of_mk_eq_torusClass (h : IsAdmissibleTorus τ a)
    {D : StableNodalCurve 1 (n + 1)} (hD : StableNodalCurve.Moduli.mk D = torusClass τ a) :
    D.nodes = 0 := by
  obtain ⟨C, hC⟩ := h.exists_isPointedTorus
  obtain ⟨e, he⟩ := mk_eq_mk_iff.1 (hD.trans (torusClass_eq hC))
  obtain ⟨he, -⟩ := he
  rw [nodePairs_eq_empty hC.1, image_eq_empty] at he
  rw [← ncard_nodePairs, he, ncard_empty]

variable {d : ℕ} {t : (Fin d → ℂ) → ℂ} {p : (Fin d → ℂ) → Fin (n + 1) → ℂ}
  {Ω : Set (Fin d → ℂ)}

/-- **Lifts into charts** which lift families. -/
theorem exists_torusClass_lift {c : OrbifoldChart d (StableNodalCurve.Moduli 1 (n + 1))}
    (hc : LiftsFamilies c) (hΩ : IsOpen Ω) (ht : ContDiffOn ℂ ω t Ω)
    (hp : ∀ j, ContDiffOn ℂ ω (fun b => p b j) Ω) (had : ∀ b ∈ Ω, IsAdmissibleTorus (t b) (p b))
    {b₀ : Fin d → ℂ} (hb₀ : b₀ ∈ Ω) {v : Fin d → ℂ} (hv : v ∈ c.source)
    (hcv : c.toFun v = torusClass (t b₀) (p b₀)) :
    ∃ ρ > (0 : ℝ), ball b₀ ρ ⊆ Ω ∧ ∃ ψ : (Fin d → ℂ) → Fin d → ℂ,
      DifferentiableOn ℂ ψ (ball b₀ ρ) ∧ MapsTo ψ (ball b₀ ρ) c.source ∧ ψ b₀ = v ∧
        ∀ b ∈ ball b₀ ρ, c.toFun (ψ b) = torusClass (t b) (p b) := by
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ b₀ hb₀
  set A : (Fin d → ℂ) → Fin d → ℂ := fun b => b₀ + (r : ℂ) • b with hA
  have hAd : ContDiff ℂ ω A := contDiff_const.add (contDiff_id.const_smul (r : ℂ))
  have hAm : MapsTo A (ball 0 1) (ball b₀ r) := fun b hb => by
    rw [mem_ball_iff_norm, hA, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hb)
  choose C hC using fun b : ball (0 : Fin d → ℂ) 1 =>
    (had _ (hrΩ (hAm b.2))).exists_isPointedTorus
  have hB : StableNodalCurve.IsBallFamily d C :=
    isBallFamily_of_tori (τ := t ∘ A) (a := fun j b => p (A b) j)
      (ht.comp hAd.contDiffOn (hAm.mono_right hrΩ))
      (fun b hb => (had _ (hrΩ (hAm hb))).1)
      (fun j => (hp j).comp hAd.contDiffOn (hAm.mono_right hrΩ))
      fun b => ⟨(hC b).1, (hC b).2⟩
  obtain ⟨ρ, hρ, ψ, hψd, hψm, hψ0, hψ⟩ := hc C hB v hv
    (by rw [hcv, ← torusClass_eq (hC _)]; simp [hA])
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  set δ := min (r * ρ) r
  have hδ : 0 < δ := lt_min (mul_pos hr hρ) hr
  have hball : ∀ b ∈ ball b₀ δ, (r : ℂ)⁻¹ • (b - b₀) ∈ ball (0 : Fin d → ℂ) ρ ∧
      (r : ℂ)⁻¹ • (b - b₀) ∈ ball (0 : Fin d → ℂ) 1 := fun b hb => by
    have hn : ‖(r : ℂ)⁻¹ • (b - b₀)‖ = ‖b - b₀‖ / r := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, div_eq_inv_mul]
    rw [mem_ball_iff_norm] at hb
    refine ⟨mem_ball_zero_iff.2 ?_, mem_ball_zero_iff.2 ?_⟩ <;> rw [hn]
    · rw [div_lt_iff₀ hr, mul_comm]
      exact hb.trans_le (min_le_left _ _)
    · rw [div_lt_one hr]
      exact hb.trans_le (min_le_right _ _)
  refine ⟨δ, hδ, (ball_subset_ball (min_le_right _ _)).trans hrΩ,
    fun b => ψ ((r : ℂ)⁻¹ • (b - b₀)), ?_, fun b hb => hψm (hball b hb).1, by simpa using hψ0,
    fun b hb => ?_⟩
  · exact hψd.comp (((differentiable_id.sub_const b₀).fun_const_smul _).differentiableOn)
      fun b hb => (hball b hb).1
  · have h' : A ((r : ℂ)⁻¹ • (b - b₀)) = b := by
      simp only [hA]
      rw [smul_inv_smul₀ hr', add_sub_cancel]
    rw [hψ _ (hball b hb).2 (hball b hb).1, ← torusClass_eq (hC _), h']

/-- **Continuity.** -/
theorem continuousOn_torusClass
    (hchart : ∀ x : StableNodalCurve.Moduli 1 (n + 1),
      ∃ c : OrbifoldChart d (StableNodalCurve.Moduli 1 (n + 1)),
        x ∈ c.target ∧ LiftsFamilies c) (hΩ : IsOpen Ω) (ht : ContDiffOn ℂ ω t Ω)
    (hp : ∀ j, ContDiffOn ℂ ω (fun b => p b j) Ω) (had : ∀ b ∈ Ω, IsAdmissibleTorus (t b) (p b)) :
    ContinuousOn (fun b => torusClass (t b) (p b)) Ω := fun b₀ hb₀ => by
  obtain ⟨c, ⟨v, hv, hcv⟩, hc⟩ := hchart (torusClass (t b₀) (p b₀))
  obtain ⟨ρ, hρ, -, ψ, hψd, hψm, -, hψ⟩ := exists_torusClass_lift hc hΩ ht hp had hb₀ hv hcv
  exact (((c.continuousOn.comp hψd.continuousOn hψm).congr fun b hb => (hψ b hb).symm).continuousAt
    (ball_mem_nhds _ hρ)).continuousWithinAt

/-- **Where the classes are injective they form open sets.** -/
theorem isOpen_image_torusClass
    (hchart : ∀ x : StableNodalCurve.Moduli 1 (n + 1),
      ∃ c : OrbifoldChart d (StableNodalCurve.Moduli 1 (n + 1)),
        x ∈ c.target ∧ LiftsFamilies c) (hΩ : IsOpen Ω) (ht : ContDiffOn ℂ ω t Ω)
    (hp : ∀ j, ContDiffOn ℂ ω (fun b => p b j) Ω) (had : ∀ b ∈ Ω, IsAdmissibleTorus (t b) (p b))
    (hinj : InjOn (fun b => torusClass (t b) (p b)) Ω) {U : Set (Fin d → ℂ)} (hU : U ⊆ Ω)
    (hUo : IsOpen U) : IsOpen ((fun b => torusClass (t b) (p b)) '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨b₀, hb₀, rfl⟩
  obtain ⟨c, ⟨v, hv, hcv⟩, hc⟩ := hchart (torusClass (t b₀) (p b₀))
  obtain ⟨ρ, hρ, hρΩ, ψ, hψd, hψm, -, hψ⟩ :=
    exists_torusClass_lift hc hΩ ht hp had (hU hb₀) hv hcv
  set V := ball b₀ ρ ∩ U
  have hψi : InjOn ψ V := fun x hx y hy hxy => hinj (hρΩ hx.1) (hρΩ hy.1) (by
    simp only [← hψ x hx.1, ← hψ y hy.1, hxy])
  have hVo : IsOpen V := isOpen_ball.inter hUo
  have hopen : IsOpen (c.toFun '' (ψ '' V)) :=
    c.isOpen_image _ (by rintro _ ⟨b, hb, rfl⟩; exact hψm hb.1)
      (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hVo
        (hψd.continuousOn.mono inter_subset_left) hψi)
  refine mem_of_superset (hopen.mem_nhds ⟨_, ⟨b₀, ⟨mem_ball_self hρ, hb₀⟩, rfl⟩,
    hψ b₀ (mem_ball_self hρ)⟩) ?_
  rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨b, hb.2, (hψ b hb.1).symm⟩

/-- **Open embeddings of balls by the classes**, with holomorphic lifts at the centre. -/
theorem exists_openEmbedding_torusClass
    {chart : StableNodalCurve.Moduli 1 (n + 1) →
      OrbifoldChart d (StableNodalCurve.Moduli 1 (n + 1))}
    {weight : StableNodalCurve.Moduli 1 (n + 1) → ℕ} (h : IsOrbifoldAtlas weight chart)
    (hlift : ∀ x, LiftsFamilies (chart x)) (hΩ : IsOpen Ω) (ht : ContDiffOn ℂ ω t Ω)
    (hp : ∀ j, ContDiffOn ℂ ω (fun b => p b j) Ω) (had : ∀ b ∈ Ω, IsAdmissibleTorus (t b) (p b))
    (hinj : InjOn (fun b => torusClass (t b) (p b)) Ω) {b₀ : Fin d → ℂ} {r : ℝ} (hr : 0 < r)
    (hball : ball b₀ r ⊆ Ω) :
    IsOpenEmbedding (fun b : ball (0 : Fin d → ℂ) 1 =>
      torusClass (t (b₀ + (r : ℂ) • b.1)) (p (b₀ + (r : ℂ) • b.1))) ∧
    ∃ (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → Fin d → ℂ), IsOpen U ∧ 0 ∈ U ∧ U ⊆ ball 0 1 ∧
      DifferentiableOn ℂ f U ∧ MapsTo f U (chart (torusClass (t b₀) (p b₀))).source ∧
      ∀ b ∈ U, (chart (torusClass (t b₀) (p b₀))).toFun (f b) =
        torusClass (t (b₀ + (r : ℂ) • b)) (p (b₀ + (r : ℂ) • b)) := by
  have hchart : ∀ x : StableNodalCurve.Moduli 1 (n + 1),
      ∃ c : OrbifoldChart d (StableNodalCurve.Moduli 1 (n + 1)),
        x ∈ c.target ∧ LiftsFamilies c :=
    fun x => ⟨chart x, ⟨0, (chart x).zero_mem, h.apply_zero x⟩, hlift x⟩
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hmem : ∀ b : Fin d → ℂ, b ∈ ball (0 : Fin d → ℂ) 1 → b₀ + (r : ℂ) • b ∈ Ω := fun b hb =>
    hball <| by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hb)
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((continuousOn_torusClass hchart hΩ ht hp had).comp_continuous (by fun_prop)
      fun b => hmem _ b.2)
    (fun a b hab => Subtype.ext (smul_right_injective _ hr'
      (add_left_cancel (hinj (hmem _ a.2) (hmem _ b.2) hab)))) fun U hU => ?_, ?_⟩
  · have h' : IsOpen ((fun b : ball (0 : Fin d → ℂ) 1 => b₀ + (r : ℂ) • b.1) '' U) := by
      simpa only [image_image, comp_apply, Homeomorph.coe_addLeft] using
        ((Homeomorph.addLeft b₀).isOpenMap.comp (isOpenMap_smul₀ hr')) _
          (isOpen_ball.isOpenMap_subtype_val U hU)
    simpa only [image_image] using isOpen_image_torusClass hchart hΩ ht hp had hinj
      (image_subset_iff.2 fun b _ => hmem _ b.2) h'
  obtain ⟨ρ, hρ, -, ψ, hψd, hψm, -, hψ⟩ := exists_torusClass_lift (hlift _) hΩ ht hp had
    (hball (mem_ball_self hr)) (chart _).zero_mem (h.apply_zero (torusClass (t b₀) (p b₀)))
  have hm : ∀ b ∈ ball (0 : Fin d → ℂ) (min 1 (ρ / r)), b₀ + (r : ℂ) • b ∈ ball b₀ ρ :=
    fun b hb => by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr.le, mul_comm, ← lt_div_iff₀ hr]
      exact (mem_ball_zero_iff.1 hb).trans_le (min_le_right _ _)
  exact ⟨ball 0 (min 1 (ρ / r)), fun b => ψ (b₀ + (r : ℂ) • b), isOpen_ball,
    mem_ball_self (lt_min one_pos (div_pos hρ hr)), ball_subset_ball (min_le_left _ _),
    hψd.comp ((differentiable_id.fun_const_smul (r : ℂ)).const_add b₀).differentiableOn hm,
    fun b hb => hψm (hm b hb), fun b hb => hψ _ (hm b hb)⟩

end StableMappingClass.Moduli
