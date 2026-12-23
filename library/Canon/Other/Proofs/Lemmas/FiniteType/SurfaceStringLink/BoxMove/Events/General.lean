import Canon.Other.Proofs.Lemmas.Skein.GenericProjection.Sard
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Lagrange

/-!
# Moving curves in general position

Finitely many curves in space that move in time may be changed slightly, and not at all where a
cut-off vanishes, so that they stay immersed, meet at finitely many times only, once at each of
them, and pass through one another transversally. Nothing is needed of the curves but that the
points which are not moved are immersed and never meet.

## Main definitions

* `Canon.IsGenericFamily`

## Main results

* `Canon.exists_isGenericFamily`
-/

noncomputable section

open MeasureTheory Module Set Filter Function Metric
open scoped Topology ContDiff

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {ι : Type*}

/-- The difference of the points of two moving curves, a function of the time and of the two
parameters. -/
def meetingGap (F : ι → ℝ × ℝ → V) (i j : ι) (z : ℝ × ℝ × ℝ) : V :=
  F i (z.1, z.2.1) - F j (z.1, z.2.2)

/-- The meetings of moving curves in the unit time and the unit interval of parameters: a time
and two different points, given by curve and parameter, that coincide at this time. -/
def meetings (F : ι → ℝ × ℝ → V) : Set (ℝ × (ι × ℝ) × (ι × ℝ)) :=
  {e | e.1 ∈ Icc (0 : ℝ) 1 ∧ e.2.1.2 ∈ Icc (0 : ℝ) 1 ∧ e.2.2.2 ∈ Icc (0 : ℝ) 1 ∧ e.2.1 ≠ e.2.2 ∧
    F e.2.1.1 (e.1, e.2.1.2) = F e.2.2.1 (e.1, e.2.2.2)}

/-- Moving curves in general position over the unit square of times and parameters: immersed at
every time, with finitely many meetings, no two at one time, and at each the two velocities and
the relative velocity independent. -/
structure IsGenericFamily (F : ι → ℝ × ℝ → V) : Prop where
  immersed : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, fderiv ℝ (F i) x (0, 1) ≠ 0
  finite : (meetings F).Finite
  transverse : ∀ e ∈ meetings F,
    Surjective (fderiv ℝ (meetingGap F e.2.1.1 e.2.2.1) (e.1, e.2.1.2, e.2.2.2))
  unique : ∀ e ∈ meetings F, ∀ e' ∈ meetings F, e.1 = e'.1 →
    e.2 = e'.2 ∨ e.2 = e'.2.swap

/-- The polynomial of degree three with the coefficients `θ i`. -/
def cubic (θ : ι → Fin 4 → V) (i : ι) (t : ℝ) : V := ∑ k : Fin 4, t ^ (k : ℕ) • θ i k

/-- The derivative of `cubic`. -/
def cubicVelocity (θ : ι → Fin 4 → V) (i : ι) (t : ℝ) : V :=
  ∑ k : Fin 4, ((k : ℕ) * t ^ ((k : ℕ) - 1)) • θ i k

theorem hasDerivAt_cubic (θ : ι → Fin 4 → V) (i : ι) (t : ℝ) :
    HasDerivAt (cubic θ i) (cubicVelocity θ i t) t :=
  HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow (k : ℕ) t).smul_const (θ i k)

/-- At up to four points the cubics take any values. -/
theorem exists_cubic_eq [DecidableEq ι] (S : Finset (ι × ℝ)) (hS : S.card ≤ 4)
    (W : ι × ℝ → V) : ∃ θ : ι → Fin 4 → V, ∀ p ∈ S, cubic θ p.1 p.2 = W p := by
  classical
  let T : ι → Finset ℝ := fun i => (S.filter fun p => p.1 = i).image Prod.snd
  refine ⟨fun i k => ∑ r ∈ T i, (Lagrange.basis (T i) id r).coeff (k : ℕ) • W (i, r),
    fun p hp => ?_⟩
  obtain ⟨i, t⟩ := p
  have ht : t ∈ T i := Finset.mem_image.2 ⟨(i, t), Finset.mem_filter.2 ⟨hp, rfl⟩, rfl⟩
  have hcard : (T i).card ≤ 4 :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hS
  simp only [cubic, Finset.smul_sum, smul_smul]
  have hev : ∀ r ∈ T i, ∑ k : Fin 4, t ^ (k : ℕ) * (Lagrange.basis (T i) id r).coeff (k : ℕ) =
      (Lagrange.basis (T i) id r).eval t := fun r hr => by
    have hdeg : (Lagrange.basis (T i) id r).natDegree < 4 := by
      rw [Lagrange.natDegree_basis injective_id.injOn hr]
      have := Finset.card_pos.2 ⟨r, hr⟩
      omega
    rw [Polynomial.eval_eq_sum_range' hdeg t,
      Fin.sum_univ_eq_sum_range fun k => t ^ k * (Lagrange.basis (T i) id r).coeff k]
    simp [mul_comm]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem t ht fun r hr hne => ?_]
  · rw [← Finset.sum_smul, hev t ht]
    have h1 := Lagrange.eval_basis_self (v := id) injective_id.injOn ht
    simp only [id_eq] at h1
    rw [h1, one_smul]
  · rw [← Finset.sum_smul, hev r hr]
    have h0 := Lagrange.eval_basis_of_ne (v := id) hne ht
    simp only [id_eq] at h0
    rw [h0, zero_smul]

/-! ### The changed family -/

/-- The family `F` changed by the cubics `θ` cut off by `χ`. -/
def changed (F : ι → ℝ × ℝ → V) (χ : ι → ℝ × ℝ → ℝ) (θ : ι → Fin 4 → V) (i : ι) (x : ℝ × ℝ) : V :=
  F i x + χ i x • cubic θ i x.2

variable {F : ι → ℝ × ℝ → V} {χ : ι → ℝ × ℝ → ℝ}

theorem changed_of_eq_zero {θ : ι → Fin 4 → V} {i : ι} {x : ℝ × ℝ} (h : χ i x = 0) :
    changed F χ θ i x = F i x := by simp [changed, h]

theorem contDiff_changed [Fintype ι] (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (i : ι) :
    ContDiff ℝ ∞ fun w : (ι → Fin 4 → V) × (ℝ × ℝ) => changed F χ w.1 i w.2 :=
  ((hF i).comp contDiff_snd).add <| ((hχ i).comp contDiff_snd).smul <|
    ContDiff.sum fun k _ => ((contDiff_snd.comp contDiff_snd).pow _).smul
      ((contDiff_apply ℝ V k).comp ((contDiff_apply ℝ (Fin 4 → V) i).comp contDiff_fst))

theorem fderiv_changed_time (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (θ : ι → Fin 4 → V) (i : ι) (x : ℝ × ℝ) :
    fderiv ℝ (changed F χ θ i) x (0, 1) = fderiv ℝ (F i) x (0, 1) +
      (fderiv ℝ (χ i) x (0, 1) • cubic θ i x.2 + χ i x • cubicVelocity θ i x.2) := by
  have hc := (hasDerivAt_cubic θ i x.2).hasFDerivAt.comp x
    (hasFDerivAt_snd (E := ℝ) (F := ℝ) (p := x))
  have hχ' := ((hχ i).differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (changed F χ θ i) _ x :=
    ((hF i).differentiable (by simp) x).hasFDerivAt.add (hχ'.smul hc)
  rw [h.fderiv]
  simp [add_comm]

section Null

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [Fintype ι] [MeasurableSpace (ι → Fin 4 → V)] [BorelSpace (ι → Fin 4 → V)]

/-- For maps affine in the parameters, transversality along the parameters is onto-ness of the
linear part. -/
theorem null_affine (μ : Measure (ι → Fin 4 → V)) [μ.IsAddHaarMeasure]
    (hdim : finrank ℝ X ≤ finrank ℝ Y) {Φ : (ι → Fin 4 → V) × X → Y} (hΦ : ContDiff ℝ ∞ Φ)
    {s : Set X} (hs : ∀ θ, ∀ x ∈ s, Φ (θ, x) = 0 →
      ∃ L : (ι → Fin 4 → V) →L[ℝ] Y, Surjective L ∧ ∀ η, Φ (η, x) = Φ (θ, x) + L (η - θ)) :
    μ {θ | ∃ x ∈ s, Φ (θ, x) = 0 ∧
      ¬Surjective (fderiv ℝ (fun x => Φ (θ, x)) x)} = 0 := by
  have hd : ∀ w, HasFDerivAt Φ (fderiv ℝ Φ w) w := fun w =>
    (hΦ.differentiable (by simp) w).hasFDerivAt
  refine measure_mono_null ?_ (Skein.null_setOf_exists_not_surjective μ hdim
    (s := univ ×ˢ s) (fun w _ _ => (hΦ.of_le (by simp)).contDiffAt) fun w hw h0 => ?_)
  · rintro θ ⟨x, hx, h0, hns⟩
    refine ⟨x, ⟨mem_univ _, hx⟩, h0, ?_⟩
    rwa [← ((hd (θ, x)).comp x (hasFDerivAt_prodMk_right θ x)).fderiv]
  · obtain ⟨L, hL, hadd⟩ := hs w.1 w.2 hw.2 h0
    have h1 : HasFDerivAt (fun η => Φ (η, w.2)) L w.1 := by
      have h2 : HasFDerivAt (fun η => Φ (w.1, w.2) + L (η - w.1)) L w.1 := by
        simpa using (L.hasFDerivAt.comp w.1 ((hasFDerivAt_id w.1).sub_const w.1)).const_add
          (Φ (w.1, w.2))
      exact h2.congr_of_eventuallyEq (Eventually.of_forall hadd)
    rw [((hd (w.1, w.2)).comp w.1 (hasFDerivAt_prodMk_left w.1 w.2)).unique h1]
    exact hL

end Null

/-- The square of times and parameters. -/
private abbrev Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- Near a point where the curve is immersed it takes no value twice at one time. -/
theorem eventually_injective_time {f : ℝ × ℝ → V} (hf : ContDiff ℝ ∞ f) {x : ℝ × ℝ}
    (hx : fderiv ℝ f x (0, 1) ≠ 0) :
    ∀ᶠ p in 𝓝 (x.1, x.2, x.2), f (p.1, p.2.1) = f (p.1, p.2.2) → p.2.1 = p.2.2 := by
  obtain ⟨k, hk⟩ : ∃ k, fderiv ℝ f x (0, 1) k ≠ 0 := by
    by_contra h
    exact hx (PiLp.ext fun k => not_not.1 fun h' => h ⟨k, h'⟩)
  have hc : Continuous fun y => fderiv ℝ f y (0, 1) k :=
    (EuclideanSpace.proj k : V →L[ℝ] ℝ).continuous.comp
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_ne hk)
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun p hp he => ?_⟩
  simp only [Prod.dist_eq, max_lt_iff] at hp
  by_contra hne
  wlog hlt : p.2.1 < p.2.2 generalizing p with H
  · exact H ((p.1, p.2.2, p.2.1)) he.symm (by simp [hp])
      (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hderiv : ∀ t, HasDerivAt (fun t => f (p.1, t) k) (fderiv ℝ f (p.1, t) (0, 1) k) t :=
    fun t => (EuclideanSpace.proj k : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t p.1).prodMk (hasDerivAt_id t)))
  obtain ⟨c, hc', h0⟩ := exists_hasDerivAt_eq_zero hlt
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    (congrArg (fun v : V => v k) he) fun t _ => hderiv t
  refine hball (y := (p.1, c)) ?_ h0
  simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hp ⊢
  exact ⟨hp.1, by linarith [hp.2.1.1, hc'.1], by linarith [hp.2.2.2, hc'.2]⟩

/-- At a zero with onto derivative a map of spaces of one dimension has an isolated zero. -/
theorem eventually_ne_of_surjective {g : ℝ × ℝ × ℝ → V} {x : ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g x) (hs : Surjective (fderiv ℝ g x)) :
    ∀ᶠ y in 𝓝[≠] x, g y ≠ g x := by
  have hinj : Injective (fderiv ℝ g x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ g x).toLinearMap) (by simp)).2 hs
  obtain ⟨K, -, hK⟩ := (fderiv ℝ g x).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  exact hg.hasFDerivAt.eventually_ne ⟨K, hK⟩

/-- Finitely many moving curves may be put in general position by a small change that vanishes
where the cut-off does, if the points where it vanishes are immersed and never meet. -/
theorem exists_isGenericFamily [Finite ι] (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (himm : ∀ i, ∀ x ∈ Q, χ i x = 0 → fderiv ℝ (F i) x (0, 1) ≠ 0)
    (hinj : ∀ i j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      χ i (u, t) = 0 → χ j (u, t') = 0 → F i (u, t) = F j (u, t') → i = j ∧ t = t')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ι → ℝ × ℝ → V, (∀ i, ContDiff ℝ ∞ (G i)) ∧
      (∀ i x, χ i x = 0 → G i x = F i x) ∧ (∀ i, ∀ x ∈ Q, ‖G i x - F i x‖ < ε) ∧
      IsGenericFamily G := by
  classical
  cases nonempty_fintype ι
  borelize (ι → Fin 4 → V)
  let μ : Measure (ι → Fin 4 → V) := Measure.addHaar
  -- the curves stay immersed
  have h1 : ∀ i, μ {θ | ∃ x ∈ Q, fderiv ℝ (changed F χ θ i) x (0, 1) = 0} = 0 := fun i => by
    let Ψ : (ι → Fin 4 → V) × (ℝ × ℝ) → V := fun w => fderiv ℝ (F i) w.2 (0, 1) +
      (fderiv ℝ (χ i) w.2 (0, 1) • cubic w.1 i w.2.2 + χ i w.2 • cubicVelocity w.1 i w.2.2)
    have hcoef : ∀ k, ContDiff ℝ ∞ fun w : (ι → Fin 4 → V) × (ℝ × ℝ) => w.1 i k := fun k =>
      (contDiff_apply ℝ V k).comp ((contDiff_apply ℝ (Fin 4 → V) i).comp contDiff_fst)
    have hΨ : ContDiff ℝ ∞ Ψ :=
      ((((hF i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp contDiff_snd).add <|
        (((((hχ i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp
          contDiff_snd).smul <|
          ContDiff.sum fun k _ => ((contDiff_snd.comp contDiff_snd).pow _).smul (hcoef k)).add <|
        ((hχ i).comp contDiff_snd).smul <| ContDiff.sum fun k _ =>
          (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow _)).smul (hcoef k)
    refine measure_mono_null ?_ (null_affine μ (by simp) hΨ (s := Q) fun θ x hx h0 => ?_)
    · rintro θ ⟨x, hx, h0⟩
      refine ⟨x, hx, (fderiv_changed_time hF hχ θ i x).symm.trans h0, fun hs => ?_⟩
      have := LinearMap.finrank_le_finrank_of_surjective
        (f := (fderiv ℝ (fun x => Ψ (θ, x)) x).toLinearMap) hs
      simp at this
    let L : (ι → Fin 4 → V) →ₗ[ℝ] V :=
      { toFun := fun η => fderiv ℝ (χ i) x (0, 1) • cubic η i x.2 + χ i x • cubicVelocity η i x.2
        map_add' := fun η η' => by
          simp [cubic, cubicVelocity, Finset.sum_add_distrib, smul_add]; abel
        map_smul' := fun c η => by
          simp [cubic, cubicVelocity, Finset.smul_sum, smul_smul, mul_comm, mul_assoc,
            mul_left_comm] }
    refine ⟨L.toContinuousLinearMap, fun y => ?_, fun η => ?_⟩
    · set a := fderiv ℝ (χ i) x (0, 1)
      rcases ne_or_eq a 0 with ha | ha
      · refine ⟨Pi.single i (Pi.single 0 (a⁻¹ • y)), ?_⟩
        simp [L, cubic, cubicVelocity, Fin.sum_univ_four, a, smul_smul, ha]
      · have hb : χ i x ≠ 0 := fun hb => himm i x hx hb (by simpa [Ψ, a, ha, hb] using h0)
        refine ⟨Pi.single i (Pi.single 1 ((χ i x)⁻¹ • y)), ?_⟩
        simp [L, cubic, cubicVelocity, Fin.sum_univ_four, a, ha, smul_smul, hb]
    · show Ψ (η, x) = Ψ (θ, x) + L (η - θ)
      rw [map_sub]
      simp only [Ψ, L, LinearMap.coe_mk, AddHom.coe_mk]
      abel
  -- meetings are transversal
  have hgap : ∀ i j, ContDiff ℝ ∞ fun w : (ι → Fin 4 → V) × (ℝ × ℝ × ℝ) =>
      meetingGap (changed F χ w.1) i j w.2 := fun i j =>
    ((contDiff_changed hF hχ i).comp (f := fun w : (ι → Fin 4 → V) × (ℝ × ℝ × ℝ) =>
      (w.1, w.2.1, w.2.2.1)) (by fun_prop)).sub
    ((contDiff_changed hF hχ j).comp (f := fun w : (ι → Fin 4 → V) × (ℝ × ℝ × ℝ) =>
      (w.1, w.2.1, w.2.2.2)) (by fun_prop))
  let pt : ℝ → ι × ℝ → (ι → Fin 4 → V) →ₗ[ℝ] V := fun u a =>
    { toFun := fun η => χ a.1 (u, a.2) • cubic η a.1 a.2
      map_add' := fun η η' => by simp [cubic, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c η => by
        simp [cubic, Finset.smul_sum, smul_smul, mul_comm, mul_assoc] }
  have pt_apply : ∀ u a η, pt u a η = χ a.1 (u, a.2) • cubic η a.1 a.2 := fun _ _ _ => rfl
  have hpt : ∀ (u : ℝ) θ η (a : ι × ℝ), changed F χ η a.1 (u, a.2) =
      changed F χ θ a.1 (u, a.2) + pt u a (η - θ) := fun u θ η a => by
    rw [map_sub]
    simp only [changed, pt_apply]
    abel
  have hmoving : ∀ (u : ℝ), u ∈ Icc (0 : ℝ) 1 → ∀ θ (a b : ι × ℝ), a.2 ∈ Icc (0 : ℝ) 1 →
      b.2 ∈ Icc (0 : ℝ) 1 → a ≠ b → changed F χ θ a.1 (u, a.2) = changed F χ θ b.1 (u, b.2) →
      χ a.1 (u, a.2) ≠ 0 ∨ χ b.1 (u, b.2) ≠ 0 := fun u hu θ a b ha hb hne he => by
    by_contra! h
    rw [changed_of_eq_zero h.1, changed_of_eq_zero h.2] at he
    obtain ⟨e, e'⟩ := hinj _ _ u hu _ ha _ hb h.1 h.2 he
    exact hne (Prod.ext e e')
  have hval : ∀ (u : ℝ) (S : Finset (ι × ℝ)), S.card ≤ 4 → ∀ a ∈ S, χ a.1 (u, a.2) ≠ 0 → ∀ y : V,
      ∃ η, pt u a η = y ∧ ∀ b ∈ S, b ≠ a → pt u b η = 0 := fun u S hS a ha hχa y => by
    obtain ⟨η, hη⟩ := exists_cubic_eq S hS fun b => if b = a then (χ a.1 (u, a.2))⁻¹ • y else 0
    refine ⟨η, ?_, fun b hb hba => ?_⟩
    · simp [pt_apply, hη a ha, smul_smul, hχa]
    · simp [pt_apply, hη b hb, hba]
  have h2 : ∀ i j, μ {θ | ∃ z ∈ {z : ℝ × ℝ × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2.1 ∈ Icc (0 : ℝ) 1 ∧
      z.2.2 ∈ Icc (0 : ℝ) 1 ∧ (i, z.2.1) ≠ (j, z.2.2)}, meetingGap (changed F χ θ) i j z = 0 ∧
      ¬Surjective (fderiv ℝ (meetingGap (changed F χ θ) i j) z)} = 0 := fun i j =>
    null_affine μ (by simp) (hgap i j) fun θ z ⟨hu, ht, ht', hne⟩ h0 => by
      refine ⟨(pt z.1 (i, z.2.1) - pt z.1 (j, z.2.2)).toContinuousLinearMap, fun y => ?_,
        fun η => ?_⟩
      · rcases hmoving _ hu θ (i, z.2.1) (j, z.2.2) ht ht' hne (sub_eq_zero.1 h0) with h | h
        · obtain ⟨η, he, h'⟩ := hval z.1 {(i, z.2.1), (j, z.2.2)}
            (Finset.card_le_two.trans (by norm_num)) _ (by simp) h y
          exact ⟨η, by simp [he, h' _ (by simp) (Ne.symm hne)]⟩
        · obtain ⟨η, he, h'⟩ := hval z.1 {(i, z.2.1), (j, z.2.2)}
            (Finset.card_le_two.trans (by norm_num)) _ (by simp) h (-y)
          exact ⟨η, by simp [he, h' _ (by simp) hne]⟩
      · simp only [meetingGap, hpt z.1 θ η (i, z.2.1), hpt z.1 θ η (j, z.2.2)]
        simp
        abel
  -- no two meetings at one time
  have h3 : ∀ i j k l, μ {θ | ∃ z ∈ {z : ℝ × ℝ × ℝ × ℝ × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ∧
      z.2.1 ∈ Icc (0 : ℝ) 1 ∧ z.2.2.1 ∈ Icc (0 : ℝ) 1 ∧ z.2.2.2.1 ∈ Icc (0 : ℝ) 1 ∧
      z.2.2.2.2 ∈ Icc (0 : ℝ) 1 ∧ (i, z.2.1) ≠ (j, z.2.2.1) ∧ (k, z.2.2.2.1) ≠ (l, z.2.2.2.2) ∧
      ¬((i, z.2.1) = (k, z.2.2.2.1) ∧ (j, z.2.2.1) = (l, z.2.2.2.2)) ∧
      ¬((i, z.2.1) = (l, z.2.2.2.2) ∧ (j, z.2.2.1) = (k, z.2.2.2.1))},
      (meetingGap (changed F χ θ) i j (z.1, z.2.1, z.2.2.1),
        meetingGap (changed F χ θ) k l (z.1, z.2.2.2.1, z.2.2.2.2)) = 0} = 0 := fun i j k l => by
    refine measure_mono_null ?_ (null_affine μ (Y := V × V) (by simp)
      (((hgap i j).comp (f := fun w : (ι → Fin 4 → V) × (ℝ × ℝ × ℝ × ℝ × ℝ) =>
        (w.1, w.2.1, w.2.2.1, w.2.2.2.1)) (by fun_prop)).prodMk
      ((hgap k l).comp (f := fun w : (ι → Fin 4 → V) × (ℝ × ℝ × ℝ × ℝ × ℝ) =>
        (w.1, w.2.1, w.2.2.2.2.1, w.2.2.2.2.2)) (by fun_prop)))
      (s := {z : ℝ × ℝ × ℝ × ℝ × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ∧
      z.2.1 ∈ Icc (0 : ℝ) 1 ∧ z.2.2.1 ∈ Icc (0 : ℝ) 1 ∧ z.2.2.2.1 ∈ Icc (0 : ℝ) 1 ∧
      z.2.2.2.2 ∈ Icc (0 : ℝ) 1 ∧ (i, z.2.1) ≠ (j, z.2.2.1) ∧ (k, z.2.2.2.1) ≠ (l, z.2.2.2.2) ∧
      ¬((i, z.2.1) = (k, z.2.2.2.1) ∧ (j, z.2.2.1) = (l, z.2.2.2.2)) ∧
      ¬((i, z.2.1) = (l, z.2.2.2.2) ∧ (j, z.2.2.1) = (k, z.2.2.2.1))}) fun θ z hz h0 => ?_)
    · rintro θ ⟨z, hz, h0⟩
      refine ⟨z, hz, h0, fun hs => ?_⟩
      have := LinearMap.finrank_le_finrank_of_surjective
        (f := (fderiv ℝ _ z).toLinearMap) hs
      simp at this
    obtain ⟨hu, ht, ht', hr, hr', hne, hne', h12, h21⟩ := hz
    simp only [Function.comp_apply, meetingGap] at h0
    obtain ⟨e1, e2⟩ := Prod.mk_eq_zero.1 h0
    replace e1 := sub_eq_zero.1 e1
    replace e2 := sub_eq_zero.1 e2
    set u := z.1
    set a := (i, z.2.1) with ha
    set b := (j, z.2.2.1) with hb
    set c := (k, z.2.2.2.1) with hc
    set d := (l, z.2.2.2.2) with hd
    set L := (pt u a - pt u b).prod (pt u c - pt u d) with hL
    refine ⟨L.toContinuousLinearMap, (?_ : Surjective L), fun η => ?_⟩
    · -- a moving point outside the other pair moves its own pair alone
      set S : Finset (ι × ℝ) := {a, b, c, d}
      have hS : S.card ≤ 4 := Finset.card_le_four
      have single : ∀ e ∈ S, χ e.1 (u, e.2) ≠ 0 → ∀ y, ∃ η, L η =
          ((if e = a then y else 0) - (if e = b then y else 0),
            (if e = c then y else 0) - (if e = d then y else 0)) := fun e he hχe y => by
        obtain ⟨η, h1, h'⟩ := hval u S hS e he hχe y
        refine ⟨η, ?_⟩
        have key : ∀ f ∈ S, pt u f η = if e = f then y else 0 := fun f hf => by
          rcases eq_or_ne e f with rfl | hef
          · simp [h1]
          · simp [hef, h' f hf (Ne.symm hef)]
        simp [L, key a (by simp [S]), key b (by simp [S]), key c (by simp [S]),
          key d (by simp [S])]
      have m1 := hmoving u hu θ a b ht ht' hne e1
      have m2 := hmoving u hu θ c d hr hr' hne' e2
      by_cases hex : ∃ e, χ e.1 (u, e.2) ≠ 0 ∧
          ((e = a ∨ e = b) ∧ e ≠ c ∧ e ≠ d ∨ (e = c ∨ e = d) ∧ e ≠ a ∧ e ≠ b)
      · obtain ⟨e, hχe, ⟨he, hec, hed⟩ | ⟨he, hea, heb⟩⟩ := hex
        · intro ⟨y1, y2⟩
          obtain ⟨f, hf, hχf⟩ : ∃ f, (f = c ∨ f = d) ∧ χ f.1 (u, f.2) ≠ 0 :=
            m2.elim (fun h => ⟨c, .inl rfl, h⟩) fun h => ⟨d, .inr rfl, h⟩
          obtain ⟨η₂, h₂⟩ := single f (by rcases hf with rfl | rfl <;> simp [S]) hχf
            (if f = c then y2 else -y2)
          obtain ⟨η₁, h₁⟩ := single e (by rcases he with rfl | rfl <;> simp [S]) hχe
            (if e = a then y1 - (L η₂).1 else (L η₂).1 - y1)
          refine ⟨η₁ + η₂, ?_⟩
          rw [map_add, h₁]
          rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
            simp [h₂, hec, hed, hne, Ne.symm hne, hne', Ne.symm hne']
        · intro ⟨y1, y2⟩
          obtain ⟨f, hf, hχf⟩ : ∃ f, (f = a ∨ f = b) ∧ χ f.1 (u, f.2) ≠ 0 :=
            m1.elim (fun h => ⟨a, .inl rfl, h⟩) fun h => ⟨b, .inr rfl, h⟩
          obtain ⟨η₂, h₂⟩ := single f (by rcases hf with rfl | rfl <;> simp [S]) hχf
            (if f = a then y1 else -y1)
          obtain ⟨η₁, h₁⟩ := single e (by rcases he with rfl | rfl <;> simp [S]) hχe
            (if e = c then y2 - (L η₂).2 else (L η₂).2 - y2)
          refine ⟨η₁ + η₂, ?_⟩
          rw [map_add, h₁]
          rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
            simp [h₂, hea, heb, hne, Ne.symm hne, hne', Ne.symm hne']
      · push Not at hex
        exfalso
        -- otherwise the pairs share their moving point, and the other two are at its place
        set P : ι × ℝ → V := fun f => changed F χ θ f.1 (u, f.2)
        set moves : ι × ℝ → Prop := fun f => χ f.1 (u, f.2) ≠ 0
        have hfix : ∀ f g : ι × ℝ, f.2 ∈ Icc (0 : ℝ) 1 → g.2 ∈ Icc (0 : ℝ) 1 →
            ¬moves f → ¬moves g → P f = P g → f = g := fun f g hf hg h h' he => by
          by_contra hfg
          exact (hmoving u hu θ f g hf hg hfg he).elim h h'
        have E1 : P a = P b := e1
        have E2 : P c = P d := e2
        have Ta : a.2 ∈ Icc (0 : ℝ) 1 := ht
        have Tb : b.2 ∈ Icc (0 : ℝ) 1 := ht'
        have Tc : c.2 ∈ Icc (0 : ℝ) 1 := hr
        have Td : d.2 ∈ Icc (0 : ℝ) 1 := hr'
        replace hex : ∀ e, moves e → ((e = a ∨ e = b) → e ≠ c → e = d) ∧
            ((e = c ∨ e = d) → e ≠ a → e = b) := hex
        replace m1 : moves a ∨ moves b := m1
        replace m2 : moves c ∨ moves d := m2
        clear_value P moves a b c d
        clear * - hex m1 m2 hfix E1 E2 Ta Tb Tc Td hne hne' h12 h21
        by_cases za : moves a <;> by_cases zb : moves b <;> by_cases zc : moves c <;>
          by_cases zd : moves d <;> grind
    · show ((meetingGap (changed F χ η) i j (u, z.2.1, z.2.2.1)),
          meetingGap (changed F χ η) k l (u, z.2.2.2.1, z.2.2.2.2)) = _
      simp only [meetingGap, hpt u θ η a, hpt u θ η b, hpt u θ η c, hpt u θ η d, a, b, c, d, L]
      simp
      constructor <;> abel
  -- a small good parameter
  obtain ⟨C, hC⟩ : ∃ C, ∀ i, ∀ x ∈ Q, |χ i x| ≤ C := by
    have : ∀ i, ∃ C, ∀ x ∈ Q, |χ i x| ≤ C := fun i =>
      (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hχ i).continuous.continuousOn
    choose C hC using this
    obtain ⟨M, hM⟩ := (finite_range C).bddAbove
    exact ⟨M, fun i x hx => (hC i x hx).trans (hM ⟨i, rfl⟩)⟩
  set δ := ε / (4 * |C| + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨θ, hθ, hgood⟩ : ∃ θ ∈ ball (0 : ι → Fin 4 → V) δ, θ ∉
      (⋃ i, {θ | ∃ x ∈ Q, fderiv ℝ (changed F χ θ i) x (0, 1) = 0}) ∪
      ((⋃ i, ⋃ j, {θ | ∃ z ∈ {z : ℝ × ℝ × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2.1 ∈ Icc (0 : ℝ) 1 ∧
        z.2.2 ∈ Icc (0 : ℝ) 1 ∧ (i, z.2.1) ≠ (j, z.2.2)}, meetingGap (changed F χ θ) i j z = 0 ∧
        ¬Surjective (fderiv ℝ (meetingGap (changed F χ θ) i j) z)}) ∪ ⋃ i, ⋃ j, ⋃ k, ⋃ l, _) :=
    not_subset.1 fun hsub => (measure_ball_pos μ (0 : ι → Fin 4 → V) hδ0).ne' <|
      measure_mono_null hsub <| measure_union_null (measure_iUnion_null h1) <|
        measure_union_null (measure_iUnion_null fun i => measure_iUnion_null fun j => h2 i j) <|
          measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun k =>
            measure_iUnion_null fun l => h3 i j k l
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_and, not_not] at hgood
  obtain ⟨g1, g2, g3⟩ := hgood
  have hG : ∀ i, ContDiff ℝ ∞ (changed F χ θ i) := fun i =>
    (contDiff_changed hF hχ i).comp (f := fun x : ℝ × ℝ => (θ, x)) (by fun_prop)
  have htr : ∀ e ∈ meetings (changed F χ θ), Surjective
      (fderiv ℝ (meetingGap (changed F χ θ) e.2.1.1 e.2.2.1) (e.1, e.2.1.2, e.2.2.2)) :=
    fun e ⟨hu, ht, ht', hne, he⟩ =>
      g2 e.2.1.1 e.2.2.1 (e.1, e.2.1.2, e.2.2.2) ⟨hu, ht, ht', hne⟩ (sub_eq_zero.2 he)
  refine ⟨changed F χ θ, hG, fun i x h => changed_of_eq_zero h, fun i x hx => ?_,
    ⟨fun i x hx => g1 i x hx, ?_, htr, ?_⟩⟩
  · have hk : ∀ k : Fin 4, ‖θ i k‖ ≤ δ := fun k =>
      ((norm_le_pi_norm (θ i) k).trans (norm_le_pi_norm θ i)).trans (mem_ball_zero_iff.1 hθ).le
    have ht : |x.2| ≤ 1 := abs_le.2 ⟨by linarith [hx.2.1], hx.2.2⟩
    have hcub : ‖cubic θ i x.2‖ ≤ 4 * δ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => (?_ : _ ≤ δ)).trans (by simp))
      rw [norm_smul, norm_pow, Real.norm_eq_abs]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) ht) (hk k) (norm_nonneg _) zero_le_one).trans
        (one_mul δ).le
    calc ‖changed F χ θ i x - F i x‖ = |χ i x| * ‖cubic θ i x.2‖ := by
          simp [changed, norm_smul]
      _ ≤ |C| * (4 * δ) :=
          mul_le_mul ((hC i x hx).trans (le_abs_self C)) hcub (norm_nonneg _) (abs_nonneg C)
      _ < (4 * |C| + 1) * δ := by linarith
      _ = ε := by rw [hδ]; field_simp
  · by_contra hinf
    obtain ⟨i, j, hij⟩ : ∃ i j, {z : ℝ × ℝ × ℝ |
        (z.1, (i, z.2.1), (j, z.2.2)) ∈ meetings (changed F χ θ)}.Infinite := by
      by_contra! h
      refine hinf (((finite_iUnion fun i => finite_iUnion fun j =>
        (h i j).image fun z : ℝ × ℝ × ℝ => (z.1, (i, z.2.1), (j, z.2.2)))).subset ?_)
      rintro ⟨u, ⟨i, t⟩, ⟨j, t'⟩⟩ he
      exact mem_iUnion₂.2 ⟨i, j, (u, t, t'), he, rfl⟩
    set G := changed F χ θ
    set Z := {z : ℝ × ℝ × ℝ | (z.1, (i, z.2.1), (j, z.2.2)) ∈ meetings G}
    have hZ : Z ⊆ Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1 := fun z ⟨a, b, c, _⟩ => ⟨a, b, c⟩
    obtain ⟨z, ⟨hu, ht, ht'⟩, hz⟩ :=
      hij.exists_accPt_of_subset_isCompact
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) hZ
    have hcont : Continuous (meetingGap G i j) := by
      have := (hG i).continuous; have := (hG j).continuous
      unfold meetingGap; fun_prop
    have h0 : meetingGap G i j z = 0 :=
      closure_minimal (fun w hw => sub_eq_zero.2 hw.2.2.2.2) (isClosed_eq hcont continuous_const)
        (mem_closure_iff_clusterPt.2 (hz.clusterPt))
    have hfreq : ∃ᶠ w in 𝓝[≠] z, w ∈ Z := accPt_iff_frequently_nhdsNE.1 hz
    by_cases hdiag : i = j ∧ z.2.1 = z.2.2
    · obtain ⟨rfl, e⟩ := hdiag
      have hev := eventually_injective_time (hG i) (x := (z.1, z.2.1))
        (g1 i _ ⟨hu, ht⟩)
      replace hev : ∀ᶠ p in 𝓝 z, _ := (show (z.1, z.2.1, z.2.1) = z from
        Prod.ext rfl (Prod.ext rfl e)) ▸ hev
      obtain ⟨w, hw, hw'⟩ := (hfreq.and_eventually (hev.filter_mono nhdsWithin_le_nhds)).exists
      exact hw.2.2.2.1 (Prod.ext rfl (hw' hw.2.2.2.2))
    · have hne : ((i, z.2.1) : ι × ℝ) ≠ (j, z.2.2) := fun e =>
        hdiag ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
      have hev := eventually_ne_of_surjective
        (((hgap i j).comp (f := fun z : ℝ × ℝ × ℝ => (θ, z)) (by fun_prop)).differentiable
          (by simp) z) (g2 i j z ⟨hu, ht, ht', hne⟩ h0)
      obtain ⟨w, hw, hw'⟩ := (hfreq.and_eventually hev).exists
      exact hw' ((sub_eq_zero.2 hw.2.2.2.2).trans h0.symm)
  · rintro ⟨u, a, b⟩ ⟨hu, ha, hb, hne, he⟩ ⟨_, c, d⟩ ⟨-, hc, hd, hne', he'⟩ rfl
    by_contra h
    simp only [not_or, Prod.ext_iff, Prod.swap] at h
    exact g3 a.1 b.1 c.1 d.1 (u, a.2, b.2, c.2, d.2) ⟨hu, ha, hb, hc, hd, hne, hne',
      fun e e' => h.1 ⟨Prod.ext_iff.1 e, Prod.ext_iff.1 e'⟩,
      fun e e' => h.2 ⟨Prod.ext_iff.1 e, Prod.ext_iff.1 e'⟩⟩
      (Prod.mk_eq_zero.2 ⟨sub_eq_zero.2 he, sub_eq_zero.2 he'⟩)

end Canon
