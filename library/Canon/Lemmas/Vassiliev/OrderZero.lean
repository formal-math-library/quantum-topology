/-
Vassiliev invariants of knots of order zero are constant: every knot is unknotted by crossing
changes.
-/
import Canon.Lemmas.Vassiliev.Height
import Canon.Lemmas.Vassiliev.Split
import Canon.Lemmas.Vassiliev.CurveVal
import Canon.Lemmas.Knot.CosineHeight
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Vassiliev invariants of order zero

A Vassiliev invariant of knots in `ℝ³` of order `0` does not change when a knot passes through
itself in a transversal double point.  This file proves that such an invariant is constant:
`Knot.Link.IsVassilievOfOrderLE.apply_eq_unlink_of_zero`.

The proof changes the crossings of a diagram of the knot all at once.  For a regular direction
`e` of projection the value of the invariant depends on the projection only
(`Vassiliev.singVal_add_height_eq`), so the height of the knot over the plane of projection may
be replaced by `cos (t - t₀)`, where the parameter `t₀` is chosen such that no crossing of the
projection has its two parameters symmetric about `t₀`
(`Vassiliev.exists_forall_not_samePt_add`).  The new knot has one maximum and one minimum of the
height and is therefore trivial (`Knot.isotopic_unlink_of_height_eq`).
-/

open scoped ContDiff Manifold

open Knot

namespace Vassiliev

variable {A : Type*}

/-- An embedded closed curve is a singular curve without double points. -/
theorem IsEmbCurve.isSingCurve {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : IsEmbCurve γ)
    (a b : Fin 0 → ℝ) : IsSingCurve γ a b :=
  ⟨hγ.1, hγ.2.1, fun s t => by
    rw [hγ.2.2]
    exact ⟨Or.inl, fun h => h.elim id fun ⟨j, _⟩ => j.elim0⟩, fun j => j.elim0⟩

/-- The value of an isotopy invariant on an embedded closed curve, as a singular curve without
double points, is its value on the curve. -/
theorem singVal_of_isEmbCurve [AddCommGroup A] {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A}
    (hw : IsIsotopyInvariant w) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : IsEmbCurve γ)
    (a b : Fin 0 → ℝ) : singVal w γ a b = w γ := by
  have hX : IsPosUnfOn 1 (fun _ : Fin 0 → ℝ => γ) a b :=
    ⟨hγ.1.comp contDiff_snd, fun _ t => hγ.periodic t, fun _ _ => ⟨hγ.2.1, fun s t => by
      rw [hγ.2.2]
      exact ⟨Or.inl, fun h => h.elim id fun ⟨j, _⟩ => j.elim0⟩, fun j => j.elim0⟩⟩
  have h := cornerSum_eq_singVal hw hX (η := 1 / 2) (by norm_num) (by norm_num)
  rw [← h]
  simp [cornerSum]

/-- An isotopy invariant does not change when an embedded closed curve is moved by a linear
isometry of `ℝ³` that is the end of a smooth path of linear isometries starting at the
identity. -/
theorem IsIsotopyInvariant.apply_isometry {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A}
    (hw : IsIsotopyInvariant w) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : IsEmbCurve γ)
    {R : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR0 : R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
    (hR : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => R q.1 q.2) :
    w (fun t => R 1 (γ t)) = w γ := by
  have h := hw (fun s t => R s (γ t)) (hR.comp (contDiff_fst.prodMk (hγ.1.comp contDiff_snd)))
    fun s _ => by
      have h1 := ((hγ.isSingCurve Fin.elim0 Fin.elim0).isometry_add (R s) 0).isEmbCurve
      simpa only [add_zero] using h1
  simp only [hR0, LinearIsometryEquiv.coe_refl, id] at h
  exact h.symm

/-- For finitely many pairs of parameters there is a parameter `t₀` such that no pair is
symmetric about `t₀` on the circle. -/
theorem exists_forall_not_samePt_add (C : Finset (ℝ × ℝ)) :
    ∃ t₀ : ℝ, ∀ c ∈ C, ¬ SamePt (c.1 + c.2) (2 * t₀) := by
  have hS : (⋃ c ∈ (C : Set (ℝ × ℝ)), ⋃ m : ℤ,
      {(c.1 + c.2 - m * (2 * Real.pi)) / 2} : Set ℝ).Countable :=
    Set.Countable.biUnion C.countable_toSet fun c _ =>
      Set.countable_iUnion fun m => Set.countable_singleton _
  obtain ⟨t₀, ht₀⟩ := (Set.Countable.dense_compl ℝ hS).nonempty
  refine ⟨t₀, fun c hc h => ht₀ ?_⟩
  obtain ⟨m, hm⟩ := h
  simp only [Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨c, Finset.mem_coe.2 hc, m, by linarith⟩

/-- **Changing all crossings at once.** For an isotopy invariant `w` of closed curves of order
`0` and an embedded closed curve `γ` there are a unit vector `e`, a parameter `t₀` and an
embedded closed curve with the same projection along `e` as `γ`, with the same value of `w`, and
with the height `cos (t - t₀)` in the direction `e`. -/
theorem exists_isEmbCurve_inner_eq_cos [AddCommGroup A]
    {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A} (hw : IsIsotopyInvariant w) (hord : HasOrderLE 0 w)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : IsEmbCurve γ) :
    ∃ (e : EuclideanSpace ℝ (Fin 3)) (t₀ : ℝ) (ζ : ℝ → ℝ), ‖e‖ = 1 ∧
      IsEmbCurve (fun t => γ t + ζ t • e) ∧ w (fun t => γ t + ζ t • e) = w γ ∧
      ∀ t, inner ℝ (γ t + ζ t • e) e = Real.cos (t - t₀) := by
  have hab : IsChordParams (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 :=
    ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  have hκ := hγ.isSingCurve Fin.elim0 Fin.elim0
  obtain ⟨e, he1, he⟩ := exists_isRegularDir hκ
  obtain ⟨C, -, hC⟩ := exists_finset_crossings hκ he
  obtain ⟨t₀, ht₀⟩ := exists_forall_not_samePt_add C
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he1, one_pow]
  set ζ : ℝ → ℝ := fun t => Real.cos (t - t₀) - inner ℝ (γ t) e with hζ_def
  have hζ : IsHeightFor γ Fin.elim0 Fin.elim0 e ζ := by
    refine ⟨(Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).sub
      (hγ.1.inner ℝ contDiff_const), fun t => ?_, fun j => j.elim0, fun s t r hr hst h0 => ?_⟩
    · simp only [hζ_def, hγ.periodic]
      rw [show t + 2 * Real.pi - t₀ = t - t₀ + 2 * Real.pi by ring, Real.cos_add_two_pi]
    · have h1 : inner ℝ (γ s) e - inner ℝ (γ t) e = r := by
        rw [← inner_sub_left, hst, inner_smul_left, hee]
        simp
      have h2 : Real.cos (s - t₀) = Real.cos (t - t₀) := by
        simp only [hζ_def] at h0
        linarith
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 h2
      · have h3 : SamePt s t := ⟨-k, by push_cast; linarith⟩
        rw [(hγ.2.2 s t).2 h3, sub_self] at hst
        rcases smul_eq_zero.1 hst.symm with h4 | h4
        · exact hr h4
        · rw [h4, norm_zero] at he1
          exact zero_ne_one he1
      · obtain ⟨c, hc, ⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ := hC s t r hr hst
        refine ht₀ c hc ⟨k - m₁ - m₂, ?_⟩
        push_cast
        linarith
  have hγ₁ : IsEmbCurve fun t => γ t + ζ t • e := (hζ.isSingCurve hκ he).isEmbCurve
  refine ⟨e, t₀, ζ, he1, hγ₁, ?_, fun t => ?_⟩
  · have h := singVal_add_height_eq hw hord hab hκ he C hC hζ
    rwa [singVal_of_isEmbCurve hw hγ₁, singVal_of_isEmbCurve hw hγ] at h
  · rw [inner_add_left, inner_smul_left, hee]
    simp [hζ_def]

/-- **Vassiliev invariants of order zero are constant.** A Vassiliev invariant of knots in `ℝ³`
of order `0` takes on every knot the same value as on the trivial knot: the crossings of a
diagram are changed until the height over the plane of the diagram has one maximum and one
minimum. -/
theorem _root_.Knot.Link.IsVassilievOfOrderLE.apply_eq_unlink_of_zero [AddCommGroup A]
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE 0 v)
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    v K = v (unlink 1) := by
  have hw := isIsotopyInvariant_curveVal hv.1
  obtain ⟨e, t₀, ζ, he1, hγ₁, e1, hin⟩ :=
    exists_isEmbCurve_inner_eq_cos hw (hasOrderLE_curveVal hv) (isEmbCurve_link K 0)
  -- the direction of projection becomes vertical
  obtain ⟨R, σ, hR0, hR, hσ, hR1⟩ := exists_isometry_height he1
  have e2 := hw.apply_isometry hγ₁ hR0 hR
  have hγ₂ : IsEmbCurve fun t => R 1 (K 0 t + ζ t • e) := by
    have h1 := ((hγ₁.isSingCurve Fin.elim0 Fin.elim0).isometry_add (R 1) 0).isEmbCurve
    simpa only [add_zero] using h1
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ, ∀ t, σ * Real.cos (t - t₀) = Real.cos (t - t₁) := by
    have hσ' : σ * σ = 1 := by rw [← sq]; exact hσ
    rcases mul_self_eq_one_iff.1 hσ' with h | h
    · exact ⟨t₀, fun t => by rw [h, one_mul]⟩
    · refine ⟨t₀ + Real.pi, fun t => ?_⟩
      rw [h, show t - (t₀ + Real.pi) = t - t₀ - Real.pi by ring, Real.cos_sub_pi]
      ring
  have iso := isotopic_unlink_of_height_eq hγ₂.link (fun _ => t₁) fun i s => by
    rw [IsEmbCurve.link_apply, hR1, hin, ht₁]
    simp
  rw [← curveVal_link v K 0, ← e1, ← e2, curveVal_of_isEmbCurve v hγ₂]
  exact hv.1 _ _ iso

end Vassiliev
