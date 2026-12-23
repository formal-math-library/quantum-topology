/-
A fibre doubly covered by the nearby fibres is not regular.
-/
import Canon.Lemmas.Topology.CircleDegree
import Canon.Manifold3.SeifertFibred

/-!
# A fibre doubly covered by the nearby fibres is not regular

If near a fibre there is a family of fibres each of which winds twice around it, then the fibre
is not the core of a fibred solid torus of multiplicity one.
-/

open Set Metric
open scoped Topology unitInterval

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- If the fibres `γ (r, ·)`, `r > 0`, are parametrised injectively and converge to the double
cover `θ ↦ k (θ²)` of a fibre, then that fibre is not the core of a fibred solid torus of type
`(p, 1)`. -/
theorem false_of_double_cover (T : closedBall (0 : ℂ) 1 × Circle → M) (p : ℤ)
    (hemb : Topology.IsClosedEmbedding T)
    (hcomap : Setoid.comap T S.fibres = fibredSolidTorus p 1)
    (hnhds : range T ∈ 𝓝ˢ (T '' {x | (x.1 : ℂ) = 0})) (γ : C(ℝ × Circle, M))
    (k : C(Circle, M)) (hk : ∀ θ : Circle, γ (0, θ) = k (θ ^ 2))
    (hcore : ∀ θ, k θ ∈ T '' {x | (x.1 : ℂ) = 0})
    (hinj : ∀ r : ℝ, 0 < r → Function.Injective fun θ => γ (r, θ))
    (hfib : ∀ r : ℝ, 0 < r → ∀ (θ : Circle) (x : M),
      S.fibres (γ (r, θ)) x ↔ ∃ η, x = γ (r, η)) :
    False := by
  have hev : ∀ θ : Circle, ∀ᶠ q : ℝ × Circle in 𝓝 (0, θ),
      γ q ∈ interior (range T) := fun θ => by
    have hmem : γ (0, θ) ∈ interior (range T) :=
      subset_interior_iff_mem_nhdsSet.mpr hnhds (by rw [hk θ]; exact hcore (θ ^ 2))
    exact γ.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hmem)
  obtain ⟨δ, hδ, hδmem⟩ := Metric.eventually_nhds_iff.mp
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun r θ => γ (r, θ) ∈ interior (range T)) fun θ _ => hev θ)
  have hin : ∀ (t : unitInterval) (θ : Circle), γ ((t : ℝ) * (δ / 2), θ) ∈ range T :=
    fun t θ => interior_subset (hδmem (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [t.property.1])]
      nlinarith [t.property.2, t.property.1]) θ (mem_univ θ))
  let e := hemb.isEmbedding.toHomeomorph
  let g : C(range T, Circle) := ⟨fun y => (e.symm y).2, e.symm.continuous.snd⟩
  let H : C(unitInterval × Circle, Circle) :=
    g.comp ⟨fun x => ⟨γ ((x.1 : ℝ) * (δ / 2), x.2), hin x.1 x.2⟩, by fun_prop⟩
  let h0 : C(Circle, Circle) := H.comp ⟨fun θ => ((0 : unitInterval), θ), by fun_prop⟩
  let h1 : C(Circle, Circle) := H.comp ⟨fun θ => ((1 : unitInterval), θ), by fun_prop⟩
  have hhom : h0.Homotopic h1 :=
    ⟨{ toContinuousMap := H, map_zero_left := fun θ => rfl, map_one_left := fun θ => rfl }⟩
  have hW : ∀ y : range T, T (e.symm y) = y := fun y => by
    conv_rhs => rw [← e.apply_symm_apply y]
    rfl
  have hWγ : ∀ (t : unitInterval) (θ : Circle),
      T (e.symm ⟨γ ((t : ℝ) * (δ / 2), θ), hin t θ⟩) = γ ((t : ℝ) * (δ / 2), θ) :=
    fun t θ => hW _
  have hWsymm : ∀ x, e.symm ⟨T x, mem_range_self x⟩ = x := fun x => by
    rw [e.symm_apply_eq]
    rfl
  have hrel : ∀ x y, S.fibres (T x) (T y) ↔
      ∃ η : Circle, (y.1 : ℂ) = (η ^ p : Circle) * x.1 ∧ y.2 = η * x.2 := fun x y => by
    have h : S.fibres (T x) (T y) ↔ fibredSolidTorus p 1 x y := by
      rw [← hcomap]; rfl
    rw [h]
    refine exists_congr fun η => and_congr_right fun _ => ?_
    rw [zpow_one]
  have hr0 : 0 < ((1 : unitInterval) : ℝ) * (δ / 2) := by simp [hδ]
  have hbij : Function.Bijective h1 := by
    refine ⟨fun θ θ' hθ => hinj _ hr0 ?_, fun w => ?_⟩
    · have hf := (hfib _ hr0 θ (γ (((1 : unitInterval) : ℝ) * (δ / 2), θ'))).mpr ⟨θ', rfl⟩
      rw [← hWγ 1 θ, ← hWγ 1 θ', hrel] at hf
      obtain ⟨η, hη1, hη2⟩ := hf
      have hη : η = 1 := by
        have : (e.symm ⟨γ (((1 : unitInterval) : ℝ) * (δ / 2), θ), hin 1 θ⟩).2 =
            (e.symm ⟨γ (((1 : unitInterval) : ℝ) * (δ / 2), θ'), hin 1 θ'⟩).2 := hθ
        rw [← this] at hη2
        exact mul_right_cancel (hη2.symm.trans (one_mul _).symm)
      subst hη
      simp only [one_zpow, Circle.coe_one, one_mul] at hη1
      have hee := Prod.ext (Subtype.ext hη1.symm) hθ
      exact congrArg Subtype.val (e.symm.injective hee)
    · let x := e.symm ⟨γ (((1 : unitInterval) : ℝ) * (δ / 2), 1), hin 1 1⟩
      let η : Circle := w / x.2
      let y : closedBall (0 : ℂ) 1 × Circle := (⟨(η ^ p : Circle) * x.1, by
        rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
        exact mem_closedBall_zero_iff.mp x.1.property⟩, w)
      have hy : S.fibres (γ (((1 : unitInterval) : ℝ) * (δ / 2), 1)) (T y) := by
        rw [← hWγ 1 1, hrel]
        exact ⟨η, rfl, (div_mul_cancel w x.2).symm⟩
      obtain ⟨θ, hθ⟩ := (hfib _ hr0 1 (T y)).mp hy
      refine ⟨θ, ?_⟩
      show (e.symm ⟨γ (((1 : unitInterval) : ℝ) * (δ / 2), θ), hin 1 θ⟩).2 = w
      have : (⟨γ (((1 : unitInterval) : ℝ) * (δ / 2), θ), hin 1 θ⟩ : range T) =
          ⟨T y, mem_range_self y⟩ := Subtype.ext hθ.symm
      rw [this, hWsymm]
  let s : Circle ≃ₜ Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h1 hbij) h1.continuous
  have hd1 : Circle.degree h1 = 1 ∨ Circle.degree h1 = -1 := Circle.degree_homeomorph s
  have hmemk : ∀ θ, k θ ∈ range T := fun θ => image_subset_range _ _ (hcore θ)
  have h0eq : h0 = (g.comp ⟨fun θ => ⟨k θ, hmemk θ⟩, by fun_prop⟩).comp
      ⟨fun z => z ^ (2 : ℤ), continuous_zpow 2⟩ := by
    refine ContinuousMap.ext fun θ => ?_
    show (e.symm _).2 = (e.symm _).2
    congr 2
    exact Subtype.ext (by simp [hk, zpow_ofNat])
  have hd0 := Circle.degree_eq_of_homotopic hhom
  rw [h0eq, Circle.degree_comp, Circle.degree_zpow] at hd0
  omega

end Manifold3.SeifertFibration
