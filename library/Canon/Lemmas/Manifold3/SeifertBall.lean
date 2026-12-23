/-
The closed three-ball has no Seifert fibration.
-/
import Canon.Lemmas.Jordan.CirclePartition
import Canon.Lemmas.Manifold3.SeifertBoundary
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Complex.Circle

/-!
# The closed ball has no Seifert fibration

The fibres through boundary points of a Seifert fibration consist of boundary points, and the
two-sphere is not a disjoint union of circles.

* `Manifold3.not_forall_classes_circle_sphere_two`: the classes of an equivalence relation on the
  two-sphere are not all circles.
* `Manifold3.isEmpty_seifertFibration_closedBall`: the closed three-ball has no Seifert fibration.
-/

open Metric Set Topology

namespace Manifold3

/-- The round two-sphere is not a disjoint union of circles. -/
theorem not_forall_classes_circle_sphere_two
    (r : Setoid (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ¬ ∀ c ∈ r.classes, Nonempty (↥c ≃ₜ Circle) := by
  intro h
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let e : ↥({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ ℂ :=
    (Homeomorph.setCongr (stereographic'_source (n := 2) p).symm).trans
      ((stereographic' 2 p).toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target (n := 2) p)).trans
          ((Homeomorph.Set.univ _).trans
            Complex.orthonormalBasisOneI.repr.symm.toHomeomorph)))
  let g : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z => (e.symm z).1
  have hgc : Continuous g := continuous_subtype_val.comp e.symm.continuous
  have hgne : ∀ z, g z ≠ p := fun z => (e.symm z).2
  have hginj : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  have hge : ∀ x : ↥({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)), g (e x) = x.1 :=
    fun x => congrArg Subtype.val (e.symm_apply_apply x)
  have hJ : ∀ z, ¬ r p (g z) → Jordan.IsJordanCurve {w | r (g w) (g z)} := by
    intro z hz
    obtain ⟨f⟩ := h {x | r x (g z)} (r.mem_classes (g z))
    have hne : ∀ ζ : Circle, (f.symm ζ).1 ∈ ({p}ᶜ : Set _) := fun ζ hp => by
      have h2 : r (f.symm ζ).1 (g z) := (f.symm ζ).2
      rw [mem_singleton_iff.1 hp] at h2
      exact hz h2
    refine ⟨fun ζ => e ⟨(f.symm ζ).1, hne ζ⟩, by fun_prop, fun ζ ζ' hζ => ?_, ?_⟩
    · exact f.symm.injective (Subtype.ext (congrArg (fun x => x.1) (e.injective hζ)))
    · ext w
      constructor
      · rintro ⟨ζ, rfl⟩
        show r (g (e ⟨_, hne ζ⟩)) (g z)
        rw [hge]
        exact (f.symm ζ).2
      · intro hw
        refine ⟨f ⟨g w, hw⟩, e.symm.injective (Subtype.ext ?_)⟩
        simp only [e.symm_apply_apply, f.symm_apply_apply]
        rfl
  set 𝒥 : Set (Set ℂ) := {J | ∃ z, ¬ r p (g z) ∧ J = {w | r (g w) (g z)}} with h𝒥
  have h𝒥J : ∀ J ∈ 𝒥, Jordan.IsJordanCurve J := by
    rintro J ⟨z, hz, rfl⟩
    exact hJ z hz
  have hdisj : 𝒥.PairwiseDisjoint id := by
    rintro J ⟨z, hz, rfl⟩ J' ⟨z', hz', rfl⟩ hne
    refine disjoint_left.2 fun w hw hw' => hne ?_
    ext v
    exact ⟨fun hv => r.trans (r.trans hv (r.symm hw)) hw',
      fun hv => r.trans (r.trans hv (r.symm hw')) hw⟩
  obtain ⟨f⟩ := h {x | r x p} (r.mem_classes p)
  set A : Set ℂ := {w | r p (g w)} with hA
  have hA' : ∃ z, z ∉ A := by
    by_contra hall
    push Not at hall
    have huniv : {x | r x p} = univ := by
      ext x
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      by_cases hx : x = p
      · rw [hx]; exact r.refl p
      · have := hall (e ⟨x, hx⟩)
        rw [hA, mem_ofPred_eq, hge] at this
        exact r.symm this
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ Circle) :=
      ⟨((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ _)).symm.trans f⟩
    obtain ⟨φ⟩ := this
    set u : ℂ → Circle := fun z => (φ p)⁻¹ * φ (g z) with hu
    have hu1 : ∀ z, u z ≠ 1 := fun z h1 =>
      hgne z (φ.injective (inv_mul_eq_one.1 h1).symm)
    have huinj : Function.Injective u := fun a b hab =>
      hginj (φ.injective (mul_left_cancel hab))
    set k : ℂ → ℝ := fun z => Complex.arg (-(u z : ℂ)) with hk
    have hkc : Continuous k := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      refine ContinuousAt.comp (g := Complex.arg) (f := fun z => -(u z : ℂ)) ?_ (by fun_prop)
      refine Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 ?_)
      by_contra hcon
      push Not at hcon
      refine hu1 z (Circle.ext ?_)
      have hn : ‖(u z : ℂ)‖ = 1 := Circle.norm_coe _
      have him : (u z : ℂ).im = 0 := by simpa using hcon.2
      have hre : 0 ≤ (u z : ℂ).re := by simpa using hcon.1
      rw [← Complex.re_add_im (u z : ℂ), him] at hn ⊢
      simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hre] at hn ⊢
      simp [hn]
    have hkinj : Function.Injective k := fun a b hab => huinj (Circle.ext (by
      have := congrArg (fun t : ℝ => Complex.exp (t * Complex.I)) hab
      simp only [hk] at this
      have ha := Complex.norm_mul_exp_arg_mul_I (-(u a : ℂ))
      have hb := Complex.norm_mul_exp_arg_mul_I (-(u b : ℂ))
      rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at ha hb
      rw [ha, hb] at this
      exact neg_injective this))
    set F : ℝ → ℝ := fun t => k (Circle.exp t) - k (Circle.exp (t + Real.pi)) with hF
    have hFc : Continuous F := by fun_prop
    have hF0 : F Real.pi = -F 0 := by
      simp only [hF, zero_add, ← two_mul, Circle.exp_two_pi, Circle.exp_zero, neg_sub]
    obtain ⟨t, ht⟩ : ∃ t, F t = 0 := by
      rcases le_total (F 0) 0 with h0 | h0
      · exact mem_range_of_exists_le_of_exists_ge hFc ⟨0, h0⟩ ⟨Real.pi, by linarith⟩
      · exact mem_range_of_exists_le_of_exists_ge hFc ⟨Real.pi, by linarith⟩ ⟨0, h0⟩
    have h2 := hkinj (sub_eq_zero.1 ht)
    rw [Circle.exp_add, Circle.coe_mul] at h2
    have h3 : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by simp [Circle.coe_exp]
    rw [h3] at h2
    exact Circle.coe_ne_zero (Circle.exp t) (by linear_combination h2 / 2)
  obtain ⟨z₀, hz₀⟩ := hA'
  refine Jordan.not_inside_subset_sUnion h𝒥J hdisj
    (J₀ := {w | r (g w) (g z₀)}) ⟨z₀, hz₀, rfl⟩ fun w hw => ?_
  by_cases hwA : w ∈ A
  swap
  · exact ⟨{v | r (g v) (g w)}, ⟨w, hwA, rfl⟩, r.refl _⟩
  exfalso
  set q : Circle := f ⟨p, r.refl p⟩ with hq
  let γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun t => (f.symm (q * Circle.exp t)).1
  have hγp : ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi), γ t ≠ p := by
    intro t ht hp
    have h1 : f.symm (q * Circle.exp t) = ⟨p, r.refl p⟩ := Subtype.ext hp
    have h2 : q * Circle.exp t = q := by
      have := congrArg f h1
      rwa [f.apply_symm_apply] at this
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (mul_eq_left.1 h2)
    rcases le_or_gt k 0 with hk0 | hk0
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      nlinarith [ht.1, Real.pi_pos]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      nlinarith [ht.2, Real.pi_pos]
  have hconn : IsPreconnected A := by
    have hAeq : g '' A = γ '' Ioo (0 : ℝ) (2 * Real.pi) := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        set u : Circle := q⁻¹ * f ⟨g v, r.symm hv⟩ with hu
        have hu1 : u ≠ 1 := by
          intro h1
          have : f ⟨g v, r.symm hv⟩ = q := (inv_mul_eq_one.1 (hu ▸ h1)).symm
          exact hgne v (congrArg Subtype.val (f.injective this))
        have hm := Complex.arg_mem_Ioc (u : ℂ)
        by_cases hpos : 0 < Complex.arg (u : ℂ)
        · refine ⟨Complex.arg (u : ℂ), ⟨hpos, by linarith [hm.2, Real.pi_pos]⟩, ?_⟩
          show (f.symm (q * Circle.exp (Complex.arg (u : ℂ)))).1 = g v
          rw [Circle.exp_arg, hu, mul_inv_cancel_left, f.symm_apply_apply]
        · have h0 : Complex.arg (u : ℂ) ≠ 0 := fun h0 => hu1 (by
            rw [← Circle.exp_arg u, h0, Circle.exp_zero])
          refine ⟨Complex.arg (u : ℂ) + 2 * Real.pi, ⟨by linarith [hm.1, Real.pi_pos], ?_⟩, ?_⟩
          · linarith [lt_of_le_of_ne (not_lt.1 hpos) h0]
          · show (f.symm (q * Circle.exp (Complex.arg (u : ℂ) + 2 * Real.pi))).1 = g v
            rw [Circle.exp_add_two_pi, Circle.exp_arg, hu, mul_inv_cancel_left, f.symm_apply_apply]
      · rintro ⟨t, ht, rfl⟩
        refine ⟨e ⟨γ t, hγp t ht⟩, ?_, hge _⟩
        show r p (g (e ⟨γ t, hγp t ht⟩))
        rw [hge]
        exact r.symm (f.symm _).2
    have hind : IsInducing g :=
      (IsEmbedding.subtypeVal.comp e.symm.isEmbedding).toIsInducing
    rw [← hind.isPreconnected_image, hAeq]
    exact isPreconnected_Ioo.image γ (by fun_prop)
  have hsub : A ⊆ Jordan.inside {v | r (g v) (g z₀)} := by
    refine Jordan.subset_inside_of_isPreconnected hconn (disjoint_left.2 fun v hv hv' => ?_) hwA hw
    exact hz₀ (r.trans hv hv')
  have hJ0 := hJ z₀ hz₀
  have hbd : Bornology.IsBounded A := by
    obtain ⟨δ, hδc, -, hδ⟩ := hJ0
    refine (Jordan.isBounded_inside ?_).subset hsub
    rw [← hδ]
    exact isCompact_range hδc
  obtain ⟨K, hK, hAK⟩ : ∃ K, IsCompact K ∧ A ⊆ K :=
    ⟨closure A, hbd.isCompact_closure, subset_closure⟩
  have hlim : p ∈ closure (g '' A) := by
    have hcont : Continuous γ := by fun_prop
    have h0 : γ 0 = p := by simp [γ, hq]
    rw [← h0]
    refine map_mem_closure hcont (s := Ioo (0 : ℝ) (2 * Real.pi)) ?_ ?_
    · rw [closure_Ioo (by positivity)]
      exact left_mem_Icc.2 (by positivity)
    · intro t ht
      refine ⟨e ⟨γ t, hγp t ht⟩, ?_, hge _⟩
      show r p (g (e ⟨γ t, hγp t ht⟩))
      rw [hge]
      exact r.symm (f.symm _).2
  obtain ⟨v, -, hv⟩ : p ∈ g '' K :=
    (hK.image hgc).isClosed.closure_subset (closure_mono (image_mono hAK) hlim)
  exact hgne v hv

/-- The closed three-ball has no Seifert fibration: its boundary sphere would be a disjoint union
of fibres. -/
theorem isEmpty_seifertFibration_closedBall :
    IsEmpty (SeifertFibration (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  refine ⟨fun S => ?_⟩
  let ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun x => ⟨x.1, sphere_subset_closedBall x.2⟩
  have hι : IsEmbedding ι :=
    IsEmbedding.codRestrict IsEmbedding.subtypeVal _ fun x => sphere_subset_closedBall x.2
  refine not_forall_classes_circle_sphere_two (Setoid.comap ι S.fibres) ?_
  rintro c ⟨x, rfl⟩
  obtain ⟨f⟩ := S.isCircle {z | S.fibres z (ι x)} (S.fibres.mem_classes (ι x))
  have himg : ι '' {y | Setoid.comap ι S.fibres y x} = {z | S.fibres z (ι x)} := by
    ext z
    refine ⟨fun ⟨y, hy, hyz⟩ => hyz ▸ hy, fun hz => ?_⟩
    have hx : ι x ∈ TopManifold.boundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      rw [TopManifold.boundary_closedBall]
      exact mem_sphere_zero_iff_norm.1 x.2
    have hb := S.mem_boundary_of_rel hx hz
    rw [TopManifold.boundary_closedBall] at hb
    exact ⟨⟨z.1, mem_sphere_zero_iff_norm.2 hb⟩, hz, rfl⟩
  exact ⟨(hι.homeomorphImage _).trans ((Homeomorph.setCongr himg).trans f)⟩

end Manifold3
