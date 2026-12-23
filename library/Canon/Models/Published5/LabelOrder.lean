/-
The order of the labels around the vertices of an intersection graph.
-/
import Canon.Models.Published5.IntersectionGraph
import Mathlib.Topology.Homotopy.Lifting

/-!
# The order of the labels

The labels of an intersection graph are punctures of the other surface.  Around a vertex they follow
one another in the order in which the second knot runs through its punctures, or in the opposite
order.  The boundary circle at a vertex passes to the side of the other surface to which the second
knot passes at the label, or at each endpoint to the other side.

## Main results

* `Published5.MeridionalSurface.IntersectionGraph.exists_label_next`: the order of the labels.
* `Published5.MeridionalSurface.IntersectionGraph.exists_sign_side`: the sides to which a boundary
  circle passes.
-/

open Set Topology

namespace Published5.MeridionalSurface.IntersectionGraph

/-- A continuous function that passes above its value at `a` and below its value at `b`, and between
takes no value of a set that contains both, increases from one to the other, and the set has no
value between them. -/
theorem lt_of_crosses {ρ : ℝ → ℝ} (hρ : Continuous ρ) {a b : ℝ} {Z : Set ℝ} (ha : ρ a ∈ Z)
    (hZ : ∀ t ∈ Ioo a b, ρ t ∉ Z) {t t' : ℝ} (ht : t ∈ Ioo a b) (ht' : t' ∈ Ioo a b)
    (hat : ρ a < ρ t)
    (hbt : ρ t' < ρ b) : ρ a < ρ b ∧ ∀ r ∈ Ioo (ρ a) (ρ b), r ∉ Z := by
  have hivt : ∀ s ∈ Ioo a b, ∀ s' ∈ Ioo a b, ∀ r ∈ Icc (ρ s) (ρ s'), r ∉ Z := by
    intro s hs s' hs' r hr hrZ
    obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc hρ.continuousOn (Icc_subset_uIcc hr)
    exact hZ x (ordConnected_Ioo.uIcc_subset hs hs' hx) hrZ
  have h1 : ρ a < ρ t' := lt_of_not_ge fun h => hivt t' ht' t ht _ ⟨h, hat.le⟩ ha
  have hab : a < b := ht.1.trans ht.2
  refine ⟨h1.trans hbt, fun r hr => ?_⟩
  obtain ⟨s, hs, hs'⟩ :=
    (((hρ.tendsto a).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hr.1)).and
    (Ioo_mem_nhdsGT hab) |>.exists
  obtain ⟨s', hs1, hs1'⟩ :=
    (((hρ.tendsto b).mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hr.2)).and
    (Ioo_mem_nhdsLT hab) |>.exists
  exact hivt s hs' s' hs1' r ⟨hs.le, hs1.le⟩

variable {M M' X V : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace X]
  {ν : Circle × ℂ → M} {ν' : Circle × ℂ → M'} {P : MeridionalSurface ν X}
  {Q : MeridionalSurface ν' X} {m : ℕ} (Γ : IntersectionGraph P Q V m)

/-- There are angles `ρ t` such that the boundary circle at a vertex lies over the points
`Circle.exp (ρ t)` of the second knot.  They pass the labels in the sense `u` at all vertices. -/
theorem exists_angle_label : ∃ u : ℤˣ, ∀ v, ∃ (θ : ℤ → ℝ) (ρ : ℝ → ℝ), StrictMono θ ∧
    Continuous ρ ∧ (∀ k : ℤ, Γ.endpoint (v, k) = P.torus (Γ.puncture v, Circle.exp (θ k)) ∧
      Γ.label k = Circle.exp (u * ρ (θ k))) ∧
    (∀ t, ∃ w, P.torus (Γ.puncture v, Circle.exp t) = Q.torus (Circle.exp (u * ρ t), w)) ∧
    (∀ t, Circle.exp (u * ρ t) ∈ Q.punctures → t ∈ range θ) ∧
    ∀ k, ∀ᶠ t in 𝓝 (θ k), SignType.sign (ρ t - ρ (θ k)) = SignType.sign (t - θ k) := by
  obtain ⟨u, hu⟩ := Γ.exists_sense
  refine ⟨u, fun v => ?_⟩
  obtain ⟨θ, hmono, hθ⟩ := Γ.exists_angle v
  have huu : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  -- the boundary circle at `v` in the coordinates of the second knot
  let ζ : C(ℝ, Circle) :=
    ⟨fun t => (Q.boundaryTorus.symm (P.boundaryTorus (Γ.puncture v, Circle.exp t))).1, by fun_prop⟩
  obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective (ζ 0)
  obtain ⟨ρ, ⟨-, hρ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ζ 0 a₀ ha₀
  have hexp : ∀ x, Circle.exp (u * (u * x)) = Circle.exp x := fun x => by
    rw [← mul_assoc, huu, one_mul]
  have htorus : ∀ t, ∃ w,
      P.torus (Γ.puncture v, Circle.exp t) = Q.torus (Circle.exp (u * (u * ρ t)), w) := fun t => by
    refine ⟨(Q.boundaryTorus.symm (P.boundaryTorus (Γ.puncture v, Circle.exp t))).2, ?_⟩
    rw [hexp, show Circle.exp (ρ t) = ζ t from congrFun hρ t, ← coe_boundaryTorus,
      ← coe_boundaryTorus]
    exact congrArg Subtype.val (Q.boundaryTorus.apply_symm_apply _).symm
  have hlabel : ∀ k : ℤ, (Γ.label k : Circle) = Circle.exp (u * (u * ρ (θ k))) := fun k => by
    obtain ⟨w, hw⟩ := htorus (θ k)
    obtain ⟨w', hw'⟩ := Γ.exists_eq_torus v k
    exact congrArg Prod.fst (Q.injective_torus (hw'.symm.trans ((hθ k).2.trans hw)))
  have hrange : ∀ t, Circle.exp (u * (u * ρ t)) ∈ Q.punctures → t ∈ range θ := fun t ht => by
    obtain ⟨w, hw⟩ := htorus t
    exact (Γ.range_angle hθ).ge (show _ ∈ Q.surface from hw ▸ (Q.torus_mem_surface_iff _ _).2 ht)
  refine ⟨θ, fun t => u * ρ t, hmono, by fun_prop, fun k => ⟨(hθ k).2, hlabel k⟩, htorus, hrange,
    fun k => ?_⟩
  -- at each endpoint it runs along the second knot in the sense `u`
  have h1 : Filter.Tendsto (fun t => t - θ k) (𝓝 (θ k)) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' _ _ (sub_self _)
  have h2 : ∀ᶠ t in 𝓝 (θ k), |u * ρ t - u * ρ (θ k)| < Real.pi := by
    have h : Continuous fun t => |u * ρ t - u * ρ (θ k)| := by fun_prop
    exact (h.tendsto _).eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  have h3 : ∀ᶠ t in 𝓝 (θ k), t ∈ Ioo (θ (k - 1)) (θ (k + 1)) :=
    Ioo_mem_nhds (hmono (sub_one_lt k)) (hmono (Int.lt_succ k))
  filter_upwards [h1.eventually (hu v k _ (hθ k).2), h2, h3] with t ⟨r, hr, w', hrt⟩ htπ ht
  show SignType.sign (u * ρ t - u * ρ (θ k)) = _
  rcases eq_or_ne t (θ k) with rfl | hne
  · rw [sub_self, sub_self]
  set σ := SignType.sign (t - θ k) with hσ
  have hσ1 : |(σ : ℝ)| = 1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [hσ, sign_neg (sub_neg.2 h)]
    · simp [hσ, sign_pos (sub_pos.2 h)]
  have hrπ : |(σ : ℝ) * r| < Real.pi := by
    rw [abs_mul, hσ1, one_mul, abs_of_nonneg hr.1]
    exact hr.2
  obtain ⟨w, hw⟩ := htorus t
  rw [← Circle.exp_add, add_sub_cancel, hw, hlabel, ← Circle.exp_add, mul_assoc, ← mul_add] at hrt
  have h4 : u * ρ t - u * ρ (θ k) = σ * r := by
    have hinj : ∀ x y : ℝ, Circle.exp (u * x) = Circle.exp (u * y) → Circle.exp x = Circle.exp y :=
      fun x y h => by
        rw [Circle.exp_intCast_mul, Circle.exp_intCast_mul] at h
        rcases Int.units_eq_one_or u with rfl | rfl <;> simpa using h
    have h5 : Circle.exp (u * ρ t - u * ρ (θ k)) = Circle.exp (σ * r) := by
      rw [Circle.exp_sub, div_eq_iff_eq_mul', ← Circle.exp_add]
      exact hinj _ _ (congrArg Prod.fst (Q.injective_torus hrt))
    rw [← Circle.arg_exp (neg_lt_of_abs_lt htπ) (lt_of_abs_lt htπ).le, h5,
      Circle.arg_exp (neg_lt_of_abs_lt hrπ) (lt_of_abs_lt hrπ).le]
  have hr0 : r ≠ 0 := by
    rintro rfl
    obtain ⟨l, rfl⟩ := hrange t (by
      rw [sub_eq_zero.1 (h4.trans (mul_zero _)), ← hlabel]
      exact (Γ.label k).2)
    have h5 := hmono.lt_iff_lt.1 ht.1
    have h6 := hmono.lt_iff_lt.1 ht.2
    exact hne (congrArg θ (by omega))
  rw [h4, sign_mul, sign_pos (hr.1.lt_of_ne' hr0), mul_one]
  cases σ <;> simp

/-- Around a vertex, the labels follow one another as the punctures do along the second knot, or in
the opposite order. -/
theorem exists_label_next : ∃ u : ℤˣ, ∀ i, ∃ s : ℝ, 0 < s ∧
    (Γ.label (i + 1) : Circle) = Γ.label i * Circle.exp (u * s) ∧
      ∀ t ∈ Ioo 0 s, Γ.label i * Circle.exp (u * t) ∉ Q.punctures := by
  obtain ⟨u, hu⟩ := Γ.exists_angle_label
  refine ⟨u, fun i => ?_⟩
  obtain ⟨z₀, hz₀⟩ := P.nonempty_punctures
  obtain ⟨v, -⟩ := Γ.puncture.surjective ⟨z₀, hz₀⟩
  obtain ⟨θ, ρ, hmono, hρ, hlabel, -, hrange, hsign⟩ := hu v
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  have hk : θ k < θ (k + 1) := hmono (Int.lt_succ k)
  obtain ⟨t, ht, ht'⟩ := (((hsign k).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hk)).exists
  obtain ⟨t₁, ht₁, ht₁'⟩ :=
    (((hsign (k + 1)).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hk)).exists
  rw [sign_pos (sub_pos.2 ht'.1), sign_eq_one_iff, sub_pos] at ht
  rw [sign_neg (sub_neg.2 ht₁'.2), sign_eq_neg_one_iff, sub_neg] at ht₁
  obtain ⟨hlt, hZ⟩ := lt_of_crosses (Z := {r | Circle.exp (u * r) ∈ Q.punctures}) hρ
    (by
      rw [mem_ofPred_eq, ← (hlabel k).2]
      exact (Γ.label k).2)
    (fun t ht h => by
      obtain ⟨l, rfl⟩ := hrange t h
      have h1 := hmono.lt_iff_lt.1 ht.1
      have h2 := hmono.lt_iff_lt.1 ht.2
      omega) ht' ht₁' ht ht₁
  refine ⟨ρ (θ (k + 1)) - ρ (θ k), sub_pos.2 hlt, ?_, fun r hr => ?_⟩
  · rw [show ((k : ZMod m) + 1) = ((k + 1 : ℤ) : ZMod m) by push_cast; rfl, (hlabel _).2,
      (hlabel _).2, ← Circle.exp_add, ← mul_add, add_sub_cancel]
  · rw [(hlabel _).2, ← Circle.exp_add, ← mul_add]
    exact hZ _ ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- At each endpoint, the boundary circle at the vertex passes to the side of the other surface to
which the second knot passes at the label, or at each endpoint to the other side. -/
theorem exists_sign_side : ∃ u : ℤˣ, ∀ (c : Q.Coorientation) v i w,
    Γ.endpoint (v, i) = P.torus (Γ.puncture v, w) → ∀ᶠ s in 𝓝 (0 : ℝ),
      (SignType.sign (c.side (P.torus (Γ.puncture v, w * Circle.exp s))) : ℤ) =
        u * Q.sign c (Γ.label i) * SignType.sign s := by
  obtain ⟨u, hu⟩ := Γ.exists_angle_label
  refine ⟨u, fun c v i w hw => ?_⟩
  obtain ⟨θ, ρ, -, hρ, hlabel, htorus, -, hsign⟩ := hu v
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  obtain rfl : Circle.exp (θ k) = w :=
    congrArg Prod.snd (P.injective_torus ((hlabel k).1.symm.trans hw))
  have h1 : Filter.Tendsto (fun s => θ k + s) (𝓝 0) (𝓝 (θ k)) :=
    (continuous_const.add continuous_id).tendsto' _ _ (add_zero _)
  have h2 : Filter.Tendsto (fun s => u * (ρ (θ k + s) - ρ (θ k))) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun s => u * (ρ (θ k + s) - ρ (θ k))).tendsto' _ _ (by simp)
  filter_upwards [h1.eventually (hsign k), h2.eventually (c.eventually_sign_side (Γ.label k))]
    with s hs hs'
  obtain ⟨w', hw'⟩ := htorus (θ k + s)
  have h3 := hs' w'
  rw [(hlabel k).2, ← Circle.exp_add, ← mul_add, add_sub_cancel, ← hw', Circle.exp_add] at h3
  rw [h3, sign_mul, hs, add_sub_cancel_left, SignType.coe_mul, mul_comm (u : ℤ), mul_assoc]
  congr 2
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

end Published5.MeridionalSurface.IntersectionGraph
