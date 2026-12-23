/-
Every class of right hand sides of a moving equation is met by the products of bumps in time with
vectors of a dense set.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingIndex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense

/-!
# Right hand sides of a moving equation modulo the range

Let the operator of `v' + A(t) v + B(t) v = f` rest before and after an interval and be
solvable at both ends.  Cut off after the time at which it rests, the solution of an end shows that
every bounded right hand side differs from one of a bounded solution by a path that tends to zero.
So when the right hand sides are closed of finite codimension, the products of bumps with vectors
of a dense set meet every class, and a map read by the equation has its index.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_pathRightHandSide_sub_tendsto_zero`: decay.
* `FarTopology.InstantonClosed.Cylinder.sup_pathRightHandSides_eq_top`: every class is reached.
* `FarTopology.InstantonClosed.Cylinder.index_eq_pathIndex`: the index.
-/

open Set Filter Topology Module
open scoped RealInnerProductSpace BoundedContinuousFunction ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- The solution of an end, cut off where the operator rests, gives a right hand side. -/
theorem exists_cutRightHandSide {A₀ : S →ₗ[ℝ] H} {B₀ : H →L[ℝ] H} {f x : ℝ →ᵇ H}
    (hx : IsWeak i A₀ (fun _ => B₀) f x) (B : ℝ →ᵇ (H →L[ℝ] H))
    {χ d : ℝ → ℝ} (hχ : ∀ t, HasDerivAt χ (d t) t) (hd : Continuous d) {C : ℝ}
    (hC : ∀ t, |χ t| ≤ C ∧ |d t| ≤ C) (hA : ∀ t, χ t ≠ 0 → A t = A₀) :
    ∃ g ∈ pathRightHandSides i A B,
      ∀ t, g t = χ t • (f t + (B t - B₀) (x t)) + d t • x t := by
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt
  set one : ℝ →ᵇ (H →L[ℝ] H) :=
    BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H)
  refine ⟨mulOp (scalePath χ hχc (fun t => (hC t).1) one)
      (f + mulOp (B - BoundedContinuousFunction.const ℝ B₀) x) +
    mulOp (scalePath d hd (fun t => (hC t).2) one) x,
    mem_pathRightHandSides.2 ⟨mulOp (scalePath χ hχc (fun t => (hC t).1) one) x, ?_⟩,
    fun t => by simp [one]⟩
  have h : IsWeakPath i (fun _ => A₀) (fun _ => B₀) f x := hx
  have h' := ((h.change ⇑B).timeSmul hχ).congr_operator (A := A) fun t =>
    (eq_or_ne (χ t) 0).imp (fun h0 => by simp [h0]) (hA t)
  convert h' using 1 <;> funext t <;> simp [one]

variable {a : ℝ} {Ap Am : S →ₗ[ℝ] H} {B : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bm : H →L[ℝ] H}

/-- **Decaying right hand sides suffice**: every class is met by a path that tends to zero. -/
theorem exists_pathRightHandSide_sub_tendsto_zero
    (hp : ∀ f : ℝ →ᵇ H, ∃ x : ℝ →ᵇ H, IsWeak i Ap (fun _ => Bp) f x)
    (hm : ∀ f : ℝ →ᵇ H, ∃ x : ℝ →ᵇ H, IsWeak i Am (fun _ => Bm) f x)
    (hAp : ∀ t, a ≤ t → A t = Ap) (hAm : ∀ t, t ≤ -a → A t = Am)
    (hBp : Tendsto B atTop (𝓝 Bp)) (hBm : Tendsto B atBot (𝓝 Bm)) (f : ℝ →ᵇ H) :
    ∃ g ∈ pathRightHandSides i A B, Tendsto (⇑(f - g)) atTop (𝓝 0) ∧
      Tendsto (⇑(f - g)) atBot (𝓝 0) := by
  obtain ⟨Cd, hCd, hstep⟩ := exists_step
  obtain ⟨χ, d, hχ, hd, hχ01, hχ0, hχ1, hdC, hd0⟩ := hstep |a|
  have hC : ∀ t, |χ t| ≤ Cd + 1 ∧ |d t| ≤ Cd + 1 := fun t =>
    ⟨abs_le.2 ⟨by linarith [(hχ01 t).1], by linarith [(hχ01 t).2]⟩, by linarith [hdC t]⟩
  obtain ⟨xp, hxp⟩ := hp f
  obtain ⟨xm, hxm⟩ := hm f
  obtain ⟨g₁, hg₁, h₁⟩ := exists_cutRightHandSide (A := A) hxp B hχ hd hC
    (fun t ht => hAp t (not_lt.1 fun hlt => ht (hχ0 t (hlt.le.trans (le_abs_self a)))))
  obtain ⟨g₂, hg₂, h₂⟩ := exists_cutRightHandSide (A := A) hxm B (χ := fun t => χ (-t))
    (d := fun t => -d (-t))
    (fun t => by simpa [Function.comp_def] using (hχ (-t)).comp t (hasDerivAt_neg t))
    (hd.comp continuous_neg).neg (C := Cd + 1)
    (fun t => ⟨(hC (-t)).1, by rw [abs_neg]; exact (hC (-t)).2⟩)
    (fun t ht => hAm t (not_lt.1 fun hlt => ht (hχ0 (-t) (by linarith [le_abs_self a]))))
  have hsmall : ∀ (l : Filter ℝ) (B₀ : H →L[ℝ] H) (x : ℝ →ᵇ H),
      Tendsto B l (𝓝 B₀) → (∀ᶠ t in l, (f - (g₁ + g₂)) t = -((B t - B₀) (x t))) →
      Tendsto (⇑(f - (g₁ + g₂))) l (𝓝 0) := fun l B₀ x hB he => by
    refine Tendsto.congr' (he.mono fun t ht => ht.symm) ?_
    refine squeeze_zero_norm (fun t => ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hB).mul_const ‖x‖)
    rw [norm_neg]
    exact ((B t - B₀).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm t) (norm_nonneg _))
  refine ⟨g₁ + g₂, add_mem hg₁ hg₂, hsmall atTop Bp xp hBp ?_, hsmall atBot Bm xm hBm ?_⟩
  · filter_upwards [eventually_gt_atTop (|a| + 1)] with t ht
    simp [h₁, h₂, hχ1 t ht.le, hd0 t (.inr ht), hχ0 (-t) (by linarith [abs_nonneg a]),
      hd0 (-t) (.inl (by linarith [abs_nonneg a]))]
  · filter_upwards [eventually_lt_atBot (-(|a| + 1))] with t ht
    simp [h₁, h₂, hχ1 (-t) (by linarith), hd0 (-t) (.inr (by linarith)),
      hχ0 t (by linarith [abs_nonneg a]), hd0 t (.inl (by linarith [abs_nonneg a]))]

variable {Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} (hp : IsEndOperator i Ap Bp Gp)
  (hm : IsEndOperator i Am Bm Gm) (hAp : ∀ t, a ≤ t → A t = Ap) (hAm : ∀ t, t ≤ -a → A t = Am)
  (hBp : Tendsto B atTop (𝓝 Bp)) (hBm : Tendsto B atBot (𝓝 Bm))

include hp hm hAp hAm hBp hBm in
/-- **Every class of right hand sides is reached** by a space which has every product of a bump
function of the time with a vector of a dense set, if the right hand sides are closed of finite
codimension. -/
theorem sup_pathRightHandSides_eq_top
    [FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i A B)]
    (hcl : IsClosed (pathRightHandSides i A B : Set (ℝ →ᵇ H))) {D : Set H} (hD : Dense D)
    (T : Submodule ℝ (ℝ →ᵇ H))
    (hT : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ v ∈ D,
      ∃ w ∈ T, ∀ t, w t = χ t • v) :
    T ⊔ pathRightHandSides i A B = ⊤ := by
  have hcl' : IsClosed
      ((pathRightHandSides i A B ⊔ T : Submodule ℝ (ℝ →ᵇ H)) : Set (ℝ →ᵇ H)) :=
    Submodule.isClosed_mono_of_finiteDimensional_quotient hcl le_sup_left
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨g, hg, htop, hbot⟩ :=
    exists_pathRightHandSide_sub_tendsto_zero (fun f => ⟨Gp f, hp.isWeak f⟩)
      (fun f => ⟨Gm f, hm.isWeak f⟩) hAp hAm hBp hBm f
  rw [sup_comm, ← sub_add_cancel f g]
  refine add_mem ?_ (Submodule.mem_sup_left hg)
  refine hcl'.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨n, χ, v, hχ, hsupp, hv, happ⟩ :=
    exists_bump_approx hD (f - g).continuous htop hbot (half_pos hε)
  choose w hw hwt using fun j => hT (χ j) (hχ j) (hsupp j) (v j) (hv j)
  refine ⟨∑ j, w j, Submodule.mem_sup_right (Submodule.sum_mem _ fun j _ => hw j), ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine (BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun t => ?_
  rw [dist_eq_norm, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
  simpa only [hwt] using happ t


/-- **The index of a map read by the equation.**  An injective linear map `Ψ` into bounded paths
turns `f` into the equation, every bounded solution for a value of `Ψ` is one, and the values of
`Ψ` meet every class of right hand sides. -/
theorem index_eq_pathIndex {U : Type*} [AddCommGroup U] [Module ℝ U] (f : U →ₗ[ℝ] U)
    {Ψ : U →ₗ[ℝ] ℝ →ᵇ H} (hΨ : Function.Injective Ψ)
    (hweak : ∀ u, IsWeakPath i A B (Ψ (f u)) (Ψ u))
    (hsolve : ∀ g (x : ℝ →ᵇ H), IsWeakPath i A B (Ψ g) x → ∃ u, Ψ u = x ∧ f u = g)
    (hsup : LinearMap.range Ψ ⊔ pathRightHandSides i A B = ⊤) :
    f.index = pathIndex i A B := by
  set W := pathSolutions i A B
  set R := pathRightHandSides i A B
  have hker : ∀ u, Ψ u ∈ W ↔ f u = 0 := fun u => by
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · obtain ⟨w, hw, hfw⟩ := hsolve 0 (Ψ u) (by rw [map_zero]; exact hu)
      rwa [hΨ hw] at hfw
    · have := hweak u
      rw [hu, map_zero] at this
      exact this
  let eK : f.ker ≃ₗ[ℝ] W := LinearEquiv.ofBijective
    ((Ψ ∘ₗ f.ker.subtype).codRestrict W fun u => (hker u).2 u.2)
    ⟨fun u v h => Subtype.ext (hΨ (congrArg Subtype.val h)), fun x => by
      obtain ⟨u, hu, hfu⟩ := hsolve 0 x (by rw [map_zero]; exact x.2)
      exact ⟨⟨u, hfu⟩, Subtype.ext hu⟩⟩
  have hq : (R.mkQ ∘ₗ Ψ).ker = LinearMap.range f := Submodule.ext fun u => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, mem_pathRightHandSides]
    exact ⟨fun ⟨x, hx⟩ => (hsolve u x hx).imp fun _ h => h.2,
      fun ⟨w, hw⟩ => ⟨Ψ w, hw ▸ hweak w⟩⟩
  have hs : Function.Surjective (R.mkQ ∘ₗ Ψ) := fun q => by
    obtain ⟨x, rfl⟩ := R.mkQ_surjective q
    obtain ⟨_, ⟨u, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top (x := x))
    exact ⟨u, by simp [(Submodule.Quotient.mk_eq_zero _).2 hr, R]⟩
  let eC : (U ⧸ LinearMap.range f) ≃ₗ[ℝ] (ℝ →ᵇ H) ⧸ R :=
    (Submodule.quotEquivOfEq _ _ hq.symm).trans ((R.mkQ ∘ₗ Ψ).quotKerEquivOfSurjective hs)
  rw [LinearMap.index_eq_finrank_sub, eK.finrank_eq, eC.finrank_eq, pathIndex]

end FarTopology.InstantonClosed.Cylinder

end
