/-
Diffeomorphisms of the sphere can be moved to such that fix the first standard point.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.Isotopy
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.MarkRays
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereGeneration
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Bringing back the first standard point

A diffeomorphism of the sphere that permutes the standard points after the first may carry the first
one anywhere else.  The complement of the other points is connected, so the image can be brought
back by an isotopy that rests near them; a turn about the first point then corrects the direction.
So every mapping cylinder between spheres without the first point is one of a diffeomorphism that
fixes it.

## Main definitions and results

* `RefinedNotions.InvariantStates.CarriesNorth`: a map carries a standard point and its direction.
* `RefinedNotions.InvariantStates.exists_isotopy_first`: the isotopy.
* `RefinedNotions.InvariantStates.exists_markedDiffeo_of_isMappingCylinder`: mapping cylinders.
-/

open BordismB BordismB.MarkedSurface CategoryTheory DGGPR Filter Set
open FarTopology.ConformalBlocks (SurfaceDecoration)
open scoped Manifold ContDiff Topology RealInnerProductSpace

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace RefinedNotions.InvariantStates

/-- Two points of the sphere lie in one chart about a point of the equator. -/
theorem exists_mem_range_equatorChart (p q : (ClosedOrientedManifold.sphere 2).carrier) :
    ∃ α, p ∈ range (equatorChart α) ∧ q ∈ range (equatorChart α) := by
  have hr (α : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier)
      (h : ⟪Surface.equatorPoint α, x.1⟫ ≠ -1) : x ∈ range (equatorChart α) :=
    ⟨_, Subtype.ext (chartVec_equatorCoord (mem_sphere_zero_iff_norm.1 x.2) h)⟩
  have hn (x : (ClosedOrientedManifold.sphere 2).carrier) : x.1 1 ^ 2 + x.1 2 ^ 2 ≤ 1 := by
    have h := EuclideanSpace.real_norm_sq_eq x.1
    rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_three] at h
    nlinarith [sq_nonneg (x.1 0)]
  have hi (α : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
      ⟪Surface.equatorPoint α, x.1⟫ = Real.cos α * x.1 1 + Real.sin α * x.1 2 := by
    rw [← Surface.equatorFrame_zero, Surface.equatorFrame_apply]
    simp
  by_contra! h
  have key (α : ℝ) : Real.cos α * p.1 1 + Real.sin α * p.1 2 = -1 ∨
      Real.cos α * q.1 1 + Real.sin α * q.1 2 = -1 := by
    by_contra! h'
    exact h α (hr α p (by rw [hi]; exact h'.1)) (hr α q (by rw [hi]; exact h'.2))
  have h0 := key 0
  have h1 := key (Real.pi / 2)
  have h2 := key Real.pi
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi,
    Real.sin_pi, one_mul, zero_mul, add_zero, zero_add, neg_mul] at h0 h1 h2
  have hp := hn p
  have hq := hn q
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> nlinarith

/-- **A point of the sphere can be moved to another one**, with finitely many other points and all
that is near them at rest. -/
theorem exists_moving {s : Set (ClosedOrientedManifold.sphere 2).carrier} (hs : s.Finite)
    {p q : (ClosedOrientedManifold.sphere 2).carrier} (hp : p ∉ s) (hq : q ∉ s) :
    ∃ Φ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (ClosedOrientedManifold.sphere 2).carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun x : ℝ × (ClosedOrientedManifold.sphere 2).carrier => Φ x.1 x.2) ∧
        Φ 0 = Diffeomorph.refl (𝓡 2) _ ∞ ∧ (∀ t, ∀ x ∈ s, ∀ᶠ y in 𝓝 x, Φ t y = y) ∧
        Φ 1 p = q := by
  obtain ⟨α, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := exists_mem_range_equatorChart p q
  have hf : (equatorChart α ⁻¹' s).Finite := hs.preimage (injective_equatorChart α).injOn
  obtain ⟨Θ, hΘ, hab⟩ := Manifold.exists_isSupportedFamily_apply_eq hf.isClosed.isOpen_compl
    (hf.countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isPreconnected hp hq
  obtain ⟨Φ, hΦ, -, hΦ0, hΦe, hΦid⟩ := exists_chartFamily α hΘ
  exact ⟨Φ, hΦ, hΦ0, fun t x hx => hΦid t x fun ⟨z, hz, hzx⟩ => hz (hzx ▸ hx : _ ∈ s),
    (hΦe 1 a).trans (congrArg _ hab)⟩

/-- **The sphere can be turned about a standard point**, with finitely many other points and all
that is near them at rest, so that a given tangent vector points north at the end. -/
theorem exists_turning {s : Set (ClosedOrientedManifold.sphere 2).carrier} (hs : s.Finite) {n : ℕ}
    {j : Fin n} (hj : standardPoint n j ∉ s) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    ∃ Φ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (ClosedOrientedManifold.sphere 2).carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun x : ℝ × (ClosedOrientedManifold.sphere 2).carrier => Φ x.1 x.2) ∧
        Φ 0 = Diffeomorph.refl (𝓡 2) _ ∞ ∧ (∀ t, ∀ x ∈ s, ∀ᶠ y in 𝓝 x, Φ t y = y) ∧
        Φ 1 (standardPoint n j) = standardPoint n j ∧
        ∃ c : ℝ, 0 < c ∧ (mfderiv (𝓡 2) (𝓡 2) (Φ 1) (standardPoint n j) w :
          EuclideanSpace ℝ (Fin 2)) = c • (standardVector n j : EuclideanSpace ℝ (Fin 2)) := by
  set α := standardAngle n j
  have hx : equatorChart α ((0 : ℝ) : ℂ) = standardPoint n j := equatorChart_standardAngle_zero j
  have hx' : equatorChart α 0 = standardPoint n j := by simpa using hx
  have hf : (equatorChart α ⁻¹' s).Finite := hs.preimage (injective_equatorChart α).injOn
  let B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (equatorChart α) 0
  obtain ⟨u, hu⟩ : ∃ u, B u = w := (bijective_mfderiv_equatorChart α 0).2 w
  have hu0 : u ≠ 0 := fun h => hw (by rw [← hu, h, map_zero])
  set φ := Real.pi / 2 - u.arg
  have hrot : Complex.exp (φ * Complex.I) * u = ‖u‖ • Complex.I := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
    rw [mul_left_comm, ← Complex.exp_add, Complex.real_smul]
    congr 1
    rw [← add_mul, ← Complex.ofReal_add, show φ + u.arg = Real.pi / 2 by simp [φ],
      Complex.exp_mul_I]
    simp
  set f : ℝ → ℂ → ℂ := fun t y => Complex.exp ((t * φ : ℝ) * Complex.I) * y with hfdef
  have hfs : ContDiff ℝ ∞ (Function.uncurry f) :=
    ((Complex.contDiff_exp (𝕜 := ℝ)).comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_fst.mul contDiff_const)).mul contDiff_const)).mul contDiff_snd
  have hfd (t : ℝ) (y : ℂ) : HasFDerivAt (f t)
      (Complex.exp ((t * φ : ℝ) * Complex.I) • ContinuousLinearMap.id ℝ ℂ) y :=
    (hasFDerivAt_id y).const_mul _
  obtain ⟨Θ, τ, hΘ, -, -, -, -, -, hτ1, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending_fixing (K := {0}) (W := univ)
      (O := (equatorChart α ⁻¹' s)ᶜ) (V := ∅) isCompact_singleton isOpen_univ (subset_univ _)
      hfs.contDiffOn (fun y _ => by simp [hfdef]) hf.isClosed.isOpen_compl isOpen_empty
      (fun _ y hy => (hy.1 : False).elim) (fun _ _ => injOn_singleton _ _)
      (fun t _ y _ => by
        rw [(hfd t y).fderiv]
        exact ⟨fun a b h => mul_left_cancel₀ (Complex.exp_ne_zero _) h,
          fun a => ⟨(Complex.exp ((t * φ : ℝ) * Complex.I))⁻¹ * a,
            mul_inv_cancel_left₀ (Complex.exp_ne_zero _) a⟩⟩)
      (fun t _ y hy => .inl (by
        obtain rfl : y = 0 := hy
        simpa [hfdef, hx'] using hj))
      (A₀ := ∅) isClosed_empty (fun _ _ _ hy => (hy.1 : False).elim) (fun _ _ _ _ h => h.elim)
  rw [nhdsSet_singleton] at hag
  obtain ⟨Φ, hΦ, -, hΦ0, hΦe, hΦid⟩ := exists_chartFamily α hΘ
  have hev : (fun z => Φ 1 (equatorChart α z)) =ᶠ[𝓝 (0 : ℂ)] equatorChart α ∘ f 1 := by
    filter_upwards [hag] with z hz
    rw [hΦe, hz, hτ1]
    rfl
  obtain ⟨a, ha, hna⟩ := exists_mfderiv_equatorChart_I j α 0 hx
  refine ⟨Φ, hΦ, hΦ0, fun t x hx => hΦid t x fun ⟨z, hz, hzx⟩ => hz (hzx ▸ hx : _ ∈ s), ?_,
    ‖u‖ * a, mul_pos (norm_pos_iff.2 hu0) ha, ?_⟩
  · have h0 : f 1 0 = 0 := mul_zero _
    have h1 : Φ 1 (equatorChart α 0) = equatorChart α 0 :=
      hev.eq_of_nhds.trans (congrArg (equatorChart α) h0)
    rwa [hx'] at h1
  · have e1 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z => Φ 1 (equatorChart α z)) 0 u :
        EuclideanSpace ℝ (Fin 2)) = mfderiv (𝓡 2) (𝓡 2) (Φ 1) (standardPoint n j) w := by
      refine (mfderiv_comp_apply (0 : ℂ) ((Φ 1).contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_equatorChart α).mdifferentiableAt (by simp)) u).trans ?_
      exact congrArg₂ (fun p v => (mfderiv (𝓡 2) (𝓡 2) (Φ 1) p :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) v) hx' hu
    rw [← e1, hev.mfderiv_eq]
    refine (mfderiv_equatorChart_comp_apply α (hfd 1 0) (mul_zero _) u).trans ?_
    have e2 : (Complex.exp (((1 : ℝ) * φ : ℝ) * Complex.I) • ContinuousLinearMap.id ℝ ℂ) u =
        ‖u‖ • Complex.I := by
      rw [one_mul]
      exact hrot
    rw [e2]
    refine (B.map_smul ‖u‖ Complex.I).trans ?_
    rw [Complex.ofReal_zero] at hna
    exact (congrArg (‖u‖ • ·) hna).trans (smul_smul (α := EuclideanSpace ℝ (Fin 2)) ‖u‖ a _)

/-- The map of the sphere carries the `j`-th standard point to the `l`-th one and the direction
north at the first to that at the second. -/
def CarriesNorth {n : ℕ} (f : (ClosedOrientedManifold.sphere 2).carrier →
    (ClosedOrientedManifold.sphere 2).carrier) (j l : Fin n) : Prop :=
  f (standardPoint n j) = standardPoint n l ∧
    ∃ c : ℝ, 0 < c ∧ (mfderiv (𝓡 2) (𝓡 2) f (standardPoint n j) (standardVector n j) :
      EuclideanSpace ℝ (Fin 2)) = c • (standardVector n l : EuclideanSpace ℝ (Fin 2))

/-- Maps that agree near a standard point carry it alike. -/
theorem CarriesNorth.congr {n : ℕ} {f g : (ClosedOrientedManifold.sphere 2).carrier →
    (ClosedOrientedManifold.sphere 2).carrier} {j l : Fin n} (h : CarriesNorth f j l)
    (hg : g =ᶠ[𝓝 (standardPoint n j)] f) : CarriesNorth g j l :=
  ⟨hg.eq_of_nhds.trans h.1, by rw [hg.mfderiv_eq]; exact h.2⟩

/-- A diffeomorphism of the sphere that keeps orientation and carries standard points and their
directions north to such is one of the standard marked sphere. -/
theorem isMarkedDiffeo_of_carriesNorth {n : ℕ}
    (f : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier)
    (ho : (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) f)
    {σ : Fin n → Fin n} (hσ : Function.Injective σ) (h : ∀ j, CarriesNorth f j (σ j)) :
    Morphism.IsMarkedDiffeo (standardSphere n) (standardSphere n) f := by
  refine ⟨ho, ?_, fun p hp' => ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hy
      exact Finset.mem_map.2 ⟨σ j, Finset.mem_univ _, (h j).1.symm⟩
    · intro hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hσ j
      exact ⟨standardPoint n i, Finset.mem_map.2 ⟨_, Finset.mem_univ _, rfl⟩, (h i).1⟩
  · obtain ⟨j, rfl⟩ := (standardNumbering n).surjective p
    have hray := @standardSphere_ray_numbering n
    obtain ⟨hp, c, hc, key⟩ := h j
    refine (Morphism.ray_congr (standardSphere n) hp hp'
      (standardNumbering n (σ j)).2).trans ((hray (σ j)).trans ?_)
    refine Eq.trans ?_ (congrArg (Module.Ray.map _) (hray j).symm)
    refine Eq.trans ?_ (Module.Ray.map_apply _ _ _).symm
    refine ((ray_eq_iff _ _).2 ?_).symm
    refine (congrArg (fun w : EuclideanSpace ℝ (Fin 2) =>
      SameRay ℝ w (standardVector n (σ j))) key).mpr ?_
    exact SameRay.sameRay_pos_smul_left _ hc

/-- A diffeomorphism that carries one standard point to another can be followed by a turn, with
finitely many other points and all that is near them at rest, so that directions north agree. -/
theorem exists_turning_carriesNorth {s : Set (ClosedOrientedManifold.sphere 2).carrier}
    (hs : s.Finite) {n : ℕ} {j : Fin n} (hj : standardPoint n j ∉ s)
    (ψ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier) (hψ : ψ (standardPoint n j) = standardPoint n j) :
    ∃ Φ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (ClosedOrientedManifold.sphere 2).carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun x : ℝ × (ClosedOrientedManifold.sphere 2).carrier => Φ x.1 x.2) ∧
        Φ 0 = Diffeomorph.refl (𝓡 2) _ ∞ ∧ (∀ t, ∀ x ∈ s, ∀ᶠ y in 𝓝 x, Φ t y = y) ∧
        CarriesNorth (fun x => Φ 1 (ψ x)) j j := by
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) ψ (standardPoint n j)
  have hT : Function.Injective T := by
    let E := ψ.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero (standardPoint n j)
    exact fun u v h => E.injective h
  have hw : T (standardVector n j) ≠ 0 := fun h =>
    standardVector_ne_zero _ _ (hT (h.trans T.map_zero.symm))
  obtain ⟨Φ, hΦ, hΦ0, hΦs, hΦ1, c, hc, hcv⟩ := exists_turning hs hj hw
  refine ⟨Φ, hΦ, hΦ0, hΦs, (congrArg (Φ 1) hψ).trans hΦ1, c, hc, Eq.trans ?_ hcv⟩
  refine (mfderiv_comp_apply (standardPoint n j) ((Φ 1).contMDiff.mdifferentiableAt (by simp))
    (ψ.contMDiff.mdifferentiableAt (by simp)) (standardVector n j)).trans ?_
  exact congrArg (fun p => (mfderiv (𝓡 2) (𝓡 2) (Φ 1) p :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (T (standardVector n j))) hψ

/-- **Every diffeomorphism of the sphere that carries the standard points after the first and their
directions north to such can be moved to one that fixes the first point with its direction**, with
all that is near the other points at rest. -/
theorem exists_isotopy_first {m : ℕ}
    (φ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier)
    (ho : (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) φ)
    {π : Fin m → Fin m} (h : ∀ k : Fin m, CarriesNorth φ k.succ (π k).succ) :
    ∃ H : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (ClosedOrientedManifold.sphere 2).carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun x : ℝ × (ClosedOrientedManifold.sphere 2).carrier => H x.1 x.2) ∧
        (∀ x, H 0 x = x) ∧
        (∀ t (k : Fin m), ∀ᶠ y in 𝓝 (standardPoint (m + 1) k.succ), H t y = y) ∧
        H 1 (φ (standardPoint (m + 1) 0)) = standardPoint (m + 1) 0 ∧
        Morphism.IsMarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))
          (φ.trans (H 1)) := by
  have hπ : Function.Injective π := fun k l e => Fin.succ_injective _
    (standardPoint_injective _ (φ.injective ((h k).1.trans (by rw [e]; exact (h l).1.symm))))
  set s : Set (ClosedOrientedManifold.sphere 2).carrier :=
    range fun k : Fin m => standardPoint (m + 1) k.succ
  have hs : s.Finite := finite_range _
  have h0 : standardPoint (m + 1) 0 ∉ s := fun ⟨k, hk⟩ =>
    Fin.succ_ne_zero k (standardPoint_injective _ hk)
  have h1 : φ (standardPoint (m + 1) 0) ∉ s := fun ⟨k, hk⟩ => by
    obtain ⟨l, rfl⟩ := Finite.surjective_of_injective hπ k
    exact Fin.succ_ne_zero l (standardPoint_injective _ (φ.injective ((h l).1.trans hk)))
  obtain ⟨Φ, hΦ, hΦ0, hΦs, hΦ1⟩ := exists_moving hs h1 h0
  obtain ⟨Ψ, hΨ, hΨ0, hΨs, hΨ1⟩ := exists_turning_carriesNorth hs h0 (φ.trans (Φ 1)) hΦ1
  set H : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier := fun t => (Φ t).trans (Ψ t)
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun x : ℝ × (ClosedOrientedManifold.sphere 2).carrier => H x.1 x.2) :=
    hΨ.comp (contMDiff_fst.prodMk hΦ)
  have hH0 : H 0 = Diffeomorph.refl (𝓡 2) _ ∞ := Diffeomorph.ext fun x => by
    show Ψ 0 (Φ 0 x) = x
    rw [hΦ0, hΨ0]
    rfl
  have hHs (t : ℝ) (k : Fin m) : ∀ᶠ y in 𝓝 (standardPoint (m + 1) k.succ), H t y = y := by
    filter_upwards [hΦs t _ (mem_range_self k), hΨs t _ (mem_range_self k)] with y h₁ h₂
    exact (congrArg (Ψ t) h₁).trans h₂
  refine ⟨H, hH, fun x => by rw [hH0]; rfl, hHs, hΨ1.1,
    isMarkedDiffeo_of_carriesNorth (σ := Fin.cases 0 fun k => (π k).succ) _
      (ho.diffeomorph_trans ((Manifold.sphereOrientation 2).preserves_of_diffeomorph_family H hH
        hH0 1)) ?_ fun j => ?_⟩
  · intro i j h
    induction i using Fin.cases <;> induction j using Fin.cases
    · rfl
    · exact (Fin.succ_ne_zero _ h.symm).elim
    · exact (Fin.succ_ne_zero _ h).elim
    · exact congrArg Fin.succ (hπ (Fin.succ_injective _ h))
  · induction j using Fin.cases with
    | zero => exact hΨ1
    | succ k => exact (h k).congr ((φ.continuous.tendsto' _ _ (h k).1).eventually (hHs 1 (π k)))

/-- The framing vector of a decoration at a standard point shows north. -/
theorem exists_decoration_eq_smul {n : ℕ} (δ : SurfaceDecoration (standardSphere n)) (j : Fin n) :
    ∃ c : ℝ, 0 < c ∧ ((δ (standardNumbering n j)).1 : EuclideanSpace ℝ (Fin 2)) =
      c • (standardVector n j : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨hv, hr⟩ := (δ (standardNumbering n j)).2
  have h := (ray_eq_iff _ _).1 (hr.trans (standardSphere_ray_numbering j))
  exact SameRay.exists_pos_right h hv (standardVector_ne_zero n j)

/-- **Mapping cylinders between spheres without the first standard point** are those of
diffeomorphisms that fix this point with its direction north. -/
theorem exists_markedDiffeo_of_isMappingCylinder {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    [RightRigidCategory C] {m : ℕ} {δ δ' : SurfaceDecoration (standardSphere (m + 1))}
    {a b : (standardSphere (m + 1)).points → C}
    {φ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier}
    {M : DecoratedCobordism (δ.decorate a {standardNumbering (m + 1) 0}ᶜ)
      (δ'.decorate b {standardNumbering (m + 1) 0}ᶜ)} (hM : M.IsMappingCylinder φ) :
    ∃ f : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)),
      f.1 (standardPoint (m + 1) 0) = standardPoint (m + 1) 0 ∧
      (∀ k : Fin m, f.1 (standardPoint (m + 1) k.succ) = φ (standardPoint (m + 1) k.succ)) ∧
      M.IsMappingCylinder f.1 := by
  have hmark (k : Fin m) : ∃ l : Fin m, CarriesNorth φ k.succ l.succ := by
    obtain ⟨_, ⟨y, hy, rfl⟩, hpt, -, -, c, hc, hv⟩ :=
      (DefectTQFT.MappingCylinder.sameRays_of_isMappingCylinder hM).1 _
        (mem_image_of_mem _ (mem_image_of_mem (δ.mark a)
          (show standardNumbering (m + 1) k.succ ∈ ({standardNumbering (m + 1) 0}ᶜ : Set _) from
            fun h => Fin.succ_ne_zero k ((standardNumbering (m + 1)).injective h))))
    obtain ⟨l, rfl⟩ := (standardNumbering (m + 1)).surjective y
    induction l using Fin.cases with
    | zero => exact (hy rfl).elim
    | succ l =>
      obtain ⟨r, hr, e⟩ := exists_decoration_eq_smul δ k.succ
      obtain ⟨r', hr', e'⟩ := exists_decoration_eq_smul δ' l.succ
      let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv (𝓡 2) (𝓡 2) φ (standardPoint (m + 1) k.succ)
      let u : EuclideanSpace ℝ (Fin 2) := standardVector (m + 1) k.succ
      let w : EuclideanSpace ℝ (Fin 2) := standardVector (m + 1) l.succ
      have h : r' • w = (c * r) • T u := by
        rw [mul_smul, ← T.map_smul]
        exact e'.symm.trans (hv.trans (congrArg (fun x => c • T x) e))
      have h' : T u = ((c * r)⁻¹ * r') • w := by
        rw [mul_smul, h, inv_smul_smul₀ (mul_pos hc hr).ne']
      exact ⟨l, hpt.symm, _, mul_pos (inv_pos.2 (mul_pos hc hr)) hr', h'⟩
  choose π hπ using hmark
  obtain ⟨ψ, hψ, -⟩ := id hM
  obtain ⟨H, hH, hH0, hHs, hH1, hm⟩ := exists_isotopy_first φ hψ.preserves hπ
  have hrest (t : ℝ) : ∀ y ∈ ({standardNumbering (m + 1) 0}ᶜ : Set _),
      ∀ᶠ x in 𝓝 (y : (ClosedOrientedManifold.sphere 2).carrier), H t x = x := fun y hy => by
    obtain ⟨l, rfl⟩ := (standardNumbering (m + 1)).surjective y
    induction l using Fin.cases with
    | zero => exact (hy rfl).elim
    | succ l => exact hHs t l
  refine ⟨⟨φ.trans (H 1), hm⟩, hH1, fun k => (congrArg (H 1) (hπ k).1).trans
    ((hHs 1 (π k)).self_of_nhds.trans (hπ k).1.symm),
    DefectTQFT.MappingCylinder.trans_isotopy hM H hH hH0 ?_ ?_⟩
  · rintro t _ ⟨y, hy, rfl⟩
    exact (hrest t y hy).self_of_nhds
  · rintro t _ ⟨y, hy, rfl⟩
    refine ⟨1, one_pos, ?_⟩
    have h : H t =ᶠ[𝓝 y.1] id := hrest t y hy
    refine Eq.trans ?_ (one_smul ℝ _).symm
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (δ' y).1)
      (h.mfderiv_eq.trans mfderiv_id))

end RefinedNotions.InvariantStates
