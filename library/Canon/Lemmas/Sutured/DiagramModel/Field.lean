/-
A vertical field on the product of a surface and the line with handles.
-/
import Canon.Lemmas.Manifold.LocalPush
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Sutured.DiagramModel.Level
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The vertical field

On the product of a surface and the line with handles there is a vector field that is vertical off
the handles and linear near their middles, and along which the level increases.

## Main definitions

* `Sutured.DiagramModel.saddleField ε`: the linear field of a handle.
* `Sutured.DiagramModel.IsVertical a ε j k s V`: the properties of the field.

## Main results

* `Sutured.DiagramModel.IsSignedTubes.exists_isVertical`: the field.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel

/-- The linear field of a handle. -/
def saddleField (ε : ℝ) (p : ℂ × ℝ) : ℂ × ℝ := ε • (-p.1, p.2)

/-- The integral curve of the linear field through a point. -/
def saddleCurve (ε : ℝ) (p : ℂ × ℝ) (t : ℝ) : ℂ × ℝ :=
  (Real.exp (-(ε * t)) * p.1, Real.exp (ε * t) * p.2)

theorem saddleCurve_zero (ε : ℝ) (p : ℂ × ℝ) : saddleCurve ε p 0 = p := by simp [saddleCurve]

theorem hasMFDerivAt_saddleCurve (ε : ℝ) (p : ℂ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) lineModel (saddleCurve ε p) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (saddleField ε p)) := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(ε * t))) (-ε) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul ε).neg).exp
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (ε * t)) ε 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ε).exp
  refine ((h1.ofReal_comp.mul_const p.1).hasFDerivAt.hasMFDerivAt.prodMk
    (h2.mul_const p.2).hasFDerivAt.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext_ring (Prod.ext ?_ rfl))
  change (1 : ℝ) • (((-ε : ℝ) : ℂ) * p.1) = (1 : ℝ) • (ε • -p.1)
  simp

variable {S : Type} {ι : Type} {a : ι → Circle × ℝ → S} {ε : ι → ℝ}

open PlanarDomain (dir) in
/-- Along the linear field the point of the surface does not change. -/
theorem handleMap_saddleCurve_fst (i : ι) {p : ℂ × ℝ} (hp : p ∉ axis) (t : ℝ) :
    (handleMap a ε i (saddleCurve (ε i) p t)).1 = (handleMap a ε i p).1 := by
  have hp' : p.1 ≠ 0 := hp
  have h1 : dir ((Real.exp (-(ε i * t)) : ℂ) * p.1) = dir p.1 := by
    conv_lhs => rw [← PlanarDomain.norm_mul_dir hp', ← mul_assoc, ← Complex.ofReal_mul]
    exact PlanarDomain.dir_mul_coe (mul_pos (Real.exp_pos _) (norm_pos_iff.2 hp')) _
  have h2 : ‖(Real.exp (-(ε i * t)) : ℂ) * p.1‖ * (Real.exp (ε i * t) * p.2) = ‖p.1‖ * p.2 := by
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg]
    field_simp
  change a i (dir _, _) = a i (dir _, _)
  rw [← h2, ← h1]
  rfl

variable [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The linear field is vertical off the axis. -/
theorem IsSignedTubes.mfderiv_handleMap_saddleField (h : IsSignedTubes a ε) (i : ι) {p : ℂ × ℝ}
    (hp : p ∉ axis) :
    ∃ c : ℝ, (mfderiv lineModel lineModel (handleMap a ε i) p (saddleField (ε i) p) : ℂ × ℝ) =
      c • ((0, 1) : ℂ × ℝ) := by
  have hd : MDifferentiableAt lineModel lineModel (handleMap a ε i) p :=
    (h.isLocalDiffeomorphAt_handleMap i hp).contMDiffAt.mdifferentiableAt (by simp)
  obtain ⟨v, hv⟩ : ∃ v : ℂ × ℝ,
      v = mfderiv lineModel lineModel (handleMap a ε i) p (saddleField (ε i) p) := ⟨_, rfl⟩
  have hd' : HasMFDerivAt lineModel lineModel (handleMap a ε i) (saddleCurve (ε i) p 0)
      (mfderiv lineModel lineModel (handleMap a ε i) p) := by
    rw [saddleCurve_zero]
    exact hd.hasMFDerivAt
  have h1 := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ))
    (handleMap a ε i (saddleCurve (ε i) p 0))).comp 0
      (hd'.comp 0 (hasMFDerivAt_saddleCurve (ε i) p))
  have h2 : (Prod.fst ∘ handleMap a ε i ∘ saddleCurve (ε i) p) = fun _ => (handleMap a ε i p).1 :=
    funext fun t => handleMap_saddleCurve_fst i hp t
  rw [h2] at h1
  have h3 := h1.mfderiv
  rw [mfderiv_const] at h3
  have h4 : (0 : ℂ) = (mfderiv lineModel lineModel (handleMap a ε i) p
      ((1 : ℝ) • saddleField (ε i) p) : ℂ × ℝ).1 := DFunLike.congr_fun h3 (1 : ℝ)
  rw [one_smul, ← hv] at h4
  refine ⟨v.2, hv.symm.trans (Prod.ext ?_ ?_)⟩ <;> simp [← h4]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {j : S × ℝ → N} {k : ι → ℂ × ℝ → N} {s : N → ℝ}

/-- The rate of the level along the linear field of a handle. -/
theorem mfderiv_level_saddleField {i : ι} (hε : ε i * ε i = 1) {p : ℂ × ℝ}
    (hk : MDifferentiableAt lineModel (𝓡 3) (k i) p)
    (hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) s (k i p))
    (hsk : ∀ q, s (k i q) = ε i * Real.exp (q.2 ^ 2 - ‖q.1‖ ^ 2)) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s (k i p)
      (mfderiv lineModel (𝓡 3) (k i) p (saddleField (ε i) p))) =
        2 * (p.2 ^ 2 + ‖p.1‖ ^ 2) * Real.exp (p.2 ^ 2 - ‖p.1‖ ^ 2) := by
  have h1 : HasMFDerivAt lineModel (𝓡 3) (k i) (saddleCurve (ε i) p 0)
      (mfderiv lineModel (𝓡 3) (k i) p) := by
    rw [saddleCurve_zero]
    exact hk.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (k i ∘ saddleCurve (ε i) p) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv lineModel (𝓡 3) (k i) p (saddleField (ε i) p))) :=
    (h1.comp 0 (hasMFDerivAt_saddleCurve (ε i) p)).congr_mfderiv
      (ContinuousLinearMap.ext_ring (map_smul (mfderiv lineModel (𝓡 3) (k i) p) (1 : ℝ) _))
  have h2' : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) s ((k i ∘ saddleCurve (ε i) p) 0)
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s (k i p)) := by
    rw [comp_apply, saddleCurve_zero]
    exact hs.hasMFDerivAt
  have h3 : HasDerivAt (fun t => s ((k i ∘ saddleCurve (ε i) p) t))
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s (k i p)
        ((1 : ℝ) • mfderiv lineModel (𝓡 3) (k i) p (saddleField (ε i) p))) 0 :=
    HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℝ) (hasMFDerivAt_iff_hasFDerivAt.1 (h2'.comp 0 h2))
  have h4 : (fun t => s ((k i ∘ saddleCurve (ε i) p) t)) = fun t => ε i *
      Real.exp ((Real.exp (ε i * t) * p.2) ^ 2 - (Real.exp (-(ε i * t)) * ‖p.1‖) ^ 2) :=
    funext fun t => by
      rw [comp_apply, hsk, saddleCurve, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have h5 : HasDerivAt (fun t : ℝ => Real.exp (-(ε i * t))) (-ε i) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (ε i)).neg).exp
  have h6 : HasDerivAt (fun t : ℝ => Real.exp (ε i * t)) (ε i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (ε i)).exp
  have h7 := ((((h6.mul_const p.2).pow 2).sub ((h5.mul_const ‖p.1‖).pow 2)).exp).const_mul (ε i)
  rw [h4, one_smul] at h3
  refine (h3.unique h7).trans ?_
  simp
  linear_combination (2 * (p.2 ^ 2 + ‖p.1‖ ^ 2) * Real.exp (p.2 ^ 2 - ‖p.1‖ ^ 2)) * hε

/-- The field `V` is vertical off the axes of the handles, linear near their middles and increases
the level `s` off the middles. -/
structure IsVertical [IsManifold (𝓡 3) ∞ N] (a : ι → Circle × ℝ → S) (ε : ι → ℝ) (j : S × ℝ → N)
    (k : ι → ℂ × ℝ → N) (s : N → ℝ) (V : N → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The field is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m => (⟨m, V m⟩ : TangentBundle (𝓡 3) N)
  /-- The field is vertical. -/
  vertical : ∀ x ∉ slits a ε, ∃ c : ℝ,
    V (j x) = mfderiv lineModel (𝓡 3) j x (c • ((0, 1) : ℂ × ℝ))
  /-- The level increases along the field. -/
  increases : ∀ m, (∀ i, k i 0 ≠ m) → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s m (V m))
  /-- Near the middles of the handles the field is linear. -/
  linear : ∀ i, ∀ p ∈ Metric.closedBall (0 : ℂ × ℝ) 1,
    V (k i p) = mfderiv lineModel (𝓡 3) (k i) p (saddleField (ε i) p)

/-- A product of fields is smooth. -/
private theorem contMDiff_prodField {A B : Type} [TopologicalSpace A] [ChartedSpace ℂ A]
    [IsManifold 𝓘(ℝ, ℂ) ∞ A] [TopologicalSpace B] [ChartedSpace ℝ B] [IsManifold 𝓘(ℝ, ℝ) ∞ B]
    {u : A → ℂ} {v : B → ℝ}
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ fun p => (⟨p, u p⟩ : TangentBundle 𝓘(ℝ, ℂ) A))
    (hv : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ fun t => (⟨t, v t⟩ : TangentBundle 𝓘(ℝ, ℝ) B)) :
    ContMDiff lineModel lineModel.tangent ∞
      fun p : A × B => (⟨p, ((u p.1, v p.2) : ℂ × ℝ)⟩ : TangentBundle lineModel (A × B)) :=
  contMDiff_equivTangentBundleProd_symm.comp
    ((hu.comp contMDiff_fst).prodMk (hv.comp contMDiff_snd))

/-- **The vertical field.** -/
theorem IsSignedTubes.exists_isVertical [Finite ι] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space N]
    [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] (h : IsSignedTubes a ε) (P : IsModelSpace a ε j k)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hsj : ∀ x ∉ slits a ε, s (j x) = x.2)
    (hsk : ∀ i p, s (k i p) = ε i * Real.exp (p.2 ^ 2 - ‖p.1‖ ^ 2)) :
    ∃ V : N → EuclideanSpace ℝ (Fin 3), IsVertical a ε j k s V := by
  obtain ⟨Lj, hLj⟩ : ∃ L : S × ℝ → ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ x, L x = mfderiv lineModel (𝓡 3) j x := ⟨fun x => mfderiv lineModel (𝓡 3) j x, fun _ => rfl⟩
  obtain ⟨Lk, hLk⟩ : ∃ L : ι → ℂ × ℝ → ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ i p, L i p = mfderiv lineModel (𝓡 3) (k i) p :=
    ⟨fun i p => mfderiv lineModel (𝓡 3) (k i) p, fun _ _ => rfl⟩
  obtain ⟨Ls, hLs⟩ : ∃ L : N → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      ∀ m, L m = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s m := ⟨fun m => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s m, fun _ => rfl⟩
  let C : N → Set (EuclideanSpace ℝ (Fin 3)) := fun m => {v |
    (∀ x ∉ slits a ε, j x = m → ∃ c : ℝ, v = Lj x (c • (0, 1))) ∧
    ((∀ i, k i 0 ≠ m) → 0 < Ls m v) ∧
    ∀ i, ∀ p ∈ Metric.closedBall (0 : ℂ × ℝ) 1, k i p = m → v = Lk i p (saddleField (ε i) p)}
  have hC : ∀ m, Convex ℝ (C m) := fun m v hv w hw α β hα hβ hαβ => by
    refine ⟨fun x hx hm => ?_, fun hm => ?_, fun i p hp hm => ?_⟩
    · obtain ⟨c, rfl⟩ := hv.1 x hx hm
      obtain ⟨d, rfl⟩ := hw.1 x hx hm
      exact ⟨α * c + β * d, by simp only [add_smul, mul_smul, map_add, map_smul]⟩
    · rw [map_add, map_smul, map_smul]
      exact convex_Ioi (0 : ℝ) (hv.2.1 hm) (hw.2.1 hm) hα hβ hαβ
    · rw [hv.2.2 i p hp hm, hw.2.2 i p hp hm, ← add_smul, hαβ, one_smul]
  have hloc : ∀ m₀ : N, ∃ U ∈ 𝓝 m₀, ∃ Z : (m : N) → TangentSpace (𝓡 3) m,
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun m => (⟨m, Z m⟩ : TangentBundle (𝓡 3) N)) U ∧
        ∀ m ∈ U, Z m ∈ C m := fun m₀ => by
    by_cases hm₀ : ∃ i p, k i p = m₀
    · obtain ⟨i, p, rfl⟩ := hm₀
      obtain ⟨U, hU, Z, hZ, hZ'⟩ := exists_localPush (P.isLocalDiffeomorph i p)
        (Y := saddleField (ε i))
        (contMDiff_prodField (u := fun w => ε i • -w) (v := fun t => ε i • t)
          ((contMDiff_vectorSpace_iff_contDiff
            (V := fun w : ℂ => (ε i • -w : TangentSpace 𝓘(ℝ, ℂ) w))).2 (by fun_prop))
          ((contMDiff_vectorSpace_iff_contDiff
            (V := fun t : ℝ => (ε i • t : TangentSpace 𝓘(ℝ, ℝ) t))).2 (by fun_prop))) univ_mem
      refine ⟨U, hU, Z, hZ, fun m hm => ?_⟩
      obtain ⟨q, -, rfl, hq⟩ := hZ' m hm
      rw [← hLk] at hq
      rw [hq]
      refine ⟨fun x hx hxq => ?_, fun h0 => ?_, fun l r hr hrq => ?_⟩
      · have hqA : q ∉ axis := fun hA => P.apply_ne i q hA x hx hxq
        obtain rfl : x = handleMap a ε i q :=
          P.injOn hx (P.notMem i q hqA) (hxq.trans (P.apply_eq i q hqA))
        obtain ⟨c, hc⟩ := h.mfderiv_handleMap_saddleField i hqA
        refine ⟨c, ?_⟩
        rw [← hc, hLk, hLj]
        have h1 : k i =ᶠ[𝓝 q] j ∘ handleMap a ε i :=
          eventually_of_mem (isClosed_axis.isOpen_compl.mem_nhds hqA) fun r hr => P.apply_eq i r hr
        rw [h1.mfderiv_eq]
        exact mfderiv_comp_apply q
          ((P.isLocalDiffeomorphAt _ (P.notMem i q hqA)).contMDiffAt.mdifferentiableAt (by simp))
          ((h.isLocalDiffeomorphAt_handleMap i hqA).contMDiffAt.mdifferentiableAt (by simp)) _
      · rw [hLs, hLk]
        refine lt_of_lt_of_eq ?_ (mfderiv_level_saddleField (h.mul_self i)
          ((P.isLocalDiffeomorph i q).contMDiffAt.mdifferentiableAt (by simp))
          ((hs _).mdifferentiableAt (by simp)) (hsk i)).symm
        rcases eq_or_ne q.1 0 with h1 | h1
        · have h2 : q.2 ≠ 0 := fun h2 => h0 i (congrArg (k i) (Prod.ext h1 h2).symm)
          positivity
        · have h2 : 0 < ‖q.1‖ := norm_pos_iff.2 h1
          positivity
      · obtain ⟨rfl, rfl⟩ := P.injective hrq
        rfl
    · have hold : ∃ x ∉ slits a ε, j x = m₀ :=
        (P.cover m₀).resolve_right fun ⟨i, p, _, hp⟩ => hm₀ ⟨i, p, hp⟩
      obtain ⟨x₀, hx₀, rfl⟩ := hold
      obtain ⟨U, hU, Z, hZ, hZ'⟩ := exists_localPush (P.isLocalDiffeomorphAt x₀ hx₀)
        (Y := fun _ => ((0, 1) : ℂ × ℝ)) (contMDiff_prodField (u := fun _ => 0) (v := fun _ => 1)
          (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℂ)))
          ((contMDiff_vectorSpace_iff_contDiff
            (V := fun t : ℝ => (1 : TangentSpace 𝓘(ℝ, ℝ) t))).2 contDiff_const))
        (P.isClosed.isOpen_compl.mem_nhds hx₀)
      have hB : IsClosed (⋃ i, k i '' Metric.closedBall 0 1) := isClosed_iUnion_of_finite fun i =>
        ((isCompact_closedBall _ _).image (P.isLocalDiffeomorph i).contMDiff.continuous).isClosed
      refine ⟨U ∩ (⋃ i, k i '' Metric.closedBall 0 1)ᶜ, inter_mem hU (hB.isOpen_compl.mem_nhds
        fun hmem => ?_), Z, hZ.mono inter_subset_left, fun m hm => ?_⟩
      · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hmem
        exact hm₀ ⟨i, p, hp⟩
      obtain ⟨q, hqK, rfl, hq⟩ := hZ' m hm.1
      rw [← hLj] at hq
      rw [hq]
      refine ⟨fun x hx hxq => ?_, fun h0 => ?_, fun l r hr hrq => ?_⟩
      · obtain rfl : x = q := P.injOn hx hqK hxq
        exact ⟨1, by rw [one_smul]; rfl⟩
      · have h1 : s ∘ j =ᶠ[𝓝 q] Prod.snd :=
          eventually_of_mem (P.isClosed.isOpen_compl.mem_nhds hqK) hsj
        have h2 := mfderiv_comp_apply q ((hs (j q)).mdifferentiableAt (by simp))
          ((P.isLocalDiffeomorphAt q hqK).contMDiffAt.mdifferentiableAt (by simp)) ((0, 1) : ℂ × ℝ)
        rw [h1.mfderiv_eq, mfderiv_snd] at h2
        rw [hLs, hLj]
        exact lt_of_lt_of_eq one_pos h2
      · exact (hm.2 (mem_iUnion.2 ⟨l, r, hr, hrq⟩)).elim
  obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := (⊤ : ℕ∞))
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : N → Type _) C hC hloc
  refine ⟨fun m => V m, V.contMDiff, fun x hx => ?_, fun m hm => ?_, fun i p hp => ?_⟩
  · rw [← hLj]
    exact (hV _).1 x hx rfl
  · rw [← hLs]
    exact (hV m).2.1 hm
  · rw [← hLk]
    exact (hV _).2.2 i p hp rfl

end Sutured.DiagramModel
