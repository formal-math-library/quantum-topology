/-
Marked connected surfaces are homogeneous, also in their rays.
-/
import Canon.Bordism.StandardMarkedSphere
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Mathlib.RingTheory.Complex

/-!
# Homogeneity of marked points with rays

On a connected surface finitely many points with non-zero tangent vectors go to any as many others
by a diffeomorphism which preserves every orientation.  So every marked sphere is a standard
sphere, with any numbering of its marked points.

## Main results

* `Manifold.exists_diffeomorph_mfderiv_eq_map`: one tangent plane turned inside a given open set.
* `Manifold.exists_diffeomorph_forall_mfderiv_eq`: finitely many points and vectors.
* `BordismB.MarkedSurface.exists_markedDiffeo_standardSphere`: marked spheres are standard.
-/

open Set Function Filter Metric Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- A linear map of the plane with positive determinant takes a non-zero vector to another. -/
theorem exists_det_pos_apply_eq {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), 0 < R.det ∧ R a = b := by
  let e := Complex.orthonormalBasisOneI.repr
  have ha' : e.symm a ≠ 0 := fun h => ha (e.symm.injective (h.trans (map_zero e.symm).symm))
  have hb' : e.symm b ≠ 0 := fun h => hb (e.symm.injective (h.trans (map_zero e.symm).symm))
  set z := e.symm b / e.symm a
  let L : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ z
  refine ⟨LinearMap.toContinuousLinearMap
    (e.toLinearEquiv.toLinearMap ∘ₗ L ∘ₗ e.toLinearEquiv.symm.toLinearMap), ?_, ?_⟩
  · show 0 < LinearMap.det (e.toLinearEquiv.toLinearMap ∘ₗ L ∘ₗ e.toLinearEquiv.symm.toLinearMap)
    rw [LinearMap.det_conj]
    show 0 < LinearMap.det (Algebra.lmul ℝ ℂ z)
    rw [← Algebra.norm_apply, Algebra.norm_complex_apply]
    exact Complex.normSq_pos.2 (div_ne_zero hb' ha')
  · show e (z * e.symm a) = b
    rw [div_mul_cancel₀ _ ha']
    exact e.apply_symm_apply b

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- **Turning one tangent plane.**  Inside an open set around `x` a diffeomorphism which fixes
`x` and preserves every orientation has there any differential of positive determinant. -/
theorem exists_diffeomorph_mfderiv_eq_map {W : Set M} (hW : IsOpen W) {x : M} (hx : x ∈ W)
    (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hK : 0 < K.det) :
    ∃ g : M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M, (∀ o : Orientation (𝓡 2) M, o.Preserves o g) ∧
      (∀ z ∉ W, g z = z) ∧ g x = x ∧ ∀ a : EuclideanSpace ℝ (Fin 2),
        (mfderiv (𝓡 2) (𝓡 2) g x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) a =
          K a := by
  obtain ⟨i, hi, hinj, hi0⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hW.preimage hi.contMDiff.continuous) 0
    (show i 0 ∈ W by rwa [hi0])
  set φ := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r with hφ
  set j := i ∘ φ
  have hj : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ j := fun v =>
    IsLocalDiffeomorphAt.comp (𝓡 2) M
      ((partialDiffeomorphUnivBall 0 hr).isLocalDiffeomorphAt _ _ ∞
        (by simp [partialDiffeomorphUnivBall])) (hi _)
  have hjinj : Injective j := fun v w h => φ.injOn (by simp [φ]) (by simp [φ]) (hinj h)
  have hjW : ∀ v, j v ∈ W := fun v => by
    refine hball ?_
    have := φ.map_source (x := v) (by simp [φ])
    rwa [OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin 2)) hr] at this
  have hj0 : j 0 = x := by simp [j, φ, OpenPartialHomeomorph.univBall_apply_zero, hi0]
  let D := (hj 0).mfderivToContinuousLinearEquiv (by simp)
  have hD : ∀ v : EuclideanSpace ℝ (Fin 2), (D v : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) j 0 v := fun v => rfl
  let D' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := D
  let R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (D'.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      (K.comp (D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
  have hR : 0 < R.det := by
    show 0 < LinearMap.det (D'.symm.toLinearEquiv.toLinearMap ∘ₗ K.toLinearMap ∘ₗ
      D'.symm.toLinearEquiv.symm.toLinearMap)
    rw [LinearMap.det_conj]
    exact hK
  have hRb : Bijective R :=
    (LinearMap.equivOfDetNeZero R.toLinearMap hR.ne').bijective
  obtain ⟨h, C, hC, hhC, hhR⟩ := exists_compactlySupported_diffeomorph_eqOn_ball (n := 2)
    (f := R) isOpen_univ (subset_univ _) R.contDiff.contDiffOn hRb.1.injOn
    (fun v _ => by rwa [R.fderiv]) (by rwa [R.fderiv])
  obtain ⟨g, hgo, hgj, hgC⟩ := exists_diffeomorph_extend_ball hj hjinj h hC hhC
  have hg0 : g x = x := by
    rw [← hj0, hgj, hhR 0 (mem_closedBall_self zero_le_one), map_zero]
  refine ⟨g, hgo, fun z hz => hgC z fun ⟨v, _, hv⟩ => hz (hv ▸ hjW v), hg0, fun a => ?_⟩
  have hev : g ∘ j =ᶠ[𝓝 0] j ∘ R := by
    filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) one_pos] with v hv
    show g (j v) = j (R v)
    rw [hgj, hhR v hv]
  have hjd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) j 0 :=
    (hj 0).contMDiffAt.mdifferentiableAt (by simp)
  have hjR : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) j (R 0) := by
    rwa [map_zero]
  have h1 := mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin 2))
    (g.contMDiff.mdifferentiable (by simp) (j 0)) hjd (D.symm a)
  have h2 := mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin 2)) hjR
    R.differentiableAt.mdifferentiableAt (D.symm a)
  rw [hj0] at h1
  have e3 := hev.mfderiv_eq (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (I' := 𝓡 2)
  have h3 := h1.symm.trans ((DFunLike.congr_fun e3 (D.symm a)).trans h2)
  have ha' : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) j 0 (D.symm a) :
      EuclideanSpace ℝ (Fin 2)) = a := D.apply_symm_apply a
  have h4 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) R 0
      (D.symm a) : EuclideanSpace ℝ (Fin 2)) = D.symm (K a) := by
    rw [mfderiv_eq_fderiv, R.fderiv]
    exact congrArg D'.symm (congrArg K (D'.apply_symm_apply a))
  have h5 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) j (R 0) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) j 0 := by rw [map_zero]
  exact (congrArg (fun w : EuclideanSpace ℝ (Fin 2) =>
      (mfderiv (𝓡 2) (𝓡 2) g x w : EuclideanSpace ℝ (Fin 2))) ha'.symm).trans
    (h3.trans (((congrFun h5 _).trans
      (congrArg (fun w : EuclideanSpace ℝ (Fin 2) =>
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) j 0 w : EuclideanSpace ℝ (Fin 2))) h4)).trans
          (D.apply_symm_apply (K a))))

/-- **Turning one tangent vector.**  Inside an open set around `x` a diffeomorphism which fixes
`x` and preserves every orientation takes a non-zero tangent vector at `x` to any other. -/
theorem exists_diffeomorph_mfderiv_eq {W : Set M} (hW : IsOpen W) {x : M} (hx : x ∈ W)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ g : M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M, (∀ o : Orientation (𝓡 2) M, o.Preserves o g) ∧
      (∀ z ∉ W, g z = z) ∧ g x = x ∧
        (mfderiv (𝓡 2) (𝓡 2) g x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) a = b := by
  obtain ⟨K, hK, hKa⟩ := exists_det_pos_apply_eq ha hb
  obtain ⟨g, hgo, hgW, hgx, hgd⟩ := exists_diffeomorph_mfderiv_eq_map hW hx K hK
  exact ⟨g, hgo, hgW, hgx, (hgd a).trans hKa⟩

variable [PreconnectedSpace M]

/-- **Finitely many points and tangent vectors.**  A diffeomorphism which preserves every
orientation takes distinct points with non-zero vectors to any as many others. -/
theorem exists_diffeomorph_forall_mfderiv_eq {ι : Type*} [Finite ι] {x y : ι → M} (hx : Injective x)
    (hy : Injective y) {u v : ι → EuclideanSpace ℝ (Fin 2)} (hu : ∀ i, u i ≠ 0)
    (hv : ∀ i, v i ≠ 0) :
    ∃ φ : M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M, (∀ o : Orientation (𝓡 2) M, o.Preserves o φ) ∧ ∀ i, φ (x i) = y i ∧
      (mfderiv (𝓡 2) (𝓡 2) φ (x i) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u i) =
        v i := by
  classical
  cases nonempty_fintype ι
  obtain ⟨φ₀, hφ₀, hφ₀o, -⟩ := exists_diffeomorph_forall_apply_eq (I := 𝓡 2)
    (by simp) (fun z => BoundarylessManifold.isInteriorPoint) hx hy
  obtain ⟨O, hO, hOd⟩ := (Set.finite_range y).t2_separation
  let w : ι → EuclideanSpace ℝ (Fin 2) := fun i => mfderiv (𝓡 2) (𝓡 2) φ₀ (x i) (u i)
  have hw : ∀ i, w i ≠ 0 := fun i h => hu i
    ((φ₀.mfderivToContinuousLinearEquiv (by simp) (x i)).injective (h.trans (map_zero _).symm))
  choose g hgo hgW hgy hgd using fun i => exists_diffeomorph_mfderiv_eq (hO (y i)).2
    (hO (y i)).1 (hw i) (hv i)
  have key : ∀ s : Finset ι, ∃ ψ : M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M,
      (∀ o : Orientation (𝓡 2) M, o.Preserves o ψ) ∧ (∀ i, ψ (y i) = y i) ∧
      (∀ i ∉ s, ψ =ᶠ[𝓝 (y i)] id) ∧ ∀ i ∈ s, (mfderiv (𝓡 2) (𝓡 2) ψ (y i) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (w i) = v i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Diffeomorph.refl _ M ∞, fun o => Orientation.Preserves.id o, fun _ => rfl,
        fun _ _ => EventuallyEq.rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert k s hk ih =>
      obtain ⟨ψ, hψo, hψy, hψid, hψd⟩ := ih
      have hgid : ∀ i, i ≠ k → g k =ᶠ[𝓝 (y i)] id := fun i hik => by
        filter_upwards [(hO (y i)).2.mem_nhds (hO (y i)).1] with z hz
        exact hgW k z fun h => disjoint_left.1
          (hOd (mem_range_self i) (mem_range_self k) (hy.ne hik)) hz h
      have hd : ∀ i a, (mfderiv (𝓡 2) (𝓡 2) (ψ.trans (g k)) (y i) :
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) a =
            mfderiv (𝓡 2) (𝓡 2) (g k) (y i) (mfderiv (𝓡 2) (𝓡 2) ψ (y i) a) := fun i a => by
        have := mfderiv_comp_apply (y i) ((g k).contMDiff.mdifferentiable (by simp) (ψ (y i)))
          (ψ.contMDiff.mdifferentiable (by simp) (y i)) a
        rw [hψy] at this
        exact this
      refine ⟨ψ.trans (g k), fun o => (hgo k o).comp (hψo o)
        ((g k).contMDiff.mdifferentiable (by simp)) (ψ.contMDiff.mdifferentiable (by simp)),
        fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · show g k (ψ (y i)) = y i
        rw [hψy]
        rcases eq_or_ne i k with rfl | hik
        · exact hgy i
        · exact (hgid i hik).self_of_nhds
      · rw [Finset.mem_insert, not_or] at hi
        have ht : Tendsto ψ (𝓝 (y i)) (𝓝 (y i)) := by
          simpa only [hψy] using (ψ.continuous.tendsto (y i))
        filter_upwards [hψid i hi.2, ht.eventually (hgid i hi.1)] with z hz hz'
        exact hz'.trans hz
      · refine (hd i _).trans ?_
        rcases eq_or_ne i k with rfl | hik
        · rw [(hψid i hk).mfderiv_eq, mfderiv_id]
          exact hgd i
        · rw [hψd i ((Finset.mem_insert.1 hi).resolve_left hik), (hgid i hik).mfderiv_eq,
            mfderiv_id]
          rfl
  obtain ⟨ψ, hψo, hψy, -, hψd⟩ := key Finset.univ
  refine ⟨φ₀.trans ψ, fun o => (hψo o).comp (hφ₀o o) (ψ.contMDiff.mdifferentiable (by simp))
    (φ₀.contMDiff.mdifferentiable (by simp)), fun i => ⟨?_, ?_⟩⟩
  · show ψ (φ₀ (x i)) = y i
    rw [hφ₀, hψy]
  · have h := mfderiv_comp_apply (x i) (ψ.contMDiff.mdifferentiable (by simp) (φ₀ (x i)))
      (φ₀.contMDiff.mdifferentiable (by simp) (x i)) (u i)
    rw [hφ₀] at h
    exact h.trans (hψd i (Finset.mem_univ i))

end Manifold

namespace BordismB.MarkedSurface

open Manifold

/-- **Marked spheres are standard**: every numbering of the marked points of a marked sphere is
that of a diffeomorphism of marked surfaces onto the standard sphere. -/
theorem exists_markedDiffeo_standardSphere {n : ℕ}
    (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
    (r : ∀ p : P, Module.RaySpace
      (TangentSpace (𝓡 2) (p : (ClosedOrientedManifold.sphere 2).carrier))) (e : Fin n ≃ P) :
    ∃ f : Morphism.MarkedDiffeo (markedSphere P r) (standardSphere n),
      ∀ j, f.1 (e j : (ClosedOrientedManifold.sphere 2).carrier) = standardPoint n j := by
  have : PreconnectedSpace (ClosedOrientedManifold.sphere 2).carrier := by
    refine isPreconnected_iff_preconnectedSpace.1 ?_
    exact
      (isConnected_sphere (one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one).isPreconnected
  have hrep : ∀ j, ∃ a : EuclideanSpace ℝ (Fin 2), ∃ ha : a ≠ 0,
      (r (e j) : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))) = rayOfNeZero ℝ a ha := fun j => by
    induction (r (e j) : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))) using Module.Ray.ind with
    | h a ha => exact ⟨a, ha, rfl⟩
  choose a ha hra using hrep
  obtain ⟨φ, hφo, hφ⟩ := exists_diffeomorph_forall_mfderiv_eq
    (M := (ClosedOrientedManifold.sphere 2).carrier)
    (x := fun j => (e j : (ClosedOrientedManifold.sphere 2).carrier)) (y := standardPoint n)
    (fun i j h => e.injective (Subtype.ext h)) (standardPoint_injective n)
    (u := a) (v := standardVector n) ha (standardVector_ne_zero n)
  refine ⟨⟨φ, hφo _, ?_, fun p hp => ?_⟩, fun j => (hφ j).1⟩
  · ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨y, hy⟩
      exact Finset.mem_map.2 ⟨j, Finset.mem_univ j,
        (hφ j).1.symm.trans (congrArg φ (congrArg Subtype.val hj))⟩
    · intro hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hz
      exact ⟨_, (e j).2, (hφ j).1⟩
  · obtain ⟨j, rfl⟩ := e.surjective p
    have hnum : (standardNumbering n).symm ⟨φ (e j), hp⟩ = j := by
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext (hφ j).1
    show standardRay n ⟨φ (e j), hp⟩ = Module.Ray.map _ (r (e j))
    refine Eq.trans ?_ (congrArg _ (hra j)).symm
    refine Eq.trans ?_ (Module.Ray.map_apply _ (a j) (ha j)).symm
    have hray : ∀ i (c : EuclideanSpace ℝ (Fin 2)) (hc : c ≠ 0), i = j →
        c = standardVector n j → (rayOfNeZero ℝ (standardVector n i : EuclideanSpace ℝ (Fin 2))
          (standardVector_ne_zero n i)) = rayOfNeZero ℝ c hc := by
      rintro i c hc rfl rfl
      rfl
    exact hray _ _ _ hnum (hφ j).2

end BordismB.MarkedSurface

end
