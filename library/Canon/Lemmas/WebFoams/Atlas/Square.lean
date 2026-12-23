/-
The square of a plane: fibres, openness, normal coordinates of the chart it gives.
-/
import Mathlib.Analysis.Complex.OpenMapping
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherTheorems.DottedFoams.RegularPart
import Canon.Lemmas.WebFoams.Atlas.FacetFunction
import Canon.Lemmas.WebFoams.Atlas.GermNhds

/-!
# The square of a plane

The map that squares the plane of the first two coordinates folds space along the place where they
vanish.  Followed by coordinates of a smooth pair of codimension two it is a chart of a bifold in
normal coordinates.

## Main results

* `WebFoams.square_eq_iff`: points with one value differ by a sign.
* `WebFoams.isOpenMap_square`, `WebFoams.isLocalDiffeomorphAt_square`.
* `WebFoams.exists_isConicalChart_square`: the chart along a facet.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb StatementNotions.ConicalBifold FurtherTheorems.DottedFoams

noncomputable section

namespace WebFoams

variable {n : ℕ} {x y : Coord (n + 2)}

@[simp] theorem square_zero (x : Coord (n + 2)) : square x 0 = x 0 ^ 2 - x 1 ^ 2 := rfl

@[simp] theorem square_one (x : Coord (n + 2)) : square x 1 = 2 * x 0 * x 1 := rfl

@[simp] theorem square_succ (x : Coord (n + 2)) (k : Fin n) :
    square x k.succ.succ = x k.succ.succ := rfl

/-- Points are equal if their coordinates are: those of the plane and the others. -/
theorem ext_plane (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h : ∀ k : Fin n, x k.succ.succ = y k.succ.succ) : x = y := by
  ext k
  exact Fin.cases h0 (fun k => Fin.cases h1 h k) k

/-- The distance from the axis is squared. -/
theorem planeSq_square (x : Coord (n + 2)) : planeSq (square x) = planeSq x ^ 2 := by
  simp only [planeSq, square_zero, square_one]
  ring

/-- The map is the same at all points of the axis. -/
theorem square_add (h0 : y 0 = 0) (h1 : y 1 = 0) (v : Coord (n + 2)) :
    square (y + v) = y + square v :=
  ext_plane (by simp [h0, h1]) (by simp [h0, h1]) fun k => by simp

theorem square_origin : square (0 : Coord (n + 2)) = 0 :=
  ext_plane (by simp) (by simp) fun k => by simp

/-- The points off the axis are free. -/
theorem isFree_iff_planeSq : IsFree {0, 1} x ↔ planeSq x ≠ 0 := by
  rw [isFree_iff_forall_pair, Ne, planeSq_eq_zero_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro h ⟨h0, h1⟩
    exact h 0 (.inl rfl) 1 (.inr rfl) (by simp) h0 h1
  · rintro h k (rfl | rfl) l (rfl | rfl) hkl hk hl
    exacts [hkl rfl, h ⟨hk, hl⟩, h ⟨hl, hk⟩, hkl rfl]

/-- The square is smooth. -/
theorem contDiff_square : ContDiff ℝ ∞ (square : Coord (n + 2) → Coord (n + 2)) := by
  have c : ∀ k : Fin (n + 2), ContDiff ℝ ∞ fun x : Coord (n + 2) => x k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin (n + 2) => ℝ) (i := k)
  refine contDiff_euclidean.2 fun k => ?_
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
  · exact ((c 0).pow 2).sub ((c 1).pow 2)
  · exact (contDiff_const.mul (c 0)).mul (c 1)
  · exact c _

/-- Space as the complex plane and the other coordinates. -/
def complexPlane : Coord (n + 2) ≃ₜ ℂ × (Fin n → ℝ) where
  toFun x := (⟨x 0, x 1⟩, fun k => x k.succ.succ)
  invFun p := WithLp.toLp 2 (Fin.cons p.1.re (Fin.cons p.1.im p.2))
  left_inv x := ext_plane rfl rfl fun k => rfl
  right_inv p := rfl
  continuous_toFun := (Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun x : Coord (n + 2) => (x 0, x 1))).prodMk (by fun_prop)
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun k =>
    Fin.cases (by fun_prop) (fun k => Fin.cases (by fun_prop) (fun k => by fun_prop) k) k

theorem complexPlane_apply (x : Coord (n + 2)) :
    complexPlane x = (⟨x 0, x 1⟩, fun k => x k.succ.succ) := rfl

theorem complexPlane_square (x : Coord (n + 2)) :
    complexPlane (square x) = ((complexPlane x).1 ^ 2, (complexPlane x).2) := by
  refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [complexPlane_apply, pow_two]
  ring

/-- The square is open. -/
theorem isOpenMap_square : IsOpenMap (square : Coord (n + 2) → Coord (n + 2)) := by
  have h : (square : Coord (n + 2) → Coord (n + 2)) =
      complexPlane.symm ∘ Prod.map (· ^ 2) id ∘ complexPlane :=
    funext fun x => complexPlane.injective <| by
      simp only [complexPlane_square, Function.comp_apply, Homeomorph.apply_symm_apply]
      rfl
  rw [h]
  exact complexPlane.symm.isOpenMap.comp
    (((Complex.isOpenQuotientMap_pow 2).isOpenMap.prodMap .id).comp complexPlane.isOpenMap)

/-- The signs of the two axes of the plane are equal. -/
theorem mem_signGroup_plane_iff {s : Fin (n + 2) → ℤˣ} :
    s ∈ signGroup ({0, 1} : Finset (Fin (n + 2))) ↔
      s 0 = s 1 ∧ ∀ k : Fin n, s k.succ.succ = 1 := by
  have hk : (∀ k, k ∉ ({0, 1} : Finset (Fin (n + 2))) → s k = 1) ↔
      ∀ k : Fin n, s k.succ.succ = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h k => h _ ⟨Fin.succ_ne_zero _, fun e => Fin.succ_ne_zero k
      (Fin.succ_injective _ e)⟩, fun h k => ?_⟩
    exact Fin.cases (fun h => absurd rfl h.1)
      (fun k => Fin.cases (fun h => absurd rfl h.2) (fun k _ => h k) k) k
  rw [signGroup, mem_ofPred_eq, hk, and_comm]
  refine and_congr_left fun h => ?_
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Finset.prod_eq_one fun k _ => h k, mul_one]
  exact ⟨fun e => (eq_inv_of_mul_eq_one_left e).trans (Int.units_inv_eq_self _),
    fun e => e ▸ Int.units_mul_self _⟩

/-- **Points with one value** differ by a sign. -/
theorem square_eq_iff :
    square x = square y ↔ ∃ s ∈ signGroup ({0, 1} : Finset (Fin (n + 2))), y = signAct s x := by
  constructor
  · intro h
    have h' := congrArg complexPlane h
    rw [complexPlane_square, complexPlane_square, Prod.mk.injEq, sq_eq_sq_iff_eq_or_eq_neg] at h'
    rcases h'.1 with e | e
    · refine ⟨1, ⟨fun _ _ => rfl, by simp⟩, ?_⟩
      rw [← complexPlane.injective (Prod.ext e h'.2)]
      ext k
      simp [signAct]
    · refine ⟨fun k => Fin.cases (-1) (fun k => Fin.cases (-1) (fun _ => 1) k) k,
        mem_signGroup_plane_iff.2 ⟨rfl, fun _ => rfl⟩, ?_⟩
      have h0 : x 0 = -y 0 := congrArg Complex.re e
      have h1 : x 1 = -y 1 := congrArg Complex.im e
      have hk : ∀ k : Fin n, x k.succ.succ = y k.succ.succ := congrFun h'.2
      refine ext_plane ?_ ?_ fun k => ?_
      · simp [signAct, h0]
      · change y 1 = (((-1 : ℤˣ) : ℤ) : ℝ) * x 1
        simp [h1]
      · change y _ = (((1 : ℤˣ) : ℤ) : ℝ) * x _
        simp [hk]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h, hk⟩ := mem_signGroup_plane_iff.1 hs
    refine ext_plane ?_ ?_ fun k => ?_
    · rcases Int.units_eq_one_or (s 1) with e | e <;> simp [signAct, h, e]
    · rcases Int.units_eq_one_or (s 1) with e | e <;> simp [signAct, h, e]
    · simp [signAct, hk]

/-- Off the axis the square is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_square (hx : planeSq x ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Coord (n + 2)) 𝓘(ℝ, Coord (n + 2)) ∞ square x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (.of_forall fun y => contDiff_square.contDiffAt.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv]
  change Function.Bijective (fderiv ℝ square x)
  have hd := (contDiff_square.differentiable (by simp) x).hasFDerivAt
  have c : ∀ k : Fin (n + 2), HasFDerivAt (fun x : Coord (n + 2) => x k)
      (EuclideanSpace.proj k : Coord (n + 2) →L[ℝ] ℝ) x := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have key : ∀ k v, fderiv ℝ (fun y => square y k) x v = fderiv ℝ square x v k := fun k v =>
    DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x hd).fderiv) v
  have inj : Function.Injective (fderiv ℝ square x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h0 := key 0 v
    have h1 := key 1 v
    have e0 : HasFDerivAt (fun y => square y 0) _ x := ((c 0).pow 2).sub ((c 1).pow 2)
    have e1 : HasFDerivAt (fun y => square y 1) _ x := ((c 0).const_mul 2).mul (c 1)
    rw [hv, e0.fderiv] at h0
    rw [hv, e1.fderiv] at h1
    simp at h0 h1
    have f0 : planeSq x * v 0 = 0 := by
      unfold planeSq
      linear_combination (x 0 / 2) * h0 + (x 1 / 2) * h1
    have f1 : planeSq x * v 1 = 0 := by
      unfold planeSq
      linear_combination (-x 1 / 2) * h0 + (x 0 / 2) * h1
    refine ext_plane ((mul_eq_zero.1 f0).resolve_left hx) ((mul_eq_zero.1 f1).resolve_left hx)
      fun k => ?_
    have hk := key k.succ.succ v
    have ek : HasFDerivAt (fun y => square y k.succ.succ) _ x := c k.succ.succ
    rw [hv, ek.fderiv] at hk
    exact hk
  exact ⟨inj, (fderiv ℝ square x).toLinearMap.injective_iff_surjective.1 inj⟩

/-- The square of a plane is a square across its axes. -/
theorem isSquareAcross_square :
    IsSquareAcross ({0, 1} : Finset (Fin (n + 2))) square := by
  have hk : ∀ k : Fin n, k.succ.succ ≠ 0 ∧ k.succ.succ ≠ 1 := fun k =>
    ⟨Fin.succ_ne_zero _, fun e => Fin.succ_ne_zero k (Fin.succ_injective _ e)⟩
  refine ⟨fun v => ext_plane (by simp) (by simp) fun k => by simp [hk],
    fun r _ v => ext_plane ?_ ?_ fun k => by simp [hk], fun v => ?_, fun _ => contDiff_square,
    fun h => absurd h (by simp)⟩
  · simp
    ring
  · simp
    ring
  · have h : stretch {0, 1} 0 (square v) = stretch {0, 1} 0 v :=
      ext_plane (by simp) (by simp) fun k => by simp [hk]
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← h, norm_sub_stretch_sq, planeSq_square, h,
      norm_sub_stretch_sq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

/-- **The chart along a facet**: coordinates in which the set is the axis, after the square. -/
theorem exists_isConicalChart_square {ψ : Coord (n + 2) → M}
    (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord (n + 2)) I ∞ ψ 0)
    (hS : ∀ᶠ v in 𝓝 0, ψ v ∈ S ↔ v 0 = 0 ∧ v 1 = 0) :
    ∃ r > 0, IsConicalChart I S {0, 1} (ball 0 r) (ψ ∘ square) := by
  obtain ⟨Φ, h0, hΦ⟩ := hψ
  have hc : Tendsto (square : Coord (n + 2) → Coord (n + 2)) (𝓝 0) (𝓝 0) := by
    have := (contDiff_square (n := n)).continuous.tendsto 0
    rwa [square_origin] at this
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (hc.eventually (Filter.Eventually.and (Φ.open_source.mem_nhds h0) hS))
  have hinj : InjOn ψ Φ.source := Φ.injOn.congr hΦ.symm
  have hmem : ∀ v ∈ ball (0 : Coord (n + 2)) r, ψ (square v) ∈ S ↔ planeSq v = 0 := fun v hv => by
    rw [(hb v hv).2, ← planeSq_eq_zero_iff, planeSq_square, sq_eq_zero_iff]
  refine ⟨r, hr, ⟨isOpen_ball, fun s _ v hv => ?_, ?_, fun U hU hUr => ?_, fun v hv w hw => ?_,
    fun v hv => ?_, fun v hv hf => ?_⟩, fun v hv hvS => ?_⟩
  · rw [mem_ball_zero_iff, norm_signAct]
    exact mem_ball_zero_iff.1 hv
  · exact (Φ.contMDiffOn_toFun.continuousOn.congr hΦ).comp
      contDiff_square.continuous.continuousOn fun v hv => (hb v hv).1
  · have hs : square '' U ⊆ Φ.source := image_subset_iff.2 fun v hv => (hb v (hUr hv)).1
    rw [image_comp, (hΦ.mono hs).image_eq]
    change IsOpen (Φ.toPartialEquiv '' _)
    rw [Φ.toPartialEquiv.image_eq_target_inter_inv_preimage hs]
    exact Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target
      (isOpenMap_square U hU)
  · exact (hinj.eq_iff (hb v hv).1 (hb w hw).1).trans square_eq_iff
  · rw [isFree_iff_planeSq, not_not]
    exact hmem v hv
  · exact (isLocalDiffeomorphAt_square (isFree_iff_planeSq.1 hf)).comp _ _ ⟨Φ, (hb v hv).1, hΦ⟩
  · obtain ⟨hv0, hv1⟩ := planeSq_eq_zero_iff.1 ((hmem v hv).1 hvS)
    have hJ : ({k ∈ ({0, 1} : Finset (Fin (n + 2))) | v k = 0} : Finset (Fin (n + 2))) = {0, 1} :=
      Finset.filter_true_of_mem fun k hk => by
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact hv0
        · rwa [Finset.mem_singleton.1 hk]
    have hsv : square v = v := by simpa [square_origin] using square_add hv0 hv1 0
    rw [hJ]
    refine ⟨fun w => v + w, fun w => ψ (v + w), square, isLocalDiffeomorphAt_add v 0, add_zero v,
      (isLocalDiffeomorphAt_add v 0).comp _ _ ⟨Φ, ?_, hΦ⟩, isSquareAcross_square,
      .of_forall fun w => congrArg ψ (square_add hv0 hv1 w)⟩
    have := (hb v hv).1
    rwa [hsv, ← add_zero v] at this

end WebFoams
