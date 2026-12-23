/-
The zero surgery along the lift is the cyclic cover of the zero surgery on the knot.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.RootEmbedding
import Canon.Lemmas.CassonGordon.ZeroSurgery.Uniqueness
import Canon.Lemmas.Covering.PullbackAlong
import Canon.Lemmas.TopologicalTheories.CG.BoundaryCover.RootTube
import Canon.Lemmas.TopologicalTheories.CG.BoundaryCover.SurgeryPhase
import Canon.Lemmas.TopologicalTheories.CG.BoundaryCover.TubeFunction
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.CirclePower

/-!
# The boundary of a cyclic cover of a filling of the zero surgery

Let `U` be the map of the zero surgery on a knot to the circle that is the core coordinate on the
new solid torus.  The zero surgery `N` along the lift of the knot to the `n`-fold cyclic branched
cover is the pull-back of `U` by the `n`-th power map, compatibly with the complement of the lift.

## Main results

* `FarTopology.CG.exists_boundaryCover`: the covering, its phase and the unit degree of the
  meridian.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff unitInterval
open AlgebraicTopology SingularHomology CassonGordon
open Knot.IsZeroSurgeryOfLift

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

variable {K : Link (𝓡 3) Sphere₃ 1} {M N : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {n : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → Sphere₃} {oN : Manifold.Orientation (𝓡 3) N}
  {ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞}
  {g : Sphere₃ → ℂ} {ξ : C(M, ℂ)}

/-- The class of a loop of the circle is its degree. -/
theorem circleHomologyOneEquiv_map_circleGenerator (γ : C(Circle, Circle)) :
    Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
      (integralH1.map γ integralH1.circleGenerator) = Circle.degree γ := by
  rw [integralH1.map_circleGenerator]
  refine (Hurewicz.circleHomologyOneEquiv_loopClass (coeffEquiv.{0} ℤ) (γ 1) _).trans ?_
  rw [Circle.fundamentalGroupEquiv_circleClass]
  rfl

/-- The direction of the root winds once, in one sense, along the meridian of the lift. -/
theorem isUnit_degree_rootDirection (hn : n ≠ 0) (hc : IsSmoothCyclicBranchedCover n K o p)
    (hν : IsZeroFramedTube K o p ν) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g)
    (hg0 : ∀ y, g y = 0 ↔ y ∈ K.carrier)
    (hgd : ∀ y ∈ K.carrier, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g y))
    (hξ : ∀ x, ξ x ^ n = g (p x)) (hinj : Injective fun x => (p x, ξ x))
    (A : C(↥((p ⁻¹' K.carrier)ᶜ), Circle)) (hA : ∀ x, A x = Complex.circleArg (ξ x)) :
    IsUnit (Circle.degree (A.comp (hν.roundCurve ⟨2⁻¹, by norm_num, by norm_num⟩))) := by
  obtain ⟨Θ, hΘ, hΘi⟩ := exists_tubePhase hn hc hν hg hg0 hgd hξ hinj
  let s : C(Circle, Circle) := ⟨fun v => Θ (1, 0, v), by fun_prop⟩
  have hs : Bijective s := ⟨hΘi 1,
    Circle.surjective_of_continuous_of_injective s.continuous (hΘi 1)⟩
  have hdeg := Circle.degree_homeomorph
    (show Continuous (Equiv.ofBijective s hs) from s.continuous).homeoOfEquivCompactToT2
  have e : Circle.degree (A.comp (hν.roundCurve ⟨2⁻¹, by norm_num, by norm_num⟩)) =
      Circle.degree s := by
    refine (Circle.degree_eq_of_homotopic ⟨⟨⟨fun q : I × Circle => Θ (1, q.1, q.2), by fun_prop⟩,
      fun v => rfl, fun v => ?_⟩⟩).symm
    show Θ (1, 1, v) = A _
    rw [hA, hΘ 1 1 v (by norm_num)]
    simp [IsZeroFramedTube.roundCurve]
  rw [e]
  exact Int.isUnit_iff.2 hdeg

/-- **The zero surgery along the lift covers the zero surgery on the knot.**  For a zero-framed
tube `T` there are a phase `U` on the surgery, the identification `Θ` of the complement of the
knot with that of the new core, a covering `π` and a root `φ` of `U ∘ π` which tells the sheets
apart and takes all roots, `π` extending the projection and `φ` winding once along the meridian
of the lift. -/
theorem exists_boundaryCover (T : Tube K) (hT : T.IsZeroFramed)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hn : n ≠ 0)
    (hc : IsSmoothCyclicBranchedCover n K o p) {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)}
    {μ : integralH1 N} (hN : IsLiftMeridian K o p oN f μ) :
    ∃ (U : C(T.ZeroSurgerySpace, Circle)) (Θ : C(↥(K.carrier)ᶜ, T.ZeroSurgerySpace))
      (π : C(N, T.ZeroSurgerySpace)) (φ : C(N, Circle)),
      (∀ q, U (T.newTorus q) = q.2) ∧
      (∀ (x : T.exterior) (h : (x : Sphere₃) ∈ K.carrierᶜ), Θ ⟨x, h⟩ = T.toSurgery x) ∧
      (∀ (q : closedBall (0 : ℂ) 1 × Circle) (h : tubePoint T q ∈ K.carrierᶜ),
        Θ ⟨tubePoint T q, h⟩ = T.newTorus q) ∧
      IsCoveringMap π ∧ (∀ a, φ a ^ n = U (π a)) ∧ Injective (fun a => (π a, φ a)) ∧
      (∀ m v, v ^ n = U m → ∃ a, π a = m ∧ φ a = v) ∧
      (π.comp f).Homotopic (Θ.comp hc.coverMap) ∧
      IsUnit (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map φ μ)) := by
  obtain ⟨-, ν, ψ, γ, hν, hψ, hf, hγ, rfl⟩ := hN
  have : NeZero n := ⟨hn⟩
  have := hc.1.compactSpace
  have := hc.1.t2Space
  obtain ⟨C, hg, hgd, hgT⟩ := exists_cutOut_tubeFunction T hT ho
  set g : Sphere₃ → ℂ := fun y => C.g y
  obtain ⟨ξ, hξ, hinj, hsurj⟩ := C.exists_root hc
  obtain ⟨U, hUS, hUN⟩ := exists_surgeryPhase T hg.continuous C.zero_iff hgT
  obtain ⟨Θ, hΘS, hΘN⟩ := exists_complementHomeomorph T
  have hUΘ : ∀ y, U (Θ y) = Complex.circleArg (g y) := by
    rintro ⟨y, hy⟩
    by_cases h : y ∈ T.exterior
    · rw [hΘS ⟨y, h⟩ hy, hUS]
    · obtain ⟨q, hq0, rfl⟩ := exists_tubePoint_eq T h hy
      rw [hΘN q hy, hUN]
      show q.2 = Complex.circleArg (g (T.circleTubeMap
        (Complex.circleArg (q.1 : ℂ), ‖(q.1 : ℂ)‖ • (q.2 : ℂ))))
      rw [← Circle.exp_arg (Complex.circleArg (q.1 : ℂ)), T.circleTubeMap_exp]
      show q.2 = Complex.circleArg (C.g (T 0 (_, _) : EuclideanSpace ℝ (Fin 4)))
      rw [hgT _ _ (by rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
                      exact mem_closedBall_zero_iff.1 q.1.2),
        circleArg_smul (norm_pos_iff.2 hq0), Complex.circleArg_coe]
  have hoff : ∀ m : M, ξ m ≠ 0 → m ∈ (p ⁻¹' K.carrier)ᶜ := fun m hm h => hm (by
    have e := hξ m
    rw [(C.zero_iff _).2 h] at e
    exact (pow_eq_zero_iff hn).1 e)
  have hne : ∀ m : ↥((p ⁻¹' K.carrier)ᶜ), ξ m ≠ 0 := fun m h => m.2 (by
    refine (C.zero_iff _).1 ?_
    rw [← hξ, h, zero_pow hn])
  have hdir : ∀ m : M, ξ m ≠ 0 →
      Complex.circleArg (ξ m) ^ n = Complex.circleArg (g (p m)) := fun m hm => by
    rw [← zpow_natCast, ← Complex.circleArg_zpow hm, zpow_natCast]
    exact congrArg Complex.circleArg (hξ m)
  -- the pull-back of the phase
  let X := {z : T.ZeroSurgerySpace × Circle // U z.1 = z.2 ^ (n : ℤ)}
  have hproj : IsCoveringMap fun z : X => z.1.1 :=
    (Circle.isCoveringMap_zpow_natCast hn.bot_lt).pullback_fst U.continuous
  have : CompactSpace X := isCompact_iff_compactSpace.1 (isClosed_eq
    (U.continuous.comp continuous_fst) ((continuous_zpow _).comp continuous_snd)).isCompact
  let τ₀ : C(closedBall (0 : ℂ) 1 × Circle, X) :=
    ⟨fun q => ⟨(T.newTorus (q.1, q.2 ^ (n : ℤ)), q.2), hUN _⟩,
      ((T.newTorus.continuous.comp (continuous_fst.prodMk
        ((continuous_zpow _).comp continuous_snd))).prodMk continuous_snd).subtype_mk _⟩
  have hτ₀ : IsClosedEmbedding τ₀ := τ₀.continuous.isClosedEmbedding fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
    exact Prod.ext (Prod.ext_iff.1 (T.isClosedEmbedding_newTorus.injective h1)).1 h2
  let j : ℂ × Circle → closedBall (0 : ℂ) 1 × Circle := fun q =>
    (⟨OpenPartialHomeomorph.univUnitBall q.1, ball_subset_closedBall
      (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ q.1))⟩, q.2)
  have hj : IsEmbedding j := by
    exact IsEmbedding.prodMap ((IsEmbedding.inclusion (ball_subset_closedBall (x := (0 : ℂ))
      (ε := 1))).comp (Homeomorph.unitBall (E := ℂ)).isEmbedding) IsEmbedding.id
  let τ : C(ℂ × Circle, X) := ⟨fun q => τ₀ (j q), τ₀.continuous.comp hj.continuous⟩
  have hnot : ∀ q : closedBall (0 : ℂ) 1 × Circle,
      ‖(q.1 : ℂ)‖ < 1 → T.newTorus q ∉ range T.toSurgery := fun q hq ⟨x, hx⟩ => by
    obtain ⟨t, -, ht⟩ := T.toSurgery_eq_newTorus_iff.1 hx
    rw [ht, Complex.norm_exp_ofReal_mul_I] at hq
    exact lt_irrefl _ hq
  have hτ : IsOpenEmbedding τ := by
    refine ⟨hτ₀.isEmbedding.comp hj, ?_⟩
    have e : range τ = {x : X | x.1.1 ∉ range T.toSurgery} := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        exact hnot _ (mem_ball_zero_iff.1
          (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ q.1)))
      · intro hx
        obtain ⟨x', hx'⟩ | ⟨⟨⟨w, hw⟩, v⟩, hq⟩ := T.surgery_cases x.1.1
        · exact absurd ⟨x', hx'⟩ hx
        have hv : v = x.1.2 ^ (n : ℤ) := by rw [← x.2, ← hq, hUN]
        have hw1 : ‖w‖ < 1 := by
          refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw) fun h1 => hx ⟨⟨_, ?_⟩,
            (toSurgery_eq_newTorus_of_norm_eq_one T (q := (⟨w, hw⟩, v))
              (x := ⟨T.circleTubeMap (Complex.circleArg w, (v : ℂ)), ?_⟩) h1 rfl).trans hq⟩
          all_goals
            rw [← Circle.exp_arg (Complex.circleArg w), T.circleTubeMap_exp,
              T.apply_mem_exterior_iff, Circle.norm_coe]
        refine ⟨(OpenPartialHomeomorph.univUnitBall.symm w, x.1.2),
          Subtype.ext (Prod.ext ?_ rfl)⟩
        refine Eq.trans (congrArg T.newTorus (Prod.ext (Subtype.ext ?_) hv.symm)) hq
        exact OpenPartialHomeomorph.univUnitBall.right_inv (mem_ball_zero_iff.2 hw1)
    rw [e]
    exact T.isClosedEmbedding_toSurgery.isClosed_range.isOpen_compl.preimage
      (continuous_fst.comp continuous_subtype_val)
  have hcore : ∀ x : X, x.1.1 ∈ range (newCore T) → x ∈ tubeCore τ := fun x ⟨v, hv⟩ => by
    have hv' : v = x.1.2 ^ (n : ℤ) := by
      rw [← x.2, ← hv]
      exact (hUN (⟨0, mem_closedBall_self zero_le_one⟩, v)).symm
    refine ⟨x.1.2, Subtype.ext (Prod.ext ?_ rfl)⟩
    rw [← hv]
    exact congrArg T.newTorus (Prod.ext (Subtype.ext
      OpenPartialHomeomorph.univUnitBall_apply_zero) hv'.symm)
  have hcoreτ : ∀ q, (τ q).1.1 ∈ range (newCore T) → q.1 = 0 := fun q h =>
    univUnitBall_eq_zero_iff.1 ((newTorus_mem_range_newCore_iff T _).1 h)
  -- the identification of the complement of the core
  let base : C(↥(tubeCore τ)ᶜ, ↥(K.carrier)ᶜ) :=
    ⟨fun x => Θ.symm ⟨x.1.1.1, fun h => x.2 (hcore x.1 h)⟩, Θ.symm.continuous.comp
      (((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _)⟩
  have hbase : ∀ x, (Θ (base x) : T.ZeroSurgerySpace) = x.1.1.1 := fun x =>
    congrArg Subtype.val (Θ.apply_symm_apply _)
  have hgb : ∀ x, g (base x) ≠ 0 := fun x h => (base x).2 ((C.zero_iff _).1 h)
  have hUb : ∀ x, x.1.1.2 ^ (n : ℤ) = Complex.circleArg (g (base x)) := fun x => by
    rw [← x.1.2, ← hbase, hUΘ]
  let root : ↥(tubeCore τ)ᶜ → ℂ := fun x =>
    ((‖g (base x)‖ ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) * (x.1.1.2 : ℂ)
  have hroot : ∀ x, root x ^ n = g (base x) := fun x => by
    rw [mul_pow, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow (norm_nonneg _) hn,
      ← Circle.coe_pow, ← zpow_natCast, hUb, Complex.norm_mul_circleArg]
  have he : IsClosedEmbedding fun m : M => (p m, ξ m) :=
    (hc.1.continuous.prodMk ξ.continuous).isClosedEmbedding hinj
  let e := he.isEmbedding.toHomeomorph
  have hr : ∀ x, ((base x : Sphere₃), root x) ∈ range fun m : M => (p m, ξ m) := fun x =>
    (hsurj (base x : Sphere₃) (root x) (hroot x)).imp fun m hm => Prod.ext hm.1 hm.2
  have hsnd : Continuous fun z : X => z.1.2 := continuous_snd.comp continuous_subtype_val
  have hrc : Continuous fun x => ((base x : Sphere₃), root x) :=
    (continuous_subtype_val.comp base.continuous).prodMk ((Complex.continuous_ofReal.comp
      (((hg.continuous.comp (continuous_subtype_val.comp base.continuous)).norm).rpow_const
        fun x => Or.inr (by positivity))).mul (continuous_subtype_val.comp (hsnd.comp
          (continuous_subtype_val (p := fun z : X => z ∈ (tubeCore τ)ᶜ)))))
  let pre₀ : ↥(tubeCore τ)ᶜ → M := fun x => e.symm ⟨_, hr x⟩
  have hpre₀ : ∀ x, p (pre₀ x) = base x ∧ ξ (pre₀ x) = root x := fun x =>
    Prod.ext_iff.1 (congrArg Subtype.val (e.apply_symm_apply ⟨_, hr x⟩))
  have hpreK : ∀ x, pre₀ x ∈ (p ⁻¹' K.carrier)ᶜ := fun x h =>
    (base x).2 ((hpre₀ x).1 ▸ h)
  let pre : C(↥(tubeCore τ)ᶜ, ↥((p ⁻¹' K.carrier)ᶜ)) :=
    ⟨fun x => ⟨pre₀ x, hpreK x⟩, (e.symm.continuous.comp (hrc.subtype_mk hr)).subtype_mk hpreK⟩
  have hprev : ∀ x, Complex.circleArg (ξ (pre x : M)) = x.1.1.2 := fun x => by
    show Complex.circleArg (ξ (pre₀ x)) = _
    rw [(hpre₀ x).2]
    exact Complex.circleArg_ofReal_mul_coe (Real.rpow_pos_of_pos (norm_pos_iff.2 (hgb x)) _) _
  have hpre : Bijective pre := by
    refine ⟨fun x y h => ?_, fun m => ?_⟩
    · have h' : pre₀ x = pre₀ y := congrArg Subtype.val h
      refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
      · rw [← hbase, ← hbase, show base x = base y from
          Subtype.ext ((hpre₀ x).1.symm.trans ((congrArg p h').trans (hpre₀ y).1))]
      · rw [← hprev, ← hprev, h]
    · let x : X := ⟨((Θ (hc.coverMap m) : T.ZeroSurgerySpace), Complex.circleArg (ξ (m : M))), by
        rw [zpow_natCast, hdir _ (hne m), hUΘ]
        rfl⟩
      have hx : x ∈ (tubeCore τ)ᶜ := fun ⟨v, hv⟩ => (Θ (hc.coverMap m)).2 (by
        rw [show (Θ (hc.coverMap m) : T.ZeroSurgerySpace) = (τ (0, v)).1.1 from
          congrArg (fun z : X => z.1.1) hv.symm]
        exact (newTorus_mem_range_newCore_iff T _).2
          OpenPartialHomeomorph.univUnitBall_apply_zero)
      refine ⟨⟨x, hx⟩, Subtype.ext (hinj ?_)⟩
      have hb : base ⟨x, hx⟩ = hc.coverMap m := Θ.injective (Subtype.ext (hbase ⟨x, hx⟩))
      show (p (pre₀ _), ξ (pre₀ _)) = (p (m : M), ξ (m : M))
      rw [(hpre₀ _).1, (hpre₀ _).2, hb]
      refine Prod.ext rfl ?_
      show ((‖g (base ⟨x, hx⟩)‖ ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) * (Complex.circleArg (ξ (m : M)) : ℂ) = _
      rw [hb, show g (hc.coverMap m : Sphere₃) = ξ (m : M) ^ n from (hξ m).symm, norm_pow,
        Real.pow_rpow_inv_natCast (norm_nonneg _) hn, Complex.norm_mul_circleArg]
  -- polar coordinates
  let P : C(I × Circle × Circle, Sphere₃) :=
    ⟨fun q => T.circleTubeMap
        (q.2.1, (Knot.ConicalTube.CutFunction.squeeze q.1 : ℂ) * (q.2.2 : ℂ) ^ n),
      T.circleTubeMap.continuous.comp ((by fun_prop : Continuous fun q : I × Circle × Circle =>
        q.2.1).prodMk ((Complex.continuous_ofReal.comp
          (Knot.ConicalTube.CutFunction.continuous_squeeze.comp
            (continuous_subtype_val.comp continuous_fst))).mul
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).pow n)))⟩
  have hP0 : ∀ u v, P (0, u, v) = p (ν (u, 0)) := fun u v => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    rw [hν.2.1 t, ← T.core]
    simp [P, Knot.ConicalTube.CutFunction.squeeze, T.circleTubeMap_exp]
  have hsq : ∀ s : I, 0 < (s : ℝ) → 0 < Knot.ConicalTube.CutFunction.squeeze s := fun s hs =>
    mul_pos hs (by positivity)
  have hPτ : ∀ (s : I) (u v : Circle), 0 < (s : ℝ) → ∀ x : ↥(tubeCore τ)ᶜ,
      (x : X) = τ ((s : ℝ) • (u : ℂ), v) → (base x : Sphere₃) = P (s, u, v) := by
    intro s u v hs x hx
    set sq : ℝ := Knot.ConicalTube.CutFunction.squeeze (s : ℝ)
    set q : closedBall (0 : ℂ) 1 × Circle := ((j ((s : ℝ) • (u : ℂ), v)).1, v ^ (n : ℤ))
    have hsqu : (q.1 : ℂ) = (sq : ℂ) * (u : ℂ) := by
      show OpenPartialHomeomorph.univUnitBall ((s : ℝ) • (u : ℂ)) = _
      rw [OpenPartialHomeomorph.univUnitBall_apply, norm_smul, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg s.2.1, smul_smul, Complex.real_smul]
      simp [sq, Knot.ConicalTube.CutFunction.squeeze, mul_comm]
    have hPq : tubePoint T q = P (s, u, v) := by
      rw [tubePoint, hsqu, Complex.circleArg_ofReal_mul_coe (hsq s hs), norm_mul, Circle.norm_coe,
        mul_one, Complex.norm_real, Real.norm_of_nonneg (hsq s hs).le]
      simp [P, q, Complex.real_smul]
    have hq : tubePoint T q ∈ K.carrierᶜ :=
      tubePoint_notMem_carrier T (hsqu ▸ mul_ne_zero
        (Complex.ofReal_ne_zero.2 (hsq s hs).ne') (Circle.coe_ne_zero u))
    rw [show base x = ⟨_, hq⟩ from Θ.injective (Subtype.ext (((hbase x).trans
      (congrArg (fun z : X => z.1.1) hx)).trans (hΘN q hq).symm))]
    exact hPq
  have hPv : ∀ (s : I) (u v : Circle), 0 < (s : ℝ) →
      Complex.circleArg (g (P (s, u, v))) = v ^ n := fun s u v hs => by
    have hn1 : ‖(Knot.ConicalTube.CutFunction.squeeze (s : ℝ) : ℂ) * (v : ℂ) ^ n‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hsq s hs).le]
      exact (Knot.ConicalTube.CutFunction.squeeze_mem s).2
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    show Complex.circleArg (C.g (T.circleTubeMap (Circle.exp t, _) : EuclideanSpace ℝ (Fin 4))) = _
    rw [T.circleTubeMap_exp, hgT _ _ hn1, ← Circle.coe_pow,
      Complex.circleArg_ofReal_mul_coe (hsq s hs)]
  obtain ⟨H, k, hk, hH⟩ := exists_homeomorph_of_rootTube hn hc hν hψ hf hg C.zero_iff hgd hξ hinj
    hτ pre hpre P hP0 hPv fun s u v hs x hx =>
      ⟨((hpre₀ x).1).trans (hPτ s u v hs x hx), by rw [hprev, hx]; rfl⟩
  let fstX : C(X, T.ZeroSurgerySpace) :=
    ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  let sndX : C(X, Circle) := ⟨fun z => z.1.2, continuous_snd.comp continuous_subtype_val⟩
  refine ⟨U, ⟨fun y => (Θ y : T.ZeroSurgerySpace), continuous_subtype_val.comp Θ.continuous⟩,
    fstX.comp (H : C(N, X)), sndX.comp (H : C(N, X)), hUN, hΘS, hΘN,
    hproj.comp_homeomorph H, fun a => ((zpow_natCast _ n).symm.trans (H a).2.symm :),
    fun a b h => H.injective (Subtype.ext h), fun m v hv => ⟨H.symm ⟨(m, v), by
      rw [zpow_natCast]; exact hv.symm⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact congrArg (fun z : X => z.1.1) (H.apply_symm_apply _)
  · exact congrArg (fun z : X => z.1.2) (H.apply_symm_apply _)
  · rw [show (⟨fun y => (Θ y : T.ZeroSurgerySpace), continuous_subtype_val.comp Θ.continuous⟩ :
        C(↥(K.carrier)ᶜ, T.ZeroSurgerySpace)).comp hc.coverMap =
      fstX.comp ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(tubeCore τ)ᶜ, X)).comp k) from
      ContinuousMap.ext fun m => ?_]
    · exact (ContinuousMap.Homotopic.refl fstX).comp hH.symm
    · have e0 : p (pre₀ (k m)) = p m :=
        congrArg (fun z : ↥((p ⁻¹' K.carrier)ᶜ) => p z.1) (hk m)
      have e1 : base (k m) = hc.coverMap m := Subtype.ext (((hpre₀ (k m)).1).symm.trans e0)
      show (Θ (hc.coverMap m) : T.ZeroSurgerySpace) = _
      rw [← e1]
      exact hbase (k m)
  · let A : C(↥((p ⁻¹' K.carrier)ᶜ), Circle) :=
      sndX.comp ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(tubeCore τ)ᶜ, X)).comp k)
    have hA : ∀ m, A m = Complex.circleArg (ξ (m : M)) := fun m => by
      show (k m).1.1.2 = _
      rw [← hprev, hk]
    have h1 : ((sndX.comp (H : C(N, X))).comp f).Homotopic A :=
      (ContinuousMap.Homotopic.refl sndX).comp hH.symm
    rw [hν.chainClass_chainImage_eq f hγ, hν.meridianCurve_eq,
      integralH1.map_eq_of_homotopic (hν.homotopic_roundCurve _ ⟨2⁻¹, by norm_num, by norm_num⟩),
      ← integralH1.map_comp_apply, integralH1.map_eq_of_homotopic h1,
      ← integralH1.map_comp_apply, circleHomologyOneEquiv_map_circleGenerator]
    exact isUnit_degree_rootDirection hn hc hν hg C.zero_iff hgd hξ hinj A hA

end FarTopology.CG
