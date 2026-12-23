/-
The group of the side above the middle level.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.SimplyConnectedUnion
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SidePieces
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The side above the middle level

The part of Seifert blocks above the middle level is the union of the two pieces about the upper
cores and a band across the imaginary axis that is star-shaped in coordinates and meets each piece
in a star-shaped part. So its group is free on two loops round the two cores.

## Main results

* `Manifold3.exists_freeBasis_of_coprod`: a free product of two infinite cyclic groups is free.
* `Manifold3.exists_freeBasis_of_isOpen_union`: two homotopy circles joined by a band.
* `Manifold3.SeifertBlocks.exists_freeBasis_upperSide`: the side above the middle level.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Complex FundamentalGroup
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3

/-- A free product of two infinite cyclic groups is free on the two generators. -/
theorem exists_freeBasis_of_coprod {A B G : Type*} [Group A] [Group B] [Group G]
    (e : Monoid.Coprod A B ≃* G) {a : A} {b : B} (ha : Bijective fun n : ℤ => a ^ n)
    (hb : Bijective fun n : ℤ => b ^ n) :
    ∃ f : G ≃* FreeGroup (Fin 2),
      f.symm (.of 0) = e (.inl a) ∧ f.symm (.of 1) = e (.inr b) := by
  have hA : Bijective (zpowersHom A a) := ha.comp Multiplicative.toAdd.bijective
  have hB : Bijective (zpowersHom B b) := hb.comp Multiplicative.toAdd.bijective
  let F : Monoid.Coprod A B →* FreeGroup (Fin 2) := Monoid.Coprod.lift
    ((zpowersHom _ (FreeGroup.of 0)).comp (MulEquiv.ofBijective _ hA).symm.toMonoidHom)
    ((zpowersHom _ (FreeGroup.of 1)).comp (MulEquiv.ofBijective _ hB).symm.toMonoidHom)
  let Γ : FreeGroup (Fin 2) →* Monoid.Coprod A B :=
    FreeGroup.lift ![Monoid.Coprod.inl a, Monoid.Coprod.inr b]
  have hFa : F (.inl a) = FreeGroup.of 0 := by
    have : (MulEquiv.ofBijective _ hA).symm a = Multiplicative.ofAdd (1 : ℤ) :=
      (MulEquiv.ofBijective _ hA).symm_apply_eq.2 (by simp [MulEquiv.ofBijective_apply])
    simp [F, this]
  have hFb : F (.inr b) = FreeGroup.of 1 := by
    have : (MulEquiv.ofBijective _ hB).symm b = Multiplicative.ofAdd (1 : ℤ) :=
      (MulEquiv.ofBijective _ hB).symm_apply_eq.2 (by simp [MulEquiv.ofBijective_apply])
    simp [F, this]
  have h1 : Γ.comp F = MonoidHom.id _ := by
    refine Monoid.Coprod.hom_ext (MonoidHom.ext fun x => ?_) (MonoidHom.ext fun x => ?_)
    · obtain ⟨n, rfl⟩ := ha.2 x
      simp [map_zpow, hFa, Γ]
    · obtain ⟨n, rfl⟩ := hb.2 x
      simp [map_zpow, hFb, Γ]
  have h2 : F.comp Γ = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by
    fin_cases i <;> simp [Γ, hFa, hFb]
  refine ⟨e.symm.trans (MonoidHom.toMulEquiv F Γ h1 h2), ?_, ?_⟩ <;>
    simp [Γ, MonoidHom.toMulEquiv]

/-- A map of the circle that is bijective on groups gives, at every base point, a generator round
it. -/
theorem exists_generator_representsLoop {P : Type*} [TopologicalSpace P] [PathConnectedSpace P]
    (j : C(Circle, P)) (hj : Bijective (FundamentalGroup.map j 1)) (x : P) :
    ∃ g : FundamentalGroup P x, (Bijective fun n : ℤ => g ^ n) ∧ RepresentsLoop g j := by
  let q : Path (j 1) x := PathConnectedSpace.somePath _ _
  refine ⟨fundamentalGroupMulEquivOfPath q (circleClass j), ?_,
    (representsLoop_mulEquivOfPath_iff q).2 (representsLoop_circleClass j)⟩
  let E : Multiplicative ℤ ≃* FundamentalGroup P (j 1) :=
    (_root_.Circle.fundamentalGroupEquiv (1 : Circle)).symm.trans (MulEquiv.ofBijective _ hj)
  have hE : E (Multiplicative.ofAdd (1 : ℤ)) = circleClass j := by
    show FundamentalGroup.map j 1 ((_root_.Circle.fundamentalGroupEquiv (1 : Circle)).symm
      (Multiplicative.ofAdd (1 : ℤ))) = _
    rw [show (_root_.Circle.fundamentalGroupEquiv (1 : Circle)).symm
        (Multiplicative.ofAdd (1 : ℤ)) =
        circleClass (ContinuousMap.id Circle) from (MulEquiv.symm_apply_eq _).2
          _root_.Circle.fundamentalGroupEquiv_circleClass_id.symm]
    rfl
  have hb : (fun n : ℤ => fundamentalGroupMulEquivOfPath q (circleClass j) ^ n) =
      fun n : ℤ => (E.trans (fundamentalGroupMulEquivOfPath q)) (Multiplicative.ofAdd n) :=
    funext fun n => by
      rw [← hE, ← map_zpow, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
      rfl
  rw [hb]
  exact (E.trans (fundamentalGroupMulEquivOfPath q)).bijective.comp
    Multiplicative.ofAdd.bijective

/-- A homotopy equivalence from the circle is bijective on groups and its target is path
connected. -/
theorem bijective_map_of_homotopyEquiv_circle {P : Type*} [TopologicalSpace P]
    (E : ContinuousMap.HomotopyEquiv Circle P) :
    Bijective (FundamentalGroup.map E.toFun 1) ∧ PathConnectedSpace P := by
  have h : (FundamentalGroup.map E.toFun 1 : _ → _) =
      mulEquivOfHomotopyEquiv E (1 : Circle) := funext fun g => by
    induction g using Quotient.inductionOn with
    | _ γ => rfl
  refine ⟨h ▸ (mulEquivOfHomotopyEquiv E (1 : Circle)).bijective, ?_⟩
  obtain ⟨H⟩ := E.right_inv
  refine ⟨⟨E.toFun 1⟩, fun x y => ?_⟩
  have hj : ∀ z : P, Joined z (E.toFun (E.invFun z)) := fun z =>
    ⟨((H.evalAt z).symm).cast (by simp) (by simp)⟩
  exact (hj x).trans (((PathConnectedSpace.joined (E.invFun x) (E.invFun y)).map
    E.toFun.continuous).trans (hj y).symm)

/-- **Two homotopy circles joined by a band.** A space is free on two loops if it is the union of
two disjoint open sets, homotopy equivalent to the circle, and an open set that is simply
connected and meets each in a simply connected set. -/
theorem exists_freeBasis_of_isOpen_union {X : Type*} [TopologicalSpace X] {P Q V : Set X}
    (hP : IsOpen P) (hQ : IsOpen Q) (hV : IsOpen V) (hcov : P ∪ V ∪ Q = univ)
    (hPQ : Disjoint P Q) (hVs : IsSimplyConnected V) (hPV : IsSimplyConnected (P ∩ V))
    (hQV : IsSimplyConnected (Q ∩ V)) (j : ContinuousMap.HomotopyEquiv Circle P)
    (k : ContinuousMap.HomotopyEquiv Circle Q) :
    IsPathConnected (univ : Set X) ∧ ∀ x : X, ∃ f : FundamentalGroup X x ≃* FreeGroup (Fin 2),
      RepresentsLoop (f.symm (.of 0)) ((⟨Subtype.val, continuous_subtype_val⟩ : C(P, X)).comp
        j.toFun) ∧
      RepresentsLoop (f.symm (.of 1)) ((⟨Subtype.val, continuous_subtype_val⟩ : C(Q, X)).comp
        k.toFun) := by
  obtain ⟨hj, hjc⟩ := bijective_map_of_homotopyEquiv_circle j
  obtain ⟨hk, hkc⟩ := bijective_map_of_homotopyEquiv_circle k
  obtain ⟨hiff, hbij⟩ := isPathConnected_union_iff_and_bijective_map_inclusion hP hV hVs hPV
  have hPc : IsPathConnected P := isPathConnected_iff_pathConnectedSpace.2 hjc
  have hUc : IsPathConnected (P ∪ V) := hiff.2 hPc
  have hQc : IsPathConnected Q := isPathConnected_iff_pathConnectedSpace.2 hkc
  have hint : (P ∪ V) ∩ Q = Q ∩ V := by
    rw [union_inter_distrib_right, hPQ.inter_eq, empty_union, inter_comm]
  have hWc : IsSimplyConnected ((P ∪ V) ∩ Q) := hint ▸ hQV
  obtain ⟨x₀, hx₀U, hx₀Q⟩ := hWc.nonempty
  have : SimplyConnectedSpace ↥((P ∪ V) ∩ Q) := hWc
  obtain ⟨e, heU, heQ⟩ := exists_coprod_mulEquiv_of_isOpen_union (hP.union hV) hQ hcov hUc hQc
    hWc.isPathConnected hx₀U hx₀Q inferInstance
  have := isPathConnected_iff_pathConnectedSpace.1 hUc
  let j' : C(Circle, ↥(P ∪ V)) := (ContinuousMap.inclusion subset_union_left).comp j.toFun
  have hj' : Bijective (FundamentalGroup.map j' 1) := by
    have h : (FundamentalGroup.map j' 1 : _ → _) = FundamentalGroup.map
        (ContinuousMap.inclusion (subset_union_left : P ⊆ P ∪ V)) (j.toFun 1) ∘
          FundamentalGroup.map j.toFun 1 := funext fun g => map_comp_apply _ _ _ g
    rw [h]
    exact (hbij hPc _).comp hj
  obtain ⟨a, ha, haj⟩ := exists_generator_representsLoop j' hj' ⟨x₀, hx₀U⟩
  obtain ⟨b, hb, hbk⟩ := exists_generator_representsLoop k.toFun hk ⟨x₀, hx₀Q⟩
  obtain ⟨f, hf0, hf1⟩ := exists_freeBasis_of_coprod e ha hb
  have h0 : RepresentsLoop (f.symm (.of 0)) ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(P, X)).comp j.toFun) := by
    rw [hf0, show e (.inl a) = _ from DFunLike.congr_fun heU a]
    exact haj.map ⟨Subtype.val, continuous_subtype_val⟩
  have h1 : RepresentsLoop (f.symm (.of 1)) ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(Q, X)).comp k.toFun) := by
    rw [hf1, show e (.inr b) = _ from DFunLike.congr_fun heQ b]
    exact hbk.map ⟨Subtype.val, continuous_subtype_val⟩
  have hX : IsPathConnected (univ : Set X) := hcov ▸ hUc.union hQc ⟨x₀, hx₀U, hx₀Q⟩
  have : PathConnectedSpace X := pathConnectedSpace_iff_univ.2 hX
  refine ⟨hX, fun x => ?_⟩
  let q : Path x₀ x := PathConnectedSpace.somePath _ _
  exact ⟨(fundamentalGroupMulEquivOfPath q).symm.trans f,
    (representsLoop_mulEquivOfPath_iff q).2 h0, (representsLoop_mulEquivOfPath_iff q).2 h1⟩

/-- A set of `Y` inside `A`, seen in `A`. -/
def homeomorphPreimageVal {Y : Type*} [TopologicalSpace Y] {A P : Set Y} (h : P ⊆ A) :
    P ≃ₜ ↥(Subtype.val ⁻¹' P : Set A) where
  toFun y := ⟨⟨y.1, h y.2⟩, y.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- A set simply connected in the space is so in a set containing it. -/
theorem isSimplyConnected_preimage_val {Y : Type*} [TopologicalSpace Y] {A P : Set Y}
    (h : P ⊆ A) (hP : IsSimplyConnected P) :
    IsSimplyConnected (Subtype.val ⁻¹' P : Set A) := by
  have : SimplyConnectedSpace P := hP
  exact (homeomorphPreimageVal h).symm.toHomotopyEquiv.simplyConnectedSpace

namespace SeifertBlocks

open SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ}

/-- An open set of coordinates is homeomorphic to its image. -/
theorem exists_homeomorph_image_sidePoint {A : Set (Circle × ℂ)} (hA : IsOpen A)
    (hAd : A ⊆ univ ×ˢ coordDomain) :
    ∃ e : A ≃ₜ ↥(B.sidePoint '' A), ∀ p, (e p : M) = B.sidePoint p := by
  let f : A → M := fun p => B.sidePoint p
  have hf : IsOpenEmbedding f := .of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.1 (B.continuousOn_sidePoint.mono hAd))
    (fun p q h => Subtype.ext ((B.injOn_sidePoint.mono hAd) p.2 q.2 h)) fun O hO => by
      rw [show f '' O = B.sidePoint '' (Subtype.val '' O) from (image_image _ _ _).symm]
      exact B.isOpen_image_sidePoint (hA.isOpenMap_subtype_val O hO)
        ((Subtype.coe_image_subset _ _).trans hAd)
  exact ⟨hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (image_eq_range _ _).symm),
    fun p => rfl⟩

/-- A star-shaped set of angle and plane coordinates has a simply connected image. -/
theorem isSimplyConnected_image_of_starConvex {D : Set (ℝ × ℝ × ℝ)} {x₀ : ℝ × ℝ × ℝ}
    (hD : StarConvex ℝ x₀ D) (hne : D.Nonempty) (hφ : ∀ q ∈ D, q.1 ∈ Ioo (-π) π) {c₀ : Circle}
    {A : Set (Circle × ℂ)} (hA : IsOpen A) (hAd : A ⊆ univ ×ˢ coordDomain)
    (hAD : A = (fun q : ℝ × ℝ × ℝ => (c₀ * Circle.exp q.1, (⟨q.2.1, q.2.2⟩ : ℂ))) '' D) :
    IsSimplyConnected (B.sidePoint '' A) := by
  have : ContractibleSpace D := hD.contractibleSpace hne
  obtain ⟨e, -⟩ := B.exists_homeomorph_image_sidePoint hA hAd
  have hmem : ∀ p : A, (arg ((c₀⁻¹ * p.1.1 : Circle) : ℂ), p.1.2.re, p.1.2.im) ∈ D ∧
      ((c₀⁻¹ * p.1.1 : Circle) : ℂ) ∈ slitPlane := by
    rintro ⟨p, hp⟩
    rw [hAD] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := hφ q hq
    simp only [inv_mul_cancel_left]
    rw [Circle.arg_exp h1 h2.le]
    exact ⟨hq, mem_slitPlane_iff_arg.2 ⟨by rw [Circle.arg_exp h1 h2.le]; exact h2.ne,
      Circle.coe_ne_zero _⟩⟩
  have hc : Continuous fun p : A => ((c₀⁻¹ * p.1.1 : Circle) : ℂ) :=
    continuous_subtype_val.comp
      (continuous_const.mul (continuous_fst.comp continuous_subtype_val))
  let f : D → Circle × ℂ := fun q => (c₀ * Circle.exp q.1.1, ⟨q.1.2.1, q.1.2.2⟩)
  have hf : Continuous f := (continuous_const.mul (Circle.exp.continuous.comp
      (continuous_fst.comp continuous_subtype_val))).prodMk
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.comp continuous_subtype_val))
  let d : D ≃ₜ A :=
    { toFun := fun q => ⟨f q, hAD ▸ mem_image_of_mem _ q.2⟩
      invFun := fun p => ⟨_, (hmem p).1⟩
      left_inv := fun q => by
        obtain ⟨h1, h2⟩ := hφ q q.2
        refine Subtype.ext (Prod.ext ?_ rfl)
        show arg ((c₀⁻¹ * (c₀ * Circle.exp q.1.1) : Circle) : ℂ) = _
        rw [inv_mul_cancel_left, Circle.arg_exp h1 h2.le]
      right_inv := fun p => Subtype.ext (Prod.ext (by
        show c₀ * Circle.exp (arg ((c₀⁻¹ * p.1.1 : Circle) : ℂ)) = p.1.1
        rw [Circle.exp_arg, mul_inv_cancel_left]) rfl)
      continuous_toFun := Continuous.subtype_mk hf _
      continuous_invFun := Continuous.subtype_mk ((continuous_iff_continuousAt.2 fun p =>
        ((continuousAt_arg (hmem p).2).comp
          (f := fun p : A => ((c₀⁻¹ * p.1.1 : Circle) : ℂ)) hc.continuousAt)).prodMk
            ((continuous_re.comp (continuous_snd.comp continuous_subtype_val)).prodMk
              (continuous_im.comp (continuous_snd.comp continuous_subtype_val)))) _ }
  exact (d.trans e).symm.toHomotopyEquiv.simplyConnectedSpace

/-- The band across the imaginary axis, in coordinates. -/
def upperBand (ε : ℝ) : Set (Circle × ℂ) :=
  {p | |p.2.re| < 1 / 50 ∧ 1 + p.2.im ^ 2 < Real.exp (ε * (p.1 : ℂ).re)}

theorem isOpen_upperBand (ε : ℝ) : IsOpen (upperBand ε) :=
  (isOpen_lt (continuous_re.comp continuous_snd).abs continuous_const).inter
    (isOpen_lt (continuous_const.add ((continuous_im.comp continuous_snd).pow 2))
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_re.comp (continuous_subtype_val.comp continuous_fst)))))

theorem upperBand_subset (hε : 0 < ε) (hε' : ε ≤ 1 / 1000) :
    upperBand ε ⊆ upperRegion (Sweep.profile ε) ∩ univ ×ˢ coordDomain := by
  rintro ⟨c, s⟩ ⟨hx, hy⟩
  have h := (profile_band hε hε' (c := c) (x := s.re) (y := s.im)).1 hx.le hy
  refine ⟨h, mem_univ _, mem_coordDomain_iff.2 ⟨fun e => ?_, ?_⟩⟩
  · have h1 : (1 - s ^ 2).re = 0 := by rw [e]; rfl
    simp [sq] at h1
    nlinarith [mul_self_nonneg s.im, abs_mul_abs_self s.re, abs_nonneg s.re]
  · have hc := (abs_le.1 ((abs_re_le_norm (c : ℂ)).trans (le_of_eq (Circle.norm_coe c)))).2
    have h2 := (Real.exp_le_exp.2 (show ε * (c : ℂ).re ≤ 1 / 4 by nlinarith)).trans_lt
      ((Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0:ℝ) < 1 / 4) (by norm_num)).trans
        (by norm_num : (1 : ℝ) / (1 - 1 / 4) < 2))
    have hn : ‖s‖ ^ 2 ≤ 2 := by
      rw [Complex.sq_norm, normSq_apply]
      nlinarith [abs_mul_abs_self s.re, abs_nonneg s.re]
    nlinarith [norm_saddlePoint_le s, norm_nonneg s]

/-- The band and its halves are simply connected. -/
theorem isSimplyConnected_upperBand (hε : 0 < ε) (hε' : ε ≤ 1 / 1000) :
    IsSimplyConnected (B.sidePoint '' upperBand ε) ∧ ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      IsSimplyConnected (B.sidePoint '' (upperBand ε ∩ {p | 0 < σ * p.2.re})) := by
  have key : ∀ (x₀ : ℝ) (T : Set ℝ), T ⊆ Ioo (-(1 / 50)) (1 / 50) → x₀ ∈ T → Convex ℝ T →
      IsOpen T → IsSimplyConnected (B.sidePoint '' (upperBand ε ∩ {p | p.2.re ∈ T})) := by
    intro x₀ T hT hx₀ hconv hTo
    refine B.isSimplyConnected_image_of_starConvex
      (D := {q | q.1 ∈ Ioo (-π) π ∧ q.2.1 ∈ T ∧
        1 + q.2.2 ^ 2 < Real.exp (ε * Real.cos q.1)}) (x₀ := (0, x₀, 0)) ?_
      ⟨(0, x₀, 0), ⟨by linarith [Real.pi_pos], Real.pi_pos⟩, hx₀, by simpa using hε⟩
      (fun q hq => hq.1) (c₀ := 1) ((isOpen_upperBand ε).inter
        (hTo.preimage (continuous_re.comp continuous_snd)))
      (fun p hp => (upperBand_subset hε hε' hp.1).2) ?_
    · rintro ⟨φ, x, y⟩ ⟨hφ, hx, hy⟩ u v hu hv huv
      have hvφ : |v * φ| ≤ |φ| := by
        rw [abs_mul, abs_of_nonneg hv]
        exact mul_le_of_le_one_left (abs_nonneg φ) (by linarith)
      have hφπ : |φ| ≤ π := (abs_le.2 ⟨hφ.1.le, hφ.2.le⟩)
      have hcos : Real.cos φ ≤ Real.cos (v * φ) := by
        rw [← Real.cos_abs φ, ← Real.cos_abs (v * φ)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hφπ hvφ
      refine ⟨?_, ?_, ?_⟩
      · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, zero_add]
        exact abs_lt.1 (hvφ.trans_lt (abs_lt.2 hφ))
      · simpa using hconv hx₀ hx hu hv huv
      · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, zero_add]
        calc 1 + (v * y) ^ 2 ≤ 1 + y ^ 2 := by
              have : v ^ 2 ≤ 1 := by nlinarith
              nlinarith [sq_nonneg y]
          _ < Real.exp (ε * Real.cos φ) := hy
          _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hcos hε.le)
    · ext ⟨c, s⟩
      constructor
      · rintro ⟨⟨hx, hy⟩, hs⟩
        have hc : 0 < (c : ℂ).re := pos_of_mul_pos_right (Real.exp_lt_exp.1
          (Real.exp_zero.le.trans_lt (by nlinarith [sq_nonneg s.im]))) hε.le
        have harg : arg (c : ℂ) ≠ π := fun e => by
          have := (arg_eq_pi_iff.1 e).1
          linarith
        refine ⟨(arg (c : ℂ), s.re, s.im), ⟨⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) harg⟩,
          hs, ?_⟩, Prod.ext (by simp [Circle.exp_arg]) rfl⟩
        rwa [Complex.cos_arg (Circle.coe_ne_zero c), Circle.norm_coe, div_one]
      · rintro ⟨⟨φ, x, y⟩, ⟨hφ, hx, hy⟩, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        refine ⟨⟨abs_lt.2 (hT hx), ?_⟩, hx⟩
        simpa [Circle.coe_exp, exp_ofReal_mul_I_re] using hy
  refine ⟨?_, fun σ hσ => ?_⟩
  · convert key 0 _ subset_rfl ⟨by norm_num, by norm_num⟩ (convex_Ioo _ _) isOpen_Ioo using 2
    exact (inter_eq_left.2 fun p hp => abs_lt.1 hp.1).symm
  · rcases hσ with rfl | rfl
    · convert key (1 / 100) (Ioo 0 (1 / 50)) (Ioo_subset_Ioo_left (by norm_num))
        ⟨by norm_num, by norm_num⟩ (convex_Ioo _ _) isOpen_Ioo using 2
      ext p
      exact ⟨fun h => ⟨h.1, by simpa using h.2, (abs_lt.1 h.1.1).2⟩,
        fun h => ⟨h.1, by simpa using h.2.1⟩⟩
    · convert key (-(1 / 100)) (Ioo (-(1 / 50)) 0) (Ioo_subset_Ioo_right (by norm_num))
        ⟨by norm_num, by norm_num⟩ (convex_Ioo _ _) isOpen_Ioo using 2
      ext p
      exact ⟨fun h => ⟨h.1, (abs_lt.1 h.1.1).1, by simpa using h.2⟩,
        fun h => ⟨h.1, by simpa using h.2.2⟩⟩

/-- The values of the height at the cores lie outside the band of the saddles. -/
theorem height_core_side (ε : ℝ) (i : Fin 3) (c : Circle) :
    if i = 0 then B.height ε (B.openTorus i (0, c)) < Sweep.potential Sweep.saddle
    else Sweep.potential Sweep.saddle < B.height ε (B.openTorus i (0, c)) := by
  obtain ⟨h1, h5⟩ := Sweep.potential_saddle_mem
  rw [B.openTorus_zero, B.height_core]
  fin_cases i <;> simp [coreValue] <;> linarith

/-- **The side above the middle level** is covered by the two pieces and the band. -/
theorem upperSide_eq (hε : 0 < ε) (hε' : ε ≤ 1 / 1000) :
    B.pieceSet 1 (upperHalf ε (-1)) ∪ B.sidePoint '' upperBand ε ∪
        B.pieceSet 2 (upperHalf ε 1) =
      {y | Sweep.potential Sweep.saddle < B.height ε y} := by
  set U := {y | Sweep.potential Sweep.saddle < B.height ε y}
  set P := B.pieceSet 1 (upperHalf ε (-1))
  set Q := B.pieceSet 2 (upperHalf ε 1)
  set V := B.sidePoint '' upperBand ε
  have hside : ∀ (p : Circle × ℂ), p.2 ∈ coordDomain →
      (B.sidePoint p ∈ U ↔ p ∈ upperRegion (Sweep.profile ε)) := fun p hp =>
    (B.height_sidePoint_iff hε hε' hp).1
  refine Subset.antisymm (union_subset (union_subset ?_ ?_) ?_) fun x hx => ?_
  case refine_2 =>
    rintro _ ⟨p, hp, rfl⟩
    exact (hside p (upperBand_subset hε hε' hp).2.2).2 (upperBand_subset hε hε' hp).1
  case refine_4 =>
    rcases B.exists_sidePoint_eq x with ⟨⟨c, s⟩, hp, rfl⟩ | ⟨i, t, rfl⟩
    · have hu := (hside _ hp).1 hx
      rcases lt_trichotomy s.re 0 with h | h | h
      · exact Or.inl (Or.inl (Or.inr ⟨_, ⟨hu, hp, by simpa using h⟩, rfl⟩))
      · obtain ⟨-, -, hy⟩ := (profile_seam hε hε').1 hu h
        exact Or.inl (Or.inr ⟨_, ⟨by simp [h], hy⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, ⟨hu, hp, by simpa using h⟩, rfl⟩)
    · have hcore : B.openTorus i (0, Circle.exp t) = B.torus i (t, 0) := B.openTorus_exp i 0 t
      have h := B.height_core_side ε i (Circle.exp t)
      rw [hcore] at h
      fin_cases i
      · exact absurd hx (not_lt.2 (le_of_lt (by simpa using h)))
      · exact Or.inl (Or.inl (Or.inl ⟨Circle.exp t, hcore⟩))
      · exact Or.inr (Or.inl ⟨Circle.exp t, hcore⟩)
  all_goals
    rintro _ (⟨c, rfl⟩ | ⟨p, ⟨hp, hpd, -⟩, rfl⟩)
    · have h1 := B.height_core_side ε 1 c
      have h2 := B.height_core_side ε 2 c
      rw [if_neg (by decide)] at h1 h2
      first | exact h1 | exact h2
    · exact (hside p hpd).2 hp

/-- A piece meets the band in one of its halves. -/
theorem pieceSet_inter_upperBand (hε : 0 < ε) (hε' : ε ≤ 1 / 1000) (i : Fin 3) (σ : ℝ) :
    B.pieceSet i (upperHalf ε σ) ∩ B.sidePoint '' upperBand ε =
      B.sidePoint '' (upperBand ε ∩ {p | 0 < σ * p.2.re}) := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨⟨c, rfl⟩ | ⟨p, hp, rfl⟩, q, hq, he⟩
    · exact absurd he (B.sidePoint_ne_core (upperBand_subset hε hε' hq).2.2 i _)
    · obtain rfl := B.injOn_sidePoint (upperBand_subset hε hε' hq).2 ⟨mem_univ _, hp.2.1⟩ he
      exact ⟨q, ⟨hq, hp.2.2⟩, rfl⟩
  · rintro _ ⟨p, ⟨hp, hσ⟩, rfl⟩
    obtain ⟨h1, -, h2⟩ := upperBand_subset hε hε' hp
    exact ⟨Or.inr ⟨p, ⟨h1, h2, hσ⟩, rfl⟩, mem_image_of_mem _ hp⟩

/-- **The side above the middle level** is path connected, with group free on loops round the two
upper cores. -/
theorem exists_freeBasis_upperSide (hε : 0 < ε) (hε' : ε ≤ 1 / 1000)
    (hg : IsSaddleProfile (Sweep.profile ε)) :
    IsPathConnected {y | Sweep.potential Sweep.saddle < B.height ε y} ∧
      ∀ x : {y | Sweep.potential Sweep.saddle < B.height ε y},
        ∃ f : FundamentalGroup {y | Sweep.potential Sweep.saddle < B.height ε y} x ≃*
            FreeGroup (Fin 2),
          ∀ i : Fin 2, ∃ σ : C(Circle, {y | Sweep.potential Sweep.saddle < B.height ε y}),
            (∀ c, (σ c : M) = B.openTorus i.succ (0, c)) ∧
              RepresentsLoop (f.symm (.of i)) σ := by
  set U := {y | Sweep.potential Sweep.saddle < B.height ε y}
  set P := B.pieceSet 1 (upperHalf ε (-1))
  set Q := B.pieceSet 2 (upperHalf ε 1)
  obtain ⟨hP, EP, hEP⟩ := B.exists_homotopyEquiv_upperPiece hε hε' hg (i := 1) (σ := -1)
    (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hQ, EQ, hEQ⟩ := B.exists_homotopyEquiv_upperPiece hε hε' hg (i := 2) (σ := 1)
    (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨hVs, hVσ⟩ := B.isSimplyConnected_upperBand hε hε'
  set V := B.sidePoint '' upperBand ε
  have hV : IsOpen V := B.isOpen_image_sidePoint (isOpen_upperBand ε)
    fun p hp => (upperBand_subset hε hε' hp).2
  have hcov : P ∪ V ∪ Q = U := B.upperSide_eq hε hε'
  have hPU : P ⊆ U := fun x hx => hcov ▸ Or.inl (Or.inl hx)
  have hVU : V ⊆ U := fun x hx => hcov ▸ Or.inl (Or.inr hx)
  have hQU : Q ⊆ U := fun x hx => hcov ▸ Or.inr hx
  have hPQ : Disjoint P Q := by
    rw [Set.disjoint_left]
    rintro x (⟨c, rfl⟩ | ⟨p, ⟨-, hpd, hp⟩, rfl⟩) (⟨c', he⟩ | ⟨q, ⟨-, hqd, hq⟩, he⟩)
    · obtain ⟨hi, -⟩ := (B.torus_eq_iff _ _ _ _ _ _).1
        (show B.torus 2 (arg (c' : ℂ), 0) = B.torus 1 (arg (c : ℂ), 0) from he)
      exact absurd hi (by decide)
    · exact B.sidePoint_ne_core hqd 1 _ he
    · exact B.sidePoint_ne_core hpd 2 _ he.symm
    · obtain rfl := B.injOn_sidePoint ⟨mem_univ _, hqd⟩ ⟨mem_univ _, hpd⟩ he
      linarith
  let eP := homeomorphPreimageVal (hPU : P ⊆ U)
  let eQ := homeomorphPreimageVal (hQU : Q ⊆ U)
  obtain ⟨hX, hf⟩ := exists_freeBasis_of_isOpen_union (X := U) (P := Subtype.val ⁻¹' P)
    (Q := Subtype.val ⁻¹' Q) (V := Subtype.val ⁻¹' V) (hP.preimage continuous_subtype_val)
    (hQ.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => hcov.symm.subset x.2) (hPQ.preimage _)
    (isSimplyConnected_preimage_val hVU hVs)
    (by
      rw [← preimage_inter]
      refine isSimplyConnected_preimage_val (inter_subset_right.trans hVU) ?_
      rw [B.pieceSet_inter_upperBand hε hε']
      exact hVσ (-1) (Or.inr rfl))
    (by
      rw [← preimage_inter]
      refine isSimplyConnected_preimage_val (inter_subset_right.trans hVU) ?_
      rw [B.pieceSet_inter_upperBand hε hε']
      exact hVσ 1 (Or.inl rfl))
    (EP.trans eP.toHomotopyEquiv) (EQ.trans eQ.toHomotopyEquiv)
  refine ⟨?_, fun x => ?_⟩
  · rw [isPathConnected_iff_pathConnectedSpace]
    exact pathConnectedSpace_iff_univ.2 hX
  obtain ⟨f, h0, h1⟩ := hf x
  refine ⟨f, Fin.forall_fin_two.2 ⟨⟨_, fun c => ?_, h0⟩, ⟨_, fun c => ?_, h1⟩⟩⟩
  · exact hEP c
  · exact hEQ c


end SeifertBlocks

end Manifold3
