/-
The group of the side below the middle level.
-/
import Canon.Lemmas.FundamentalGroup.VanKampenCollarInt
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.UpperSide
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The side below the middle level

The part of Seifert blocks below the middle level is cut along a disc over the real segment into
the piece about the lower core. The disc has a product collar in coordinates. So the group of the
side is free on a loop round the core and a loop that crosses the disc once.

## Main results

* `Manifold3.exists_freeBasis_of_collar`: a homotopy circle with a simply connected two-sided cut.
* `Manifold3.SeifertBlocks.exists_lowerCollar`: the collar of the disc.
* `Manifold3.SeifertBlocks.exists_freeBasis_lowerSide`: the side below the middle level.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Complex FundamentalGroup VanKampen
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3

/-- **A homotopy circle with a handle.** A space cut along a simply connected two-sided collar
into a homotopy circle has a group free on the circle and one crossing loop. -/
theorem exists_freeBasis_of_collar {X D : Type*} [TopologicalSpace X] [TopologicalSpace D]
    [SimplyConnectedSpace D] {Φ : D × ℝ → X} (hΦ : IsOpenEmbedding Φ) {U : Set X} (hU : IsOpen U)
    (hcut : Uᶜ = Φ '' {z : D × ℝ | z.2 = 0}) (j : ContinuousMap.HomotopyEquiv Circle U) :
    IsPathConnected (univ : Set X) ∧
      ∀ x : X, Nonempty (FundamentalGroup X x ≃* FreeGroup (Fin 2)) := by
  obtain ⟨hj, hjc⟩ := bijective_map_of_homotopyEquiv_circle j
  have hUc : IsPathConnected U := isPathConnected_iff_pathConnectedSpace.2 hjc
  set u₀ : U := j.toFun 1
  obtain ⟨g, hg, -⟩ := exists_generator_representsLoop j.toFun hj u₀
  have hmem : ∀ (r : ℝ), r ≠ 0 → ∀ d, Φ (d, r) ∈ U := fun r hr d =>
    (apply_mem_iff_of_cut hΦ hcut _).2 hr
  let ip : C(D, U) := ⟨fun d => ⟨Φ (d, 1), hmem 1 one_ne_zero d⟩,
    (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let im : C(D, U) := ⟨fun d => ⟨Φ (d, -1), hmem (-1) (by norm_num) d⟩,
    (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  obtain ⟨d₀⟩ := PathConnectedSpace.nonempty (X := D)
  let δp : Path u₀ (ip d₀) := PathConnectedSpace.somePath _ _
  let δm : Path u₀ (im d₀) := PathConnectedSpace.somePath _ _
  set κ : FundamentalGroup X (u₀ : X) := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (crossLoop hΦ.continuous ip im (fun _ => rfl) (fun _ => rfl) δp δm))
  set ι : FundamentalGroup U u₀ →* FundamentalGroup X (u₀ : X) :=
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u₀
  have hgb : Bijective (zpowersHom _ g) := hg.comp Multiplicative.toAdd.bijective
  let F : FundamentalGroup U u₀ →* FreeGroup (Fin 2) :=
    (zpowersHom _ (FreeGroup.of 0)).comp (MulEquiv.ofBijective _ hgb).symm.toMonoidHom
  have hFg : F g = FreeGroup.of 0 := by
    have : (MulEquiv.ofBijective _ hgb).symm g = Multiplicative.ofAdd (1 : ℤ) :=
      (MulEquiv.ofBijective _ hgb).symm_apply_eq.2 (by simp [MulEquiv.ofBijective_apply])
    simp [F, this]
  obtain ⟨Ψ, hΨU, hΨκ⟩ := exists_monoidHom_of_collar hΦ hU hUc hcut ip im (fun _ => rfl)
    (fun _ => rfl) δp δm F (FreeGroup.of 1) fun β => by
      rw [show β = 1 from Subsingleton.elim _ _]
      simp only [map_one, mul_one, mul_inv_cancel]
  have hΨg : Ψ (ι g) = FreeGroup.of 0 := (DFunLike.congr_fun hΨU g).trans hFg
  let Γ : FreeGroup (Fin 2) →* FundamentalGroup X (u₀ : X) := FreeGroup.lift ![ι g, κ]
  have h1 : Ψ.comp Γ = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by
    fin_cases i <;> simp [Γ, hΨg, κ, hΨκ]
  have h2 : Γ.comp Ψ = MonoidHom.id _ := by
    refine monoidHom_ext_of_collar hΦ hU hUc hcut ip im (fun _ => rfl) (fun _ => rfl) δp δm
      (MonoidHom.ext fun u => ?_) ?_
    · obtain ⟨n, rfl⟩ := hg.2 u
      show Γ (Ψ (ι (g ^ n))) = ι (g ^ n)
      simp [map_zpow, hΨg, Γ]
    · show Γ (Ψ κ) = κ
      simp [Γ, κ, hΨκ]
  have hX : IsPathConnected (univ : Set X) := by
    have := pathConnectedSpace_of_cut hΦ hcut hUc
    exact pathConnectedSpace_iff_univ.1 this
  have : PathConnectedSpace X := pathConnectedSpace_iff_univ.2 hX
  exact ⟨hX, fun x => ⟨(fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath x (u₀ : X))).trans (MonoidHom.toMulEquiv Ψ Γ h2 h1)⟩⟩

namespace SeifertBlocks

open SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ}

/-- The disc over the real segment, in coordinates. -/
def lowerDisc (ε : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Ioo (-π) π ∧ Real.exp (-(ε * Real.cos q.1)) < 1 - q.2 ^ 2}

theorem simplyConnectedSpace_lowerDisc (hε : 0 < ε) : SimplyConnectedSpace (lowerDisc ε) := by
  have h0 : ((0, 0) : ℝ × ℝ) ∈ lowerDisc ε :=
    ⟨⟨by linarith [Real.pi_pos], Real.pi_pos⟩, by simpa using hε⟩
  have hstar : StarConvex ℝ ((0, 0) : ℝ × ℝ) (lowerDisc ε) := by
    rintro ⟨φ, x⟩ ⟨hφ, hx⟩ u v hu hv huv
    have hvφ : |v * φ| ≤ |φ| := by
      rw [abs_mul, abs_of_nonneg hv]
      exact mul_le_of_le_one_left (abs_nonneg φ) (by linarith)
    have hcos : Real.cos φ ≤ Real.cos (v * φ) := by
      rw [← Real.cos_abs φ, ← Real.cos_abs (v * φ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (abs_le.2 ⟨hφ.1.le, hφ.2.le⟩) hvφ
    simp only [lowerDisc, mem_ofPred_eq, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero,
      zero_add]
    refine ⟨abs_lt.1 (hvφ.trans_lt (abs_lt.2 hφ)), lt_of_le_of_lt
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hcos hε.le)))
      (lt_of_lt_of_le hx ?_)⟩
    have : v ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg x]
  have : ContractibleSpace (lowerDisc ε) := hstar.contractibleSpace ⟨_, h0⟩
  infer_instance

/-- The coordinates of the collar of the disc. -/
def lowerCollar (z : (ℝ × ℝ) × ℝ) : Circle × ℂ :=
  (Circle.exp (π + z.1.1), ⟨z.1.2, 1 / 50 * (2 / π) * Real.arctan z.2⟩)

theorem continuous_lowerCollar : Continuous lowerCollar :=
  (Circle.exp.continuous.comp (by fun_prop)).prodMk
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk
        (continuous_const.mul (Real.continuous_arctan.comp continuous_snd))))

theorem isOpenMap_lowerCollar : IsOpenMap lowerCollar := by
  have hy : IsOpenMap fun r : ℝ => 1 / 50 * (2 / π) * Real.arctan r :=
    isOpenMap_iff_nhds_le.2 fun r => (((Real.hasStrictDerivAt_arctan r).const_mul
      (1 / 50 * (2 / π))).map_nhds_eq (by positivity)).ge
  have hφ : IsOpenMap fun φ : ℝ => Circle.exp (π + φ) :=
    Circle.isCoveringMap_exp.isOpenMap.comp (Homeomorph.addLeft π).isOpenMap
  have h : lowerCollar = (fun q : Circle × (ℝ × ℝ) => (q.1, Complex.equivRealProdCLM.symm q.2)) ∘
      Prod.map (fun φ : ℝ => Circle.exp (π + φ))
        (Prod.map id fun r : ℝ => 1 / 50 * (2 / π) * Real.arctan r) ∘
          Homeomorph.prodAssoc ℝ ℝ ℝ :=
    funext fun z => Prod.ext rfl (Complex.ext rfl rfl)
  rw [h]
  exact ((Homeomorph.refl Circle).prodCongr
    Complex.equivRealProdCLM.symm.toHomeomorph).isOpenMap.comp
      ((hφ.prodMap (IsOpenMap.id.prodMap hy)).comp (Homeomorph.prodAssoc ℝ ℝ ℝ).isOpenMap)

/-- The collar of the disc lies below the middle level. -/
theorem lowerCollar_mem (hε : 0 < ε) (hε' : ε ≤ 1 / 1000) {z : (ℝ × ℝ) × ℝ}
    (hz : z.1 ∈ lowerDisc ε) :
    lowerCollar z ∈ lowerRegion (Sweep.profile ε) ∩ univ ×ˢ coordDomain := by
  obtain ⟨⟨φ, x⟩, r⟩ := z
  obtain ⟨-, hx⟩ : φ ∈ Ioo (-π) π ∧ Real.exp (-(ε * Real.cos φ)) < 1 - x ^ 2 := hz
  set y := 1 / 50 * (2 / π) * Real.arctan r
  have hy : |y| ≤ 1 / 50 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 50 * (2 / π) by positivity)]
    have h1 : |Real.arctan r| ≤ π / 2 := abs_le.2
      ⟨(Real.neg_pi_div_two_lt_arctan r).le, (Real.arctan_lt_pi_div_two r).le⟩
    calc 1 / 50 * (2 / π) * |Real.arctan r| ≤ 1 / 50 * (2 / π) * (π / 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 50 := by field_simp
  have hc : (Circle.exp (π + φ) : ℂ).re = -Real.cos φ := by
    rw [Circle.coe_exp, exp_ofReal_mul_I_re, add_comm, Real.cos_add_pi]
  have hx2 : x ^ 2 < 2 * ε := by
    have h1 := Real.add_one_le_exp (-(ε * Real.cos φ))
    nlinarith [Real.cos_le_one φ, Real.neg_one_le_cos φ]
  refine ⟨(profile_band hε hε' (c := Circle.exp (π + φ)) (x := x) (y := y)).2 hy hx2
    (by rw [hc, mul_neg]; exact hx), mem_univ _, mem_coordDomain_iff.2 ⟨fun e => ?_, ?_⟩⟩
  · have h1 : (1 - (⟨x, y⟩ : ℂ) ^ 2).re = 0 := by
      show (1 - (lowerCollar ((φ, x), r)).2 ^ 2).re = 0
      rw [e]; rfl
    simp [sq] at h1
    nlinarith [mul_self_nonneg y, abs_mul_abs_self x]
  · have hn : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm, normSq_mk]
      nlinarith [abs_mul_abs_self y, abs_nonneg y]
    show ‖Sweep.saddlePoint (⟨x, y⟩ : ℂ)‖ < 4
    nlinarith [norm_saddlePoint_le (⟨x, y⟩ : ℂ), norm_nonneg (⟨x, y⟩ : ℂ)]

/-- **The collar of the disc below.** The piece lies below the middle level, and what it leaves of
that side is the disc, with its collar in coordinates. -/
theorem exists_lowerCollar (hε : 0 < ε) (hε' : ε ≤ 1 / 1000) :
    B.pieceSet 0 (lowerOff ε) ⊆ {y | B.height ε y < Sweep.potential Sweep.saddle} ∧
      ∃ Φ : ↥(lowerDisc ε) × ℝ → {y | B.height ε y < Sweep.potential Sweep.saddle},
        IsOpenEmbedding Φ ∧
        (∀ z, (Φ z : M) = B.sidePoint (lowerCollar ((z.1 : ℝ × ℝ), z.2))) ∧
        (Subtype.val ⁻¹' B.pieceSet 0 (lowerOff ε))ᶜ = Φ '' {z | z.2 = 0} := by
  set W := {y | B.height ε y < Sweep.potential Sweep.saddle}
  set P := B.pieceSet 0 (lowerOff ε) with hPdef
  have hside : ∀ (p : Circle × ℂ), p.2 ∈ coordDomain →
      (B.sidePoint p ∈ W ↔ p ∈ lowerRegion (Sweep.profile ε)) := fun p hp =>
    (B.height_sidePoint_iff hε hε' hp).2
  have hPW : P ⊆ W := by
    rintro _ (⟨c, rfl⟩ | ⟨p, ⟨hp, hpd, -⟩, rfl⟩)
    · have := B.height_core_side ε 0 c
      rwa [if_pos rfl] at this
    · exact (hside p hpd).2 hp
  have hcol : ∀ z : ↥(lowerDisc ε) × ℝ, lowerCollar ((z.1 : ℝ × ℝ), z.2) ∈
      lowerRegion (Sweep.profile ε) ∩ univ ×ˢ coordDomain := fun z =>
    lowerCollar_mem hε hε' z.1.2
  let Φ : ↥(lowerDisc ε) × ℝ → W := fun z =>
    ⟨B.sidePoint (lowerCollar ((z.1 : ℝ × ℝ), z.2)), (hside _ (hcol z).2.2).2 (hcol z).1⟩
  have hcollinj : InjOn lowerCollar (lowerDisc ε ×ˢ univ) := by
    rintro ⟨⟨φ, x⟩, r⟩ ⟨⟨hφ, -⟩, -⟩ ⟨⟨φ', x'⟩, r'⟩ ⟨⟨hφ', -⟩, -⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h2r := congrArg Complex.re h2
    have h2i := congrArg Complex.im h2
    simp only at h2r h2i
    rw [Circle.exp_add, Circle.exp_add, mul_right_inj] at h1
    have h3 := congrArg (fun c : Circle => arg (c : ℂ)) h1
    simp only [Circle.arg_exp hφ.1 hφ.2.le, Circle.arg_exp hφ'.1 hφ'.2.le] at h3
    exact Prod.ext (Prod.ext h3 h2r) (Real.arctan_injective
      (mul_left_cancel₀ (by positivity) h2i))
  have hlo : IsOpen (lowerDisc ε) :=
    (isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt
      (Real.continuous_exp.comp
        (continuous_const.mul (Real.continuous_cos.comp continuous_fst)).neg)
      (continuous_const.sub (continuous_snd.pow 2)))
  have hΦ : IsOpenEmbedding Φ := by
    refine .of_continuous_injective_isOpenMap (Continuous.subtype_mk
      (B.continuousOn_sidePoint.comp_continuous (continuous_lowerCollar.comp (by fun_prop))
        fun z => (hcol z).2) _) ?_ ?_
    · intro z z' h
      have h1 := B.injOn_sidePoint (hcol z).2 (hcol z').2 (congrArg Subtype.val h)
      have h2 := hcollinj ⟨z.1.2, mem_univ _⟩ ⟨z'.1.2, mem_univ _⟩ h1
      obtain ⟨e1, e2⟩ := Prod.mk.inj h2
      exact Prod.ext (Subtype.ext e1) e2
    · intro O hO
      have hO' : IsOpen ((fun z : ↥(lowerDisc ε) × ℝ => ((z.1 : ℝ × ℝ), z.2)) '' O) :=
        (hlo.isOpenMap_subtype_val.prodMap IsOpenMap.id) O hO
      have him : Φ '' O = Subtype.val ⁻¹' (B.sidePoint ''
          (lowerCollar '' ((fun z : ↥(lowerDisc ε) × ℝ => ((z.1 : ℝ × ℝ), z.2)) '' O))) := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ hz))
        · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, e⟩
          exact ⟨z, hz, Subtype.ext e⟩
      rw [him]
      refine (B.isOpen_image_sidePoint (isOpenMap_lowerCollar _ hO') ?_).preimage
        continuous_subtype_val
      rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
      exact (hcol z).2
  have hcut : (Subtype.val ⁻¹' P : Set W)ᶜ = Φ '' {z | z.2 = 0} := by
    ext ⟨x, hx⟩
    constructor
    · intro hxP
      rcases B.exists_sidePoint_eq x with ⟨⟨c, s⟩, hp, rfl⟩ | ⟨i, t, rfl⟩
      · have hl := (hside _ hp).1 hx
        have hseg : ¬ (s.im ≠ 0 ∨ 1 < |s.re|) := fun h => hxP (Or.inr ⟨_, ⟨hl, hp, h⟩, rfl⟩)
        simp only [not_or, not_not, not_lt] at hseg
        obtain ⟨hc, -, hsx⟩ := (profile_seam hε hε').2 hl hseg.1 hseg.2
        set φ := arg ((Circle.exp π * c : Circle) : ℂ) with hφdef
        have hneg : ((Circle.exp π * c : Circle) : ℂ) = -(c : ℂ) := by
          simp [Circle.coe_exp, Complex.exp_pi_mul_I]
        have hcosφ : Real.cos φ = -(c : ℂ).re := by
          rw [hφdef, Complex.cos_arg (Circle.coe_ne_zero _), Circle.norm_coe, div_one, hneg,
            neg_re]
        have hφπ : φ ≠ π := fun e => by
          rw [e, Real.cos_pi] at hcosφ
          linarith
        have hmem : ((φ, s.re) : ℝ × ℝ) ∈ lowerDisc ε := by
          refine ⟨⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) hφπ⟩, ?_⟩
          rw [hcosφ, mul_neg, neg_neg]
          exact hsx
        refine ⟨(⟨_, hmem⟩, 0), rfl, Subtype.ext (congrArg B.sidePoint (Prod.ext ?_ ?_))⟩
        · show Circle.exp (π + φ) = c
          rw [Circle.exp_add, hφdef, Circle.exp_arg, ← mul_assoc, ← Circle.exp_add, ← two_mul,
            Circle.exp_two_pi, one_mul]
        · exact Complex.ext rfl (by simp [lowerCollar, hseg.1])
      · have hcore : B.openTorus i (0, Circle.exp t) = B.torus i (t, 0) := B.openTorus_exp i 0 t
        by_cases hi : i = 0
        · subst hi
          exact absurd (Or.inl ⟨Circle.exp t, hcore⟩) hxP
        · have h := B.height_core_side ε i (Circle.exp t)
          rw [if_neg hi, hcore] at h
          exact absurd (show B.height ε (B.torus i (t, 0)) < _ from hx) (not_lt.2 h.le)
    · rintro ⟨⟨d, r⟩, hr, e⟩ hxP
      obtain rfl : r = 0 := hr
      rcases (show x ∈ P from hxP) with ⟨c, hc⟩ | ⟨p, hp, he⟩
      · exact B.sidePoint_ne_core (hcol (d, 0)).2.2 0 _ ((congrArg Subtype.val e).trans hc.symm)
      · obtain rfl := B.injOn_sidePoint ⟨mem_univ _, hp.2.1⟩ (hcol (d, 0)).2
          (he.trans (congrArg Subtype.val e).symm)
        have h1 : (d : ℝ × ℝ).2 ^ 2 < 1 := by
          have := d.2.2
          linarith [Real.exp_pos (-(ε * Real.cos (d : ℝ × ℝ).1))]
        rcases hp.2.2 with h | h
        · simp [lowerCollar] at h
        · simp [lowerCollar] at h
          nlinarith [abs_mul_abs_self (d : ℝ × ℝ).2]
  exact ⟨hPW, Φ, hΦ, fun z => rfl, hcut⟩

/-- **The side below the middle level** is path connected, with group free of rank two. -/
theorem exists_freeBasis_lowerSide (hε : 0 < ε) (hε' : ε ≤ 1 / 1000)
    (hg : IsSaddleProfile (Sweep.profile ε)) :
    IsPathConnected {y | B.height ε y < Sweep.potential Sweep.saddle} ∧
      ∀ x : {y | B.height ε y < Sweep.potential Sweep.saddle},
        Nonempty (FundamentalGroup {y | B.height ε y < Sweep.potential Sweep.saddle} x ≃*
          FreeGroup (Fin 2)) := by
  set W := {y | B.height ε y < Sweep.potential Sweep.saddle}
  set P := B.pieceSet 0 (lowerOff ε) with hPdef
  obtain ⟨hP, E, -⟩ := B.exists_homotopyEquiv_lowerPiece hε hε' hg
  obtain ⟨hPW, Φ, hΦ, -, hcut⟩ := B.exists_lowerCollar hε hε'
  have := simplyConnectedSpace_lowerDisc hε
  obtain ⟨hX, hfree⟩ := exists_freeBasis_of_collar hΦ (hP.preimage continuous_subtype_val) hcut
    (E.trans (homeomorphPreimageVal hPW).toHomotopyEquiv)
  exact ⟨isPathConnected_iff_pathConnectedSpace.2 (pathConnectedSpace_iff_univ.2 hX), hfree⟩

end SeifertBlocks

end Manifold3
