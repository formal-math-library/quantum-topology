/-
The homology modulo two of the crossed diagram of the shell.
-/
import Canon.Models.FloerTheory.SuturedShellCount.Bigons
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Sutured.Floer
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The counts of the crossed diagram of the shell

The diagram has the two generators at `- i` and `i`.  For the complex structure the classes that
the differential counts and that have disks are those of the two bigons from the first to the
second, with one disk each.  So the differential modulo two vanishes and the homology modulo two
has dimension two.

## Main results

* `FloerTheory.SuturedShellCount.generator_eq_or`: the generators.
* `FloerTheory.SuturedShellCount.isCounted_bigonClass`: both bigons are counted.
* `FloerTheory.SuturedShellCount.disk_classes_of_isCounted`: the counted classes with disks.
* `FloerTheory.SuturedShellCount.diskCount_eq_zero`: every count is even.
* `FloerTheory.SuturedShellCount.finrank_homologyModTwo`: the homology modulo two.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Complex HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open Sutured Sutured.Shell

noncomputable section

namespace FloerTheory.SuturedShellCount

attribute [local instance] finrank_real_complex_fact'
attribute [local instance 50] FirstPower.chartedSpace
attribute [local instance] FirstPower.isManifold

/-- The crossed diagram of the shell. -/
abbrev crossed : BalancedDiagram Shell.sutures := Shell.diagram 1 0 (by norm_num)

/-- A tuple of radius one and cosine zero lies on both tori. -/
theorem point_mem_inter {θ : ℝ} (h : Real.cos θ = 0) :
    point (θ * I) ∈ torus lowerSet ∩ torus upperSet :=
  ⟨point_mem_torus_iff.2 (by simp [h]), point_mem_upper_iff.2 (by simp [h])⟩

/-- The generator at `- i`. -/
def startGenerator : crossed.Generator := ⟨startPoint, point_mem_inter (by simp)⟩

/-- The generator at `i`. -/
def finishGenerator : crossed.Generator := ⟨finishPoint, point_mem_inter (by simp)⟩

/-- The two generators are different. -/
theorem startGenerator_ne : startGenerator ≠ finishGenerator := fun h => by
  obtain ⟨m, hm⟩ := point_eq_iff.1 (congrArg Subtype.val h)
  have h' := congrArg Complex.im hm
  simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, add_im, intCast_re, intCast_im, mul_re,
    re_ofNat, im_ofNat] at h'
  have : (2 * m : ℝ) = -1 := by
    have := Real.pi_pos
    nlinarith
  have : 2 * m = -1 := by exact_mod_cast this
  omega

/-- **There are no other generators.** -/
theorem generator_eq_or (x : crossed.Generator) : x = startGenerator ∨ x = finishGenerator := by
  obtain ⟨z, hz⟩ := x
  change z ∈ torus lowerSet ∩ torus upperSet at hz
  obtain ⟨⟨q, hq, rfl⟩, r, hr, he⟩ := hz
  obtain rfl : r = q := FirstPower.mk_injective he
  have h := Set.ext_iff.1 (circleSet_inter_eq (a := 1) (by norm_num)) (r (0 : Fin 1))
  rcases h.1 ⟨mem_iUnion.2 ⟨(0 : Fin 1), hq 0⟩, mem_iUnion.2 ⟨(0 : Fin 1), hr 0⟩⟩ with h | h
  · right
    refine Subtype.ext ?_
    show SymmetricProductSpace.mk r = point _
    rw [point_finish]
    exact congrArg _ (funext fun k => Subtype.ext (by rw [Subsingleton.elim k 0, h]; rfl))
  · left
    refine Subtype.ext ?_
    show SymmetricProductSpace.mk r = point _
    rw [point_start]
    exact congrArg _ (funext fun k => Subtype.ext (by rw [Subsingleton.elim k 0, h]; rfl))

/-- The diagram has two generators. -/
theorem natCard_generator : Nat.card crossed.Generator = 2 :=
  Nat.card_eq_two_iff.2 ⟨_, _, startGenerator_ne, eq_univ_of_forall fun x =>
    (generator_eq_or x).elim Or.inl Or.inr⟩

/-- The points of the outer regions lie outside both bigons. -/
theorem abs_cosArg_lt_of_mem_outerRegions {w : Equator} (hw : w ∈ crossed.outerRegions) :
    |cosArg (w : ℂ)| < |logRadius (w : ℂ)| := by
  obtain ⟨hoff, hmeet⟩ := hw
  change w ∉ Manifold3.circleSet (fun _ : Fin 1 => equatorCircle 1 0) ∪
    Manifold3.circleSet (fun _ : Fin 1 => equatorCircle (-1) (-0)) at hoff
  change (closure (equator ''
    connectedComponentIn (Manifold3.circleSet (fun _ : Fin 1 => equatorCircle 1 0) ∪
      Manifold3.circleSet (fun _ : Fin 1 => equatorCircle (-1) (-0)))ᶜ w) ∩
        (𝓡∂ 3).boundary Shell).Nonempty at hmeet
  simp only [neg_zero, circleSet_equatorCircle] at hoff hmeet
  by_contra hle
  set U := (range (equatorCircle 1 0) ∪ range (equatorCircle (-1) 0))ᶜ
  have hcl : Continuous fun v : Equator => |logRadius (v : ℂ)| :=
    (continuousOn_logRadius.comp_continuous continuous_subtype_val
      fun v => Equator.ne_zero v).abs
  have hcx : Continuous fun v : Equator => |cosArg (v : ℂ)| :=
    (continuousOn_cosArg.comp_continuous continuous_subtype_val fun v => Equator.ne_zero v).abs
  have hne : ∀ v ∈ U, |logRadius (v : ℂ)| ≠ |cosArg (v : ℂ)| := fun v hv h => by
    simp only [U, mem_compl_iff, mem_union, mem_range_equatorCircle, not_or, one_mul, neg_mul,
      add_zero] at hv
    exact (abs_eq_abs.1 h).elim hv.1 hv.2
  have hC : ∀ v ∈ connectedComponentIn U w, |logRadius (v : ℂ)| ≤ |cosArg (v : ℂ)| := by
    intro v hv
    by_contra hlt
    obtain ⟨v', hv', h0⟩ := isPreconnected_connectedComponentIn.intermediate_value₂
      (mem_connectedComponentIn hoff) hv hcl.continuousOn hcx.continuousOn (not_lt.1 hle)
      (not_le.1 hlt).le
    exact hne v' (connectedComponentIn_subset _ _ hv') h0
  set K : Set Equator := (Subtype.val : Equator → ℂ) ⁻¹'
    (closedBall (0 : ℂ) (Real.exp 1) \ ball 0 (Real.exp (-1))) with hK
  have hKc : IsCompact K := by
    refine (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff ?_).2
      ((isCompact_closedBall _ _).diff isOpen_ball)
    rintro v ⟨-, hv⟩
    exact ⟨⟨v, fun h0 => hv (by rw [show v = 0 from h0]; exact mem_ball_self (Real.exp_pos _))⟩,
      rfl⟩
  have hCK : connectedComponentIn U w ⊆ K := fun v hv => by
    have hb : |logRadius (v : ℂ)| ≤ 1 := (hC v hv).trans (abs_cosArg_le _)
    have hn : 0 < ‖(v : ℂ)‖ := norm_pos_iff.2 (Equator.ne_zero v)
    rw [logRadius, abs_le] at hb
    simp only [hK, mem_preimage, mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
    exact ⟨(Real.log_le_iff_le_exp hn).1 hb.2, (Real.le_log_iff_exp_le hn).1 hb.1⟩
  obtain ⟨_, hq, hqb⟩ := hmeet
  obtain ⟨v, -, rfl⟩ := closure_minimal (image_mono hCK)
    (hKc.image isEmbedding_equator.continuous).isClosed hq
  exact disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (M := Shell))
    (equator_mem_interior v) hqb

/-- The outer regions are the points with `|u| > |cos θ|`. -/
theorem mem_outerRegions_iff {w : Equator} :
    w ∈ crossed.outerRegions ↔ |cosArg (w : ℂ)| < |logRadius (w : ℂ)| :=
  ⟨abs_cosArg_lt_of_mem_outerRegions, fun h => mem_outerRegions_crossed (by rwa [one_mul])⟩

/-- The one Maslov index of a bigon is one. -/
theorem hasClassMaslovIndex_bigonClass_iff (s : Bool) (μ : ℤ) :
    HasClassMaslovIndex SymmetricProductSpace.mk lowerSet upperSet (bigonClass s) μ ↔ μ = 1 := by
  rw [hasClassMaslovIndex_iff (by simp) (by simp) (bigonClass s) μ]
  simp only [Real.sin_neg, Real.sin_pi_div_two]
  constructor
  · intro h
    have : (μ : ℝ) = 1 := by linarith
    exact_mod_cast this
  · rintro rfl
    norm_num

/-- **Both bigons are counted.** -/
theorem isCounted_bigonClass (s : Bool) :
    crossed.IsCounted startGenerator finishGenerator (bigonClass s) :=
  ⟨hasClassMaslovIndex_bigonClass_iff s, fun _ hp =>
    hasClassMultiplicity_outer_iff s (abs_cosArg_lt_of_mem_outerRegions hp)⟩

/-- A counted class goes from `- i` to `i`. -/
theorem eq_of_isCounted {x y : crossed.Generator}
    {φ : WhitneyClass (torus (range ∘ crossed.lower)) (torus (range ∘ crossed.upper))
      (x : crossed.SymProduct) y}
    (h : crossed.IsCounted x y φ) : x = startGenerator ∧ y = finishGenerator := by
  have key : ∀ {θ₀ θ₁ : ℝ}, Real.cos θ₀ = 0 → Real.cos θ₁ = 0 →
      ∀ ψ : WhitneyClass (torus lowerSet) (torus upperSet) (point (θ₀ * I)) (point (θ₁ * I)),
      HasClassMaslovIndex SymmetricProductSpace.mk lowerSet upperSet ψ 1 →
        Real.sin θ₁ - Real.sin θ₀ = 2 := fun h₀ h₁ ψ hψ => by
    have := (hasClassMaslovIndex_iff h₀ h₁ ψ 1).1 hψ
    push_cast at this
    linarith
  have h1 := (h.1 1).2 rfl
  rcases generator_eq_or x with rfl | rfl <;> rcases generator_eq_or y with rfl | rfl
  · have := key (by simp) (by simp) φ h1
    norm_num at this
  · exact ⟨rfl, rfl⟩
  · have := key (by simp) (by simp) φ h1
    norm_num at this
  · have := key (by simp) (by simp) φ h1
    norm_num at this

variable (T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)) (J : T.Path)
  (hJ : J.1 = complexStructurePath (d := crossed.size) crossed.SymProduct)

/-- The complex structure is a path of every choice of data. -/
theorem complexStructurePath_mem_paths :
    complexStructurePath (d := crossed.size) crossed.SymProduct ∈ T.paths := by
  obtain ⟨F, ⟨⟨hfin, hdis, hV, hdiag, hB, htor, hg⟩, -⟩⟩ := T.exists_isNearlySymmetric
  have hI := ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag T.metric
  exact ⟨⟨hI, fun _ _ => ⟨⟨hfin, hdis, hV, hdiag, hB, htor, hg⟩, hI⟩⟩, fun _ => rfl⟩

include hJ

/-- **The counted classes with disks** are those of the two bigons. -/
theorem disk_classes_of_isCounted
    {φ : WhitneyClass (torus (range ∘ crossed.lower)) (torus (range ∘ crossed.upper))
      (startGenerator : crossed.SymProduct) finishGenerator}
    (h : crossed.IsCounted startGenerator finishGenerator φ)
    (hne : (unparametrizedModuli 𝓘(ℝ, Fin crossed.size → ℂ) J.1 (torus (range ∘ crossed.lower))
      (torus (range ∘ crossed.upper)) (startGenerator : crossed.SymProduct) finishGenerator
      φ).Nonempty) :
    φ = bigonClass false ∨ φ = bigonClass true := by
  rw [hJ] at hne
  exact eq_bigonClass_of_holomorphic hne fun p hp =>
    (h.2 p (mem_outerRegions_iff.2 hp) 0).2 rfl

/-- **One disk** in each of the two classes. -/
theorem ncard_unparametrizedModuli_crossed (s : Bool) :
    (unparametrizedModuli 𝓘(ℝ, Fin crossed.size → ℂ) J.1 (torus (range ∘ crossed.lower))
      (torus (range ∘ crossed.upper)) (startGenerator : crossed.SymProduct) finishGenerator
      (bigonClass s)).ncard = 1 := by
  rw [hJ]
  exact ncard_unparametrizedModuli_bigonClass s

/-- **Every count is even.**  Between other generators no class has index one, and from `- i` to
`i` the two bigons cancel. -/
theorem diskCount_eq_zero (x y : crossed.Generator) :
    diskCount SymmetricProductSpace.mk (range ∘ crossed.lower) (range ∘ crossed.upper) J.1
      (x : crossed.SymProduct) y (crossed.IsCounted x y) = 0 := by
  classical
  by_cases hxy : x = startGenerator ∧ y = finishGenerator
  · obtain ⟨rfl, rfl⟩ := hxy
    unfold HeegaardFloer.diskCount
    refine (finsum_eq_sum_of_support_subset _
      (s := {bigonClass false, bigonClass true}) fun φ hφ => ?_).trans ?_
    · replace hφ := Function.mem_support.1 hφ
      by_cases hc : crossed.IsCounted startGenerator finishGenerator φ
      · rw [if_pos ⟨(hc.1 1).2 rfl, hc⟩] at hφ
        have hne := Set.nonempty_of_ncard_ne_zero fun h0 => hφ (by rw [h0, Nat.cast_zero])
        exact Finset.mem_coe.2 (Finset.mem_insert.2
          ((disk_classes_of_isCounted T J hJ hc hne).imp_right Finset.mem_singleton.2))
      · exact absurd (if_neg fun h => hc h.2) hφ
    · refine (Finset.sum_pair bigonClass_ne).trans ?_
      rw [if_pos ⟨(hasClassMaslovIndex_bigonClass_iff false 1).2 rfl, isCounted_bigonClass false⟩,
        if_pos ⟨(hasClassMaslovIndex_bigonClass_iff true 1).2 rfl, isCounted_bigonClass true⟩]
      refine (congrArg₂ (· + ·) (congrArg Nat.cast (ncard_unparametrizedModuli_crossed T J hJ false))
        (congrArg Nat.cast (ncard_unparametrizedModuli_crossed T J hJ true))).trans ?_
      exact CharTwo.add_self_eq_zero _
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => hxy (eq_of_isCounted h.2)

omit hJ in
/-- Where every count is even the homology modulo two has dimension two. -/
theorem finrank_homologyModTwo_of_diskCount
    (hzero : ∀ x y : crossed.Generator, diskCount SymmetricProductSpace.mk (range ∘ crossed.lower)
      (range ∘ crossed.upper) J.1 (x : crossed.SymProduct) y (crossed.IsCounted x y) = 0) :
    Module.finrank (ZMod 2) (crossed.homologyModTwo T J) = 2 := by
  have : Finite crossed.Generator := Nat.finite_of_card_ne_zero (by rw [natCard_generator]; simp)
  have h : (fun x : crossed.Generator => ∑ᶠ y : crossed.Generator, Finsupp.single y
      (diskCount SymmetricProductSpace.mk (range ∘ crossed.lower) (range ∘ crossed.upper) J.1
        (x : crossed.SymProduct) y (crossed.IsCounted x y))) = 0 := by
    funext x
    simp [hzero]
  unfold BalancedDiagram.homologyModTwo differentialHomology
  rw [h, Finsupp.linearCombination_zero]
  have hb : (LinearMap.range (0 : (crossed.Generator →₀ ZMod 2) →ₗ[ZMod 2]
      (crossed.Generator →₀ ZMod 2))).comap
        (LinearMap.ker (0 : (crossed.Generator →₀ ZMod 2) →ₗ[ZMod 2]
          (crossed.Generator →₀ ZMod 2))).subtype = ⊥ := by
    simp [LinearMap.range_zero, Submodule.comap_bot]
  have := Fintype.ofFinite crossed.Generator
  refine ((Submodule.quotEquivOfEqBot _ hb).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)).finrank_eq.trans ?_
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, natCard_generator]

/-- **The homology modulo two has dimension two.** -/
theorem finrank_homologyModTwo : Module.finrank (ZMod 2) (crossed.homologyModTwo T J) = 2 :=
  finrank_homologyModTwo_of_diskCount T J (diskCount_eq_zero T J hJ)

end FloerTheory.SuturedShellCount
