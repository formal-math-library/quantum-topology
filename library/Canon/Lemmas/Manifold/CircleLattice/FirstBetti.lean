/-
The first de Rham cohomology of a compact manifold and the integral first cohomology.
-/
import Canon.Lemmas.Manifold.CircleLattice.Lattice
import Canon.Lemmas.Manifold.CircleValuedRealisation
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Canon.Manifold.DeRham
import Canon.Lemmas.Manifold.ModelTopology
import Mathlib.Algebra.Module.ZLattice.Basic
import Canon.Lemmas.Manifold.CircleLattice.FirstBetti.Basic

/-!
# The dimension of the first de Rham cohomology

On a compact connected manifold the classes of the angular forms of maps to the circle form a
lattice in the first de Rham cohomology, and this lattice is isomorphic to `Hom(H₁(M), ℤ)` by
the winding numbers along loops.  So the cohomology has finite dimension, the rank of
`Hom(H₁(M), ℤ)`.

## Main results

* `Manifold.finite_finrank_deRhamCohomology_one`: the first de Rham cohomology is finite
  dimensional, of the rank of `Hom(H₁(M), ℤ)`.
-/

open AlgebraicTopology CategoryTheory Module Opposite Simplicial
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A one-form is exact exactly when it is the differential of a smooth function. -/
theorem mem_exactForms_one_iff (θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    θ ∈ exactForms I M 1 ↔
      ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ x v, θ x ![v] = mvfderiv I f x v := by
  constructor
  · rintro ⟨ζ, rfl⟩
    have hζ : ζ.1 = fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0)
        (ζ.1 x ![]) := funext fun x => ContinuousAlternatingMap.ext fun v => by
      rw [Subsingleton.elim v ![]]
      rfl
    have hf := (isSmoothForm_constOfIsEmpty_iff fun x => ζ.1 x ![]).1 (hζ ▸ ζ.2)
    refine ⟨_, hf, fun x v => ?_⟩
    show extDeriv I ζ.1 x ![v] = _
    rw [hζ]
    exact extDeriv_constOfIsEmpty_apply _ x (hf.mdifferentiableAt (by simp)) v
  · rintro ⟨f, hf, hd⟩
    refine ⟨⟨_, (isSmoothForm_constOfIsEmpty_iff f).2 hf⟩, funext fun x =>
      ContinuousAlternatingMap.ext_fin_one fun v => ?_⟩
    exact (extDeriv_constOfIsEmpty_apply f x (hf.mdifferentiableAt (by simp)) v).trans (hd x v).symm

/-- The class of a closed one-form, as a linear map. -/
private def closedClass :
    LinearMap.ker (extDerivLinear I M 1) →ₗ[ℝ] deRhamCohomology I M 1 :=
  Submodule.mkQ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The classes of two closed one-forms agree exactly when they differ by a differential. -/
private theorem closedClass_eq_iff (θ θ' : LinearMap.ker (extDerivLinear I M 1)) :
    closedClass θ = closedClass θ' ↔ ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
      ∀ x v, θ.1.1 x ![v] = θ'.1.1 x ![v] + mvfderiv I f x v := by
  refine (Submodule.Quotient.eq _).trans ((mem_exactForms_one_iff _).trans
    (exists_congr fun f => and_congr_right fun _ => forall_congr' fun x => forall_congr' fun v => ?_))
  exact sub_eq_iff_eq_add'

variable (I M) [T2Space M] [CompactSpace M]

/-- **The first de Rham cohomology** of a compact connected manifold is finite dimensional and
its dimension is the rank of the homomorphisms from the first homology to the integers. -/
theorem finite_finrank_deRhamCohomology_one [ConnectedSpace M] :
    FiniteDimensional ℝ (deRhamCohomology I M 1) ∧
      finrank ℝ (deRhamCohomology I M 1) =
        finrank ℤ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ ℤ) := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  have : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨n, F, hF, hF1, hspan⟩ := CircleLattice.exists_angularForm_span (I := I) (M := M)
  -- a basis of classes of angular forms
  let z : Fin n → LinearMap.ker (extDerivLinear I M 1) := fun i =>
    ⟨⟨angularForm I (F i), (CircleLattice.smooth_closed_angularForm (hF i) (hF1 i)).1⟩,
      LinearMap.mem_ker.2 (CircleLattice.smooth_closed_angularForm (hF i) (hF1 i)).2⟩
  obtain ⟨b, hb, hspanb, hli⟩ := exists_linearIndependent ℝ (Set.range (closedClass ∘ z))
  have : Fintype b := ((Set.finite_range _).subset hb).fintype
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : b → deRhamCohomology I M 1)) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspanb]
    intro q _
    obtain ⟨θ, hθ⟩ : ∃ θ, closedClass θ = q := Submodule.mkQ_surjective _ q
    rw [← hθ]
    obtain ⟨r, f, hf, hfd⟩ := hspan θ.1.1 θ.1.2 (LinearMap.mem_ker.1 θ.2)
    rw [show closedClass θ = closedClass (∑ i, r i • z i) from
      (closedClass_eq_iff _ _).2 ⟨f, hf, fun x v => by simp [z, hfd x v]⟩, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let B := Basis.mk hli htop
  choose idx hidx using fun i : b => hb i.2
  let Ψ : (b → ℝ) →ₗ[ℝ] LinearMap.ker (extDerivLinear I M 1) :=
    Fintype.linearCombination ℝ fun i => z (idx i)
  let Φ : (b → ℝ) →ₗ[ℝ] ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
    (smoothForms I M 1).subtype ∘ₗ (LinearMap.ker (extDerivLinear I M 1)).subtype ∘ₗ Ψ
  have hΨ : ∀ r, closedClass (Ψ r) = B.equivFun.symm r := fun r => by
    rw [Basis.equivFun_symm_apply]
    simp only [Ψ, Fintype.linearCombination_apply, map_sum, map_smul, B, Basis.mk_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (r i • ·) (hidx i)
  have hmem : ∀ r, IsSmoothForm I (Φ r) := fun r => (Ψ r).1.2
  have hd : ∀ r, extDeriv I (Φ r) = 0 := fun r => LinearMap.mem_ker.1 (Ψ r).2
  have hinj : ∀ (w : b → ℝ) (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f →
      (∀ x v, Φ w x ![v] = mvfderiv I f x v) → w = 0 := fun w f hf hfd => by
    refine B.equivFun.symm.injective ?_
    rw [← hΨ, map_zero, ← map_zero (closedClass (I := I) (M := M))]
    exact (closedClass_eq_iff _ _).2 ⟨f, hf, fun x v => (hfd x v).trans (zero_add _).symm⟩
  have hsurj : ∀ θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm I θ →
      extDeriv I θ = 0 → ∃ (r : b → ℝ) (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f ∧
        ∀ x v, θ x ![v] = Φ r x ![v] + mvfderiv I f x v := fun θ hθ hθd => by
    let q : LinearMap.ker (extDerivLinear I M 1) := ⟨⟨θ, hθ⟩, LinearMap.mem_ker.2 hθd⟩
    refine ⟨B.equivFun (closedClass q), (closedClass_eq_iff q _).1 ?_⟩
    rw [hΨ, LinearEquiv.symm_apply_apply]
  refine ⟨Module.Finite.of_basis B, ?_⟩
  rw [B.equivFun.finrank_eq]
  -- the lattice of angular forms
  let S : AddSubgroup (b → ℝ) :=
    { carrier := {l | ∃ G : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ G ∧ (∀ x, ‖G x‖ = 1) ∧
        Φ l = angularForm I G}
      add_mem' := fun {l l'} ⟨A, hA, hA1, hl⟩ ⟨B, hB, hB1, hl'⟩ =>
        ⟨fun x => A x * B x, (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hA.prodMk_space hB),
          fun x => by simp [hA1, hB1], by
            rw [map_add, hl, hl']
            funext x
            exact (angularForm_mul I (hA.mdifferentiableAt (by simp))
              (hB.mdifferentiableAt (by simp)) (hA1 x) (hB1 x)).symm⟩
      zero_mem' := ⟨fun _ => 1, contMDiff_const, fun _ => norm_one,
        by rw [map_zero, CircleLattice.angularForm_const]⟩
      neg_mem' := fun {l} ⟨A, hA, hA1, hl⟩ =>
        ⟨fun x => starRingEnd ℂ (A x), Complex.conjCLE.contDiff.comp_contMDiff hA,
          fun x => by simp [hA1], by rw [map_neg, hl, CircleLattice.angularForm_conj hA hA1]⟩ }
  let L : Submodule ℤ (b → ℝ) := AddSubgroup.toIntSubmodule S
  have : DiscreteTopology L := by
    refine discreteTopology_of_isOpen_singleton_zero ?_
    obtain ⟨U, hU, hUo, h0⟩ := eventually_nhds_iff.1
      (CircleLattice.eventually_eq_zero_of_angularForm Φ hmem hd hinj)
    have he : ({0} : Set L) = Subtype.val ⁻¹' U := by
      ext ⟨l, hl⟩
      refine ⟨fun h => by rw [Set.mem_singleton_iff.1 h]; exact h0, fun hlU => ?_⟩
      obtain ⟨G, hG, hG1, hl'⟩ := hl
      exact Subtype.ext (hU l hlU G hG hG1 hl')
    rw [he]
    exact hUo.preimage continuous_subtype_val
  have : IsZLattice ℝ L := ⟨by
    rw [eq_top_iff, ← (Pi.basisFun ℝ b).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨F (idx i), hF _, hF1 _, by
      simp [Φ, Ψ, z, Pi.basisFun_apply, Fintype.linearCombination_apply_single]⟩⟩
  rw [← ZLattice.rank ℝ L]
  -- winding numbers
  have hex : ∀ α, ∃ l : L, HasPeriods I (Φ (l : b → ℝ)) α := fun α => by
    obtain ⟨G, hG, hα⟩ := exists_contMDiff_isWindingHom I α
    obtain ⟨hθ, hθd⟩ := CircleLattice.smooth_closed_angularForm hG hα.2.1
    obtain ⟨r, f, hf, hfd⟩ := hsurj _ hθ hθd
    obtain ⟨G', hG', hG'1, hG'd⟩ := CircleLattice.exists_circleMap_add hG hα.2.1 hf.neg
    have hΦ : Φ r = angularForm I G' := funext fun x => ContinuousAlternatingMap.ext_fin_one
      fun v => by
        rw [hG'd x v, hfd x v, mvfderiv_fun_neg, neg_apply, add_neg_cancel_right]
    -- the two maps differ by a turn of a function
    refine ⟨⟨r, G', hG', hG'1, hΦ⟩, fun x => G x * CircleLattice.turn (-f x), ?_, ?_, ?_⟩
    · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff
        (hG.prodMk_space (CircleLattice.contDiff_turn.comp_contMDiff hf.neg))
    · have h0 : IsWindingHom (fun x => CircleLattice.turn (-f x))
          (0 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ ℤ) := by
        refine ⟨CircleLattice.contDiff_turn.continuous.comp hf.continuous.neg,
          fun x => CircleLattice.norm_turn _, fun σ θ hσ hθ => ?_⟩
        have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
          isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
        choose k hk using fun s => CircleLattice.turn_eq_turn_iff.1 (hθ s)
        have hkc : Continuous k :=
          Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 <| by
            simp only [Function.comp_def, ← hk]
            exact (hf.continuous.comp σ.continuous).neg.sub θ.continuous
        have h01 := PreconnectedSpace.constant inferInstance hkc
          (x := stdSimplex.vertex 0) (y := stdSimplex.vertex 1)
        have e0 := hk (stdSimplex.vertex 0)
        have e1 := hk (stdSimplex.vertex 1)
        rw [hσ, h01] at e0
        refine (Int.cast_zero : ((0 : ℤ) : ℝ) = 0).trans ?_
        linarith
      simpa using isWindingHom_mul hα h0
    · funext x
      refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
      have hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => CircleLattice.turn (-f x) :=
        CircleLattice.contDiff_turn.comp_contMDiff hf.neg
      rw [angularForm_mul I (hG.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
        (hα.2.1 x) (CircleLattice.norm_turn _), hΦ, hG'd x v]
      exact congrArg (angularForm I G x ![v] + ·)
        (angularForm_exp_apply I (hf.neg.mdifferentiableAt (by simp)) ![v]).symm
  choose p hp using hex
  have huniq : ∀ α (l : L), HasPeriods I (Φ (l : b → ℝ)) α → l = p α := fun α l hl => by
    obtain ⟨g, hg, hgd⟩ := exists_extDeriv_eq_sub_of_hasPeriods I hl (hp α)
    refine Subtype.ext (sub_eq_zero.1 (hinj _ g hg fun x v => ?_))
    rw [map_sub]
    show (Φ (l : b → ℝ) x - Φ (p α : b → ℝ) x) ![v] = _
    rw [show Φ (l : b → ℝ) x - Φ (p α : b → ℝ) x = _ from congrFun hgd x]
    exact extDeriv_constOfIsEmpty_apply g x (hg.mdifferentiableAt (by simp)) v
  let P : ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ ℤ) →+ L :=
    AddMonoidHom.mk' p fun α β => (huniq _ _ (by
      rw [Submodule.coe_add, map_add]
      exact hasPeriods_add I (hp α) (hp β))).symm
  have hbij : Function.Bijective P := by
    refine ⟨(injective_iff_map_eq_zero P).2 fun α hα => ?_, fun l => ?_⟩
    · obtain ⟨G, hG, hGα, hGd⟩ := hp α
      have h0 : angularForm I G = 0 := by
        rw [← hGd, show p α = 0 from hα, ZeroMemClass.coe_zero, map_zero]
      exact hGα.eq_zero_of_forall_eq (eq_of_angularForm_eq_zero hG hGα.2.1 h0)
    · obtain ⟨G, hG, hG1, hl⟩ := l.2
      obtain ⟨α, hα⟩ := exists_isWindingHom hG.continuous hG1
      exact ⟨α, (huniq α l ⟨G, hG, hα, hl⟩).symm⟩
  exact (LinearEquiv.ofBijective P.toIntLinearMap hbij).finrank_eq.symm

end Manifold
