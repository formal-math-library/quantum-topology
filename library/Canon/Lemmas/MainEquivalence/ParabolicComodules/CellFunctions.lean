import Canon.Lemmas.MainEquivalence.HighestWeightLine.Quadrics
import Canon.Lemmas.MainEquivalence.Parabolic.UnipotentFunctions
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.RepresentationStep
import Canon.Lemmas.SatakeCategory.DualGroup.HighestWeightObjects
import Canon.MainEquivalence.ParabolicComodules

/-!
# Functions that cut out the open cell of a parabolic subgroup

Let `V` be an irreducible representation of a reductive group with highest weight vector `v₀`, and
`P` the stabiliser of the line of `v₀`.  The coordinate of `p v₀` at `v₀` is a function of `p` which
is invertible exactly on the open cell `N P`, by Kostant's quadrics.

## Main results

* `MainEquivalence.exists_hom_apply_eq`: singular vectors generate irreducible representations.
* `MainEquivalence.evalVectors_pointAutHom_of_unipotent`: the coordinate is invariant under `N`.
* `MainEquivalence.exists_isCellFunction`: the function.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra RootPairing SatakeTheory SatakeTheory.Parabolic
  WithConv
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The exponential curve of a tangent vector of a closed subgroup lies in the subgroup. -/
theorem expCurve_eq_zero_of_mem [CharZero k] {I : Ideal H} [hI : I.IsHopfIdeal k]
    {ξ : PointDerivation k H} (h : ξ ∈ idealLie k I)
    (hξ : ∀ f, ∃ n, (invariantDerivation k H ξ)^[n] f = 0) {a : H} (ha : a ∈ I) :
    expCurve ξ hξ a = 0 := by
  refine Polynomial.ext fun n => ?_
  rw [coeff_expCurve, Polynomial.coeff_zero]
  have key : ∀ n, ∀ a ∈ I, (toConv (PointDerivation.toForm k H ξ) ^ n).ofConv a = 0 := fun n => by
    induction n with
    | zero => exact fun a ha => hI.counit_eq_zero ha
    | succ n ih =>
      rw [pow_succ]
      exact fun a ha => convMul_apply_eq_zero_of_mem ih h ha
  rw [key n a ha, mul_zero]

section Eigenvector

variable {V : FDComod k H} {v₀ : V} {I : Ideal H} {g : H ⧸ I}
  (hg : (Ideal.Quotient.mkₐ k I).toLinearMap.lTensor V (V.coact v₀) = v₀ ⊗ₜ[k] g)

include hg in
/-- A vector that a closed subgroup multiplies by a character is an eigenvector of its Lie
algebra. -/
theorem exists_lieAction_eq_smul [I.IsHopfIdeal k] {ξ : PointDerivation k H}
    (hξ : ξ ∈ idealLie k I) : ∃ c : k, V.lieAction ξ v₀ = c • v₀ := by
  let ψ : H ⧸ I →ₗ[k] k := (I.restrictScalars k).liftQ (PointDerivation.toForm k H ξ) hξ
  have h : PointDerivation.toForm k H ξ = ψ ∘ₗ (Ideal.Quotient.mkₐ k I).toLinearMap := rfl
  refine ⟨ψ g, ?_⟩
  rw [FDComod.lieAction_apply, FDComod.act_apply, h, LinearMap.lTensor_comp_apply, hg]
  simp

end Eigenvector

/-- The points with limit `1` for `-l` keep the coordinate of a weight on which `l` takes its
maximum. -/
theorem evalVectors_pointAutHom_of_unipotent {V : FDComod k H} {X : Type u} [AddCommGroup X]
    {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {ω : X} {c : V →ₗ[k] k}
    (hc : ∀ μ, μ ≠ ω → ∀ x ∈ FDComod.weightSpace φ V μ, c x = 0)
    (hl : ∀ μ, FDComod.weightSpace φ V μ ≠ ⊥ → l μ ≤ l ω) {A : Type u} [CommRing A] [Algebra k A]
    {u : Points k H A} (hu : ∀ a ∈ unipotentIdeal (innerAction φ) (-l), pointHom u a = 0)
    (z : A ⊗[k] V) : evalVectors V c (pointAutHom u V z) = evalVectors V c z := by
  refine LinearMap.congr_fun (f := evalVectors V c ∘ₗ (pointAutHom u V).toLinearMap)
    (g := evalVectors V c) (ext_one_tmul fun v => ?_) z
  obtain ⟨f, hf, rfl⟩ := FDComod.exists_finsupp_weight φ V v
  refine (evalVectors_pointAct _ V c _).trans ?_
  change pointHom u (FDComod.coeffMap V c _) = _
  rw [Finsupp.sum, evalVectors_tmul, one_mul, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμω := hl μ ((Submodule.ne_bot_iff _).2 ⟨_, hf μ, Finsupp.mem_support_iff.1 hμ⟩)
  have hgr := FDComod.coeffMap_mem_grading V hc (hf μ)
  rw [← FDComod.counit_coeffMap V c (f μ), ← (pointHom u).commutes, ← sub_eq_zero, ← map_sub]
  refine hu _ ?_
  rcases hμω.lt_or_eq with hμω | hμω
  · rw [counit_eq_zero_of_mem _ hgr (by rintro h; rw [sub_eq_zero] at h; exact hμω.ne (h ▸ rfl)),
      map_zero, sub_zero]
    exact attractorIdeal_le_unipotentIdeal _ _ (Ideal.subset_span ⟨_, by simpa using hμω, hgr⟩)
  · exact sub_algebraMap_counit_mem _ _ hgr (by simp [hμω])

section Square

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι Y : Type*} [AddCommGroup Y] [Finite ι] {R : RootDatum ι X Y} [R.IsReduced] {b : R.Base}
  {T : TriangularFrame φ b}

/-- A singular vector generates an irreducible representation. -/
theorem exists_hom_apply_eq {M : FDComod k H} {μ : X} {v : M} (hv : (T.weightRep M).IsSingular μ v)
    (hv0 : v ≠ 0) : ∃ (N : FDComod k H) (_ : Simple N) (f : N ⟶ M) (x : N),
      (T.weightRep N).IsSingular μ x ∧ FDComod.Hom.toLinearMap f x = v := by
  have := Fintype.ofFinite ι
  obtain ⟨N, hN, x, hx, hx0⟩ := TriangularFrame.exists_simple_isSingular hv hv0
  let w : (T.weightRep M).lowerSpan v := ⟨v, (T.weightRep M).self_mem_lowerSpan v⟩
  have hw : (Base.WeightRep.restrict hv.isStable_lowerSpan).IsSingular μ w :=
    ⟨hv.mem, fun i => Subtype.ext (hv.e_eq_zero i)⟩
  obtain ⟨G, hG⟩ := (TriangularFrame.simple_iff_isSimple.1 hN).exists_equiv
    (hv.isSimple_lowerSpan hv0) hx hx0 hw fun h => hv0 (congrArg Subtype.val h)
  have hG' := Base.WeightRep.IsHom.symm _ hG
  exact ⟨N, hN, ⟨Submodule.subtype _ ∘ₗ G.toLinearMap, TriangularFrame.mem_homSubmodule_iff.2
    ⟨hG.wt_mem, fun i a => congrArg Subtype.val (hG.map_e i a),
      fun i a => congrArg Subtype.val (hG.map_f i a)⟩⟩, G.symm w,
    ⟨hG'.wt_mem _ _ hw.mem, fun i => (hG'.map_e i w).symm.trans (by rw [hw.e_eq_zero, map_zero])⟩,
    congrArg Subtype.val (G.apply_symm_apply w)⟩

end Square

/-- **Cell functions exist** for the stabiliser of the line of a highest weight vector. -/
theorem exists_isCellFunction [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {l : X →+ ℤ} (hH : IsReductive k H)
    (B : BorelTorus k H X) (hl : B.IsDominant l) {g : GroupLike k (ParabolicFunctions B.torus l)}
    {V : FDComod k H} [Simple V] {v₀ : V} (hv₀ : v₀ ≠ 0)
    (hg : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor V
      (V.coact v₀) = v₀ ⊗ₜ[k] (g : ParabolicFunctions B.torus l))
    (hstab : ∀ {R : Type u} [CommRing R] [Algebra k R] (p : Points k H R) (c : R),
      pointAutHom p V (1 ⊗ₜ[k] v₀) = c • (1 ⊗ₜ[k] v₀ : R ⊗[k] V) →
        ∀ a ∈ attractorIdeal (innerAction B.torus) l, pointHom p a = 0) :
    ∃ d, IsCellFunction B.torus l d g := by
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨b, hb⟩ := D.exists_base_borel_eq
  have := Fintype.ofFinite ι
  have hpos : ∀ i, b.IsPos i → 0 ≤ l (R.root i) :=
    (attractorIdeal_le_borelIdeal_iff D l b).1 (hb ▸ (attractorIdeal_le_borel_iff hH B l).2 hl)
  obtain ⟨T, hT, -⟩ := D.exists_triangularFrame b (fun i => D.rootVec i)
    (fun i m => D.lie_torus m i) fun i => D.rootVec_ne_zero i
  have hLie := toSubmodule_idealLie_attractor D l
  -- the weight of `v₀`
  obtain ⟨ω, hω⟩ : ∃ ω, v₀ ∈ FDComod.weightSpace B.torus V ω := by
    let ψ := quotientHom B.torus fun a ha => apply_eq_zero_of_mem_fixedIdeal B.torus l
      (attractorIdeal_le_fixedIdeal (innerAction B.torus) l ha)
    obtain ⟨ω, hω⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.1
      (g.isGroupLikeElem_val.map ψ)
    refine ⟨ω, FDComod.mem_weightSpace.2 ?_⟩
    have h : B.torus.toCoalgHom.toLinearMap = ψ.toCoalgHom.toLinearMap ∘ₗ
      (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap := rfl
    rw [h, LinearMap.lTensor_comp_apply, hg, LinearMap.lTensor_tmul]
    exact congrArg _ hω.symm
  -- root vectors of the parabolic subgroup kill `v₀`
  have hkill : ∀ i, 0 ≤ l (R.root i) → V.lieAction (D.rootVec i) v₀ = 0 := fun i hi => by
    obtain ⟨c, hc⟩ := exists_lieAction_eq_smul hg (hLie.ge (D.rootVec_mem_torusRootSpan_iff.2 hi))
    have h1 := lieAction_rootVec_mem D hω i
    exact Submodule.disjoint_def.1 ((FDComod.iSupIndep_weightSpace B.torus V).pairwiseDisjoint
      (by simpa using R.ne_zero i)) _ h1 (hc ▸ Submodule.smul_mem _ c hω)
  have hv : (T.weightRep V).IsSingular ω v₀ := ⟨hω, fun i => by
    change V.lieAction (T.e i) v₀ = 0
    rw [hT]
    exact hkill _ (hpos _ (Base.isPos_of_mem_support i.2))⟩
  -- the coordinate of `v₀`
  obtain ⟨c, hc1, hc⟩ : ∃ c : V →ₗ[k] k, c v₀ = 1 ∧
      ∀ μ, μ ≠ ω → ∀ x ∈ FDComod.weightSpace B.torus V μ, c x = 0 := by
    classical
    obtain ⟨c, hc⟩ := Module.Projective.exists_dual_ne_zero k hv₀
    refine ⟨((c v₀)⁻¹ • c) ∘ₗ (T.weightRep V).component ω, ?_, fun μ hμ x hx => ?_⟩
    · rw [LinearMap.comp_apply, (T.weightRep V).component_apply_of_mem ω hω, if_pos rfl,
        LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hc]
    · rw [LinearMap.comp_apply, (T.weightRep V).component_apply_of_mem ω hx, if_neg hμ, map_zero]
  have hweight : ∀ μ, FDComod.weightSpace B.torus V μ ≠ ⊥ → l μ ≤ l ω := fun μ hμ => by
    have h := (TriangularFrame.simple_iff_isSimple.1 ‹Simple V›).sub_mem_closure hv hv₀ hμ
    have h1 : AddSubmonoid.closure (R.root '' b.support) ≤ (AddSubmonoid.nonneg ℤ).comap l :=
      AddSubmonoid.closure_le.2 (by
        rintro _ ⟨i, hi, rfl⟩
        exact hpos i (Base.isPos_of_mem_support hi))
    have h2 : 0 ≤ l (ω - μ) := h1 h
    rw [map_sub] at h2
    omega
  have hval : ∀ {A : Type u} [CommRing A] [Algebra k A] (p : Points k H A),
      evalVectors V c (pointAutHom p V (1 ⊗ₜ[k] v₀)) = pointHom p (FDComod.coeffMap V c v₀) :=
    fun p => evalVectors_pointAct _ V c v₀
  refine ⟨FDComod.coeffMap V c v₀, ?_, fun {A} _ _ u p hu => ?_, fun {A} _ _ p hp => ?_⟩
  · have h : ∀ t : V.carrier ⊗[k] H, Ideal.Quotient.mk (attractorIdeal (innerAction B.torus) l)
        (TensorProduct.lid k H (c.rTensor H t)) = TensorProduct.lid k _ (c.rTensor _
          ((Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor V
            t)) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x a => simp; rfl
    rw [FDComod.coeffMap_apply, h, hg, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hc1,
      one_smul]
  · rw [← hval, ← hval, map_mul]
    exact evalVectors_pointAutHom_of_unipotent hc hweight hu _
  · obtain ⟨hwt, he, -⟩ := T.weightRep_tensorObj V V
    have hvv := hv.tmul hv
    obtain ⟨U, _, f, u₀, hu, hf⟩ := exists_hom_apply_eq (T := T) (M := V.tensorObj V)
      (v := v₀ ⊗ₜ[k] v₀) (μ := ω + ω) ⟨(hwt _).le hvv.mem, fun i => (he i _).symm.trans
        (hvv.e_eq_zero i)⟩ (fun h => by
          have h1 := congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map c c) h
          simp [hc1] at h1)
    have hsq : HasSquareIn f (1 ⊗ₜ[k] v₀ : A ⊗[k] V) := ⟨1 ⊗ₜ[k] u₀, by
      rw [LinearMap.baseChange_tmul, hf]
      simp⟩
    obtain ⟨γ, hγ, h⟩ := (hsq.pointAct (pointHom p)).exists_eq_smul hc1 D hH hv hc hu hf
      ((hval p).symm ▸ hp)
    refine ⟨γ, γ⁻¹ * p, ?_, hstab _ (pointHom p (FDComod.coeffMap V c v₀)) ?_,
      mul_inv_cancel_left γ p⟩
    · have hle : orbitUnipotent D v₀ A ≤
          (subgroupPoints (unipotentIdeal (innerAction B.torus) (-l))).range :=
        (Subgroup.closure_le _).2 (by
          rintro _ ⟨i, a, hi, rfl⟩
          have hi' : 0 < (-l) (R.root i) := by
            rw [AddMonoidHom.neg_apply, neg_pos]
            exact not_le.1 fun h => hi (hkill i h)
          exact exists_subgroupPoints_eq _ fun x hx => (congrArg (Polynomial.aeval a)
            (expCurve_eq_zero_of_mem ((toSubmodule_idealLie_unipotent D (-l)).ge
              (D.rootVec_mem_rootSpan hi')) _ hx)).trans (map_zero _))
      obtain ⟨q, rfl⟩ := hle hγ
      exact fun a ha => subgroupPoints_vanish _ q ha
    · rw [map_mul, map_inv]
      refine (LinearEquiv.symm_apply_eq (pointAutHom γ V)).2 (Eq.trans h ?_)
      rw [map_smul]
      exact congrArg (· • _) (hval p)

end MainEquivalence

end
