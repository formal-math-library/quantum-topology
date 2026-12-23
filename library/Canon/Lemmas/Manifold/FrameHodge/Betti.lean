/-
The dimension of the harmonic one-forms is at least two when the first Betti number is.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.Lemmas.Manifold.CircleLattice.FirstBetti
import Canon.Lemmas.Manifold.CircleValuedRealisation
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold.FrameHodge.Lattice
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.PeriodSum
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.UniverseCongr
import Mathlib.Topology.Instances.Shrink

/-!
# Two independent harmonic forms

If a closed connected three-manifold with a frame has first Betti number at least two, then its
harmonic one-forms have dimension at least two: two independent homomorphisms `H₁(M) → ℤ` are
the classes of maps to the circle, and the harmonic parts of their angular forms satisfy no
relation with integral coefficients, while they lie in a lattice.

## Main results

* `Manifold.FrameHodge.exists_addMonoidHom_independent`: two independent homomorphisms.
* `Manifold.FrameHodge.two_le_of_two_le_bettiNumber`: the dimension.
-/

universe u

open Set Filter Topology MeasureTheory Module AlgebraicTopology CategoryTheory
open CircleLattice (turn)
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FrameHodge

/-- Two independent integral functionals on a finitely generated group of rank at least two. -/
theorem exists_addMonoidHom_independent {A : Type*} [AddCommGroup A] [inst : Module ℤ A]
    (hfin : Module.Finite ℤ A) (h : 2 ≤ Module.rank ℤ A) :
    ∃ α β : A →+ ℤ, ∀ a b : ℤ, a • α + b • β = 0 → a = 0 ∧ b = 0 := by
  obtain rfl : inst = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  let T := Submodule.torsion ℤ A
  have : Module.Finite ℤ (A ⧸ T) := Module.Finite.quotient ℤ T
  have : Module.Free ℤ (A ⧸ T) := Module.free_of_finite_type_torsion_free'
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (n := 2) (by exact_mod_cast h)
  have hli : LinearIndependent ℤ (fun i => T.mkQ (v i)) := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [← map_smul, ← map_sum] at hg
    obtain ⟨⟨m, hm⟩, hmg⟩ :=
      (Submodule.mem_torsion_iff _).1 ((Submodule.Quotient.mk_eq_zero T).1 hg)
    change m • ∑ i, g i • v i = 0 at hmg
    simp only [Finset.smul_sum, smul_smul] at hmg
    intro i
    exact (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 hv _ hmg i)).resolve_left
      (mem_nonZeroDivisors_iff_ne_zero.1 hm)
  have h2 : 2 ≤ Module.finrank ℤ (A ⧸ T) := by
    simpa using hli.fintype_card_le_finrank
  let b := Module.finBasis ℤ (A ⧸ T)
  set i : Fin (Module.finrank ℤ (A ⧸ T)) := ⟨0, by omega⟩
  set j : Fin (Module.finrank ℤ (A ⧸ T)) := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  refine ⟨((b.coord i).comp T.mkQ).toAddMonoidHom, ((b.coord j).comp T.mkQ).toAddMonoidHom,
    fun c d hcd => ?_⟩
  have key : ∀ k, c * b.coord i (b k) + d * b.coord j (b k) = 0 := fun k => by
    obtain ⟨x, hx⟩ := T.mkQ_surjective (b k)
    have := DFunLike.congr_fun hcd x
    simpa [hx] using this
  exact ⟨by simpa [Finsupp.single_apply, hij, hij.symm] using key i,
    by simpa [Finsupp.single_apply, hij, hij.symm] using key j⟩

/-- The turn of a continuous real function has class zero. -/
theorem isWindingHom_turn {X : Type u} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    IsWindingHom (fun x => turn (f x))
      (0 : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) →+ ℤ) := by
  refine ⟨CircleLattice.contDiff_turn.continuous.comp hf, fun x => CircleLattice.norm_turn _,
    fun σ θ hσ hθ => ?_⟩
  choose n hn using fun s => CircleLattice.turn_eq_turn_iff.1 (hθ s : turn (f (σ s)) = turn (θ s))
  have hn' : Continuous n := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 <| by
    rw [show (Int.cast : ℤ → ℝ) ∘ n = fun s => f (σ s) - θ s from funext fun s => (hn s).symm]
    exact (hf.comp σ.continuous).sub θ.continuous
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have h01 := PreconnectedSpace.constant (x := stdSimplex.vertex 0) (y := stdSimplex.vertex 1)
    inferInstance hn'
  have e0 := hn (stdSimplex.vertex 0)
  have e1 := hn (stdSimplex.vertex 1)
  rw [hσ, h01] at e0
  refine Int.cast_zero.trans ?_
  linarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] in
/-- A map to the circle with vanishing angular form is locally constant. -/
theorem isLocallyConstant_of_angularForm_eq_zero {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F)
    (h1 : ∀ x, ‖F x‖ = 1) (h : angularForm I F = 0) : IsLocallyConstant F := by
  refine (IsLocallyConstant.iff_eventually_eq F).2 fun x₀ => ?_
  obtain ⟨g, V, hV, hx₀, hg, hexp, hd⟩ := CircleLattice.exists_angle hF h1 x₀
  have : LocallyConnectedSpace M := CircleLattice.locallyConnectedSpace_of_boundaryless (I := I)
  have hsub := connectedComponentIn_subset V x₀
  obtain ⟨c, hc⟩ := CircleLattice.exists_eq_const_of_mvfderiv_eq (I := I) (f := g) (g := 0)
    hV.connectedComponentIn (isPreconnected_connectedComponentIn (x := x₀))
    (fun z hz => (hg z (hsub hz)).mdifferentiableAt (by simp))
    (fun z _ => mdifferentiableAt_const)
    (fun z hz => ContinuousLinearMap.ext fun v => by
      rw [← hd z (hsub hz) v, h]
      show (0 : ℝ) = mvfderiv I (fun _ : M => (0 : ℝ)) z v
      rw [mvfderiv_const]
      rfl)
  filter_upwards [hV.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx₀)] with z hz
  have h₁ := hc z hz
  have h₂ := hc x₀ (mem_connectedComponentIn hx₀)
  simp only [Pi.zero_apply, sub_zero] at h₁ h₂
  rw [hexp z, hexp x₀, h₁, h₂]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The harmonic forms have dimension at least two** when the first Betti number is at least
two. -/
theorem two_le_of_two_le_bettiNumber (he : IsLocalFrameOn I E ∞ e univ)
    (hb : 2 ≤ bettiNumber 1 M) {n : ℕ} {h : Fin n → M → Fin 3 → ℝ}
    (hh : ∀ k, h k ∈ harmonicForms he)
    (horth : ∀ k l, ∫ x, ∑ i, h k x i * h l x i ∂frameVolume e = if k = l then (1 : ℝ) else 0)
    (hexp : ∀ b ∈ harmonicForms he,
      b = ∑ k, (∫ x, ∑ i, b x i * h k x i ∂frameVolume e) • h k) :
    2 ≤ n := by
  obtain ⟨Φ, hs, hd, hinj, hsurj, hval⟩ := exists_harmonicClassMap he hh horth hexp
  -- a copy of the space in the lowest universe
  have := SeibergWitten.secondCountableTopology_of_compact (I := I) (M := M) (e := e) he
  have : Small.{0} M := by
    obtain ⟨B, hB, -, hBb⟩ := TopologicalSpace.exists_countable_basis M
    have : Countable B := hB.to_subtype
    refine small_of_injective (f := fun x (U : B) => x ∈ (U : Set M)) fun x y hxy => ?_
    exact inseparable_iff_eq.1
      (hBb.inseparable_iff.2 fun U hU => iff_of_eq (congrFun hxy ⟨U, hU⟩))
  let φ : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ := φ.chartedSpacePullback (H := H)
  have := φ.isManifold_pullback I (∞ : WithTop ℕ∞)
  have : T2Space (Shrink.{0} M) := φ.symm.t2Space
  have : CompactSpace (Shrink.{0} M) := φ.symm.compactSpace
  have : LocallyPathConnectedSpace (Shrink.{0} M) :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I _
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace I (Shrink.{0} M)
  have hrank := lift_bettiNumber_eq_lift_rank_of_linearEquiv (X := M) (n := 1)
    (singularHomologyCongr ℤ φ.symm 1)
  have hb' := Cardinal.lift_le.{0}.2 hb
  rw [hrank, Cardinal.lift_ofNat, Cardinal.ofNat_le_lift_iff] at hb'
  obtain ⟨α, β, hαβ⟩ := exists_addMonoidHom_independent (hN.1 1) hb'
  -- classes of maps to the circle, with their harmonic coefficients
  let S : AddSubgroup ((Fin n → ℝ) × ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Shrink.{0} M))) →+ ℤ)) :=
    AddSubgroup.closure {p | ∃ F : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ F ∧ (∀ x, ‖F x‖ = 1) ∧
      Φ p.1 = angularForm I F ∧ IsWindingHom (F ∘ φ) p.2}
  have hone : ∀ (p : (Fin n → ℝ) × _), p ∈ S → ∃ F : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ F ∧
      (∀ x, ‖F x‖ = 1) ∧ Φ p.1 = angularForm I F ∧ IsWindingHom (F ∘ φ) p.2 := fun p hp => by
    refine AddSubgroup.closure_induction (fun q hq => hq)
      ⟨fun _ => 1, contMDiff_const, fun _ => norm_one,
        by rw [Prod.fst_zero, map_zero, CircleLattice.angularForm_const], by
          have h0 := isWindingHom_turn (X := Shrink.{0} M) (f := fun _ => 0) continuous_const
          simpa [turn, Function.comp_def] using h0⟩
      (fun a c _ _ ⟨F, hF, hF1, hFa, hFw⟩ ⟨G, hG, hG1, hGc, hGw⟩ =>
        ⟨fun x => F x * G x, (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hF.prodMk_space hG),
          fun x => by simp [hF1, hG1], by
            rw [Prod.fst_add, map_add, hFa, hGc]
            funext x
            exact (angularForm_mul I (hF.mdifferentiableAt (by simp))
              (hG.mdifferentiableAt (by simp)) (hF1 x) (hG1 x)).symm,
          isWindingHom_mul hFw hGw⟩)
      (fun a _ ⟨F, hF, hF1, hFa, hFw⟩ =>
        ⟨fun x => starRingEnd ℂ (F x), Complex.conjCLE.contDiff.comp_contMDiff hF,
          fun x => by simp [hF1], by
            rw [Prod.fst_neg, map_neg, hFa, CircleLattice.angularForm_conj hF hF1],
          ⟨Complex.continuous_conj.comp hFw.1, fun x => by simp [hF1], fun σ θ hσ hθ => by
            have h1 := hFw.2.2 σ (-θ) hσ fun s => by
              have h2 := congrArg (starRingEnd ℂ) (hθ s)
              rw [Function.comp_apply, Complex.conj_conj, ← Complex.exp_conj] at h2
              rw [Function.comp_apply, h2]
              congr 1
              simp [Complex.conj_ofReal, map_ofNat]
            refine (Int.cast_neg _).trans ((congrArg Neg.neg h1).trans ?_)
            simp only [ContinuousMap.neg_apply]
            ring⟩⟩) hp
  have hex : ∀ γ, ∃ l, (l, γ) ∈ S := fun γ => by
    obtain ⟨F₀, hF₀, hw₀⟩ := exists_contMDiff_isWindingHom I (M := Shrink.{0} M) γ
    have hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ (F₀ ∘ φ.symm) := hF₀.comp (φ.contMDiff_pullback_symm I ∞)
    have hF1 : ∀ x, ‖(F₀ ∘ φ.symm) x‖ = 1 := fun x => hw₀.2.1 _
    obtain ⟨hs', hd'⟩ := CircleLattice.smooth_closed_angularForm hF hF1
    obtain ⟨l, f, hf, hlf⟩ := hsurj _ hs' hd'
    refine ⟨l, AddSubgroup.subset_closure
      ⟨fun x => (F₀ ∘ φ.symm) x * turn (-f x), ?_, ?_, ?_, ?_⟩⟩
    · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff
        (hF.prodMk_space (CircleLattice.contDiff_turn.comp_contMDiff hf.neg))
    · exact fun x => by simp [CircleLattice.norm_turn, hw₀.2.1]
    · funext x
      refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
      have hg : ContMDiff I 𝓘(ℝ) ∞ fun y => -f y := hf.neg
      have hT : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => turn (-f y) :=
        CircleLattice.contDiff_turn.comp_contMDiff hg
      rw [angularForm_mul I (hF.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp))
        (hF1 x) (CircleLattice.norm_turn _), ContinuousAlternatingMap.add_apply, hlf x v]
      have h2 : angularForm I (fun y => turn (-f y)) x ![v] = -mvfderiv I f x v := by
        refine (angularForm_exp_apply I (hg.mdifferentiableAt (by simp)) ![v]).trans ?_
        show mvfderiv I (fun y => -f y) x v = _
        rw [mvfderiv_fun_neg, neg_apply]
      rw [h2, add_neg_cancel_right]
    · have h0 := isWindingHom_mul hw₀
        (isWindingHom_turn (X := Shrink.{0} M) (f := fun x => -f (φ x))
          (hf.continuous.comp φ.continuous).neg)
      rw [add_zero] at h0
      simpa [Function.comp_def] using h0
  have hker : ∀ γ, (0, γ) ∈ S → γ = 0 := fun γ hγ => by
    obtain ⟨F, hF, hF1, hF0, hFw⟩ := hone _ hγ
    rw [map_zero] at hF0
    refine hFw.eq_zero_of_forall_eq fun x y => ?_
    exact (isLocallyConstant_of_angularForm_eq_zero hF hF1 hF0.symm).apply_eq_of_preconnectedSpace
      (φ x) (φ y)
  have hang : ∀ p ∈ S, p.1 ∈ angularCoeffs I e h := fun p hp => by
    obtain ⟨F, hF, hF1, hFl, -⟩ := hone p hp
    exact ⟨F, hF, hF1, fun x i => by rw [← hFl, hval]⟩
  obtain ⟨a, ha⟩ := hex α
  obtain ⟨c, hc⟩ := hex β
  by_contra hn
  have hc0 : c ≠ 0 := fun h0 => by
    have hz := (hαβ 0 1 (by rw [zero_smul, one_smul, hker β (h0 ▸ hc), add_zero])).2
    exact one_ne_zero hz
  -- so `n = 1` and `a` is a real multiple of `c`
  obtain ⟨r, hr⟩ : ∃ r : ℝ, a = r • c := by
    interval_cases n
    · exact absurd (Subsingleton.elim c 0) hc0
    · have hc00 : c 0 ≠ 0 := fun h0 => hc0 (funext fun i => by rw [Subsingleton.elim i 0]; exact h0)
      exact ⟨a 0 / c 0, funext fun i => by
        rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hc00]⟩
  have hmem : ∀ k : ℕ, (k : ℤ) • (a, α) - ⌊(k : ℝ) * r⌋ • (c, β) ∈ S := fun k =>
    S.sub_mem (S.zsmul_mem ha _) (S.zsmul_mem hc _)
  let l : ℕ → Fin n → ℝ := fun k => ((k : ℤ) • (a, α) - ⌊(k : ℝ) * r⌋ • (c, β)).1
  have hball : ∀ k, l k ∈ angularCoeffs I e h ∩ Metric.closedBall 0 ‖c‖ := fun k => by
    refine ⟨hang _ (hmem k), mem_closedBall_zero_iff.2 ?_⟩
    have hl : l k = Int.fract ((k : ℝ) * r) • c := by
      simp only [l, Prod.fst_sub, Prod.smul_fst, ← Int.cast_smul_eq_zsmul ℝ, hr, smul_smul,
        ← sub_smul, Int.cast_natCast, Int.fract]
    rw [hl, norm_smul, Real.norm_eq_abs, Int.abs_fract]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
  have := (finite_angular_inter_closedBall he hh horth hexp ‖c‖).to_subtype
  obtain ⟨k, k', hkk, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun k : ℕ =>
      (⟨l k, hball k⟩ : ↥(angularCoeffs I e h ∩ Metric.closedBall 0 ‖c‖))
  have hS := S.sub_mem (hmem k) (hmem k')
  set p := ((k : ℤ) • (a, α) - ⌊(k : ℝ) * r⌋ • (c, β)) -
    ((k' : ℤ) • (a, α) - ⌊(k' : ℝ) * r⌋ • (c, β))
  have hp : p = (0, ((k : ℤ) - k') • α + (⌊(k' : ℝ) * r⌋ - ⌊(k : ℝ) * r⌋) • β) := by
    refine Prod.ext ?_ ?_
    · simpa [p, l, sub_eq_zero] using congrArg Subtype.val heq
    · simp only [p, Prod.snd_sub, Prod.smul_snd, sub_smul]
      abel
  rw [hp] at hS
  have h0 := (hαβ _ _ (hker _ hS)).1
  exact hkk (by omega)

end Manifold.FrameHodge

end
