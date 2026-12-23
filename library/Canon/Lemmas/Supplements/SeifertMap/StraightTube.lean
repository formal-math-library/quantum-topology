/-
Tubes of knots straightened by a function that cuts out the knot.
-/
import Canon.Lemmas.Supplements.SeifertMap.DiscInverse
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Skein.Fibred.UnivBall

/-!
# Straight tubes

A knot of a 3-manifold on which a smooth map to the plane vanishes regularly has a tube whose disc
coordinate is, up to a positive factor, the value of the map.

## Main results

* `Supplements.exists_straightTube`: the tube, inside a given one.
* `Supplements.exists_tube_of_normalFunction`: the tube in a closed oriented 3-manifold, inside a
  given neighbourhood of the knot.
-/

open Set Function Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace Supplements

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {A : M → ℂ}

/-- Read in a tube, a map to the plane that vanishes regularly on the knot has invertible
derivatives along the discs at their centres. -/
theorem eq_zero_of_fderiv_comp_tube (T₀ : Knot.Tube K) (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ A)
    (h0 : ∀ t, A (K 0 t) = 0) (hd : ∀ t, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) A (K 0 t))) (t : ℝ)
    (w : ℂ) (hw : fderiv ℝ (A ∘ T₀ 0) (t, 0) (0, w) = 0) : w = 0 := by
  have hs : Surjective (fderiv ℝ (A ∘ T₀ 0) (t, 0)) := by
    have hc := mfderiv_comp (t, (0 : ℂ)) (hA.mdifferentiableAt (by simp))
      ((T₀.contMDiff_self 0).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hc
    have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      simp [Complex.finrank_real_complex]
    have hT := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T₀ 0) (t, 0)).toLinearMap)).1
        (T₀.mfderiv_self_injective 0 (t, 0))
    have hd' : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) A (T₀ 0 (t, 0))) := by
      rw [T₀.core]
      exact hd t
    rw [hc]
    exact hd'.comp hT
  have hG : DifferentiableAt ℝ (A ∘ T₀ 0) (t, 0) :=
    (hA.comp (T₀.contMDiff_self 0)).contDiff.differentiable (by simp) _
  have h1 : fderiv ℝ (A ∘ T₀ 0) (t, 0) (1, 0) = 0 := by
    have h := hG.hasFDerivAt.comp t (ContinuousLinearMap.inl ℝ ℝ ℂ).hasFDerivAt
    have h' : (A ∘ T₀ 0) ∘ ContinuousLinearMap.inl ℝ ℝ ℂ = fun _ => 0 := funext fun s =>
      (congrArg A (T₀.core 0 s)).trans (h0 s)
    rw [h'] at h
    exact DFunLike.congr_fun (h.unique (hasFDerivAt_const 0 t)) 1
  set B : ℂ →ₗ[ℝ] ℂ := (fderiv ℝ (A ∘ T₀ 0) (t, 0)).toLinearMap ∘ₗ LinearMap.inr ℝ ℝ ℂ with hB
  have hBs : Surjective B := fun z => by
    obtain ⟨⟨s, v⟩, rfl⟩ := hs z
    refine ⟨v, ?_⟩
    have hv : ((s, v) : ℝ × ℂ) = s • (1, 0) + (0, v) := by simp
    rw [hv, map_add, map_smul, h1, smul_zero, zero_add]
    rfl
  exact LinearMap.injective_iff_surjective.2 hBs (hw.trans (map_zero B).symm)

/-- A map to the plane that vanishes on a knot and has inverses along the discs of a tube
straightens the tube: some tube inside has its values for disc coordinate, up to the standard
embedding of the plane in a disc. -/
theorem exists_tube_of_discInverse (T₀ : Knot.Tube K) (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ A)
    (h0 : ∀ t, A (K 0 t) = 0) {r ε : ℝ} {H : ℝ × ℂ → ℂ} (hr : 0 < r) (hε : 0 < ε)
    (hinj : ∀ t, InjOn (fun w => A (T₀ 0 (t, w))) (ball 0 r))
    (hH : ContDiffOn ℝ ∞ H (univ ×ˢ ball 0 ε))
    (hGH : ∀ t, ∀ z ∈ ball (0 : ℂ) ε, H (t, z) ∈ ball 0 r ∧ A (T₀ 0 (t, H (t, z))) = z) :
    ∃ T : Knot.Tube K, (∀ t w, ∃ w' ∈ ball (0 : ℂ) r, T 0 (t, w) = T₀ 0 (t, w')) ∧
      ∀ t w, A (T 0 (t, w)) = OpenPartialHomeomorph.univBall 0 ε w := by
  have hG : ContDiff ℝ ∞ (A ∘ T₀ 0) := (hA.comp (T₀.contMDiff_self 0)).contDiff
  set ψ := OpenPartialHomeomorph.univBall (0 : ℂ) ε with hψ
  have hψm : ∀ w, ψ w ∈ ball 0 ε := ThinTube.univBall_mem_ball hε
  set q : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, H (p.1, ψ p.2)) with hq
  have hψs : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, ψ p.2) :=
    contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)
  have hqs : ContDiff ℝ ∞ q := contDiff_fst.prodMk <| contDiffOn_univ.1 <|
    hH.comp hψs.contDiffOn fun p _ => ⟨mem_univ _, hψm p.2⟩
  have hGq : ∀ t w, A (T₀ 0 (q (t, w))) = ψ w := fun t w => (hGH t _ (hψm w)).2
  have hqd : ∀ p, Injective (fderiv ℝ q p) := fun p => by
    have h1 := (hG.contDiffAt.differentiableAt (x := q p) (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun p : ℝ × ℂ => (p.1, (A ∘ T₀ 0) p)) _ (q p) :=
      hasFDerivAt_fst.prodMk h1
    have h3 := h2.comp p (hqs.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have h4 : (fun p : ℝ × ℂ => (p.1, (A ∘ T₀ 0) p)) ∘ q = fun p => (p.1, ψ p.2) :=
      funext fun p => Prod.ext rfl (hGq p.1 p.2)
    have h5 : HasFDerivAt (ψ ∘ Prod.snd) ((fderiv ℝ ψ p.2).comp (.snd ℝ ℝ ℂ)) p :=
      ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).contDiffAt.differentiableAt
        (by simp)).hasFDerivAt.comp p hasFDerivAt_snd
    rw [h4] at h3
    have h6 := h3.unique (hasFDerivAt_fst.prodMk h5)
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h7 := (DFunLike.congr_fun h6 v).symm
    rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h7
    have h8 : v.1 = 0 := congrArg Prod.fst h7
    have h9 : fderiv ℝ ψ p.2 v.2 = 0 := congrArg Prod.snd h7
    exact Prod.ext h8 (ThinTube.injective_fderiv_univBall hε p.2 (h9.trans (map_zero _).symm))
  refine ⟨{ toFun := fun _ p => T₀ 0 (q p)
            contMDiff' := fun _ => ?_
            periodic' := fun _ t w => ?_
            mfderiv_injective' := fun _ p => ?_
            injective' := fun i j s t w w' h => ?_
            core' := fun i t => ?_ }, fun t w => ⟨_, (hGH t _ (hψm w)).1, rfl⟩, fun t w => ?_⟩
  · have h := (T₀.contMDiff_self 0).comp hqs.contMDiff
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  · have h1 : H (t + 2 * π, ψ w) = H (t, ψ w) :=
      hinj t (hGH _ _ (hψm w)).1 (hGH t _ (hψm w)).1 <|
        (congrArg A (T₀.periodic 0 t _)).symm.trans
          ((hGH (t + 2 * π) _ (hψm w)).2.trans (hGH t _ (hψm w)).2.symm)
    simp only [hq, h1]
    exact T₀.periodic 0 t _
  · have h := mfderiv_comp p ((T₀.contMDiff_self 0).mdifferentiableAt (x := q p) (by simp))
      (hqs.contMDiff.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    change Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T₀ 0 ∘ q) p)
    rw [h]
    exact (T₀.mfderiv_self_injective 0 _).comp (hqd p)
  · obtain ⟨-, -, k, hk⟩ := T₀.injective h
    exact ⟨Subsingleton.elim i j, ThinTube.injective_univBall (c := 0) (r := ε)
      ((hGq s w).symm.trans ((congrArg A h).trans (hGq t w'))), k, hk⟩
  · have h1 : ψ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero 0 ε
    have h2 : H (t, 0) = 0 := hinj t (hGH t 0 (mem_ball_self hε)).1 (mem_ball_self hr) <|
      (hGH t 0 (mem_ball_self hε)).2.trans ((congrArg A (T₀.core 0 t)).trans (h0 t)).symm
    simp only [hq, h1, h2]
    rw [T₀.core, Subsingleton.elim i 0]
  · exact hGq t w

/-- **Straight tubes**: a tube of a knot contains one in which a given map to the plane that
vanishes regularly on the knot is a positive multiple of the disc coordinate. -/
theorem exists_straightTube (T₀ : Knot.Tube K) (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ A)
    (h0 : ∀ t, A (K 0 t) = 0) (hd : ∀ t, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) A (K 0 t))) :
    ∃ (T : Knot.Tube K) (ε : ℝ), 0 < ε ∧ (∀ p, T 0 p ∈ range (T₀ 0)) ∧
      ∀ t w, A (T 0 (t, w)) = ((ε / √(1 + ‖w‖ ^ 2) : ℝ) : ℂ) * w := by
  obtain ⟨r, ε, H, hr, hε, hinj, hH, hGH⟩ := exists_discInverse
    (hA.comp (T₀.contMDiff_self 0)).contDiff (fun t w => congrArg A (T₀.periodic 0 t w))
    (fun t => (congrArg A (T₀.core 0 t)).trans (h0 t)) (eq_zero_of_fderiv_comp_tube T₀ hA h0 hd)
  obtain ⟨T, hT, hAT⟩ := exists_tube_of_discInverse T₀ hA h0 hr hε hinj hH hGH
  refine ⟨T, ε, hε, fun ⟨t, w⟩ => ?_, fun t w => ?_⟩
  · obtain ⟨w', -, h⟩ := hT t w
    exact ⟨_, h.symm⟩
  · rw [hAT, Skein.Fibred.univBall_zero_apply hε, Complex.real_smul, div_eq_mul_inv]

end General

/-- **Straight tubes in closed oriented 3-manifolds**: a knot on which a map to the plane vanishes
regularly has, inside any of its neighbourhoods, a tube in which the map is a positive multiple of
the disc coordinate. -/
theorem exists_tube_of_normalFunction {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    [T2Space M] (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1) {A : M → ℂ}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ A) (h0 : ∀ t, A (K 0 t) = 0)
    (hd : ∀ t, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) A (K 0 t))) {N : Set M} (hN : IsOpen N)
    (hKN : K.carrier ⊆ N) :
    ∃ (T : Knot.Tube K) (ε : ℝ), 0 < ε ∧ (∀ p, T 0 p ∈ N) ∧
      ∀ t w, A (T 0 (t, w)) = ((ε / √(1 + ‖w‖ ^ 2) : ℝ) : ℂ) * w := by
  obtain ⟨T₀, -, hT₀⟩ := K.exists_tube_subset_of_compactSpace o hN <| by
    rintro _ ⟨t, rfl⟩
    exact hKN (mem_iUnion.2 ⟨0, t, rfl⟩)
  obtain ⟨T, ε, hε, hT, hAT⟩ := exists_straightTube T₀ hA h0 hd
  refine ⟨T, ε, hε, fun p => ?_, hAT⟩
  obtain ⟨q, hq⟩ := hT p
  exact hq ▸ hT₀ 0 q

end Supplements
