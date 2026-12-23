/-
The Liouville density of families of representations in matrix coordinates.
-/
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupCocycle
import Canon.Lemmas.WittenVolume.GroupOrbits
import Canon.Lemmas.WittenVolume.HandleCup
import Canon.Lemmas.WittenVolume.LieDictionary
import Canon.Lemmas.WittenVolume.SliceOrbitLimit

/-!
# The Liouville density in matrix coordinates

In orthonormal coordinates of a compact Lie group in matrices the density of the Goldman pairing
along a family of representations of a surface group is the square root of the determinant of
the cup product matrix in the velocities of the values at the generators.  Along a slice it is
the density of the slice chart, so a Liouville measure is known on the orbits of a slice.

## Main statements

* `Goldman.exists_pairingDensity_eq_sqrt_det`: the density of a family.
* `Goldman.exists_family_of_tuples`: families of tuples are families of representations.
* `Goldman.IsLiouvilleMeasure.slice_image`: the measure of the orbits of a slice.
-/

open Filter Function Matrix MeasureTheory Topology LieGroup LieGroup.ChartCalculus
open SymplecticVolume WittenVolume
open CharacterVariety (HomConj)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [CompactSpace G] [T2Space G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸]
  {ι : G →* 𝔸} (hι : Continuous ι) (hinj : Injective ι)
  {𝔤 : Submodule ℝ 𝔸} (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
  {ν : Type*} [Fintype ν] [DecidableEq ν] {b : Module.Basis ν ℝ E} {bs : Module.Basis ν ℝ 𝔤}
  (hbs : ∀ w, ofCoordCLM bs w = repDeriv ι (b.equivFun.symm w))
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
  (hB : ∀ v v' : E, B v v' = ∑ i, b.repr v i * b.repr v' i)
  (hO : ∀ p, adMatrix h𝔤 bs p * (adMatrix h𝔤 bs p)ᵀ = 1)
  {π : Type} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g) {c : π × π →₀ ℤ}
  (hc : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ f : π → π → ℝ,
    (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) c =
      s * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))

omit [CompleteSpace 𝔸] in
include hι hinj in
/-- **A smooth family of tuples is a smooth family of representations.** -/
theorem exists_family_of_tuples {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P}
    (hV : IsOpen V) {y : P → Fin g × Fin 2 → G}
    (hy : ∀ i, ContDiffOn ℝ ∞ (fun v => ι (y v i)) V) (hrel : ∀ v ∈ V, relator (y v) g = 1) :
    ∃ ρ : P → π →* G, (∀ γ, ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun v => ρ v γ) V) ∧
      ∀ v ∈ V, genTuple e (ρ v) = y v := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  refine ⟨fun v => if h : relator (y v) g = 1 then (exists_genTuple_eq e _ h).choose else 1,
    fun γ => ?_, fun v hv => ?_⟩
  swap
  · show genTuple e (dite _ _ _) = _
    rw [dif_pos (hrel v hv)]
    exact (exists_genTuple_eq e _ (hrel v hv)).choose_spec
  set ρ : P → π →* G :=
    fun v => if h : relator (y v) g = 1 then (exists_genTuple_eq e _ h).choose else 1
  have hval : ∀ v ∈ V, genTuple e (ρ v) = y v := fun v hv => by
    simp only [ρ, dif_pos (hrel v hv)]
    exact (exists_genTuple_eq e _ (hrel v hv)).choose_spec
  obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (e γ)
  have hγ : γ = e.symm (PresentedGroup.mk _ w) := by rw [hw, e.symm_apply_apply]
  subst hγ
  simp only [apply_symm_mk]
  intro v hv
  refine ContMDiffAt.contMDiffWithinAt ?_
  clear hw
  induction w using FreeGroup.induction_on with
  | C1 => simpa only [map_one] using contMDiffAt_const
  | of s =>
    refine ((contMDiffAt_of_contDiffAt_repComp (E := E) (y := fun v => y v (Sum.elim
      (fun j => (j, (0 : Fin 2))) (fun j => (j, 1)) s)) hι hinj
      ((hy _).contDiffAt (hV.mem_nhds hv)))).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hv] with z hz
    rw [← hval z hz, FreeGroup.lift_apply_of]
    rcases s with j | j <;> rfl
  | inv_of s ih => simp only [map_inv]; exact ih.inv
  | mul u u' hu hu' => simp only [map_mul]; exact hu.mul hu'

include hι hinj hbs hB hO hc in
/-- **The density of a family in matrix coordinates.**  The matrix of the velocities at the
generators turns the cup product matrix into the pairing. -/
theorem exists_pairingDensity_eq_sqrt_det (k : ℝ) {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin n) → π →* G} {x : EuclideanSpace ℝ (Fin n)}
    (hρ : ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (fun y => ρ y γ) x) :
    ∃ H : Matrix ((Fin g × Fin 2) × ν) (Fin n) ℝ,
      (∀ i m, fderiv ℝ (fun y => ι (genTuple e (ρ y) i)) x (EuclideanSpace.single m 1) =
        ofCoordCLM bs (fun j => H (i, j) m) * ι (genTuple e (ρ x) i)) ∧
      pairingDensity 𝓘(ℝ, E) (k • B) c ρ x = √|k| ^ n *
        √|(Hᵀ * cupMatrix (fun i => adMatrix h𝔤 bs (genTuple e (ρ x) i)) * H).det| := by
  classical
  set ξ : π → EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
    fun γ => rightLogDeriv 𝓘(ℝ, E) (fun y => ρ y γ) x with hξ
  set gen : Fin g × Fin 2 → π :=
    fun i => e.symm (PresentedGroup.of (![Sum.inl i.1, Sum.inr i.1] i.2)) with hgen
  set H : Matrix ((Fin g × Fin 2) × ν) (Fin n) ℝ :=
    Matrix.of fun ij m => b.equivFun (ξ (gen ij.1) (EuclideanSpace.single m 1)) ij.2 with hH
  refine ⟨H, fun i m => ?_, ?_⟩
  · have hd : HasFDerivAt (fun y => ι (genTuple e (ρ y) i))
        ((ContinuousLinearMap.mul ℝ 𝔸).flip (ι (ρ x (gen i))) ∘L repDeriv ι ∘L ξ (gen i)) x :=
      hasFDerivAt_repComp hι (hρ (gen i))
    rw [hd.fderiv, hbs]
    simp only [hH, Matrix.of_apply, LinearEquiv.symm_apply_apply]
    rfl
  obtain ⟨s, hs, hsum⟩ := hc
  set R : π → Matrix ν ν ℝ := fun γ => adMatrix h𝔤 bs (ρ x γ) with hR
  have hAd : ∀ γ (X : E), b.equivFun (chartAd 𝓘(ℝ, E) (ρ x γ) X) = R γ *ᵥ b.equivFun X := by
    intro γ X
    simp only [hR, adMatrix_eq_toMatrix hι hinj h𝔤 hbs]
    refine Eq.trans ?_ (LinearMap.toMatrix_mulVec_repr b b _ X).symm
    exact congrArg b.equivFun (adRepresentation_apply (E := E) (ρ x γ) X).symm
  have hRmul : ∀ a a', R (a * a') = R a * R a' := fun a a' => by
    simp only [hR, map_mul, adMatrix_mul]
  set cu : Fin n → π → ν → ℝ :=
    fun m γ => b.equivFun (ξ γ (EuclideanSpace.single m 1)) with hcu
  have hcoc : ∀ m a a', cu m (a * a') = cu m a + R a *ᵥ cu m a' := fun m a a' => by
    simp only [hcu, hξ, rightLogDeriv_map_mul 𝓘(ℝ, E) hρ a a', _root_.add_apply,
      ContinuousLinearMap.comp_apply, map_add, hAd]
  have hcu1 : ∀ m, cu m 1 = 0 := fun m => by
    have h := hcoc m 1 1
    rw [mul_one, show R 1 = 1 from matrix_one_of_mul R hRmul fun _ => hO _, one_mulVec] at h
    exact left_eq_add.1 h
  have hvel : ∀ m γ, @id E (velocity 𝓘(ℝ, E)
      (fun t : ℝ => ρ (x + t • EuclideanSpace.single m 1)) γ) =
        ξ γ (EuclideanSpace.single m 1) := by
    intro m γ
    have hf : HasFDerivAt (fun t : ℝ => x + t • EuclideanSpace.single m (1 : ℝ))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single m (1 : ℝ))) 0 :=
      (((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single m (1 : ℝ))).hasFDerivAt).const_add x
    have h0 : x + (0 : ℝ) • EuclideanSpace.single m (1 : ℝ) = x := by simp
    have hy : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (fun y => ρ y γ)
        (x + (0 : ℝ) • EuclideanSpace.single m (1 : ℝ)) := by rw [h0]; exact hρ γ
    have hcurve : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
        (fun t : ℝ => ρ (x + t • EuclideanSpace.single m (1 : ℝ)) γ) 0 :=
      hy.comp (0 : ℝ) (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const) :
        ContDiffAt ℝ ∞ (fun t : ℝ => x + t • EuclideanSpace.single m (1 : ℝ)) 0).contMDiffAt
    refine (velocity_eq_rightLogDeriv (E := E) γ hcurve).trans ?_
    rw [rightLogDeriv_comp 𝓘(ℝ, E) (y := fun y => ρ y γ)
      (f := fun t : ℝ => x + t • EuclideanSpace.single m (1 : ℝ)) (q := 0) hy hf.differentiableAt,
      hf.fderiv]
    simp [hξ]
    rfl
  have hp : ∀ m m', cupPairing 𝓘(ℝ, E) (k • B) (ρ x) c
      (velocity 𝓘(ℝ, E) fun t : ℝ => ρ (x + t • EuclideanSpace.single m 1))
      (velocity 𝓘(ℝ, E) fun t : ℝ => ρ (x + t • EuclideanSpace.single m' 1)) =
        k * s * (Hᵀ * cupMatrix (fun i => adMatrix h𝔤 bs (genTuple e (ρ x) i)) * H) m m' := by
    intro m m'
    set f : π → π → ℝ := fun a a' => k * (cu m a ⬝ᵥ (R a *ᵥ cu m' a')) with hf
    have hf1 : f 1 1 = 0 := by simp [hf, hcu1]
    have hfc : ∀ a a' d, f a' d + f a (a' * d) = f (a * a') d + f a a' := by
      intro a a' d
      have hOa : (R a)ᵀ * R a = 1 := mul_eq_one_comm.1 (hO _)
      simp only [hf, hcoc, hRmul, mulVec_add, dotProduct_add, add_dotProduct, ← mulVec_mulVec]
      rw [mulVec_dotProduct_mulVec, hOa, one_mulVec]
      ring
    have hk : handleSum (surfaceA g) (surfaceB g) (fun a a' => f (e.symm a) (e.symm a')) =
        k * handleSum (surfaceA g) (surfaceB g) (fun a a' =>
          cu m (e.symm a) ⬝ᵥ (R (e.symm a) *ᵥ cu m' (e.symm a'))) := by
      simp only [hf, handleSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hrhs := handleSum_dot_eq_cupMatrix (surfaceA g) (surfaceB g) (fun a => R (e.symm a))
      (fun a a' => by simp only [map_mul, hRmul]) (fun _ => hO _)
      (fun a => cu m (e.symm a)) (fun a => cu m' (e.symm a))
      (fun a a' => by simp only [map_mul, hcoc]) (fun a a' => by simp only [map_mul, hcoc])
      (fun ij => H ij m) (fun ij => H ij m')
      (fun i => by funext j; simp [hH, hcu, hgen, surfaceA])
      (fun i => by funext j; simp [hH, hcu, hgen, surfaceB])
      (fun i => by funext j; simp [hH, hcu, hgen, surfaceA])
      (fun i => by funext j; simp [hH, hcu, hgen, surfaceB])
    have hM : (fun i : Fin g × Fin 2 => R (e.symm (![surfaceA g i.1, surfaceB g i.1] i.2))) =
        fun i => adMatrix h𝔤 bs (genTuple e (ρ x) i) := by
      funext ⟨j, q⟩
      fin_cases q <;> rfl
    have key := hsum f hfc hf1
    rw [hk, hrhs, hM] at key
    have hterm : ∀ ab : π × π, (k • B)
        (velocity 𝓘(ℝ, E) (fun t : ℝ => ρ (x + t • EuclideanSpace.single m 1)) ab.1)
        (adRepresentation 𝓘(ℝ, E) G (ρ x ab.1)
          (velocity 𝓘(ℝ, E) (fun t : ℝ => ρ (x + t • EuclideanSpace.single m' 1)) ab.2)) =
          f ab.1 ab.2 := by
      intro ab
      rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
      refine congrArg (k * ·) ((hB _ _).trans ?_)
      show ∑ j, b.repr (@id E (velocity _ _ ab.1)) j * b.repr (@id E _) j = _
      rw [hvel, show (@id E (adRepresentation 𝓘(ℝ, E) G (ρ x ab.1)
          (velocity 𝓘(ℝ, E) (fun t : ℝ => ρ (x + t • EuclideanSpace.single m' 1)) ab.2))) =
          chartAd 𝓘(ℝ, E) (ρ x ab.1) (@id E (velocity 𝓘(ℝ, E)
            (fun t : ℝ => ρ (x + t • EuclideanSpace.single m' 1)) ab.2)) from
        adRepresentation_apply (E := E) (ρ x ab.1) _, hvel]
      exact Finset.sum_congr rfl fun j _ => by rw [hcu, ← hAd]; rfl
    calc cupPairing 𝓘(ℝ, E) (k • B) (ρ x) c _ _
        = Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) c := by
          rw [cupPairing, Finsupp.linearCombination_apply]
          exact Finsupp.sum_congr fun ab _ => by rw [hterm]
      _ = s * (k * ((fun ij => H ij m) ⬝ᵥ
            cupMatrix (fun i => adMatrix h𝔤 bs (genTuple e (ρ x) i)) *ᵥ fun ij => H ij m')) := key
      _ = _ := by
          rw [Matrix.mul_assoc, Matrix.mul_apply', show (Hᵀ m) = fun ij => H ij m from rfl]
          simp only [Matrix.mul_apply']
          ring_nf
          rfl
  rw [pairingDensity, show (Matrix.of fun m m' : Fin n => cupPairing 𝓘(ℝ, E) (k • B) (ρ x) c
      (velocity 𝓘(ℝ, E) fun t : ℝ => ρ (x + t • EuclideanSpace.single m 1))
      (velocity 𝓘(ℝ, E) fun t : ℝ => ρ (x + t • EuclideanSpace.single m' 1))) =
      (k * s) • (Hᵀ * cupMatrix (fun i => adMatrix h𝔤 bs (genTuple e (ρ x) i)) * H) from
        Matrix.ext hp, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_mul,
    show |s| = 1 by rcases hs with rfl | rfl <;> simp, mul_one,
    Real.sqrt_mul (pow_nonneg (abs_nonneg k) n)]
  congr 1
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
    Real.mul_self_sqrt (abs_nonneg k)]

variable {ec : (ν → ℝ) → G} {U₀ : Set (ν → ℝ)} {d : ℕ} {x₀ : Fin g × Fin 2 → G}

include hι hinj hbs hB hO hc in
/-- **The measure of the orbits of a slice.** -/
theorem IsLiouvilleMeasure.slice_image (k : ℝ)
    {ν' : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
      @Measure (HomConj π G) (borel (HomConj π G))}
    (hν : IsLiouvilleMeasure 𝓘(ℝ, E) (k • B) c (centralLocus π G) ν')
    (hd : ∀ φ ∈ centralLocus π G, Module.finrank ℝ (groupCohomology.H1
      (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) = d)
    (S : Slice x₀ ec U₀ ι (Fin d)) (eS : (ν ⊕ Fin d) ⊕ ν ≃ (Fin g × Fin 2) × ν)
    (hrel : ∀ u ∈ S.Bu, relator (S.τ u 0) g = 1)
    (hS : ∀ u ∈ S.Bu, ∃ H : Matrix ((Fin g × Fin 2) × ν) (Fin d) ℝ,
      coboundary₁ (fun j => adMatrix h𝔤 bs (S.τ u 0 j)) * H = 0 ∧
      (∀ i m, fderiv ℝ (fun u' => ι (S.τ u' 0 i)) u (Pi.single m 1) =
        ofCoordCLM bs (fun j => H (i, j) m) * ι (S.τ u 0 i)) ∧
      S.jac bs eS (0, u, 0) =
        √|(Hᵀ * cupMatrix (fun j => adMatrix h𝔤 bs (S.τ u 0 j)) * H).det|)
    {W : Set (Fin d → ℝ)} (hWB : W ⊆ S.Bu) (hW : MeasurableSet W) :
    ν' (toOrbit e ⁻¹' ((fun u => conjOrbit (S.τ u 0)) '' W)) =
      ENNReal.ofReal (√|k| ^ d) * ∫⁻ u in W, ENNReal.ofReal (S.jac bs eS (0, u, 0)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  set F : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) := WithLp.ofLp with hF
  set V := F ⁻¹' S.Bu with hV
  have hVo : IsOpen V := S.isOpen_Bu.preimage (PiLp.continuous_ofLp 2 _)
  have hsm : ∀ i, ContDiffOn ℝ ∞ (fun u => ι (S.τ u 0 i)) S.Bu := fun i u hu =>
    (ContDiffAt.comp (g := fun q : (Fin d → ℝ) × (ν → ℝ) => ι (S.τ q.1 q.2 i))
      (f := fun u' => (u', (0 : ν → ℝ))) u (S.contDiffAt_τ u hu 0 S.zero_mem_Bw i)
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  obtain ⟨σ, hσs, hσv⟩ := exists_family_of_tuples (E := E) hι hinj e hVo
    (y := fun v => S.τ (F v) 0)
    (fun i => (hsm i).comp (PiLp.contDiff_ofLp (p := 2)).contDiffOn fun v hv => hv)
    (fun v hv => hrel _ hv)
  have hσU : ∀ v ∈ V, σ v ∈ centralLocus π G := fun v hv => by
    rw [mem_centralLocus_iff_genTuple e, hσv v hv]
    exact fun a ha => (S.conj_τ a (F v, 0) ⟨hv, S.zero_mem_Bw⟩ (F v, 0) ⟨hv, S.zero_mem_Bw⟩
      fun i => mul_inv_eq_of_eq_mul (ha i)).1
  have hmk : ∀ v ∈ V, toOrbit e (HomConj.mk (σ v)) = conjOrbit (S.τ (F v) 0) := fun v hv => by
    rw [toOrbit_mk, hσv v hv]
  have htoInj : Injective (toOrbit (G := G) e) :=
    letI := homConjTopology π G
    (isClosedEmbedding_toOrbit e).injective
  have hinjA : Set.InjOn (fun v => HomConj.mk (σ v)) (F ⁻¹' W) := by
    intro v hv v' hv' h
    refine WithLp.ofLp_injective 2 (S.injOn_conjOrbit_τ (hWB hv) (hWB hv') ?_)
    show conjOrbit (S.τ (F v) 0) = conjOrbit (S.τ (F v') 0)
    rw [← hmk v (hWB hv), ← hmk v' (hWB hv')]
    exact congrArg (toOrbit e) h
  have himage : toOrbit e ⁻¹' ((fun u => conjOrbit (S.τ u 0)) '' W) =
      (fun v => HomConj.mk (σ v)) '' (F ⁻¹' W) := by
    refine Set.ext fun q => ⟨?_, ?_⟩
    · rintro ⟨u, hu, hq⟩
      refine ⟨WithLp.toLp 2 u, hu, htoInj ?_⟩
      exact (hmk (WithLp.toLp 2 u) (hWB hu)).trans hq
    · rintro ⟨v, hv, rfl⟩
      exact ⟨F v, hv, (hmk v (hWB hv)).symm⟩
  rw [himage, hν.2.2.1 d V σ hVo hσs (fun v hv => ⟨hσU v hv, hd _ (hσU v hv)⟩) (F ⁻¹' W)
    (fun v hv => hWB hv) ((PiLp.continuous_ofLp 2 _).measurable hW) hinjA]
  have hdens : ∀ v ∈ V, pairingDensity 𝓘(ℝ, E) (k • B) c σ v =
      √|k| ^ d * S.jac bs eS (0, F v, 0) := by
    intro v hv
    obtain ⟨H', hH', hp⟩ := exists_pairingDensity_eq_sqrt_det hι hinj h𝔤 hbs hB hO e hc k
      (ρ := σ) (x := v) fun γ => (hσs γ).contMDiffAt (hVo.mem_nhds hv)
    obtain ⟨H, -, hH, hj⟩ := hS (F v) hv
    have hHH : H' = H := by
      refine Matrix.ext fun ⟨i, j⟩ m => congrFun (f := fun j' => H' (i, j') m)
        (g := fun j' => H (i, j') m) ?_ j
      refine ofCoordCLM_injective bs ?_
      have hev : (fun y => ι (genTuple e (σ y) i)) =ᶠ[𝓝 v] fun y => ι (S.τ (F y) 0 i) := by
        filter_upwards [hVo.mem_nhds hv] with y hy
        rw [hσv y hy]
      have hd' := (((hsm i).contDiffAt (S.isOpen_Bu.mem_nhds hv)).differentiableAt
        (by simp)).hasFDerivAt.comp v (PiLp.hasFDerivAt_ofLp (p := 2) v)
      have h := hH' i m
      rw [hev.fderiv_eq, show fderiv ℝ (fun y => ι (S.τ (F y) 0 i)) v = _ from hd'.fderiv,
        ContinuousLinearMap.comp_apply, hσv v hv] at h
      have hsingle : (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ :
          EuclideanSpace ℝ (Fin d) →L[ℝ] Fin d → ℝ) (EuclideanSpace.single m 1) =
          Pi.single m 1 := rfl
      rw [hsingle, hH] at h
      have hu : ι (S.τ (F v) 0 i) * ι (S.τ (F v) 0 i)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      have h' := congrArg (· * ι (S.τ (F v) 0 i)⁻¹) h
      simpa only [mul_assoc, hu, mul_one] using h'.symm
    rw [hp, hj, hHH, hσv v hv]
  rw [setLIntegral_congr_fun ((PiLp.continuous_ofLp 2 _).measurable hW)
    (fun v hv => by rw [hdens v (hWB hv)])]
  simp only [ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) d)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact (PiLp.volume_preserving_ofLp (Fin d)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun u => ENNReal.ofReal (S.jac bs eS (0, u, 0))) W

end Goldman
