/-
The points of a moving closed curve on a surface with boundary.
-/
import Canon.Lemmas.Manifold.BoundaryCoordinateFunction
import Canon.Lemmas.Manifold.IntersectionLoops
import Canon.Lemmas.Manifold.LoopBoundarySign
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# Closed curves which pass the boundary of a surface

When a closed curve in a three-manifold moves across the boundary of a surface, the number of its
points on the surface changes by the number of its passages, counted with signs.  The moving curve
is a map `H` of the complex plane of period `I`, where the real part is the time.

## Main results

* `Manifold.finsum_loop_sub_eq_boundary`
-/

open Module Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

section Cylinder

/-- The plane as a cover of the cylinder. -/
def timePlaneCover (z : ℂ) : ℝ × Circle :=
  (z.re, unitExp z.im)

/-- A moving closed curve as a map of the cylinder. -/
def loopCylinder {N : Type*} (H : ℂ → N) (p : ℝ × Circle) : N :=
  unitDescent (fun θ : ℝ => H (p.1 + θ * Complex.I)) p.2

/-- The map of the cylinder is the moving curve in the plane. -/
theorem loopCylinder_comp_timePlaneCover {N : Type*} {H : ℂ → N}
    (hper : ∀ z, H (z + Complex.I) = H z) : loopCylinder H ∘ timePlaneCover = H := by
  funext z
  refine (congrFun (unitDescent_comp_unitExp (c := fun θ : ℝ => H (z.re + θ * Complex.I))
    fun θ => ?_) z.im).trans (by rw [Complex.re_add_im])
  rw [← hper (z.re + θ * Complex.I)]
  push_cast
  ring_nf

/-- The differential of the real and imaginary parts. -/
theorem hasMFDerivAt_re_im (z : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun z : ℂ => (z.re, z.im)) z
      (Complex.reCLM.prod Complex.imCLM) :=
  (Complex.reCLM.hasMFDerivAt (x := z)).prodMk Complex.imCLM.hasMFDerivAt

/-- The cover of the cylinder is smooth. -/
theorem contMDiff_timePlaneCover :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ timePlaneCover :=
  Complex.reCLM.contDiff.contMDiff.prodMk (contMDiff_unitExp.comp Complex.imCLM.contDiff.contMDiff)

/-- The cover of the cylinder preserves orientation. -/
theorem preservesAt_timePlaneCover (z : ℂ) :
    timePlaneOrientation.PreservesAt (lineOrientation.prod Surface.circleOrientation)
      timePlaneCover z := by
  have h1 : timePlaneOrientation.PreservesAt (lineOrientation.prod lineOrientation)
      (fun z : ℂ => (z.re, z.im)) z := by
    have h2 : finrank ℝ (ℝ × ℝ) = 1 + 1 := by rw [finrank_prod, finrank_self]
    refine Orientation.preservesAt_of_basis_det_pos (n := 2) Complex.finrank_real_complex h2
      Complex.basisOneI (prodLineBasis (Basis.singleton (Fin 1) ℝ)) rfl
      (prodLineBasis_orientation (oN := lineOrientation) (finrank_self ℝ) rfl h2).symm ?_
    rw [(hasMFDerivAt_re_im z).mfderiv]
    have e : (fun i => (Complex.reCLM.prod Complex.imCLM) (Complex.basisOneI i)) =
        ![((1 : ℝ), (0 : ℝ)), (0, 1)] := funext fun i => by fin_cases i <;> simp
    have h3 : (prodLineBasis (Basis.singleton (Fin 1) ℝ)).det
        (fun i => (Complex.reCLM.prod Complex.imCLM) (Complex.basisOneI i)) = 1 := by
      rw [e, prodLineBasis_det]
      simp [Fin.sum_univ_two, Basis.det_apply, Basis.toMatrix_apply]
    exact one_pos.trans_eq h3.symm
  exact Orientation.PreservesAt.comp (g := Prod.map id unitExp)
    (Orientation.PreservesAt.prodMap (lineOrientation.preservesAt_id _) (preservesAt_unitExp _)
      mdifferentiableAt_id (contMDiff_unitExp.mdifferentiableAt (by simp))) h1
    (mdifferentiableAt_id.prodMap (contMDiff_unitExp.mdifferentiableAt (by simp)))
    (hasMFDerivAt_re_im z).mdifferentiableAt

/-- Every point of the cylinder is covered by one whose imaginary part lies in `[0, 1)`. -/
theorem exists_timePlaneCover_eq (a : ℝ × Circle) :
    ∃ z : ℂ, z.re = a.1 ∧ z.im ∈ Ico (0 : ℝ) 1 ∧ timePlaneCover z = a := by
  obtain ⟨θ, hθ, h⟩ := bijOn_unitExp.surjOn (mem_univ a.2)
  exact ⟨⟨a.1, θ⟩, rfl, hθ, Prod.ext rfl h⟩

/-- The cover is injective on one period. -/
theorem timePlaneCover_injOn : InjOn timePlaneCover {z : ℂ | z.im ∈ Ico (0 : ℝ) 1} :=
  fun _ hz _ hw h => Complex.ext (congrArg Prod.fst h)
    (bijOn_unitExp.injOn hz hw (congrArg Prod.snd h))

end Cylinder

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {H : ℂ → N} {g : S → N} {oS : Orientation (𝓡∂ 2) S} {oN : Orientation IN N}

omit [IsManifold (𝓡∂ 2) ∞ S] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] in
/-- A smooth moving curve gives a smooth map of the cylinder. -/
theorem contMDiff_loopCylinder (hH : ContMDiff 𝓘(ℝ, ℂ) IN ∞ H)
    (hper : ∀ z, H (z + Complex.I) = H z) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) IN ∞ (loopCylinder H) := by
  refine contMDiff_unitDescent (H := fun t : ℝ × ℝ => H (t.1 + t.2 * Complex.I))
    (hH.comp (ContDiff.contMDiff ?_)) fun t θ => ?_
  · exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  · rw [← hper (t + θ * Complex.I)]
    push_cast
    ring_nf

/-- Signs on the cylinder are signs in the plane. -/
theorem intersectionSign_comp_timePlaneCover {F : ℝ × Circle → N × ℝ} {G : S → N × ℝ}
    {o : Orientation (IN.prod 𝓘(ℝ, ℝ)) (N × ℝ)}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (IN.prod 𝓘(ℝ, ℝ)) ∞ F)
    (hG : ContMDiff (𝓡∂ 2) (IN.prod 𝓘(ℝ, ℝ)) ∞ G) (z : ℂ) (b : S) :
    intersectionSign (lineOrientation.prod Surface.circleOrientation) oS o F G
        (timePlaneCover z) b =
      intersectionSign timePlaneOrientation oS o (F ∘ timePlaneCover) G z b :=
  (DiscEmbedding.intersectionSign_comp (τ := id) o (preservesAt_timePlaneCover z)
    (oS.preservesAt_id b) (contMDiff_timePlaneCover.mdifferentiableAt (by simp))
    mdifferentiableAt_id (hF.mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp))).symm

variable [T2Space S] [T2Space N] [IN.Boundaryless] {G : Type*} [AddCommGroup G] {κ : S → G}

/-- **The jump at the boundary**: when a closed curve moves across the boundary of a surface, the
number of its points on the surface changes by the number of its passages.  The number `k z b` is
the sign of the passage, that of the frame of the two velocities of `H`, in the direction of time
and along the curve, and of the oriented direction of the boundary. -/
theorem finsum_loop_sub_eq_boundary (hN : finrank ℝ EN = 3) (hH : ContMDiff 𝓘(ℝ, ℂ) IN ∞ H)
    (hper : ∀ z, H (z + Complex.I) = H z) (hg : ContMDiff (𝓡∂ 2) IN ∞ g) (hgp : IsProperMap g)
    (hκ : IsLocallyConstant κ)
    (h₀ : Transverse 𝓘(ℝ, ℝ) (𝓡∂ 2) IN (fun θ : ℝ => H (θ * Complex.I)) g)
    (h₁ : Transverse 𝓘(ℝ, ℝ) (𝓡∂ 2) IN (fun θ : ℝ => H (1 + θ * Complex.I)) g)
    (hb₀ : ∀ θ : ℝ, ∀ b ∈ (𝓡∂ 2).boundary S, H (θ * Complex.I) ≠ g b)
    (hb₁ : ∀ θ : ℝ, ∀ b ∈ (𝓡∂ 2).boundary S, H (1 + θ * Complex.I) ≠ g b) {k : ℂ → S → ℤ}
    (hk : ∀ z : ℂ, z.re ∈ Icc 0 1 → ∀ b ∈ (𝓡∂ 2).boundary S, H z = g b →
      ∃ v : Basis (Fin 3) ℝ EN, (v.reindex (finCongr hN.symm)).orientation = oN.toFun (H z) ∧
        k z b ≠ 0 ∧ k z b = SignType.sign (v.det ![(show EN from mfderiv 𝓘(ℝ, ℂ) IN H z (1 : ℂ)),
          (show EN from mfderiv 𝓘(ℝ, ℂ) IN H z Complex.I),
          (open Classical in if oS.toFun b = SkeinsOnBranes.halfPlaneFrame.orientation then (1 : ℝ)
            else -1) • (show EN from mfderiv (𝓡∂ 2) IN g b (EuclideanSpace.single 1 1))])) :
    {q : ℂ × S | q.1.re ∈ Icc 0 1 ∧ q.1.im ∈ Ico 0 1 ∧ q.2 ∈ (𝓡∂ 2).boundary S ∧
        H q.1 = g q.2}.Finite ∧
      ∑ᶠ q ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set S), intersectionSign lineOrientation oS oN
            (fun θ : ℝ => H (θ * Complex.I)) g q.1 q.2 • κ q.2 -
          ∑ᶠ q ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set S), intersectionSign lineOrientation oS oN
            (fun θ : ℝ => H (1 + θ * Complex.I)) g q.1 q.2 • κ q.2 =
        -∑ᶠ q ∈ {q : ℂ × S | q.1.re ∈ Icc 0 1 ∧ q.1.im ∈ Ico 0 1 ∧ q.2 ∈ (𝓡∂ 2).boundary S ∧
          H q.1 = g q.2}, k q.1 q.2 • κ q.2 := by
  let f : ℝ × Circle → N := loopCylinder H
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) IN ∞ f := contMDiff_loopCylinder hH hper
  have hfσ (z : ℂ) : f (timePlaneCover z) = H z :=
    congrFun (loopCylinder_comp_timePlaneCover hper) z
  let u : ℝ → ℝ := fun x => x * (1 - x)
  have hu (x : ℝ) : HasDerivAt u (1 - 2 * x) x :=
    ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)).congr_deriv (by ring)
  have hu0 (x : ℝ) : 0 ≤ u x ↔ x ∈ Icc (0 : ℝ) 1 := by
    simp only [u, mem_Icc]
    constructor
    · intro h
      constructor <;> nlinarith
    · exact fun h => mul_nonneg h.1 (by linarith [h.2])
  have hu1 (x : ℝ) (h : u x = 0) : x = 0 ∨ x = 1 :=
    (mul_eq_zero.1 h).imp id fun h => by linarith
  let ρ : ℝ × Circle → ℝ := fun a => u a.1
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ ρ :=
    (show ContDiff ℝ ∞ u by fun_prop).contMDiff.comp contMDiff_fst
  have hA : IsCompact {a | 0 ≤ ρ a} := by
    convert (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_univ (X := Circle)) using 1
    ext a
    simp only [ρ, mem_ofPred_eq, hu0, mem_prod, mem_univ, and_true]
  -- the curves at the two ends
  have hend (z : ℂ) (hz : u z.re = 0) (b : S) (hb : b ∈ (𝓡∂ 2).boundary S) : H z ≠ g b := by
    rw [← Complex.re_add_im z]
    rcases hu1 _ hz with h | h <;> rw [h]
    · simpa using hb₀ z.im b hb
    · simpa using hb₁ z.im b hb
  have h0 (a : ℝ × Circle) (ha : ρ a = 0) (b : S) (hb : b ∈ (𝓡∂ 2).boundary S) : f a ≠ g b := by
    obtain ⟨z, hz, -, rfl⟩ := exists_timePlaneCover_eq a
    rw [hfσ]
    exact hend z ha b hb
  -- the common points with the boundary
  let oA := lineOrientation.prod Surface.circleOrientation
  have hsign {r : S → ℝ} (hr : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ r) {z : ℂ} {b : S}
      (hrb : r =ᶠ[𝓝 b] fun p => extChartAt (𝓡∂ 2) b p 0) (hz : z.re ∈ Icc 0 1)
      (hb : b ∈ (𝓡∂ 2).boundary S) (h : H z = g b) :
      intersectionSign oA oS (oN.prod lineOrientation) (fun a => (f a, (0 : ℝ)))
        (fun p => (g p, r p)) (timePlaneCover z) b = k z b := by
    obtain ⟨v, hv, -, hkv⟩ := hk z hz b hb h
    rw [intersectionSign_comp_timePlaneCover (hf.prodMk contMDiff_const) (hg.prodMk hr), hkv,
      show (fun a => (f a, (0 : ℝ))) ∘ timePlaneCover = fun x => (H x, (0 : ℝ)) from
        funext fun x => Prod.ext (hfσ x) rfl]
    exact intersectionSign_boundary_eq_sign_det hN (hH.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)) hrb hb h rfl hv
  have hT (a : ℝ × Circle) (ha : 0 ≤ ρ a) (b : S) (hb : b ∈ (𝓡∂ 2).boundary S) (h : f a = g b) :
      Bijective fun w => (sumDeriv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) IN f g a b w, w.2 0) := by
    obtain ⟨z, hz, -, rfl⟩ := exists_timePlaneCover_eq a
    obtain ⟨r, hr, -, -, hrb⟩ := exists_contMDiff_boundary_coordinate (n := 2) (finite_singleton b)
    have hz' : z.re ∈ Icc (0 : ℝ) 1 := (hu0 _).1 ha
    have h1 := hsign hr (hrb b rfl) hz' hb ((hfσ z).symm.trans h)
    obtain ⟨v, -, hk0, -⟩ := hk z hz' b hb ((hfσ z).symm.trans h)
    have h2 := (intersectionSign_ne_zero_iff.1 (h1.trans_ne hk0)).2
    rwa [show ⇑(sumDeriv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) (IN.prod 𝓘(ℝ, ℝ)) (fun a => (f a, (0 : ℝ)))
      (fun p => (g p, r p)) (timePlaneCover z) b) = _ from
        funext (sumDeriv_prodMk_coordinate (hf.mdifferentiableAt (by simp))
          (hg.mdifferentiableAt (by simp)) (hrb b rfl))] at h2
  have hQf := finite_boundary_of_bijective hf hρ hg hgp hA h0 hT
  set Q' := {q : ℂ × S | q.1.re ∈ Icc 0 1 ∧ q.1.im ∈ Ico 0 1 ∧ q.2 ∈ (𝓡∂ 2).boundary S ∧
    H q.1 = g q.2} with hQ'
  have hbij : BijOn (Prod.map timePlaneCover id) Q'
      {q : (ℝ × Circle) × S | 0 ≤ ρ q.1 ∧ q.2 ∈ (𝓡∂ 2).boundary S ∧ f q.1 = g q.2} := by
    refine ⟨fun q hq => ⟨(hu0 _).2 hq.1, hq.2.2.1, (hfσ _).trans hq.2.2.2⟩, fun q hq q' hq' h =>
      Prod.ext (timePlaneCover_injOn hq.2.1 hq'.2.1 (congrArg Prod.fst h)) (congrArg Prod.snd h :),
      fun q hq => ?_⟩
    obtain ⟨z, hz, hz1, hzq⟩ := exists_timePlaneCover_eq q.1
    exact ⟨(z, q.2), ⟨hz ▸ (hu0 _).1 hq.1, hz1, hq.2.1, (hfσ z).symm.trans (hzq ▸ hq.2.2)⟩,
      Prod.ext hzq rfl⟩
  refine ⟨hbij.finite_iff_finite.2 hQf, ?_⟩
  obtain ⟨r, hr, hr0, hrb, hrc⟩ :=
    exists_contMDiff_boundary_coordinate (n := 2) (hQf.image Prod.snd)
  -- the points at the two ends
  have hslice (z : ℂ) (hz : u z.re = 0) (b : S) :
      intersectionSign oA oS (oN.prod lineOrientation) (fun a => (f a, ρ a))
          (fun p => (g p, (0 : ℝ))) (timePlaneCover z) b =
        -SignType.sign (1 - 2 * z.re) * intersectionSign lineOrientation oS oN
          (fun θ : ℝ => H (z.re + θ * Complex.I)) g z.im b := by
    rw [intersectionSign_comp_timePlaneCover (hf.prodMk hρ) (hg.prodMk contMDiff_const),
      show (fun a => (f a, ρ a)) ∘ timePlaneCover = fun x => (H x, u x.re) from
        funext fun x => Prod.ext (hfσ x) rfl]
    exact intersectionSign_slice hN (hH.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)) (hu _) hz
  have hdim : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) + 2 = finrank ℝ EN + 1 := by
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, hN]
  have hS0 (θ : ℝ) (b : S) : intersectionSign oA oS (oN.prod lineOrientation)
      (fun a => (f a, ρ a)) (fun p => (g p, (0 : ℝ))) (0, unitExp θ) b =
        -intersectionSign lineOrientation oS oN (fun θ : ℝ => H (θ * Complex.I)) g θ b := by
    have := hslice ⟨0, θ⟩ (by simp [u]) b
    rw [show timePlaneCover ⟨0, θ⟩ = (0, unitExp θ) from rfl] at this
    simpa using this
  have hS1 (θ : ℝ) (b : S) : intersectionSign oA oS (oN.prod lineOrientation)
      (fun a => (f a, ρ a)) (fun p => (g p, (0 : ℝ))) (1, unitExp θ) b =
        intersectionSign lineOrientation oS oN (fun θ : ℝ => H (1 + θ * Complex.I)) g θ b := by
    have := hslice ⟨1, θ⟩ (by simp [u]) b
    rw [show timePlaneCover ⟨1, θ⟩ = (1, unitExp θ) from rfl,
      show (1 : ℝ) - 2 * 1 = -1 by norm_num] at this
    simpa using this
  have hdim' : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) + finrank ℝ (EuclideanSpace ℝ (Fin 2)) =
      finrank ℝ (EN × ℝ) := by rw [finrank_euclideanSpace_fin, hdim, finrank_prod, finrank_self]
  have h3 : finrank ℝ ℝ + finrank ℝ (EuclideanSpace ℝ (Fin 2)) = finrank ℝ EN := by
    rw [finrank_euclideanSpace_fin, finrank_self, hN]
  have htr : Transverse (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) (IN.prod 𝓘(ℝ, ℝ)) (fun a => (f a, ρ a))
      fun p => (g p, (0 : ℝ)) := by
    rintro ⟨x, c⟩ b he
    obtain ⟨θ, -, rfl⟩ := bijOn_unitExp.surjOn (mem_univ c)
    have hfx : H (x + θ * Complex.I) = g b := ((congrArg H (Complex.re_add_im ⟨x, θ⟩)).trans
      (hfσ ⟨x, θ⟩).symm).trans (congrArg Prod.fst he)
    refine (surjective_sumDeriv_iff_intersectionSign_ne_zero oA oS (oN.prod lineOrientation) hdim'
      he).2 ?_
    rcases hu1 x (congrArg Prod.snd he) with rfl | rfl
    · rw [hS0, neg_ne_zero]
      have hfx' : H (θ * Complex.I) = g b := by simpa using hfx
      exact (surjective_sumDeriv_iff_intersectionSign_ne_zero lineOrientation oS oN h3 hfx').1
        (h₀ θ b hfx')
    · rw [hS1]
      have hfx' : H (1 + θ * Complex.I) = g b := by simpa using hfx
      exact (surjective_sumDeriv_iff_intersectionSign_ne_zero lineOrientation oS oN h3 hfx').1
        (h₁ θ b hfx')
  have key := finsum_intersectionSign_smul_eq_boundary oA oS (oN.prod lineOrientation) hdim hf hρ hg
    hgp hA h0 hT hr hr0 hrb (fun a ha b hb h => hrc b ⟨(a, b), ⟨ha, hb, h⟩, rfl⟩) hκ htr
  rw [← finsum_mem_eq_of_bijOn (f := fun q : ℂ × S => k q.1 q.2 • κ q.2) _ hbij fun q hq =>
    congrArg (· • κ q.2) (hsign hr (hrc q.2 ⟨_, hbij.mapsTo hq, rfl⟩) hq.1 hq.2.2.1 hq.2.2.2).symm]
    at key
  rw [← key]
  -- the points on the cylinder where the function of the time vanishes
  set φ : (ℝ × Circle) × S → G := fun q => intersectionSign oA oS (oN.prod lineOrientation)
    (fun a => (f a, ρ a)) (fun p => (g p, (0 : ℝ))) q.1 q.2 • κ q.2 with hφ
  have hφ0 (q : (ℝ × Circle) × S) (hq : φ q ≠ 0) : (f q.1, ρ q.1) = (g q.2, (0 : ℝ)) := by
    by_contra h
    exact hq (by simp only [hφ, intersectionSign_of_ne (f := fun a => (f a, ρ a))
      (g := fun p => (g p, (0 : ℝ))) h, zero_smul])
  have hφf : (support φ).Finite := by
    refine (htr.finite_inter_of_subset_interior (K := {q | q.1 ∈ {a | 0 ≤ ρ a} ∧ f q.1 = g q.2} ∩
      {q | ρ q.1 = 0}) (by rw [hdim, finrank_prod, finrank_self]) (hf.prodMk hρ)
      (hg.prodMk contMDiff_const) ((isCompact_setOf_eq_of_isProperMap hf.continuous hgp
        hA).inter_right (isClosed_eq (hρ.continuous.comp continuous_fst) continuous_const))
        fun q hq => ?_).subset fun q hq => ?_
    · by_contra hb
      exact h0 q.1 hq.2 q.2 (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint q.2).2 hb) hq.1.2
    · have h := hφ0 q hq
      exact ⟨⟨⟨(congrArg Prod.snd h).ge, congrArg Prod.fst h⟩, congrArg Prod.snd h⟩, h⟩
  let P (x : ℝ) : Set ((ℝ × Circle) × S) := {q | q.1.1 = x}
  have hP (x : ℝ) : ∑ᶠ q ∈ P x, φ q =
      ∑ᶠ q ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set S), φ ((x, unitExp q.1), q.2) := by
    refine (finsum_mem_eq_of_bijOn (fun q : ℝ × S => ((x, unitExp q.1), q.2)) ⟨fun q _ => rfl,
      fun q hq q' hq' h => ?_, fun q hq => ?_⟩ fun _ _ => rfl).symm
    · exact Prod.ext (bijOn_unitExp.injOn hq.1 hq'.1 (congrArg (fun q => q.1.2) h))
        (congrArg Prod.snd h :)
    · obtain ⟨θ, hθ, h⟩ := bijOn_unitExp.surjOn (mem_univ q.1.2)
      exact ⟨(θ, q.2), ⟨hθ, trivial⟩, Prod.ext (Prod.ext hq.symm h) rfl⟩
  have hsum : ∑ᶠ q, φ q = ∑ᶠ q ∈ P 0, φ q + ∑ᶠ q ∈ P 1, φ q := by
    have hd : Disjoint (P 0) (P 1) := disjoint_left.2 fun q h h' => zero_ne_one (h.symm.trans h')
    rw [← finsum_mem_union' hd (hφf.subset inter_subset_right) (hφf.subset inter_subset_right),
      ← finsum_mem_univ]
    exact finsum_mem_inter_support_eq' _ _ _ fun q hq => ⟨fun _ => hu1 _ (congrArg Prod.snd
      (hφ0 q hq)), fun _ => trivial⟩
  rw [hsum, hP, hP]
  simp only [hφ, hS0, hS1, neg_smul, finsum_neg_distrib]
  abel

end Manifold
