/-
A transverse section on the exterior piece of a surgery.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.FrameReading
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.RadialField
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.SmoothLocus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeExistence

/-!
# A transverse section on the exterior piece

The exterior piece of a surgery is a framed manifold mapped onto the complement of the new cores.
For a field on it which is horizontal outside a compact set, where the radial field points down,
and which runs along the new solid tori near them, there is a section, in the coordinates of the
frame, which is the radial field on the unit tori and parallel to the field along a link of space
only, where it vanishes with positive index.

## Main definitions

* `SeibergWitten.TorsionSide.IsExteriorPiece`: the piece.
* `SeibergWitten.TorsionSide.exteriorLift`: space read in the piece.

## Main results

* `SeibergWitten.TorsionSide.IsExteriorPiece.exists_transverse_section`: the section.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function Manifold Matrix Module Metric

noncomputable section

namespace SeibergWitten.TorsionSide

open Canon (differential toSphereThree tripleProduct pullVector)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Canon.Link} {o : Canon.ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {e : Fin 3 → (x : P) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {Φ : P → M}

/-- The map `Φ` is an identification of the framed manifold `P` with the complement of the new
cores of a surgery, taking the frame to positive frames. -/
structure IsExteriorPiece (L : Canon.Link) (o : Canon.ManifoldOrientation (𝓡 3) M)
    (σ : Fin L.numComponents → ℝ × ℂ → M) (e : Fin 3 → (x : P) → TangentSpace (𝓡 3) x)
    (Φ : P → M) : Prop where
  /-- It is an open embedding. -/
  isOpenEmbedding : Topology.IsOpenEmbedding Φ
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ
  /-- It misses exactly the cores. -/
  range_eq : range Φ = {q | ∀ i t, σ i (t, 0) ≠ q}
  /-- It takes the frame to positive frames. -/
  positive : ∀ x, Canon.IsPositiveFrame (o.orient (Φ x)) fun i =>
    differential (𝓡 3) (𝓡 3) Φ x (e (Fin.cast finrank_euclideanSpace_fin i) x)

/-- Space off a link, read in the exterior piece. -/
def exteriorLift [Nonempty P] (Φ : P → M) (ψ : Canon.SphereThree → M) (y : E3) : P :=
  Function.invFun Φ (ψ (toSphereThree y))

/-- Three tangent vectors in coordinates have for triple product their determinant. -/
theorem dotProduct_cross_frameCoords (x : P) (a : Fin 3 → TangentSpace (𝓡 3) x) :
    frameCoords he x (a 0) ⬝ᵥ (frameCoords he x (a 1) ⨯₃ frameCoords he x (a 2)) =
      (he.toBasisAt (mem_univ x)).det a := by
  rw [triple_product_eq_det, Basis.det_apply, ← det_transpose]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Basis.toMatrix_apply, frameCoords]

/-- A horizontal non-zero triple is parallel to no triple which points down. -/
theorem cross_ne_zero_of_horizontal {n w : Fin 3 → ℝ} (hn : n ≠ 0) (hn2 : n 2 = 0)
    (hw : w 2 ≠ 0) : n ⨯₃ w ≠ 0 := fun h => hn <| by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [cross_apply, hn2, hw] at h0 h1
  funext i
  fin_cases i <;> simp [h0, h1, hn2]

namespace IsExteriorPiece

variable (hp : IsExteriorPiece L o σ e Φ)

include hp

omit [IsManifold (𝓡 3) ∞ P] in
theorem bijective_differential (x : P) : Bijective (differential (𝓡 3) (𝓡 3) Φ x) :=
  Canon.bijective_differential (hp.isLocalDiffeomorph x) (by simp)

omit [IsManifold (𝓡 3) ∞ P] in
/-- A point of space off the link lies in the piece. -/
theorem apply_exteriorLift [Nonempty P] (g : L.IsSurgeryGluing o τ ψ σ) {y : E3}
    (hy : y ∉ L.image) : Φ (exteriorLift Φ ψ y) = ψ (toSphereThree y) := by
  refine Function.invFun_eq (show ψ (toSphereThree y) ∈ range Φ from ?_)
  rw [hp.range_eq]
  refine fun i t h => g.core_notMem i t ⟨_, fun h' => hy ?_, h.symm⟩
  obtain ⟨y', hy', e'⟩ := h'
  exact Canon.toSphereThree_injective e' ▸ hy'

omit [IsManifold (𝓡 3) ∞ P] in
/-- Off the link the lift is a local diffeomorphism, and its differential is that of space. -/
theorem exteriorLift_facts [Nonempty P] (g : L.IsSurgeryGluing o τ ψ σ) {y : E3}
    (hy : y ∉ L.image) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (exteriorLift Φ ψ) y ∧ ∀ a : E3,
      differential (𝓡 3) (𝓡 3) Φ (exteriorLift Φ ψ y)
        (differential (𝓡 3) (𝓡 3) (exteriorLift Φ ψ) y a) =
      differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y a := by
  have hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) y :=
    g.isLocalDiffeomorphAt_exterior hy
  have hL := L.isCompact_image.isClosed.isOpen_compl.mem_nhds hy
  have hev : Φ ∘ exteriorLift Φ ψ =ᶠ[𝓝 y] ψ ∘ toSphereThree :=
    eventually_of_mem hL fun z hz => hp.apply_exteriorLift g hz
  set x := exteriorLift Φ ψ y with hx
  have hΦ := hp.isLocalDiffeomorph x
  have hxy : Φ x = ψ (toSphereThree y) := hp.apply_exteriorLift g hy
  have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (exteriorLift Φ ψ) y := by
    have hcont : ContinuousAt (exteriorLift Φ ψ) y :=
      hp.isOpenEmbedding.isInducing.continuousAt_iff.2
        (hf.contMDiffAt.continuousAt.congr hev.symm)
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡 3) P hf (g := hΦ.localInverse) ?_) ?_
    · show IsLocalDiffeomorphAt _ _ _ _ (ψ (toSphereThree y))
      rw [← hxy]
      exact hΦ.localInverse_isLocalDiffeomorphAt
    · filter_upwards [hcont.eventually hΦ.localInverse_eventuallyEq_left, hev] with z hz hz'
      simp only [Function.comp_apply, id] at hz hz' ⊢
      rwa [← hz']
  refine ⟨hd, fun a => ?_⟩
  have h := mfderiv_comp y (hΦ.contMDiffAt.mdifferentiableAt (by simp))
    (hd.contMDiffAt.mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq] at h
  exact (DFunLike.congr_fun h a).symm

/-- The lift takes space positively to the frame. -/
theorem det_differential_exteriorLift_pos [Nonempty P] (g : L.IsSurgeryGluing o τ ψ σ) {y : E3}
    (hy : y ∉ L.image) :
    0 < (he.toBasisAt (mem_univ (exteriorLift Φ ψ y))).det fun k =>
      differential (𝓡 3) (𝓡 3) (exteriorLift Φ ψ) y (PiLp.basisFun 2 ℝ (Fin 3) k) := by
  set x := exteriorLift Φ ψ y
  refine det_pos_of_isPositiveFrame (o := o.orient (Φ x))
    (differential (𝓡 3) (𝓡 3) Φ x).toLinearMap (he.toBasisAt (mem_univ x)) ?_ ?_
  · have h := hp.positive x
    refine Eq.mp (congrArg _ (funext fun i => ?_)) h
    exact congrArg (differential (𝓡 3) (𝓡 3) Φ x) (he.toBasisAt_coe (mem_univ x) _).symm
  · have h := g.exterior_oriented y hy
    rw [← hp.apply_exteriorLift g hy] at h
    refine Eq.mp (congrArg _ (funext fun i => ?_)) h
    rw [ContinuousLinearMap.coe_coe, (hp.exteriorLift_facts g hy).2, PiLp.basisFun_apply]

variable [T2Space P] [SigmaCompactSpace P]

/-- **The transverse section.** -/
theorem exists_transverse_section [Nonempty P] (g : L.IsSurgeryGluing o τ ψ σ)
    {u : (x : P) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) P))
    (hu0 : ∀ x, u x ≠ 0) {K₀ : Set P} (hK₀ : IsCompact K₀)
    (hlong : ∀ x ∈ K₀, ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Φ x = σ i p → ∃ c : ℝ, c ≠ 0 ∧
      differential (𝓡 3) (𝓡 3) Φ x (u x) =
        c • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0))
    (hhor : ∀ x ∉ K₀, direction he u x 2 = 0)
    (hrad : ∀ x ∉ K₀, ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ < 1 ∧ Φ x = σ i p ∧ ∀ a : TangentSpace (𝓡 3) x,
      differential (𝓡 3) (𝓡 3) Φ x a = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (0, p.2) →
        frameCoords he x a 2 < 0) :
    ∃ (W : P → Fin 3 → ℝ) (C : Canon.Link),
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ W ∧
      (∀ j t, C.curve j t ∉ L.image ∧
        ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → σ i p ≠ ψ (toSphereThree (C.curve j t))) ∧
      (∀ x i (p : ℝ × ℂ), ‖p.2‖ < 1 → Φ x = σ i p →
        differential (𝓡 3) (𝓡 3) Φ x ((frameCoords he x).symm (W x)) =
          differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (0, p.2)) ∧
      (∀ x, (∀ j t, exteriorLift Φ ψ (C.curve j t) ≠ x) → direction he u x ⨯₃ W x ≠ 0) ∧
      (∀ j t, W (exteriorLift Φ ψ (C.curve j t)) = 0) ∧
      (∀ j t, ∃ B : E3 → E3, DifferentiableAt ℝ B (C.curve j t) ∧
        (∀ᶠ y in 𝓝 (C.curve j t), frameCoords he (exteriorLift Φ ψ y)
          (differential (𝓡 3) (𝓡 3) (exteriorLift Φ ψ) y (B y)) =
            W (exteriorLift Φ ψ y)) ∧
        ∀ a b, 0 < tripleProduct (deriv (C.curve j) t) a b →
          0 < tripleProduct (pullVector (exteriorLift Φ ψ) u (C.curve j t))
            (fderiv ℝ B (C.curve j t) a) (fderiv ℝ B (C.curve j t) b)) ∧
      ∀ j t a b, 0 < tripleProduct (deriv (C.curve j) t) a b →
        0 < direction he u (exteriorLift Φ ψ (C.curve j t)) ⬝ᵥ
          (fderiv ℝ (W ∘ exteriorLift Φ ψ) (C.curve j t) a ⨯₃
            fderiv ℝ (W ∘ exteriorLift Φ ψ) (C.curve j t) b) := by
  have := g.t2Space
  have := g.compactSpace
  have hsys := g.isTubeSystem_solid
  set n := direction he u with hn
  have hns : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n := contMDiff_direction he u hu hu0
  have hn0 : ∀ x, n x ≠ 0 := fun x h => by
    obtain ⟨c, hc, h'⟩ := exists_direction_eq_smul he u (hu0 x)
    rw [← hn, h] at h'
    exact hu0 x ((frameCoords he x).map_eq_zero_iff.1
      ((smul_eq_zero.1 h'.symm).resolve_left hc.ne'))
  have hΦinj := hp.isOpenEmbedding.injective
  have hbij := hp.bijective_differential
  set f := ψ ∘ toSphereThree with hfdef
  set l := exteriorLift Φ ψ with hldef
  have hfl : ∀ y ∉ L.image, Φ (l y) = f y := fun y hy => hp.apply_exteriorLift g hy
  let T : ℝ → Set M := fun R => ⋃ i, σ i '' (Icc 0 1 ×ˢ closedBall 0 R)
  have hT : ∀ R, IsClosed (T R) := fun R => isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod (isCompact_closedBall 0 R)).image
      (hsys.isLocalDiffeomorph i).contMDiff.continuous).isClosed
  have hTmem : ∀ R q, q ∈ T R ↔ ∃ i p, ‖(p : ℝ × ℂ).2‖ ≤ R ∧ σ i p = q := fun R q => by
    refine ⟨fun hq => ?_, fun ⟨i, p, hp', hq⟩ => mem_iUnion.2 ⟨i, (Int.fract p.1, p.2),
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.2 hp'⟩, ?_⟩⟩
    · obtain ⟨i, p, hp', rfl⟩ := mem_iUnion.1 hq
      exact ⟨i, p, mem_closedBall_zero_iff.1 hp'.2, rfl⟩
    · have hP : Function.Periodic (fun t => σ i (t, p.2)) 1 := fun t => g.solid_periodic i t p.2
      have h1 := hP.sub_int_mul_eq ⌊p.1⌋ (x := p.1)
      rw [mul_one] at h1
      exact h1.trans hq
  -- the radial field in the piece, raised by a bump at the added point
  obtain ⟨H, hHs, hH1, hH0⟩ := exists_radial_field g
  set Hp : (x : P) → TangentSpace (𝓡 3) x := fun x =>
    (ContinuousLinearEquiv.ofBijective (differential (𝓡 3) (𝓡 3) Φ x)
      (LinearMap.ker_eq_bot.2 (hbij x).1) (LinearMap.range_eq_top.2 (hbij x).2)).symm (H (Φ x))
    with hHp
  have hHpd : ∀ x, differential (𝓡 3) (𝓡 3) Φ x (Hp x) = (H (Φ x) : E3) := fun x =>
    ContinuousLinearEquiv.apply_symm_apply (ContinuousLinearEquiv.ofBijective
      (differential (𝓡 3) (𝓡 3) Φ x) (LinearMap.ker_eq_bot.2 (hbij x).1)
      (LinearMap.range_eq_top.2 (hbij x).2)) _
  have hq₀ : ∀ i p, σ i p ≠ ψ Canon.SphereThree.northPole := northPole_notMem_solid g
  obtain ⟨x₀, hx₀⟩ : ψ Canon.SphereThree.northPole ∈ range Φ := by
    rw [hp.range_eq]
    exact fun i t => hq₀ i (t, 0)
  obtain ⟨cv, hcv⟩ : ∃ cv : Fin 3 → ℝ, n x₀ ⨯₃ cv ≠ 0 := by
    by_contra! h
    refine hn0 x₀ (funext fun i => ?_)
    have h0 := congrFun (h ![1, 0, 0])
    have h1 := congrFun (h ![0, 1, 0])
    fin_cases i
    · simpa [cross_apply] using h1 2
    · simpa [cross_apply] using h0 2
    · simpa [cross_apply] using h0 1
  obtain ⟨φ, hφ0, hφ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    ((hT (15 / 8)).preimage hp.isOpenEmbedding.continuous) (isClosed_singleton (x := x₀))
    (disjoint_singleton_right.2 fun h => by
      obtain ⟨i, p, -, e'⟩ := (hTmem _ _).1 (show Φ x₀ ∈ T (15 / 8) from h)
      exact hq₀ i p (e'.trans hx₀))
  set W₀ : P → Fin 3 → ℝ := fun x => frameCoords he x (Hp x) + φ x • cv with hW₀
  have hW₀s : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ W₀ := fun x =>
    (contMDiffAt_frameCoords he (contMDiffAt_section_pullback (hp.isLocalDiffeomorph x)
      (hHs _) (Eventually.of_forall hHpd))).add (φ.contMDiff.contMDiffAt.smul contMDiffAt_const)
  have hW₀tube : ∀ x i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Φ x = σ i p →
      differential (𝓡 3) (𝓡 3) Φ x ((frameCoords he x).symm (W₀ x)) =
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (0, p.2) := fun x i p hp' e' => by
    have h0 : φ x = 0 := hφ0 (show Φ x ∈ T (15 / 8) from
      (hTmem _ _).2 ⟨i, p, hp'.trans (by norm_num), e'.symm⟩)
    rw [hW₀]
    simp only [h0, zero_smul, add_zero, LinearEquiv.symm_apply_apply]
    rw [hHpd, e']
    exact hH1 i p hp'
  have hdep : ∀ x, n x ⨯₃ W₀ x = 0 → x ∈ K₀ ∧ Φ x ∉ T 1 ∧ x ≠ x₀ := by
    intro x hx
    refine ⟨by_contra fun hK => ?_, fun hT1 => ?_, fun hx' => ?_⟩
    · obtain ⟨i, p, hp', e', h2⟩ := hrad x hK
      have h3 := h2 _ (hW₀tube x i p hp'.le e')
      rw [LinearEquiv.apply_symm_apply] at h3
      exact cross_ne_zero_of_horizontal (hn0 x) (hhor x hK) h3.ne hx
    · obtain ⟨i, p, hp', e'⟩ := (hTmem _ _).1 hT1
      by_cases hK : x ∈ K₀
      · obtain ⟨c, hc, hcu⟩ := hlong x hK i p hp' e'.symm
        obtain ⟨c', hc', hnu⟩ := exists_direction_eq_smul he u (hu0 x)
        rw [← hn] at hnu
        rw [hnu, map_smul, LinearMap.smul_apply, smul_eq_zero_iff_right hc'.ne'] at hx
        refine crossProduct_ne_zero_iff_linearIndependent.2 ?_ hx
        refine LinearIndependent.pair_iff.2 fun s t hst => ?_
        have h1 : s • u x + t • (frameCoords he x).symm (W₀ x) = 0 :=
          (frameCoords he x).injective (by simpa using hst)
        have h2 : differential (𝓡 3) (𝓡 3) Φ x
            (s • (u x : E3) + t • ((frameCoords he x).symm (W₀ x) : E3)) =
            differential (𝓡 3) (𝓡 3) Φ x (0 : E3) :=
          congrArg (differential (𝓡 3) (𝓡 3) Φ x) h1
        have hlin : ∀ (a b : E3) (r r' : ℝ), differential (𝓡 3) (𝓡 3) Φ x (r • a + r' • b) =
            r • differential (𝓡 3) (𝓡 3) Φ x a + r' • differential (𝓡 3) (𝓡 3) Φ x b := by
          simp
        replace h2 := (hlin (u x) _ s t).symm.trans h2
        rw [hcu, hW₀tube x i p hp' e'.symm, smul_smul, ← map_smul, ← map_smul, ← map_add] at h2
        have h3 := (Canon.bijective_differential (hsys.isLocalDiffeomorph i p) (by simp)).1
          (h2.trans ((map_zero _).trans (map_zero _).symm))
        have hz : p.2 ≠ 0 := fun hz => by
          have hr : Φ x ∈ range Φ := mem_range_self x
          rw [hp.range_eq] at hr
          exact hr i p.1 (e' ▸ congrArg (σ i) (Prod.ext rfl hz.symm))
        simp [Prod.ext_iff, hc] at h3
        exact ⟨h3.1, h3.2.resolve_right hz⟩
      · obtain ⟨j, q, hq, eq', h2⟩ := hrad x hK
        have h3 := h2 _ (hW₀tube x j q hq.le eq')
        rw [LinearEquiv.apply_symm_apply] at h3
        exact cross_ne_zero_of_horizontal (hn0 x) (hhor x hK) h3.ne hx
    · subst hx'
      have h0 : Hp x = 0 := (hbij x).1 (by
        rw [hHpd, hx₀, hH0 _ fun i p _ => hq₀ i p]
        exact (map_zero _).symm)
      refine hcv ?_
      simpa [hW₀, h0, hφ1 rfl] using hx
  -- read in space
  set U := L.imageᶜ ∩ f ⁻¹' (T 1)ᶜ with hUdef
  have hfc : ContinuousOn f L.imageᶜ := fun y hy =>
    (g.isLocalDiffeomorphAt_exterior hy).contMDiffAt.continuousAt.continuousWithinAt
  have hU : IsOpen U :=
    hfc.isOpen_inter_preimage L.isCompact_image.isClosed.isOpen_compl (hT 1).isOpen_compl
  have hl : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ l y := fun y hy =>
    (hp.exteriorLift_facts g hy.1).1
  set A := pullVector l u
  set B := pullVector l fun x => (frameCoords he x).symm (W₀ x)
  have hsm : ∀ {s : (x : P) → TangentSpace (𝓡 3) x},
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle (𝓡 3) P)) →
      ContDiffOn ℝ ∞ (pullVector l s) U := fun hs y hy =>
    (contMDiffAt_section_modelSpace_iff.1 (contMDiffAt_section_pullback (hl y hy) (hs _)
      (eventually_of_mem (hU.mem_nhds hy) fun z hz =>
        Canon.differential_pullVector (hl z hz)))).contDiffWithinAt
  have hA : ContDiffOn ℝ ∞ A U := hsm hu
  have hB : ContDiffOn ℝ ∞ B U := hsm (contMDiff_section_of_frameCoords he hW₀s)
  have hdA : ∀ y ∈ U, differential (𝓡 3) (𝓡 3) l y (A y) = (u (l y) : E3) := fun y hy =>
    Canon.differential_pullVector (hl y hy)
  have hdB : ∀ y ∈ U, differential (𝓡 3) (𝓡 3) l y (B y) =
      ((frameCoords he (l y)).symm (W₀ (l y)) : E3) := fun y hy =>
    Canon.differential_pullVector (hl y hy)
  have hA0 : ∀ y ∈ U, A y ≠ 0 := fun y hy h => hu0 (l y) (by
    show (u (l y) : E3) = 0
    rw [← hdA y hy, h]
    exact map_zero _)
  have hcross : ∀ y ∈ U, ∀ b : E3, LinearIndependent ℝ ![A y, b] ↔
      n (l y) ⨯₃ frameCoords he (l y) (differential (𝓡 3) (𝓡 3) l y b) ≠ 0 := by
    intro y hy b
    obtain ⟨c, hc, hnu⟩ := exists_direction_eq_smul he u (hu0 (l y))
    rw [← hn] at hnu
    rw [hnu, map_smul, LinearMap.smul_apply, smul_ne_zero_iff,
      and_iff_right hc.ne', crossProduct_ne_zero_iff_linearIndependent]
    let Lc : E3 →ₗ[ℝ] (Fin 3 → ℝ) := (frameCoords he (l y)).toLinearMap.comp
      (differential (𝓡 3) (𝓡 3) l y).toLinearMap
    have hL : Injective Lc := (frameCoords he (l y)).injective.comp
      (Canon.bijective_differential (hl y hy) (by simp)).1
    rw [← Lc.linearIndependent_iff_of_injOn hL.injOn, show Lc ∘ ![A y, b] =
      ![frameCoords he (l y) (u (l y)),
        frameCoords he (l y) (differential (𝓡 3) (𝓡 3) l y b)] from funext fun i => by
        fin_cases i
        · exact congrArg (frameCoords he (l y)) (hdA y hy)
        · rfl]
  set D := {x | n x ⨯₃ W₀ x = 0}
  have hD : IsCompact D := hK₀.of_isClosed_subset
    (isClosed_eq (contMDiff_cross hns hW₀s).continuous continuous_const)
    fun x hx => (hdep x hx).1
  have hDU : ∀ x ∈ D, ∃ y ∈ U, f y = Φ x := by
    intro x hx
    obtain ⟨-, hT1, hne⟩ := hdep x hx
    rcases g.cover (Φ x) with ⟨z, hz, e'⟩ | ⟨i, t, e'⟩
    · have hz' : z ≠ Canon.SphereThree.northPole := fun h => hne (hΦinj (by rw [hx₀, ← e', h]))
      obtain ⟨y, rfl⟩ : z ∈ range toSphereThree :=
        Canon.range_toSphereThree ▸ hz'
      exact ⟨y, ⟨fun hy => hz ⟨y, hy, rfl⟩, fun h => hT1 (e' ▸ h)⟩, e'⟩
    · exact absurd ((hTmem 1 _).2 ⟨i, (t, 0), by simp, e'⟩) hT1
  have hinjU : InjOn f U := fun y hy z hz h => Canon.toSphereThree_injective
    (g.exterior_injective (fun ⟨a, ha, e'⟩ => hy.1 (Canon.toSphereThree_injective e' ▸ ha))
      (fun ⟨a, ha, e'⟩ => hz.1 (Canon.toSphereThree_injective e' ▸ ha)) h)
  have hlU : ∀ y ∈ U, ∀ x, f y = Φ x → l y = x := fun y hy x h =>
    hΦinj ((hfl y hy.1).trans h)
  set K := U ∩ l ⁻¹' D
  have hK : IsCompact K := by
    have hemb : Topology.IsOpenEmbedding (U.domRestrict f) :=
      g.isOpenEmbedding_spatial.comp (Topology.IsOpenEmbedding.of_comp
        (f := inclusion inter_subset_left)
        L.isCompact_image.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
        hU.isOpenEmbedding_subtypeVal)
    have h1 : IsCompact (U.domRestrict f ⁻¹' (Φ '' D)) :=
      hemb.isInducing.isCompact_preimage' (hD.image hp.isOpenEmbedding.continuous) fun q hq => by
        obtain ⟨x, hx, rfl⟩ := hq
        obtain ⟨y, hy, e'⟩ := hDU x hx
        exact ⟨⟨y, hy⟩, e'⟩
    have h2 := h1.image continuous_subtype_val
    convert h2 using 1
    ext y
    constructor
    · exact fun hy => ⟨⟨y, hy.1⟩, ⟨l y, hy.2, hfl y hy.1.1⟩, rfl⟩
    · rintro ⟨⟨z, hz⟩, ⟨x, hx, e'⟩, rfl⟩
      exact ⟨hz, show l z ∈ D by rw [hlU z hz x e'.symm]; exact hx⟩
  have hind : ∀ y ∈ U, y ∉ K → LinearIndependent ℝ ![A y, B y] := fun y hy hyK => by
    rw [hcross y hy, hdB y hy, LinearEquiv.apply_symm_apply]
    exact fun h => hyK ⟨hy, h⟩
  obtain ⟨K', B', C, hK', hK'U, hBK, hB', hCK, hCind, hC0⟩ :=
    exists_smooth_transverseLocus hU hA hB hA0 hK inter_subset_left hind
  -- back on the piece
  classical
  let Wp : E3 → Fin 3 → ℝ := fun y =>
    frameCoords he (l y) (differential (𝓡 3) (𝓡 3) l y (B' y))
  let W : P → Fin 3 → ℝ := fun x => if h : ∃ y ∈ K', l y = x then Wp h.choose else W₀ x
  have hlinj : InjOn l U := fun y hy z hz h => hinjU hy hz (by
    rw [← hfl y hy.1, ← hfl z hz.1, h])
  have hWl : ∀ y ∈ U, W (l y) = Wp y := by
    intro y hy
    by_cases h : ∃ z ∈ K', l z = l y
    · simp only [W, dif_pos h]
      rw [hlinj (hK'U h.choose_spec.1) hy h.choose_spec.2]
    · simp only [W, dif_neg h]
      rw [show Wp y = _ from rfl]
      simp only [Wp, hBK fun hy' => h ⟨y, hy', rfl⟩, hdB y hy, LinearEquiv.apply_symm_apply]
  have hlK : IsCompact (l '' K') := hK'.image_of_continuousOn fun y hy =>
    (hl y (hK'U hy)).contMDiffAt.continuousAt.continuousWithinAt
  have hWout : ∀ x ∉ l '' K', W x = W₀ x := fun x hx => dif_neg fun ⟨y, hy, e'⟩ =>
    hx ⟨y, hy, e'⟩
  have hC : ∀ j t, C.curve j t ∈ U := fun j t => hK'U (hCK (mem_iUnion.2 ⟨j, t, rfl⟩))
  have hW : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ W := by
    intro x
    by_cases hx : x ∈ l '' K'
    · obtain ⟨y, hy, rfl⟩ := hx
      have hs := contMDiffAt_section_of_differential (hl y (hK'U hy))
        (b := B') (s := fun z => (frameCoords he z).symm (W z))
        (contMDiffAt_section_modelSpace_iff.2 (hB'.contDiffAt (hU.mem_nhds (hK'U hy))))
        (eventually_of_mem (hU.mem_nhds (hK'U hy)) fun z hz => by
          show differential (𝓡 3) (𝓡 3) l z (B' z) = _
          rw [hWl z hz]
          exact ((frameCoords he (l z)).symm_apply_apply _).symm)
      exact (contMDiffAt_frameCoords he hs).congr_of_eventuallyEq
        (Eventually.of_forall fun z => ((frameCoords he z).apply_symm_apply _).symm)
    · exact hW₀s.contMDiffAt.congr_of_eventuallyEq
        (eventually_of_mem (hlK.isClosed.isOpen_compl.mem_nhds hx) hWout)
  refine ⟨W, C, hW, fun j t => ⟨(hC j t).1, fun i p hp' e' => (hC j t).2
      ((hTmem 1 _).2 ⟨i, p, hp', e'⟩)⟩, fun x i p hp' e' => ?_, fun x hx => ?_,
    fun j t => ?_,
    fun j t => ⟨B', (hB'.contDiffAt (hU.mem_nhds (hC j t))).differentiableAt (by simp),
      eventually_of_mem (hU.mem_nhds (hC j t)) fun y hy => (hWl y hy).symm, (hC0 j t).2⟩,
    fun j t a b hab => ?_⟩
  · rw [hWout x fun ⟨y, hy, hyx⟩ => (hK'U hy).2 ((hTmem 1 _).2 ⟨i, p, hp'.le, ?_⟩)]
    · exact hW₀tube x i p hp'.le e'
    · show σ i p = f y
      rw [← hfl y (hK'U hy).1, hyx, e']
  · by_cases hxK : x ∈ l '' K'
    · obtain ⟨y, hy, rfl⟩ := hxK
      rw [hWl y (hK'U hy)]
      refine (hcross y (hK'U hy) (B' y)).1 (hCind y (hK'U hy) fun hyC => ?_)
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hyC
      exact hx j t rfl
    · rw [hWout x hxK]
      intro h
      obtain ⟨y, hy, e'⟩ := hDU x h
      obtain rfl := hlU y hy x e'
      have hyK : y ∉ K' := fun h' => hxK ⟨y, h', rfl⟩
      have h1 := (hcross y hy (B' y)).1 (hCind y hy fun hc => hyK (hCK hc))
      rw [hBK hyK, hdB y hy, LinearEquiv.apply_symm_apply] at h1
      exact h1 h
  · rw [hWl _ (hC j t)]
    simp only [Wp, (hC0 j t).1]
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  · set y := C.curve j t
    have hy : y ∈ U := hC j t
    set Lc : E3 → Fin 3 → (Fin 3 → ℝ) := fun z k =>
      frameCoords he (l z) (differential (𝓡 3) (𝓡 3) l z (PiLp.basisFun 2 ℝ (Fin 3) k))
      with hLc
    have hexp : ∀ z, ∀ v : E3, frameCoords he (l z) (differential (𝓡 3) (𝓡 3) l z v) =
        ∑ k, v k • Lc z k := fun z v => by
      have h : differential (𝓡 3) (𝓡 3) l z v = ∑ k, v k •
          differential (𝓡 3) (𝓡 3) l z (PiLp.basisFun 2 ℝ (Fin 3) k) := by
        conv_lhs => rw [← (PiLp.basisFun 2 ℝ (Fin 3)).sum_repr v]
        simp only [map_sum, map_smul, PiLp.basisFun_repr]
      exact (congrArg (frameCoords he (l z)) h).trans ((map_sum (frameCoords he (l z)) _ _).trans
        (Finset.sum_congr rfl fun k _ => map_smul (frameCoords he (l z)) _ _))
    have hLs : ∀ k, ContDiffAt ℝ ∞ (fun z => Lc z k) y := fun k => by
      obtain ⟨Ψ, hyΨ, hΨ⟩ := hl y hy
      have hon : ContMDiffOn (𝓡 3) (𝓡 3) ∞ l Ψ.source := Ψ.contMDiffOn_toFun.congr hΨ
      have ht : ContMDiffAt (𝓡 3).tangent (𝓡 3).tangent ∞ (tangentMapWithin (𝓡 3) (𝓡 3) l
          Ψ.source) (⟨y, PiLp.basisFun 2 ℝ (Fin 3) k⟩ : TangentBundle (𝓡 3) E3) :=
        (hon.contMDiffOn_tangentMapWithin le_rfl Ψ.open_source.uniqueMDiffOn).contMDiffAt
          ((Ψ.open_source.preimage (FiberBundle.continuous_proj E3 (TangentSpace (𝓡 3)))
            ).mem_nhds hyΨ)
      have hc : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fun z : E3 =>
          (⟨z, PiLp.basisFun 2 ℝ (Fin 3) k⟩ : TangentBundle (𝓡 3) E3)) y :=
        contMDiffAt_section_modelSpace_iff.2 contDiffAt_const
      refine contMDiffAt_iff_contDiffAt.1 ((ContMDiffAt.comp y
        (g := fun p : TangentBundle (𝓡 3) P => fun i => he.coeff i p.1 p.2)
        (Manifold.contMDiff_frame_coeff_totalSpace he).contMDiffAt
        (ht.comp_of_eq hc rfl)).congr_of_eventuallyEq ?_)
      filter_upwards [Ψ.open_source.mem_nhds hyΨ] with z hz
      simp only [Function.comp_apply, tangentMapWithin, hLc,
        mfderivWithin_of_isOpen Ψ.open_source hz]
      exact funext fun i => frameCoords_apply he _ _ i
    have hB'd := ((hB'.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have hsum : HasFDerivAt (fun z => ∑ k, B' z k • Lc z k)
        (∑ k, ((EuclideanSpace.proj k).comp (fderiv ℝ B' y)).smulRight (Lc y k)) y := by
      refine (HasFDerivAt.fun_sum fun k _ => (((EuclideanSpace.proj k).hasFDerivAt.comp y
        hB'd).smul ((hLs k).differentiableAt (by simp)).hasFDerivAt)).congr_fderiv ?_
      simp [show B' y = 0 from (hC0 j t).1]
    have hd : HasFDerivAt (W ∘ l)
        (∑ k, ((EuclideanSpace.proj k).comp (fderiv ℝ B' y)).smulRight (Lc y k)) y :=
      hsum.congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hy) fun z hz =>
        (hWl z hz).trans (hexp z (B' z)))
    have hval : ∀ v, fderiv ℝ (W ∘ l) y v =
        frameCoords he (l y) (differential (𝓡 3) (𝓡 3) l y (fderiv ℝ B' y v)) := fun v => by
      rw [hd.fderiv, hexp]
      simp
    obtain ⟨c, hc, hnu⟩ := exists_direction_eq_smul he u (hu0 (l y))
    rw [← hn] at hnu
    rw [hval, hval, hnu, smul_dotProduct, smul_eq_mul]
    refine mul_pos hc ?_
    have hpos : 0 < tripleProduct (A y) (fderiv ℝ B' y a) (fderiv ℝ B' y b) :=
      (hC0 j t).2 a b hab
    let s : Fin 3 → E3 := ![A y, fderiv ℝ B' y a, fderiv ℝ B' y b]
    let d : Fin 3 → TangentSpace (𝓡 3) (l y) := fun i => differential (𝓡 3) (𝓡 3) l y (s i)
    have h := dotProduct_cross_frameCoords (he := he) (l y) d
    rw [show d 0 = u (l y) from hdA y hy] at h
    refine lt_of_lt_of_eq ?_ h.symm
    have hdet := det_map_eq_mul (he.toBasisAt (mem_univ (l y))) (PiLp.basisFun 2 ℝ (Fin 3))
      (differential (𝓡 3) (𝓡 3) l y).toLinearMap s
    refine lt_of_lt_of_eq (mul_pos (hp.det_differential_exteriorLift_pos (he := he) g hy.1) ?_)
      hdet.symm
    rwa [← tripleProduct_eq_det]

end IsExteriorPiece

end SeibergWitten.TorsionSide
