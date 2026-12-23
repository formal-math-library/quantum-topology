import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.HandleCocycles
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LinkExteriorClasses
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TorusCocycle
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedFilling

/-!
# The values of the cocycles of a filling on the attaching circles

On a tube of the attaching link a closed cochain of the exterior turns with its values on the
longitude and on the meridian. A cocycle of the filling which vanishes below and above the middle
band gives a closed cochain of the exterior of the attaching circles in the lower level, whose
values on the meridians and on the longitudes are minus those of the cocycle on the triangles
across the cocores and the cores.

## Main results

* `Canon.Bordism.MiddleHandles.exists_eq_turns_tube`;
* `Canon.Bordism.MiddleHandles.exists_exteriorCochain`
-/

noncomputable section

open Set Filter Topology
open scoped Real ComplexConjugate

namespace Canon

open BoxCochain

/-- The first coordinate of a pair of nonzero numbers. -/
def firstOfPair : C(nonzeroPairs, ℂ) := ⟨fun p => p.1.1, by fun_prop⟩

/-- The second coordinate of a pair of nonzero numbers. -/
def secondOfPair : C(nonzeroPairs, ℂ) := ⟨fun p => p.1.2, by fun_prop⟩

/-- The pair of a nonzero number's direction and the number, as a point of the solid torus. -/
def pairDirection : C(nonzeroPairs, Circle × ℂ) :=
  ⟨fun p => (⟨‖p.1.1‖⁻¹ • p.1.1, by
    simp [Submonoid.unitSphere, norm_ne_zero_iff.2 p.2.1]⟩, p.1.2),
    (Continuous.subtype_mk (((continuous_fst.comp continuous_subtype_val).norm.inv₀
      fun p : nonzeroPairs => norm_ne_zero_iff.2 p.2.1).smul
        (continuous_fst.comp continuous_subtype_val))
      fun p : nonzeroPairs => by simp [Submonoid.unitSphere, norm_ne_zero_iff.2 p.2.1]).prodMk
      (continuous_snd.comp continuous_subtype_val)⟩

theorem pairDirection_of_circle (z : Circle) {w : ℂ} (hw : w ≠ 0) :
    pairDirection ⟨((z : ℂ), w), z.coe_ne_zero, hw⟩ = (z, w) :=
  Prod.ext (Subtype.ext (show ‖(z : ℂ)‖⁻¹ • (z : ℂ) = z by
    rw [Circle.norm_coe, inv_one, one_smul])) rfl

/-- Closed cochains pull back to closed ones. -/
theorem IsClosedOn.comp_continuous {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    {u : SingularSimplex Y (n + 1) → ℝ} (hu : IsClosedOn u univ) (g : C(X, Y)) :
    IsClosedOn (fun e => u (g.comp e)) univ := fun c _ => by
  have h := hu (pushChain g (n + 2) c) (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top _)
  rw [← pushChain_singularBoundary] at h
  exact (DFunLike.congr_fun (singularChains_addHom_ext (f := evalChain fun e => u (g.comp e))
    (g := (evalChain u).comp (pushChain g (n + 1))) fun σ => by simp) _).trans h

/-- The turns of the standard loop are one. -/
theorem planeTurns_circleEdge {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) (a : C(X, ℂ))
    (h : ∀ z : Circle, a (γ z) = z) : planeTurns a (circleEdge γ) = 1 := by
  let L : C(stdSimplex ℝ (Fin 2), ℂ) :=
    ⟨fun t => ((2 * π * t 1 : ℝ) : ℂ) * Complex.I, (Complex.continuous_ofReal.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))).mul
          continuous_const⟩
  rw [planeTurns_eq L fun t => ((h _).trans (Circle.coe_exp _)).symm]
  simp [L, simplexVertex]

/-- A function constant along an edge does not turn. -/
theorem planeTurns_eq_zero_of_const {X : Type} [TopologicalSpace X] {a : C(X, ℂ)}
    {e : SingularSimplex X 1} {c : ℂ} (hc : c ≠ 0) (h : ∀ t, a (e t) = c) :
    planeTurns a e = 0 := by
  rw [planeTurns_eq (ContinuousMap.const _ (Complex.log c)) fun t => by
    rw [ContinuousMap.const_apply, Complex.exp_log hc, h]]
  simp

namespace Bordism.MiddleHandles

variable {M : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}
  {N N' : ClosedOrientedManifold 3} {f : W.carrier → ℝ} {a b : ℝ} {ι : N.carrier → W.carrier}
  {ι' : N'.carrier → W.carrier} {H : W.MiddleHandles f a b ι ι'} {l h : ℝ}

variable (H) in
theorem continuous_tube (j : Fin H.count) : Continuous (H.tube j) :=
  (H.gluing.link.tube j).isOpenEmbedding.continuous

variable (H) in
theorem tube_notMem_circles (j : Fin H.count) {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    H.tube j p ∈ (⋃ i, coreCircle (H.tube i))ᶜ :=
  H.gluing.tube_notMem_cores j hp

variable (H) in
/-- A tube off its core, on the pairs of nonzero numbers. -/
def tubePairs (j : Fin H.count) : C(nonzeroPairs, ↥(⋃ i, coreCircle (H.tube i))ᶜ) :=
  ⟨fun p => ⟨H.tube j (pairDirection p), H.tube_notMem_circles j (p := pairDirection p) p.2.2⟩,
    ((H.continuous_tube j).comp pairDirection.continuous).subtype_mk _⟩

/-- On a tube a closed cochain of the exterior turns with its values on the longitude and the
meridian. -/
theorem exists_eq_turns_tube (j : Fin H.count)
    {u : SingularSimplex ↥(⋃ i, coreCircle (H.tube i))ᶜ 1 → ℝ} (hu : IsClosedOn u univ)
    (μ lam : C(Circle, ↥(⋃ i, coreCircle (H.tube i))ᶜ))
    (hμ : ∀ z, (μ z : N.carrier) = H.tube j (1, (z : ℂ)))
    (hlam : ∀ z, (lam z : N.carrier) = H.tube j (z, 1)) :
    ∃ k : nonzeroPairs → ℝ, ∀ e : SingularSimplex nonzeroPairs 1,
      u ((H.tubePairs j).comp e) = u (circleEdge lam) * planeTurns firstOfPair e +
        u (circleEdge μ) * planeTurns secondOfPair e +
          (k (e (simplexVertex 1)) - k (e (simplexVertex 0))) := by
  obtain ⟨A, B, k, hk⟩ := exists_eq_turns_of_isClosedOn (hu.comp_continuous (H.tubePairs j))
  let q₁ : C(Circle, nonzeroPairs) :=
    ⟨fun z => ⟨((z : ℂ), 1), z.coe_ne_zero, one_ne_zero⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let q₂ : C(Circle, nonzeroPairs) :=
    ⟨fun z => ⟨(1, (z : ℂ)), one_ne_zero, z.coe_ne_zero⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hv : ∀ q : C(Circle, nonzeroPairs), k (circleEdge q (simplexVertex 1)) -
      k (circleEdge q (simplexVertex 0)) = 0 := fun q => by
    simp [circleEdge, simplexVertex]
  have h₁ : (H.tubePairs j).comp (circleEdge q₁) = circleEdge lam :=
    ContinuousMap.ext fun t => Subtype.ext
      ((congrArg (H.tube j) (pairDirection_of_circle _ one_ne_zero)).trans (hlam _).symm)
  have h₂ : (H.tubePairs j).comp (circleEdge q₂) = circleEdge μ :=
    ContinuousMap.ext fun t => Subtype.ext
      ((congrArg (H.tube j) (pairDirection_of_circle 1 (Circle.coe_ne_zero _))).trans (hμ _).symm)
  have hA : u (circleEdge lam) = A := by
    have h := hk (circleEdge q₁)
    rw [h₁, hv, show planeTurns (⟨fun p : nonzeroPairs => p.1.1, by fun_prop⟩ : C(nonzeroPairs, ℂ))
      (circleEdge q₁) = 1 from planeTurns_circleEdge q₁ _ fun _ => rfl,
      planeTurns_eq_zero_of_const one_ne_zero fun t => rfl] at h
    linarith
  have hB : u (circleEdge μ) = B := by
    have h := hk (circleEdge q₂)
    rw [h₂, hv, show planeTurns (⟨fun p : nonzeroPairs => p.1.2, by fun_prop⟩ : C(nonzeroPairs, ℂ))
      (circleEdge q₂) = 1 from planeTurns_circleEdge q₂ _ fun _ => rfl,
      planeTurns_eq_zero_of_const one_ne_zero fun t => rfl] at h
    linarith
  exact ⟨k, fun e => by rw [hA, hB]; exact hk e⟩

variable (hl : H.IsWindow l h)

/-- The closure of a core disc meets the lower level in the attaching circle. -/
theorem eq_coreCircle_of_mem_closure (hι : W.IsRegularLevel f a ι) {x : N.carrier} {j : Fin H.count}
    (hx : ι x ∈ closure (handleBox hl j '' {w | offCorePair w = 0})) :
    x ∈ coreCircle (H.tube j) := by
  have hfa : f (ι x) = a := hι.range_eq.subset (mem_range_self x)
  obtain ⟨w, hw, e⟩ := closure_core_inter_subset hl j ⟨hl.lt_a.trans_eq hfa.symm, hx⟩
  set p := saddleBox H.width (H.boxRadii l h j).1 (H.boxRadii l h j).2 w
  have h2 : p.2 = 0 := (saddleBox_snd_eq_zero_iff H.width_pos).2 hw
  have e' : H.chart j p = ι x := e
  have h1 : ‖p.1‖ ^ 2 = H.value j - a := by
    have := H.chart_height j p (hl.saddleBox_spec j w).1
    rw [e', hfa, h2, norm_zero] at this
    linarith
  have hs : 0 < H.value j - a := sub_pos.2 (H.value_mem j).1
  have hp0 : ‖p.1‖ ≠ 0 := fun e0 => by rw [e0] at h1; linarith
  refine ⟨⟨‖p.1‖⁻¹ • p.1, by simp [Submonoid.unitSphere, hp0]⟩, hι.isEmbedding.injective ?_⟩
  rw [← e']
  refine (H.tube_eq j _ 0).trans (congrArg (H.chart j) (Prod.ext ?_ ?_))
  · show saddleRadius ‖squeeze H.width 0‖ (H.value j - a) • (‖p.1‖⁻¹ • p.1) = p.1
    have hr : saddleRadius ‖squeeze H.width 0‖ (H.value j - a) = ‖p.1‖ := by
      refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1 ?_
      show saddleRadius ‖squeeze H.width 0‖ (H.value j - a) ^ 2 = _
      rw [saddleRadius_sq, h1]
      simp [squeeze_zero, Real.sqrt_sq hs.le]
    rw [hr, smul_smul, mul_inv_cancel₀ hp0, one_smul]
  · show _ • squeeze H.width 0 = p.2
    rw [squeeze_zero, smul_zero, h2]

/-- A small meridian disc of an attaching circle lifts to the box with turn one. -/
theorem exists_meridianTriangle (j : Fin H.count) :
    ∃ (τ : SingularSimplex (Fin 4 → ℝ) 2) (ε : ℝ), 0 < ε ∧ planeCocycle offCorePair τ = 1 ∧
      ∀ t, handleBox hl j (τ t) = ι (H.tube j (1, discClamp ε (originTriangle t))) := by
  obtain ⟨hp1, hp2⟩ := hl.radii_pos j
  have hw := H.width_pos
  set s := H.value j - a
  have hs : 0 < s := sub_pos.2 (H.value_mem j).1
  set S := saddleBox H.width (H.boxRadii l h j).1 (H.boxRadii l h j).2
  have hS : IsOpenEmbedding S := isOpenEmbedding_saddleBox hw
  let P : ℂ → ℂ × ℂ := fun w => saddlePoint H.width s 1 w
  have hP : Continuous P := by
    have hr : Continuous fun w : ℂ => saddleRadius ‖squeeze H.width w‖ s := by
      have := (isOpenEmbedding_squeeze H.width).continuous
      unfold saddleRadius
      fun_prop
    exact (hr.smul continuous_const).prodMk ((hr.inv₀ fun w => (saddleRadius_pos (.inr
        hs)).ne').smul
      (isOpenEmbedding_squeeze H.width).continuous)
  have h0 : P 0 ∈ range S := by
    refine exists_saddleBox_eq hp1 hp2 (Or.inr (by simp [P, saddlePoint, squeeze_zero])) ?_ ?_
    · simp only [P, saddlePoint, squeeze_zero, norm_zero, norm_smul, Circle.norm_coe, mul_one]
      rw [Real.norm_of_nonneg (saddleRadius_pos (.inr hs)).le, saddleRadius]
      refine (le_of_eq ?_).trans_lt (Real.sqrt_lt_sqrt hs.le (show s < H.value j - l by
        linarith [hl.lt_a]))
      congr 1
      simp [Real.sqrt_sq hs.le]
    · simpa [P, saddlePoint, squeeze_zero] using hp2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((hS.isOpen_range.preimage hP).mem_nhds (show (0 : ℂ) ∈ P ⁻¹' range S from h0))
  have hmem : ∀ z, P (discClamp (ε / 2) z) ∈ range S := fun z => hball (mem_ball_zero_iff.2
    ((norm_discClamp_le (half_pos hε).le z).trans_lt (half_lt_self hε)))
  obtain ⟨τ, hτ⟩ := exists_comp_eq (β := ⟨S, hS.continuous⟩) hS.isEmbedding
    (σ := (⟨fun z => P (discClamp (ε / 2) z), hP.comp (discClamp (ε / 2)).continuous⟩ :
      C(ℂ, ℂ × ℂ)).comp originTriangle) (by rintro _ ⟨t, rfl⟩; exact hmem _)
  refine ⟨τ, ε / 2, half_pos hε, ?_, fun t => ?_⟩
  · rw [← planeCocycle_originTriangle, planeCocycle, planeCocycle]
    have hd : ∀ t, ∃ q : ℝ, 0 < q ∧ offCorePair (τ t) = q • originTriangle t := fun t => by
      obtain ⟨-, u, -, hu, -, e⟩ := exists_pos_saddleBox_eq hw hp1 hp2 (τ t)
      obtain ⟨q, hq, hqe⟩ := exists_pos_discClamp_eq (half_pos hε) (originTriangle t)
      have e' : saddleBox H.width (H.boxRadii l h j).1 (H.boxRadii l h j).2 (τ t) =
          P (discClamp (ε / 2) (originTriangle t)) := DFunLike.congr_fun hτ t
      rw [e'] at e
      simp only [P, saddlePoint] at e
      rw [squeeze_eq hw, hqe, smul_smul, smul_smul] at e
      refine ⟨u⁻¹ * _, mul_pos (inv_pos.2 hu) ?_, ((mul_smul _ _ _).trans
        ((congrArg _ e).trans (inv_smul_smul₀ hu.ne' _))).symm⟩
      have := saddleRadius_pos (m := ‖(H.width * (√(1 + ‖q • originTriangle t‖ ^ 2))⁻¹) •
        (q • originTriangle t)‖) (.inr hs)
      positivity
    have hf : ∀ i, planeTurns offCorePair (SingularSimplex.face τ i) =
        planeTurns (ContinuousMap.id ℂ) (originTriangle.face i) := fun i =>
      planeTurns_congr (fun t h0 => by
        have hz : originTriangle.face i t = 0 := h0
        have := half_le_norm_originTriangle_face i t
        rw [hz, norm_zero] at this
        norm_num at this) fun t => hd _
    rw [hf, hf, hf]
  · exact (congrArg (H.chart j) (DFunLike.congr_fun hτ t)).trans (H.tube_eq j 1 _).symm

/-- A cocycle vanishing below and above the middle band gives a closed cochain of the exterior of
the attaching circles with minus its values on the two triangles of each handle as values on the
meridians and on the longitudes. -/
theorem exists_exteriorCochain (hf : W.IsOrderedMorse f a b) (hι : W.IsRegularLevel f a ι)
    (hcl : ∀ x, IsCriticalPoint (collarModel 3) f x → f x ∉ Ioc l a)
    {τ τ' : Fin H.count → SingularSimplex (Fin 4 → ℝ) 2} {w₀ : Fin H.count → ℝ}
    (hw₀ : ∀ j, 0 < w₀ j) (hτn : ∀ j t, offCorePair (τ j t) ≠ 0)
    (hτe : ∀ j i t, ∃ (z : Circle) (r : ℝ), 0 < r ∧
      (z : ℂ) = r • (Complex.I * conj (originTriangle.face i t)) ∧
      handleBox hl j ((τ j).face i t) = ι (H.tube j (z, (w₀ j : ℂ))))
    (hτ' : ∀ j, planeCocycle offCorePair (τ' j) = 1)
    (hτb : ∀ j i t, f (handleBox hl j ((τ' j).face i t)) = b)
    (μ lam : Fin H.count → C(Circle, ↥(⋃ i, coreCircle (H.tube i))ᶜ))
    (hμ : ∀ j z, (μ j z : N.carrier) = H.tube j (1, (z : ℂ)))
    (hlam : ∀ j z, (lam j z : N.carrier) = H.tube j (z, 1))
    {y : SingularSimplex W.carrier 2 → ℝ}
    (hy : y ∈ relativeTwoCocycles ((collarModel 3).boundary W.carrier))
    (hya : ∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | f x ≤ a} → y σ = 0)
    (hyb : ∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | b ≤ f x} → y σ = 0) :
    ∃ u : SingularSimplex ↥(⋃ i, coreCircle (H.tube i))ᶜ 1 → ℝ, IsClosedOn u univ ∧
      ∀ j, u (circleEdge (μ j)) = -y ((handleBox hl j).comp (τ' j)) ∧
        u (circleEdge (lam j)) = -y ((handleBox hl j).comp (τ j)) := by
  obtain ⟨ψ, hψ⟩ := exists_coreCocycles hl hf
  obtain ⟨g, -, hg⟩ := exists_normalForm_above hl hf hcl (fun j => (hψ j).1)
    (fun j => (hψ j).2.2.2.1) (fun j => (hψ j).2.1) hτ' hτb
    (isClosedOn_of_mem_relativeTwoCocycles hy) hyb
  let J : C(↥(⋃ i, coreCircle (H.tube i))ᶜ, W.carrier) :=
    ⟨fun x => ι x.1, hι.contMDiff.continuous.comp continuous_subtype_val⟩
  have hJa : ∀ x, f (J x) = a := fun x => hι.range_eq.subset (mem_range_self x.1)
  let u : SingularSimplex ↥(⋃ i, coreCircle (H.tube i))ᶜ 1 → ℝ := fun e => g (J.comp e)
  have hδ : ∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | l < f x} →
      coboundaryOne g σ = y σ - ∑ i, y ((handleBox hl i).comp (τ' i)) * ψ i σ := fun σ hσ => by
    rw [hg σ hσ]; ring
  have hu : IsClosedOn u univ := fun c _ => by
    refine DFunLike.congr_fun (singularChains_addHom_ext
      (f := (evalChain u).comp (singularBoundary _ 1)) (g := 0) fun σ => ?_) c
    show evalChain u (singularBoundary _ 1 σ.toChain) = 0
    rw [← coboundaryOne_eq_evalChain]
    have hr : range (J.comp σ) ⊆ {x | l < f x} := by
      rintro _ ⟨t, rfl⟩
      exact hl.lt_a.trans_eq (hJa _).symm
    have e : coboundaryOne u σ = coboundaryOne g (J.comp σ) := by
      simp [u, coboundaryOne, SingularSimplex.face, ContinuousMap.comp_assoc]
    rw [e, hδ _ hr, hya _ (by rintro _ ⟨t, rfl⟩; exact (hJa _).le),
      Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    refine mul_eq_zero_of_right _ ((hψ i).2.2.1 _ fun q hq => ⟨hr hq, fun hc => ?_⟩)
    obtain ⟨t, rfl⟩ := hq
    exact (σ t).2 (mem_iUnion_of_mem i (eq_coreCircle_of_mem_closure hl hι hc))
  refine ⟨u, hu, fun j => ?_⟩
  obtain ⟨k, hk⟩ := exists_eq_turns_tube j hu (μ j) (lam j) (hμ j) (hlam j)
  -- the edges of a triangle pushed into the tube
  have htri : ∀ (q : Fin 3 → SingularSimplex nonzeroPairs 1) (P : Fin 3 → nonzeroPairs),
      (∀ i m, q i (simplexVertex m) = P (i.succAbove m)) →
      u ((H.tubePairs j).comp (q 0)) - u ((H.tubePairs j).comp (q 1)) +
        u ((H.tubePairs j).comp (q 2)) =
      u (circleEdge (lam j)) * (planeTurns firstOfPair (q 0) - planeTurns firstOfPair (q 1) +
        planeTurns firstOfPair (q 2)) + u (circleEdge (μ j)) * (planeTurns secondOfPair (q 0) -
        planeTurns secondOfPair (q 1) + planeTurns secondOfPair (q 2)) := fun q P hP => by
    rw [hk, hk, hk]
    simp only [hP]
    simp [Fin.succAbove]
    ring
  have hne : ∀ i t, originTriangle.face i t ≠ 0 := fun i t e => by
    have := half_le_norm_originTriangle_face i t
    rw [e, norm_zero] at this
    norm_num at this
  have hv : ∀ (i : Fin 3) (m : Fin 2), originTriangle.face i (simplexVertex m) =
      originTriangle (simplexVertex (i.succAbove m)) := fun i m =>
    congrArg originTriangle (stdSimplex.map_vertex i.succAbove m)
  have hv0 : ∀ i : Fin 3, originTriangle (simplexVertex i) ≠ 0 := fun i => by
    fin_cases i <;> simp [originTriangle, straightSimplex_apply, simplexVertex, Fin.sum_univ_three,
      Complex.ext_iff]
  constructor
  · -- the meridian disc
    obtain ⟨σ, ε, hε, hσ1, hσt⟩ := exists_meridianTriangle hl j
    have hd0 : ∀ {z : ℂ}, z ≠ 0 → discClamp ε z ≠ 0 := fun {z} hz => by
      obtain ⟨r, hr, e⟩ := exists_pos_discClamp_eq hε z
      rw [e]
      exact smul_ne_zero hr.ne' hz
    let q : Fin 3 → SingularSimplex nonzeroPairs 1 := fun i =>
      ⟨fun t => ⟨(1, discClamp ε (originTriangle.face i t)), one_ne_zero, hd0 (hne i t)⟩,
        Continuous.subtype_mk (by fun_prop) _⟩
    have hsum := htri q
      (fun i => ⟨(1, discClamp ε (originTriangle (simplexVertex i))), one_ne_zero, hd0 (hv0 i)⟩)
      fun i m => Subtype.ext (Prod.ext rfl (congrArg (discClamp ε) (hv i m)))
    have hz : ∀ i, planeTurns firstOfPair (q i) = 0 := fun i =>
      planeTurns_eq_zero_of_const one_ne_zero fun t => rfl
    have h1 : ∀ i, planeTurns secondOfPair (q i) =
        planeTurns (ContinuousMap.id ℂ) (originTriangle.face i) := fun i =>
      planeTurns_congr (fun t => hne i t) fun t => exists_pos_discClamp_eq hε _
    have hedge : ∀ i, u ((H.tubePairs j).comp (q i)) =
        g (SingularSimplex.face ((handleBox hl j).comp σ) i) := fun i =>
      congrArg g (ContinuousMap.ext fun t => by
        refine Eq.trans ?_ (hσt _).symm
        exact congrArg ι (congrArg (H.tube j)
          (Prod.ext (Subtype.ext (by simp [pairDirection, q])) rfl)))
    rw [hz, hz, hz, h1, h1, h1, hedge, hedge, hedge] at hsum
    have hr : range ((handleBox hl j).comp σ) ⊆ {x | l < f x} := by
      rintro _ ⟨t, rfl⟩
      exact (handleBox_height hl j _).1
    have h0 : y ((handleBox hl j).comp σ) = 0 := hya _ (by
      rintro _ ⟨t, rfl⟩
      exact ((congrArg f (hσt t)).trans (hι.range_eq.subset (mem_range_self _))).le)
    have hgσ := hδ _ hr
    rw [h0, Finset.sum_eq_single j (fun i _ hi => by rw [(hψ i).2.1, if_neg hi, mul_zero])
      (fun hj => absurd (Finset.mem_univ j) hj), (hψ j).2.1, if_pos rfl, hσ1, coboundaryOne,
      hsum] at hgσ
    have h3 := planeCocycle_originTriangle
    rw [planeCocycle] at h3
    rw [h3] at hgσ
    linarith
  · -- the core
    have hw : ((w₀ j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hw₀ j).ne'
    have hI : ∀ {z : ℂ}, z ≠ 0 → Complex.I * conj z ≠ 0 := fun hz =>
      mul_ne_zero Complex.I_ne_zero ((map_ne_zero _).2 hz)
    let q : Fin 3 → SingularSimplex nonzeroPairs 1 := fun i =>
      ⟨fun t => ⟨(Complex.I * conj (originTriangle.face i t), (w₀ j : ℂ)), hI (hne i t), hw⟩,
        Continuous.subtype_mk (by fun_prop) _⟩
    have hsum := htri q
      (fun i => ⟨(Complex.I * conj (originTriangle (simplexVertex i)), (w₀ j : ℂ)), hI (hv0 i), hw⟩)
      fun i m => Subtype.ext (Prod.ext (congrArg (fun z => Complex.I * conj z) (hv i m)) rfl)
    have hz : ∀ i, planeTurns secondOfPair (q i) = 0 := fun i =>
      planeTurns_eq_zero_of_const hw fun t => rfl
    have h1 : ∀ i, planeTurns firstOfPair (q i) =
        -planeTurns (ContinuousMap.id ℂ) (originTriangle.face i) := fun i =>
      planeTurns_conj Complex.I_ne_zero (fun t => hne i t) fun t => rfl
    have hedge : ∀ i, u ((H.tubePairs j).comp (q i)) =
        g (SingularSimplex.face ((handleBox hl j).comp (τ j)) i) := fun i =>
      congrArg g (ContinuousMap.ext fun t => by
        obtain ⟨z, r, hr, hz, e⟩ := hτe j i t
        refine Eq.trans ?_ e.symm
        refine congrArg ι (congrArg (H.tube j) (Prod.ext (Subtype.ext ?_) rfl))
        show ‖Complex.I * conj (originTriangle.face i t)‖⁻¹ •
          (Complex.I * conj (originTriangle.face i t)) = (z : ℂ)
        rw [hz]
        congr 1
        have := congrArg norm hz
        rw [Circle.norm_coe, norm_smul, Real.norm_of_nonneg hr.le] at this
        exact inv_eq_of_mul_eq_one_left this.symm)
    rw [hz, hz, hz, h1, h1, h1, hedge, hedge, hedge] at hsum
    have hr : range ((handleBox hl j).comp (τ j)) ⊆ {x | l < f x} := by
      rintro _ ⟨t, rfl⟩
      exact (handleBox_height hl j _).1
    have hgσ := hδ _ hr
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [(hψ i).2.1, if_neg hi, mul_zero])
      (fun hj => absurd (Finset.mem_univ j) hj), (hψ j).2.1, if_pos rfl,
      planeCocycle_eq_zero (fun t => hτn j t), mul_zero, sub_zero, coboundaryOne, hsum] at hgσ
    have h3 := planeCocycle_originTriangle
    rw [planeCocycle] at h3
    linear_combination -hgσ - u (circleEdge (lam j)) * h3

end Bordism.MiddleHandles

end Canon

end
