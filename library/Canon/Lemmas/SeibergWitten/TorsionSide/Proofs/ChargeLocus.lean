/-
The charge of an adapted field and the degree on the exterior piece.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.SectionZeros
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.PositiveTubes
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.TransverseSection

/-!
# The charge of an adapted field

Let a field on the result of a surgery run backwards along the new solid tori, and let a field on
the framed exterior piece agree with it up to positive factors on a compact set, outside which it
is horizontal.  Then the charge of the first is given by the linking numbers of a link, and twice
the degree of the second against a map to the circle is the value of the class of the map on
that link: the link is the locus of a transverse section.

## Main results

* `SeibergWitten.TorsionSide.IsExteriorPiece.exists_hasCharge_degree`: the link.
-/

open scoped Manifold ContDiff Topology Matrix Real
open Set Filter Function Manifold Matrix Module MeasureTheory AlgebraicTopology

noncomputable section

namespace SeibergWitten.TorsionSide

open Canon (differential toSphereThree tripleProduct pullVector)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] {L : Canon.Link}
  {o : Canon.ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] [T2Space P] [SigmaCompactSpace P] [MeasurableSpace P] [BorelSpace P]
  [Nonempty P]
  {e : Fin 3 → (x : P) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {Φ : P → M}

omit [ConnectedSpace M] [IsManifold (𝓡 3) ∞ P] [T2Space P] [SigmaCompactSpace P]
  [MeasurableSpace P] [BorelSpace P] [Nonempty P] in
/-- A point of a solid torus off its core is in the piece, and only those. -/
theorem IsExteriorPiece.snd_ne_zero_iff (hp : IsExteriorPiece L o σ e Φ)
    (g : L.IsSurgeryGluing o τ ψ σ) (i : Fin L.numComponents) (p : ℝ × ℂ) :
    σ i p ∈ range Φ ↔ p.2 ≠ 0 := by
  rw [hp.range_eq]
  refine ⟨fun h hz => h i p.1 (congrArg (σ i) (Prod.ext rfl hz.symm)), fun hz j t e' => hz ?_⟩
  exact (g.isTubeSystem_solid.eq_imp j i _ _ e').2.1.symm

/-- An injective linear map keeps a pair independent. -/
private theorem linearIndependent_smul_map {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] {f : A →ₗ[ℝ] B} (hf : Injective f) {c : ℝ} {a b : A}
    (h : LinearIndependent ℝ ![c • a, b]) : LinearIndependent ℝ ![c • f a, f b] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro r r' hr
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add] at hr
  exact h r r' (hf (hr.trans (map_zero f).symm))

/-- **The charge of an adapted field and twice the degree.** -/
theorem IsExteriorPiece.exists_hasCharge_degree (hp : IsExteriorPiece L o σ e Φ)
    (g : L.IsSurgeryGluing o τ ψ σ) (oP : Manifold.Orientation (𝓡 3) P)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = oP.toFun x)
    (v : Canon.NonsingularVectorField 3 M)
    (hv : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → (v (σ i p) : E3) =
      -Canon.tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0))
    {u : (x : P) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) P))
    (hu0 : ∀ x, u x ≠ 0) {K₀ : Set P} (hK₀ : IsCompact K₀)
    (huv : ∀ x ∈ K₀, ∃ c : ℝ, 0 < c ∧
      (v (Φ x) : E3) = c • differential (𝓡 3) (𝓡 3) Φ x (u x))
    (hhor : ∀ x ∉ K₀, direction he u x 2 = 0)
    (hrad : ∀ x ∉ K₀, ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ < 1 ∧ Φ x = σ i p ∧ ∀ a : TangentSpace (𝓡 3) x,
      differential (𝓡 3) (𝓡 3) Φ x a = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (0, p.2) →
        frameCoords he x a 2 < 0) :
    ∃ (C : Canon.Link) (hC : ∀ i j, Canon.AreDisjointLoops (C.curve j) (L.curve i)),
      L.HasCharge o τ ψ σ v (L.locusCharge C hC) ∧
      ∃ γ : Fin C.numComponents → C(stdSimplex ℝ (Fin 2), P),
        (∀ j s, Φ (γ j s) = ψ (toSphereThree (C.curve j (s.1 1)))) ∧
        ∀ (θ : P → ℂ), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ →
          ∀ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of P)) →+ ℤ, IsWindingHom θ α →
            2 * IsTuraevClass.degree oP he θ u = ∑ j, (α (cycleClass ℤ
              (singularChainComplexB ℤ P) 1 (singularChainComplexB.ofSimplex ℤ 1 (γ j))) : ℝ) := by
  have := g.t2Space
  have hsys := g.isTubeSystem_solid
  have : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace E3 P
  have hbij := hp.bijective_differential
  have hlong : ∀ x ∈ K₀, ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Φ x = σ i p → ∃ c : ℝ, c ≠ 0 ∧
      differential (𝓡 3) (𝓡 3) Φ x (u x) =
        c • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0) := fun x hx i p hp' e' => by
    obtain ⟨c, hc, hvc⟩ := huv x hx
    rw [e', hv i p hp'] at hvc
    exact ⟨c⁻¹ * -Canon.tubeSign (τ i), mul_ne_zero (inv_ne_zero hc.ne')
      (neg_ne_zero.2 (g.tubes.tubeSign_ne_zero i)), by rw [mul_smul, hvc, inv_smul_smul₀ hc.ne']⟩
  obtain ⟨W, C, hW, hCL, hWtube, hWoff, hWcore, hWsp, hWindex⟩ :=
    hp.exists_transverse_section g hu hu0 hK₀ hlong hhor hrad
  set n := direction he u with hn
  have hn0 : ∀ x, n x ≠ 0 := fun x h => by
    obtain ⟨c, hc, h'⟩ := exists_direction_eq_smul he u (hu0 x)
    rw [← hn, h] at h'
    exact hu0 x ((frameCoords he x).map_eq_zero_iff.1
      ((smul_eq_zero.1 h'.symm).resolve_left hc.ne'))
  set l := exteriorLift Φ ψ with hl
  have hfl : ∀ y ∉ L.image, Φ (l y) = ψ (toSphereThree y) := fun y hy =>
    hp.apply_exteriorLift g hy
  have hld : ∀ y ∉ L.image, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ l y := fun y hy =>
    (hp.exteriorLift_facts g hy).1
  have hnotL : ∀ {y : E3}, y ∉ L.image → toSphereThree y ∈ L.sphereImageᶜ :=
    fun hy ⟨a, ha, e'⟩ => hy (Canon.toSphereThree_injective e' ▸ ha)
  have hlinj : ∀ y ∉ L.image, ∀ z ∉ L.image, l y = l z → y = z := fun y hy z hz h =>
    Canon.toSphereThree_injective (g.exterior_injective (hnotL hy) (hnotL hz)
      (by rw [← hfl y hy, ← hfl z hz, h]))
  have hWdown : ∀ x ∉ K₀, W x 2 < 0 := fun x hx => by
    obtain ⟨i, p, hp', e', h2⟩ := hrad x hx
    have h := h2 _ (hWtube x i p hp' e')
    rwa [LinearEquiv.apply_symm_apply] at h
  have hcoreK : ∀ j t, l (C.curve j t) ∈ K₀ := fun j t => by_contra fun h => by
    have h' := hWdown _ h
    rw [hWcore j t] at h'
    simp at h'
  have hdisj : ∀ i j, Canon.AreDisjointLoops (C.curve j) (L.curve i) := fun i j =>
    ⟨(C.smooth j).of_le (by simp), (L.smooth i).of_le (by simp), C.periodic j, L.periodic i,
      fun s t e' => (hCL j s).1 (mem_iUnion.2 ⟨i, t, e'.symm⟩)⟩
  -- the positive tubes in the piece
  obtain ⟨T, hTs, hTper, hTbij, hTeq, hTcore, hTL, hTpos⟩ :=
    exists_positive_tubes C L.isCompact_image.isClosed
      (disjoint_left.2 fun y hy => by
        obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
        exact (hCL j t).1)
  have hlT : ∀ j p, HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q => l (T j q)) p
      ((mfderiv (𝓡 3) (𝓡 3) l (T j p)).comp (fderiv ℝ (T j) p)) := fun j p =>
    ((hld _ (hTL j p)).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      ((hTs j).differentiable (by simp) p).hasFDerivAt.hasMFDerivAt
  have hτ : ∀ j, Cylinder.IsPeriodicTube (𝓡 3) fun q => l (T j q) := fun j =>
    { contMDiff := fun p => (hld _ (hTL j p)).contMDiffAt.comp p (hTs j).contMDiff.contMDiffAt
      periodic := fun t w => congrArg l (hTper j t w)
      bijective_mfderiv := fun p => by
        rw [(hlT j p).mfderiv]
        exact (Canon.bijective_differential (hld _ (hTL j p)) (by simp)).comp (hTbij j p)
      eq_of_apply_eq := fun p q h => (hTeq j j p q (hlinj _ (hTL j p) _ (hTL j q) h)).2 }
  have hdet : ∀ j p, 0 < (he.toBasisAt (mem_univ (l (T j p)))).det
      (fun k => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q => l (T j q)) p
        (Manifold3.realComplexBasis k)) := fun j p => by
    rw [(hlT j p).mfderiv]
    set s : Fin 3 → E3 := fun k => fderiv ℝ (T j) p (Manifold3.realComplexBasis k)
    refine lt_of_lt_of_eq (mul_pos
      (hp.det_differential_exteriorLift_pos (he := he) g (hTL j p)) ?_)
      (det_map_eq_mul (he.toBasisAt (mem_univ (l (T j p)))) (PiLp.basisFun 2 ℝ (Fin 3))
        (differential (𝓡 3) (𝓡 3) l (T j p)).toLinearMap s).symm
    rw [← tripleProduct_eq_det]
    exact hTpos j p
  have hcore0 : ∀ j t, l (T j (t, 0)) = l (C.curve j (t / (2 * π))) := fun j t =>
    congrArg l (hTcore j t)
  -- vertical far out
  obtain ⟨K₁, hK₁, hK₀₁⟩ := exists_compact_superset hK₀
  obtain ⟨K₂, hK₂, hK₁₂⟩ := exists_compact_superset hK₁
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    hK₁.isClosed (isOpen_interior (s := K₂)).isClosed_compl
    (disjoint_left.2 fun x hx hx' => hx' (hK₁₂ hx))
  set W' : P → Fin 3 → ℝ := fun x => -((1 - χ x) • W x) + χ x • ![0, 0, 1] with hW'
  have hW's : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ W' :=
    ((contMDiff_const.sub χ.contMDiff).smul hW).neg.add (χ.contMDiff.smul contMDiff_const)
  have hW'0 : ∀ x ∈ K₁, W' x = -W x := fun x hx => by
    simp only [hW', hχ0 hx, Pi.zero_apply, sub_zero, one_smul, zero_smul, add_zero]
  have hW'off : ∀ x, (∀ j t, l (T j (t, 0)) ≠ x) → n x ⨯₃ W' x ≠ 0 := by
    intro x hx
    by_cases hK : x ∈ K₀
    · rw [hW'0 x (interior_subset (hK₀₁ hK)), map_neg, neg_ne_zero]
      refine hWoff x fun j t h => hx j (2 * π * t) ?_
      rw [hcore0, mul_div_cancel_left₀ _ (by positivity)]
      exact h
    · refine cross_ne_zero_of_horizontal (hn0 x) (hhor x hK) (ne_of_gt ?_)
      have h := hWdown x hK
      simp only [hW', Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, cons_val]
      rcases (hχI x).1.eq_or_lt with h0 | h0
      · rw [← h0]
        linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 (hχI x).2) (neg_nonneg.2 h.le)]
  let γ : Fin C.numComponents → C(stdSimplex ℝ (Fin 2), P) := fun j =>
    ⟨fun s => l (C.curve j (s.1 1)), continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (g := l) (f := fun s : stdSimplex ℝ (Fin 2) => C.curve j (s.1 1))
        (hld _ (hCL j _).1).contMDiffAt.continuousAt
        ((C.smooth j).continuous.comp
          ((continuous_apply 1).comp continuous_subtype_val)).continuousAt⟩
  refine ⟨C, hdisj, ?_, γ, fun j s => hfl _ (hCL j _).1, fun θ hθ α hα => ?_⟩
  swap
  · refine Cylinder.two_mul_degree_eq_sum_of_zeros oP he ho hu hu0 hK₂
      (fun x hx => hhor x fun h => hx (interior_subset (hK₁₂ (interior_subset (hK₀₁ h))))) hW's
      one_pos (fun x hx => ?_) hτ (fun j j' hne => ?_) hdet (fun j t => ?_) hW'off (fun j t => ?_)
      (γ := γ) (fun j s => ?_) hθ hα
    · simp [hW', show χ x = 1 from hχ1 fun h => hx (interior_subset h)]
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨q, h⟩
      exact hne (hTeq j' j q p (hlinj _ (hTL j' q) _ (hTL j p) h)).1.symm
    · show W' (l (T j (t, 0))) = 0
      rw [hcore0, hW'0 _ (interior_subset (hK₀₁ (hcoreK j _))), hl, hWcore, neg_zero]
    · set s := t / (2 * π)
      have hy : T j (t, 0) = C.curve j s := hTcore j t
      have hWd : DifferentiableAt ℝ (W ∘ l) (T j (t, 0)) :=
        ((contMDiffAt_iff_contDiffAt.1 ((hW.contMDiffAt.comp _
          (hld _ (hTL j _)).contMDiffAt))).differentiableAt (by simp))
      have hev : W' ∘ (fun q => l (T j q)) =ᶠ[𝓝 (t, 0)] fun q => -((W ∘ l) (T j q)) := by
        have hK : K₁ ∈ 𝓝 (l (T j (t, 0))) := mem_interior_iff_mem_nhds.1
          (hK₀₁ (hcore0 j t ▸ hcoreK j _))
        filter_upwards [((hτ j).contMDiff.continuous.tendsto _).eventually hK] with q hq
        exact hW'0 _ hq
      have hfd : ∀ a, fderiv ℝ (W' ∘ fun q => l (T j q)) (t, 0) a =
          -fderiv ℝ (W ∘ l) (C.curve j s) (fderiv ℝ (T j) (t, 0) a) := fun a => by
        rw [hev.fderiv_eq, fderiv_fun_neg,
          show (fun q => (W ∘ l) (T j q)) = (W ∘ l) ∘ T j from rfl,
          fderiv_comp _ hWd ((hTs j).differentiable (by simp) _), hy]
        rfl
      show 0 < n (l (T j (t, 0))) ⬝ᵥ _
      rw [hfd, hfd, map_neg, map_neg, LinearMap.neg_apply, neg_neg, hy]
      refine hWindex j s _ _ ?_
      have hder : fderiv ℝ (T j) (t, 0) (1, 0) = (2 * π)⁻¹ • deriv (C.curve j) s := by
        have h1 : HasDerivAt (fun r => T j (r, 0)) (fderiv ℝ (T j) (t, 0) (1, 0)) t :=
          ((hTs j).differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
        have h2 : HasDerivAt (fun r => C.curve j (r / (2 * π)))
            ((2 * π)⁻¹ • deriv (C.curve j) s) t := by
          have := (((C.smooth j).differentiable (by simp)) s).hasDerivAt.scomp t
            ((hasDerivAt_id t).div_const (2 * π))
          exact this.congr_deriv (by rw [one_div])
        rw [funext fun r => hTcore j r] at h1
        exact h1.unique h2
      have h := hTpos j (t, 0)
      rw [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
        Manifold3.realComplexBasis_two, hder] at h
      have e2 : ∀ (r : ℝ) (a b c : E3),
          tripleProduct (r • a) b c = r * tripleProduct a b c := fun r a b c => by
        simp [tripleProduct, Matrix.det_fin_three]
        ring
      rw [e2] at h
      exact pos_of_mul_pos_right h (by positivity)
    · show l (C.curve j (s.1 1)) = l (T j (2 * π * s.1 1, 0))
      rw [hcore0, mul_div_cancel_left₀ _ (by positivity)]
  -- the field of the charge
  classical
  let w : ∀ q : M, TangentSpace (𝓡 3) q := fun q => if h : q ∈ range Φ then
    (differential (𝓡 3) (𝓡 3) Φ h.choose ((frameCoords he h.choose).symm (W h.choose)) : E3)
    else 0
  have hwΦ : ∀ x, (w (Φ x) : E3) =
      differential (𝓡 3) (𝓡 3) Φ x ((frameCoords he x).symm (W x)) := fun x => by
    have h : Φ x ∈ range Φ := mem_range_self x
    have key : ∀ z, Φ z = Φ x → (differential (𝓡 3) (𝓡 3) Φ z
        ((frameCoords he z).symm (W z)) : E3) =
        differential (𝓡 3) (𝓡 3) Φ x ((frameCoords he x).symm (W x)) := fun z hz => by
      obtain rfl := hp.isOpenEmbedding.injective hz
      rfl
    exact (dif_pos h).trans (key _ h.choose_spec)
  have hwtube : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 → (w (σ i p) : E3) =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (0, p.2) := fun i p hp' => by
    by_cases hz : p.2 = 0
    · have h : σ i p ∉ range Φ := fun h => (hp.snd_ne_zero_iff g i p).1 h hz
      refine (dif_neg h).trans ?_
      rw [hz]
      exact (map_zero _).symm
    · obtain ⟨x, hx⟩ := (hp.snd_ne_zero_iff g i p).2 hz
      rw [← hx, hwΦ]
      exact hWtube x i p hp' hx
  have hws : ∀ q, ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M)) q := by
    intro q
    by_cases hq : q ∈ range Φ
    · obtain ⟨x, rfl⟩ := hq
      exact contMDiffAt_section_of_differential (hp.isLocalDiffeomorph x)
        (contMDiff_section_of_frameCoords he hW x) (Eventually.of_forall fun z => (hwΦ z).symm)
    · rw [hp.range_eq] at hq
      simp only [mem_ofPred_eq, not_forall, not_not] at hq
      obtain ⟨i, t, rfl⟩ := hq
      refine contMDiffAt_section_of_differential
        (b := fun r : ℝ × ℂ => ((0 : ℝ), r.2)) (hsys.isLocalDiffeomorph i (t, 0))
        (contMDiffAt_section_modelSpace_iff.2
          (contDiff_const.prodMk contDiff_snd).contDiffAt) ?_
      filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
        (show (t, (0 : ℂ)) ∈ {r : ℝ × ℂ | ‖r.2‖ < (1 : ℝ)} by simp)] with r hr
      exact (hwtube i r hr).symm
  refine ⟨g, v, w, C, hdisj, ?_, ⟨continuous_iff_continuousAt.2 fun q => (hws q).continuousAt,
    fun i p hp' => hv i p hp'.le, hwtube, fun j t => (hCL j t).1, fun j t => ?_,
    fun q h1 h2 => ?_, fun j t => ?_⟩, fun i => rfl⟩
  · obtain ⟨q₀⟩ : Nonempty M := inferInstance
    exact ⟨q₀, fun _ x => v x.1,
      v.continuous_toFun.comp (continuous_subtype_val.comp continuous_snd),
      fun _ x => v.ne_zero x.1, fun _ => rfl, fun _ => rfl⟩
  · show (w (ψ (toSphereThree (C.curve j t))) : E3) = 0
    rw [← hfl _ (hCL j t).1, hwΦ, hl, hWcore]
    exact (congrArg (differential (𝓡 3) (𝓡 3) Φ _) (map_zero _)).trans (map_zero _)
  · obtain ⟨x, rfl⟩ : q ∈ range Φ := by
      rw [hp.range_eq]
      exact fun i t h => h1 i t h.symm
    by_cases hK : x ∈ K₀
    · obtain ⟨c, hc, hvc⟩ := huv x hK
      rw [hvc, hwΦ]
      refine linearIndependent_smul_map (f := (differential (𝓡 3) (𝓡 3) Φ x).toLinearMap)
        (hbij x).1 (LinearIndependent.pair_iff.2 fun r r' hr => ?_)
      have hli := crossProduct_ne_zero_iff_linearIndependent.1
        (hWoff x fun j t h => h2 j t (by rw [← hfl _ (hCL j t).1, ← hl] at *; rw [h]))
      obtain ⟨c', hc', hnu⟩ := exists_direction_eq_smul he u (hu0 x)
      rw [hn, hnu, LinearIndependent.pair_iff] at hli
      have h3 := congrArg (frameCoords he x) (show
        r • c • u x + r' • (frameCoords he x).symm (W x) = 0 from hr)
      rw [map_add, map_smul, map_smul, map_smul, LinearEquiv.apply_symm_apply, map_zero] at h3
      obtain ⟨h4, h5⟩ := hli (r * c / c') r' (by
        rw [smul_smul, div_mul_cancel₀ _ hc'.ne', ← smul_smul]
        exact h3)
      exact ⟨(mul_eq_zero.1 ((div_eq_zero_iff.1 h4).resolve_right hc'.ne')).resolve_right hc.ne',
        h5⟩
    · obtain ⟨i, p, hp', e', -⟩ := hrad x hK
      have hz : p.2 ≠ 0 := (hp.snd_ne_zero_iff g i p).1 (e' ▸ mem_range_self x)
      rw [e', hv i p hp'.le, hwtube i p hp']
      refine linearIndependent_smul_map
        (f := (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p).toLinearMap)
        (Canon.bijective_differential (hsys.isLocalDiffeomorph i p) (by simp)).1
        (LinearIndependent.pair_iff.2 fun (r r' : ℝ) hr => ?_)
      simp [Prod.ext_iff, g.tubes.tubeSign_ne_zero i] at hr
      exact ⟨hr.1, hr.2.resolve_right hz⟩
  · obtain ⟨B, hBd, hBW, hBpos⟩ := hWsp j t
    set y := C.curve j t
    have hy : y ∉ L.image := (hCL j t).1
    obtain ⟨c, hc, hvc⟩ := huv _ (hcoreK j t)
    refine ⟨c • pullVector l u y, B, ?_, ?_, hBd, fun a b hab => ?_⟩
    · rw [map_smul, ← (hp.exteriorLift_facts g hy).2,
        show differential (𝓡 3) (𝓡 3) l y (pullVector l u y) = (u (l y) : E3) from
          Canon.differential_pullVector (hld y hy), ← hvc, hfl y hy]
    · filter_upwards [hBW, L.isCompact_image.isClosed.isOpen_compl.mem_nhds hy] with z hz hzL
      rw [← hfl z hzL, hwΦ, ← (hp.exteriorLift_facts g hzL).2]
      refine congrArg (differential (𝓡 3) (𝓡 3) Φ (l z)) ?_
      exact ((frameCoords he (l z)).eq_symm_apply.2 hz)
    · have e2 : ∀ (r : ℝ) (a b c : E3),
          tripleProduct (r • a) b c = r * tripleProduct a b c := fun r a b c => by
        simp [tripleProduct, Matrix.det_fin_three]
        ring
      rw [e2]
      exact mul_pos hc (hBpos a b hab)

end SeibergWitten.TorsionSide
