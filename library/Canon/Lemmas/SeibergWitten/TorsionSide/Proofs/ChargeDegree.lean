/-
The charge of a glued field and twice the degree on the exterior piece.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Horizontal
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.AdaptedExtension
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.ChargeLocus
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.RadialPush
import Canon.Lemmas.SingularHomology.LoopSimplex
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingIsotopy

/-!
# A field on the result of a surgery with the charge of twice the degree

A field on the exterior piece of a surgery which far out has a constant direction along the tori
agrees, below any height, with a field of the whole result, and the charge of that field is given
by a link on whose loops in the piece the class of a map to the circle takes twice the degree.

## Main results

* `SeibergWitten.TorsionSide.degree_eq_of_eqOn`: the degree sees only the compact core.
* `SeibergWitten.TorsionSide.IsTubeEnds.exists_hasCharge_degree`: the charge.
* `SeibergWitten.TorsionSide.IsTubeEnds.exists_hasCharge_degree_of_extension`: that of a given
  extension.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold MeasureTheory AlgebraicTopology

noncomputable section

namespace SeibergWitten.TorsionSide

open Canon (differential toSphereThree pushforwardField tubeScale)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Canon.Link} {o : Canon.ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] [T2Space P] [SigmaCompactSpace P] [MeasurableSpace P] [BorelSpace P]
  {e : Fin 3 → (x : P) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {Φ : P → M}

/-- Two fields which agree up to a height above `R` and are horizontal from the height `R` on
have one degree. -/
theorem degree_eq_of_eqOn (oP : Manifold.Orientation (𝓡 3) P)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = oP.toFun x)
    {θ : P → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) {ρ : P → ℝ}
    (hρ : Continuous ρ) {R R' : ℝ} (hRR' : R < R') (hK : IsCompact {x | ρ x ≤ R})
    {u u' : (x : P) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) P))
    (hu0 : ∀ x, u x ≠ 0)
    (hu' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) P))
    (hu'0 : ∀ x, u' x ≠ 0) (heq : ∀ x, ρ x ≤ R' → u' x = u x)
    (hhor : ∀ x, R < ρ x → direction he u x 2 = 0)
    (hhor' : ∀ x, R < ρ x → direction he u' x 2 = 0) :
    IsTuraevClass.degree oP he θ u' = IsTuraevClass.degree oP he θ u := by
  rw [Cylinder.degree_eq_integral_of_horizontal oP he ho he hθ hu' hu'0 hK
      fun x hx => hhor' x (not_le.1 hx),
    Cylinder.degree_eq_integral_of_horizontal oP he ho he hθ hu hu0 hK
      fun x hx => hhor x (not_le.1 hx)]
  congr 2
  funext x
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  rcases lt_or_ge R (ρ x) with hx | hx
  · rw [Cylinder.areaComponent_eq_zero_of_horizontal
        ((contMDiff_direction he u' hu' hu'0).mdifferentiableAt (by simp))
        ((hρ.tendsto x).eventually (eventually_gt_nhds hx) |>.mono fun y hy => hhor' y hy),
      Cylinder.areaComponent_eq_zero_of_horizontal
        ((contMDiff_direction he u hu hu0).mdifferentiableAt (by simp))
        ((hρ.tendsto x).eventually (eventually_gt_nhds hx) |>.mono fun y hy => hhor y hy)]
  · refine (areaComponent_congr ?_ _ _).self_of_nhds
    filter_upwards [(hρ.tendsto x).eventually (eventually_lt_nhds (hx.trans_lt hRR'))] with y hy
    simp only [direction, heq y hy.le]

namespace IsTubeEnds

variable {ρ : P → ℝ} {n₀ : P → Fin 3 → ℝ} {r : Fin L.numComponents → ℝ}
  (hE : IsTubeEnds σ he Φ ρ n₀ r) (hp : IsExteriorPiece L o σ e Φ)
  (g : L.IsSurgeryGluing o τ ψ σ)

include hE hp g

omit [T2Space P] [SigmaCompactSpace P] [MeasurableSpace P] [BorelSpace P] in
/-- The constant direction is horizontal. -/
theorem direction_two {u : (x : P) → TangentSpace (𝓡 3) x} {x : P}
    (hx : 0 < ρ x) (hdir : SeibergWitten.direction he u x = n₀ x) :
    SeibergWitten.direction he u x 2 = 0 := by
  obtain ⟨i, p, hp', hxp⟩ := hE.cover x hx
  obtain ⟨w, -, hw⟩ := hE.direction i
  obtain ⟨(a : TangentSpace (𝓡 3) x), ha⟩ := (hp.bijective_differential x).2
    (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (tubeVector w p.2))
  obtain ⟨c, hc, hac⟩ := hw x p hxp hp' a ha
  have h := (hE.frameCoords_two hp g hx hp' hxp).1 w ha
  rw [hac, Pi.smul_apply, smul_eq_mul, mul_eq_zero] at h
  rw [hdir]
  exact h.resolve_left hc.ne'

variable [ConnectedSpace M] [Nonempty P]

/-- **The charge of an extended field.**  If a field `G` of the result of the surgery is the image
of a field `u'` of the piece which is `u` up to the height `R + 1/4` and tangent to the tori from
the height `R` on, and runs backwards along the thin tori, then `G` has the charge of a link on
whose loops in the piece the class of a map to the circle takes twice the degree of `u`. -/
theorem exists_hasCharge_degree_of_extension (oP : Manifold.Orientation (𝓡 3) P)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = oP.toFun x)
    {u : (x : P) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) P))
    (hu0 : ∀ x, u x ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    (hhor : ∀ x, R < ρ x → SeibergWitten.direction he u x 2 = 0)
    {G : Canon.NonsingularVectorField 3 M} {u' : (x : P) → TangentSpace (𝓡 3) x} {δ : ℝ}
    (hδ : 0 < δ)
    (hu's : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) P))
    (hu'0 : ∀ x, u' x ≠ 0) (hGu : ∀ x, (G (Φ x) : E3) = differential (𝓡 3) (𝓡 3) Φ x (u' x))
    (hu'u : ∀ x, ρ x ≤ R + 1 / 4 → u' x = u x)
    (hu'hor : ∀ x, R < ρ x → SeibergWitten.direction he u' x 2 = 0)
    (hGthin : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ δ → (G (σ i p) : E3) =
      -Canon.tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0)) :
    ∃ (C : Canon.Link) (hC : ∀ i j, Canon.AreDisjointLoops (C.curve j) (L.curve i)),
      L.HasCharge o τ ψ σ G (L.locusCharge C hC) ∧
      ∃ γ : Fin C.numComponents → C(stdSimplex ℝ (Fin 2), P),
        (∀ j s, Φ (γ j s) = ψ (toSphereThree (C.curve j (s.1 1)))) ∧
        ∀ (θ : P → ℂ), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ →
          ∀ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of P)) →+ ℤ, IsWindingHom θ α →
            2 * IsTuraevClass.degree oP he θ u = ∑ j, (α (cycleClass ℤ
              (singularChainComplexB ℤ P) 1 (singularChainComplexB.ofSimplex ℤ 1 (γ j))) : ℝ) := by
  have := g.t2Space
  have := g.compactSpace
  have hsys := g.isTubeSystem_solid
  -- the push
  obtain ⟨c, φ, F, hc, hcδ, hc1, hφ, hF0, hF1, hFc, hφσ⟩ :=
    (hsys.scale two_ne_zero).exists_radial_push (half_pos hδ)
  have hφ2 : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 2 → φ.symm (σ i (tubeScale c p)) = σ i p := fun i p hp' => by
    have h := hφσ i (p.1, (2 : ℝ)⁻¹ • p.2) (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith)
    simp only [comp_apply, Canon.tubeScale_apply, smul_comm (2 : ℝ) c,
      smul_inv_smul₀ (two_ne_zero' ℝ)] at h
    rw [Canon.tubeScale_apply, ← h, φ.symm_apply_apply]
  have hdφ : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → ∀ ξ : ℝ × ℂ,
      differential (𝓡 3) (𝓡 3) φ.symm (σ i (tubeScale c p))
        (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (tubeScale c p) (tubeScale c ξ)) =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p ξ := fun i p hp' ξ => by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (tubeScale c p) :=
      (hsys.isLocalDiffeomorph i _).contMDiffAt.mdifferentiableAt (by simp)
    have hev : φ.symm ∘ (σ i ∘ tubeScale c) =ᶠ[𝓝 p] σ i :=
      eventually_of_mem ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp')
        fun q (hq : ‖q.2‖ < 2) => hφ2 i q hq.le
    have hσc := hd.hasMFDerivAt.comp p (tubeScale c).hasFDerivAt.hasMFDerivAt
    have h := ((φ.symm.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hσc).mfderiv
    rw [hev.mfderiv_eq] at h
    exact (DFunLike.congr_fun h ξ).symm
  have hscale : ∀ z : ℂ, tubeScale c (0, z) = (0, c • z) := fun z => rfl
  set v : Canon.NonsingularVectorField 3 M := G.map φ.symm with hv
  have hvG : ∀ y, (v (φ.symm y) : E3) = differential (𝓡 3) (𝓡 3) φ.symm y (G y) := fun y =>
    Canon.pushforwardField_apply φ.symm _ y
  have hvtube : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → (v (σ i p) : E3) =
      -Canon.tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0) := fun i p hp' => by
    rw [← hφ2 i p (hp'.trans one_le_two), hvG, hGthin i (tubeScale c p) (by
      rw [Canon.norm_tubeScale_snd hc.le]
      nlinarith [norm_nonneg p.2]), map_smul, hφ2 i p (hp'.trans one_le_two)]
    refine congrArg _ ?_
    rw [← hdφ i p (hp'.trans_lt one_lt_two) (1, 0)]
    simp
  -- the pushed piece
  set Φ' : P → M := φ.symm ∘ Φ with hΦ'
  have hcore : ∀ i t, φ.symm (σ i (t, 0)) = σ i (t, 0) := fun i t => by
    simpa using hφ2 i (t, 0) (by simp)
  obtain ⟨φ', hφ', hl', -⟩ := hφ.exists_inverse
  have hinv : φ' = φ.symm := funext fun y => by
    have := hl' (φ.symm y)
    rwa [φ.apply_symm_apply] at this
  have hdΦ' : ∀ x (a : TangentSpace (𝓡 3) x), differential (𝓡 3) (𝓡 3) Φ' x a =
      differential (𝓡 3) (𝓡 3) φ.symm (Φ x) (differential (𝓡 3) (𝓡 3) Φ x a) := fun x a =>
    DFunLike.congr_fun (mfderiv_comp x (φ.symm.contMDiff.mdifferentiableAt (by simp))
      ((hp.isLocalDiffeomorph x).contMDiffAt.mdifferentiableAt (by simp))) a
  have hp' : IsExteriorPiece L o σ e Φ' :=
    { isOpenEmbedding := φ.symm.toHomeomorph.isOpenEmbedding.comp hp.isOpenEmbedding
      isLocalDiffeomorph := fun x => IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := M)
        (hp.isLocalDiffeomorph x) (g := φ.symm) (φ.symm.isLocalDiffeomorph _)
      range_eq := by
        ext q
        rw [hΦ', range_comp, hp.range_eq]
        constructor
        · rintro ⟨y, hy, rfl⟩ i t h
          exact hy i t (φ.symm.injective ((hcore i t).trans h))
        · intro hq
          refine ⟨φ q, fun i t h => hq i t ?_, φ.symm_apply_apply q⟩
          rw [← hcore i t, h, φ.symm_apply_apply]
      positive := fun x => by
        obtain ⟨_, h⟩ := Canon.IsCompactlyIsotopicToId.isOrientationPreserving
          (o := o) hφ'.isCompactlyIsotopicToId (Φ x)
        rw [hinv] at h
        refine (congrArg _ (funext fun i => ?_)).mp ((h _).1 (hp.positive x))
        exact (hdΦ' x _).symm }
  obtain ⟨R', hRR', hrR'⟩ : ∃ R', R ≤ R' ∧ ∀ i, r i * Real.exp (-R') ≤ c :=
    ⟨R + ∑ i, |Real.log (r i / c)|, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      abs_nonneg _), fun i => by
      have h1 : Real.log (r i / c) ≤ R + ∑ j, |Real.log (r j / c)| := by
        have := Finset.single_le_sum (f := fun j => |Real.log (r j / c)|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i)
        linarith [le_abs_self (Real.log (r i / c))]
      have h2 := Real.exp_le_exp.2 (neg_le_neg h1)
      rw [Real.exp_neg (Real.log _), Real.exp_log (div_pos (hE.pos i) hc), inv_div] at h2
      rw [mul_comm, ← le_div_iff₀ (hE.pos i)]
      exact h2⟩
  have huv : ∀ x ∈ {x | ρ x ≤ R'}, ∃ a : ℝ, 0 < a ∧
      (v (Φ' x) : E3) = a • differential (𝓡 3) (𝓡 3) Φ' x (u' x) := fun x _ =>
    ⟨1, one_pos, by rw [hΦ', comp_apply, hvG, one_smul, ← hΦ', hdΦ', hGu]⟩
  have hrad : ∀ x ∉ {x | ρ x ≤ R'}, ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ < 1 ∧ Φ' x = σ i p ∧
      ∀ a : TangentSpace (𝓡 3) x, differential (𝓡 3) (𝓡 3) Φ' x a =
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (0, p.2) → frameCoords he x a 2 < 0 := by
    intro x hx
    have hx' : R' < ρ x := not_le.1 hx
    have hx0 : 0 < ρ x := lt_of_le_of_lt (hR.trans hRR') hx'
    obtain ⟨i, p, hpr, hxp⟩ := hE.cover x hx0
    have hz : p.2 ≠ 0 := (hp.snd_ne_zero_iff g i p).1 ⟨x, hxp⟩
    rw [hE.height x i p hxp hpr] at hx'
    have hzc : ‖p.2‖ < c := by
      refine lt_of_lt_of_le ?_ (hrR' i)
      rw [← Real.exp_log (norm_pos_iff.2 hz), ← Real.exp_log (hE.pos i), ← Real.exp_add,
        Real.exp_lt_exp]
      linarith
    obtain ⟨q, rfl, hq⟩ : ∃ q, tubeScale c q = p ∧ ‖q.2‖ < 1 := ⟨(p.1, c⁻¹ • p.2),
      Prod.ext rfl (smul_inv_smul₀ hc.ne' p.2), by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), ← div_eq_inv_mul,
          div_lt_one hc]
        exact hzc⟩
    have hΦq : Φ' x = σ i q := by rw [hΦ', comp_apply, hxp, hφ2 i q (by linarith)]
    refine ⟨i, q, hq, hΦq, fun a ha => ?_⟩
    rw [(hE.frameCoords_two hp g hx0 hpr hxp).2 ?_]
    · norm_num
    refine (Canon.bijective_differential (φ.symm.isLocalDiffeomorph (Φ x)) (by simp)).1 ?_
    rw [← hdΦ', ha, hxp, ← hdφ i q (by linarith) (0, q.2)]
    rfl
  obtain ⟨C, hC, hcharge, γ', hγ', hdeg⟩ := hp'.exists_hasCharge_degree g oP ho v hvtube
    hu's hu'0 (hE.isCompact_le R') huv (fun x hx => hu'hor x (hRR'.trans_lt (not_le.1 hx))) hrad
  -- the loops of the link in the piece
  let X := ↥(L.image)ᶜ
  have hlift : ∀ (s : unitInterval) (y : X), F (s, ψ (toSphereThree y.1)) ∈ range Φ := by
    intro s y
    have hy : ψ (toSphereThree (y : E3)) ∈ range Φ := ⟨_, hp.apply_exteriorLift g y.2⟩
    rw [hp.range_eq] at hy ⊢
    exact fun i t => by simpa using hFc s _ (fun j t' => by simpa using hy j t') i t
  choose l hl using hlift
  have hψc : Continuous fun y : X => ψ (toSphereThree y.1) :=
    continuous_iff_continuousAt.2 fun y => ContinuousAt.comp
      (f := Subtype.val) (g := fun z : E3 => ψ (toSphereThree z))
      (g.isLocalDiffeomorphAt_exterior y.2).contMDiffAt.continuousAt
      continuous_subtype_val.continuousAt
  have hlc : Continuous fun q : unitInterval × X => l q.1 q.2 :=
    hp.isOpenEmbedding.isInducing.continuous_iff.2
      ((F.continuous.comp (continuous_fst.prodMk (hψc.comp continuous_snd))).congr
        fun q => (hl q.1 q.2).symm)
  have hcurve : ∀ j t, C.curve j t ∈ (L.image)ᶜ := fun j t => fun h => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    exact (hC i j).apply_ne t s hs.symm
  let s₀ : Fin C.numComponents → C(stdSimplex ℝ (Fin 2), X) := fun j =>
    ⟨fun s => ⟨C.curve j (s.1 1), hcurve j _⟩, ((C.smooth j).continuous.comp
      ((continuous_apply 1).comp continuous_subtype_val)).subtype_mk _⟩
  let f₀ : C(X, P) := ⟨fun y => l 0 y, hlc.comp (continuous_const.prodMk continuous_id)⟩
  let f₁ : C(X, P) := ⟨fun y => l 1 y, hlc.comp (continuous_const.prodMk continuous_id)⟩
  have hhom : f₀.Homotopic f₁ :=
    ⟨{ toContinuousMap := ⟨fun q => l q.1 q.2, hlc⟩
       map_zero_left := fun y => rfl
       map_one_left := fun y => rfl }⟩
  have hγ₁ : ∀ j, γ' j = f₁.comp (s₀ j) := fun j => ContinuousMap.ext fun s => by
    refine hp.isOpenEmbedding.injective (φ.symm.injective ((hγ' j s).trans ?_))
    show _ = φ.symm (Φ (l 1 _))
    rw [hl, hF1, φ.symm_apply_apply]
    rfl
  refine ⟨C, hC, ?_,
    fun j => f₀.comp (s₀ j), fun j s => (hl 0 _).trans (hF0 _), fun θ hθ α hα => ?_⟩
  · obtain ⟨_, v', w, C', hC', ⟨q, hq⟩, hcf, hk⟩ := hcharge
    have hGv : Canon.AreHomotopicOn univ G v := Canon.areHomotopicOn_map
      (U := univ) (show Canon.IsIsotopicToIdIn (𝓡 3) univ φ.symm from hinv ▸ hφ') G
    exact ⟨g, v', w, C', hC', ⟨q, (hGv.mono (subset_univ _)).trans hq⟩, hcf, hk⟩
  · have hd := hdeg θ hθ α hα
    rw [degree_eq_of_eqOn oP ho hθ hE.contMDiff.continuous
      (by linarith : R < R + 1 / 4) (hE.isCompact_le R) hu hu0 hu's hu'0 hu'u
      hhor hu'hor] at hd
    rw [hd]
    refine Finset.sum_congr rfl fun j _ => congrArg (fun z => ((α z : ℤ) : ℝ)) ?_
    rw [hγ₁ j]
    refine (cycleClass_ofSimplex_comp_eq_of_homotopic ℤ hhom 1 (s₀ j)
      (isCycle_ofSimplex_one ℤ _ (Subtype.ext ?_))).symm
    show C.curve j _ = C.curve j _
    simpa using C.periodic j 0

/-- **The charge of twice the degree.**  Below the height `R` the field of the result of the
surgery is the given one; the loops are those of the link of its charge, read in the piece. -/
theorem exists_hasCharge_degree (oP : Manifold.Orientation (𝓡 3) P)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = oP.toFun x)
    {u : (x : P) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) P))
    (hu0 : ∀ x, u x ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    (hdir : ∀ x, R < ρ x → SeibergWitten.direction he u x = n₀ x) :
    ∃ (G : Canon.NonsingularVectorField 3 M) (C : Canon.Link)
      (hC : ∀ i j, Canon.AreDisjointLoops (C.curve j) (L.curve i)),
      (∀ x, ρ x ≤ R → (G (Φ x) : E3) = differential (𝓡 3) (𝓡 3) Φ x (u x)) ∧
      L.HasCharge o τ ψ σ G (L.locusCharge C hC) ∧
      ∃ γ : Fin C.numComponents → C(stdSimplex ℝ (Fin 2), P),
        (∀ j s, Φ (γ j s) = ψ (toSphereThree (C.curve j (s.1 1)))) ∧
        ∀ (θ : P → ℂ), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ →
          ∀ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of P)) →+ ℤ, IsWindingHom θ α →
            2 * IsTuraevClass.degree oP he θ u = ∑ j, (α (cycleClass ℤ
              (singularChainComplexB ℤ P) 1 (singularChainComplexB.ofSimplex ℤ 1 (γ j))) : ℝ) := by
  obtain ⟨G, u', δ, hδ, hu's, hu'0, hGu, hu'u, hu'hor, hGthin⟩ :=
    hE.exists_adapted_extension hp g hu hu0 hR hdir
  obtain ⟨C, hC, hcharge, hγ⟩ := hE.exists_hasCharge_degree_of_extension hp g oP ho hu hu0 hR
    (fun x hx => hE.direction_two hp g (hR.trans_lt hx) (hdir x hx)) hδ hu's hu'0 hGu hu'u
    hu'hor hGthin
  exact ⟨G, C, hC, fun x hx => by rw [hGu, hu'u x (by linarith)], hcharge, hγ⟩

end IsTubeEnds

end SeibergWitten.TorsionSide
