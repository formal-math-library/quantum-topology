/-
Balanced diagrams carried along diffeomorphisms of sutured manifolds.
-/
import Canon.Lemmas.Sutured.DiagramPushforward

/-!
# Diagrams carried to a diffeomorphic sutured manifold

An orientation preserving diffeomorphism of sutured manifolds that carries `R₊`, `R₋` and the
annuli onto those of the target and is `(z, t) ↦ (ρ z, t)` in the collars near the annuli carries
a balanced diagram to one with the same surface and the same circles.

## Main definitions

* `Sutured.BalancedDiagram.transported`: the carried diagram.

## Main results

* `Sutured.BalancedDiagram.exists_transported`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M']

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡∂ 3) ∞ M'] in
/-- A trajectory is carried to a trajectory of the image field. -/
theorem isMIntegralCurveOn_pushField_between (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M')
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {c : ℝ → M} {s : Set ℝ}
    (h : IsMIntegralCurveOn c w s) :
    IsMIntegralCurveOn (φ ∘ c) (pushField (𝓡∂ 3) (𝓡∂ 3) φ w) s := fun t ht => by
  have := ((φ.mdifferentiable (by simp) (c t)).hasMFDerivAt).comp_hasMFDerivWithinAt t (h t ht)
  refine this.congr_mfderiv ?_
  ext
  rw [Function.comp_apply, pushField_apply (show Injective (φ : M → M') from φ.injective)]
  exact congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ (c t)) (one_smul ℝ (w (c t))) |>.trans
    (one_smul ℝ _).symm

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡∂ 3) ∞ M'] in
/-- The field carried along a diffeomorphism and back. -/
theorem pushField_symm_pushField_between (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M')
    (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) :
    pushField (𝓡∂ 3) (𝓡∂ 3) φ.symm (pushField (𝓡∂ 3) (𝓡∂ 3) φ w) = w := by
  funext q
  have h := pushField_apply (I := 𝓡∂ 3) (I' := 𝓡∂ 3) (EquivLike.injective φ.symm)
    (pushField (𝓡∂ 3) (𝓡∂ 3) φ w) (φ q)
  rw [pushField_apply (EquivLike.injective φ) w q] at h
  have h' := mfderiv_comp_apply (f := φ) (g := φ.symm) q (φ.symm.mdifferentiable (by simp) _)
    (φ.mdifferentiable (by simp) q) (w q)
  rw [show (φ.symm ∘ φ : M → M) = id from funext φ.symm_apply_apply, mfderiv_id] at h'
  rw [φ.symm_apply_apply] at h
  exact h.trans h'.symm

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡∂ 3) ∞ M'] in
/-- A diffeomorphism carries the boundary onto the boundary. -/
theorem mem_boundary_iff (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M') {p : M} :
    φ p ∈ (𝓡∂ 3).boundary M' ↔ p ∈ (𝓡∂ 3).boundary M := by
  show (𝓡∂ 3).IsBoundaryPoint (φ p) ↔ (𝓡∂ 3).IsBoundaryPoint p
  rw [(𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint,
    (𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint,
    (φ.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)]

/-- A map that preserves orientation at a point carries positive bases there to positive bases. -/
theorem IsPositiveFrame.map_mfderiv {o : Manifold.Orientation (𝓡∂ 3) M}
    {o' : Manifold.Orientation (𝓡∂ 3) M'} {f : M → M'} {p : M} (hf : o.PreservesAt o' f p)
    {v : Fin 3 → TangentSpace (𝓡∂ 3) p} (h : IsPositiveFrame o p v) :
    IsPositiveFrame o' (f p) fun i => mfderiv (𝓡∂ 3) (𝓡∂ 3) f p (v i) := by
  obtain ⟨A, hA, hor⟩ := hf
  obtain ⟨B, hB, hBo⟩ := h
  refine ⟨B.map A, fun i => by rw [Module.Basis.map_apply, hB, hA], ?_⟩
  refine (Module.Basis.orientation_map B A).trans ?_
  rw [hBo]
  exact (DFunLike.congr_fun (_root_.Orientation.reindex_refl ℝ
    (TangentSpace (𝓡∂ 3) (f p))) _).symm.trans hor

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'}

/-- A gradient-like pair is carried to one. -/
theorem IsGradientLike.transported (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M') (hP : φ '' γ.rPlus = γ'.rPlus)
    (hM : φ '' γ.rMinus = γ'.rMinus) (hA : φ '' γ.annuli = γ'.annuli)
    {π : Fin γ.numAnnuli → Fin γ'.numAnnuli} (hπ : Surjective π)
    {ρ : Fin γ.numAnnuli → Circle → Circle} (hρ : ∀ i, Surjective (ρ i))
    (hstd : ∀ i z t, |t| ≤ 5 / 4 → φ (γ.collar i (z, t)) = γ'.collar (π i) (ρ i z, t))
    {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ}
    {a b : Fin d → M} (h : IsGradientLike γ w f a b) :
    IsGradientLike γ' (pushField (𝓡∂ 3) (𝓡∂ 3) φ w) (f ∘ φ.symm) (φ ∘ a) (φ ∘ b) := by
  have hinj : Injective (φ : M → M') := φ.injective
  have hsurj : Surjective (φ : M → M') := φ.surjective
  obtain ⟨hw, hf, ⟨ha, hb, hab⟩, hz, hlow, hup, ⟨hrange, hminus, hplus, hsut⟩, hinc, hbd⟩ := h
  have hint : ∀ p, (φ p ∈ (𝓡∂ 3).interior M' ↔ p ∈ (𝓡∂ 3).interior M) := fun p =>
    ((φ.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).symm
  have hpush : ∀ (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (q : M),
      pushField (𝓡∂ 3) (𝓡∂ 3) φ v (φ q) = mfderiv (𝓡∂ 3) (𝓡∂ 3) φ q (v q) := fun v q =>
    pushField_apply hinj v q
  have hzero : ∀ q, pushField (𝓡∂ 3) (𝓡∂ 3) φ w (φ q) = 0 ↔ w q = 0 := fun q => by
    rw [hpush]
    exact (φ.mfderivToContinuousLinearEquiv (by simp) q).map_eq_zero_iff
  have hsymm : ∀ (q : M) (v : TangentSpace (𝓡∂ 3) q),
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ.symm (φ q) (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ q v) :
        EuclideanSpace ℝ (Fin 3)) = v := fun q v => by
    have h := mfderiv_comp_apply (f := φ) (g := φ.symm) q (φ.symm.mdifferentiable (by simp) _)
      (φ.mdifferentiable (by simp) q) v
    rw [show (φ.symm ∘ φ : M → M) = id from funext φ.symm_apply_apply, mfderiv_id] at h
    exact h.symm
  have hst : ∀ {p k}, HasStandardZero w p k →
      HasStandardZero (pushField (𝓡∂ 3) (𝓡∂ 3) φ w) (φ p) k := by
    rintro p k ⟨hp, e, he, hpe, hwe⟩
    refine ⟨(hint p).2 hp, chartMap φ.toHomeomorph e,
      chartMap_mem_maximalAtlas (I := 𝓡∂ 3) φ le_rfl he, ?_, fun q' hq' => ?_⟩
    · rw [chartMap_source]
      exact mem_image_of_mem _ hpe
    rw [chartMap_source] at hq'
    obtain ⟨q, hq, rfl⟩ := hq'
    have hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun r => (e r).1) q :=
      ((((𝓡∂ 3).contMDiff).comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)).contMDiffAt
        (e.open_source.mem_nhds hq)).mdifferentiableAt (n := ∞) (by simp)
    show (mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((fun r => (e r).1) ∘ φ.symm) (φ q)
        (pushField (𝓡∂ 3) (𝓡∂ 3) φ w (φ q)) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) *
        ((e (φ.symm (φ q))).1 i - (e (φ.symm (φ p))).1 i)
    rw [mfderiv_comp_apply (φ q) ((φ.symm_apply_apply q).symm ▸ hd)
      (φ.symm.mdifferentiable (by simp) _), hpush, hsymm,
      φ.symm_apply_apply, φ.symm_apply_apply]
    exact hwe q hq
  have hcpre : ∀ (j : Fin γ'.numAnnuli) (z' : Circle) (t : ℝ), |t| ≤ 1 → ∃ i z,
      π i = j ∧ ρ i z = z' ∧ φ (γ.collar i (z, t)) = γ'.collar j (z', t) := fun j z' t ht => by
    obtain ⟨i, rfl⟩ := hπ j
    obtain ⟨z, rfl⟩ := hρ i z'
    exact ⟨i, z, rfl, rfl, hstd i z t (ht.trans (by norm_num))⟩
  refine ⟨?_, hf.comp φ.symm.contMDiff,
    ⟨hinj.comp ha, hinj.comp hb, ?_⟩, fun q' => ?_, fun i => ⟨hst (hlow i).1, ?_⟩,
    fun j => ⟨hst (hup j).1, ?_⟩, ⟨fun q => hrange _, fun q' hq => ?_, fun q' hq => ?_,
      fun j z' => ?_⟩, fun q' hq' hne => ?_, fun q' => ?_⟩
  · have h := contMDiffOn_pushField hinj φ.isLocalDiffeomorph isOpen_univ hw.contMDiffOn
    rw [image_univ] at h
    exact contMDiffOn_univ.1 (hsurj.range_eq ▸ h)
  · rw [range_comp, range_comp]
    exact disjoint_image_of_injective hinj hab
  · obtain ⟨q, rfl⟩ := hsurj q'
    rw [hzero, hz, range_comp, range_comp, ← image_union, hinj.mem_set_image]
  · simpa using (hlow i).2
  · simpa using (hup j).2
  · obtain ⟨q, hq0, rfl⟩ := hM.symm.subset hq
    simpa using hminus q hq0
  · obtain ⟨q, hq0, rfl⟩ := hP.symm.subset hq
    simpa using hplus q hq0
  · obtain ⟨i, z, -, -, he⟩ := hcpre j z' 0 (by norm_num)
    show f (φ.symm (γ'.collar j (z', 0))) = 0
    rw [← he, φ.symm_apply_apply]
    exact hsut i z
  · obtain ⟨p, rfl⟩ := hsurj q'
    have hp : p ∉ {q | ∃ i z, q = γ.collar i (z, -1) ∨ q = γ.collar i (z, 1)} := by
      rintro ⟨i, z, rfl | rfl⟩
      · exact hq' ⟨π i, ρ i z, Or.inl (hstd i z (-1) (by norm_num))⟩
      · exact hq' ⟨π i, ρ i z, Or.inr (hstd i z 1 (by norm_num))⟩
    rw [mfderiv_comp_apply (φ p) (hf.mdifferentiable (by simp) _)
      (φ.symm.mdifferentiable (by simp) _), hpush, hsymm, φ.symm_apply_apply]
    exact hinc p hp fun h0 => hne ((hzero p).2 h0)
  · obtain ⟨p, rfl⟩ := hsurj q'
    have hdm : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) φ p := φ.mdifferentiable (by simp) p
    have hbij : Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ p) :=
      (φ.mfderivToContinuousLinearEquiv (by simp) p).bijective
    have hout : ∀ u : TangentSpace (𝓡∂ 3) p, φ p ∈ (𝓡∂ 3).boundary M' →
        IsOutwardPointing (𝓡∂ 3) p u →
        IsOutwardPointing (𝓡∂ 3) (φ p) (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ p u) := fun u hb hu =>
      IsOutwardPointing.map_mfderiv hdm hbij hb hu
    refine ⟨fun ⟨h1, h1A⟩ => ?_, fun ⟨h1, h1A⟩ => ?_, fun j z' t ht hc => ?_⟩
    · rw [← hP, hinj.mem_set_image] at h1
      rw [← hA, hinj.mem_set_image] at h1A
      rw [hpush]
      refine hout _ ?_ ((hbd p).1 ⟨h1, h1A⟩)
      rw [γ'.boundary_eq, ← hP]
      exact Or.inl (Or.inl (Or.inl ⟨p, h1, rfl⟩))
    · rw [← hM, hinj.mem_set_image] at h1
      rw [← hA, hinj.mem_set_image] at h1A
      rw [hpush]
      have h2 := hout _ (by
        rw [γ'.boundary_eq, ← hM]
        exact Or.inl (Or.inl (Or.inr ⟨p, h1, rfl⟩))) ((hbd p).2.1 ⟨h1, h1A⟩)
      rwa [(mfderiv (𝓡∂ 3) (𝓡∂ 3) φ p).map_neg] at h2
    · obtain ⟨i, z, hi, hzz, he⟩ := hcpre j z' t (abs_le.2 ht)
      have hp : γ.collar i (z, t) = p := hinj (he.trans hc)
      obtain ⟨k, hk, hwk⟩ := (hbd p).2.2 i z t ht hp
      refine ⟨k, hk, ?_⟩
      set c : ℝ → M := fun s => γ.collar i (z, s)
      have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c t :=
        (((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
          (by simp) t)
      have hev : (φ : M → M') ∘ c =ᶠ[𝓝 t] fun s => γ'.collar j (z', s) := by
        have ht' : |t| < 5 / 4 := lt_of_le_of_lt (abs_le.2 ht) (by norm_num)
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht'] with s hs
        rw [← hi, ← hzz]
        exact hstd i z s (le_of_lt hs)
      have h := mfderiv_comp_apply (f := c) (g := φ) t (hp.symm ▸ hdm) hcd (1 : ℝ)
      rw [hev.mfderiv_eq] at h
      have hwk' : (w p : EuclideanSpace ℝ (Fin 3)) =
          k • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := hwk
      show (pushField (𝓡∂ 3) (𝓡∂ 3) φ w (φ p) : EuclideanSpace ℝ (Fin 3)) =
        k • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ'.collar j (z', s)) t (1 : ℝ) :
          EuclideanSpace ℝ (Fin 3))
      subst hp
      rw [hpush]
      exact (congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ (c t)) hwk').trans
        ((map_smul _ _ _).trans (congrArg (k • ·) h.symm))

namespace BalancedDiagram

/-- A balanced diagram carried along an orientation preserving diffeomorphism of sutured manifolds
that is standard near the annuli. -/
def transported (D : BalancedDiagram γ) (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M')
    (ho : o.Preserves o' φ) (hP : φ '' γ.rPlus = γ'.rPlus) (hM : φ '' γ.rMinus = γ'.rMinus)
    (hA : φ '' γ.annuli = γ'.annuli) (hT' : γ'.tori = ∅)
    {π : Fin γ.numAnnuli → Fin γ'.numAnnuli} (hπ : Surjective π)
    {ρ : Fin γ.numAnnuli → Circle → Circle} (hρ : ∀ i, Surjective (ρ i))
    (hstd : ∀ i z t, |t| ≤ 5 / 4 → φ (γ.collar i (z, t)) = γ'.collar (π i) (ρ i z, t)) :
    BalancedDiagram γ' where
  size := D.size
  Surface := D.Surface
  inclusion := φ ∘ D.inclusion
  lower := D.lower
  upper := D.upper
  field := pushField (𝓡∂ 3) (𝓡∂ 3) φ D.field
  height := D.height ∘ φ.symm
  lowerZero := φ ∘ D.lowerZero
  upperZero := φ ∘ D.upperZero
  tori_eq_empty := hT'
  isGradientLike := D.isGradientLike.transported φ hP hM hA hπ hρ hstd
  isEmbedding := φ.toHomeomorph.isEmbedding.comp D.isEmbedding
  contMDiff := φ.contMDiff.comp D.contMDiff
  injective_mfderiv := fun z => by
    rw [mfderiv_comp z (φ.mdifferentiable (by simp) _) (D.contMDiff.mdifferentiable (by simp) _)]
    exact (φ.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (D.injective_mfderiv z)
  range_inclusion := by
    rw [range_comp, D.range_inclusion]
    ext x
    obtain ⟨q, rfl⟩ := EquivLike.surjective φ x
    rw [(EquivLike.injective φ).mem_set_image]
    simp only [mem_ofPred_eq, comp_apply, φ.symm_apply_apply]
    exact and_congr_left fun _ => ((φ.isLocalDiffeomorph q).isInteriorPoint_iff (by simp))
  positive := fun z => by
    refine (congrArg (IsPositiveFrame o' (φ (D.inclusion z))) (funext fun i => ?_)).mp
      ((D.positive z).map_mfderiv (ho _))
    rw [mfderiv_comp z (φ.mdifferentiable (by simp) _) (D.contMDiff.mdifferentiable (by simp) _)]
    fin_cases i
    exacts [(pushField_apply (EquivLike.injective φ) D.field _).symm, rfl, rfl]
  lower_isSmoothEmbedding := D.lower_isSmoothEmbedding
  upper_isSmoothEmbedding := D.upper_isSmoothEmbedding
  range_lower := fun i => by
    rw [image_comp, D.range_lower, range_comp]
    ext x
    obtain ⟨q, rfl⟩ := EquivLike.surjective φ x
    rw [(EquivLike.injective φ).mem_set_image]
    simp only [mem_ofPred_eq, (EquivLike.injective φ).mem_set_image]
    refine and_congr_right fun _ => ⟨fun ⟨c, hc, h0, hlim⟩ => ⟨φ ∘ c,
      isMIntegralCurveOn_pushField_between φ hc, congrArg φ h0,
      (φ.continuous.tendsto _).comp hlim⟩, fun ⟨c, hc, h0, hlim⟩ => ⟨φ.symm ∘ c, ?_, ?_, ?_⟩⟩
    · have h := isMIntegralCurveOn_pushField_between φ.symm hc
      rwa [pushField_symm_pushField_between] at h
    · rw [comp_apply, h0, φ.symm_apply_apply]
    · simpa using (φ.symm.continuous.tendsto _).comp hlim
  range_upper := fun j => by
    rw [image_comp, D.range_upper, range_comp]
    ext x
    obtain ⟨q, rfl⟩ := EquivLike.surjective φ x
    rw [(EquivLike.injective φ).mem_set_image]
    simp only [mem_ofPred_eq, (EquivLike.injective φ).mem_set_image]
    refine and_congr_right fun _ => ⟨fun ⟨c, hc, h0, hlim⟩ => ⟨φ ∘ c,
      isMIntegralCurveOn_pushField_between φ hc, congrArg φ h0,
      (φ.continuous.tendsto _).comp hlim⟩, fun ⟨c, hc, h0, hlim⟩ => ⟨φ.symm ∘ c, ?_, ?_, ?_⟩⟩
    · have h := isMIntegralCurveOn_pushField_between φ.symm hc
      rwa [pushField_symm_pushField_between] at h
    · rw [comp_apply, h0, φ.symm_apply_apply]
    · simpa using (φ.symm.continuous.tendsto _).comp hlim
  transverse := D.transverse
  lower_reaches := fun p hp => by
    obtain ⟨x, hx, hb⟩ := D.lower_reaches p hp
    refine ⟨φ x, ?_, (mem_boundary_iff φ).2 hb⟩
    rw [image_comp]
    exact image_closure_subset_closure_image φ.continuous ⟨x, hx, rfl⟩
  upper_reaches := fun p hp => by
    obtain ⟨x, hx, hb⟩ := D.upper_reaches p hp
    refine ⟨φ x, ?_, (mem_boundary_iff φ).2 hb⟩
    rw [image_comp]
    exact image_closure_subset_closure_image φ.continuous ⟨x, hx, rfl⟩

/-- **Transport.**  A balanced diagram is carried along an orientation preserving diffeomorphism
of sutured manifolds that is standard near the annuli, with its surface and its circles. -/
theorem exists_transported (D : BalancedDiagram γ) (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M')
    (ho : o.Preserves o' φ) (hP : φ '' γ.rPlus = γ'.rPlus) (hM : φ '' γ.rMinus = γ'.rMinus)
    (hA : φ '' γ.annuli = γ'.annuli) (hT' : γ'.tori = ∅)
    {π : Fin γ.numAnnuli → Fin γ'.numAnnuli} (hπ : Surjective π)
    {ρ : Fin γ.numAnnuli → Circle → Circle} (hρ : ∀ i, Surjective (ρ i))
    (hstd : ∀ i z t, |t| ≤ 5 / 4 → φ (γ.collar i (z, t)) = γ'.collar (π i) (ρ i z, t)) :
    ∃ (D' : BalancedDiagram γ') (hd : D'.size = D.size) (e : D'.Surface ≃ₜ D.Surface),
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e ∧
      (∀ z, D'.inclusion z = φ (D.inclusion (e z))) ∧
      (∀ k, e '' range (D'.lower k) = range (D.lower (Fin.cast hd k))) ∧
      ∀ k, e '' range (D'.upper k) = range (D.upper (Fin.cast hd k)) :=
  ⟨D.transported φ ho hP hM hA hT' hπ hρ hstd, rfl, Homeomorph.refl D.Surface, mdifferentiable_id,
    fun _ => rfl, fun _ => image_id _, fun _ => image_id _⟩

end BalancedDiagram

end Sutured
