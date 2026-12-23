import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Absorption
import Canon.Other.Proofs.Lemmas.Manifold.ProductFactorOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Regular.Band
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelSpin
import Canon.Other.Proofs.Lemmas.Manifold.SpinPullback
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Regular intervals of a function on a filling

Over an interval of regular values in the interior a function on a filling is a product: there is
a closed oriented three-manifold whose product with the interval maps onto the band, the height
being the second coordinate, so that every slice is a regular level oriented as the boundary of
its sublevel.

## Main definitions

* `Canon.Bordism.IsLevelProduct`: the product structure of a band.

## Main results

* `Canon.isPositiveFrame_prod_real`: completing a frame of the first factor downwards;
* `Canon.Bordism.exists_regular_margins`, `Canon.Bordism.exists_isLevelProduct`;
* `Canon.Bordism.exists_isRegularLevel`: a regular interior value has a level;
* `Canon.Bordism.IsLevelProduct.exists_diffeomorph`: every copy of a level is a slice, up to an
  orientation preserving diffeomorphism;
* `Canon.Bordism.IsRegularLevel.exists_diffeomorph`,
  `Canon.Bordism.IsRegularLevel.exists_isLevelProduct`;
* `Canon.Bordism.IsLevelProduct.restrictsTo_iff`: the slices have one restricted spin structure.
-/

noncomputable section

open Module Set Filter Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- A negative number is a negative frame of the line. -/
theorem isPositiveFrame_neg_realOrientation {r : ℝ} (hr : r < 0) :
    IsPositiveFrame (-realOrientation) fun _ => r := by
  set b := (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  have hb : (fun _ => r) = fun i => r • b i := by
    funext i
    simp [b]
  show IsPositiveFrame (-b.orientation) _
  rw [Basis.orientation, isPositiveFrame_neg_rayOfNeZero, hb, AlternatingMap.map_smul_univ,
    Basis.det_self]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    finrank_self, pow_one]
  exact hr

/-- A negative frame of a space followed by any vector which goes down along the line is positive
for the product with the line. -/
theorem isPositiveFrame_prod_real {o : Orientation ℝ E (Fin (finrank ℝ E))}
    {v : Fin (finrank ℝ E) → E} (hv : IsPositiveFrame (-o) v) (u : E) {r : ℝ} (hr : r < 0) :
    IsPositiveFrame (prodOrientation o realOrientation)
      (Sum.elim (fun a => (v a, 0)) (fun _ => (u, r)) ∘ (prodFrameEquiv E ℝ).symm) := by
  obtain ⟨f, hf, hfo, hpos⟩ := (isPositiveFrame_prodOrientation_iff o realOrientation v
    fun _ => r).2 (Or.inr ⟨hv, isPositiveFrame_neg_realOrientation hr⟩)
  set Q := prodFrame v fun _ : Fin (finrank ℝ ℝ) => r
  set j := prodFrameEquiv E ℝ (Sum.inr ⟨0, by simp⟩) with hj
  have hsub : ∀ b b' : Fin (finrank ℝ ℝ), b = b' := fun b b' => by
    have := b.isLt
    have := b'.isLt
    simp only [finrank_self] at *
    omega
  have hup : ∀ z : E × ℝ,
      update Q j z = Sum.elim (fun a => (v a, 0)) (fun _ => z) ∘ (prodFrameEquiv E ℝ).symm := by
    intro z
    funext i
    obtain ⟨s, rfl⟩ := (prodFrameEquiv E ℝ).surjective i
    rcases s with a | b
    · rw [update_of_ne (fun e => by simp [hj] at e)]
      simp [Q, prodFrame]
    · rw [hj, hsub b ⟨0, by simp⟩, update_self]
      simp
  have hQ : update Q j ((0 : E), r) = Q := by rw [hup]; rfl
  have hzero : f (update Q j (u, (0 : ℝ))) = 0 := by
    refine f.map_linearDependent _ fun hli => ?_
    have he : update Q j (u, (0 : ℝ)) = LinearMap.inl ℝ E ℝ ∘
        (Sum.elim v (fun _ => u) ∘ (prodFrameEquiv E ℝ).symm) := by
      rw [hup]
      funext i
      rcases h : (prodFrameEquiv E ℝ).symm i with a | b <;> simp [h]
    have := ((he ▸ hli).of_comp _).fintype_card_le_finrank
    simp [finrank_prod] at this
  refine ⟨f, hf, hfo, ?_⟩
  rw [← hup, show ((u, r) : E × ℝ) = (u, 0) + (0, r) by simp, f.map_update_add, hzero, hQ,
    zero_add]
  exact hpos

/-- In positive dimension every orientation has a positive frame. -/
theorem exists_isPositiveFrame [Nontrivial E] (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ v, IsPositiveFrame o v := by
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, finrank_pos⟩⟩
  refine ⟨(finBasis ℝ E).adjustToOrientation o, ?_⟩
  conv_lhs => rw [← (finBasis ℝ E).orientation_adjustToOrientation o]
  exact isPositiveFrame_orientation_self _

omit [FiniteDimensional ℝ E] in
/-- Reversing one vector of a negative frame makes it positive, and conversely. -/
theorem isPositiveFrame_update_neg_iff {ι : Type*} [DecidableEq ι] {o : Orientation ℝ E ι}
    {v : ι → E} {j : ι} :
    IsPositiveFrame o (update v j (-v j)) ↔ IsPositiveFrame (-o) v := by
  induction o using Module.Ray.ind with | h f hf =>
  rw [isPositiveFrame_rayOfNeZero, isPositiveFrame_neg_rayOfNeZero, ← neg_one_smul ℝ (v j),
    f.map_update_smul, update_eq_self, neg_one_smul, Left.neg_pos_iff]

end Linear

namespace Bordism

variable {M : ClosedOrientedManifold 3} (W : Bordism M (ClosedOrientedManifold.empty 3))
  {f : W.carrier → ℝ}

/-- The map `P` identifies the product of `N` with the interval of values onto the band: it is a
diffeomorphism there, the height is the second coordinate, and every slice is a regular level. -/
structure IsLevelProduct {N : ClosedOrientedManifold 3} (f : W.carrier → ℝ) (lo hi : ℝ)
    (P : N.carrier × ℝ → W.carrier) : Prop where
  /-- The map is a local diffeomorphism over the interval. -/
  isLocalDiffeomorphAt : ∀ x, ∀ t ∈ Ioo lo hi,
    IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) ∞ P (x, t)
  /-- The map is injective over the interval. -/
  injOn : InjOn P (univ ×ˢ Ioo lo hi)
  /-- Its image is the band. -/
  image_eq : P '' (univ ×ˢ Ioo lo hi) = f ⁻¹' Ioo lo hi
  /-- The height is the second coordinate. -/
  height : ∀ x, ∀ t ∈ Ioo lo hi, f (P (x, t)) = t
  /-- The slices are regular levels. -/
  isRegularLevel : ∀ t ∈ Ioo lo hi, W.IsRegularLevel f t fun x => P (x, t)

/-- An interval of regular interior values lies in a larger one. -/
theorem exists_regular_margins (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ}
    (hint : ∀ x, f x ∈ Icc a b → (collarModel 3).IsInteriorPoint x)
    (hreg : ∀ x, f x ∈ Icc a b → ¬ IsCriticalPoint (collarModel 3) f x) :
    ∃ l u, l < a ∧ b < u ∧ ∀ x, f x ∈ Icc l u →
      (collarModel 3).IsInteriorPoint x ∧ ¬ IsCriticalPoint (collarModel 3) f x := by
  have hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f ∘ W.interiorIncl) := hf.comp W.contMDiff_interiorIncl
  obtain ⟨X, K, V, -, -, -, hV, hCV, -, hX⟩ :=
    exists_field_mfderiv_eq_one isOpen_univ hF.contMDiffOn
      (W.isCompact_preimage_interiorIncl (isClosed_Icc.preimage hf.continuous).isCompact hint)
      (subset_univ _) fun x hx h0 =>
        hreg _ hx ((W.isCriticalPoint_interiorIncl_iff hf x).1 ⟨hF.mdifferentiableAt (by simp), h0⟩)
  set G := f '' (W.interiorIncl '' V)ᶜ
  have hG : IsOpen Gᶜ :=
    ((W.isOpenEmbedding_interiorIncl.isOpenMap V hV).isClosed_compl.isCompact.image
      hf.continuous).isClosed.isOpen_compl
  have hab : Icc a b ⊆ Gᶜ := by
    rintro t ht ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ :=
      W.range_interiorIncl ▸ (show x ∈ (collarModel 3).interior W.carrier from hint x ht)
    exact hx ⟨y, hCV ht, rfl⟩
  rcases lt_or_ge b a with h | h
  · exact ⟨a - (a - b) / 3, b + (a - b) / 3, by linarith, by linarith,
      fun x hx => absurd (hx.1.trans hx.2) (by linarith)⟩
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.1 hG a (hab (left_mem_Icc.2 h))
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.1 hG b (hab (right_mem_Icc.2 h))
  refine ⟨a - ε₁ / 2, b + ε₂ / 2, by linarith, by linarith, fun x hx => ?_⟩
  have hxG : f x ∈ Gᶜ := by
    rcases lt_or_ge (f x) a with h' | h'
    · exact h₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1])
    rcases lt_or_ge b (f x) with h'' | h''
    · exact h₂ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.2])
    · exact hab ⟨h', h''⟩
  obtain ⟨y, hy, rfl⟩ : x ∈ W.interiorIncl '' V := by
    by_contra hx'
    exact hxG ⟨x, hx', rfl⟩
  refine ⟨W.isInteriorPoint_interiorIncl y, fun hc => ?_⟩
  have h1 := hX y hy
  rw [((W.isCriticalPoint_interiorIncl_iff hf y).2 hc).2] at h1
  exact zero_ne_one (α := ℝ) h1

/-- Over an interval of regular interior values the function is a product. -/
theorem exists_isLevelProduct (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ} (hab : a ≤ b)
    (hint : ∀ x, f x ∈ Icc a b → (collarModel 3).IsInteriorPoint x)
    (hreg : ∀ x, f x ∈ Icc a b → ¬ IsCriticalPoint (collarModel 3) f x) :
    ∃ (N : ClosedOrientedManifold 3) (P : N.carrier × ℝ → W.carrier) (lo hi : ℝ),
      lo < a ∧ b < hi ∧ W.IsLevelProduct f lo hi P := by
  obtain ⟨l, u, hla, hbu, hlu⟩ := W.exists_regular_margins hf hint hreg
  have hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f ∘ W.interiorIncl) := hf.comp W.contMDiff_interiorIncl
  have hK : IsCompact ((f ∘ W.interiorIncl) ⁻¹' Icc l u) :=
    W.isCompact_preimage_interiorIncl (isClosed_Icc.preimage hf.continuous).isCompact
      fun x hx => (hlu x hx).1
  obtain ⟨Φ, X, hc⟩ := exists_isFlowCollar_band hF hK fun x hx h0 =>
    (hlu _ hx).2 ((W.isCriticalPoint_interiorIncl_iff hf x).1 ⟨hF.mdifferentiableAt (by simp), h0⟩)
  set mid := (l + u) / 2
  set δ := (u - l) / 2
  have : CompactSpace hc.clock.Section := isCompact_univ_iff.1 (by
    rw [hc.isEmbedding_levelPoint.isInducing.isCompact_iff, image_univ, hc.range_levelPoint]
    refine hK.of_isClosed_subset ?_ fun x hx => Ioo_subset_Icc_self hx.1
    have : {x ∈ (f ∘ W.interiorIncl) ⁻¹' Ioo l u | (f ∘ W.interiorIncl) x - mid = 0} =
        (f ∘ W.interiorIncl) ⁻¹' {mid} := by
      ext x
      simp only [mem_preimage, mem_Ioo, mem_ofPred_eq, mem_singleton_iff, sub_eq_zero]
      exact ⟨And.right,
        fun h => ⟨⟨by simp only [h, mid]; linarith, by simp only [h, mid]; linarith⟩, h⟩⟩
    rw [this]
    exact isClosed_singleton.preimage hF.continuous)
  set C : hc.clock.Section × ℝ → W.carrier := W.interiorIncl ∘ hc.collar
  have hCl : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) ∞ C := fun q =>
    (hc.isLocalDiffeomorph_collar q).comp (K := collarModel 3) (P := W.carrier)
      (W.isLocalDiffeomorph_interiorIncl _)
  have hbij : ∀ z, Bijective (differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) C z) := fun z =>
    bijective_differential (hCl z) (by simp)
  obtain ⟨o, ho⟩ := ManifoldOrientation.exists_prod_eq ManifoldOrientation.real (0 : ℝ)
    (fun s t u => by rw [tangentCoordChange, tangentBundleCore_coordChange_model_space])
    (fun _ => rfl) (W.orientation.comap C (hCl.contMDiff.of_le (by simp)) hbij)
  let N : ClosedOrientedManifold 3 := { carrier := hc.clock.Section, orientation := -o }
  have hCh : ∀ q, f (C q) = collarHeight δ q.2 + mid := fun q => by
    have := hc.height_collar q
    simp only [comp_apply] at this
    show f (W.interiorIncl (hc.collar q)) = _
    linarith
  have hδ : ∀ t ∈ Ioo l u, |t - mid| < δ := fun t ht => abs_lt.2
    ⟨by simp only [mid, δ]; linarith [ht.1], by simp only [mid, δ]; linarith [ht.2]⟩
  have hrange : range C = f ⁻¹' Ioo l u := by
    rw [range_comp, hc.range_collar, preimage_comp, image_preimage_eq_inter_range,
      W.range_interiorIncl]
    exact inter_eq_left.2 fun x hx => (hlu x (Ioo_subset_Icc_self hx)).1
  let P : N.carrier × ℝ → W.carrier := fun q => C (q.1, collarTime δ (q.2 - mid))
  have hh : ∀ x, ∀ t ∈ Ioo l u, f (P (x, t)) = t := fun x t ht => by
    rw [hCh, collarHeight_collarTime (hδ t ht), sub_add_cancel]
  have hinj : InjOn P (univ ×ˢ Ioo l u) := by
    rintro ⟨x, s⟩ ⟨-, hs⟩ ⟨y, t⟩ ⟨-, ht⟩ h
    have h1 := hh x s hs
    rw [h, hh y t ht] at h1
    subst h1
    exact congrArg (fun z : hc.clock.Section × ℝ => (z.1, t))
      (hc.injective_collar (W.isOpenEmbedding_interiorIncl.injective h))
  let T : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (N.carrier × ℝ)
      (hc.clock.Section × ℝ) ∞ :=
    { toFun := fun q => (q.1, collarTime δ (q.2 - mid))
      invFun := fun q => (q.1, collarHeight δ q.2 + mid)
      source := univ ×ˢ Ioo l u
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun q _ => ⟨mem_univ _, by
        have h := abs_lt.1 (abs_collarHeight_lt (show (0 : ℝ) < δ by simp only [δ]; linarith) q.2)
        constructor <;> simp only [mid, δ] at h ⊢ <;> linarith [h.1, h.2]⟩
      left_inv' := fun q hq => Prod.ext rfl (by
        show collarHeight δ (collarTime δ (q.2 - mid)) + mid = q.2
        rw [collarHeight_collarTime (hδ _ hq.2), sub_add_cancel])
      right_inv' := fun q _ => Prod.ext rfl (by
        show collarTime δ (collarHeight δ q.2 + mid - mid) = q.2
        rw [add_sub_cancel_right, collarTime_collarHeight]
        simp only [δ]
        intro h
        linarith)
      open_source := isOpen_univ.prod isOpen_Ioo
      open_target := isOpen_univ
      contMDiffOn_toFun := fun q hq => (contMDiffAt_fst.prodMk
        ((contDiffAt_collarTime (hδ _ hq.2)).contMDiffAt.comp q
          (contMDiffAt_snd.sub contMDiffAt_const))).contMDiffWithinAt
      contMDiffOn_invFun := (contMDiff_fst.prodMk
        (((contDiff_collarHeight δ).contMDiff.comp contMDiff_snd).add contMDiff_const)).contMDiffOn }
  refine ⟨N, P, l, u, hla, hbu,
    fun x t ht => IsLocalDiffeomorphAt.comp (K := collarModel 3) (P := W.carrier) (g := C)
      ⟨T, ⟨mem_univ _, ht⟩, fun _ _ => rfl⟩ (hCl _), hinj, ?_, hh, fun t ht => ?_⟩
  · rw [← hrange, ← image_univ]
    show (C ∘ T) '' T.source = C '' T.target
    rw [image_comp, ← T.toPartialEquiv.image_source_eq_target]
  set s := collarTime δ (t - mid)
  have hι : ContMDiff (𝓡 3) (collarModel 3) ∞ fun x : N.carrier => P (x, t) :=
    hCl.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := s)))
  have hd : ∀ x (v : EuclideanSpace ℝ (Fin 3)),
      differential (𝓡 3) (collarModel 3) (fun x : N.carrier => P (x, t)) x v =
        differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) C (x, s) (v, 0) := fun x v => by
    show mfderiv (𝓡 3) (collarModel 3) (C ∘ fun x : hc.clock.Section => (x, s)) x v = _
    erw [mfderiv_comp x (hCl.contMDiff.mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const), mfderiv_prod_left]
    rfl
  refine ⟨fun x hx => (hlu x (hx ▸ Ioo_subset_Icc_self ht)).1,
    fun x hx => (hlu x (hx ▸ Ioo_subset_Icc_self ht)).2, hι, ?_, ?_, fun x v w h => ?_, ?_⟩
  · exact (hι.continuous.isClosedEmbedding fun x y h =>
      congrArg Prod.fst (hinj (x₁ := (x, t)) ⟨mem_univ _, ht⟩
        (x₂ := (y, t)) ⟨mem_univ _, ht⟩ h)).isEmbedding
  · refine Subset.antisymm (range_subset_iff.2 fun x => hh x t ht) fun x hx => ?_
    obtain ⟨⟨y, r⟩, rfl⟩ : x ∈ range C := hrange.symm ▸ (show f x ∈ Ioo l u from hx.symm ▸ ht)
    refine ⟨y, congrArg (fun r => C (y, r)) ?_⟩
    show s = r
    have := hCh (y, r)
    simp only [mem_preimage, mem_singleton_iff] at hx
    rw [hx] at this
    simp only [s, this, add_sub_cancel_right]
    exact collarTime_collarHeight (by simp only [δ]; intro h; linarith [ht.1, ht.2]) r
  · rw [hd, hd] at h
    exact congrArg Prod.fst ((hbij _).1 h)
  intro x e w hx ⟨x', h3, hx', hpos⟩ hw hneg
  obtain rfl : x' = x := (hx' 0).symm.trans (hx 0)
  obtain ⟨⟨q, r⟩, hqr⟩ := (hbij (x', s)).2 w.2
  have hr : r < 0 := by
    have hD : HasDerivAt (collarHeight δ) (δ * (2 / Real.pi * (1 / (1 + s ^ 2)))) s :=
      ((Real.hasDerivAt_arctan s).const_mul _).const_mul δ
    have hg : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (f ∘ C) (x', s)
        ((δ * (2 / Real.pi * (1 / (1 + s ^ 2)))) • ContinuousLinearMap.snd ℝ
          (EuclideanSpace ℝ (Fin 3)) ℝ) := by
      have h1 := ((hD.add_const mid).hasFDerivAt.hasMFDerivAt).comp (x', s)
        (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (x := (x', s)))
      refine (h1.congr_of_eventuallyEq (.of_forall hCh)).congr_mfderiv ?_
      exact ContinuousLinearMap.ext fun z : EuclideanSpace ℝ (Fin 3) × ℝ => mul_comm z.2 _
    rw [show w.proj = C (x', s) from hw, ← hqr] at hneg
    have h2 : differential (collarModel 3) 𝓘(ℝ, ℝ) f (C (x', s))
        (differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) C (x', s) (q, r)) =
          δ * (2 / Real.pi * (1 / (1 + s ^ 2))) * r := by
      show ((mfderiv (collarModel 3) 𝓘(ℝ, ℝ) f (C (x', s))).comp
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) C (x', s))) (q, r) = _
      rw [← mfderiv_comp _ (hf.mdifferentiableAt (by simp))
        (hCl.contMDiff.mdifferentiableAt (by simp)), hg.mfderiv]
      rfl
    have hpos' : 0 < δ * (2 / Real.pi * (1 / (1 + s ^ 2))) := by
      have : 0 < δ := (abs_nonneg _).trans_lt (hδ t ht)
      positivity
    rw [h2] at hneg
    exact neg_of_mul_neg_right hneg hpos'.le
  obtain ⟨h4, hA⟩ := W.orientation.isOrientationPreserving_comap C
    (hCl.contMDiff.of_le (by simp)) hbij (x', s)
  rw [← ho] at hA
  have key := (hA _).1 (isPositiveFrame_prod_real (o := o.orient x') hpos q hr)
  have h44 : finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) = 4 := by simp
  refine ⟨C (x', s), h44, fun i => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact hw
    | cast j => simp only [Fin.snoc_castSucc]; exact congrArg (fun z => P (z, t)) (hx j)
  refine (iff_of_eq (congrArg _ (funext fun i => ?_))).2 key
  obtain ⟨σ, hσ⟩ := (prodFrameEquiv (EuclideanSpace ℝ (Fin 3)) ℝ).surjective (Fin.cast h4 i)
  rw [frameMap, comp_apply, ← hσ, Equiv.symm_apply_apply]
  rcases σ with a | c
  · have hi : Fin.cast h44 i = Fin.castSucc (Fin.cast h3 a) := by
      apply Fin.ext
      have := congrArg Fin.val hσ
      simp [prodFrameEquiv] at this ⊢
      omega
    rw [hi, Fin.snoc_castSucc, Sum.elim_inl]
    show differential (𝓡 3) (collarModel 3) (fun x : N.carrier => P (x, t)) (e (Fin.cast h3 a)).proj
      (e (Fin.cast h3 a)).2 = _
    rw [hx' (Fin.cast h3 a)]
    exact hd _ _
  · have hi : Fin.cast h44 i = Fin.last 3 := by
      apply Fin.ext
      have := congrArg Fin.val hσ
      have hb := c.isLt
      simp [prodFrameEquiv] at this hb ⊢
      omega
    rw [hi, Fin.snoc_last, Sum.elim_inr]
    exact hqr.symm

/-- A regular interior value has a level. -/
theorem exists_isRegularLevel (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    (hint : ∀ x, f x = c → (collarModel 3).IsInteriorPoint x)
    (hreg : ∀ x, f x = c → ¬ IsCriticalPoint (collarModel 3) f x) :
    ∃ (N : ClosedOrientedManifold 3) (ι : N.carrier → W.carrier), W.IsRegularLevel f c ι := by
  obtain ⟨N, P, lo, hi, hlo, hhi, hP⟩ := W.exists_isLevelProduct hf le_rfl
    (fun x hx => hint x (le_antisymm hx.2 hx.1)) fun x hx => hreg x (le_antisymm hx.2 hx.1)
  exact ⟨N, _, hP.isRegularLevel c ⟨hlo, hhi⟩⟩

variable {W} {N N' : ClosedOrientedManifold 3}

/-- A level followed by an orientation preserving diffeomorphism is a level. -/
theorem IsRegularLevel.comp_diffeomorph {c : ℝ} {ι : N.carrier → W.carrier}
    (hl : W.IsRegularLevel f c ι) (h : N'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier)
    (ho : IsOrientationPreserving N'.orientation N.orientation h) :
    W.IsRegularLevel f c (ι ∘ h) := by
  have hcomp : tangentMap (𝓡 3) (collarModel 3) (ι ∘ h) =
      tangentMap (𝓡 3) (collarModel 3) ι ∘ tangentMap (𝓡 3) (𝓡 3) h :=
    tangentMap_comp (hl.contMDiff.mdifferentiable (by simp)) (h.mdifferentiable (by simp))
  refine ⟨hl.isInteriorPoint, hl.regular, hl.contMDiff.comp h.contMDiff,
    hl.isEmbedding.comp h.toHomeomorph.isEmbedding, ?_, fun x u v e => ?_, ?_⟩
  · have hs : Surjective (⇑h) := h.surjective
    rw [hs.range_comp, hl.range_eq]
  · have hd : ∀ u, differential (𝓡 3) (collarModel 3) (ι ∘ h) x u =
        differential (𝓡 3) (collarModel 3) ι (h x) (differential (𝓡 3) (𝓡 3) h x u) := fun u => by
      show mfderiv _ _ _ _ _ = _
      rw [mfderiv_comp x (hl.contMDiff.mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiableAt (by simp))]
      rfl
    rw [hd, hd] at e
    exact (bijective_differential (h.isLocalDiffeomorph x) (by simp)).1
      (hl.differential_injective _ e)
  intro x e w hx he hw hneg
  have := hl.oriented (h x) (fun i => tangentMap (𝓡 3) (𝓡 3) h (e i)) w
    (fun i => congrArg h (hx i)) (ho.isPositiveTangentFrame he) hw hneg
  rwa [hcomp]

namespace IsLevelProduct

variable {lo hi : ℝ} {P : N.carrier × ℝ → W.carrier} (hP : W.IsLevelProduct f lo hi P)
include hP

/-- A product followed by an orientation preserving diffeomorphism of the factor is one. -/
theorem comp_diffeomorph (h : N'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier)
    (ho : IsOrientationPreserving N'.orientation N.orientation h) :
    W.IsLevelProduct f lo hi fun q : N'.carrier × ℝ => P (h q.1, q.2) := by
  refine ⟨fun x t ht => ?_, ?_, ?_, fun x t ht => hP.height _ t ht, fun t ht =>
    (hP.isRegularLevel t ht).comp_diffeomorph h ho⟩
  · exact ((h.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).isLocalDiffeomorph (x, t)).comp
      (K := collarModel 3) (P := W.carrier) (g := P) (hP.isLocalDiffeomorphAt (h x) t ht)
  · rintro ⟨x, s⟩ ⟨-, hs⟩ ⟨y, t⟩ ⟨-, ht⟩ e
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hP.injOn (x₁ := (h x, s)) ⟨mem_univ _, hs⟩ (x₂ := (h y, t))
      ⟨mem_univ _, ht⟩ e)
    exact Prod.ext (h.injective h1) h2
  · have hs : Surjective (⇑h) := h.surjective
    rw [← hP.image_eq]
    show (P ∘ Prod.map h id) '' _ = _
    rw [image_comp, prodMap_image_prod, image_univ, hs.range_eq, image_id]

/-- Every copy of a level in the interval is the slice, up to an orientation preserving
diffeomorphism. -/
theorem exists_diffeomorph (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f) {t : ℝ}
    (ht : t ∈ Ioo lo hi) {ι : N'.carrier → W.carrier} (hl : W.IsRegularLevel f t ι) :
    ∃ h : N'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier,
      IsOrientationPreserving N'.orientation N.orientation h ∧ ∀ x, P (h x, t) = ι x := by
  set κ : N.carrier → W.carrier := fun y => P (y, t)
  have hκ : W.IsRegularLevel f t κ := hP.isRegularLevel t ht
  choose g hg using fun x => (hκ.range_eq ▸ (hl.range_eq ▸ mem_range_self x : ι x ∈ f ⁻¹' {t}) :
    ι x ∈ range κ)
  have hcomp : κ ∘ g = ι := funext hg
  have hc : Continuous g := hκ.isEmbedding.isInducing.continuous_iff.2
    (hcomp ▸ hl.contMDiff.continuous)
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ g := fun x => by
    have h1 : ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ (fun y => (g y, t)) x :=
      IsLocalDiffeomorphAt.contMDiffAt_of_comp_o (g := fun y => (g y, t))
        (hP.isLocalDiffeomorphAt (g x) t ht) (hc.prodMk continuous_const).continuousAt
          (hcomp.symm ▸ hl.contMDiff x :
          ContMDiffAt (𝓡 3) (collarModel 3) ∞ (κ ∘ g) x)
    exact contMDiffAt_fst.comp x h1
  have hbij : Bijective g := by
    refine ⟨fun x y e => hl.isEmbedding.injective (by rw [← hg x, ← hg y, e]), fun y => ?_⟩
    obtain ⟨x, hx⟩ : κ y ∈ range ι := hl.range_eq ▸ (hP.height y t ht : f (κ y) = t)
    exact ⟨x, hκ.isEmbedding.injective ((hg x).trans hx)⟩
  have hd : ∀ x u, differential (𝓡 3) (collarModel 3) ι x u =
      differential (𝓡 3) (collarModel 3) κ (g x) (differential (𝓡 3) (𝓡 3) g x u) := fun x u => by
    rw [← hcomp]
    show mfderiv _ _ _ _ _ = _
    rw [mfderiv_comp x (hκ.contMDiff.mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp))]
    rfl
  have hdb : ∀ x, Bijective (differential (𝓡 3) (𝓡 3) g x) := fun x => by
    have hi : Injective (differential (𝓡 3) (𝓡 3) g x) := fun u v e =>
      hl.differential_injective x (by rw [hd, hd, e])
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g := fun x => by
    have : Nonempty N'.carrier := ⟨x⟩
    exact isLocalDiffeomorphAt_of_injOn isOpen_univ hsm.contMDiffOn hbij.1.injOn
      (fun y _ => hdb y) (mem_univ x)
  refine ⟨Manifold.diffeomorphOfBijectiveLocal g hloc hbij, fun x => ?_, hg⟩
  -- otherwise two completed frames which differ in the sign of one vector are both positive
  rcases preservesOrientation_or_neg (A := (differential (𝓡 3) (𝓡 3) g x).toLinearMap) (hdb x)
    (N'.orientation.orient x) (N.orientation.orient (g x)) with h | ⟨hd', hA⟩
  · exact h
  exfalso
  obtain ⟨v, hv⟩ := exists_isPositiveFrame (N'.orientation.orient x)
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  set v' := frameMap (differential (𝓡 3) (𝓡 3) g x).toLinearMap hd' v
  set j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) := Fin.cast h3.symm 0
  have hv'' := (isPositiveFrame_update_neg_iff (j := j)).2 ((hA v).1 hv)
  let e : Fin 3 → TangentBundle (𝓡 3) N'.carrier := fun i => ⟨x, v (Fin.cast h3.symm i)⟩
  let e' : Fin 3 → TangentBundle (𝓡 3) N.carrier := fun i =>
    ⟨g x, update v' j (-v' j) (Fin.cast h3.symm i)⟩
  have he : IsPositiveTangentFrame N'.orientation e := ⟨x, h3, fun _ => rfl, hv⟩
  have he' : IsPositiveTangentFrame N.orientation e' := ⟨g x, h3, fun _ => rfl, hv''⟩
  obtain ⟨w, hw⟩ : ∃ w, differential (collarModel 3) 𝓘(ℝ, ℝ) f (ι x) w < 0 := by
    by_contra hall
    simp only [not_exists, not_lt] at hall
    refine hl.regular _ (hl.range_eq ▸ mem_range_self x : ι x ∈ f ⁻¹' {t})
      ⟨hf.mdifferentiableAt (by simp), ContinuousLinearMap.ext
        fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) => ?_⟩
    let L : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      differential (collarModel 3) 𝓘(ℝ, ℝ) f (ι x)
    have h1 : (0 : ℝ) ≤ L (-w) := hall _
    rw [map_neg] at h1
    exact (le_antisymm (neg_nonneg.1 h1) (hall w) : L w = 0)
  obtain ⟨y, h4, hy, hp⟩ := hl.oriented x e ⟨ι x, w⟩ (fun _ => rfl) he rfl hw
  obtain ⟨y', h4', hy', hp'⟩ := hκ.oriented (g x) e' ⟨ι x, w⟩ (fun _ => rfl) he' (hg x).symm hw
  obtain rfl : ι x = y := (congrArg TotalSpace.proj (Fin.snoc_last ..)).symm.trans (hy (Fin.last 3))
  obtain rfl : ι x = y' :=
    (congrArg TotalSpace.proj (Fin.snoc_last ..)).symm.trans (hy' (Fin.last 3))
  set V : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1))) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) := fun i =>
    (Fin.snoc (α := fun _ : Fin 4 => TangentBundle (collarModel 3) W.carrier)
      (fun i => tangentMap (𝓡 3) (collarModel 3) ι (e i)) ⟨ι x, w⟩ (Fin.cast h4 i)).2
  set k := Fin.cast h4.symm (Fin.castSucc (0 : Fin 3))
  refine hp.not_neg ((isPositiveFrame_update_neg_iff (v := V) (j := k)).1 ?_)
  refine (iff_of_eq (congrArg _ (funext fun i => ?_))).2 hp'
  obtain ⟨i, rfl⟩ : ∃ a, Fin.cast h4.symm a = i := ⟨Fin.cast h4 i, Fin.ext rfl⟩
  simp only [V, k, Fin.cast_cast, Fin.cast_eq_self]
  have hdd : ∀ a : Fin 3, ((tangentMap (𝓡 3) (collarModel 3) ι (e a)).2 :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) =
        differential (𝓡 3) (collarModel 3) κ (g x) (v' (Fin.cast h3.symm a)) := fun a => hd x _
  induction i using Fin.lastCases with
  | last =>
    refine (update_of_ne (fun h => ?_) _ _).trans ?_
    · have := congrArg Fin.val h
      simp at this
    · simp only [Fin.cast_cast, Fin.cast_eq_self]
      erw [Fin.snoc_last]
  | cast a =>
    by_cases ha : a = 0
    · subst ha
      refine (update_self _ _ _).trans ?_
      erw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      show -_ = differential (𝓡 3) (collarModel 3) κ (g x) (update v' j (-v' j) j)
      rw [update_self, hdd]
      exact (map_neg (differential (𝓡 3) (collarModel 3) κ (g x)) _).symm
    · refine (update_of_ne (fun h => ha (Fin.ext ?_)) _ _).trans ?_
      · have := congrArg Fin.val h
        simpa using this
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      erw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      show _ = differential (𝓡 3) (collarModel 3) κ (g x)
        (update v' j (-v' j) (Fin.cast h3.symm a))
      rw [update_of_ne (fun h => ha (Fin.ext (by simpa [j] using congrArg Fin.val h))), hdd]

/-- The slices over the interval have the same restricted spin structure. -/
theorem restrictsTo_iff (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    {τ : ManifoldSpinStructure W.orientation 4} {s : ManifoldSpinStructure N.orientation 3}
    {t t' : ℝ} (ht : t ∈ Ioo lo hi) (ht' : t' ∈ Ioo lo hi) :
    W.RestrictsTo τ f (fun x => P (x, t)) s ↔ W.RestrictsTo τ f (fun x => P (x, t')) s := by
  let c : unitInterval → ℝ := fun u => (1 - (u : ℝ)) * t + (u : ℝ) * t'
  have hc : ∀ u, c u ∈ Ioo lo hi := fun u =>
    (convex_Ioo lo hi) ht ht' (sub_nonneg.2 u.2.2) u.2.1 (by ring)
  set U : Set (N.carrier × ℝ) := univ ×ˢ Ioo lo hi
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hsm : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) ∞ P U := fun p hp =>
    (hP.isLocalDiffeomorphAt p.1 p.2 hp.2).contMDiffAt.contMDiffWithinAt
  have htan : ContinuousOn (tangentMap ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) P)
      (TotalSpace.proj ⁻¹' U) :=
    (hsm.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).congr fun v hv =>
      (tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn v.proj hv)
        ((hsm.contMDiffAt (hU.mem_nhds hv)).mdifferentiableAt (by simp))).symm
  have hline : Continuous fun u : ℝ => (⟨u, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hcts : Continuous fun q : unitInterval × TangentBundle (𝓡 3) N.carrier =>
      tangentMap (𝓡 3) (collarModel 3) (fun x => P (x, c q.1)) q.2 := by
    have hp : Continuous fun q : unitInterval × TangentBundle (𝓡 3) N.carrier =>
        (equivTangentBundleProd (𝓡 3) N.carrier 𝓘(ℝ, ℝ) ℝ).symm (q.2, ⟨c q.1, (0 : ℝ)⟩) :=
      (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
        (continuous_snd.prodMk (hline.comp (by fun_prop : Continuous fun q :
          unitInterval × TangentBundle (𝓡 3) N.carrier => c q.1)))
    refine (htan.comp_continuous hp fun q => ⟨mem_univ _, hc q.1⟩).congr fun q => ?_
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv _ _ P (q.2.proj, c q.1)
        ((show EuclideanSpace ℝ (Fin 3) from q.2.2), (0 : ℝ)) =
      mfderiv (𝓡 3) (collarModel 3) (P ∘ fun x => (x, c q.1)) q.2.proj q.2.2
    erw [mfderiv_comp q.2.proj
      ((hP.isLocalDiffeomorphAt _ _ (hc q.1)).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const), mfderiv_prod_left]
    rfl
  have := restrictsTo_iff_of_levels (s := s) (τ := τ) hf hcts fun u => hP.isRegularLevel _ (hc u)
  simpa [c] using this

end IsLevelProduct

/-- A level over an interval of regular values is a slice of a product. -/
theorem IsRegularLevel.exists_isLevelProduct (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    {ι : N.carrier → W.carrier} (hl : W.IsRegularLevel f c ι) {a b : ℝ} (hc : c ∈ Icc a b)
    (hint : ∀ x, f x ∈ Icc a b → (collarModel 3).IsInteriorPoint x)
    (hreg : ∀ x, f x ∈ Icc a b → ¬ IsCriticalPoint (collarModel 3) f x) :
    ∃ (P : N.carrier × ℝ → W.carrier) (lo hi : ℝ),
      lo < a ∧ b < hi ∧ W.IsLevelProduct f lo hi P ∧ ∀ x, P (x, c) = ι x := by
  obtain ⟨N₀, P, lo, hi, hlo, hhi, hP⟩ := W.exists_isLevelProduct hf (hc.1.trans hc.2) hint hreg
  obtain ⟨h, ho, he⟩ := hP.exists_diffeomorph hf ⟨hlo.trans_le hc.1, hc.2.trans_lt hhi⟩ hl
  exact ⟨_, lo, hi, hlo, hhi, hP.comp_diffeomorph h ho, he⟩

/-- Two copies of a level differ by an orientation preserving diffeomorphism. -/
theorem IsRegularLevel.exists_diffeomorph (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    {ι : N.carrier → W.carrier} {ι' : N'.carrier → W.carrier} (hl : W.IsRegularLevel f c ι)
    (hl' : W.IsRegularLevel f c ι') :
    ∃ h : N'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier,
      IsOrientationPreserving N'.orientation N.orientation h ∧ ι ∘ h = ι' := by
  obtain ⟨P, lo, hi, hlo, hhi, hP, he⟩ := hl.exists_isLevelProduct hf (a := c) (b := c)
    ⟨le_rfl, le_rfl⟩ (fun x hx => hl.isInteriorPoint x (le_antisymm hx.2 hx.1))
    fun x hx => hl.regular x (le_antisymm hx.2 hx.1)
  obtain ⟨h, ho, he'⟩ := hP.exists_diffeomorph hf ⟨hlo, hhi⟩ hl'
  exact ⟨h, ho, funext fun x => (he _).symm.trans (he' x)⟩

end Bordism

end Canon

end
