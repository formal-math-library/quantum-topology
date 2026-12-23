import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.ExtendedTube
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTori

/-!
# Two kinds of parameters on a filling

Away from the unfilled boundary tori a filling of a truncated hyperbolic manifold is covered by
hyperbolic space outside the filled closed horoballs and by the universal covers of the continued
solid tori.

## Main results

* `Canon.IsFilledModel.isLocalHomeomorphOn_quotient`
* `Canon.IsFilledModel.isLocalHomeomorphOn_liftedTube`
* `Canon.IsFilledModel.one_lt_norm_of_quotient_eq_tube`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace Canon

open SolidTorus
open Manifold.CollaredDisc (direction)

variable {ι M N : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The quotient with the closed horoballs of the cusps in `F` removed. -/
def lowerRegion (F : Set ι) (h : ι → ℝ)
    (E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :
    Set (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
  (⋃ i ∈ F, E i '' {p | h i ≤ p.2})ᶜ

/-- The continued solid torus `i` on its cover `ℝ × ℂ`. -/
def liftedTube (h : ι → ℝ)
    (E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3) {F : Set ι}
    (tori : F → SolidTorus → N) (A : F → Torus ≃ₜ Torus)
    (k : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N) (R : ℝ) (i : F) (x : ℝ × ℂ) : N :=
  extendedTube h E tori A k R i (Circle.exp (2 * Real.pi * x.1), x.2)

/-- The cover `ℝ × ℂ → S¹ × ℂ` is a local homeomorphism. -/
theorem isLocalHomeomorph_tubeLift :
    IsLocalHomeomorph fun x : ℝ × ℂ => ((Circle.exp (2 * Real.pi * x.1), x.2) : Circle × ℂ) := by
  have hexp : IsLocalHomeomorph fun s : ℝ => Circle.exp (2 * Real.pi * s) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.comp
      (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isLocalHomeomorph
  intro x
  obtain ⟨e₁, he₁, hee⟩ := hexp x.1
  refine ⟨e₁.prod (OpenPartialHomeomorph.refl ℂ), ⟨he₁, trivial⟩, ?_⟩
  funext y
  exact Prod.ext (congrFun hee y.1) rfl

namespace IsFilledModel

variable {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
  {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M} {η : ι → ℝ}
  {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {F : Set ι}
  {s : F → Slope} {jN : M → N} {tori : F → SolidTorus → N} {A : F → Torus ≃ₜ Torus}
  {k : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N}

/-- The lower region is open. -/
theorem isOpen_lowerRegion (hm : IsFilledModel g h a b j e η E F s jN tori A k) :
    IsOpen (lowerRegion F h E) :=
  ((Set.toFinite F).isClosed_biUnion fun i _ =>
    hm.ends.isClosed_image i (h i) (hm.ends.eta_lt i)).isOpen_compl

omit [Finite ι] [TopologicalSpace N] in
/-- The lower region lies in the filled domain. -/
theorem lowerRegion_subset : lowerRegion F h E ⊆ filledDomain F h E :=
  compl_subset_compl.2 (iUnion₂_mono fun i _ => image_mono fun p (hp : h i < p.2) => hp.le)

/-- The lower region is the filled domain without the filled boundary tori. -/
theorem mem_lowerRegion_iff (hm : IsFilledModel g h a b j e η E F s jN tori A k)
    {q : MulAction.orbitRel.Quotient Γ UpperHalfSpace3} (hq : q ∈ filledDomain F h E) :
    q ∈ lowerRegion F h E ↔ ∀ i ∈ F, ∀ z, q ≠ E i (z, h i) := by
  simp only [lowerRegion, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
  refine ⟨fun H i hi z hz => H i hi (hz ▸ mem_image_of_mem _ (show h i ≤ h i from le_rfl)),
    fun H i hi ⟨⟨z, t⟩, ht, hzt⟩ => H i hi z ?_⟩
  have ht' : η i < t := (hm.ends.eta_lt i).trans_le ht
  subst hzt
  exact congrArg (fun u => E i (z, u))
    (le_antisymm ((hm.ends.mem_filledDomain_iff (p := (z, t)) ht').1 hq hi) ht)

/-- The lower region has open image, the complement of the solid tori and the unfilled tori. -/
theorem isOpen_image_lowerRegion (hm : IsFilledModel g h a b j e η E F s jN tori A k) :
    IsOpen (k '' lowerRegion F h E) := by
  have := hm.t2Space
  set T := jN '' ⋃ l ∈ Fᶜ, range (e l) with hT
  suffices heq : k '' lowerRegion F h E = (T ∪ ⋃ l, range (tori l))ᶜ by
    rw [heq]
    refine (IsClosed.union ?_ (isClosed_iUnion_of_finite fun l =>
      (hm.filling.isClosedEmbedding_solidTorus l).isClosed_range)).isOpen_compl
    rw [hT, image_iUnion₂]
    refine (Set.toFinite Fᶜ).isClosed_biUnion fun l _ => ?_
    rw [← range_comp]
    exact (isCompact_range (hm.filling.isClosedEmbedding.continuous.comp
      (hm.continuous_torus l))).isClosed
  ext n
  simp only [mem_compl_iff, mem_union, mem_iUnion, mem_range, not_or, not_exists]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hqD := lowerRegion_subset hq
    refine ⟨(hm.image_eq.subset (mem_image_of_mem k hqD)).2, fun l p hp => ?_⟩
    obtain ⟨t, -, rfl⟩ := hm.eq_boundaryMap_of_tori_eq hqD hp
    exact (hm.mem_lowerRegion_iff hqD).1 hq l l.2 _ rfl
  · rintro ⟨hnT, hn⟩
    have hnj : n ∈ range jN :=
      ((hm.filling.union_eq_univ ▸ mem_univ n : n ∈ range jN ∪ ⋃ l, range (tori l))).resolve_right
        fun h' => by obtain ⟨l, p, hp⟩ := mem_iUnion.1 h'; exact hn l p hp
    obtain ⟨q, hqD, rfl⟩ := hm.image_eq.symm.subset ⟨hnj, hnT⟩
    refine ⟨q, (hm.mem_lowerRegion_iff hqD).2 fun i hi z hz => hn ⟨i, hi⟩
      (boundaryMap ((A ⟨i, hi⟩).symm z)) ?_, rfl⟩
    rw [hm.tori_eq ⟨i, hi⟩, (A ⟨i, hi⟩).apply_symm_apply, hz]

/-- Hyperbolic space outside the filled closed horoballs parametrises the filling locally
homeomorphically. -/
theorem isLocalHomeomorphOn_quotient (hm : IsFilledModel g h a b j e η E F s jN tori A k)
    (hΓ : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3)) :
    IsLocalHomeomorphOn (k ∘ Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3))
      (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) ⁻¹' lowerRegion F h E) := by
  have hL : IsLocalHomeomorph (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)) := by
    have := hΓ.properlyDiscontinuous
    have : IsCancelSMul Γ UpperHalfSpace3 :=
      isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
    exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Γ) (E := UpperHalfSpace3)).isCoveringMap.isLocalHomeomorph
  have hk : IsOpenEmbedding ((lowerRegion F h E).domRestrict k) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.1 (hm.continuousOn.mono lowerRegion_subset))
      (fun x y hxy => Subtype.ext
        (hm.injOn (lowerRegion_subset x.2) (lowerRegion_subset y.2) hxy)) fun O hO => ?_
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hO
    obtain ⟨V, hV, hkV⟩ := hm.image_inter U hU
    have key : (lowerRegion F h E).domRestrict k '' (Subtype.val ⁻¹' U) =
        k '' lowerRegion F h E ∩ V := by
      rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨q, ⟨hq, hqU⟩, rfl⟩
        exact ⟨mem_image_of_mem k hq,
          (hkV.subset (mem_image_of_mem k ⟨lowerRegion_subset hq, hqU⟩)).2⟩
      · rintro _ ⟨⟨q, hq, rfl⟩, hqV⟩
        obtain ⟨q', ⟨hq', hqU⟩, heq⟩ :=
          hkV.symm.subset ⟨mem_image_of_mem k (lowerRegion_subset hq), hqV⟩
        obtain rfl := hm.injOn hq' (lowerRegion_subset hq) heq
        exact ⟨q', ⟨hq, hqU⟩, rfl⟩
    rw [key]
    exact hm.isOpen_image_lowerRegion.inter hV
  have hkl : IsLocalHomeomorphOn k (lowerRegion F h E) := IsLocalHomeomorphOn.mk _ _ fun q hq => by
    have : Nonempty ↥(lowerRegion F h E) := ⟨⟨q, hq⟩⟩
    refine ⟨((hm.isOpen_lowerRegion.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph _).symm.trans
      (hk.toOpenPartialHomeomorph _) |>.restr (lowerRegion F h E), ?_, ?_⟩
    · rw [OpenPartialHomeomorph.restr_source' _ _ hm.isOpen_lowerRegion]
      exact ⟨⟨by simpa using hq, trivial⟩, hq⟩
    · intro x hx
      rw [OpenPartialHomeomorph.restr_source' _ _ hm.isOpen_lowerRegion] at hx
      show k x = k (Subtype.val (((hm.isOpen_lowerRegion.isOpenEmbedding_subtypeVal)
        |>.toOpenPartialHomeomorph _).symm x))
      congr 1
      exact (IsOpenEmbedding.toOpenPartialHomeomorph_right_inv Subtype.val hm.isOpen_lowerRegion.isOpenEmbedding_subtypeVal ⟨⟨x, hx.2⟩, rfl⟩).symm
  exact hkl.comp hL.isLocalHomeomorphOn fun p hp => hp

/-- The cover of a continued solid torus parametrises the filling locally homeomorphically. -/
theorem isLocalHomeomorphOn_liftedTube (hm : IsFilledModel g h a b j e η E F s jN tori A k)
    {R r : ℝ} (i : F) (hR : 0 < R) (hr1 : 1 < r) (hr : η i < h i * Real.exp (R * (1 - r))) :
    IsLocalHomeomorphOn (liftedTube h E tori A k R i) {x : ℝ × ℂ | ‖x.2‖ < r} := by
  set f := extendedTube h E tori A k R i
  have hso : IsOpen (univ ×ˢ ball (0 : ℂ) r : Set (Circle × ℂ)) := isOpen_univ.prod isOpen_ball
  have hO := hm.isOpenEmbedding_extendedTube i hR hr1 hr
  have hf : IsLocalHomeomorphOn f (univ ×ˢ ball (0 : ℂ) r) :=
    IsLocalHomeomorphOn.mk _ _ fun x hx => by
    have : Nonempty ↥(univ ×ˢ ball (0 : ℂ) r : Set (Circle × ℂ)) := ⟨⟨x, hx⟩⟩
    refine ⟨((hso.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph _).symm.trans
      (hO.toOpenPartialHomeomorph _) |>.restr (univ ×ˢ ball (0 : ℂ) r), ?_, ?_⟩
    · rw [OpenPartialHomeomorph.restr_source' _ _ hso]
      exact ⟨⟨by simpa using hx.2, trivial⟩, hx⟩
    · intro y hy
      rw [OpenPartialHomeomorph.restr_source' _ _ hso] at hy
      show f y = f (Subtype.val (((hso.isOpenEmbedding_subtypeVal)
        |>.toOpenPartialHomeomorph _).symm y))
      congr 1
      exact (IsOpenEmbedding.toOpenPartialHomeomorph_right_inv Subtype.val hso.isOpenEmbedding_subtypeVal ⟨⟨y, hy.2⟩, rfl⟩).symm
  exact hf.comp isLocalHomeomorph_tubeLift.isLocalHomeomorphOn
    fun x hx => ⟨trivial, mem_ball_zero_iff.2 hx⟩

omit [Finite ι] [TopologicalSpace N] in
/-- A continued solid torus outside its unit disc, read in the cusp. -/
theorem liftedTube_eq_quotient {R : ℝ} {i : F} {v W : ℂ}
    (hA : ∀ (σ t : ℝ) (x : UpperHalfSpace3), η i < x.height → x.base = σ * W + t * v →
      E i (A i (Circle.exp (2 * Real.pi * σ), Circle.exp (2 * Real.pi * t)), x.height) =
        Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (g i • x))
    {σ θ ρ : ℝ} (hρ : 1 < ρ) (hη : η i < h i * Real.exp (R * (1 - ρ))) (x : UpperHalfSpace3)
    (hb : x.base = σ * W + (θ / (2 * Real.pi) : ℝ) * v)
    (ht : x.height = h i * Real.exp (R * (1 - ρ))) :
    liftedTube h E tori A k R i (σ, (ρ : ℂ) * Circle.exp θ) =
      k (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (g i • x)) := by
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hn : ‖(ρ : ℂ) * (Circle.exp θ : ℂ)‖ = ρ := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
  have hdir : direction ((ρ : ℂ) * Circle.exp θ) = Circle.exp θ := by
    have h' := norm_smul_direction ((ρ : ℂ) * Circle.exp θ)
    rw [hn, Complex.real_smul] at h'
    exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ0.ne') h')
  simp only [liftedTube, extendedTube, hn, dif_neg (not_le.2 hρ), hdir]
  rw [← hA σ (θ / (2 * Real.pi)) x (ht ▸ hη) hb, ← ht,
    show 2 * Real.pi * (θ / (2 * Real.pi)) = θ by field_simp]

/-- Two parameters of one point in continued solid tori differ by whole turns along one core. -/
theorem eq_of_liftedTube_eq (hm : IsFilledModel g h a b j e η E F s jN tori A k) {R r : F → ℝ}
    (hR : ∀ i, 0 < R i) (hr : ∀ i : F, η i < h i * Real.exp (R i * (1 - r i)))
    {i l : F} {x y : ℝ × ℂ} (hx : ‖x.2‖ ≤ r i) (hy : ‖y.2‖ ≤ r l)
    (hxy : liftedTube h E tori A k (R i) i x = liftedTube h E tori A k (R l) l y) :
    i = l ∧ x.2 = y.2 ∧ ∃ n : ℤ, y.1 = x.1 + n := by
  obtain ⟨rfl, hp⟩ := hm.eq_of_extendedTube_eq hR hr hx hy hxy
  obtain ⟨h1, h2⟩ := Prod.mk.inj hp
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1.symm
  exact ⟨rfl, h2, n, by nlinarith [Real.pi_pos]⟩

/-- A point of the lower region in a continued solid torus is at radius above one. -/
theorem one_lt_norm_of_quotient_eq_tube (hm : IsFilledModel g h a b j e η E F s jN tori A k)
    {R : ℝ} {i : F} {q : MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
    (hq : q ∈ lowerRegion F h E) {x : ℝ × ℂ} (heq : k q = liftedTube h E tori A k R i x) :
    1 < ‖x.2‖ := by
  by_contra hle
  rw [not_lt] at hle
  simp only [liftedTube, extendedTube, dif_pos hle] at heq
  obtain ⟨t, -, rfl⟩ := hm.eq_boundaryMap_of_tori_eq (lowerRegion_subset hq) heq.symm
  exact (hm.mem_lowerRegion_iff (lowerRegion_subset hq)).1 hq i i.2 _ rfl

/-- Off the unfilled boundary tori every point is a point of the lower region or lies in a
solid torus. -/
theorem exists_parameter (hm : IsFilledModel g h a b j e η E F s jN tori A k) {R : F → ℝ} {n : N}
    (hn : n ∉ jN '' ⋃ l ∈ Fᶜ, range (e l)) :
    (∃ p, Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) p ∈ lowerRegion F h E ∧
      k (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) p) = n) ∨
      ∃ (i : F) (x : ℝ × ℂ), ‖x.2‖ ≤ 1 ∧ liftedTube h E tori A k (R i) i x = n := by
  by_cases hs : ∃ (i : F) (p : SolidTorus), tori i p = n
  · obtain ⟨i, ⟨σ, u⟩, rfl⟩ := hs
    obtain ⟨σ, rfl⟩ := Circle.exp_surjective σ
    have hu : ‖(u : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 u.2
    refine .inr ⟨i, (σ / (2 * Real.pi), u), hu, ?_⟩
    simp only [liftedTube, extendedTube, dif_pos hu]
    exact congrArg (tori i) (Prod.ext (congrArg Circle.exp (by field_simp)) rfl)
  · have hnj : n ∈ range jN := (hm.filling.union_eq_univ ▸ mem_univ n :
      n ∈ range jN ∪ ⋃ l, range (tori l)).resolve_right fun h' => hs (mem_iUnion.1 h')
    obtain ⟨q, hqD, rfl⟩ := hm.image_eq.symm.subset ⟨hnj, hn⟩
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective q
    refine .inl ⟨p, (hm.mem_lowerRegion_iff hqD).2 fun i hi z hz =>
      hs ⟨⟨i, hi⟩, boundaryMap ((A ⟨i, hi⟩).symm z), ?_⟩, rfl⟩
    rw [hm.tori_eq ⟨i, hi⟩, (A ⟨i, hi⟩).apply_symm_apply, hz]

end IsFilledModel

end Canon

end
