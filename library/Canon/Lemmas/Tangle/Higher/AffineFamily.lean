import Canon.Lemmas.Tangle.Higher.Moving

/-!
# Families of positive affine maps acting on framed tangles

Smooth functions `c > 0` and `a` on the extended simplex give the family of affine maps
`x ↦ c s • x + a s` of `ℝ^r`, and such a family moves a family of framed tangles member by member.
The little disks act on tangles in a disk by these moves followed by disjoint unions.

## Main definitions

* `HigherBord.Total.affinePullback c a`: the map `(x, t, s) ↦ ((c s)⁻¹ • (x - a s), t, s)`.
* `HigherBord.PBordSimplex.affineAlong`, `HigherTangle.TangSimplex.affineAlong`: the moved
  families.

## Main statements

* `RealGrassmannian.continuous_mapEquiv_family`: the image of a plane under an automorphism
  depends continuously on both.
-/

open scoped ContDiff

namespace RealGrassmannian

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The image of a plane under a linear automorphism is continuous in the pair of them. -/
theorem continuous_mapEquiv_family {X : Type*} [TopologicalSpace X] (B : X → E ≃L[ℝ] E)
    (hB : Continuous fun x => (B x : E →L[ℝ] E)) {P : X → RealGrassmannian d E}
    (hP : Continuous P) : Continuous fun x => mapEquiv (B x) (P x) := by
  have : CompactSpace (RealGrassmannian d E) :=
    isCompact_iff_compactSpace.mp (StarProjection.isCompact_setOf_finrank_range_eq d)
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have hgraph : (fun x => mapEquiv (B x) (P x)) ⁻¹' C = Prod.fst ''
      ({q : X × RealGrassmannian d E |
        q.2.1 ∘L ((B q.1 : E →L[ℝ] E) ∘L (P q.1).1) = (B q.1 : E →L[ℝ] E) ∘L (P q.1).1} ∩
          Prod.snd ⁻¹' C) := by
    ext x
    constructor
    · exact fun hx => ⟨(x, _), ⟨(eq_mapEquiv_iff _ _ _).1 rfl, hx⟩, rfl⟩
    · rintro ⟨⟨y, Q⟩, ⟨hQ, hC'⟩, rfl⟩
      exact ((eq_mapEquiv_iff (B y) (P y) Q).2 hQ) ▸ hC'
  rw [hgraph]
  have h1 : Continuous fun q : X × RealGrassmannian d E =>
      (B q.1 : E →L[ℝ] E) ∘L (P q.1).1 :=
    (hB.comp continuous_fst).clm_comp (continuous_subtype_val.comp (hP.comp continuous_fst))
  exact isClosedMap_fst_of_compactSpace _
    ((isClosed_eq ((continuous_subtype_val.comp continuous_snd).clm_comp h1) h1).inter
      (hC.preimage continuous_snd))

end RealGrassmannian

namespace HigherBord

section SmoothExtension

variable {l : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth function on the extended simplex has a smooth extension to the ambient space that
takes no other values. -/
theorem ExtSimplex.IsSmooth.exists_extension_mem_range {g : ExtSimplex l → F}
    (hg : ExtSimplex.IsSmooth g) :
    ∃ G : (Fin (l + 1) → ℝ) → F, ContDiff ℝ ∞ G ∧ (∀ s : ExtSimplex l, G s.1 = g s) ∧
      ∀ x, ∃ s : ExtSimplex l, G x = g s := by
  obtain ⟨G, hG, hGg⟩ := hg
  have hmem : ∀ x : Fin (l + 1) → ℝ,
      ∑ i, (x i + (1 - ∑ j, x j) / ((l : ℝ) + 1)) = 1 := fun x => by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  refine ⟨fun x => G fun i => x i + (1 - ∑ j, x j) / ((l : ℝ) + 1), hG.comp ?_, fun s => ?_,
    fun x => ⟨⟨_, hmem x⟩, hGg ⟨_, hmem x⟩⟩⟩
  · exact contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ i).add
      ((contDiff_const.sub (ContDiff.sum fun j _ => contDiff_apply ℝ ℝ j)).div_const _)
  · change G _ = _
    have h0 : (fun i => s.1 i + (1 - ∑ j, s.1 j) / ((l : ℝ) + 1)) = s.1 :=
      funext fun i => by rw [s.2, sub_self, zero_div, add_zero]
    rw [h0, hGg]

/-- A smooth function on the extended simplex is continuous. -/
theorem ExtSimplex.IsSmooth.continuous {g : ExtSimplex l → F} (hg : ExtSimplex.IsSmooth g) :
    Continuous g := by
  obtain ⟨G, hG, hGg⟩ := hg
  exact (hG.continuous.comp continuous_subtype_val).congr hGg

end SmoothExtension

section Affine

variable {r n d l m : ℕ} {k k' : Fin d → ℕ}

/-- The inverse of a family of affine maps on the total space: the point `(x, t, s)` goes to
`((c s)⁻¹ • (x - a s), t, s)`. -/
noncomputable def Total.affinePullback (c : ExtSimplex l → ℝ) (a : ExtSimplex l → Fin r → ℝ)
    (x : Total r d l) : Total r d l :=
  ((c x.2.2)⁻¹ • (x.1 - a x.2.2), x.2)

/-- The inverse of a family of affine maps on the total space is continuous. -/
theorem Total.continuous_affinePullback {c : ExtSimplex l → ℝ} {a : ExtSimplex l → Fin r → ℝ}
    (hc : ExtSimplex.IsSmooth c) (hpos : ∀ s, 0 < c s) (ha : ExtSimplex.IsSmooth a) :
    Continuous (Total.affinePullback c a : Total r d l → Total r d l) := by
  obtain ⟨C, hC, hCc⟩ := hc
  obtain ⟨A, hA, hAa⟩ := ha
  obtain rfl : (fun s => C s.1) = c := funext hCc
  obtain rfl : (fun s => A s.1) = a := funext hAa
  have hs : Continuous fun x : Total r d l => x.2.2.1 :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact (((hC.continuous.comp hs).inv₀ fun x => (hpos x.2.2).ne').smul
    (continuous_fst.sub (hA.continuous.comp hs))).prodMk continuous_snd

/-- The smooth map of the ambient space that extends the inverse of a family of affine maps. -/
def Ambient.affineShear (d : ℕ) (μ : (Fin (l + 1) → ℝ) → ℝ)
    (A : (Fin (l + 1) → ℝ) → Fin r → ℝ) (e : Ambient r d l) : Ambient r d l :=
  (μ e.2.2 • (e.1 - A e.2.2), e.2)

/-- The derivative of the affine shear lifts every vector without changing its box and simplex
components, where the factor is nonzero. -/
theorem Ambient.exists_fderiv_affineShear_eq {μ : (Fin (l + 1) → ℝ) → ℝ}
    {A : (Fin (l + 1) → ℝ) → Fin r → ℝ} (hμ : ContDiff ℝ ∞ μ) (hA : ContDiff ℝ ∞ A)
    (x e : Ambient r d l) (hx : μ x.2.2 ≠ 0) :
    ∃ e' : Ambient r d l, fderiv ℝ (Ambient.affineShear d μ A) x e' = e ∧ e'.2 = e.2 := by
  let π : Ambient r d l →L[ℝ] (Fin (l + 1) → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
  have hπ : HasFDerivAt (fun z : Ambient r d l => z.2.2) π x :=
    hasFDerivAt_snd.comp x hasFDerivAt_snd
  have hμx : HasFDerivAt (fun z : Ambient r d l => μ z.2.2) ((fderiv ℝ μ x.2.2).comp π) x :=
    (hμ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x hπ
  have hAx : HasFDerivAt (fun z : Ambient r d l => A z.2.2) ((fderiv ℝ A x.2.2).comp π) x :=
    (hA.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x hπ
  have h : HasFDerivAt (Ambient.affineShear d μ A)
      ((μ x.2.2 • (ContinuousLinearMap.fst ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)) -
          (fderiv ℝ A x.2.2).comp π) +
        ((fderiv ℝ μ x.2.2).comp π).smulRight (x.1 - A x.2.2)).prod
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))) x :=
    (hμx.smul (hasFDerivAt_fst.sub hAx)).prodMk hasFDerivAt_snd
  refine ⟨((μ x.2.2)⁻¹ • (e.1 - fderiv ℝ μ x.2.2 e.2.2 • (x.1 - A x.2.2)) +
    fderiv ℝ A x.2.2 e.2.2, e.2), ?_, rfl⟩
  rw [h.fderiv]
  simp [π, smul_smul, hx]

/-- The moved manifold, in the ambient space, is the preimage under the affine shear. -/
theorem Total.image_affinePullback {c : ExtSimplex l → ℝ} {a : ExtSimplex l → Fin r → ℝ}
    {μ : (Fin (l + 1) → ℝ) → ℝ} {A : (Fin (l + 1) → ℝ) → Fin r → ℝ}
    (hμ : ∀ s : ExtSimplex l, μ s.1 = (c s)⁻¹) (hA : ∀ s : ExtSimplex l, A s.1 = a s)
    (hne : ∀ s, c s ≠ 0) (M : Set (Total r d l)) :
    Total.toAmbient '' (Total.affinePullback c a ⁻¹' M) =
      Ambient.affineShear d μ A ⁻¹' (Total.toAmbient '' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, hx, ?_⟩
    simp [Total.toAmbient, Total.affinePullback, Ambient.affineShear, hμ, hA]
  · rintro ⟨y, hy, hye⟩
    have h1 : y.1 = μ e.2.2 • (e.1 - A e.2.2) := congrArg Prod.fst hye
    have h2 : y.2.1 = e.2.1 := congrArg (fun z : Ambient r d l => z.2.1) hye
    have h3 : y.2.2.1 = e.2.2 := congrArg (fun z : Ambient r d l => z.2.2) hye
    refine ⟨(c y.2.2 • y.1 + a y.2.2, y.2), ?_, ?_⟩
    · change ((c y.2.2)⁻¹ • (c y.2.2 • y.1 + a y.2.2 - a y.2.2), y.2) ∈ M
      rwa [add_sub_cancel_right, inv_smul_smul₀ (hne _)]
    · refine Prod.ext ?_ (Prod.ext h2 h3)
      change c y.2.2 • y.1 + a y.2.2 = e.1
      rw [h1, ← h3, hμ, hA, smul_inv_smul₀ (hne _), sub_add_cancel]

/-- A family moved by affine maps submerses wherever the given family does, for every projection
that depends only on the box and simplex coordinates. -/
theorem IsSubmersiveOnAt.affinePullback {c : ExtSimplex l → ℝ} {a : ExtSimplex l → Fin r → ℝ}
    (hc : ExtSimplex.IsSmooth c) (hpos : ∀ s, 0 < c s) (ha : ExtSimplex.IsSmooth a) {G : Type*}
    [AddCommGroup G] [Module ℝ G] {p : Ambient r d l →ₗ[ℝ] G}
    (hp : ∀ e e' : Ambient r d l, e'.2 = e.2 → p e' = p e) {T : Submodule ℝ G} {q : ℕ}
    {M : Set (Total r d l)} {x : Total r d l}
    (h : IsSubmersiveOnAt q (Total.toAmbient '' M) p T (Total.affinePullback c a x).toAmbient) :
    IsSubmersiveOnAt q (Total.toAmbient '' (Total.affinePullback c a ⁻¹' M)) p T x.toAmbient := by
  obtain ⟨C, hC, hCc, hCr⟩ := hc.exists_extension_mem_range
  obtain ⟨A, hA, hAa⟩ := ha
  have hC0 : ∀ y, C y ≠ 0 := fun y => by
    obtain ⟨s, hs⟩ := hCr y
    exact hs ▸ (hpos s).ne'
  have hsh : ContDiff ℝ ∞ (Ambient.affineShear d (fun y => (C y)⁻¹) A) :=
    (((hC.inv hC0).comp (contDiff_snd.comp contDiff_snd)).smul
      (contDiff_fst.sub (hA.comp (contDiff_snd.comp contDiff_snd)))).prodMk contDiff_snd
  rw [Total.image_affinePullback (μ := fun y => (C y)⁻¹) (fun s => by rw [hCc]) hAa
    fun s => (hpos s).ne']
  refine IsSubmersiveOnAt.preimage_of_lift hsh (fun e => ?_)
    (fun e => hp _ _ (congrArg (fun L => L e)
      ((hsh.differentiable (by simp) _).hasFDerivAt.snd.unique hasFDerivAt_snd) :)) ?_
  · obtain ⟨e', he', h2⟩ := Ambient.exists_fderiv_affineShear_eq (d := d) (hC.inv hC0) hA
      x.toAmbient e (inv_ne_zero (hC0 _))
    exact ⟨e', he', hp e e' h2⟩
  · convert h using 1
    simp [Total.toAmbient, Total.affinePullback, Ambient.affineShear, hCc, hAa]

/-- The image in `ℝ^r` of a moved family stays bounded. -/
theorem PBordSimplex.isBounded_affinePullback (c : ExtSimplex l → ℝ)
    (a : ExtSimplex l → Fin r → ℝ) (hpos : ∀ s, 0 < c s) (hb : ∃ C, ∀ s, c s ≤ C ∧ ‖a s‖ ≤ C)
    (σ : PBordSimplex r n d k l) :
    Bornology.IsBounded (Prod.fst '' (Total.affinePullback c a ⁻¹' σ.M)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
  obtain ⟨C', hC'⟩ := hb
  refine isBounded_iff_forall_norm_le.2 ⟨C' * C + C', ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : ‖(c x.2.2)⁻¹ • (x.1 - a x.2.2)‖ ≤ C := hC _ ⟨_, hx, rfl⟩
  calc ‖x.1‖ = ‖c x.2.2 • ((c x.2.2)⁻¹ • (x.1 - a x.2.2)) + a x.2.2‖ := by
        rw [smul_inv_smul₀ (hpos _).ne', sub_add_cancel]
    _ ≤ C' * C + C' := (norm_add_le _ _).trans (add_le_add (by
        rw [norm_smul, Real.norm_of_nonneg (hpos _).le]
        exact mul_le_mul (hC' x.2.2).1 h1 (norm_nonneg _)
          ((hpos x.2.2).le.trans (hC' x.2.2).1)) (hC' x.2.2).2)

/-- The family of bordisms whose member over `s` is the image of the given one under the map
`x ↦ c s • x + a s` of `ℝ^r`, for smooth bounded `c > 0` and `a`. -/
def PBordSimplex.affineAlong (c : ExtSimplex l → ℝ) (a : ExtSimplex l → Fin r → ℝ)
    (hc : ExtSimplex.IsSmooth c) (hpos : ∀ s, 0 < c s) (ha : ExtSimplex.IsSmooth a)
    (hb : ∃ C, ∀ s, c s ≤ C ∧ ‖a s‖ ≤ C) (σ : PBordSimplex r n d k l) :
    PBordSimplex r n d k l where
  I := σ.I
  M := Total.affinePullback c a ⁻¹' σ.M
  subset_box x hx := σ.subset_box (Total.affinePullback c a x) hx
  isBounded := σ.isBounded_affinePullback c a hpos hb
  isClosed x hx hbox := σ.isClosed _
    ((Total.continuous_affinePullback hc hpos ha).closure_preimage_subset σ.M hx) hbox
  proper K hK hKc := isCompact_inter_preimage_of_isBounded
    (σ.isBounded_affinePullback c a hpos hb) (fun x hx hbox => σ.isClosed _
      ((Total.continuous_affinePullback hc hpos ha).closure_preimage_subset σ.M hx) hbox) hK hKc
  submersion x hx :=
    IsSubmersiveOnAt.affinePullback hc hpos ha (fun _ _ h => congrArg Prod.snd h)
      (σ.submersion _ hx)
  cut_submersive i j x hx h1 h2 :=
    IsSubmersiveOnAt.affinePullback hc hpos ha (fun _ _ h => congrArg
      (fun q : (Fin d → ℝ) × (Fin (l + 1) → ℝ) => ((fun j : {j // i ≤ j} => q.1 j.1), q.2)) h)
      (σ.cut_submersive i j _ hx h1 h2)

end Affine

end HigherBord

namespace HigherTangle

open HigherBord

section Affine

variable {r e n l : ℕ} {k : Fin (e + n) → ℕ}

/-- The vector that the affine map `x ↦ c • x + a` of the first `r` coordinates carries to `v`. -/
noncomputable def affinePullbackVec {d : ℕ} (c : ℝ) (hc : c ≠ 0) (a : Fin r → ℝ)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin d)) : EuclideanSpace ℝ (Fin r ⊕ Fin d) :=
  (scaleV r d c hc).symm (v + -inlVec d a)

@[simp]
theorem affinePullbackVec_apply_inl {d : ℕ} (c : ℝ) (hc : c ≠ 0) (a : Fin r → ℝ)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin d)) (i : Fin r) :
    affinePullbackVec c hc a v (Sum.inl i) = c⁻¹ * (v (Sum.inl i) - a i) := by
  simp [affinePullbackVec, inlVec, sub_eq_add_neg, mul_add]

@[simp]
theorem affinePullbackVec_apply_inr {d : ℕ} (c : ℝ) (hc : c ≠ 0) (a : Fin r → ℝ)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin d)) (j : Fin d) :
    affinePullbackVec c hc a v (Sum.inr j) = v (Sum.inr j) := by
  simp [affinePullbackVec, inlVec]

/-- The fibres of a moved family. -/
theorem fibre_affinePullback {d : ℕ} (c : ExtSimplex l → ℝ) (hc : ∀ s, c s ≠ 0)
    (a : ExtSimplex l → Fin r → ℝ) (M : Set (Total r d l)) (s : ExtSimplex l) :
    fibre (Total.affinePullback c a ⁻¹' M) s =
      (fun y => y + -inlVec d (a s)) ⁻¹' ((scaleV r d (c s) (hc s)).symm ⁻¹' fibre M s) := by
  ext v
  have h : Total.affinePullback c a ((fun i => v (Sum.inl i), fun j => v (Sum.inr j), s) :
      Total r d l) = ((fun i => affinePullbackVec (c s) (hc s) (a s) v (Sum.inl i)),
        (fun j => affinePullbackVec (c s) (hc s) (a s) v (Sum.inr j)), s) := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) rfl)
    · simp [Total.affinePullback]
    · simp [Total.affinePullback]
  change Total.affinePullback c a _ ∈ M ↔ _
  rw [h]
  rfl

/-- The vector moved back by a continuous family of affine maps depends continuously on it. -/
theorem continuous_affinePullbackVec {d : ℕ} {X : Type*} [TopologicalSpace X] {c : X → ℝ}
    {a : X → Fin r → ℝ} {v : X → EuclideanSpace ℝ (Fin r ⊕ Fin d)} (hc : Continuous c)
    (hne : ∀ x, c x ≠ 0) (ha : Continuous a) (hv : Continuous v) :
    Continuous fun x => affinePullbackVec (c x) (hne x) (a x) (v x) := by
  refine (PiLp.homeomorph 2 fun _ : Fin r ⊕ Fin d => ℝ).isInducing.continuous_iff.2 ?_
  refine continuous_pi fun i => ?_
  have hvi : Continuous fun x => v x i :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp hv
  rcases i with i | j
  · change Continuous fun x => affinePullbackVec (c x) (hne x) (a x) (v x) (Sum.inl i)
    simp only [affinePullbackVec_apply_inl]
    exact (hc.inv₀ hne).mul (hvi.sub ((continuous_apply i).comp ha))
  · change Continuous fun x => affinePullbackVec (c x) (hne x) (a x) (v x) (Sum.inr j)
    simp only [affinePullbackVec_apply_inr]
    exact hvi

/-- The scaling of the first coordinates depends continuously on the factor. -/
theorem continuous_scaleV {d : ℕ} {X : Type*} [TopologicalSpace X] {c : X → ℝ}
    (hc : Continuous c) (hne : ∀ x, c x ≠ 0) :
    Continuous fun x => (scaleV r d (c x) (hne x) :
      EuclideanSpace ℝ (Fin r ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin d)) := by
  refine continuous_clm_apply.2 fun v => ?_
  refine (PiLp.homeomorph 2 fun _ : Fin r ⊕ Fin d => ℝ).isInducing.continuous_iff.2 ?_
  refine continuous_pi fun i => ?_
  rcases i with i | j
  · exact hc.mul continuous_const
  · exact continuous_const

/-- The points carried to the points of a moved family are given continuously. -/
theorem continuous_affinePullback_point (c : ExtSimplex l → ℝ) (a : ExtSimplex l → Fin r → ℝ)
    (hc : Continuous c) (hne : ∀ s, c s ≠ 0) (ha : Continuous a) {d : ℕ}
    (M : Set (Total r d l)) :
    Continuous fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin d) × ExtSimplex l //
      q.1 ∈ fibre (Total.affinePullback c a ⁻¹' M) q.2} × unitInterval =>
        ((⟨(affinePullbackVec (c p.1.1.2) (hne p.1.1.2) (a p.1.1.2) p.1.1.1, p.1.1.2),
          (fibre_affinePullback c hne a M p.1.1.2).subset p.1.2⟩ :
          {q : EuclideanSpace ℝ (Fin r ⊕ Fin d) × ExtSimplex l // q.1 ∈ fibre M q.2}), p.2) := by
  have hs : Continuous fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin d) × ExtSimplex l //
      q.1 ∈ fibre (Total.affinePullback c a ⁻¹' M) q.2} × unitInterval => p.1.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  exact (((continuous_affinePullbackVec (hc.comp hs) (fun p => hne p.1.1.2) (ha.comp hs)
    (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk hs).subtype_mk
      _).prodMk continuous_snd

/-- The planes of a moved family depend continuously on point, parameter and time. -/
theorem continuous_mapEquiv_affinePullback (c : ExtSimplex l → ℝ) (a : ExtSimplex l → Fin r → ℝ)
    (hc : Continuous c) (hne : ∀ s, c s ≠ 0) (ha : Continuous a) (σ : TangSimplex r e n k l) :
    Continuous fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
      q.1 ∈ fibre (Total.affinePullback c a ⁻¹' σ.M) q.2} × unitInterval =>
        RealGrassmannian.mapEquiv (scaleV r (e + n) (c p.1.1.2)⁻¹ (inv_ne_zero (hne p.1.1.2)))
          ((σ.framing p.1.1.2).toFun ⟨affinePullbackVec (c p.1.1.2) (hne p.1.1.2) (a p.1.1.2)
            p.1.1.1, (fibre_affinePullback c hne a σ.M p.1.1.2).subset p.1.2⟩ p.2) :=
  RealGrassmannian.continuous_mapEquiv_family _
    (continuous_scaleV ((hc.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst))).inv₀ fun p => hne p.1.1.2) _)
    (σ.continuous_framing.comp (continuous_affinePullback_point c a hc hne ha σ.M))

/-- The simplex of framed tangles whose member over `s` is the image of the given one under
`x ↦ c s • x + a s`: the plane at a point is the plane at the point carried to it, transformed
by the inverse transpose of the linear part. -/
noncomputable def TangSimplex.affineAlong (c : ExtSimplex l → ℝ) (a : ExtSimplex l → Fin r → ℝ)
    (hc : ExtSimplex.IsSmooth c) (hpos : ∀ s, 0 < c s) (ha : ExtSimplex.IsSmooth a)
    (hb : ∃ C, ∀ s, c s ≤ C ∧ ‖a s‖ ≤ C) (σ : TangSimplex r e n k l) :
    TangSimplex r e n k l where
  toPBordSimplex := σ.toPBordSimplex.affineAlong c a hc hpos ha hb
  framing s := ((σ.framing s).mapEquiv (scaleV r (e + n) (c s) (hpos s).ne')
    (scaleV r (e + n) (c s)⁻¹ (inv_ne_zero (hpos s).ne')) (inner_scaleV_inv _ (hpos s).ne')
    (map_scaleV_basePlane r e n _ (inv_ne_zero (hpos s).ne')) rfl).translate
      (-inlVec (e + n) (a s)) (fibre_affinePullback c (fun s => (hpos s).ne') a σ.M s)
  continuous_framing := continuous_mapEquiv_affinePullback c a hc.continuous
    (fun s => (hpos s).ne') ha.continuous σ

end Affine

end HigherTangle
