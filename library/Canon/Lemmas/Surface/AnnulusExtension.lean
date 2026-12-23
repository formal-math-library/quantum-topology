/-
Conjugating a diffeomorphism by an embedding and extending it by the identity; the twist of an
embedded annulus and of its sub-annuli.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Surface.Annulus
import Canon.Lemmas.Surface.AnnulusRotation
import Canon.Lemmas.Surface.AnnulusTwist
import Canon.Surface.MappingClassGroup
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Surface.MappingClassExamples

/-!
# Extension by the identity, and the twist of an embedded annulus

Let `e : N → S` be an injective smooth map of manifolds of the same dimension, `S` Hausdorff, and
let `g` be a self-map of `N` which is the identity outside a compact set `K` of interior points
of `N` at which the differential of `e` is invertible.  Conjugating `g` by `e` and extending by
the identity gives a self-map `extend e g` of `S`.  It is smooth when `g` is, also jointly in a
parameter, because `e` is a local diffeomorphism at the points of `K` and the image of `K` is
closed.

For the closed annulus `N = Circle × [0, 1]` this produces the twist of every embedded annulus,
and shows that the twist of a sub-annulus `Circle × [α, α + β]` is isotopic to the twist of the
annulus, by interpolating the angle profiles.

## Main results

All names are in the namespace `Surface.AnnulusExtension`.

* `extend`, `extend_apply`, `extend_of_notMem`: the extension.
* `contMDiff_extend_joint`: smoothness in a parameter and the point together.
* `exists_extend_family`: a smooth family of diffeomorphisms of `N` which are the identity off
  `K` extends to a smooth family of members of `Surface.diffeoGroup o P`, when the image of `e`
  misses `P`.
* `exists_rotation_family`: the case of fibrewise rotations of the closed annulus whose angles
  are whole turns near the two boundary circles.
* `rescale`: the sub-annulus `Circle × [α, α + β]`, parametrised by the annulus.
* `exists_twist`: every embedded annulus off `P` has a twist in `Surface.diffeoGroup o P`.
* `exists_twist_rescale`: the twist of a sub-annulus lies in the mapping class of the twist of
  the annulus.
-/

open scoped Manifold ContDiff
open Set Topology Function

noncomputable section

namespace Surface.AnnulusExtension

section Basic

variable {S N : Type*}

/-- The self-map of `S` which is `e ∘ g ∘ e⁻¹` on the image of `e` and the identity elsewhere. -/
def extend (e : N → S) (g : N → N) (x : S) : S :=
  open Classical in if h : x ∈ range e then e (g h.choose) else x

/-- On the image of an injective map `e`, the extension of `g` is `g` read through `e`. -/
theorem extend_apply {e : N → S} (he : Injective e) (g : N → N) (p : N) :
    extend e g (e p) = e (g p) := by
  have h : e p ∈ range e := mem_range_self p
  rw [extend, dif_pos h, he h.choose_spec]

/-- Off the image of `e`, the extension is the identity. -/
theorem extend_of_notMem {e : N → S} (g : N → N) {x : S} (hx : x ∉ range e) :
    extend e g x = x :=
  dif_neg hx

/-- The extension of a map which is the identity off `K` is the identity off the image of
`K`. -/
theorem extend_of_notMem_image {e : N → S} (he : Injective e) {g : N → N} {K : Set N}
    (hg : ∀ p, p ∉ K → g p = p) {x : S} (hx : x ∉ e '' K) : extend e g x = x := by
  by_cases hr : x ∈ range e
  · obtain ⟨p, rfl⟩ := hr
    rw [extend_apply he, hg p fun hp => hx ⟨p, hp, rfl⟩]
  · exact extend_of_notMem g hr

end Basic

section Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- The differential of a map which preserves orientation is invertible at every point. -/
theorem bijective_mfderiv_of_preserves {o₀ : Manifold.Orientation J N}
    {o : Manifold.Orientation I S} {e : N → S} (h : o₀.Preserves o e) (p : N) :
    Bijective (mfderiv J I e p) := by
  obtain ⟨A, hA, -⟩ := h p
  have h1 : (mfderiv J I e p : TangentSpace J p → TangentSpace I (e p)) = A :=
    funext fun v => (hA v).symm
  rw [h1]
  exact A.bijective

end Differential

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A smooth map between manifolds of finite dimension is a local diffeomorphism at each interior
point where its differential is invertible. -/
theorem isLocalDiffeomorphAt_of_isInteriorPoint {e : N → S} (hsm : ContMDiff J I ∞ e) {p : N}
    (hp : J.IsInteriorPoint p) (hbij : Bijective (mfderiv J I e p)) :
    IsLocalDiffeomorphAt J I ∞ e p := by
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ F
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hp
    (Filter.Eventually.of_forall fun y => hsm y) hbij

/-- Smoothness of the extension, in a parameter and the point together: if the maps `Φ τ` of `N`
depend smoothly on `τ` and are the identity off a compact set `K` of interior points at which
the differential of `e` is invertible, then `(τ, x) ↦ extend e (Φ τ) x` is smooth. -/
theorem contMDiff_extend_joint [T2Space S] {e : N → S} (he : Injective e)
    (hsm : ContMDiff J I ∞ e) {K : Set N} (hK : IsCompact K)
    (hint : ∀ p ∈ K, J.IsInteriorPoint p) (hbij : ∀ p ∈ K, Bijective (mfderiv J I e p))
    {Φ : ℝ → N → N} (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun q : ℝ × N => Φ q.1 q.2)
    (hid : ∀ τ p, p ∉ K → Φ τ p = p) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × S => extend e (Φ q.1) q.2 := by
  have hclosed : IsClosed (e '' K) := (hK.image hsm.continuous).isClosed
  intro q
  by_cases hq : q.2 ∈ e '' K
  · obtain ⟨p, hp, hpq⟩ := hq
    have hloc : IsLocalDiffeomorphAt J I ∞ e p :=
      isLocalDiffeomorphAt_of_isInteriorPoint hsm (hint p hp) (hbij p hp)
    have hopen : IsOpen {r : ℝ × S | r.2 ∈ hloc.localInverse.source} :=
      hloc.localInverse.open_source.preimage continuous_snd
    have hmem : q ∈ {r : ℝ × S | r.2 ∈ hloc.localInverse.source} := by
      change q.2 ∈ hloc.localInverse.source
      rw [← hpq]
      exact hloc.localInverse_mem_source
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J ∞ (fun r : ℝ × S => hloc.localInverse r.2)
        {r : ℝ × S | r.2 ∈ hloc.localInverse.source} :=
      hloc.localInverse_contMDiffOn.comp contMDiffOn_snd fun r hr => hr
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
        (fun r : ℝ × S => e (Φ r.1 (hloc.localInverse r.2)))
        {r : ℝ × S | r.2 ∈ hloc.localInverse.source} :=
      hsm.comp_contMDiffOn (hΦ.comp_contMDiffOn (contMDiffOn_fst.prodMk h1))
    refine (h2.contMDiffAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with r hr
    have h3 : e (hloc.localInverse r.2) = r.2 := hloc.localInverse_right_inv hr
    change extend e (Φ r.1) r.2 = e (Φ r.1 (hloc.localInverse r.2))
    conv_lhs => rw [← h3]
    exact extend_apply he _ _
  · have hopen : IsOpen {r : ℝ × S | r.2 ∉ e '' K} :=
      hclosed.isOpen_compl.preimage continuous_snd
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hq] with r hr
    exact extend_of_notMem_image he (hid r.1) hr

/-- The extension of a self-homeomorphism of `N` as a self-homeomorphism of `S`, given that the
extensions of the map and of its inverse are continuous. -/
def extendHomeomorph {e : N → S} (he : Injective e) (g : N ≃ₜ N)
    (hc : Continuous (extend e g)) (hc' : Continuous (extend e g.symm)) : S ≃ₜ S where
  toFun := extend e g
  invFun := extend e g.symm
  left_inv x := by
    by_cases hx : x ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      rw [extend_apply he, extend_apply he, g.symm_apply_apply]
    · rw [extend_of_notMem _ hx, extend_of_notMem _ hx]
  right_inv x := by
    by_cases hx : x ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      rw [extend_apply he, extend_apply he, g.apply_symm_apply]
    · rw [extend_of_notMem _ hx, extend_of_notMem _ hx]
  continuous_toFun := hc
  continuous_invFun := hc'

/-- A smooth family of diffeomorphisms of a connected manifold `N` which are the identity off a
compact set `K ≠ N` of interior points extends, through an injective smooth map `e` whose
differential is invertible on `K` and whose image misses `P`, to a smooth family of
orientation-preserving diffeomorphisms of `S` which fix the boundary pointwise and preserve
`P`. -/
theorem exists_extend_family [T2Space S] [PreconnectedSpace N] (o : Manifold.Orientation I S)
    {P : Set S} {e : N → S} (he : Injective e) (hsm : ContMDiff J I ∞ e) {K : Set N}
    (hK : IsCompact K) (hK' : K ≠ univ) (hint : ∀ p ∈ K, J.IsInteriorPoint p)
    (hbij : ∀ p ∈ K, Bijective (mfderiv J I e p)) (hP : Disjoint (range e) P)
    {Φ : ℝ → N ≃ₜ N} (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun q : ℝ × N => Φ q.1 q.2)
    (hΦ' : ∀ τ, ContMDiff J J ∞ (Φ τ).symm) (hid : ∀ τ p, p ∉ K → Φ τ p = p) :
    ∃ F : ℝ → S ≃ₜ S, (∀ τ, F τ ∈ diffeoGroup o P) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × S => F q.1 q.2) ∧
      (∀ τ p, F τ (e p) = e (Φ τ p)) ∧ ∀ τ x, x ∉ range e → F τ x = x := by
  have hjoint := contMDiff_extend_joint he hsm hK hint hbij hΦ hid
  have hid' : ∀ τ p, p ∉ K → (Φ τ).symm p = p := fun τ p hp => by
    rw [Homeomorph.symm_apply_eq, hid τ p hp]
  have hstage : ∀ τ, ContMDiff I I ∞ (extend e (Φ τ)) := fun τ =>
    hjoint.comp (contMDiff_const.prodMk contMDiff_id)
  have hstage' : ∀ τ, ContMDiff I I ∞ (extend e (Φ τ).symm) := fun τ =>
    (contMDiff_extend_joint he hsm hK hint hbij (Φ := fun _ => (Φ τ).symm)
      ((hΦ' τ).comp contMDiff_snd) fun _ => hid' τ).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have hclosed : IsClosed (e '' K) := (hK.image hsm.continuous).isClosed
  let F : ℝ → S ≃ₜ S := fun τ =>
    extendHomeomorph he (Φ τ) (hstage τ).continuous (hstage' τ).continuous
  refine ⟨F, fun τ => ⟨⟨⟨hstage τ, hstage' τ, ?_⟩, ?_⟩, ?_⟩, hjoint,
    fun τ p => extend_apply he _ p, fun τ x hx => extend_of_notMem _ hx⟩
  · intro x
    have hbijF : ∀ y, Bijective (mfderiv I I (extend e (Φ τ)) y) := fun y =>
      Manifold.bijective_mfderiv_of_inverse (g := extend e (Φ τ).symm)
        ((hstage τ).mdifferentiableAt (by simp)) ((hstage' τ).mdifferentiableAt (by simp))
        (Filter.Eventually.of_forall (F τ).left_inv)
        (Filter.Eventually.of_forall (F τ).right_inv)
    have hloc : ∀ y, y ∉ e '' K → o.PreservesAt o (extend e (Φ τ)) y := fun y hy =>
      (Manifold.Orientation.preservesAt_id o y).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hclosed.isOpen_compl.mem_nhds hy) fun z hz =>
          (extend_of_notMem_image he (hid τ) hz).symm)
    by_cases hx : x ∈ range e
    · obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ ∉ K := by
        by_contra hcon
        exact hK' (eq_univ_of_forall fun p => not_not.1 fun hp => hcon ⟨p, hp⟩)
      refine Manifold.Orientation.PreservesAt.of_isPreconnected (U := range e)
        (isPreconnected_range hsm.continuous) (fun y _ => ((hstage τ) y).of_le (by simp))
        (fun y _ => hbijF y) (mem_range_self p₀) (hloc _ ?_) hx
      rintro ⟨p, hp, hpe⟩
      exact hp₀ (he hpe ▸ hp)
    · exact hloc x fun ⟨p, _, hp⟩ => hx ⟨p, hp⟩
  · intro x hx
    by_contra hne
    have hxK : x ∈ e '' K := by
      by_contra h
      exact hne (extend_of_notMem_image he (hid τ) h)
    obtain ⟨p, hp, rfl⟩ := hxK
    have hloc := isLocalDiffeomorphAt_of_isInteriorPoint hsm (hint p hp) (hbij p hp)
    exact ((I.isBoundaryPoint_iff_not_isInteriorPoint (e p)).1 hx)
      ((hloc.isInteriorPoint_iff (by simp)).1 (hint p hp))
  · change (fun x => extend e (Φ τ) x) '' P = P
    have h : ∀ x ∈ P, extend e (Φ τ) x = x := fun x hx =>
      extend_of_notMem _ fun hr => Set.disjoint_left.1 hP hr hx
    rw [Set.image_congr h, image_id']

end General

section Annulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- A point of the closed annulus at a height strictly between `0` and `1` is an interior
point. -/
theorem isInteriorPoint_annulus {p : Circle × Icc (0 : ℝ) 1} (h0 : 0 < (p.2 : ℝ))
    (h1 : (p.2 : ℝ) < 1) : ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint p := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hb' : p ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) := hb
  rw [boundary_product] at hb'
  obtain ⟨-, h⟩ := hb'
  rcases h with h | h
  · rw [h, Set.Icc.coe_bot] at h0
    exact lt_irrefl _ h0
  · rw [h, Set.Icc.coe_top] at h1
    exact lt_irrefl _ h1

/-- A smooth family of fibrewise rotations of the closed annulus whose angles are whole turns
near the two boundary circles extends, through an injective smooth map `e` of the annulus with
invertible differential whose image misses `P`, to a smooth family of members of
`Surface.diffeoGroup o P`. -/
theorem exists_rotation_family (o : Manifold.Orientation I S) {P : Set S}
    {e : Circle × Icc (0 : ℝ) 1 → S} (he : Injective e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p))
    (hP : Disjoint (range e) P) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    {Θ : ℝ → C(ℝ, ℝ)} (hΘ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ q.1 q.2)
    (hlow : ∀ τ s, s ≤ a → Circle.exp (Θ τ s) = 1)
    (hhigh : ∀ τ s, b ≤ s → Circle.exp (Θ τ s) = 1) :
    ∃ F : ℝ → S ≃ₜ S, (∀ τ, F τ ∈ diffeoGroup o P) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × S => F q.1 q.2) ∧
      (∀ τ p, F τ (e p) = e (AnnulusSpin.rotation (Θ τ) p)) ∧
      ∀ τ x, x ∉ range e → F τ x = x := by
  have hfin : FiniteDimensional ℝ E := by
    let p₀ : Circle × Icc (0 : ℝ) 1 := (1, ⊥)
    let A : TangentSpace ((𝓡 1).prod (𝓡∂ 1)) p₀ →ₗ[ℝ] TangentSpace I (e p₀) :=
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p₀).toLinearMap
    have hA : FiniteDimensional ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) p₀) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
    exact (LinearEquiv.ofBijective A (hbij p₀)).finiteDimensional
  let K : Set (Circle × Icc (0 : ℝ) 1) := {p | a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ b}
  have hKc : IsCompact K :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact
  have hK' : K ≠ univ := by
    intro h
    have h1 : ((1 : Circle), (⊥ : Icc (0 : ℝ) 1)) ∈ K := h ▸ mem_univ _
    have h2 : a ≤ ((⊥ : Icc (0 : ℝ) 1) : ℝ) := h1.1
    rw [Set.Icc.coe_bot] at h2
    exact absurd ha (not_lt.2 h2)
  have hint : ∀ p ∈ K, ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint p := fun p hp =>
    isInteriorPoint_annulus (lt_of_lt_of_le ha hp.1) (lt_of_le_of_lt hp.2 hb)
  have hθ : ∀ τ, ContDiff ℝ ∞ (Θ τ) := fun τ =>
    hΘ.comp (contDiff_const.prodMk contDiff_id)
  have hΦ' : ∀ τ, ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (AnnulusSpin.rotation (Θ τ)).symm := fun τ => by
    change ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞
      ((AnnulusSpin.rotation (Θ τ))⁻¹ : _ ≃ₜ _)
    rw [AnnulusSpin.rotation_inv]
    exact AnnulusSpin.contMDiff_rotation (hθ τ).neg
  have hid : ∀ τ p, p ∉ K → AnnulusSpin.rotation (Θ τ) p = p := by
    intro τ p hp
    have h1 : Circle.exp (Θ τ p.2) = 1 := by
      by_cases h : (p.2 : ℝ) ≤ a
      · exact hlow τ _ h
      · refine hhigh τ _ ?_
        by_contra h2
        exact hp ⟨le_of_not_ge h, le_of_not_ge h2⟩
    rw [AnnulusSpin.rotation_apply, h1, mul_one]
  exact exists_extend_family o he hsm hKc hK' hint (fun p _ => hbij p) hP
    (AnnulusSpin.contMDiff_rotation_joint hΘ) hΦ' hid

/-! ### Sub-annuli and the twist -/

/-- The sub-annulus `Circle × [α, α + β]` of the closed annulus, parametrised by the closed
annulus: the height `s` goes to the height `α + β s`, cut off to `[0, 1]`. -/
def rescale (α β : ℝ) (p : Circle × Icc (0 : ℝ) 1) : Circle × Icc (0 : ℝ) 1 :=
  (p.1, Set.projIcc 0 1 zero_le_one (α + β * p.2))

/-- The height of a point of the sub-annulus. -/
theorem coe_rescale_snd {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1)
    (p : Circle × Icc (0 : ℝ) 1) : ((rescale α β p).2 : ℝ) = α + β * p.2 := by
  have h0 := p.2.2.1
  have h1 := p.2.2.2
  have h2 : β * (p.2 : ℝ) ≤ β := mul_le_of_le_one_right hβ h1
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
    ⟨add_nonneg hα (mul_nonneg hβ h0), (add_le_add le_rfl h2).trans hαβ⟩)

/-- The parametrisation of a sub-annulus is smooth. -/
theorem contMDiff_rescale {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ (rescale α β) := by
  have h1 : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : Circle × Icc (0 : ℝ) 1 => α + β * (p.2 : ℝ)) :=
    contMDiff_const.add (contMDiff_const.mul (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  have h2 : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 1) ∞
      (Set.projIcc 0 1 zero_le_one ∘ fun p : Circle × Icc (0 : ℝ) 1 => α + β * (p.2 : ℝ)) := by
    refine contMDiffOn_projIcc.comp_contMDiff h1 fun p => ?_
    have h := coe_rescale_snd hα hβ hαβ p
    rw [← h]
    exact (rescale α β p).2.2
  exact contMDiff_fst.prodMk h2

/-- The parametrisation of a sub-annulus of positive width is injective. -/
theorem injective_rescale {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α + β ≤ 1) :
    Injective (rescale α β) := by
  intro p q h
  have h1 : (rescale α β p).1 = (rescale α β q).1 := congrArg Prod.fst h
  have h2 : ((rescale α β p).2 : ℝ) = (rescale α β q).2 := by rw [h]
  rw [coe_rescale_snd hα hβ.le hαβ, coe_rescale_snd hα hβ.le hαβ] at h2
  exact Prod.ext h1 (Subtype.ext (mul_left_cancel₀ hβ.ne' (add_left_cancel h2)))

/-- The parametrisation of a sub-annulus of positive width is an embedding. -/
theorem isEmbedding_rescale {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α + β ≤ 1) :
    IsEmbedding (rescale α β) :=
  ((contMDiff_rescale hα hβ.le hαβ).continuous.isClosedEmbedding
    (injective_rescale hα hβ hαβ)).isEmbedding

/-- The points of the closed annulus at a height in `[α, α + β]` belong to the sub-annulus. -/
theorem mem_range_rescale {α β : ℝ} (hβ : 0 < β) {q : Circle × Icc (0 : ℝ) 1}
    (h1 : α ≤ (q.2 : ℝ)) (h2 : (q.2 : ℝ) ≤ α + β) : q ∈ range (rescale α β) := by
  have h3 : ((q.2 : ℝ) - α) / β ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 h1) hβ.le, (div_le_one hβ).2 (sub_le_iff_le_add'.2 h2)⟩
  refine ⟨(q.1, ⟨_, h3⟩), Prod.ext rfl (Subtype.ext ?_)⟩
  change ((Set.projIcc 0 1 zero_le_one (α + β * (((q.2 : ℝ) - α) / β)) : Icc (0 : ℝ) 1) : ℝ) = q.2
  rw [mul_div_cancel₀ _ hβ.ne', add_sub_cancel, Set.projIcc_val]

/-- The circle at height `t` of a sub-annulus is the circle at height `α + β t` of the
annulus. -/
theorem rescale_image {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α + β ≤ 1) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    rescale α β '' {p | (p.2 : ℝ) = t} = {p | (p.2 : ℝ) = α + β * t} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : (p.2 : ℝ) = t := hp
    change ((rescale α β p).2 : ℝ) = α + β * t
    rw [coe_rescale_snd hα hβ.le hαβ, hp']
  · intro hq
    have hq' : (q.2 : ℝ) = α + β * t := hq
    refine ⟨(q.1, ⟨t, h0, h1⟩), rfl, Prod.ext rfl (Subtype.ext ?_)⟩
    change ((Set.projIcc 0 1 zero_le_one (α + β * t) : Icc (0 : ℝ) 1) : ℝ) = q.2
    rw [← hq', Set.projIcc_val]

/-- The angle function, at time `τ`, of the family of fibrewise rotations which joins the twist
of the annulus to the twist of the sub-annulus `Circle × [α, α + β]`. -/
def rescaleAngle (α β τ : ℝ) : C(ℝ, ℝ) where
  toFun s := 2 * Real.pi *
    ((1 - τ) * AnnulusTwist.profile s + τ * AnnulusTwist.profile ((s - α) / β))
  continuous_toFun := by
    have := AnnulusTwist.contDiff_profile.continuous
    fun_prop

/-- At time `0` the family is the twist of the annulus. -/
theorem rotation_rescaleAngle_zero (α β : ℝ) (p : Circle × Icc (0 : ℝ) 1) :
    AnnulusSpin.rotation (rescaleAngle α β 0) p = AnnulusTwist.twist 1 p := by
  rw [AnnulusSpin.rotation_apply, AnnulusTwist.twist_apply]
  refine Prod.ext ?_ rfl
  change p.1 * Circle.exp (2 * Real.pi *
    ((1 - 0) * AnnulusTwist.profile p.2 + 0 * AnnulusTwist.profile (((p.2 : ℝ) - α) / β))) = _
  congr 2
  ring

/-- At time `1` the family is, on the sub-annulus, its twist. -/
theorem rotation_rescaleAngle_one {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α + β ≤ 1)
    (p : Circle × Icc (0 : ℝ) 1) :
    AnnulusSpin.rotation (rescaleAngle α β 1) (rescale α β p) =
      rescale α β (AnnulusTwist.twist 1 p) := by
  rw [AnnulusSpin.rotation_apply, AnnulusTwist.twist_apply]
  refine Prod.ext ?_ rfl
  change p.1 * Circle.exp (2 * Real.pi *
    ((1 - 1) * AnnulusTwist.profile ((rescale α β p).2 : ℝ) +
      1 * AnnulusTwist.profile ((((rescale α β p).2 : ℝ) - α) / β))) = _
  rw [coe_rescale_snd hα hβ.le hαβ, add_sub_cancel_left, mul_div_cancel_left₀ _ hβ.ne']
  change _ = p.1 * Circle.exp (2 * Real.pi * 1 * AnnulusTwist.profile p.2)
  congr 2
  ring

/-- At time `1` the family is the identity off the sub-annulus. -/
theorem rotation_rescaleAngle_one_of_notMem {α β : ℝ} (hβ : 0 < β)
    {q : Circle × Icc (0 : ℝ) 1} (hq : q ∉ range (rescale α β)) :
    AnnulusSpin.rotation (rescaleAngle α β 1) q = q := by
  rw [AnnulusSpin.rotation_apply]
  refine Prod.ext ?_ rfl
  change q.1 * Circle.exp (2 * Real.pi *
    ((1 - 1) * AnnulusTwist.profile (q.2 : ℝ) +
      1 * AnnulusTwist.profile (((q.2 : ℝ) - α) / β))) = q.1
  by_cases h : (q.2 : ℝ) < α
  · rw [AnnulusTwist.profile_of_le (t := ((q.2 : ℝ) - α) / β)
      ((div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h.le) hβ.le).trans (by norm_num))]
    simp
  · have h2 : α + β < (q.2 : ℝ) := by
      by_contra h3
      exact hq (mem_range_rescale hβ (not_lt.1 h) (not_lt.1 h3))
    rw [AnnulusTwist.profile_of_ge (t := ((q.2 : ℝ) - α) / β)
      (le_trans (by norm_num) ((one_le_div hβ).2 (le_sub_iff_add_le'.2 h2.le)))]
    simp

/-- The angles of the family depend smoothly on the time and the height. -/
theorem contDiff_rescaleAngle (α β : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => rescaleAngle α β q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => AnnulusTwist.profile q.2 :=
    AnnulusTwist.contDiff_profile.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => AnnulusTwist.profile ((q.2 - α) / β) :=
    AnnulusTwist.contDiff_profile.comp ((contDiff_snd.sub contDiff_const).div_const β)
  exact contDiff_const.mul (((contDiff_const.sub contDiff_fst).mul h1).add (contDiff_fst.mul h2))

/-- The family which joins the twist of an embedded annulus to the twist of a sub-annulus: for
an injective smooth map `e` of the closed annulus into `S` with invertible differential whose
image misses `P`, there is a smooth family of members of `Surface.diffeoGroup o P` which are the
identity off the image of `e` and, read through `e`, the fibrewise rotations with angle
functions `rescaleAngle α β τ`. -/
theorem exists_rescale_family (o : Manifold.Orientation I S) {P : Set S}
    {e : Circle × Icc (0 : ℝ) 1 → S} (he : Injective e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p))
    (hP : Disjoint (range e) P) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α + β ≤ 1) :
    ∃ F : ℝ → S ≃ₜ S, (∀ τ, F τ ∈ diffeoGroup o P) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × S => F q.1 q.2) ∧
      (∀ τ p, F τ (e p) = e (AnnulusSpin.rotation (rescaleAngle α β τ) p)) ∧
      ∀ τ x, x ∉ range e → F τ x = x := by
  refine exists_rotation_family o he hsm hbij hP (a := min (1 / 3) (α + β / 3))
    (b := max (2 / 3) (α + 2 * β / 3)) (lt_min (by norm_num) (by positivity))
    (max_lt (by norm_num) (by linarith)) (contDiff_rescaleAngle α β) (fun τ s hs => ?_)
    fun τ s hs => ?_
  · have h1 : s ≤ 1 / 3 := hs.trans (min_le_left _ _)
    have h2 : (s - α) / β ≤ 1 / 3 := by
      rw [div_le_iff₀ hβ]
      linarith [hs.trans (min_le_right _ _)]
    change Circle.exp (2 * Real.pi *
      ((1 - τ) * AnnulusTwist.profile s + τ * AnnulusTwist.profile ((s - α) / β))) = 1
    rw [AnnulusTwist.profile_of_le h1, AnnulusTwist.profile_of_le h2]
    simp
  · have h1 : 2 / 3 ≤ s := (le_max_left _ _).trans hs
    have h2 : 2 / 3 ≤ (s - α) / β := by
      rw [le_div_iff₀ hβ]
      linarith [(le_max_right _ _).trans hs]
    change Circle.exp (2 * Real.pi *
      ((1 - τ) * AnnulusTwist.profile s + τ * AnnulusTwist.profile ((s - α) / β))) = 1
    rw [AnnulusTwist.profile_of_ge h1, AnnulusTwist.profile_of_ge h2]
    have h3 : 2 * Real.pi * ((1 - τ) * 1 + τ * 1) = 2 * Real.pi := by ring
    rw [h3, Circle.exp_two_pi]

/-- Existence of the twist of an embedded annulus: for an injective smooth map `e` of the closed
annulus into `S` with invertible differential whose image misses `P`, some member of
`Surface.diffeoGroup o P` is the identity off the image of `e` and, read through `e`, the twist
of the annulus by one turn. -/
theorem exists_twist (o : Manifold.Orientation I S) {P : Set S}
    {e : Circle × Icc (0 : ℝ) 1 → S} (he : Injective e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p))
    (hP : Disjoint (range e) P) :
    ∃ f : diffeoGroup o P, (∀ p, (f : S ≃ₜ S) (e p) = e (AnnulusTwist.twist 1 p)) ∧
      ∀ x, x ∉ range e → (f : S ≃ₜ S) x = x := by
  obtain ⟨F, hF, -, hFe, hFo⟩ := exists_rescale_family o he hsm hbij hP (α := 0) (β := 1)
    le_rfl one_pos (by norm_num)
  refine ⟨⟨F 0, hF 0⟩, fun p => ?_, hFo 0⟩
  change F 0 (e p) = _
  rw [hFe, rotation_rescaleAngle_zero]

/-- The twist of a sub-annulus is isotopic to the twist of the annulus: if `f` in
`Surface.diffeoGroup o P` is the twist of the embedded annulus `e`, some `f'` in the same
mapping class is the twist of the embedded annulus `e ∘ rescale α β`. -/
theorem exists_twist_rescale (o : Manifold.Orientation I S) {P : Set S}
    {e : Circle × Icc (0 : ℝ) 1 → S} (he : Injective e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p))
    (hP : Disjoint (range e) P) {f : diffeoGroup o P}
    (hfe : ∀ p, (f : S ≃ₜ S) (e p) = e (AnnulusTwist.twist 1 p))
    (hfo : ∀ x, x ∉ range e → (f : S ≃ₜ S) x = x)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α + β ≤ 1) :
    ∃ f' : diffeoGroup o P,
      (∀ p, (f' : S ≃ₜ S) (e (rescale α β p)) = e (rescale α β (AnnulusTwist.twist 1 p))) ∧
      (∀ x, x ∉ range (e ∘ rescale α β) → (f' : S ≃ₜ S) x = x) ∧
      (QuotientGroup.mk f' : Mod o P) = QuotientGroup.mk f := by
  obtain ⟨F, hF, hFs, hFe, hFo⟩ := exists_rescale_family o he hsm hbij hP hα hβ hαβ
  have h0 : F 0 = f := by
    refine Homeomorph.ext fun x => ?_
    by_cases hx : x ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      rw [hFe, rotation_rescaleAngle_zero, hfe]
    · rw [hFo 0 x hx, hfo x hx]
  refine ⟨⟨F 1, hF 1⟩, fun p => ?_, fun x hx => ?_, ?_⟩
  · change F 1 (e (rescale α β p)) = _
    rw [hFe, rotation_rescaleAngle_one hα hβ hαβ]
  · change F 1 x = x
    by_cases hr : x ∈ range e
    · obtain ⟨q, rfl⟩ := hr
      rw [hFe, rotation_rescaleAngle_one_of_notMem hβ fun ⟨p, hp⟩ => hx ⟨p, congrArg e hp⟩]
    · exact hFo 1 x hr
  · exact (Mod.mk_eq_mk_iff.2 ⟨F, hF, hFs, h0, rfl⟩).symm

end Annulus

end Surface.AnnulusExtension
