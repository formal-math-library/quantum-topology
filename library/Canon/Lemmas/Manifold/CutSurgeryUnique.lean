/-
The result of a surgery along a cut is unique up to diffeomorphism, and unused values play no
role.
-/
import Canon.Manifold.CutSurgery
import Canon.Lemmas.Manifold.CutSurgery

/-!
# Uniqueness of the result of a surgery along a cut

Two manifolds obtained from `M` by surgery along the same bicollar with the same gluing map are
diffeomorphic, by a diffeomorphism that matches the two inclusions of the complement of the cut
and the two collar maps.

## Main results

* `Manifold.contMDiffAt_of_eventually_comp_eq`: a map `g` is smooth at `a x` if `a` is a local
  diffeomorphism at `x` and `g ∘ a` agrees near `x` with a map that is smooth at `x`.
* `Manifold.IsCutSurgery.boundarylessManifold`: the result of a surgery has no boundary.
* `Manifold.IsCutSurgery.congr`: the values of the bicollar outside the closed collar, of the
  inclusion on the cut and of the collar map outside the open collar play no role.
* `Manifold.IsCutSurgery.exists_diffeomorph`: uniqueness of the result of a surgery.
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace Manifold

section LocalDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ H₁ E₂ H₂ E₃ H₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [TopologicalSpace H₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [TopologicalSpace H₂]
  [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃] [TopologicalSpace H₃]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁} {I₂ : ModelWithCorners 𝕜 E₂ H₂} {I₃ : ModelWithCorners 𝕜 E₃ H₃}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₁ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H₂ P]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H₃ Q] {n : WithTop ℕ∞}

/-- Let `a` be a local diffeomorphism at `x`.  A map `g` such that `g ∘ a` agrees near `x` with a
map `b` that is smooth at `x` is smooth at `a x`. -/
theorem contMDiffAt_of_eventually_comp_eq {a : N → P} {b : N → Q} {g : P → Q} {x : N}
    (ha : IsLocalDiffeomorphAt I₁ I₂ n a x) (hb : ContMDiffAt I₁ I₃ n b x)
    (hg : ∀ᶠ y in 𝓝 x, g (a y) = b y) : ContMDiffAt I₂ I₃ n g (a x) := by
  obtain ⟨Θ, hx, hΘ⟩ := ha
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hg
  have hax : a x = Θ x := hΘ hx
  have hsymm : Θ.symm (Θ x) = x := Θ.left_inv hx
  have hcont : ContinuousOn Θ.symm Θ.target := Θ.contMDiffOn_invFun.continuousOn
  have hW : IsOpen (Θ.target ∩ Θ.symm ⁻¹' (Θ.source ∩ V)) :=
    hcont.isOpen_inter_preimage Θ.open_target (Θ.open_source.inter hVo)
  have hmem : Θ x ∈ Θ.target ∩ Θ.symm ⁻¹' (Θ.source ∩ V) :=
    ⟨Θ.map_source hx, by rw [mem_preimage, hsymm]; exact ⟨hx, hxV⟩⟩
  have hEq : g =ᶠ[𝓝 (Θ x)] b ∘ Θ.symm := by
    filter_upwards [hW.mem_nhds hmem] with m hm
    have h1 : Θ (Θ.symm m) = m := Θ.right_inv hm.1
    have h2 : a (Θ.symm m) = m := (hΘ hm.2.1).trans h1
    calc g m = g (a (Θ.symm m)) := by rw [h2]
      _ = b (Θ.symm m) := hV _ hm.2.2
  rw [hax]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hEq
  have h3 : ContMDiffAt I₂ I₁ n Θ.symm (Θ x) :=
    (Θ.contMDiffOn_invFun (Θ x) (Θ.map_source hx)).contMDiffAt
      (Θ.open_target.mem_nhds (Θ.map_source hx))
  exact ContMDiffAt.comp (Θ x) (by rw [hsymm]; exact hb) h3

end LocalDiffeomorph

section Unique

variable {EM HM EE HE : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
  {I : ModelWithCorners ℝ EM HM} {J : ModelWithCorners ℝ EE HE}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {E : Type*} [TopologicalSpace E] [ChartedSpace HE E] {c : E × ℝ → M}

/-- A bicollar maps no point of the closed collar outside `S × {0}` into the image of
`S × {0}`. -/
theorem IsBicollar.notMem_image_zero (hc : IsBicollar I J c) {S : Set E} {q : E × ℝ}
    (hq : q ∈ (univ : Set E) ×ˢ Icc (-1 : ℝ) 1) (hqS : q ∉ S ×ˢ ({0} : Set ℝ)) :
    c q ∉ c '' (S ×ˢ ({0} : Set ℝ)) := by
  rintro ⟨q', hq', h⟩
  have h0 : q'.2 = 0 := hq'.2
  have h1 : q' = q := hc.injOn ⟨mem_univ _, by rw [h0]; constructor <;> norm_num⟩ hq h
  exact hqS (h1 ▸ hq')

variable [IsManifold J ∞ E]

/-- A map that agrees with a bicollar on the closed collar is a bicollar. -/
theorem IsBicollar.congr (hc : IsBicollar I J c) {c' : E × ℝ → M}
    (h : EqOn c' c ((univ : Set E) ×ˢ Icc (-1 : ℝ) 1)) : IsBicollar I J c' := by
  have hO : IsOpen (J.interior E ×ˢ Ioo (-1 : ℝ) 1) :=
    (J.isOpen_interior (n := ∞) (by simp)).prod isOpen_Ioo
  have hsub : J.interior E ×ˢ Ioo (-1 : ℝ) 1 ⊆ (univ : Set E) ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono (subset_univ _) Ioo_subset_Icc_self
  refine ⟨hc.1.congr h, fun p hp => ?_, ?_, fun p => ?_⟩
  · rw [mfderivWithin_congr h (h hp)]
    exact hc.2.1 p hp
  · have h1 : ((univ : Set E) ×ˢ Icc (-1 : ℝ) 1).domRestrict c' =
        ((univ : Set E) ×ˢ Icc (-1 : ℝ) 1).domRestrict c :=
      funext fun q => h q.2
    rw [h1]
    exact hc.2.2.1
  · exact (hc.2.2.2 p).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hO.mem_nhds p.2) fun q hq => h (hsub hq))

variable [IsManifold I ∞ M] [BoundarylessManifold I M] {f : Diffeomorph J J E E ∞}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace HM M₁] [IsManifold I ∞ M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace HM M₂] [IsManifold I ∞ M₂]
  {ι₁ : M → M₁} {φ₁ : E × ℝ → M₁} {ι₂ : M → M₂} {φ₂ : E × ℝ → M₂}

/-- The copy of the support of the gluing map lies in the open collar. -/
theorem IsCutSurgery.support_prod_subset (h : IsCutSurgery I J c f ι₁ φ₁) :
    movedSupport f ×ˢ ({0} : Set ℝ) ⊆ J.interior E ×ˢ Ioo (-1 : ℝ) 1 :=
  prod_mono h.support_subset_interior (singleton_subset_iff.2 ⟨by norm_num, by norm_num⟩)

/-- Every point of the result of a surgery is the image of a point off the cut under the
inclusion or the image of a point of the support of the gluing map under the collar map. -/
theorem IsCutSurgery.mem_image_or (h : IsCutSurgery I J c f ι₁ φ₁) (m : M₁) :
    m ∈ ι₁ '' (c '' (movedSupport f ×ˢ ({0} : Set ℝ)))ᶜ ∨
      m ∈ φ₁ '' (movedSupport f ×ˢ ({0} : Set ℝ)) := by
  have h1 : ι₁ '' (c '' (movedSupport f ×ˢ ({0} : Set ℝ)))ᶜ ∪
      φ₁ '' (movedSupport f ×ˢ ({0} : Set ℝ)) = univ := h.2.2.2.2.2.2.2.2.2.sup_eq_top
  exact (mem_union _ _ _).1 (h1 ▸ mem_univ m)

/-- The result of a surgery has no boundary. -/
theorem IsCutSurgery.boundarylessManifold (h : IsCutSurgery I J c f ι₁ φ₁) :
    BoundarylessManifold I M₁ := by
  refine ⟨fun m => ?_⟩
  rcases h.mem_image_or m with ⟨y, hy, rfl⟩ | ⟨p, hp, rfl⟩
  · exact ((h.2.2.1 ⟨y, hy⟩).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  · have hp' := h.support_prod_subset hp
    have hint : p ∈ (J.prod 𝓘(ℝ)).interior (E × ℝ) := by
      rw [ModelWithCorners.interior_prod, ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ))]
      exact ⟨hp'.1, mem_univ _⟩
    exact ((h.2.2.2.2.1 ⟨p, hp'⟩).isInteriorPoint_iff (by simp)).1 hint

/-- The values of the bicollar outside the closed collar, of the inclusion on the cut and of
the collar map outside the open collar play no role in a surgery. -/
theorem IsCutSurgery.congr (h : IsCutSurgery I J c f ι₁ φ₁) {c' : E × ℝ → M} {ι' : M → M₁}
    {φ' : E × ℝ → M₁} (hc : EqOn c' c ((univ : Set E) ×ˢ Icc (-1 : ℝ) 1))
    (hι : EqOn ι' ι₁ (c '' (movedSupport f ×ˢ ({0} : Set ℝ)))ᶜ)
    (hφ : EqOn φ' φ₁ (J.interior E ×ˢ Ioo (-1 : ℝ) 1)) : IsCutSurgery I J c' f ι' φ' := by
  have hT := h.support_prod_subset
  have hU : IsOpen (c '' (movedSupport f ×ˢ ({0} : Set ℝ)))ᶜ :=
    h.isClosed_image_support.isOpen_compl
  have hO : IsOpen (J.interior E ×ˢ Ioo (-1 : ℝ) 1) :=
    (J.isOpen_interior (n := ∞) (by simp)).prod isOpen_Ioo
  have hsub : J.interior E ×ˢ Ioo (-1 : ℝ) 1 ⊆ (univ : Set E) ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono (subset_univ _) Ioo_subset_Icc_self
  have hcut : c' '' (movedSupport f ×ˢ ({0} : Set ℝ)) = c '' (movedSupport f ×ˢ ({0} : Set ℝ)) :=
    image_congr fun q hq => hc (hsub (hT hq))
  obtain ⟨hb, hf, hιl, hιi, hφl, hφi, hneg, hzero, hpos, hcompl⟩ := h
  refine ⟨hb.congr hc, hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcut]
    intro y
    exact (hιl y).congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds y.2) hι)
  · rw [hcut]
    exact hιi.congr hι.symm
  · intro p
    exact (hφl p).congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds p.2) hφ)
  · exact hφi.congr hφ.symm
  · intro x hx t ht
    have hq : (x, t) ∈ (univ : Set E) ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨mem_univ _, ht.1.le, (ht.2.trans zero_lt_one).le⟩
    have hq' : (x, t) ∈ J.interior E ×ˢ Ioo (-1 : ℝ) 1 := ⟨hx, ht.1, ht.2.trans zero_lt_one⟩
    have hn : c (x, t) ∉ c '' (movedSupport f ×ˢ ({0} : Set ℝ)) :=
      hb.notMem_image_zero hq fun h0 => ht.2.ne h0.2
    rw [hφ hq', hc hq, hι hn, hneg x hx t ht]
  · intro x hx hxK
    have hq : (x, (0 : ℝ)) ∈ (univ : Set E) ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨mem_univ _, by norm_num, by norm_num⟩
    have hq' : (x, (0 : ℝ)) ∈ J.interior E ×ˢ Ioo (-1 : ℝ) 1 :=
      ⟨hx, by norm_num, by norm_num⟩
    have hn : c (x, 0) ∉ c '' (movedSupport f ×ˢ ({0} : Set ℝ)) :=
      hb.notMem_image_zero hq fun h0 => hxK h0.1
    rw [hφ hq', hc hq, hι hn, hzero x hx hxK]
  · intro x hx t ht
    have hq : (f x, t) ∈ (univ : Set E) ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨mem_univ _, (neg_one_lt_zero.trans ht.1).le, ht.2.le⟩
    have hq' : (x, t) ∈ J.interior E ×ˢ Ioo (-1 : ℝ) 1 := ⟨hx, neg_one_lt_zero.trans ht.1, ht.2⟩
    have hn : c (f x, t) ∉ c '' (movedSupport f ×ˢ ({0} : Set ℝ)) :=
      hb.notMem_image_zero hq fun h0 => ht.1.ne' h0.2
    rw [hφ hq', hc hq, hι hn, hpos x hx t ht]
  · have h1 : ι' '' (c '' (movedSupport f ×ˢ ({0} : Set ℝ)))ᶜ =
        ι₁ '' (c '' (movedSupport f ×ˢ ({0} : Set ℝ)))ᶜ :=
      image_congr hι
    have h2 : φ' '' (movedSupport f ×ˢ ({0} : Set ℝ)) = φ₁ '' (movedSupport f ×ˢ ({0} : Set ℝ)) :=
      image_congr fun q hq => hφ (hT hq)
    rw [hcut, h1, h2]
    exact hcompl

/-- Between two results of the same surgery there is a map that matches the inclusions of the
complement of the cut and the collar maps. -/
theorem IsCutSurgery.exists_map (h₁ : IsCutSurgery I J c f ι₁ φ₁)
    (h₂ : IsCutSurgery I J c f ι₂ φ₂) :
    ∃ g : M₁ → M₂, (∀ y ∉ c '' (movedSupport f ×ˢ ({0} : Set ℝ)), g (ι₁ y) = ι₂ y) ∧
      ∀ p ∈ J.interior E ×ˢ Ioo (-1 : ℝ) 1, g (φ₁ p) = φ₂ p := by
  have hT := h₁.support_prod_subset
  have hmem := h₁.mem_image_or
  obtain ⟨hc, -, -, hι, -, hφ, hneg, hzero, hpos, hcompl⟩ := h₁
  obtain ⟨-, -, -, -, -, -, hneg₂, hzero₂, hpos₂, -⟩ := h₂
  have key : ∀ m : M₁, ∃ m' : M₂,
      (∀ y ∉ c '' (movedSupport f ×ˢ ({0} : Set ℝ)), ι₁ y = m → m' = ι₂ y) ∧
      ∀ p ∈ movedSupport f ×ˢ ({0} : Set ℝ), φ₁ p = m → m' = φ₂ p := by
    intro m
    rcases hmem m with ⟨y₀, hy₀, rfl⟩ | ⟨p₀, hp₀, rfl⟩
    · refine ⟨ι₂ y₀, fun y hy hyy => by rw [hι hy hy₀ hyy], fun p hp hpp => ?_⟩
      exact (disjoint_left.1 hcompl.disjoint ⟨y₀, hy₀, rfl⟩ ⟨p, hp, hpp⟩).elim
    · refine ⟨φ₂ p₀, fun y hy hyy => ?_, fun p hp hpp => by rw [hφ (hT hp) (hT hp₀) hpp]⟩
      exact (disjoint_left.1 hcompl.disjoint ⟨y, hy, hyy⟩ ⟨p₀, hp₀, rfl⟩).elim
  choose g hg1 hg2 using key
  refine ⟨g, fun y hy => hg1 _ y hy rfl, ?_⟩
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have hx' : x ∈ J.interior E := hx
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ht
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hq : c (x, t) ∉ c '' (movedSupport f ×ˢ ({0} : Set ℝ)) :=
      hc.notMem_image_zero ⟨mem_univ _, ht'.1.le, ht'.2.le⟩ fun hq => ht0.ne hq.2
    rw [hneg x hx' t ⟨ht'.1, ht0⟩, hneg₂ x hx' t ⟨ht'.1, ht0⟩]
    exact hg1 _ _ hq rfl
  · by_cases hxK : x ∈ movedSupport f
    · exact hg2 _ (x, 0) ⟨hxK, rfl⟩ rfl
    · have hq : c (x, 0) ∉ c '' (movedSupport f ×ˢ ({0} : Set ℝ)) :=
        hc.notMem_image_zero ⟨mem_univ _, by norm_num, by norm_num⟩ fun hq => hxK hq.1
      rw [hzero x hx' hxK, hzero₂ x hx' hxK]
      exact hg1 _ _ hq rfl
  · have hq : c (f x, t) ∉ c '' (movedSupport f ×ˢ ({0} : Set ℝ)) :=
      hc.notMem_image_zero ⟨mem_univ _, ht'.1.le, ht'.2.le⟩ fun hq => ht0.ne' hq.2
    rw [hpos x hx' t ⟨ht0, ht'.2⟩, hpos₂ x hx' t ⟨ht0, ht'.2⟩]
    exact hg1 _ _ hq rfl

/-- A map between two results of the same surgery that matches the inclusions of the complement
of the cut and the collar maps is smooth. -/
theorem IsCutSurgery.contMDiff_of_map (h₁ : IsCutSurgery I J c f ι₁ φ₁)
    (h₂ : IsCutSurgery I J c f ι₂ φ₂) {g : M₁ → M₂}
    (hgι : ∀ y ∉ c '' (movedSupport f ×ˢ ({0} : Set ℝ)), g (ι₁ y) = ι₂ y)
    (hgφ : ∀ p ∈ J.interior E ×ˢ Ioo (-1 : ℝ) 1, g (φ₁ p) = φ₂ p) : ContMDiff I I ∞ g := by
  intro m
  have hU : IsOpen (c '' (movedSupport f ×ˢ ({0} : Set ℝ)))ᶜ :=
    h₁.isClosed_image_support.isOpen_compl
  have hO : IsOpen (J.interior E ×ˢ Ioo (-1 : ℝ) 1) :=
    (J.isOpen_interior (n := ∞) (by simp)).prod isOpen_Ioo
  have hT := h₁.support_prod_subset
  rcases h₁.mem_image_or m with ⟨y, hy, rfl⟩ | ⟨p, hp, rfl⟩
  · exact contMDiffAt_of_eventually_comp_eq (h₁.2.2.1 ⟨y, hy⟩) (h₂.2.2.1 ⟨y, hy⟩).contMDiffAt
      (Filter.eventually_of_mem (hU.mem_nhds hy) hgι)
  · exact contMDiffAt_of_eventually_comp_eq (h₁.2.2.2.2.1 ⟨p, hT hp⟩)
      (h₂.2.2.2.2.1 ⟨p, hT hp⟩).contMDiffAt (Filter.eventually_of_mem (hO.mem_nhds (hT hp)) hgφ)

/-- **Uniqueness of the result of a surgery.** Two manifolds obtained from `M` by surgery along
the same bicollar with the same gluing map are diffeomorphic, by a diffeomorphism that matches
the inclusions of the complement of the cut and the collar maps. -/
theorem IsCutSurgery.exists_diffeomorph (h₁ : IsCutSurgery I J c f ι₁ φ₁)
    (h₂ : IsCutSurgery I J c f ι₂ φ₂) :
    ∃ Ψ : Diffeomorph I I M₁ M₂ ∞,
      (∀ y ∉ c '' (movedSupport f ×ˢ ({0} : Set ℝ)), Ψ (ι₁ y) = ι₂ y) ∧
      ∀ p ∈ J.interior E ×ˢ Ioo (-1 : ℝ) 1, Ψ (φ₁ p) = φ₂ p := by
  obtain ⟨g, hgι, hgφ⟩ := h₁.exists_map h₂
  obtain ⟨g', hgι', hgφ'⟩ := h₂.exists_map h₁
  have hT := h₁.support_prod_subset
  have hleft : LeftInverse g' g := by
    intro m
    rcases h₁.mem_image_or m with ⟨y, hy, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [hgι y hy, hgι' y hy]
    · rw [hgφ p (hT hp), hgφ' p (hT hp)]
  have hright : RightInverse g' g := by
    intro m
    rcases h₂.mem_image_or m with ⟨y, hy, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [hgι' y hy, hgι y hy]
    · rw [hgφ' p (hT hp), hgφ p (hT hp)]
  exact ⟨{ toEquiv := ⟨g, g', hleft, hright⟩
           contMDiff_toFun := h₁.contMDiff_of_map h₂ hgι hgφ
           contMDiff_invFun := h₂.contMDiff_of_map h₁ hgι' hgφ' }, hgι, hgφ⟩

end Unique

end Manifold
