import Canon.Lemmas.SingularHomology.CoverSquareIso

/-!
# Arcs from the boundary have acyclic complement

Let `X` be a Hausdorff space with a set `Bd` of *boundary points*, such as a manifold with
boundary: the complement of every boundary point is acyclic, and near every point the points
outside `Bd` lie in one chart with values in a Hausdorff space `S'` in which the complement of
every point is acyclic, such as a sphere.  This file proves that the complement of an arc which
starts on `Bd` and does not meet it again is acyclic
(`SingularHomology.isAcyclic_compl_range_of_mem_boundary`).  In a manifold with boundary the arc
can be pushed out through the boundary; the proof needs no such isotopy, only the Mayer–Vietoris
sequence and compact supports.

## Main results

* `SingularHomology.bijective_incl_compl_of_chart`: the chart lemma.  For compact subsets
  `C₀ ⊆ C₁` of the source of a chart whose images have acyclic complements in `S'`, the inclusion
  of the complement of `C₁` into the complement of `C₀` is bijective on homology.
* `SingularHomology.bijective_incl_compl_union_of_chart`: adding to a closed set `C` a compact
  subset `C'` of a chart, when the images of `C'` and of `C ∩ C'` have acyclic complements in
  `S'`, does not change the homology of the complement.
* `SingularHomology.bijective_incl_compl_image_Icc`: shortening an arc inside a chart does not
  change the homology of its complement.
* `SingularHomology.isAcyclic_compl_image_Icc_zero`: the first piece of an arc which starts at a
  point with acyclic complement.
* `SingularHomology.isAcyclic_compl_range_of_mem_boundary`: arcs from the boundary.
-/

universe w v t

open CategoryTheory Limits AlgebraicTopology Set
open scoped unitInterval Topology

namespace SingularHomology

section Chart

variable {X S' : Type w} [TopologicalSpace X] [TopologicalSpace S'] {R : Type v} [CommRing R]
  (M : ModuleCat.{max w t} R)

/-- Replacing the two sets of an inclusion by equal sets does not change whether the inclusion is
bijective on homology. -/
theorem bijective_incl_congr {W₀ W₁ W₀' W₁' : Set X} (h : W₀ ⊆ W₁) (h' : W₀' ⊆ W₁')
    (e₀ : W₀ = W₀') (e₁ : W₁ = W₁') (k : ℕ) :
    Function.Bijective (subspaceHomologyIncl M h k) ↔
      Function.Bijective (subspaceHomologyIncl M h' k) := by
  subst e₀ e₁
  rfl

/-- A partial homeomorphism identifies the map induced on homology by an inclusion of subsets of
its source with the map induced by the inclusion of their images. -/
theorem bijective_incl_iff_of_image_eq (e : OpenPartialHomeomorph X S') {W₀ W₁ : Set X}
    {W₀' W₁' : Set S'} (h : W₀ ⊆ W₁) (h' : W₀' ⊆ W₁') (h₁ : W₁ ⊆ e.source)
    (e₀ : e '' W₀ = W₀') (e₁ : e '' W₁ = W₁') (k : ℕ) :
    Function.Bijective (subspaceHomologyIncl M h' k) ↔
      Function.Bijective (subspaceHomologyIncl M h k) := by
  let φ₀ : TopCat.of ↥W₀ ≅ TopCat.of ↥W₀' :=
    TopCat.isoOfHomeo (e.homeomorphOfImageSubsetSource (h.trans h₁) e₀)
  let φ₁ : TopCat.of ↥W₁ ≅ TopCat.of ↥W₁' :=
    TopCat.isoOfHomeo (e.homeomorphOfImageSubsetSource h₁ e₁)
  let F : TopCat.{w} ⥤ ModuleCat.{max w t} R :=
    (singularHomologyFunctor (ModuleCat.{max w t} R) k).obj M
  have hsq : subspaceInclusion h ≫ φ₁.hom = φ₀.hom ≫ subspaceInclusion h' := rfl
  have hF : F.map (subspaceInclusion h) ≫ F.map φ₁.hom =
      F.map φ₀.hom ≫ F.map (subspaceInclusion h') := by
    rw [← F.map_comp, ← F.map_comp, hsq]
  have b₀ : Function.Bijective (F.map φ₀.hom).hom := ConcreteCategory.bijective_of_isIso _
  have b₁ : Function.Bijective (F.map φ₁.hom).hom := ConcreteCategory.bijective_of_isIso _
  have hc : (F.map φ₁.hom).hom ∘ subspaceHomologyIncl M h k =
      subspaceHomologyIncl M h' k ∘ (F.map φ₀.hom).hom := by
    funext x
    exact congrArg (fun ψ => ψ.hom x) hF
  constructor
  · intro hb
    have hb' : Function.Bijective ((F.map φ₁.hom).hom ∘ subspaceHomologyIncl M h k) :=
      hc ▸ hb.comp b₀
    exact (Function.Bijective.of_comp_iff' b₁ _).1 hb'
  · intro hb
    have hb' : Function.Bijective (subspaceHomologyIncl M h' k ∘ (F.map φ₀.hom).hom) :=
      hc ▸ b₁.comp hb
    exact (Function.Bijective.of_comp_iff _ b₀).1 hb'

/-- The image under a partial homeomorphism of the part of its source outside a subset of the
source. -/
theorem _root_.OpenPartialHomeomorph.image_source_diff (e : OpenPartialHomeomorph X S')
    {C : Set X} (hC : C ⊆ e.source) : e '' (e.source \ C) = e.target \ e '' C := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxC⟩, rfl⟩
    refine ⟨e.map_source hx, ?_⟩
    rintro ⟨x', hx', hxx'⟩
    exact hxC (e.injOn hx (hC hx') hxx'.symm ▸ hx')
  · rintro ⟨hy, hyC⟩
    exact ⟨e.symm y, ⟨e.map_target hy, fun h => hyC ⟨_, h, e.right_inv hy⟩⟩, e.right_inv hy⟩

variable [T2Space X] [T2Space S']

/-- **Chart lemma.**  Let `C₀ ⊆ C₁` be compact subsets of the source of a partial homeomorphism
`e` from a Hausdorff space `X` to a Hausdorff space `S'`, such as a chart with values in a sphere.
If the complements of the images of `C₀` and of `C₁` in `S'` are acyclic, the inclusion of the
complement of `C₁` into the complement of `C₀`, in `X`, is bijective on homology in all
degrees. -/
theorem bijective_incl_compl_of_chart (e : OpenPartialHomeomorph X S') {C₀ C₁ : Set X}
    (h : C₀ ⊆ C₁) (h₁ : C₁ ⊆ e.source) (hC₀ : IsCompact C₀) (hC₁ : IsCompact C₁)
    (a₀ : IsAcyclic M (e '' C₀)ᶜ) (a₁ : IsAcyclic M (e '' C₁)ᶜ) (k : ℕ) :
    Function.Bijective (subspaceHomologyIncl M (compl_subset_compl.2 h) k) := by
  have hK₀ : IsClosed (e '' C₀) :=
    (hC₀.image_of_continuousOn (e.continuousOn.mono (h.trans h₁))).isClosed
  have hK₁ : IsClosed (e '' C₁) :=
    (hC₁.image_of_continuousOn (e.continuousOn.mono h₁)).isClosed
  have hsub : e '' C₁ ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (h₁ hx)
  -- the square in `S'`
  have sq' : IsCoverSquare (e.target \ e '' C₁) (e.target \ e '' C₀) (e '' C₁)ᶜ (e '' C₀)ᶜ := by
    refine ⟨e.open_target.sdiff hK₀, hK₁.isOpen_compl, ?_, ?_⟩
    · ext y
      simp only [mem_inter_iff, mem_sdiff, mem_compl_iff]
      exact ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, fun h0 => hy.2 (image_mono h h0)⟩, hy.2⟩⟩
    · ext y
      simp only [mem_union, mem_sdiff, mem_compl_iff]
      constructor
      · rintro (hy | hy)
        · exact hy.2
        · exact fun h0 => hy (image_mono h h0)
      · intro hy
        by_cases hy₁ : y ∈ e '' C₁
        · exact Or.inl ⟨hsub hy₁, hy⟩
        · exact Or.inr hy₁
  have b' := sq'.bijective_incl_subset_left M
    (fun k => bijective_incl_of_isAcyclic M sq'.right_subset a₁ a₀ k)
  -- the square in `X`
  have hX₀ : IsClosed C₀ := hC₀.isClosed
  have hX₁ : IsClosed C₁ := hC₁.isClosed
  have sq : IsCoverSquare (e.source \ C₁) C₁ᶜ (e.source \ C₀) C₀ᶜ := by
    refine ⟨hX₁.isOpen_compl, e.open_source.sdiff hX₀, ?_, ?_⟩
    · ext x
      simp only [mem_inter_iff, mem_sdiff, mem_compl_iff]
      exact ⟨fun hx => ⟨hx.2.1, hx.1⟩, fun hx => ⟨hx.2, hx.1, fun h0 => hx.2 (h h0)⟩⟩
    · ext x
      simp only [mem_union, mem_sdiff, mem_compl_iff]
      constructor
      · rintro (hx | hx)
        · exact fun h0 => hx (h h0)
        · exact hx.2
      · intro hx
        by_cases hx₁ : x ∈ C₁
        · exact Or.inr ⟨h₁ hx₁, hx⟩
        · exact Or.inl hx₁
  refine sq.bijective_incl_left_subset M (fun k => ?_) k
  exact (bijective_incl_iff_of_image_eq M e sq.subset_right sq'.subset_left sdiff_subset
    (e.image_source_diff h₁) (e.image_source_diff (h.trans h₁)) k).1 (b' k)

/-- Let `C` be a closed subset of a Hausdorff space `X`, and let `C'` be a compact subset of the
source of a partial homeomorphism `e` to a Hausdorff space `S'` such that the complements of the
images of `C'` and of `C ∩ C'` in `S'` are acyclic.  Then the inclusion of the complement of
`C ∪ C'` into the complement of `C` is bijective on homology in all degrees. -/
theorem bijective_incl_compl_union_of_chart (e : OpenPartialHomeomorph X S') {C C' : Set X}
    (hC : IsClosed C) (hC' : IsCompact C') (h' : C' ⊆ e.source)
    (a₀ : IsAcyclic M (e '' (C ∩ C'))ᶜ) (a₁ : IsAcyclic M (e '' C')ᶜ) (k : ℕ) :
    Function.Bijective (subspaceHomologyIncl M
      (compl_subset_compl.2 (subset_union_left : C ⊆ C ∪ C')) k) := by
  have sq : IsCoverSquare (C ∪ C')ᶜ Cᶜ C'ᶜ (C ∩ C')ᶜ :=
    ⟨hC.isOpen_compl, hC'.isClosed.isOpen_compl, (compl_union C C').symm,
      (compl_inter C C').symm⟩
  exact sq.bijective_incl_subset_left M
    (fun k => bijective_incl_compl_of_chart M e inter_subset_right h'
      (hC'.inter_left hC) hC' a₀ a₁ k) k

end Chart

section Arc

variable {X S' : Type w} [TopologicalSpace X] [TopologicalSpace S'] [T2Space X] [T2Space S']
  {R : Type v} [CommRing R] (M : ModuleCat.{max w t} R)

/-- A closed subinterval of the unit interval which is not a point is homeomorphic to the
one-dimensional cube. -/
theorem _root_.unitInterval.nonempty_homeomorph_Icc {a b : I} (hab : a < b) :
    Nonempty (↥(Icc a b) ≃ₜ (Fin 1 → I)) := by
  let φ : ↥(Icc a b) ≃ₜ ↥(Icc (a : ℝ) (b : ℝ)) :=
    { toFun := fun x => ⟨x.1.1, x.2.1, x.2.2⟩
      invFun := fun y => ⟨⟨y.1, a.2.1.trans y.2.1, y.2.2.trans b.2.2⟩, y.2.1, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨(φ.trans (iccHomeoI (a : ℝ) (b : ℝ) hab)).trans (Homeomorph.funUnique (Fin 1) I).symm⟩

variable [Nontrivial M]

/-- In a Hausdorff space in which the complement of every point is acyclic, the complement of
the image of a closed subinterval of the unit interval under a map which is continuous and
injective on it is acyclic. -/
theorem isAcyclic_compl_image_Icc (hS' : ∀ y : S', IsAcyclic M ({y}ᶜ : Set S')) (f : I → S')
    {a b : I} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hinj : InjOn f (Icc a b)) :
    IsAcyclic M (f '' Icc a b)ᶜ := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [Icc_self, image_singleton]
    exact hS' _
  · obtain ⟨φ⟩ := unitInterval.nonempty_homeomorph_Icc hab
    have hr : range (⟨(Icc a b).domRestrict f, hf.domRestrict⟩ : C(↥(Icc a b), S')) =
        f '' Icc a b := range_domRestrict f _
    rw [← hr]
    exact isAcyclic_compl_range_of_homeomorph_cube M hS' φ _ hinj.injective

/-- **Removing the end of an arc inside a chart.**  Let `g` be an injective path in a Hausdorff
space `X` and let `t ≤ T` be parameters such that `g` maps `[t, T]` into the source of a partial
homeomorphism to a Hausdorff space in which the complement of every point is acyclic.  Then the
inclusion of the complement of `g [0, T]` into the complement of `g [0, t]` is bijective on
homology in all degrees. -/
theorem bijective_incl_compl_image_Icc (hS' : ∀ y : S', IsAcyclic M ({y}ᶜ : Set S'))
    (e : OpenPartialHomeomorph X S') (g : C(I, X)) (hg : Function.Injective g) {t T : I}
    (htT : t ≤ T) (hsrc : g '' Icc t T ⊆ e.source) (k : ℕ) :
    Function.Bijective (subspaceHomologyIncl M
      (compl_subset_compl.2 (image_mono (Icc_subset_Icc_right htT)) :
        (g '' Icc 0 T)ᶜ ⊆ (g '' Icc 0 t)ᶜ) k) := by
  have hU : g '' Icc 0 t ∪ g '' Icc t T = g '' Icc 0 T := by
    rw [← image_union, Icc_union_Icc_eq_Icc unitInterval.nonneg' htT]
  have hI : g '' Icc 0 t ∩ g '' Icc t T = {g t} := by
    rw [← image_inter hg, Icc_inter_Icc_eq_singleton unitInterval.nonneg' htT, image_singleton]
  have hmaps : MapsTo g (Icc t T) e.source := fun s hs => hsrc ⟨s, hs, rfl⟩
  have a₀ : IsAcyclic M (e '' (g '' Icc 0 t ∩ g '' Icc t T))ᶜ := by
    rw [hI, image_singleton]
    exact hS' _
  have a₁ : IsAcyclic M (e '' (g '' Icc t T))ᶜ := by
    rw [image_image]
    exact isAcyclic_compl_image_Icc M hS' (fun s => e (g s)) htT
      (e.continuousOn.comp g.continuous.continuousOn hmaps) (e.injOn.comp hg.injOn hmaps)
  have hb := bijective_incl_compl_union_of_chart M e (isCompact_Icc.image g.continuous).isClosed
    (isCompact_Icc.image g.continuous) hsrc a₀ a₁ k
  exact (bijective_incl_congr M _ _ (congrArg compl hU) rfl k).1 hb

/-- **The first piece of an arc from the boundary.**  Let `g` be an injective path in a Hausdorff
space `X` such that the complement of its origin is acyclic, and suppose that `g` maps `(0, T]`,
with `0 < T`, into the source of a partial homeomorphism to a Hausdorff space in which the
complement of every point is acyclic.  Then the complement of `g [0, T]` is acyclic. -/
theorem isAcyclic_compl_image_Icc_zero (hS' : ∀ y : S', IsAcyclic M ({y}ᶜ : Set S'))
    (e : OpenPartialHomeomorph X S') (g : C(I, X)) (hg : Function.Injective g)
    (h0 : IsAcyclic M ({g 0}ᶜ : Set X)) {T : I} (hT : 0 < T) (hsrc : g '' Ioc 0 T ⊆ e.source) :
    IsAcyclic M (g '' Icc 0 T)ᶜ := by
  let U : {t : I // 0 < t ∧ t ≤ T} → Set X := fun t => (g '' Icc 0 t.1)ᶜ
  have hUopen : ∀ t, IsOpen (U t) := fun t =>
    (isCompact_Icc.image g.continuous).isClosed.isOpen_compl
  have hUanti : ∀ t t' : {t : I // 0 < t ∧ t ≤ T}, t.1 ≤ t'.1 → U t' ⊆ U t := fun t t' h =>
    compl_subset_compl.2 (image_mono (Icc_subset_Icc_right h))
  have hdir : Directed (· ⊆ ·) U := by
    intro t t'
    rcases le_total t.1 t'.1 with h | h
    · exact ⟨t, subset_rfl, hUanti t t' h⟩
    · exact ⟨t', hUanti t' t h, subset_rfl⟩
  have hUnion : ⋃ t, U t = {g 0}ᶜ := by
    ext x
    simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨t, ht⟩ rfl
      exact ht ⟨0, ⟨le_rfl, t.2.1.le⟩, rfl⟩
    · intro hx
      by_cases hxT : x ∈ g '' Icc 0 T
      · obtain ⟨s, hs, rfl⟩ := hxT
        have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h => hx (h ▸ rfl)
        have hs0' : (0 : ℝ) < s := hs0
        let s' : I := ⟨s / 2, by linarith, by linarith [s.2.2]⟩
        have hs's : s' < s := by
          show (s / 2 : ℝ) < s
          linarith
        refine ⟨⟨s', (by show (0 : ℝ) < s / 2; linarith), hs's.le.trans hs.2⟩, ?_⟩
        rintro ⟨r, hr, hrs⟩
        exact absurd (hg hrs ▸ hr.2) (not_le.2 hs's)
      · exact ⟨⟨T, hT, le_rfl⟩, hxT⟩
  have hacyc : IsAcyclic M (⋃ t, U t) := hUnion ▸ h0
  have hbij : ∀ (t : {t : I // 0 < t ∧ t ≤ T}) (k : ℕ), Function.Bijective
      (subspaceHomologyIncl M (hUanti t ⟨T, hT, le_rfl⟩ t.2.2) k) := by
    intro t k
    refine bijective_incl_compl_image_Icc M hS' e g hg t.2.2 ?_ k
    rintro _ ⟨s, hs, rfl⟩
    exact hsrc ⟨s, ⟨t.2.1.trans_le hs.1, hs.2⟩, rfl⟩
  have hne : (U ⟨T, hT, le_rfl⟩).Nonempty := by
    obtain ⟨x, hx⟩ := hacyc.1.nonempty
    obtain ⟨t, ht⟩ := mem_iUnion.1 hx
    exact nonempty_of_surjective_incl_zero M _ ⟨x, ht⟩ (hbij t 0).2
  refine isAcyclic_of_injective_incl M (subset_iUnion U ⟨T, hT, le_rfl⟩) hacyc hne fun k => ?_
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨t, ht, hzt⟩ := exists_map_subspaceInclusion_eq_zero M U hdir hUopen
    (m₀ := ⟨T, hT, le_rfl⟩) subset_rfl k z hz
  exact (injective_iff_map_eq_zero _).1 (hbij t k).1 z hzt

/-- **Arcs from the boundary have acyclic complement.**  Let `X` be a Hausdorff space with a set
`Bd` of boundary points, each with acyclic complement, such that every point of `X` has a
neighbourhood whose points outside `Bd` lie in the source of one partial homeomorphism to a
Hausdorff space `S'` in which the complement of every point is acyclic (such as a sphere).  Let
`g` be an injective path which starts on `Bd` and does not meet it again.  Then the complement of
the image of `g` is acyclic, for coefficients in a non-zero module. -/
theorem isAcyclic_compl_range_of_mem_boundary (hS' : ∀ y : S', IsAcyclic M ({y}ᶜ : Set S'))
    {Bd : Set X} (hpt : ∀ p ∈ Bd, IsAcyclic M ({p}ᶜ : Set X))
    (hchart : ∀ p : X, ∃ e : OpenPartialHomeomorph X S', e.source ∪ Bd ∈ 𝓝 p)
    (g : C(I, X)) (hg : Function.Injective g) (h0 : g 0 ∈ Bd)
    (h1 : ∀ t : I, t ≠ 0 → g t ∉ Bd) : IsAcyclic M (range g)ᶜ := by
  let c : OpenPartialHomeomorph X S' → Set I := fun e => g ⁻¹' interior (e.source ∪ Bd)
  have hc₁ : ∀ e, IsOpen (c e) := fun e => isOpen_interior.preimage g.continuous
  have hc₂ : univ ⊆ ⋃ e, c e := by
    intro s _
    obtain ⟨e, he⟩ := hchart (g s)
    exact mem_iUnion.2 ⟨e, mem_interior_iff_mem_nhds.2 he⟩
  obtain ⟨τ, hτ0, hτmono, ⟨m, hm⟩, hτ⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hc₁ hc₂
  have hsrc : ∀ (e : OpenPartialHomeomorph X S') (s : I), s ∈ c e → s ≠ 0 → g s ∈ e.source :=
    fun e s hs hs0 => (interior_subset hs).resolve_right (h1 s hs0)
  have key : ∀ n, τ n = 0 ∨ IsAcyclic M (g '' Icc 0 (τ n))ᶜ := by
    intro n
    induction n with
    | zero => exact Or.inl hτ0
    | succ n ih =>
      obtain ⟨e, he⟩ := hτ n
      by_cases h : τ (n + 1) = 0
      · exact Or.inl h
      have hpos : 0 < τ (n + 1) := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h)
      refine Or.inr ?_
      by_cases hn : τ n = 0
      · refine isAcyclic_compl_image_Icc_zero M hS' e g hg (hpt _ h0) hpos ?_
        rintro _ ⟨s, hs, rfl⟩
        exact hsrc e s (he ⟨hn ▸ hs.1.le, hs.2⟩) hs.1.ne'
      · have hn' : 0 < τ n := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hn)
        refine isAcyclic_of_bijective_incl M _ (ih.resolve_left hn)
          (bijective_incl_compl_image_Icc M hS' e g hg (hτmono n.le_succ) ?_)
        rintro _ ⟨s, hs, rfl⟩
        exact hsrc e s (he hs) (hn'.trans_le hs.1).ne'
  have hfin := (key m).resolve_left (by rw [hm m le_rfl]; exact one_ne_zero)
  have hr : g '' Icc 0 (τ m) = range g := by
    rw [hm m le_rfl, ← image_univ]
    congr 1
    ext s
    simp only [mem_Icc, mem_univ, iff_true]
    exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩
  rwa [hr] at hfin

end Arc

end SingularHomology
