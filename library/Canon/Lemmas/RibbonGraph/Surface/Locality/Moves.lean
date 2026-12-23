/-
Motions that stand still near the cuts keep the value, for the locality of skein categories in
Cooke, Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.Common
import Canon.Lemmas.RibbonGraph.Surface.Locality.SlabMotion

/-!
# Values and motions

A family of embeddings of a neighbourhood of a diagram that stands still near the cuts of a list
and keeps each slab over its member does not change the value of the list.

## Main statements

* `RibbonGraphB.SkeinSystem.cutValue_eq_of_family`
-/

open CategoryTheory MonoidalCategory Set Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u v' u'

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M} {P : Opens M → Prop}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The family `K` moves the stage `E` of `S` to the stage `E'` and stands still near what lies at
the ends of the slab `t`, which it keeps over its member. -/
structure SurfaceDiagram.StandsStill (S : SurfaceDiagram U A B) (K : ℝ → M × ℝ → M × ℝ)
    (t : ℝ × Opens M × ℝ) : Prop where
  fix : ∀ x ∈ S.support, (K 0 x).2 = t.1 ∨ (K 0 x).2 = t.2.2 →
    ∀ᶠ y in 𝓝 x, ∀ σ, K σ y = K 0 y
  side : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, ∀ h, h = t.1 ∨ h = t.2.2 →
    ((K σ x).2 ≤ h ↔ (K 0 x).2 ≤ h) ∧ (h ≤ (K σ x).2 ↔ h ≤ (K 0 x).2)
  mem : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, (K 0 x).2 ∈ Icc t.1 t.2.2 → (K σ x).1 ∈ t.2.1

/-- A family of embeddings of a neighbourhood of a diagram that keep the orientation and the
coupons upward. -/
structure SurfaceDiagram.IsEmbeddingFamily (S : SurfaceDiagram U A B)
    (K : ℝ → M × ℝ → M × ℝ) (V : Set (M × ℝ)) : Prop where
  isOpen : IsOpen V
  support_subset : S.support ⊆ V
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
    (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => K z.1 z.2) (univ ×ˢ V)
  injOn : ∀ σ ∈ Icc (0 : ℝ) 1, InjOn (K σ) V
  det3_pos : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, 0 < det3 (spaceMapDeriv (K σ) x (1, 0, 0))
    (spaceMapDeriv (K σ) x (0, 1, 0)) (spaceMapDeriv (K σ) x (0, 0, 1))
  upward : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
    0 < (spaceMapDeriv (K σ) (S.plaque c q) (spaceDeriv (S.plaque c) q (0, 1))).2.2

variable [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]

/-- The value of the empty list is the comparison of the two sections. -/
theorem SkeinSystem.cutValue_nil (Ψ : SkeinSystem k θ E P) (hP : IsFineBasisOn U P)
    {S : SurfaceDiagram U A B} {a : ℝ} {X Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (hX : X.IsSection S.figure a) (hZ : Z.IsSection S.figure a) :
    Ψ.cutValue hP hX hZ (l := []) rfl = Ψ.link hP (hX.cylinder_eq hZ) := by
  have e := Ψ.link_comp_cutValue hP hX hX hX hZ (l := []) rfl
  rw [Ψ.link_self hP, Category.id_comp] at e
  rw [e, ← Ψ.chainValue_eq_cutValue hP hX hX (l := []) rfl (L := .nil X) trivial]
  exact Category.id_comp _

/-- **A motion away from the cuts keeps the value.** -/
theorem SkeinSystem.cutValue_eq_of_family (Ψ : SkeinSystem k θ E P) (hP : IsFineBasisOn U P)
    {S D D' : SurfaceDiagram U A B} {K : ℝ → M × ℝ → M × ℝ} {V : Set (M × ℝ)}
    (hK : S.IsEmbeddingFamily K V) (hD : D.figure = S.figure.mapSpace (K 0))
    (hD' : D'.figure = S.figure.mapSpace (K 1)) {b : ℝ} {Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (hZ : Z.IsSection D.figure b) (hZ' : Z.IsSection D'.figure b) :
    ∀ {l : List (Opens M × ℝ)} {a : ℝ} {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
      (hX : X.IsSection D.figure a) (hX' : X.IsSection D'.figure a)
      (h : D.IsCutList P a l b), (∀ t ∈ slabs a l, S.StandsStill K t) →
      ∃ h' : D'.IsCutList P a l b, Ψ.cutValue hP hX hZ h = Ψ.cutValue hP hX' hZ' h'
  | [], a, X, hX, hX', h, _ => by
    obtain rfl : a = b := h
    exact ⟨rfl, (Ψ.cutValue_nil hP hX hZ).trans (Ψ.cutValue_nil hP hX' hZ').symm⟩
  | (W, c) :: l, a, X, hX, hX', h, hst => by
    obtain ⟨hW, h0, hac, hc, hca, hcc, hover, hl⟩ := id h
    obtain ⟨hfix, hside, hmem⟩ := hst _ List.mem_cons_self
    obtain ⟨Y, hY⟩ := hcc.exists_isSection ⟨h0.trans hac.le, hc⟩
    have hXW := hX.mem_of_slab hover ⟨le_rfl, hac.le⟩
    have hYW := hY.mem_of_slab hover ⟨hac.le, le_rfl⟩
    obtain ⟨T, hT⟩ := D.exists_figure_eq_slabPart hca hcc h0 hac hc (W := W) hover
      (X := X.restrict W hXW) (Y := Y.restrict W hYW) hX hY
    obtain ⟨⟨T', hTT, hT'⟩, hca', hcc', -, hsec⟩ := S.exists_isomorphic_slabPart_of_family D D' hac
      (W := W) hK.isOpen hK.support_subset hK.contMDiffOn hK.injOn hK.det3_pos hK.upward hD hD' hfix hside
      hmem hca hcc T hT
    have hY' := hsec Y hY
    obtain ⟨hl', e⟩ := cutValue_eq_of_family Ψ hP hK hD hD' hZ hZ' hY hY' hl
      fun t ht => hst t (List.mem_cons_of_mem _ ht)
    have hsupp : ∀ x ∈ D'.support, ∃ y ∈ S.support, K 1 y = x ∧ K 0 y ∈ D.support := by
      intro x hx
      rw [D'.support_eq_figure, hD', SurfaceFigure.points_mapSpace, ← S.support_eq_figure] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨y, hy, rfl, ?_⟩
      rw [D.support_eq_figure, hD, SurfaceFigure.points_mapSpace, ← S.support_eq_figure]
      exact mem_image_of_mem _ hy
    have hover' : ∀ x ∈ D'.support, x.2 ∈ Icc a c → x.1 ∈ W := by
      intro x hx hxI
      obtain ⟨y, hy, rfl, -⟩ := hsupp x hx
      exact hmem 1 ⟨zero_le_one, le_rfl⟩ y hy
        ⟨(hside 1 ⟨zero_le_one, le_rfl⟩ y hy a (Or.inl rfl)).2.1 hxI.1,
          (hside 1 ⟨zero_le_one, le_rfl⟩ y hy c (Or.inr rfl)).1.1 hxI.2⟩
    refine ⟨⟨hW, h0, hac, hc, hca', hcc', hover', hl'⟩, ?_⟩
    have h₁ : D.IsCutList P a [(W, c)] c := ⟨hW, h0, hac, hc, hca, hcc, hover, rfl⟩
    have h₁' : D'.IsCutList P a [(W, c)] c := ⟨hW, h0, hac, hc, hca', hcc', hover', rfl⟩
    refine (Ψ.cutValue_append hP hX hZ (l₁ := [(W, c)]) (l₂ := l) hY h₁ hl h).trans
      (Eq.trans ?_ (Ψ.cutValue_append hP hX' hZ' (l₁ := [(W, c)]) (l₂ := l) hY' h₁' hl' _).symm)
    rw [e, Ψ.cutValue_singleton hP hX hY T hT h₁, Ψ.cutValue_singleton hP hX' hY' T' hT' h₁',
      Ψ.chainValue_single hP, Ψ.chainValue_single hP, SkeinCat.homMk_eq_of_isomorphic k θ
        hTT.isomorphic]

end RibbonGraphB

end
