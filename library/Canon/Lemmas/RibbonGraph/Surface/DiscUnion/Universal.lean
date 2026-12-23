/-
The skein category of a surface made of finitely many separated pieces is the tensor product of
the skein categories of the pieces.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.Family
import Canon.Lemmas.RibbonGraph.Surface.Locality.Extension

/-!
# The skein category of a union of separated pieces

Let the surface `U` be the union of finitely many open pieces `V i` with pairwise disjoint
closures. A diagram over `U` consists of its parts over the pieces, an isotopy inside a ball moves
one part only, and so does a cube. Therefore juxtaposition is universal among the functors on the
product of the skein categories of the pieces that are linear in each variable.

## Main statements

* `RibbonGraphB.SkeinCat.exists_extension_juxtaposeFamily`: a multilinear functor factors through
  juxtaposition by a linear functor.
* `RibbonGraphB.SkeinCat.existsUnique_natTrans_juxtaposeFamily`: and transformations of linear
  functors are those of their composites with juxtaposition.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace FurtherNotions.CouponTurn
open scoped ContDiff Topology Manifold

universe w v u v' u'

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
/-- The points and squares over a set of a union of two figures. -/
theorem SurfaceFigure.over_sup (W : Set M) (T T' : SurfaceFigure M C) :
    (T ⊔ T').over W = T.over W ⊔ T'.over W := by
  refine Prod.ext ?_ ?_ <;> ext z <;>
    simp only [SurfaceFigure.over, Prod.fst_sup, Prod.snd_sup, sup_eq_union, mem_union,
      mem_ofPred_eq, or_and_right]

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
/-- The part over a set of a figure without the parameters of its coupons. -/
theorem SurfaceFigure.forgetParameters_over (W : Set M) (T : SurfaceFigure M C) :
    forgetParameters (T.over W) = SurfaceFigure.over W (forgetParameters T) := by
  refine Prod.ext rfl (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨ρ, hρ, hw, h⟩
    exact ⟨⟨ρ, hρ, hw⟩, ρ.surjective.forall.2 h⟩
  · rintro ⟨⟨ρ, hρ, hw⟩, h⟩
    exact ⟨ρ, hρ, hw, fun q => h (ρ q)⟩

/-- A map that keeps the points over a set over it, and the others off it, commutes with taking
the part over the set. -/
theorem SurfaceFigure.over_mapSpace {W : Set M} (G : M × ℝ → M × ℝ) (T : SurfaceFigure M C)
    (h₁ : ∀ z ∈ T.1, (G z.1).1 ∈ W ↔ z.1.1 ∈ W)
    (h₂ : ∀ w ∈ T.2, ∀ q, (G (w.1 q)).1 ∈ W ↔ (w.1 q).1 ∈ W) :
    (T.mapSpace G).over W = (T.over W).mapSpace G := by
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hW⟩
      exact ⟨z, ⟨hz, (h₁ z hz).1 hW⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hW⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, (h₁ z hz).2 hW⟩
  · ext w
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hW⟩
      exact ⟨w, ⟨hw, fun q => (h₂ w hw q).1 (hW q)⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hW⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, fun q => (h₂ w hw q).2 (hW q)⟩

/-- The vertical ribbons over the points in a piece are the part of all of them over it. -/
theorem SurfaceBoundary.cylinder_part {U : Opens M} (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)
    (V : Opens M) : (A.part V).cylinder = A.cylinder.over V := by
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨a, ⟨ha, hV⟩, t, ht, x, hx, y, hy, c, rfl⟩
      exact ⟨⟨a, ha, t, ht, x, hx, y, hy, c, rfl⟩, hV⟩
    · rintro ⟨⟨a, ha, t, ht, x, hx, y, hy, c, rfl⟩, hV⟩
      exact ⟨a, ⟨ha, hV⟩, t, ht, x, hx, y, hy, c, rfl⟩
  · ext w
    exact ⟨fun h => h.elim, fun h => h.1⟩

variable {n : ℕ} {V : Fin n → Opens M} {U : Opens M} (hle : ∀ i, V i ≤ U)
  (hdisj : Pairwise fun i j => Disjoint (V i : Set M) (V j)) (hU : (U : Set M) ⊆ ⋃ i, (V i : Set M))

omit [ChartedSpace (ℝ × ℝ) M] in
include hdisj hU in
/-- The rest of the surface outside one piece is open. -/
theorem isOpen_sdiff_piece (i : Fin n) : IsOpen ((U : Set M) \ V i) := by
  have e : (U : Set M) \ V i = (U : Set M) ∩ ⋃ j ∈ {j | j ≠ i}, (V j : Set M) := by
    ext p
    simp only [mem_sdiff, mem_inter_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨hp, hpi⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hU hp)
      exact ⟨hp, j, fun h => hpi (h ▸ hj), hj⟩
    · rintro ⟨hp, j, hji, hj⟩
      exact ⟨hp, fun hi => disjoint_left.1 (hdisj hji) hj hi⟩
  rw [e]
  exact U.isOpen.inter (isOpen_biUnion fun j _ => (V j).isOpen)

omit [Category.{v} C] in
/-- The parts of boundaries beside each other are the boundaries. -/
theorem SurfaceBoundary.part_juxtaposeFamily
    (X : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (V i) C) (i : Fin n) :
    (SurfaceBoundary.juxtaposeFamily hle hdisj X).part (V i) = X i := by
  refine SurfaceBoundary.ext_pts (Set.ext fun a => ⟨?_, fun ha =>
    ⟨mem_iUnion.2 ⟨i, ha⟩, (X i).mem_surface a ha⟩⟩)
  rintro ⟨ha, hi⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 ha
  rcases eq_or_ne j i with rfl | hji
  · exact hj
  · exact absurd hi (disjoint_left.1 (hdisj hji) ((X j).mem_surface a hj))

omit [Category.{v} C] in
include hU in
/-- A boundary consists of its parts. -/
theorem SurfaceBoundary.juxtaposeFamily_part (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    SurfaceBoundary.juxtaposeFamily hle hdisj (fun i => X.part (V i)) = X := by
  refine SurfaceBoundary.ext_pts (Set.ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    exact hi.1
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hU (X.mem_surface a ha))
    exact mem_iUnion.2 ⟨i, ha, hi⟩

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M]

namespace SurfaceDiagram

variable {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The points of the figure of a diagram are points of the diagram. -/
theorem fst_mem_support {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (S : SurfaceDiagram U A B) {z} (hz : z ∈ S.figure.1) : z.1 ∈ S.support := by
  rw [support_eq_figure]
  exact Or.inl (mem_image_of_mem _ hz)

/-- The points of the squares of the figure of a diagram are points of the diagram. -/
theorem square_mem_support {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (S : SurfaceDiagram U A B) {w} (hw : w ∈ S.figure.2) (q : unitSquare) :
    w.1 q ∈ S.support := by
  rw [support_eq_figure]
  exact Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩)

include hdisj in
/-- The part over one piece of diagrams beside each other is the diagram over that piece. -/
theorem over_iSup_figure {X Y : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (V i) C}
    (T : ∀ i, SurfaceDiagram (V i) (X i) (Y i)) (i : Fin n) :
    SurfaceFigure.over (V i) (⨆ j, (T j).figure) = (T i).figure := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · simp only [SurfaceFigure.over, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨⟨j, hj⟩, hi⟩ => ?_, fun hz => ⟨⟨i, hz⟩,
      (T i).fst_mem_of_mem_support ((T i).fst_mem_support hz)⟩⟩
    rcases eq_or_ne j i with rfl | hji
    · exact hj
    · exact absurd hi (disjoint_left.1 (hdisj hji)
        ((T j).fst_mem_of_mem_support ((T j).fst_mem_support hj)))
  · simp only [SurfaceFigure.over, Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨⟨j, hj⟩, hi⟩ => ?_, fun hw => ⟨⟨i, hw⟩, fun q =>
      (T i).fst_mem_of_mem_support ((T i).square_mem_support hw q)⟩⟩
    rcases eq_or_ne j i with rfl | hji
    · exact hj
    · have q₀ : unitSquare := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
      exact absurd (hi q₀) (disjoint_left.1 (hdisj hji)
        ((T j).fst_mem_of_mem_support ((T j).square_mem_support hj q₀)))

/-- A square of a diagram lies over a piece as soon as one of its points does. -/
theorem square_fst_mem {V' : Opens M} (hsep : IsOpen ((U : Set M) \ V'))
    (S : SurfaceDiagram U A B) {w} (hw : w ∈ S.figure.2) {q : unitSquare}
    (hq : (w.1 q).1 ∈ V') (q' : unitSquare) : (w.1 q').1 ∈ V' := by
  obtain ⟨c, rfl⟩ := hw
  exact (S.plaque_fst_mem_iff hsep c q'.2).2 ((S.plaque_fst_mem_iff hsep c q.2).1 hq)

include hdisj hU in
/-- A diagram consists of its parts. -/
theorem figure_eq_iSup_over (S : SurfaceDiagram U A B) :
    S.figure = ⨆ i, SurfaceFigure.over (V i) S.figure := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · simp only [SurfaceFigure.over, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun hz => ?_, fun ⟨_, hz, _⟩ => hz⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hU (S.fst_mem_of_mem_support (S.fst_mem_support hz)))
    exact ⟨i, hz, hi⟩
  · simp only [SurfaceFigure.over, Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun hw => ?_, fun ⟨_, hw, _⟩ => hw⟩
    have q₀ : unitSquare := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hU (S.fst_mem_of_mem_support (S.square_mem_support hw q₀)))
    exact ⟨i, hw, S.square_fst_mem (isOpen_sdiff_piece hdisj hU i) hw hi⟩

/-- The part of a stack is the stack of the parts. -/
theorem IsStack.part {V' : Opens M} (hsep : IsOpen ((U : Set M) \ V'))
    {F : SurfaceDiagram U A B} {G : SurfaceDiagram U B D} {H : SurfaceDiagram U A D}
    (h : F.IsStack G H) : (F.part hsep).IsStack (G.part hsep) (H.part hsep) := by
  have e : H.figure = F.figure.mapSpace (surfaceSqueeze false) ⊔
      G.figure.mapSpace (surfaceSqueeze true) := Prod.ext h.1 h.2
  have key : (H.part hsep).figure = (F.part hsep).figure.mapSpace (surfaceSqueeze false) ⊔
      (G.part hsep).figure.mapSpace (surfaceSqueeze true) := by
    rw [figure_part, figure_part, figure_part, e, SurfaceFigure.over_sup,
      SurfaceFigure.over_mapSpace _ _ (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl),
      SurfaceFigure.over_mapSpace _ _ (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)]
  exact ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩

/-- The part of vertical ribbons consists of vertical ribbons. -/
theorem IsVertical.part {V' : Opens M} (hsep : IsOpen ((U : Set M) \ V'))
    {E : SurfaceDiagram U A A} (h : E.IsVertical) : (E.part hsep).IsVertical := by
  unfold IsVertical at h ⊢
  rw [figure_part, h, SurfaceBoundary.cylinder_part]

end SurfaceDiagram

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) [T2Space M]
  (hcl : Pairwise fun i j => Disjoint (closure (V i : Set M)) (closure (V j)))

namespace SkeinCat

/-- The morphisms of the parts of a diagram over the pieces. -/
def partsMk {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U A B) :
    (fun i => obj k θ (A.part (V i))) ⟶ fun i => obj k θ (B.part (V i)) :=
  fun i => homMk k θ (T.part (isOpen_sdiff_piece hdisj hU i))

include hcl in
/-- **A motion of space moves one part.** Diagrams joined by a motion of space have equal parts in
the skein categories of the pieces. -/
theorem partsMk_eq_of_isotopicB {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {x y : SurfaceDiagram U A B} (h : x.IsotopicB y) :
    partsMk hdisj hU k θ x = partsMk hdisj hU k θ y := by
  obtain ⟨H, h1, h2, ⟨K, ⟨e⟩, hKU, hKfix⟩, h4, h5⟩ := h
  have := Subtype.preconnectedSpace
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected
  have hK : IsPreconnected K := by
    have := isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
    rwa [range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe] at this
  have hUcl : closure (U : Set M) ⊆ ⋃ i, closure (V i : Set M) :=
    (closure_mono hU).trans (closure_iUnion_of_finite _).subset
  obtain ⟨p₀, hp₀⟩ : K.Nonempty :=
    ⟨_, (e.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩).2⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hUcl (hKU hp₀).1)
  have hKj : K ⊆ closure (V j : Set M) ×ˢ Icc (0 : ℝ) 1 := by
    refine fun p hp => ⟨?_, (hKU hp).2⟩
    by_contra hpj
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hUcl (hKU hp).1)
    obtain ⟨p', -, h', h''⟩ := isPreconnected_closed_iff.1
      (hK.image _ continuous_fst.continuousOn) (closure (V j : Set M))
      (⋃ i ∈ {i | i ≠ j}, closure (V i : Set M)) isClosed_closure
      ((Set.toFinite _).isClosed_biUnion fun i _ => isClosed_closure)
      (by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hUcl (hKU hp).1)
        rcases eq_or_ne i j with rfl | hij
        · exact Or.inl hi
        · exact Or.inr (mem_iUnion₂.2 ⟨i, hij, hi⟩))
      ⟨p₀.1, mem_image_of_mem _ hp₀, hj⟩
      ⟨p.1, mem_image_of_mem _ hp, mem_iUnion₂.2 ⟨i, fun hij => hpj (hij ▸ hi), hi⟩⟩
    obtain ⟨i', hi', h'''⟩ := mem_iUnion₂.1 h''
    exact disjoint_left.1 (hcl hi') h''' h'
  -- the isotopy moves the points of the diagram inside their pieces
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ x.support, ∀ i, (H t p).1 ∈ V i ↔ p.1 ∈ V i := by
    intro t ht p hp i
    have hmaps : MapsTo (fun t => (H t p).1) (Icc (0 : ℝ) 1) U := fun t ht => by
      obtain ⟨-, E, hE⟩ := h4 t ht
      refine E.fst_mem_of_mem_support ?_
      rw [SurfaceDiagram.support_eq_figure, hE, SurfaceFigure.points_mapSpace,
        ← SurfaceDiagram.support_eq_figure]
      exact mem_image_of_mem _ hp
    have hc : Continuous fun t => (H t p).1 :=
      continuous_fst.comp (h1.continuous.comp (continuous_id.prodMk continuous_const))
    simpa [h2] using mem_iff_mem_of_isPreconnected (isOpen_sdiff_piece hdisj hU i)
      isPreconnected_Icc hc.continuousOn hmaps ht (left_mem_Icc.2 zero_le_one)
  have hover : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (i : Fin n) (E : SurfaceDiagram U A B),
      E.figure = x.figure.mapSpace (H t) →
        (E.part (isOpen_sdiff_piece hdisj hU i)).figure =
          (x.part (isOpen_sdiff_piece hdisj hU i)).figure.mapSpace (H t) := by
    intro t ht i E hE
    rw [SurfaceDiagram.figure_part, SurfaceDiagram.figure_part, hE,
      SurfaceFigure.over_mapSpace _ _ (fun z hz => hmem t ht _ (x.fst_mem_support hz) i)
        fun w hw q => hmem t ht _ (x.square_mem_support hw q) i]
  have hend : ∀ i, forgetParameters (y.part (isOpen_sdiff_piece hdisj hU i)).figure =
      forgetParameters ((x.part (isOpen_sdiff_piece hdisj hU i)).figure.mapSpace (H 1)) := by
    intro i
    obtain ⟨-, E, hE⟩ := h4 1 ⟨zero_le_one, le_rfl⟩
    rw [← hover 1 ⟨zero_le_one, le_rfl⟩ i E hE, SurfaceDiagram.figure_part,
      SurfaceDiagram.figure_part, SurfaceFigure.forgetParameters_over,
      SurfaceFigure.forgetParameters_over, h5, hE]
  funext i
  rcases eq_or_ne i j with rfl | hij
  · refine homMk_eq_of_isomorphic k θ (Relation.EqvGen.rel _ _
      (.inl ⟨H, h1, h2, ⟨K, ⟨e⟩, hKj, hKfix⟩, fun t ht => ?_, hend i⟩))
    obtain ⟨hinj, E, hE⟩ := h4 t ht
    refine ⟨hinj.mono ?_, _, hover t ht i E hE⟩
    rw [SurfaceDiagram.support_eq_figure, SurfaceDiagram.support_eq_figure,
      SurfaceDiagram.figure_part]
    exact union_subset_union (image_mono fun z hz => hz.1)
      (biUnion_subset_biUnion_left fun w hw => hw.1)
  · refine homMk_eq_of_forgetParameters_eq k θ ((hend i).trans (congrArg _ ?_)).symm
    have hfix : ∀ q : M × ℝ, q.1 ∈ V i → H 1 q = q := fun q hq => hKfix 1 q fun hi =>
      disjoint_left.1 (hcl hij) (subset_closure hq) (hKj (interior_subset hi)).1
    refine (SurfaceFigure.across_congr _ (Θ' := id) (fun z hz => ?_) fun w hw q => ?_).trans
      (SurfaceFigure.mapSpace_id _)
    · filter_upwards [((V i).isOpen.preimage continuous_fst).mem_nhds
        ((x.part _).fst_mem_of_mem_support ((x.part _).fst_mem_support hz))] with q hq
      exact hfix q hq
    · exact hfix _ ((x.part _).fst_mem_of_mem_support ((x.part _).square_mem_support hw q))

variable {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]
  {G : (∀ i, SkeinCat k θ (V i)) ⥤ E}

/-- **Cubes lie in one piece.** A multilinear functor sends the parts of a combination that
vanishes in a cube to zero. -/
theorem sum_smul_map_partsMk_eq_zero (hG : G.IsSlotwiseLinear k)
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {m : ℕ} (c : Fin m → k)
    (T : Fin m → SurfaceDiagram U A B) (h : SurfaceDiagram.IsCubeRelation k θ c T) :
    ∑ l, c l • G.map (partsMk hdisj hU k θ (T l)) = 0 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨hθ, ε, P', Q', D, hε, hin, hout, hsum⟩ := h
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := ⟨le_rfl, by simp⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hU (hε.2.2.2 0 h0).1)
  have hcube : _root_.IsPreconnected (Icc (0 : ℝ × ℝ × ℝ) 1) := by
    rw [← Prod.mk_zero_zero, ← Prod.mk_one_one, Icc_prod_eq, ← Prod.mk_zero_zero,
      ← Prod.mk_one_one, Icc_prod_eq]
    exact isPreconnected_Icc.prod (isPreconnected_Icc.prod isPreconnected_Icc)
  have hV : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, (ε x).1 ∈ V j := by
    refine fun x hx => ((mem_iff_mem_of_isPreconnected (isOpen_sdiff_piece hdisj hU j)
      hcube hε.1.continuous.continuousOn
      (fun y hy => (hε.2.2.2 y hy).1) h0 hx).1 hj)
  have hK : ∀ p ∈ ε '' Icc 0 1, p.1 ∈ V j := by
    rintro _ ⟨x, hx, rfl⟩
    exact hV x hx
  have hε' : IsSurfaceCube (V j) ε :=
    ⟨hε.1, hε.2.1, hε.2.2.1, fun x hx => ⟨hV x hx, (hε.2.2.2 x hx).2⟩⟩
  -- the parts over the other pieces do not change
  have hothers : ∀ (l l' : Fin m) (i), i ≠ j →
      partsMk hdisj hU k θ (T l) i = partsMk hdisj hU k θ (T l') i := by
    intro l l' i hij
    have key : ∀ l, SurfaceFigure.over (V i) (T l).figure =
        SurfaceFigure.over (V i) ((T l).figure.outside (ε '' Icc 0 1)) := fun l => by
      refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
      · exact ⟨fun hz => ⟨⟨hz.1, fun hzK => disjoint_left.1 (hdisj hij) hz.2 (hK _ hzK)⟩, hz.2⟩,
          fun hz => ⟨hz.1.1, hz.2⟩⟩
      · exact ⟨fun hw => ⟨⟨hw.1, disjoint_left.2 fun p ⟨q, hq⟩ hp =>
          disjoint_left.1 (hdisj hij) (hw.2 q) (hq ▸ hK p hp)⟩, hw.2⟩,
          fun hw => ⟨hw.1.1, hw.2⟩⟩
    refine homMk_eq_of_figure_eq k θ ?_
    rw [SurfaceDiagram.figure_part, SurfaceDiagram.figure_part, key, key, hout l' l]
  have hins : ∀ l, ((T l).part (isOpen_sdiff_piece hdisj hU j)).figure.inside (ε '' Icc 0 1) =
      (T l).figure.inside (ε '' Icc 0 1) := fun l => by
    rw [SurfaceDiagram.figure_part]
    refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
    · exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, hK _ hz.2⟩, hz.2⟩⟩
    · refine ⟨fun hw => ⟨hw.1.1, hw.2⟩, fun hw => ⟨⟨hw.1, ?_⟩, hw.2⟩⟩
      obtain ⟨p, ⟨q, hq⟩, hp⟩ := hw.2
      exact (T l).square_fst_mem (isOpen_sdiff_piece hdisj hU j) hw.1 (hq ▸ hK p hp)
  have hrel : SurfaceDiagram.IsCubeRelation k θ c
      fun l => (T l).part (isOpen_sdiff_piece hdisj hU j) := by
    refine ⟨hθ, ε, P', Q', D, hε', fun l => ?_, fun l l' => ?_, hsum⟩
    · rw [hins]
      exact hin l
    · have key : ∀ l, ((T l).part (isOpen_sdiff_piece hdisj hU j)).figure.outside (ε '' Icc 0 1) =
          SurfaceFigure.over (V j) ((T l).figure.outside (ε '' Icc 0 1)) := fun l => by
        rw [SurfaceDiagram.figure_part]
        refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_) <;>
          exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
      rw [key, key, hout l l']
  have hzero := sum_smul_homMk_eq_zero k θ c _ hrel
  have hT : ∀ l, partsMk hdisj hU k θ (T l) = Function.update (partsMk hdisj hU k θ (T ⟨0, hm⟩)) j
      (homMk k θ ((T l).part (isOpen_sdiff_piece hdisj hU j))) := fun l => funext fun i => by
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self]
      rfl
    · rw [Function.update_of_ne hij]
      exact hothers l _ i hij
  rw [Finset.sum_congr rfl fun l _ => congrArg (fun f => c l • G.map f) (hT l)]
  rw [← hG.map_update_sum, hzero, hG.map_update_zero]

/-- The value of a functor on a family of morphisms conjugated, member by member, by identities
of equal objects. -/
theorem map_pi_eqToHom_comp {ι : Type*} {D : ι → Type*} [∀ i, Category (D i)] {E : Type*}
    [Category E] (G : (∀ i, D i) ⥤ E) {P P' Q Q' : ∀ i, D i} (h : P' = P) (f : P ⟶ Q)
    (h' : Q = Q') :
    G.map (fun i => eqToHom (congrFun h i) ≫ f i ≫ eqToHom (congrFun h' i) : P' ⟶ Q') =
      eqToHom (congrArg G.obj h) ≫ G.map f ≫ eqToHom (congrArg G.obj h') := by
  subst h h'
  simp

include hU hcl in
/-- **Juxtaposition is universal.** A functor on the product of the skein categories of the
pieces that is linear in each variable is, up to isomorphism, juxtaposition followed by a linear
functor on the skein category of the surface. -/
theorem exists_extension_juxtaposeFamily (hθ : TensorCat.IsRibbon θ) (hG : G.IsSlotwiseLinear k) :
    ∃ (Φ : SkeinCat k θ U ⥤ E) (_ : Φ.Additive), Φ.Linear k ∧
      Nonempty (juxtaposeFamily k θ hle hdisj ⋙ Φ ≅ G) := by
  have h₂ : ∀ {A D B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {F : SurfaceDiagram U A D}
      {F' : SurfaceDiagram U D B} {H : SurfaceDiagram U A B}, F.IsStack F' H →
      G.map (partsMk hdisj hU k θ F) ≫ G.map (partsMk hdisj hU k θ F') =
        G.map (partsMk hdisj hU k θ H) := fun h => by
    rw [← G.map_comp]
    exact congrArg G.map (funext fun i => homMk_comp_homMk k θ (h.part _))
  have h₃ : ∀ {A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {S : SurfaceDiagram U A A},
      S.IsVertical → G.map (partsMk hdisj hU k θ S) =
        𝟙 (G.obj fun i => obj k θ (A.part (V i))) := fun h => by
    rw [← G.map_id]
    exact congrArg G.map (funext fun i => homMk_eq_id k θ (h.part _))
  have h₄ : ∀ {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {m : ℕ} (c : Fin m → k)
      (T : Fin m → SurfaceDiagram U A B), SurfaceDiagram.IsCubeRelation k θ c T →
      ∑ l, c l • G.map (partsMk hdisj hU k θ (T l)) = 0 :=
    fun c T h => sum_smul_map_partsMk_eq_zero hdisj hU k θ hG c T h
  have h₁ : ∀ {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {S S' : SurfaceDiagram U A B},
      S.Isomorphic S' → G.map (partsMk hdisj hU k θ S) = G.map (partsMk hdisj hU k θ S') :=
    fun h => FurtherNotions.SurfaceDeformation.value_eq_of_isomorphic k hθ
      (v := fun T => G.map (partsMk hdisj hU k θ T))
      (fun h => congrArg G.map (partsMk_eq_of_isotopicB hdisj hU k θ hcl h))
      (fun h => sub_eq_zero.1 (by
        simpa [Fin.sum_univ_two, sub_eq_add_neg] using h₄ _ _ h)) h
  set Φ := lift k θ (fun X => G.obj fun i => obj k θ (X.part (V i)))
    (fun T => G.map (partsMk hdisj hU k θ T)) h₁ h₂ h₃ h₄ with hΦ
  have hadd : Φ.Additive := lift_additive k θ _ _ h₁ h₂ h₃ h₄
  have hlin : Φ.Linear k := lift_linear k θ _ _ h₁ h₂ h₃ h₄
  have hpart : ∀ P : ∀ i, SkeinCat k θ (V i),
      (fun i => obj k θ ((SurfaceBoundary.juxtaposeFamily hle hdisj
        fun i => boundary k θ (P i)).part (V i))) = P :=
    fun P => funext fun i => congrArg (obj k θ) (SurfaceBoundary.part_juxtaposeFamily hle hdisj _ i)
  have hJΦ := (isMultilinear_juxtaposeFamily k θ hle hdisj).comp Φ
  refine ⟨Φ, hadd, hlin, ⟨NatIso.ofComponents (fun P => eqToIso (congrArg G.obj (hpart P)))
    fun {P Q} f => ?_⟩⟩
  change (juxtaposeFamily k θ hle hdisj ⋙ Φ).map f ≫ eqToHom (congrArg G.obj (hpart Q)) =
    eqToHom (congrArg G.obj (hpart P)) ≫ G.map f
  induction f using pi_hom_induction with
  | @diagrams P Q T =>
    obtain ⟨D, hD⟩ := SurfaceDiagram.exists_figure_iSup hle hdisj T
    have e : partsMk hdisj hU k θ D = fun i => eqToHom (congrFun (hpart P) i) ≫
        homMk k θ (T i) ≫ eqToHom (congrFun (hpart Q).symm i) := by
      funext i
      refine (eqToHom_comp_homMk_comp_eqToHom k θ
        (SurfaceBoundary.part_juxtaposeFamily hle hdisj (fun i => boundary k θ (P i)) i)
        (SurfaceBoundary.part_juxtaposeFamily hle hdisj (fun i => boundary k θ (Q i)) i).symm
        (T' := D.part (isOpen_sdiff_piece hdisj hU i)) ?_).symm
      rw [SurfaceDiagram.figure_part, hD, SurfaceDiagram.over_iSup_figure hdisj T i]
    have e' : (juxtaposeFamily k θ hle hdisj ⋙ Φ).map
        (fun i => homMk k θ (T i) : P ⟶ Q) = G.map (partsMk hdisj hU k θ D) :=
      (congrArg Φ.map (juxtaposeFamily_map_homMk k θ hle hdisj T hD)).trans
        (lift_map_homMk k θ _ _ h₁ h₂ h₃ h₄ D)
    refine (eq_whisker (e'.trans ((congrArg G.map e).trans (map_pi_eqToHom_comp G (hpart P)
      (fun i => homMk k θ (T i) : P ⟶ Q) (hpart Q).symm))) _).trans ?_
    refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
    refine (Category.assoc _ _ _).trans ((whisker_eq _ (eqToHom_trans _ _)).trans ?_)
    exact (whisker_eq _ (eqToHom_refl _ rfl)).trans (Category.comp_id _)
  | comp f g hf hg =>
    exact (eq_whisker (Functor.map_comp _ f g) _).trans ((Category.assoc _ _ _).trans
      ((whisker_eq _ hg).trans ((Category.assoc _ _ _).symm.trans
        ((eq_whisker hf _).trans ((Category.assoc _ _ _).trans
          (whisker_eq _ (G.map_comp f g).symm))))))
  | zero f j =>
    exact ((eq_whisker (hJΦ.map_update_zero f j) _).trans Limits.zero_comp).trans
      ((whisker_eq _ (hG.map_update_zero f j)).trans Limits.comp_zero).symm
  | add f j g g' hg hg' =>
    exact ((eq_whisker (hJΦ.map_update_add f j g g') _).trans
      ((Preadditive.add_comp _ _ _ _ _ _).trans (congrArg₂ (· + ·) hg hg'))).trans
      ((whisker_eq _ (hG.map_update_add f j g g')).trans (Preadditive.comp_add _ _ _ _ _ _)).symm
  | smul f j a g hg =>
    exact ((eq_whisker (hJΦ.map_update_smul f j a g) _).trans
      ((Linear.smul_comp _ _ _ _ _ _).trans (congrArg (a • ·) hg))).trans
      ((whisker_eq _ (hG.map_update_smul f j a g)).trans (Linear.comp_smul _ _ _ _ _ _)).symm

include hU in
/-- **Transformations.** A transformation between the composites of two linear functors with
juxtaposition comes from exactly one transformation between the functors. -/
theorem existsUnique_natTrans_juxtaposeFamily (Φ Φ' : SkeinCat k θ U ⥤ E) [Φ.Additive]
    [Φ.Linear k] [Φ'.Additive] [Φ'.Linear k]
    (α : juxtaposeFamily k θ hle hdisj ⋙ Φ ⟶ juxtaposeFamily k θ hle hdisj ⋙ Φ') :
    ∃! β : Φ ⟶ Φ', ∀ P, β.app ((juxtaposeFamily k θ hle hdisj).obj P) = α.app P := by
  set parts : SkeinCat k θ U → ∀ i, SkeinCat k θ (V i) :=
    fun P i => obj k θ ((boundary k θ P).part (V i))
  have hobj : ∀ P, (juxtaposeFamily k θ hle hdisj).obj (parts P) = P := fun P =>
    (congrArg (obj k θ) (SurfaceBoundary.juxtaposeFamily_part hle hdisj hU (boundary k θ P))).trans
      (obj_boundary k θ P)
  have hinv : ∀ P, parts ((juxtaposeFamily k θ hle hdisj).obj P) = P := fun P => funext fun i =>
    congrArg (obj k θ) (SurfaceBoundary.part_juxtaposeFamily hle hdisj _ i)
  let app : ∀ P, Φ.obj P ⟶ Φ'.obj P := fun P =>
    Φ.map (eqToHom (hobj P).symm) ≫ α.app (parts P) ≫ Φ'.map (eqToHom (hobj P))
  have hnat : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y),
      Φ.map (homMk k θ T) ≫ app (obj k θ Y) = app (obj k θ X) ≫ Φ'.map (homMk k θ T) := by
    intro X Y T
    obtain ⟨D, hD⟩ := SurfaceDiagram.exists_figure_iSup hle hdisj
      fun i => T.part (isOpen_sdiff_piece hdisj hU i)
    have hfig : D.figure = T.figure := by
      rw [hD, T.figure_eq_iSup_over hdisj hU]
      exact iSup_congr fun i => SurfaceDiagram.figure_part ..
    have e : homMk k θ T = eqToHom (hobj (obj k θ X)).symm ≫
        (juxtaposeFamily k θ hle hdisj).map (partsMk hdisj hU k θ T :
          parts (obj k θ X) ⟶ parts (obj k θ Y)) ≫
          eqToHom (hobj (obj k θ Y)) := by
      refine (eqToHom_comp_homMk_comp_eqToHom k θ
        (SurfaceBoundary.juxtaposeFamily_part hle hdisj hU X).symm
        (SurfaceBoundary.juxtaposeFamily_part hle hdisj hU Y) hfig).symm.trans ?_
      rw [← juxtaposeFamily_map_homMk k θ hle hdisj _ hD]
      rfl
    have hα := α.naturality (partsMk hdisj hU k θ T : parts (obj k θ X) ⟶ parts (obj k θ Y))
    simp only [Functor.comp_map] at hα
    simp only [app, e, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    rw [reassoc_of% hα]
  refine ⟨{ app := app
            naturality := fun {P Q} f => naturality_of_homMk (fun r f => Functor.map_smul _ r f)
              (fun r f => Functor.map_smul _ r f) app hnat f }, fun P => ?_, fun β hβ => ?_⟩
  · have key : ∀ {Q Q' : ∀ i, SkeinCat k θ (V i)} (h : Q = Q'),
        Φ.map (eqToHom (congrArg (juxtaposeFamily k θ hle hdisj).obj h).symm) ≫
          α.app Q ≫
          Φ'.map (eqToHom (congrArg (juxtaposeFamily k θ hle hdisj).obj h)) =
          α.app Q' := by
      rintro Q _ rfl
      simp
    exact key (hinv P)
  · ext P
    change β.app P = app P
    rw [show app P = Φ.map (eqToHom (hobj P).symm) ≫ α.app (parts P) ≫ Φ'.map (eqToHom (hobj P))
      from rfl, ← hβ, ← β.naturality, ← Category.assoc, ← Functor.map_comp]
    simp

end SkeinCat

end RibbonGraphB

end
