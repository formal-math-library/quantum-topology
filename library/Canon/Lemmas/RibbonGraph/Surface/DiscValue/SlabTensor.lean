/-
A slab of vertical ribbons and a small box is conjugate to the juxtaposition of centred vertical
ribbons with the part in the box, for the soundness of the value of the disc.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.Tracks
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.Union
import Canon.Lemmas.RibbonGraph.Cylinder.Translate
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.Centred
import Canon.Lemmas.RibbonGraph.Surface.FigureAcross
import Canon.Lemmas.RibbonGraph.Surface.FigureImage
import Canon.Lemmas.RibbonGraph.Surface.SquareHom

/-!
# From a slab to a juxtaposition

A slab over the square consists of the vertical ribbons over a fixed boundary and of a diagram
shrunk into a small box of aspect `2 : 1` beside them. Its source is the union of the vertical
ribbons in small squares and of the diagram in a translated square; the standard placement of
these squares starts at the slab and ends at the juxtaposition of centred vertical ribbons with
the diagram. The strands that the placement traces do not depend on the diagram, so one pair of
morphisms conjugates all slabs with the same boundaries to such juxtapositions.

## Main statements

* `RibbonGraphB.SurfaceRibbonCat.exists_conj_of_isEmbeddingIsotopy`
* `RibbonGraphB.exists_stackHom_tensor_of_slab`
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]

/-- The map of the plane of a block has the linear part of the block as derivative. -/
private theorem Block.fderiv_app (m : Block) (p v : ℝ × ℝ) : fderiv ℝ m.app p v = m.lin v := by
  have h : HasFDerivAt m.app ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight m.2.1 +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight m.2.2) p :=
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).smul_const m.2.1).const_add m.1).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).smul_const m.2.2)
  rw [h.fderiv]
  rfl

/-- The map of the plane of a block is smooth. -/
theorem Block.contDiff_app_plane (m : Block) : ContDiff ℝ ∞ m.app :=
  (contDiff_const.add (contDiff_fst.smul contDiff_const)).add
    (contDiff_snd.smul contDiff_const)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Reading over the plane the image of a figure under the map of space of one block gives the
image under the map of the plane of the block. -/
theorem Figure.toSurface_map_tube_const (m : Block) (T : Figure C) :
    (T.map (Block.tube fun _ => m)).toSurface = T.toSurface.map m.app := by
  rw [Figure.toSurface_map_tube contDiff_const, SurfaceFigure.map_eq_across_prod _ fun p =>
      (m.contDiff_app_plane.contMDiff.contMDiffAt (x := p)).mdifferentiableAt (by simp),
    SurfaceFigure.across_eq_mapSpace]
  rfl

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- The image of the figure of a diagram over `U` depends only on the values of the map on
`U`. -/
theorem SurfaceDiagram.figure_map_congr {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (S : SurfaceDiagram U A B) {f g : M → N} (h : EqOn f g U) :
    S.figure.map f = S.figure.map g := by
  refine Prod.ext (image_congr fun z hz => ?_) (image_congr fun w hw => ?_)
  · have hz' : z.1.1 ∈ U := by
      obtain ⟨r, s, hs, -, -, -, -, -, rfl⟩ := hz
      exact S.strand_fst_mem r hs
    have e := (h.eventuallyEq_of_mem (U.isOpen.mem_nhds hz')).mfderiv_eq
      (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ))
    have e' : ∀ v, mapDeriv f z.1.1 v = mapDeriv g z.1.1 v := fun v => by
      unfold mapDeriv
      rw [e]
    rw [e', e', h hz']
  · obtain ⟨c, rfl⟩ := hw
    exact Prod.ext (funext fun q => Prod.ext (h (S.plaque_mem c q q.2).1) rfl) rfl

/-- Diagrams with one figure between equal boundaries give one morphism. -/
theorem SurfaceRibbonCat.toHom_eq_eqToHom_comp [T2Space M] (k : Type w) [CommRing k] {U : Opens M}
    {X X' Y Y' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hX : X' = X) (hY : Y = Y')
    (T : SurfaceDiagram U X Y) (T' : SurfaceDiagram U X' Y') (h : T.figure = T'.figure) :
    T'.toHom k = eqToHom (congrArg (SurfaceRibbonCat.of k) hX) ≫ T.toHom k ≫
      eqToHom (congrArg (SurfaceRibbonCat.of k) hY) := by
  subst hX hY
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact SurfaceRibbonCat.toHom_eq_of_figure_eq k h

/-- If diagrams of the square have the figures of the images of diagrams over `U` under the first
and under the last embedding of an isotopy, one pair of morphisms conjugates the latter to the
former. -/
theorem SurfaceRibbonCat.exists_conj_of_isEmbeddingIsotopy (k : Type w) [CommRing k]
    {U : Opens M} {f : ℝ → M → ℝ × ℝ} (hf : IsEmbeddingIsotopy f U openSquareOpens)
    {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {A B X Y : Boundary C}
    (hA : hf.image (left_mem_Icc.2 zero_le_one) A' = A.toSurface)
    (hB : hf.image (left_mem_Icc.2 zero_le_one) B' = B.toSurface)
    (hX : hf.image (right_mem_Icc.2 zero_le_one) A' = X.toSurface)
    (hY : hf.image (right_mem_Icc.2 zero_le_one) B' = Y.toSurface)
    {n : ℕ} (T : Fin n → SurfaceDiagram U A' B') (S : Fin n → Diagram A B)
    (H : Fin n → Diagram X Y) (hS : ∀ i, (S i).figure.toSurface = (T i).figure.map (f 0))
    (hH : ∀ i, (H i).figure.toSurface = (T i).figure.map (f 1)) :
    ∃ (a : RibbonCat.Hom k A X) (b : RibbonCat.Hom k Y B), ∀ i, (S i).toHom k =
      RibbonCat.stackHom k a (RibbonCat.stackHom k ((H i).toHom k) b) := by
  obtain ⟨p, q, hpq⟩ := SurfaceRibbonCat.exists_conj_mapLevel k hf A' B'
  have hfig : ∀ i t (ht : t ∈ Icc (0 : ℝ) 1),
      ((T i).mapLevel hf (isLevelChange_const ht)).figure = (T i).figure.map (f t) :=
    fun i t ht => by
      rw [SurfaceDiagram.figure_mapLevel]
      exact (SurfaceFigure.map_eq_across _ fun x =>
        (hf.contMDiff_apply t).mdifferentiableAt (by simp)).symm
  set eA := eqToHom (congrArg (SurfaceRibbonCat.of k) hA.symm) ≫ p ≫
    eqToHom (congrArg (SurfaceRibbonCat.of k) hX) with heA
  set eB := eqToHom (congrArg (SurfaceRibbonCat.of k) hY.symm) ≫ q ≫
    eqToHom (congrArg (SurfaceRibbonCat.of k) hB) with heB
  have key : ∀ i, (S i).toSurface.toHom k = eA ≫ (H i).toSurface.toHom k ≫ eB := by
    intro i
    rw [SurfaceRibbonCat.toHom_eq_eqToHom_comp k hA.symm hB
        ((T i).mapLevel hf (isLevelChange_const (left_mem_Icc.2 zero_le_one))) (S i).toSurface
        (by rw [hfig i 0 (left_mem_Icc.2 zero_le_one), Diagram.figure_toSurface, hS]), hpq,
      SurfaceRibbonCat.toHom_eq_eqToHom_comp k hX hY.symm (H i).toSurface
        ((T i).mapLevel hf (isLevelChange_const (right_mem_Icc.2 zero_le_one)))
        (by rw [hfig i 1 (right_mem_Icc.2 zero_le_one), Diagram.figure_toSurface, hH]), heA, heB]
    simp only [Category.assoc]
  exact ⟨_, _, fun i => toHom_eq_of_toSurface k (key i)⟩

/-- **A slab is a conjugate of a juxtaposition.** For diagrams that consist of the vertical
ribbons over `Q` and of parts in a small box about a point `c` away from them, one pair of
morphisms of ribbon diagrams conjugates to each the juxtaposition of centred vertical ribbons
with its part. -/
theorem exists_stackHom_tensor_of_slab (k : Type w) [CommRing k] (Q : Boundary C) {c : ℝ × ℝ}
    (hc : c ∈ openSquare) (hQ : ∀ a ∈ Q.pts, a.1 ≠ c) :
    ∃ (P : Boundary C) (F : Diagram P P) (s₀ : ℝ), P.IsCentred ∧ F.IsVertical ∧ 0 < s₀ ∧
      ∀ s ∈ Ioc (0 : ℝ) s₀, ∀ {n : ℕ} {X Y A B : Boundary C} (E : Fin n → Diagram X Y)
        (S : Fin n → Diagram A B),
        A.pts = Q.pts ∪ (fun a => ((c.1 + 2 * s * (a.1.1 - 1 / 2), c.2 + s * (a.1.2 - 1 / 2)),
            (2 * s * a.2.1.1, s * a.2.1.2), a.2.2)) '' X.pts →
        B.pts = Q.pts ∪ (fun a => ((c.1 + 2 * s * (a.1.1 - 1 / 2), c.2 + s * (a.1.2 - 1 / 2)),
            (2 * s * a.2.1.1, s * a.2.1.2), a.2.2)) '' Y.pts →
        (∀ i, (S i).figure = Q.cylinder ⊔ (E i).figure.map fun x =>
          (c.1 + 2 * s * (x.1 - 1 / 2), c.2 + s * (x.2.1 - 1 / 2), x.2.2)) →
        ∃ (H : Fin n → Diagram (P.tensor X) (P.tensor Y)) (a : RibbonCat.Hom k A (P.tensor X))
          (b : RibbonCat.Hom k (P.tensor Y) B), (∀ i, F.IsTensor (E i) (H i)) ∧
          ∀ i, (S i).toHom k =
            RibbonCat.stackHom k a (RibbonCat.stackHom k ((H i).toHom k) b) := by
  obtain ⟨m, a, ha⟩ := Q.finite.fin_embedding
  have haQ : ∀ i, a i ∈ Q.pts := fun i => ha ▸ mem_range_self i
  have hp : Function.Injective fun i => (a i).1 := fun i j h =>
    a.injective (Q.position_injective _ (haQ i) _ (haQ j) h)
  let P : Boundary C :=
    { pts := range fun i : Fin m =>
        (((1 / 2 : ℝ), ((i : ℕ) + 1 : ℝ) / ((m : ℝ) + 1)), ((1 : ℝ), (0 : ℝ)), (a i).2.2)
      finite := finite_range _
      mem_openSquare := by
        rintro _ ⟨i, rfl⟩
        have hi : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast i.2
        refine ⟨⟨by norm_num, by norm_num⟩, by positivity, ?_⟩
        rw [div_lt_one (by positivity)]
        linarith
      framing_ne_zero := by
        rintro _ ⟨i, rfl⟩ h
        exact one_ne_zero (congrArg Prod.fst h :)
      position_injective := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
        have h2 := congrArg Prod.snd h
        simp only at h2
        rw [div_left_inj' (by positivity), add_left_inj] at h2
        rw [Fin.ext (show (i : ℕ) = j by exact_mod_cast h2)] }
  have hP : P.IsCentred := by
    rintro _ ⟨i, rfl⟩
    exact ⟨rfl, rfl⟩
  obtain ⟨F, hF⟩ := P.exists_isVertical
  obtain ⟨s₀, hs₀, hpl⟩ := exists_standardPlacement (fun i => (a i).1) (fun i => (a i).2.1) hp
    (fun i => Q.mem_openSquare _ (haQ i)) hc (fun i => hQ _ (haQ i))
    (fun i => Q.framing_ne_zero _ (haQ i))
  refine ⟨P, F, s₀, hP, hF, hs₀, fun s hs {n X Y A B} E S hA hB hfig => ?_⟩
  obtain ⟨W, f, b, u, o, hf, hbu, hb, hbox⟩ := hpl s hs
  set m₀ := Block.rect (c.1 - s) (2 * s) (c.2 - s / 2) s with hm₀
  have hm₀a : ∀ x : ℝ × ℝ, m₀.app x = (c.1 + 2 * s * (x.1 - 1 / 2), c.2 + s * (x.2 - 1 / 2)) :=
    fun x => by
      rw [hm₀, Block.app_rect]
      exact Prod.ext (by ring) (by ring)
  have h0 : EqOn (fun x => f 0 (o + x)) m₀.app openSquareOpens := fun x hx =>
    (hbox x hx).2.1.trans (hm₀a x).symm
  have h1 : EqOn (fun x => f 1 (o + x)) Block.rHalf.app openSquareOpens := fun x hx =>
    (hbox x hx).2.2.trans (by
      rw [Block.rHalf, Block.app_rect]
      exact Prod.ext (by ring) (by ring))
  have htr : ContDiff ℝ ∞ fun x : ℝ × ℝ => o + x := contDiff_const.add contDiff_id
  have htrf : ∀ x, fderiv ℝ (fun y : ℝ × ℝ => o + y) x = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    fun x => by rw [fderiv_const_add, fderiv_fun_id]
  have htrd : ∀ x v, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y : ℝ × ℝ => o + y) x v = v :=
    fun x v => by
      rw [mfderiv_eq_fderiv]
      exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L v) (htrf x)
  have htrdet : ∀ x ∈ openSquareOpens,
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y : ℝ × ℝ => o + y) x : ℝ × ℝ →L[ℝ] ℝ × ℝ).det :=
    fun x _ => by
      rw [mfderiv_eq_fderiv]
      show 0 < (fderiv ℝ (fun y : ℝ × ℝ => o + y) x).det
      rw [htrf, det_plane]
      simp
  have hfd : ∀ t, ∀ m : Block, EqOn (fun x => f t (o + x)) m.app openSquareOpens →
      ∀ x ∈ openSquareOpens, ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) (o + x) v = m.lin v := by
    intro t m h x hx v
    have hd : DifferentiableAt ℝ (f t) (o + x) :=
      ((hf.contMDiff_apply t).mdifferentiableAt (by simp)).differentiableAt
    rw [mfderiv_eq_fderiv, ← Block.fderiv_app m x v,
      ← (h.eventuallyEq_of_mem (openSquareOpens.isOpen.mem_nhds hx)).fderiv_eq]
    show _ = fderiv ℝ ((f t) ∘ fun y => o + y) x v
    rw [fderiv_comp x hd (htr.differentiable (by simp) x), htrf]
    rfl
  -- the source over the squares
  let Q₀ : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C :=
    { pts := range fun i => ((⟨b i, u i⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), (a i).2.2)
      finite := finite_range _
      mem_surface := by
        rintro _ ⟨i, rfl⟩
        exact (hbu i).1
      framing_ne_zero := by
        rintro _ ⟨i, rfl⟩
        exact (hbu i).2
      position_injective := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
        have h' : (fun i => (a i).1) i = (fun i => (a i).1) j :=
          ((hb i).1.symm.trans (congrArg (f 0) h)).trans (hb j).1
        rw [hp h'] }
  have hoW : ∀ x ∈ openSquareOpens, o + x ∈ W := fun x hx => (hbox x hx).1
  have hsep : ∀ i, ∀ x ∈ openSquareOpens, b i ≠ o + x := by
    intro i x hx h
    have e := congrArg Prod.snd
      ((hb i).2.2.1.symm.trans ((congrArg (f 1) h).trans (hbox x hx).2.2))
    have hi : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast i.2
    have hlt : ((i : ℕ) + 1 : ℝ) / (2 * ((m : ℝ) + 1)) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    simp only at e
    linarith [hx.2.1]
  let shift : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C →
      SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C := fun Z =>
    Z.map (fun x => o + x) W hoW (add_right_injective o).injOn
      fun x hx => injective_of_det_pos (htrdet x hx)
  have hne : ∀ (Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C),
      ∀ z ∈ Q₀.pts, ∀ z' ∈ (shift Z).pts, z.1.proj ≠ z'.1.proj := by
    rintro Z _ ⟨i, rfl⟩ _ ⟨z, hz, rfl⟩
    exact hsep i _ (Z.mem_surface z hz)
  let EW := fun i => (E i).toSurface.map (fun x => o + x) W htr.contMDiff hoW
    (add_right_injective o).injOn htrdet
  have hdisj : ∀ i, Disjoint (SurfaceDiagram.verticals Q₀).support (EW i).support := by
    intro i
    rw [SurfaceDiagram.support_map]
    refine disjoint_left.2 ?_
    rintro z hz ⟨z', hz', rfl⟩
    rcases hz with hz | hz
    · obtain ⟨r, t, -, he⟩ := mem_iUnion.1 hz
      obtain ⟨j, hj⟩ : (Q₀.enum r).1 ∈ Q₀.pts := (Q₀.enum r).2
      refine hsep j z'.1 ((E i).toSurface.fst_mem_of_mem_support hz') ?_
      exact (congrArg (fun w => w.1.proj) hj).trans (congrArg Prod.fst he)
    · obtain ⟨r, -⟩ := mem_iUnion.1 hz
      exact r.elim0
  let T := fun i => (SurfaceDiagram.verticals Q₀).union (EW i) (hdisj i)
    (X := Q₀.union (shift X.toSurface) (hne _)) (Y := Q₀.union (shift Y.toSurface) (hne _))
    rfl rfl
  have hTfig : ∀ i t (ht : t ∈ Icc (0 : ℝ) 1) (m : Block),
      EqOn (fun x => f t (o + x)) m.app openSquareOpens →
      (T i).figure.map (f t) =
        (hf.image ht Q₀).cylinder ⊔ ((E i).figure.map (Block.tube fun _ => m)).toSurface := by
    intro i t ht m hm
    rw [show (T i).figure = _ from SurfaceDiagram.figure_union _ _ _ _ _, SurfaceFigure.map_sup,
      show (hf.image ht Q₀).cylinder = _ from SurfaceBoundary.cylinder_map _ _ _ _ _ _,
      (SurfaceDiagram.isVertical_verticals Q₀ : _ = _), show (EW i).figure = _ from
        SurfaceDiagram.figure_map _ _ _ _ _ _ _,
      SurfaceFigure.map_map _ (fun x => htr.contMDiff.mdifferentiableAt (by simp))
        (fun x => (hf.contMDiff_apply t).mdifferentiableAt (by simp)),
      Figure.toSurface_map_tube_const, ← Diagram.figure_toSurface]
    exact congrArg _ ((E i).toSurface.figure_map_congr hm)
  -- the boundaries at the two times
  have hmap : ∀ t (ht : t ∈ Icc (0 : ℝ) 1) (mb : Block),
      EqOn (fun x => f t (o + x)) mb.app openSquareOpens →
      ∀ (r v : Fin m → ℝ × ℝ), (∀ i, f t (b i) = r i ∧ fderiv ℝ (f t) (b i) (u i) = v i) →
      ∀ (Z D : Boundary C),
        D.pts = (range fun i => (r i, v i, (a i).2.2)) ∪
          (fun z => (mb.app z.1, mb.lin z.2.1, z.2.2)) '' Z.pts →
        hf.image ht (Q₀.union (shift Z.toSurface) (hne _)) = D.toSurface := by
    intro t ht mb hm r v hrv Z D hD
    refine SurfaceBoundary.ext_pts ?_
    show _ '' (range _ ∪ _ '' (_ '' Z.pts)) = _ '' D.pts
    rw [hD, image_union, image_union, ← range_comp, ← range_comp, image_image, image_image,
      image_image]
    refine congrArg₂ _ (congrArg range (funext fun i => ?_)) (image_congr fun z hz => ?_)
    · refine Prod.ext ?_ rfl
      refine Bundle.TotalSpace.ext (hrv i).1 (heq_of_eq ?_)
      show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) (b i) (u i) = v i
      rw [mfderiv_eq_fderiv]
      exact (hrv i).2
    · refine Prod.ext ?_ rfl
      refine Bundle.TotalSpace.ext (hm (Z.mem_openSquare z hz)) (heq_of_eq ?_)
      show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) (o + z.1)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y : ℝ × ℝ => o + y) z.1 z.2.1) = mb.lin z.2.1
      exact (congrArg _ (htrd _ _)).trans (hfd t mb hm _ (Z.mem_openSquare z hz) _)
  have hQrange : Q.pts = range fun i => ((a i).1, (a i).2.1, (a i).2.2) := ha.symm
  have hA0 : ∀ (Z D : Boundary C), D.pts = Q.pts ∪
      (fun z => ((c.1 + 2 * s * (z.1.1 - 1 / 2), c.2 + s * (z.1.2 - 1 / 2)),
        (2 * s * z.2.1.1, s * z.2.1.2), z.2.2)) '' Z.pts →
      hf.image (left_mem_Icc.2 zero_le_one) (Q₀.union (shift Z.toSurface) (hne _)) =
        D.toSurface := fun Z D hD =>
    hmap 0 _ m₀ h0 _ _ (fun i => ⟨(hb i).1, (hb i).2.1⟩) Z D (by
      rw [hD, hQrange]
      refine congrArg _ (image_congr fun z _ => ?_)
      rw [hm₀a, hm₀, Block.lin_rect])
  have hA1 : ∀ Z : Boundary C, hf.image (right_mem_Icc.2 zero_le_one)
      (Q₀.union (shift Z.toSurface) (hne _)) = (P.tensor Z).toSurface := fun Z =>
    hmap 1 _ Block.rHalf h1 _ _ (fun i => ⟨(hb i).2.2.1, (hb i).2.2.2⟩) Z _ (by
      show Boundary.movePt Block.lHalf '' P.pts ∪ _ = _
      rw [← range_comp]
      refine congrArg₂ _ (congrArg range (funext fun i => ?_)) rfl
      simp only [Function.comp_apply, Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl) <;> field_simp <;> ring)
  have hcyl0 : (hf.image (left_mem_Icc.2 zero_le_one) Q₀).cylinder = Q.cylinder.toSurface := by
    rw [← Boundary.cylinder_toSurface]
    refine congrArg SurfaceBoundary.cylinder (SurfaceBoundary.ext_pts ?_)
    show _ '' range _ = _ '' Q.pts
    rw [hQrange, ← range_comp, ← range_comp]
    refine congrArg range (funext fun i => Prod.ext ?_ rfl)
    refine Bundle.TotalSpace.ext (hb i).1 (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f 0) (b i) (u i) = (a i).2.1
    rw [mfderiv_eq_fderiv]
    exact (hb i).2.1
  have hcyl1 : (hf.image (right_mem_Icc.2 zero_le_one) Q₀).cylinder =
      (P.cylinder.map (Block.tube fun _ => Block.lHalf)).toSurface := by
    have hl := Block.isRect_lHalf
    have hlinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Block.lHalf.app x) :=
      fun x => injective_of_det_pos (by
        rw [mfderiv_eq_fderiv, det_plane]
        simp [Block.fderiv_app, Block.lHalf, Block.lin_rect])
    rw [Figure.toSurface_map_tube_const, ← Boundary.cylinder_toSurface,
      ← SurfaceBoundary.cylinder_map P.toSurface Block.lHalf.app openSquareOpens
        (fun x hx => hl.app_mem hx) (Block.app_injective (by norm_num [Block.lHalf])).injOn
        fun x _ => hlinj x]
    refine congrArg SurfaceBoundary.cylinder (SurfaceBoundary.ext_pts ?_)
    show _ '' range _ = _ '' (_ '' range _)
    rw [← range_comp, ← range_comp, ← range_comp]
    refine congrArg range (funext fun i => Prod.ext ?_ rfl)
    refine Bundle.TotalSpace.ext ((hb i).2.2.1.trans ?_) (heq_of_eq ?_)
    · show _ = Block.lHalf.app (1 / 2, _)
      rw [Block.lHalf, Block.app_rect]
      exact Prod.ext (by ring) (by field_simp; ring)
    · show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f 1) (b i) (u i) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Block.lHalf.app (1 / 2, _) ((1 : ℝ), (0 : ℝ))
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
      refine ((hb i).2.2.2.trans ?_).trans (Block.fderiv_app _ _ _).symm
      rw [Block.lHalf, Block.lin_rect]
      exact Prod.ext (by ring) (by ring)
  choose H hH using fun i => F.exists_isTensor (E i)
  obtain ⟨p, q, hpq⟩ := SurfaceRibbonCat.exists_conj_of_isEmbeddingIsotopy k hf (hA0 X A hA)
    (hA0 Y B hB) (hA1 X) (hA1 Y) T S H (fun i => by
      rw [hTfig i 0 (left_mem_Icc.2 zero_le_one) m₀ h0, hcyl0, hfig, Figure.toSurface_sup]
      refine congrArg (fun G => _ ⊔ Figure.toSurface ((E i).figure.map G)) (funext fun x => ?_)
      simp only [Block.tube, hm₀a])
    (fun i => by
      rw [hTfig i 1 (right_mem_Icc.2 zero_le_one) Block.rHalf h1, hcyl1,
        (hH i : _ = _), (hF : _ = _), Figure.toSurface_sup])
  exact ⟨H, p, q, hH, hpq⟩

end RibbonGraphB

end
