/-
Decorated cobordisms read backwards.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.AlgebraicTopology.PullbackOn
import Canon.Lemmas.CGP.Union.Figure
import Canon.Lemmas.RibbonGraph.Det3
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.RibbonGraph.TurnedDiagram

/-!
# Decorated cobordisms read backwards

The drawing of the ribbon graph of a decorated cobordism is turned over, and the embedding of the
drawing is composed with the reflection of the height, so that every point of the graph keeps its
place in the manifold.

## Main definitions

* `Published5.TurnedCobordism.turnGraph T g`: the ribbon graph `T` in the bordism read backwards,
  its coupons coloured by `g`.
* `Published5.TurnedCobordism.IsAdmissibleAt M x`: the component of `x` in the decorated cobordism
  `M` is admissible.
* `Published5.TurnedCobordism.turn M g hM`: the decorated cobordism `M` from `S` to `S'` read
  backwards, from `S'` to `S`.

## Main results

* `Published5.TurnedCobordism.fst_figure_turnGraph`,
  `Published5.TurnedCobordism.snd_figure_turnGraph`: the ribbons and the coupons of the turned
  graph.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB CGP CategoryTheory Filter QuantumGroup.UnrolledSl2 RibbonGraphB Set
open BordismPresentation.ModularFunctor (figure_turnedDiagram flipSquare flipSquare_mem
  turnSquare turnSquare_turnSquare turnVec turnVec_apply turnedDiagram)

noncomputable section

namespace Published5.TurnedCobordism

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

/-- The map `(x, y, z) ↦ (x, y, 1 - z)`, which turns the cube upside down. -/
private def flipHeight (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, 1 - p.2.2)

/-- Turning the cube twice gives the cube. -/
private theorem flipHeight_flipHeight (p : ℝ × ℝ × ℝ) : flipHeight (flipHeight p) = p := by
  simp [flipHeight]

/-- Turning the cube is smooth. -/
private theorem contDiff_flipHeight : ContDiff ℝ ∞ flipHeight :=
  contDiff_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_const.sub (contDiff_snd.comp contDiff_snd)))

/-- The differential of turning the cube. -/
private theorem hasFDerivAt_flipHeight (p : ℝ × ℝ × ℝ) : HasFDerivAt flipHeight turnVec p :=
  BordismPresentation.ModularFunctor.hasFDerivAt_flipHeight p

/-- Turning the cube keeps the open cube. -/
private theorem flipHeight_mem_openCube {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) :
    flipHeight p ∈ openCube := by
  obtain ⟨h1, h2, h3⟩ := hp
  have h4 : 0 < 1 - p.2.2 := sub_pos.2 h3
  have h5 : 1 - p.2.2 < 1 := sub_lt_self 1 h2
  exact ⟨h1, h4, h5⟩

/-- The reflection of the height changes the sign of determinants. -/
theorem det3_turnVec (a b c : ℝ × ℝ × ℝ) :
    det3 (turnVec a) (turnVec b) (turnVec c) = -det3 a b c := by
  simp only [det3, turnVec_apply]
  ring

/-- Turning the cube reverses the orientation of space. -/
private theorem preservesAt_neg_flipHeight (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) flipHeight p := by
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg (n := 3) finrank_space finrank_space
    (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord) rfl rfl ?_
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) flipHeight p
      ((Module.Basis.ofEquivFun spaceCoord) i)) =
      fun i => turnVec ((Module.Basis.ofEquivFun spaceCoord) i) := by
    funext i
    rw [mfderiv_eq_fderiv]
    exact DFunLike.congr_fun (hasFDerivAt_flipHeight p).fderiv _
  have h := det_spaceBasis fun i => turnVec ((Module.Basis.ofEquivFun spaceCoord) i)
  rw [spaceBasis_apply.1, spaceBasis_apply.2.1, spaceBasis_apply.2.2, det3_turnVec] at h
  refine lt_of_eq_of_lt ((congrArg (Module.Basis.ofEquivFun spaceCoord).det hfun).trans h) ?_
  norm_num [det3]

theorem flipHeight_mem_openCube_iff {p : ℝ × ℝ × ℝ} : flipHeight p ∈ openCube ↔ p ∈ openCube :=
  ⟨fun h => flipHeight_flipHeight p ▸ flipHeight_mem_openCube h, flipHeight_mem_openCube⟩

section Graph

variable {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W)
  (g : ∀ c, T.diagram.graph.baseColour T.diagram.colouring.ribbon c true ⟶
    T.diagram.graph.baseColour T.diagram.colouring.ribbon c false)

/-- The points of a turned diagram are the turned points. -/
theorem support_turnedDiagram :
    (turnedDiagram T.diagram g).support = flipHeight ⁻¹' T.diagram.support := by
  have hinv : Function.Involutive flipHeight := flipHeight_flipHeight
  have hsq : flipSquare '' unitSquare = unitSquare :=
    Subset.antisymm (image_subset_iff.2 fun _ => flipSquare_mem) fun q hq =>
      ⟨flipSquare q, flipSquare_mem hq, congrArg Subtype.val (turnSquare_turnSquare ⟨q, hq⟩)⟩
  rw [← hinv.image_eq_preimage_symm, Diagram.support, Diagram.support, image_union, image_iUnion,
    image_iUnion]
  refine congrArg₂ (· ∪ ·) (iUnion_congr fun ρ =>
    image_comp flipHeight (T.diagram.strand ρ) _) (iUnion_congr fun c => ?_)
  change (flipHeight ∘ T.diagram.plaque c ∘ flipSquare) '' unitSquare = _
  rw [image_comp, image_comp, hsq]

omit [NeZero r] in
/-- The ends of a turned graph. -/
theorem isProductEnd_turned {F : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    {top : Bool} {x : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F}
    (h : IsProductEnd c N φ top x p) :
    IsProductEnd c (flipHeight ⁻¹' N) (φ ∘ flipHeight) (!top) x p := by
  obtain ⟨hc, hs, g, k, U, δ, hU, hxU, hδ, hk, hk', hlim, hg, hgv, hφ⟩ := h
  refine ⟨hc, hs, g, fun u => 1 - k u, U, δ, hU, hxU, hδ, continuousOn_const.sub hk,
    fun u hu => ⟨by linarith [(hk' u hu).2], by linarith [(hk' u hu).1]⟩, ?_, hg, hgv,
    fun w hw u hu => ?_⟩
  · have e : level (!top) = 1 - level top := by cases top <;> simp [level]
    rw [e]
    exact tendsto_const_nhds.sub hlim
  · simpa [flipHeight] using hφ w hw u hu

theorem nonempty_preimage {N : Set (ℝ × ℝ × ℝ)} (h : N.Nonempty) : (flipHeight ⁻¹' N).Nonempty :=
  h.elim fun p hp => ⟨flipHeight p, by rwa [mem_preimage, flipHeight_flipHeight]⟩

/-- The ribbon graph `T` of the bordism `W`, run backwards, as a ribbon graph of the bordism read
backwards, with the coupons coloured by `g`. -/
def turnGraph : CobordismGraph (S := S') (S' := S) W.reverse where
  bottom := T.top
  top := T.bottom
  diagram := turnedDiagram T.diagram g
  nhd := flipHeight ⁻¹' T.nhd
  chart h := T.chart (h.elim fun p hp => ⟨flipHeight p, hp⟩) ∘ flipHeight
  isOpen_nhd := T.isOpen_nhd.preimage contDiff_flipHeight.continuous
  support_subset_nhd := by
    rw [support_turnedDiagram]
    exact fun p hp => T.support_subset_nhd ⟨hp.1, flipHeight_mem_openCube hp.2⟩
  contMDiffOn_chart h :=
    (T.contMDiffOn_chart _).comp contDiff_flipHeight.contMDiff.contMDiffOn fun _ hp => hp
  injOn_chart h := (T.injOn_chart _).comp
    (Function.LeftInverse.injective flipHeight_flipHeight).injOn fun _ hp => hp
  preservesAt_chart h p hp :=
    (Manifold.Orientation.preservesAt_neg_neg_iff.2 (T.preservesAt_chart _ (flipHeight p) hp)).comp
      (preservesAt_neg_flipHeight p)
      (((T.contMDiffOn_chart _).contMDiffAt (T.isOpen_nhd.mem_nhds hp)).mdifferentiableAt (by simp))
      (hasFDerivAt_flipHeight p).differentiableAt.mdifferentiableAt
  bottom_end a ha := by
    obtain ⟨p, hp, h, H⟩ := T.top_end a ha
    exact ⟨p, hp, nonempty_preimage h, isProductEnd_turned H⟩
  marks_bottom p hp := by
    obtain ⟨a, ha, h, H⟩ := T.marks_top p hp
    exact ⟨a, ha, nonempty_preimage h, isProductEnd_turned H⟩
  top_end a ha := by
    obtain ⟨p, hp, h, H⟩ := T.bottom_end a ha
    exact ⟨p, hp, nonempty_preimage h, isProductEnd_turned H⟩
  marks_top p hp := by
    obtain ⟨a, ha, h, H⟩ := T.marks_bottom p hp
    exact ⟨a, ha, nonempty_preimage h, isProductEnd_turned H⟩

/-- The turned graph has the same points in the bordism. -/
theorem support_turnGraph : (turnGraph T g).support = T.support := by
  have hinv : Function.Involutive flipHeight := flipHeight_flipHeight
  have h1 : (turnGraph T g).diagram.support ∩ openCube =
      flipHeight ⁻¹' (T.diagram.support ∩ openCube) := by
    change (turnedDiagram T.diagram g).support ∩ openCube = _
    rw [support_turnedDiagram]
    ext p
    exact and_congr_right fun _ => flipHeight_mem_openCube_iff.symm
  have h2 (h) : (turnGraph T g).chart h '' ((turnGraph T g).diagram.support ∩ openCube) =
      T.chart (h.elim fun p hp => ⟨flipHeight p, hp⟩) '' (T.diagram.support ∩ openCube) := by
    rw [h1]
    change (T.chart _ ∘ flipHeight) '' _ = _
    rw [image_comp, image_preimage_eq _ hinv.surjective]
  have h : (⋃ h, (turnGraph T g).chart h '' ((turnGraph T g).diagram.support ∩ openCube)) =
      ⋃ h, T.chart h '' (T.diagram.support ∩ openCube) :=
    Subset.antisymm (iUnion_subset fun h => (h2 h).le.trans
      (subset_iUnion (fun h => T.chart h '' (T.diagram.support ∩ openCube)) _))
      (iUnion_subset fun h => (h2 (nonempty_preimage h)).ge.trans
        (subset_iUnion (fun h => (turnGraph T g).chart h ''
          ((turnGraph T g).diagram.support ∩ openCube)) _))
  exact (congrArg (fun t => t ∪ W.outEnd '' (MarkedPoint.pt '' S'.marks) ∪
    W.inEnd '' (MarkedPoint.pt '' S.marks)) h).trans (union_right_comm _ _ _)

/-- The points of the ribbons of the turned graph. -/
theorem fst_figure_turnGraph : (turnGraph T g).figure.1 =
    (fun z => ⟨z.1, -z.2.1, z.2.2⟩) '' T.figure.1 := by
  have key : ∀ h, ∀ w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r,
      w.1 ∈ T.nhd → _ := fun h w hw =>
    BordismPresentation.ModularFunctor.pushPoint_comp_flipHeight (w := w)
      (((T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hw)).mdifferentiableAt (by simp))
  ext z
  constructor
  · intro hz
    obtain ⟨h, w, hw, hc, rfl⟩ := ((turnGraph T g).mem_figure_fst_iff z).1 hz
    obtain ⟨w₀, hw₀, rfl⟩ := (congrArg Prod.fst (figure_turnedDiagram T.diagram g)).le hw
    have hc₀ : w₀.1 ∈ openCube := flipHeight_mem_openCube_iff.1 hc
    have hN := T.support_subset_nhd ⟨T.diagram.mem_support_of_mem_figure_fst hw₀, hc₀⟩
    exact ⟨_, (T.mem_figure_fst_iff _).2 ⟨⟨_, hN⟩, w₀, hw₀, hc₀, rfl⟩, (key _ w₀ hN).symm⟩
  · rintro ⟨_, hz, rfl⟩
    obtain ⟨h, w₀, hw₀, hc₀, rfl⟩ := (T.mem_figure_fst_iff _).1 hz
    have hN := T.support_subset_nhd ⟨T.diagram.mem_support_of_mem_figure_fst hw₀, hc₀⟩
    exact ((turnGraph T g).mem_figure_fst_iff _).2 ⟨nonempty_preimage h, _,
      (congrArg Prod.fst (figure_turnedDiagram T.diagram g)).ge (mem_image_of_mem _ hw₀),
      flipHeight_mem_openCube (p := w₀.1) hc₀, key h w₀ hN⟩

/-- The coupons of the turned graph. -/
theorem snd_figure_turnGraph : (turnGraph T g).figure.2 =
    {w | ∃ h c, w = (T.chart h ∘ unitSquare.domRestrict (T.diagram.plaque c) ∘ turnSquare,
      Arrow.mk (g c))} := by
  have hcomp : ∀ h c, (T.chart h ∘ flipHeight) ∘
      (flipHeight ∘ unitSquare.domRestrict (T.diagram.plaque c) ∘ turnSquare) =
        T.chart h ∘ unitSquare.domRestrict (T.diagram.plaque c) ∘ turnSquare := fun h c =>
    funext fun q => congrArg (T.chart h) (flipHeight_flipHeight _)
  ext z
  constructor
  · intro hz
    obtain ⟨h, w, hw, rfl⟩ := ((turnGraph T g).mem_figure_snd_iff z).1 hz
    obtain ⟨c, rfl⟩ := (congrArg Prod.snd (figure_turnedDiagram T.diagram g)).le hw
    exact ⟨_, c, Prod.ext (hcomp _ c) rfl⟩
  · rintro ⟨h, c, rfl⟩
    exact ((turnGraph T g).mem_figure_snd_iff _).2 ⟨nonempty_preimage h, _,
      (congrArg Prod.snd (figure_turnedDiagram T.diagram g)).ge (mem_range_self c),
      Prod.ext (hcomp h c) rfl⟩

/-- The identity map from the complement of the turned ribbon graph to the complement of the ribbon
graph. -/
def turnComplement : C(↥(turnGraph T g).supportᶜ, ↥T.supportᶜ) where
  toFun z := ⟨z.1, fun h => z.2 ((support_turnGraph T g).ge h)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem mapsTo_turnComplement :
    MapsTo (turnComplement T g) (turnGraph T g).basePoints T.basePoints :=
  fun _ h => h.symm

/-- The identity map from the complement of the ribbon graph to the complement of the turned ribbon
graph. -/
def turnComplementInv : C(↥T.supportᶜ, ↥(turnGraph T g).supportᶜ) where
  toFun z := ⟨z.1, fun h => z.2 ((support_turnGraph T g).le h)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- A class of the complement of the ribbon graph is the restriction, along the identity map, of
the same class of the complement of the turned ribbon graph. -/
theorem isPullbackOn_turnComplement
    (c : relativeCohomology ℤ ↥T.supportᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) T.basePoints 1) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id c
      (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        (turnComplement T g) (mapsTo_turnComplement T g) c) :=
  relativeCohomology.IsPullbackOn.symm (f := id)
    ⟨turnComplement T g, mapsTo_turnComplement T g, fun _ => rfl, rfl⟩ continuous_id
    (fun _ => rfl) (fun _ hy h => hy ((support_turnGraph T g).le h)) fun _ hy => hy.symm

end Graph

theorem flipHeight_eq (p : ℝ × ℝ × ℝ) : flipHeight p = (0, 0, 1) + turnVec p := by
  simp [flipHeight, turnVec_apply, sub_eq_add_neg]

/-- The reflection of space in a horizontal plane reverses its orientation. -/
theorem preservesAt_turnVec (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) turnVec p := by
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg (n := 3) finrank_space finrank_space
    (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord) rfl rfl ?_
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) turnVec p
      ((Module.Basis.ofEquivFun spaceCoord) i)) =
      fun i => turnVec ((Module.Basis.ofEquivFun spaceCoord) i) := by
    funext i
    rw [mfderiv_eq_fderiv, turnVec.fderiv]
    rfl
  have h := det_spaceBasis fun i => turnVec ((Module.Basis.ofEquivFun spaceCoord) i)
  rw [spaceBasis_apply.1, spaceBasis_apply.2.1, spaceBasis_apply.2.2, det3_turnVec] at h
  refine lt_of_eq_of_lt ((congrArg (Module.Basis.ofEquivFun spaceCoord).det hfun).trans h) ?_
  norm_num [det3]

section Cobordism

/-- The condition of a decorated cobordism on the component of the point `x`: the class takes a
value outside `ℤ / 2ℤ` on a closed curve in it, or a ribbon in it has a projective colour. -/
def IsAdmissibleAt (M : DecoratedCobordism S S') (x : M.toBordismB.carrier) : Prop :=
  (∃ (y : ↥(M.graph.support)ᶜ) (γ : Path y y),
    (y : M.toBordismB.carrier) ∈ connectedComponent x ∧
      ∀ n : ℤ, relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
        M.cohomologyClass ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
    ∃ (h : M.graph.nhd.Nonempty) (ρ : Fin M.graph.diagram.graph.ribbons) (s : ℝ),
      s ∈ Ioo (0 : ℝ) 1 ∧ M.graph.chart h (M.graph.diagram.strand ρ s) ∈ connectedComponent x ∧
      Projective (M.graph.diagram.colouring.ribbon ρ)

variable (M : DecoratedCobordism S S')
  (g : ∀ c, M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon c true ⟶
    M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon c false)
  (hM : ∀ x, Disjoint (connectedComponent x) (range M.toBordismB.outEnd) → IsAdmissibleAt M x)

/-- The decorated cobordism `M` from `S` to `S'` read backwards, from `S'` to `S`: with the opposite
orientation, the turned graph, the same class and minus its weight. -/
def turn : DecoratedCobordism S' S where
  toBordismB := M.toBordismB.reverse
  graph := turnGraph M.graph g
  cohomologyClass := relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    (turnComplement M.graph g) (mapsTo_turnComplement M.graph g) M.cohomologyClass
  restrict_in := M.restrict_out.trans (isPullbackOn_turnComplement M.graph g M.cohomologyClass)
  restrict_out := M.restrict_in.trans (isPullbackOn_turnComplement M.graph g M.cohomologyClass)
  compatible ρ := by
    obtain ⟨h, p, u, v, y, γ, ⟨s, hs, hp, hdisc, hdet⟩, hN, hγ, hdeg⟩ := M.compatible ρ
    have hm (a b : ℝ) : flipHeight (flipHeight p + a • turnVec u + b • turnVec v) =
        p + a • u + b • v := by
      have h : flipHeight p + a • turnVec u + b • turnVec v = flipHeight (p + a • u + b • v) := by
        simp only [flipHeight_eq, map_add, map_smul, add_assoc]
      rw [h, flipHeight_flipHeight]
    refine ⟨nonempty_preimage h, flipHeight p, turnVec u, turnVec v,
      turnComplementInv M.graph g y, γ.map (turnComplementInv M.graph g).continuous,
      ⟨s, hs, congrArg flipHeight hp, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro a b hab h
      change _ ∈ (turnedDiagram M.graph.diagram g).support at h
      rw [support_turnedDiagram, mem_preimage, hm] at h
      exact hdisc a b hab h
    · change 0 < det3 (turnVec u) (turnVec v) (outward (!M.graph.diagram.graph.dir ρ) •
        deriv (flipHeight ∘ M.graph.diagram.strand ρ) s)
      have hd : outward (!M.graph.diagram.graph.dir ρ) =
          -outward (M.graph.diagram.graph.dir ρ) := by
        cases M.graph.diagram.graph.dir ρ <;> simp [outward]
      have h := det3_smul_right u v
        (outward (M.graph.diagram.graph.dir ρ) • deriv (M.graph.diagram.strand ρ) s) (-1)
      rw [neg_one_smul] at h
      rw [((hasFDerivAt_flipHeight _).comp_hasDerivAt s
        ((M.graph.diagram.strand_contDiff ρ).differentiable (by simp) s).hasDerivAt).deriv,
        ← map_smul, det3_turnVec, hd, neg_smul, h]
      linarith
    · intro a b hab
      change flipHeight _ ∈ M.graph.nhd
      rw [hm]
      exact hN a b hab
    · intro t
      refine (hγ t).trans ?_
      change _ = M.graph.chart _ (flipHeight _)
      rw [hm]
    · rw [relativeCohomology.evalLoop_map (turnComplement M.graph g)
        (mapsTo_turnComplement M.graph g)
        (γ.map (turnComplementInv M.graph g).continuous) M.cohomologyClass]
      exact hdeg
  weight := -M.weight
  admissible x hx := by
    refine (hM x hx).imp ?_ ?_
    · rintro ⟨y, γ, hy, hγ⟩
      refine ⟨turnComplementInv M.graph g y,
        γ.map (turnComplementInv M.graph g).continuous, hy, fun n h => hγ n (Eq.trans ?_ h)⟩
      exact (relativeCohomology.evalLoop_map (turnComplement M.graph g)
        (mapsTo_turnComplement M.graph g)
        (γ.map (turnComplementInv M.graph g).continuous) M.cohomologyClass).symm
    · rintro ⟨h, ρ, s, hs, hx', hP⟩
      refine ⟨nonempty_preimage h, ρ, s, hs, ?_, hP⟩
      change M.graph.chart _ (flipHeight (flipHeight (M.graph.diagram.strand ρ s))) ∈ _
      rwa [flipHeight_flipHeight (M.graph.diagram.strand ρ s)]

/-- The class of a decorated cobordism read backwards is the restriction of its class. -/
theorem isPullbackOn_turn :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
      (turn M g hM).cohomologyClass M.cohomologyClass :=
  ⟨turnComplement M.graph g, mapsTo_turnComplement M.graph g, fun _ => rfl, rfl⟩

end Cobordism

end Published5.TurnedCobordism
