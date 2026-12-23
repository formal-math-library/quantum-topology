/-
The orientation of a tetrahedron at an end of a collapsed cobordism.
-/
import Canon.Lemmas.CobordismProgram.Realization.ChainWeights
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.SurfaceInjection
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.CollapsedManifold
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.DerivativeSign
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.CollarCoordinates
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.PositiveOrdering

/-!
# Tetrahedra at an end

A triangulation of a collapsed cobordism need not be differentiable at a face on an end, but is a
homeomorphism there.  Continued below the face by the collar, a parametrisation of the tetrahedron
becomes an injective map of a ball, and the derivatives of such a map have one sign.  So a
tetrahedron whose face is positively oriented, the vertex off the end last, is not negatively
oriented when the collar preserves the orientations.

## Main results

* `ShortProofs.TuraevViroExtended.isOpenEmbedding_mk_collar`
* `ShortProofs.TuraevViroExtended.not_isPositiveOrderingOver_neg_of_face`
-/

open Set Filter Function Topology TriangulationB Module
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

open BordismB

variable {M N M' N' : ClosedOrientedManifold 1} {S S' : BordismB M N} {S₀ : BordismB M' N'}
  (W : BordismB.TwoBordism S S')

/-- The points of a collar of the half line times a surface over inner points of the surface. -/
def collarInterior (S₀ : BordismB M' N') : Set (EuclideanHalfSpace 1 × S₀.carrier) :=
  {p | p.2 ∉ (𝓡∂ (1 + 1)).boundary S₀.carrier}

/-- Over inner points of the surface a collar missing the collapsed side stays open and injective
after the collapse. -/
theorem isOpenEmbedding_mk_collar {κ : EuclideanHalfSpace 1 × S₀.carrier → W.carrier}
    (hκ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ κ)
    (hκi : Injective κ) (hside : ∀ p ∈ collarInterior S₀, κ p ∉ outSide W) :
    IsOpenEmbedding fun p : collarInterior S₀ => Quot.mk W.SameSegment (κ p) := by
  have ho : IsOpen (collarInterior S₀) :=
    ((𝓡∂ (1 + 1)).isClosed_boundary (M := S₀.carrier) (n := ∞) (by simp)).isOpen_compl.preimage
      continuous_snd
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quot_mk.comp (hκ.contMDiff.continuous.comp continuous_subtype_val))
    (fun p q h => Subtype.ext (hκi (congrArg Subtype.val
      ((isOpenEmbedding_mk_compl_outSide W).injective
        (a₁ := ⟨κ p, hside _ p.2⟩) (a₂ := ⟨κ q, hside _ q.2⟩) h)))) fun O hO => ?_
  have hO' : IsOpen ((Subtype.val : ((outSide W)ᶜ : Set W.carrier) → W.carrier) ⁻¹'
      (κ '' (Subtype.val '' O))) :=
    (hκ.isOpenMap _ (ho.isOpenMap_subtype_val O hO)).preimage continuous_subtype_val
  convert (isOpenEmbedding_mk_compl_outSide W).isOpenMap _ hO' using 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨κ p, hside _ p.2⟩, ⟨p, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨⟨y, hy⟩, ⟨p, ⟨p', hp, rfl⟩, hpy⟩, rfl⟩
    exact ⟨p', hp, congrArg (Quot.mk _) hpy⟩

/-- The closed upper part of the open simplex of space over the open triangle. -/
def upperSimplex : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | 0 < y 0 ∧ 0 < y 1 ∧ 0 ≤ y 2 ∧ y 0 + y 1 + y 2 < 1}

/-- The barycentric coordinates on the closed upper part. -/
def upperBarycentric (y : upperSimplex) : stdSimplex ℝ (Fin 4) :=
  ⟨![1 - (y.1 0 + y.1 1 + y.1 2), y.1 0, y.1 1, y.1 2], fun i => by
    fin_cases i
    · simpa using y.2.2.2.2.le
    · exact y.2.1.le
    · exact y.2.2.1.le
    · exact y.2.2.2.1, by simp [Fin.sum_univ_four]; ring⟩

/-- Inside the simplex these are its barycentric coordinates. -/
theorem upperBarycentric_of_mem (t : openSimplex 3) (h : t.1 ∈ upperSimplex) :
    upperBarycentric ⟨t.1, h⟩ = barycentric t := by
  refine stdSimplex.ext (funext fun i => ?_)
  fin_cases i
  · show 1 - (t.1 0 + t.1 1 + t.1 2) = 1 - ∑ j, t.1 j
    rw [Fin.sum_univ_three]
  all_goals rfl

/-- On the bottom they are those of the triangle. -/
theorem upperBarycentric_of_eq_zero (y : upperSimplex) (h : y.1 2 = 0) (x : openSimplex 2)
    (h0 : y.1 0 = x.1 0) (h1 : y.1 1 = x.1 1) :
    upperBarycentric y = stdSimplex.map Fin.castSucc (barycentric x) := by
  have hval : ∀ j : Fin 3, stdSimplex.map Fin.castSucc (barycentric x) j.castSucc =
      barycentric x j := fun j => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_eq_single_of_mem j (by simp) fun b hb hne =>
        absurd (Fin.castSucc_injective _ (Finset.mem_filter.1 hb).2) hne]
  refine stdSimplex.ext (funext fun i => Fin.lastCases ?_ (fun j => ?_) i)
  · rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_zero fun b hb =>
      absurd (Finset.mem_filter.1 hb).2 (Fin.castSucc_ne_last b)]
    exact h
  · rw [hval]
    fin_cases j
    · show 1 - (y.1 0 + y.1 1 + y.1 2) = 1 - ∑ k, x.1 k
      rw [Fin.sum_univ_two, h, h0, h1, add_zero]
    · exact h0
    · exact h1

/-- The barycentric coordinates on the closed upper part are continuous. -/
theorem continuous_upperBarycentric : Continuous upperBarycentric := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- The barycentric coordinates on the closed upper part are injective. -/
theorem injective_upperBarycentric : Injective upperBarycentric := fun y z h => by
  have h' : ∀ j, upperBarycentric y j = upperBarycentric z j := fun j => by rw [h]
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact h' 1
  · exact h' 2
  · exact h' 3

/-- A map that extends a differentiable, orientation preserving map of an open subset is
differentiable and preserves the orientations at the points of the subset. -/
theorem preservesAt_and_mdifferentiableAt_of_eq_on_opens {E H M E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {O : TopologicalSpace.Opens M}
    {e : O → M'} {f : M → M'} (hfe : ∀ y : O, f y = e y) {y : O}
    (he : (o.restrictOpens O).PreservesAt o' e y) (hed : MDifferentiableAt I I' e y) :
    o.PreservesAt o' f y ∧ MDifferentiableAt I I' f y := by
  have hv := Manifold.isLocalDiffeomorph_subtype_val (n := 1) (I := I) O y
  have hd : MDifferentiableAt I I' f y := by
    have hli : hv.localInverse y.1 = y := hv.localInverse_eventuallyEq_left.eq_of_nhds
    refine ((hli.symm ▸ hed).comp y.1
      (hv.localInverse_contMDiffAt.mdifferentiableAt one_ne_zero)).congr_of_eventuallyEq ?_
    filter_upwards [hv.localInverse_eventuallyEq_right, O.isOpen.mem_nhds y.2] with x hx hxs
    show f x = e (hv.localInverse x)
    exact (hfe ⟨x, hxs⟩).trans (congrArg e (Subtype.ext hx.symm))
  exact ⟨Manifold.Orientation.PreservesAt.of_comp_right (j := (Subtype.val : O → M)) (w := y)
    (o.restrictOpens_preserves O y)
    (he.congr_of_eventuallyEq (Eventually.of_forall fun x => (hfe x).symm)) hd
    (hv.mdifferentiableAt one_ne_zero), hd⟩

/-- The chart at an inner point of a surface turns the orientation there into one of the plane,
which its inverse turns back nearby. -/
theorem exists_orientation_extChartAt (oS : Manifold.Orientation (𝓡∂ (1 + 1)) S₀.carrier)
    {q₀ : S₀.carrier} (hq₀ : (𝓡∂ (1 + 1)).IsInteriorPoint q₀) :
    ∃ oC : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
      oS.PreservesAt oC (extChartAt (𝓡∂ (1 + 1)) q₀) q₀ ∧
        MDifferentiableAt (𝓡∂ (1 + 1)) (𝓡 2) (extChartAt (𝓡∂ (1 + 1)) q₀) q₀ ∧
          ∀ᶠ z in 𝓝 (extChartAt (𝓡∂ (1 + 1)) q₀ q₀),
            oC.PreservesAt oS (extChartAt (𝓡∂ (1 + 1)) q₀).symm z ∧
              MDifferentiableAt (𝓡 2) (𝓡∂ (1 + 1)) (extChartAt (𝓡∂ (1 + 1)) q₀).symm z := by
  set c := extChartAt (𝓡∂ (1 + 1)) q₀
  have hcs : IsOpen c.source := isOpen_extChartAt_source q₀
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have hcd : HasMFDerivAt (𝓡∂ (1 + 1)) (𝓡 2) c q₀ (ContinuousLinearMap.id ℝ _) := by
    refine ⟨continuousAt_extChartAt q₀, ?_⟩
    refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin q₀] with z hz
      show c (c.symm z) = z
      exact c.right_inv hz
    · show c (c.symm (c q₀)) = c q₀
      rw [c.left_inv (mem_extChartAt_source q₀)]
  obtain ⟨oC, hoC⟩ : ∃ oC : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
      oS.PreservesAt oC c q₀ := by
    refine ⟨Manifold.Orientation.ofModel (𝓡 2) (oS.toFun q₀), LinearEquiv.refl ℝ _,
      fun w => (DFunLike.congr_fun hcd.mfderiv w).symm, ?_⟩
    refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
      (M := EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) _
  have hrange : range (𝓡∂ (1 + 1)) ∈ 𝓝 (c q₀) := mem_interior_iff_mem_nhds.1 hq₀
  have hsym : ∀ᶠ z in 𝓝 (c q₀), oC.PreservesAt oS c.symm z ∧
      MDifferentiableAt (𝓡 2) (𝓡∂ (1 + 1)) c.symm z := by
    have hC1 : ContMDiffAt (𝓡 2) (𝓡∂ (1 + 1)) 1 c.symm (c q₀) :=
      (contMDiffWithinAt_extChartAt_symm_range_self q₀).contMDiffAt hrange
    have hd : MDifferentiableAt (𝓡 2) (𝓡∂ (1 + 1)) c.symm (c q₀) :=
      hC1.mdifferentiableAt one_ne_zero
    refine Eventually.and (Manifold.Orientation.PreservesAt.eventually ?_ hC1) ?_
    · refine Manifold.Orientation.PreservesAt.of_comp_right hoC ?_ hd hcd.mdifferentiableAt
      exact (oS.preservesAt_id q₀).congr_of_eventuallyEq
        (eventually_of_mem (hcs.mem_nhds (mem_extChartAt_source q₀)) fun q hq =>
          (c.left_inv hq).symm)
    · filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 hC1] with z hz
      exact hz.mdifferentiableAt one_ne_zero
  exact ⟨oC, hoC, hcd.mdifferentiableAt, hsym⟩

variable {κ : EuclideanHalfSpace 1 × S₀.carrier → W.carrier}

/-- **A tetrahedron at an end is oriented by its face.**  Let the collar `κ` preserve the
orientations, let the ordering `v` be such that the face opposite its last vertex lies on the end,
and let the face be an oriented parametrisation of the end in the order of `v`.  Then `v` is not
positive for the opposite orientation. -/
theorem not_isPositiveOrderingOver_neg_of_face
    (hκ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ κ)
    (hκi : Injective κ) (hside : ∀ p ∈ collarInterior S₀, κ p ∉ outSide W)
    {oS : Manifold.Orientation (𝓡∂ (1 + 1)) S₀.carrier}
    {oW : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) W.carrier}
    (hor : (BordismB.halfLine.prod oS).Preserves oW κ)
    {U : TriangulationB W.Collapsed} {v : Fin 4 → Fin U.numVertices}
    {a : openSimplex 2 → S₀.carrier}
    (ha : ((Manifold.Orientation.euclidean 2).restrictOpens (openSimplex 2)).Preserves oS a)
    (hface : ∀ x, ∃ hy, U.toHomeomorph ⟨stdSimplex.map (v ∘ Fin.castSucc) (barycentric x), hy⟩ =
      Quot.mk _ (κ (Manifold.halfLineMk 0, a x))) :
    ¬ U.IsPositiveOrderingOver (-oW) (Quot.mk W.SameSegment) v := by
  classical
  rintro ⟨hv, hs, F, hF, hpres⟩
  have hF' : ∀ t, MDifferentiableAt (𝓡 3) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) F t := fun t =>
    mdifferentiableAt_of_preservesAt (hpres t)
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have hac : Continuous a :=
    continuous_iff_continuousAt.2 fun x => (mdifferentiableAt_of_preservesAt (ha x)).continuousAt
  -- the tetrahedron up to its face
  let Ψ : upperSimplex → W.Collapsed := fun y => U.toHomeomorph
    ⟨stdSimplex.map v (upperBarycentric y), U.complex.map_mem_realization v hs
      (fun j => Finset.mem_image_of_mem v (Finset.mem_univ j)) _⟩
  have hΨc : Continuous Ψ :=
    U.toHomeomorph.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.comp
      ((stdSimplex.continuous_map v).comp continuous_upperBarycentric)) _)
  have hΨi : Injective Ψ := fun y z h => by
    have h' := congrArg Subtype.val (U.toHomeomorph.injective h)
    exact injective_upperBarycentric (CobordismProgram.Realization.map_injective hv (stdSimplex.ext h'))
  have hΨF : ∀ (t : openSimplex 3) (h : t.1 ∈ upperSimplex),
      Ψ ⟨t.1, h⟩ = Quot.mk W.SameSegment (F t) := fun t h => by
    refine (congrArg U.toHomeomorph (Subtype.ext ?_)).trans (hF t).symm
    show (stdSimplex.map v (upperBarycentric ⟨t.1, h⟩) : Fin U.numVertices → ℝ) = _
    rw [upperBarycentric_of_mem t h]
  have hΨa : ∀ (y : upperSimplex) (x : openSimplex 2), y.1 2 = 0 → y.1 0 = x.1 0 →
      y.1 1 = x.1 1 → Ψ y = Quot.mk W.SameSegment (κ (Manifold.halfLineMk 0, a x)) := by
    intro y x h2 h0 h1
    obtain ⟨hy, e⟩ := hface x
    refine Eq.trans (congrArg U.toHomeomorph (Subtype.ext ?_)) e
    show (stdSimplex.map v (upperBarycentric y) : Fin U.numVertices → ℝ) = _
    rw [upperBarycentric_of_eq_zero y h2 x h0 h1, stdSimplex.map_comp_apply]
  have hai : Injective a := fun x x' e => by
    have hmem : ∀ z : openSimplex 2, (!₂[z.1 0, z.1 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈
        upperSimplex := fun z =>
      ⟨z.2.1 0, z.2.1 1, le_rfl, by simpa [Fin.sum_univ_two] using z.2.2⟩
    have h := hΨi ((hΨa ⟨_, hmem x⟩ x rfl rfl rfl).trans
      ((congrArg (fun q => Quot.mk W.SameSegment (κ (Manifold.halfLineMk 0, q))) e).trans
        (hΨa ⟨_, hmem x'⟩ x' rfl rfl rfl).symm))
    have h' := congrArg (fun y : upperSimplex => (y.1 0, y.1 1)) h
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · exact (Prod.mk.inj h').1
    · exact (Prod.mk.inj h').2
  -- the middle of the face
  let x₀ : openSimplex 2 := ⟨!₂[1 / 4, 1 / 4],
    fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  set q₀ := a x₀ with hq₀
  have hq₀i : (𝓡∂ (1 + 1)).IsInteriorPoint q₀ :=
    Manifold.isInteriorPoint_of_continuous_injective hac hai
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 2) (x := x₀))
  set c := extChartAt (𝓡∂ (1 + 1)) q₀ with hcdef
  have hcs : IsOpen c.source := isOpen_extChartAt_source q₀
  -- the collar after the collapse
  have hJ := isOpenEmbedding_mk_collar W hκ hκi hside
  let J : collarInterior S₀ → W.Collapsed := fun p => Quot.mk W.SameSegment (κ p)
  let p₀ : collarInterior S₀ := ⟨(Manifold.halfLineMk 0, q₀),
    fun hb => ((𝓡∂ (1 + 1)).isBoundaryPoint_iff_not_isInteriorPoint q₀).1 hb hq₀i⟩
  have : Nonempty (collarInterior S₀) := ⟨p₀⟩
  set e : OpenPartialHomeomorph (collarInterior S₀) W.Collapsed :=
    hJ.toOpenPartialHomeomorph J with hedef
  have heJ : ∀ p : collarInterior S₀, e.symm (J p) = p := fun p => e.left_inv (mem_univ p)
  have hJe : ∀ x ∈ range J, J (e.symm x) = x := by
    rintro x ⟨p, rfl⟩
    rw [heJ]
  let Θ : EuclideanHalfSpace 1 × S₀.carrier → CollarModel := fun p => (p.1.1, c p.2)
  have hΘi : InjOn Θ {p | p.2 ∈ c.source} := fun p hp p' hp' h =>
    Prod.ext (Subtype.ext (Prod.mk.inj h).1) (c.injOn hp hp' (Prod.mk.inj h).2)
  -- the tetrahedron in collar coordinates, continued below the face
  let upper : CollarModel → CollarModel := fun p =>
    if h : spaceOfCollar p ∈ upperSimplex then Θ (e.symm (Ψ ⟨_, h⟩)).1 else 0
  let aExt : EuclideanSpace ℝ (Fin 2) → S₀.carrier := fun x =>
    if h : x ∈ openSimplex 2 then a ⟨x, h⟩ else q₀
  have haExt : ∀ x (h : x ∈ openSimplex 2), aExt x = a ⟨x, h⟩ := fun x h => dif_pos h
  let lower : CollarModel → CollarModel := fun p => (p.1, c (aExt p.2))
  let g : CollarModel → CollarModel := fun p => if 0 ≤ p.1 0 then upper p else lower p
  set P₀ : CollarModel := (0, x₀.1) with hP₀
  have hL₀ : spaceOfCollar P₀ ∈ upperSimplex := by
    rw [spaceOfCollar_apply]
    refine ⟨?_, ?_, le_rfl, ?_⟩ <;> simp [hP₀, x₀]
    norm_num
  have hΨ₀ : Ψ ⟨_, hL₀⟩ = J p₀ := hΨa _ x₀ (by simp [spaceOfCollar_apply, hP₀])
    (by simp [spaceOfCollar_apply, hP₀]) (by simp [spaceOfCollar_apply, hP₀])
  -- a ball on which everything is defined
  have hcont0 : Continuous fun p : CollarModel => p.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_fst
  have hup : ∀ᶠ p in 𝓝 P₀, 0 ≤ p.1 0 → ∃ h : spaceOfCollar p ∈ upperSimplex,
      Ψ ⟨_, h⟩ ∈ range J ∧ (e.symm (Ψ ⟨_, h⟩)).1.2 ∈ c.source := by
    have h1 : ∀ᶠ p in 𝓝 P₀, 0 ≤ p.1 0 → spaceOfCollar p ∈ upperSimplex := by
      have hopen : IsOpen {p : CollarModel | 0 < (spaceOfCollar p) 0 ∧ 0 < (spaceOfCollar p) 1 ∧
          (spaceOfCollar p) 0 + (spaceOfCollar p) 1 + (spaceOfCollar p) 2 < 1} := by
        simp only [Set.ofPred_and]
        refine ((isOpen_lt continuous_const ?_).inter ((isOpen_lt continuous_const ?_).inter
          (isOpen_lt ?_ continuous_const))) <;> fun_prop
      filter_upwards [hopen.mem_nhds ⟨hL₀.1, hL₀.2.1, hL₀.2.2.2⟩] with p hp h0
      exact ⟨hp.1, hp.2.1, by simpa [spaceOfCollar_apply] using h0, hp.2.2⟩
    have hne : ContinuousAt e.symm (Ψ ⟨_, hL₀⟩) :=
      e.continuousAt_symm (hΨ₀ ▸ e.map_source (mem_univ p₀))
    have h2 : ∀ᶠ y in 𝓝 (⟨_, hL₀⟩ : upperSimplex),
        Ψ y ∈ range J ∧ (e.symm (Ψ y)).1.2 ∈ c.source := by
      refine Eventually.and (hΨc.continuousAt.preimage_mem_nhds
        (hJ.isOpen_range.mem_nhds (hΨ₀ ▸ mem_range_self p₀))) ?_
      refine (((continuous_snd.comp continuous_subtype_val).continuousAt.comp
        (hne.comp hΨc.continuousAt)).preimage_mem_nhds (hcs.mem_nhds ?_))
      show (e.symm (Ψ ⟨_, hL₀⟩)).1.2 ∈ c.source
      rw [hΨ₀, heJ]
      exact mem_extChartAt_source q₀
    obtain ⟨O, hO, hsub⟩ := mem_nhds_subtype _ _ _ |>.1 h2
    filter_upwards [h1, spaceOfCollar.continuous.continuousAt.preimage_mem_nhds hO] with p hp hpO h0
    exact ⟨hp h0, hsub (show (⟨_, hp h0⟩ : upperSimplex).1 ∈ O from hpO)⟩
  have hlow : ∀ᶠ p in 𝓝 P₀, p.2 ∈ openSimplex 2 ∧ aExt p.2 ∈ c.source := by
    have h1 : ∀ᶠ p in 𝓝 P₀, p.2 ∈ openSimplex 2 :=
      continuous_snd.continuousAt.preimage_mem_nhds ((openSimplex 2).isOpen.mem_nhds x₀.2)
    obtain ⟨O, hO, hsub⟩ := mem_nhds_subtype _ _ _ |>.1
      (hac.continuousAt.preimage_mem_nhds (hcs.mem_nhds (mem_extChartAt_source q₀)) :
        a ⁻¹' c.source ∈ 𝓝 x₀)
    filter_upwards [h1, continuous_snd.continuousAt.preimage_mem_nhds hO] with p hp hpO
    exact ⟨hp, by
      rw [haExt _ hp]
      exact hsub (show (⟨p.2, hp⟩ : openSimplex 2).1 ∈ O from hpO)⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hup.and hlow)
  set B : Set CollarModel := Metric.ball P₀ r
  have hupper : ∀ p (h : spaceOfCollar p ∈ upperSimplex),
      upper p = Θ (e.symm (Ψ ⟨_, h⟩)).1 := fun p h => dif_pos h
  have hseam : ∀ p ∈ B, p.1 0 = 0 → upper p = lower p := by
    intro p hp h0
    obtain ⟨h, -, -⟩ := (hball p hp).1 h0.ge
    have hx := (hball p hp).2.1
    rw [hupper p h, hΨa ⟨_, h⟩ ⟨p.2, hx⟩ (by simpa [spaceOfCollar_apply] using h0)
      (by simp [spaceOfCollar_apply]) (by simp [spaceOfCollar_apply])]
    have hmem : (Manifold.halfLineMk 0, a ⟨p.2, hx⟩) ∈ collarInterior S₀ := fun hb =>
      ((𝓡∂ (1 + 1)).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
        (Manifold.isInteriorPoint_of_continuous_injective hac hai
          (BoundarylessManifold.isInteriorPoint (I := 𝓡 2)))
    rw [show e.symm (Quot.mk W.SameSegment (κ (Manifold.halfLineMk 0, a ⟨p.2, hx⟩))) =
      ⟨_, hmem⟩ from heJ ⟨_, hmem⟩]
    refine Prod.ext (PiLp.ext fun i => ?_) (congrArg c (haExt _ hx).symm)
    rw [Subsingleton.elim i 0]
    exact ((halfLine_coord_eq_zero_iff _).2 rfl).trans h0.symm
  have hgc : ContinuousOn g B := by
    refine ContinuousOn.if (fun p hp => hseam p hp.1
      (frontier_le_subset_eq continuous_const hcont0 hp.2).symm) ?_ ?_
    · rw [(isClosed_le continuous_const hcont0).closure_eq]
      rw [continuousOn_iff_continuous_domRestrict]
      have hmem : ∀ p : ↥(B ∩ {p : CollarModel | 0 ≤ p.1 0}), spaceOfCollar p.1 ∈ upperSimplex :=
        fun p => ((hball p.1 p.2.1).1 p.2.2).1
      have hk : Continuous fun p : ↥(B ∩ {p : CollarModel | 0 ≤ p.1 0}) =>
          (e.symm (Ψ ⟨_, hmem p⟩)).1 := by
        refine continuous_subtype_val.comp (e.continuousOn_symm.comp_continuous (hΨc.comp
          ((spaceOfCollar.continuous.comp continuous_subtype_val).subtype_mk _)) fun p => ?_)
        obtain ⟨q, hq⟩ := ((hball p.1 p.2.1).1 p.2.2).2.1
        exact hq ▸ e.map_source (mem_univ q)
      have hc2 : Continuous fun p : ↥(B ∩ {p : CollarModel | 0 ≤ p.1 0}) =>
          Θ (e.symm (Ψ ⟨_, hmem p⟩)).1 :=
        (continuous_subtype_val.comp (continuous_fst.comp hk)).prodMk
          ((continuousOn_extChartAt q₀).comp_continuous (continuous_snd.comp hk) fun p =>
            ((hball p.1 p.2.1).1 p.2.2).2.2)
      exact hc2.congr fun p => (hupper p.1 (hmem p)).symm
    · refine ContinuousOn.prodMk continuousOn_fst ?_
      refine ContinuousOn.mono ?_ inter_subset_left
      refine (continuousOn_extChartAt q₀).comp ?_ fun p hp => (hball p hp).2.2
      have hax : ContinuousOn aExt (openSimplex 2 : Set (EuclideanSpace ℝ (Fin 2))) :=
        continuousOn_iff_continuous_domRestrict.2 (hac.congr fun x => (haExt x.1 x.2).symm)
      exact hax.comp continuousOn_snd fun p hp => (hball p hp).2.1
  have hgi : InjOn g B := by
    have hge : ∀ p ∈ B, 0 ≤ p.1 0 → 0 ≤ (g p).1 0 := fun p hp h0 => by
      obtain ⟨h, -⟩ := (hball p hp).1 h0
      simp only [g, if_pos h0, hupper p h]
      exact (e.symm (Ψ ⟨_, h⟩)).1.1.2
    have hlt : ∀ p, ¬ 0 ≤ p.1 0 → (g p).1 0 < 0 := fun p h0 => by
      simp only [g, if_neg h0]
      exact not_le.1 h0
    intro p hp p' hp' heq
    by_cases h0 : 0 ≤ p.1 0 <;> by_cases h0' : 0 ≤ p'.1 0
    · obtain ⟨h, hr1, hs1⟩ := (hball p hp).1 h0
      obtain ⟨h', hr2, hs2⟩ := (hball p' hp').1 h0'
      simp only [g, if_pos h0, if_pos h0', hupper p h, hupper p' h'] at heq
      have := congrArg J (Subtype.ext (hΘi hs1 hs2 heq) :
        e.symm (Ψ ⟨_, h⟩) = e.symm (Ψ ⟨_, h'⟩))
      rw [hJe _ hr1, hJe _ hr2] at this
      exact bijective_spaceOfCollar.1 (congrArg Subtype.val (hΨi this))
    · exact absurd (hge p hp h0) (heq ▸ not_le.2 (hlt p' h0'))
    · exact absurd (hge p' hp' h0') (heq ▸ not_le.2 (hlt p h0))
    · simp only [g, if_neg h0, if_neg h0', lower, Prod.mk.injEq] at heq
      obtain ⟨hx, hs1⟩ := (hball p hp).2
      obtain ⟨hx', hs2⟩ := (hball p' hp').2
      have := c.injOn hs1 hs2 heq.2
      rw [haExt _ hx, haExt _ hx'] at this
      exact Prod.ext heq.1 (congrArg Subtype.val (hai this))
  -- the orientation that the chart at the middle gives to the plane
  obtain ⟨oC, hoC, hcd, hsym⟩ := exists_orientation_extChartAt oS hq₀i
  rw [← hcdef] at hoC hcd hsym
  set oD := (Manifold.Orientation.euclidean 1).prod oC
  -- a point below the middle
  have hline : Tendsto (fun ε : ℝ => ((EuclideanSpace.single (0 : Fin 1) ε, x₀.1) : CollarModel))
      (𝓝 0) (𝓝 P₀) := by
    have h : Continuous fun ε : ℝ =>
        ((EuclideanSpace.single (0 : Fin 1) ε, x₀.1) : CollarModel) := by
      refine Continuous.prodMk ?_ continuous_const
      exact (PiLp.continuous_toLp 2 _).comp (continuous_single (A := fun _ : Fin 1 => ℝ) 0)
    have h' := h.tendsto 0
    rwa [show EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 by
      refine PiLp.ext fun i => ?_
      simp] at h'
  have hg₀ : g P₀ = ((0, c q₀) : CollarModel) := by
    simp only [g, hP₀, PiLp.zero_apply, le_refl, if_true]
    rw [hseam _ (Metric.mem_ball_self hr) rfl]
    exact Prod.ext rfl (congrArg c (haExt _ x₀.2))
  have hev : ∀ᶠ p in 𝓝 P₀, p ∈ B ∧ (oC.PreservesAt oS c.symm (g p).2 ∧
      MDifferentiableAt (𝓡 2) (𝓡∂ (1 + 1)) c.symm (g p).2) := by
    refine Eventually.and (Metric.ball_mem_nhds P₀ hr) ?_
    have hgP : ContinuousAt (fun p => (g p).2) P₀ :=
      continuous_snd.continuousAt.comp (hgc.continuousAt (Metric.ball_mem_nhds P₀ hr))
    have hsym' := hsym
    rw [show c q₀ = (g P₀).2 by rw [hg₀]] at hsym'
    exact hgP.tendsto.eventually hsym'
  obtain ⟨δ, hδ, hδev⟩ := Metric.eventually_nhds_iff.1 (hline.eventually hev)
  set P₁ : CollarModel := (EuclideanSpace.single (0 : Fin 1) (-(δ / 2)), x₀.1) with hP₁
  set P₂ : CollarModel := (EuclideanSpace.single (0 : Fin 1) (δ / 2), x₀.1) with hP₂
  obtain ⟨hP₁B, -⟩ := hδev (y := -(δ / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
  obtain ⟨hP₂B, hcsymm, hcsymmd⟩ := hδev (y := δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
  have hP₁h : P₁.1 0 < 0 := by simp [hP₁, hδ]
  have hP₂h : 0 < P₂.1 0 := by simp [hP₂, hδ]
  -- below, the map preserves the orientations by the choice of `oC`
  have hcaExt := preservesAt_and_mdifferentiableAt_of_eq_on_opens
    (o := Manifold.Orientation.euclidean 2) (f := fun x => c (aExt x))
    (e := fun x : openSimplex 2 => c (a x)) (fun x => congrArg c (haExt x.1 x.2)) (y := x₀)
    (Manifold.Orientation.PreservesAt.comp hoC (ha x₀) hcd
      (mdifferentiableAt_of_preservesAt (ha x₀)))
    (hcd.comp x₀ (mdifferentiableAt_of_preservesAt (ha x₀)))
  have hbelow : collarModelOrientation.PreservesAt oD g P₁ ∧
      MDifferentiableAt ((𝓡 1).prod (𝓡 2)) ((𝓡 1).prod (𝓡 2)) g P₁ := by
    have he : g =ᶠ[𝓝 P₁] Prod.map id fun x => c (aExt x) := by
      filter_upwards [hcont0.continuousAt.eventually (eventually_lt_nhds hP₁h)] with p hp
      simp only [g, if_neg (not_le.2 hp)]
      rfl
    refine ⟨?_, (mdifferentiableAt_id.prodMap hcaExt.2).congr_of_eventuallyEq he⟩
    exact (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
      hcaExt.1 mdifferentiableAt_id hcaExt.2).congr_of_eventuallyEq he.symm
  -- above, the map is differentiable and factors the parametrisation
  obtain ⟨hmem₂, hran₂, hsrc₂⟩ := (hball P₂ hP₂B).1 hP₂h.le
  set s₂ : EuclideanHalfSpace 1 × S₀.carrier := (e.symm (Ψ ⟨_, hmem₂⟩)).1 with hs₂
  have hgP₂ : g P₂ = Θ s₂ := by simp only [g, if_pos hP₂h.le, hupper P₂ hmem₂, hs₂]
  have hpos : 0 < (g P₂).1 0 := by
    let O : Set CollarModel := B ∩ {p | 0 < p.1 0}
    have hO : IsOpen O := Metric.isOpen_ball.inter (isOpen_lt continuous_const hcont0)
    have himg : IsOpen (g '' O) := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hO
      (hgc.mono inter_subset_left) (hgi.mono inter_subset_left)
    have hsub : g '' O ⊆ {p : CollarModel | 0 ≤ p.1 0} := by
      rintro _ ⟨p, hp, rfl⟩
      have hp0 : 0 ≤ p.1 0 := le_of_lt (show 0 < p.1 0 from hp.2)
      obtain ⟨h, -⟩ := (hball p hp.1).1 hp0
      show 0 ≤ (g p).1 0
      simp only [g, if_pos hp0, hupper p h]
      exact (e.symm (Ψ ⟨_, h⟩)).1.1.2
    obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 himg _ (mem_image_of_mem g ⟨hP₂B, hP₂h⟩)
    have hin : (g P₂).1 - EuclideanSpace.single (0 : Fin 1) (ρ / 2) ∈
        Metric.ball (g P₂).1 ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp [abs_of_pos hρ]
      linarith
    have := hsub (hρs (show ((g P₂).1 - EuclideanSpace.single (0 : Fin 1) (ρ / 2), (g P₂).2) ∈
      Metric.ball (g P₂) ρ by
        rw [← ball_prod_same]
        exact mk_mem_prod hin (Metric.mem_ball_self hρ)))
    simp only [mem_ofPred_eq, PiLp.sub_apply, PiLp.single_apply, if_true] at this
    linarith
  let back : CollarModel → W.carrier := fun p => κ (heightPoint p.1, c.symm p.2)
  obtain ⟨hhp, hhd⟩ := preservesAt_heightPoint hpos
  have hbackd : MDifferentiableAt ((𝓡 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) back (g P₂) :=
    ((hκ _).mdifferentiableAt (by simp)).comp (g P₂) (hhd.prodMap hcsymmd)
  have hback : oD.PreservesAt oW back (g P₂) :=
    Manifold.Orientation.PreservesAt.comp (f := Prod.map heightPoint c.symm) (hor _)
      (Manifold.Orientation.PreservesAt.prodMap hhp hcsymm hhd hcsymmd)
      ((hκ _).mdifferentiableAt (by simp)) (hhd.prodMap hcsymmd)
  let Fs : CollarModel → W.carrier := fun p =>
    if h : spaceOfCollar p ∈ openSimplex 3 then F ⟨_, h⟩ else κ s₂
  have hmem3 : ∀ᶠ p in 𝓝 P₂, spaceOfCollar p ∈ openSimplex 3 := by
    refine spaceOfCollar.continuous.continuousAt.preimage_mem_nhds
      ((openSimplex 3).isOpen.mem_nhds ⟨fun i => ?_, ?_⟩)
    · have := hmem₂
      fin_cases i
      · exact hmem₂.1
      · exact hmem₂.2.1
      · show 0 < (spaceOfCollar P₂) 2
        simpa [spaceOfCollar_apply] using hP₂h
    · rw [Fin.sum_univ_three]
      exact hmem₂.2.2.2
  have hfac : ∀ᶠ p in 𝓝 P₂, spaceOfCollar p ∈ openSimplex 3 ∧ ∃ q : collarInterior S₀,
      κ q = Fs p ∧ g p = Θ q ∧ q.1.2 ∈ c.source := by
    filter_upwards [hmem3, Metric.isOpen_ball.mem_nhds hP₂B,
      hcont0.continuousAt.eventually (eventually_gt_nhds hP₂h)] with p hp hpB hp0
    obtain ⟨h, hrn, hsr⟩ := (hball p hpB).1 hp0.le
    refine ⟨hp, e.symm (Ψ ⟨_, h⟩), ?_, by simp only [g, if_pos hp0.le, hupper p h], hsr⟩
    have hmk : Quot.mk W.SameSegment (κ (e.symm (Ψ ⟨_, h⟩)).1) =
        Quot.mk W.SameSegment (Fs p) := by
      rw [show Fs p = F ⟨_, hp⟩ from dif_pos hp]
      exact (hJe _ hrn).trans (hΨF ⟨_, hp⟩ h)
    exact ((collapsed_mk_eq_iff W).1 hmk).resolve_right fun ⟨y, u, _, hu, _⟩ =>
      hside _ (e.symm (Ψ ⟨_, h⟩)).2 ⟨(u, y), hu.symm⟩
  have hback_eq : Fs =ᶠ[𝓝 P₂] back ∘ g := hfac.mono fun p ⟨_, q, hq, hg, hqs⟩ => by
    rw [← hq, Function.comp_apply, hg]
    show κ q.1 = κ (heightPoint q.1.1.1, c.symm (c q.1.2))
    rw [c.left_inv hqs]
    exact congrArg κ (Prod.ext (Manifold.halfLineMk_coord q.1.1).symm rfl)
  have hmem32 : spaceOfCollar P₂ ∈ openSimplex 3 := hmem3.self_of_nhds
  have hsd : MDifferentiableAt ((𝓡 1).prod (𝓡 2)) (𝓡 3) spaceOfCollar P₂ := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact spaceOfCollar.differentiableAt.mdifferentiableAt
  let Fext : EuclideanSpace ℝ (Fin 3) → W.carrier := fun y =>
    if h : y ∈ openSimplex 3 then F ⟨y, h⟩ else κ s₂
  have hFext : ∀ y (h : y ∈ openSimplex 3), Fext y = F ⟨y, h⟩ := fun y h => dif_pos h
  obtain ⟨hFp, hFd⟩ : (Manifold.Orientation.euclidean 3).PreservesAt (-oW) Fext (spaceOfCollar P₂) ∧
      MDifferentiableAt (𝓡 3) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Fext (spaceOfCollar P₂) :=
    preservesAt_and_mdifferentiableAt_of_eq_on_opens
      (fun t => hFext t.1 t.2) (hpres ⟨_, hmem32⟩) (hF' _)
  have hFsp : collarModelOrientation.PreservesAt (-oW) Fs P₂ :=
    Manifold.Orientation.PreservesAt.comp hFp (preservesAt_spaceOfCollar P₂) hFd hsd
  have hFsd : MDifferentiableAt ((𝓡 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Fs P₂ :=
    hFd.comp P₂ hsd
  have hgd : MDifferentiableAt ((𝓡 1).prod (𝓡 2)) ((𝓡 1).prod (𝓡 2)) g P₂ := by
    have hκ₂ := hκ s₂
    have hFs₂ : Fs P₂ = κ s₂ := by
      obtain ⟨-, q, hq, hg, hqs⟩ := hfac.self_of_nhds
      rw [← hq]
      exact congrArg κ (hΘi hqs hsrc₂ (hg.symm.trans hgP₂))
    have hli : hκ₂.localInverse (κ s₂) = s₂ := hκ₂.localInverse_eventuallyEq_left.eq_of_nhds
    have hΘd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡 1).prod (𝓡 2)) Θ s₂ := by
      refine MDifferentiableAt.prodMap (f := fun h : EuclideanHalfSpace 1 => h.1) (g := c) ?_
        (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := 𝓡∂ (1 + 1))]))
      exact (𝓡∂ 1).mdifferentiableAt
    have hgl : g =ᶠ[𝓝 P₂] Θ ∘ hκ₂.localInverse ∘ Fs := by
      have hcl : ∀ᶠ p in 𝓝 P₂, ∀ q : collarInterior S₀, κ q = Fs p → g p = Θ q →
          q.1.2 ∈ c.source → hκ₂.localInverse (κ q.1) = q.1 := by
        have hn : ∀ᶠ p in 𝓝 P₂, ∀ h : spaceOfCollar p ∈ upperSimplex,
            hκ₂.localInverse (κ (e.symm (Ψ ⟨_, h⟩)).1) = (e.symm (Ψ ⟨_, h⟩)).1 := by
          have hl : ∀ᶠ y in 𝓝 (⟨_, hmem₂⟩ : upperSimplex),
              hκ₂.localInverse (κ (e.symm (Ψ y)).1) = (e.symm (Ψ y)).1 := by
            have hcs' : ContinuousAt (fun y => (e.symm (Ψ y)).1) (⟨_, hmem₂⟩ : upperSimplex) := by
              obtain ⟨q, hq⟩ := hran₂
              exact continuous_subtype_val.continuousAt.comp
                ((e.continuousAt_symm (hq ▸ e.map_source (mem_univ q))).comp hΨc.continuousAt)
            exact hcs'.tendsto.eventually hκ₂.localInverse_eventuallyEq_left
          obtain ⟨O, hO, hsub⟩ := mem_nhds_subtype _ _ _ |>.1 hl
          filter_upwards [spaceOfCollar.continuous.continuousAt.preimage_mem_nhds hO] with p hp h
          exact hsub (show (⟨_, h⟩ : upperSimplex).1 ∈ O from hp)
        filter_upwards [hn, Metric.isOpen_ball.mem_nhds hP₂B,
          hcont0.continuousAt.eventually (eventually_gt_nhds hP₂h)] with p hp hpB hp0 q _ hg hqs
        obtain ⟨h, -, hsr⟩ := (hball p hpB).1 hp0.le
        simp only [g, if_pos hp0.le, hupper p h] at hg
        rw [← hΘi hsr hqs hg]
        exact hp h
      filter_upwards [hfac, hcl] with p ⟨_, q, hq, hg, hqs⟩ hp
      rw [hg, comp_apply, comp_apply, ← hq, hp q hq hg hqs]
    refine MDifferentiableAt.congr_of_eventuallyEq (f₁ := g) ?_ hgl
    refine MDifferentiableAt.comp (I' := (𝓡∂ 1).prod (𝓡∂ (1 + 1))) P₂ ?_ ?_
    · rw [comp_apply, hFs₂, hli]
      exact hΘd
    · refine MDifferentiableAt.comp P₂ ?_ hFsd
      rw [hFs₂]
      exact hκ₂.localInverse_contMDiffAt.mdifferentiableAt (by simp)
  -- compare the two sides
  have hbc : collarModelOrientation.PreservesAt (-oW) (back ∘ g) P₂ :=
    hFsp.congr_of_eventuallyEq hback_eq
  have hA := (differentiableAt_of_mdifferentiableAt hbelow.2).hasFDerivAt
  have hB := (differentiableAt_of_mdifferentiableAt hgd).hasFDerivAt
  set A := fderiv ℝ g P₁
  set A' := fderiv ℝ g P₂
  have hA0 : A.det ≠ 0 := by
    obtain ⟨L, hL, -⟩ := hbelow.1
    rw [(hasMFDerivAt_of_hasFDerivAt hA).mfderiv] at hL
    let L' : CollarModel ≃ₗ[ℝ] CollarModel := L
    show LinearMap.det A.toLinearMap ≠ 0
    rw [show A.toLinearMap = L'.toLinearMap from LinearMap.ext fun w => (hL w).symm]
    exact (LinearEquiv.isUnit_det' L').ne_zero
  have hA'0 : A'.det ≠ 0 := by
    obtain ⟨L, hL, -⟩ := hbc
    rw [mfderiv_comp P₂ hbackd hgd, (hasMFDerivAt_of_hasFDerivAt hB).mfderiv] at hL
    have hinj : Injective A' := fun w w' h => L.injective <| (hL w).trans <|
      (congrArg (mfderiv ((𝓡 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) back (g P₂)) h).trans
        (hL w').symm
    show LinearMap.det A'.toLinearMap ≠ 0
    exact ((LinearMap.isUnit_iff_ker_eq_bot A'.toLinearMap).2 (LinearMap.ker_eq_bot.2 hinj)
      |>.map LinearMap.det).ne_zero
  have hsame : 0 < A.det ↔ 0 < A'.det :=
    det_pos_iff_of_injOn (by simp) Metric.isOpen_ball (convex_ball P₀ r).isPreconnected hgc hgi
      hP₁B hP₂B hA hB hA0 hA'0
  -- in both cases the map above preserves the same orientation as below
  have habove : collarModelOrientation.PreservesAt oD g P₂ := by
    rcases Manifold.Orientation.eq_euclidean_or_eq_neg oC with h | h
    · have hD : oD = collarModelOrientation := by simp only [oD, h]; rfl
      rw [hD] at hbelow ⊢
      exact (preservesAt_iff_det_pos hB hA'0).2
        (hsame.1 ((preservesAt_iff_det_pos hA hA0).1 hbelow.1))
    · have hD : oD = -collarModelOrientation := by
        simp only [oD, h, Manifold.Orientation.prod_neg]
        rfl
      rw [hD] at hbelow ⊢
      refine (Manifold.Orientation.preservesAt_or_neg _ _ ?_).resolve_left fun h' =>
        ((preservesAt_iff_det_pos hA hA0).2
          (hsame.2 ((preservesAt_iff_det_pos hB hA'0).1 h'))).not_neg hbelow.1
      rw [(hasMFDerivAt_of_hasFDerivAt hB).mfderiv]
      exact (A'.toContinuousLinearEquivOfDetNeZero hA'0).bijective
  exact (Manifold.Orientation.PreservesAt.comp hback habove hbackd hgd).not_neg hbc

end ShortProofs.TuraevViroExtended
