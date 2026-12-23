import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.LevelTori
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.LevelStrands
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.StarAssembly
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.SimplexSide

/-!
# The level set as a space in blocks

The part of the level set of a combinatorial 4-manifold inside a 4-simplex is the exterior of the
block of the simplex by the projection from its barycentre, the parts of the tetrahedra are the
faces at the fingers, and the tori over the triangles meet the blocks along the rims of the arcs
with the same meridional angle. So pictures of the two blocks picture the level set in stars along
the tubes of the row of blocks, the torus over a triangle along the chain of strands at it.

## Main definitions

* `Canon.CraneYetter.BlockPicture.comap`: a block picture carried back along a map;
* `Canon.CraneYetter.levelPart`, `Canon.CraneYetter.blockCoord`: the parts of the level set and
  the coordinates of a block on them.

## Main results

* `Canon.CraneYetter.exists_levelPicture`: the level set pictured in stars.
-/

open Set Function Topology

noncomputable section

namespace Canon.CraneYetter

open OrderedSimplicialComplex

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A block picture carried back along a map that is continuous and injective on a set and takes
it onto the pictured one, faces and rims to faces and rims in the given coordinates and angles. -/
def BlockPicture.comap {A : BlockArcs} {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    {R : Set X} {R' : Set X'} {face : Fin 5 → Set X} {face' : Fin 5 → Set X'}
    {coord : Fin 5 → X → ℂ × ℝ} {coord' : Fin 5 → X' → ℂ × ℝ} {rim : Fin 10 → Set X}
    {rim' : Fin 10 → Set X'} {angle : Fin 10 → X → Circle} {angle' : Fin 10 → X' → Circle}
    (P : BlockPicture A R' face' coord' rim' angle') (f : X → X') (hf : ContinuousOn f R)
    (hinj : InjOn f R) (himg : f '' R = R') (hface : ∀ k, ∀ y ∈ R, y ∈ face k ↔ f y ∈ face' k)
    (hcoord : ∀ k, ∀ y ∈ R ∩ face k, coord k y = coord' k (f y))
    (hrim : ∀ j, ∀ y ∈ R, y ∈ rim j ↔ f y ∈ rim' j)
    (hangle : ∀ j, ∀ y ∈ R ∩ rim j, angle j y = angle' j (f y)) :
    BlockPicture A R face coord rim angle where
  picture y := P.picture (f y)
  continuousOn_picture :=
    P.continuousOn_picture.comp hf fun _ hy => himg ▸ mem_image_of_mem f hy
  injOn_picture := P.injOn_picture.comp hinj fun _ hy => himg ▸ mem_image_of_mem f hy
  image_picture := by rw [← image_image, himg, P.image_picture]
  mem_face_iff k y hy :=
    (hface k y hy).trans (P.mem_face_iff k _ (himg ▸ mem_image_of_mem f hy))
  picture_face k y hy := by
    rw [hcoord k y hy]
    exact P.picture_face k _ ⟨himg ▸ mem_image_of_mem f hy.1, (hface k y hy.1).1 hy.2⟩
  mem_rim_iff j y hy := (hrim j y hy).trans (P.mem_rim_iff j _ (himg ▸ mem_image_of_mem f hy))
  picture_rim j y hy := by
    rw [hangle j y hy]
    exact P.picture_rim j _ ⟨himg ▸ mem_image_of_mem f hy.1, (hrim j y hy.1).1 hy.2⟩

variable {V : Type} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)

/-- The part of the level set inside a simplex, as a set of points of the level set. -/
def levelPart (f : Finset V) : Set (levelSet W.toAbstractSimplicialComplex level) :=
  Subtype.val ⁻¹' simplexPiece W.toAbstractSimplicialComplex level corner f

variable {W}

/-- The coordinates of a point of the level set in the block of a 4-simplex. -/
def blockCoord (ξ : W.Simplex 4) (y : levelSet W.toAbstractSimplicialComplex level) : Fin 5 → ℝ :=
  simplexProj (y.1 ∘ ξ.1)

/-- In a part inside a 4-simplex the coordinates on its vertices are those of a point of the
level set of the simplex. -/
theorem comp_mem_simplexRegion {ξ : W.Simplex 4}
    {y : levelSet W.toAbstractSimplicialComplex level} (hy : y ∈ levelPart W ξ.vertices) :
    y.1 ∘ ξ.1 ∈ simplexRegion level corner := by
  have hm : Finset.univ.map ⟨ξ.1, ξ.injective⟩ = ξ.vertices := Finset.map_eq_image _ _
  exact (pieceCoord (by simp) ⟨ξ.1, ξ.injective⟩ (hm ▸ ξ.2.2)
    (⟨y.1, hm.symm ▸ hy⟩ : simplexPiece W.toAbstractSimplicialComplex level corner _)).2

/-- A block is charted by its coordinates on the part inside its 4-simplex. -/
theorem blockCoord_chart (ξ : W.Simplex 4) :
    ContinuousOn (blockCoord ξ) (levelPart W ξ.vertices) ∧
      InjOn (blockCoord ξ) (levelPart W ξ.vertices) ∧
      blockCoord ξ '' levelPart W ξ.vertices = blockExterior level corner := by
  have hm : Finset.univ.map ⟨ξ.1, ξ.injective⟩ = ξ.vertices := Finset.map_eq_image _ _
  let h := simplexHomeomorph (K := W.toAbstractSimplicialComplex) (c := level) (d := corner)
    (by simp : 4 ≤ Fintype.card (Fin 5)) level_pos ⟨ξ.1, ξ.injective⟩ (hm ▸ ξ.2.2)
  let F : levelPart W ξ.vertices →
      simplexPiece W.toAbstractSimplicialComplex level corner
        (Finset.univ.map ⟨ξ.1, ξ.injective⟩) := fun y => ⟨y.1.1, hm.symm ▸ y.2⟩
  have hF : ∀ y, blockCoord ξ y.1 = (h (F y)).1 := fun y => rfl
  refine ⟨?_, fun y hy y' hy' e => ?_, Subset.antisymm ?_ fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hFc : Continuous F :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact continuous_subtype_val.comp (h.continuous.comp hFc)
  · have := h.injective (Subtype.ext (((hF ⟨y, hy⟩).symm.trans e).trans (hF ⟨y', hy'⟩)))
    exact Subtype.ext (congrArg (fun x => x.1) this :)
  · rintro _ ⟨y, hy, rfl⟩
    exact hF ⟨y, hy⟩ ▸ (h (F ⟨y, hy⟩)).2
  · obtain ⟨x, hx⟩ := h.surjective ⟨z, hz⟩
    have hx' : x.1 ∈ simplexPiece W.toAbstractSimplicialComplex level corner ξ.vertices :=
      hm ▸ x.2
    exact ⟨⟨x.1, hx'.1⟩, hx', congrArg Subtype.val hx⟩

/-- The block of a 4-simplex pictures the part of the level set inside it, its fingers the parts
of the tetrahedra in the charts of the tetrahedra and its arcs the rims at their triangles. -/
theorem nonempty_levelBlockPicture {A : BlockArcs} {H : (Fin 4 → ℝ) → ℂ × ℝ}
    {g : Circle ≃ₜ Circle} (ξ : W.Simplex 4)
    (P : BlockPicture A (blockExterior (ι := Fin 5) level corner)
      (blockFaceSet (isPositive W ξ))
      (fun k y => if fingerSign (isPositive W ξ) k
        then H (y ∘ (fingerFace (isPositive W ξ) k).succAbove)
        else fingerMirror (H (y ∘ (fingerFace (isPositive W ξ) k).succAbove)))
      blockRim fun j y => g (meridian (arcTriangle j) y)) :
    Nonempty (BlockPicture A (levelPart W ξ.vertices)
      (fun k => levelPart W (fingerSide W ξ k).1.vertices)
      (fun k => faceChart (fun τ y => H (y.1 ∘ τ.1)) (fingerSide W ξ k))
      (fun a => blockCoord ξ ⁻¹' blockRim a)
      fun a y => g (meridian (arcSimplex ξ a).1 y.1)) := by
  obtain ⟨hc, hi, himg⟩ := blockCoord_chart ξ
  have h4 : 4 ≤ Fintype.card (Fin 5) := by simp
  refine ⟨P.comap (blockCoord ξ) hc hi himg (fun k y hy => ?_) (fun k y hy => ?_)
    (fun _ _ _ => Iff.rfl) fun a y hy => ?_⟩
  · rw [fingerSide_eq]
    exact (mem_simplexPiece_face_iff W ξ _ hy).trans
      (eq_zero_iff_simplexProj h4 level_pos (comp_mem_simplexRegion hy) _)
  · obtain ⟨hy, hface⟩ := hy
    rw [fingerSide_eq] at hface
    have h0 := (mem_simplexPiece_face_iff W ξ _ hy).1 hface
    rw [show blockCoord ξ y = y.1 ∘ ξ.1 from simplexProj_eq_self
      (fun i => PLSmoothing.nonneg_of_mem y.2.1 _) h0, fingerSide_eq, faceChart]
    rfl
  · have hx := comp_mem_simplexRegion hy.1
    show _ = g (meridian (arcTriangle a) (simplexProj (y.1 ∘ ξ.1)))
    rw [meridian_simplexProj
      (card_mul_least_lt_one (by simp) hx.1 (hx.2.1.symm ▸ level_pos))]
    rfl

variable (W)

/-- The level set is a space in blocks, with tori that have the angle `g` of the meridional one
as first coordinate. -/
theorem exists_isPicturedSpace (g : Circle ≃ₜ Circle) :
    ∃ torus : W.Simplex 2 → Circle × ℂ → levelSet W.toAbstractSimplicialComplex level,
      IsPicturedSpace (fingerSide W) (fun ξ : W.Simplex 4 => levelPart W ξ.vertices)
        (fun τ : W.Simplex 3 => levelPart W τ.vertices)
        (fun ξ a => blockCoord ξ ⁻¹' blockRim a)
        (fun ξ a y => g (meridian (arcSimplex ξ a).1 y.1)) torus arcSimplex := by
  have hcd : level + 3 * corner < 1 := by linarith [three_mul_corner_add_level_lt_one]
  obtain ⟨torus, htc, hteq, hregion, hrim, hmem, hmer, hcover⟩ :=
    exists_levelTori W level_pos corner_pos hcd (fun s => s.1) fun _ => rfl
  refine ⟨fun s p => torus s (g.symm p.1, p.2),
    fun ξ => isCompact_preimage_simplexPiece W _, fun ξ k => ?_, fun ξ η hne y hy => ?_,
    fun s => ?_, fun s s' p hp p' hp' e => ?_, fun s p hp => ?_, fun ξ s p hp hy => ?_,
    fun y => ?_⟩
  · refine preimage_mono (simplexPiece_mono ?_)
    rw [fingerSide_eq, Simplex.vertices_face]
    exact Finset.erase_subset _ _
  · obtain ⟨τ, hτ, hrange⟩ :=
      exists_tetrahedron_of_mem_inter W three_mul_corner_add_level_lt_one hne hy
    have finger : ∀ ζ : W.Simplex 4, ζ ∈ range (fun b => (W.coface τ b).1) →
        ∃ k, (fingerSide W ζ k).1 = τ := by
      rintro _ ⟨b, rfl⟩
      obtain ⟨k, hk⟩ := (fingerFace_bijective (isPositive W (W.coface τ b).1)).2
        (W.coface τ b).2
      exact ⟨k, by rw [fingerSide_eq, hk]; exact W.face_coface τ b⟩
    exact ⟨τ, hτ, finger ξ (hrange (mem_insert _ _)),
      finger η (hrange (mem_insert_of_mem _ rfl))⟩
  · exact ((htc s).comp ((g.symm.continuous.comp continuous_fst).prodMk
      continuous_snd)).continuousOn
  · obtain ⟨hs, h⟩ := hteq s s' (g.symm p.1, p.2) hp (g.symm p'.1, p'.2) hp' e
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact ⟨hs, Prod.ext (g.symm.injective h1) h2⟩
  · exact hregion s (g.symm p.1, p.2) hp
  · obtain ⟨hn, hsub⟩ := hrim s ξ (g.symm p.1, p.2) hp hy
    obtain ⟨a, ha⟩ := exists_arcSimplex_eq hsub
    refine ⟨hn, a, ha, ?_, by
      rw [ha]
      show g (meridian s.1 _) = _
      rw [hmer, g.apply_symm_apply]⟩
    have hs := hmem s (g.symm p.1, p.2)
    set x := torus s (g.symm p.1, p.2)
    have hd := ((mem_simplexPiece_iff_drop_eq W ξ hs).1 hy).1
    have hxr := comp_mem_simplexRegion hy
    have h4 : 4 ≤ Fintype.card (Fin 5) := by simp
    have hx0 : ∀ v, v ∉ range ξ.1 → x.1 v = 0 := fun v hv =>
      hy.2.2 v fun h => hv (by simpa [Simplex.vertices] using h)
    refine ⟨(drop_eq_iff_simplexProj h4 level_pos hxr).1 ?_, fun u hu i => ?_⟩
    · rwa [drop, ← ranked_comp ξ.injective (PLSmoothing.nonneg_of_mem x.2.1) hx0 (by simp),
        ← ranked_comp ξ.injective (PLSmoothing.nonneg_of_mem x.2.1) hx0 (by simp)]
    · have hle : x.1 (ξ.1 u) + corner ≤ x.1 (ξ.1 (arcTriangle a i)) := by
        refine hs.2 _ ?_ _ fun h => hu ?_
        · rw [← ha]
          exact Finset.mem_image_of_mem (arcSimplex ξ a).1 (Finset.mem_univ i)
        · rw [← ha] at h
          obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
          exact ⟨j, ξ.injective hj⟩
      have hlt := card_mul_least_lt_one (by simp) hxr.1 (hxr.2.1.symm ▸ level_pos)
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      simp only [comp_apply]
      linarith [corner_pos]
  · exact (hcover y).imp id fun ⟨s, p, hp, e⟩ => ⟨s, (g p.1, p.2), hp, by simpa using e⟩

/-- The blocks of the 4-simplices at their places in the row of the word are a row of blocks. -/
theorem isBlockRow_level {A : Bool → BlockArcs} (hend : ∀ b, (A b).endAt = arcEnd b) :
    IsBlockRow (blockRow W) (capRow W) strandUp (simplexPlace W)
      (fun ξ => A (isPositive W ξ)) (fingerSide W) where
  paired := isPairedRow_capRow W
  injective_place := simplexPlace_injective
  idxOf_side := idxOf_fingerSide
  exists_side x := by
    obtain ⟨p, hp⟩ := fingerSide_bijective.2 x
    exact ⟨p.1, p.2, hp⟩
  side_fst_ne ξ k l hkl e := by
    refine idxOf_capRow_fingerSide_ne ξ hkl ?_
    have half : ∀ x : W.Simplex 3 × Bool,
        (capRow W).idxOf x / 2 = (capRow W).idxOf (x.1, true) / 2 := by
      rintro ⟨c, b⟩
      obtain ⟨h0, h1⟩ := idxOf_capRow c
      cases b
      · show (capRow W).idxOf (c, false) / 2 = (capRow W).idxOf (c, true) / 2
        omega
      · rfl
    rw [half, e, ← half]
  sideForward_endAt ξ a e := by
    rw [hend, sideForward, strandUp_rev, Bool.not_not, ite_self, strandUp_arcEnd]

/-- **The level set pictured in stars.** Pictures of the blocks of both signs with common charts,
and tubes along the picture of the row of blocks, picture the level set in stars along the arches
of the tubes, with the regions inside the 4-simplices and the torus over a triangle along the
component of the strands at it. -/
theorem exists_levelPicture {A : Bool → BlockArcs} (hend : ∀ b, (A b).endAt = arcEnd b)
    {H : (Fin 4 → ℝ) → ℂ × ℝ} {g : Circle ≃ₜ Circle}
    (P : ∀ b, BlockPicture (A b) (blockExterior (ι := Fin 5) level corner) (blockFaceSet b)
      (fun k y => if fingerSign b k then H (y ∘ (fingerFace b k).succAbove)
        else fingerMirror (H (y ∘ (fingerFace b k).succAbove)))
      blockRim fun j y => g (meridian (arcTriangle j) y))
    {K : Link} {tube : Fin K.numComponents → ℝ × ℂ → E}
    {ring : W.Simplex 3 → Fin K.numComponents}
    {comp : (W.Simplex 3 × Bool) × Fin 4 → Fin K.numComponents}
    (T : IsPicturedTubes (blockRow W) (capRow W) strandUp (simplexPlace W)
      (fun ξ => A (isPositive W ξ)) (fingerSide W) K tube ring comp)
    (B : RowArcs (blockRow W) (capRow W) strandUp (W.Simplex 4 × Fin 10))
    (hleft : ∀ ξ a, B.left (ξ, a) = (fingerSide W ξ (arcEnd (isPositive W ξ) a false).1,
      (arcEnd (isPositive W ξ) a false).2))
    (hright : ∀ ξ a, B.right (ξ, a) = (fingerSide W ξ (arcEnd (isPositive W ξ) a true).1,
      (arcEnd (isPositive W ξ) a true).2))
    (hK : B.IsRowLink K) :
    ∃ Q : StarPicture (T.archSystem (isPairedRow_capRow W)) (W.Simplex 4) (W.Simplex 2)
        (levelSet W.toAbstractSimplicialComplex level),
      (∀ t, ∀ y ∈ Q.region t, ∀ v ∉ t.vertices, y.1 v = 0) ∧
        ∀ z, Q.strand (strandTriangle W z.1 z.2) = comp z := by
  obtain ⟨comp₀, hleg, -, -, -⟩ := hK.exists_comp (isPairedRow_capRow W)
    (fun z => strandTriangle W z.1 z.2) surjective_strandTriangle
    (linked_iff_strandTriangle_eq B hleft hright)
  have key : ∀ z, comp₀ (.inl (strandTriangle W z.1 z.2)) = comp z := by
    rintro ⟨x, m⟩
    have h25 := ChainMail.twentyFive_le_stepStart (capRow W).length
    have hH : ChainMail.archHeight (capRow W) = ChainMail.stepStart (capRow W).length + 16 := rfl
    obtain ⟨b, hb⟩ := T.side_tube x m 23 ⟨by norm_num, by linarith⟩ 0 (by norm_num)
    rw [Link.onSolidTorus, T.isOpenTubeFamily.core, strandPoint,
      sideCurve_of_le x (by simp; linarith)] at hb
    obtain ⟨r0, r1⟩ := rowRadius_mem (L' := capRow W) x m
    obtain ⟨s, hs⟩ := hleg x m ⟨23, ⟨by norm_num, by linarith⟩, rfl⟩
    refine (K.eq_imp _ _ s (Complex.arg (b : ℂ) / (2 * Real.pi)) (hs.trans ?_)).1
    rw [hb]
    simp [rowStrand, strandShift]
  obtain ⟨torus, S⟩ := exists_isPicturedSpace W g
  have R := isBlockRow_level W hend
  have hrange : range (fun s => comp₀ (.inl s)) = (range ring)ᶜ := by
    refine Subset.antisymm ?_ fun j hj => ?_
    · rintro _ ⟨s, rfl⟩
      obtain ⟨z, rfl⟩ := surjective_strandTriangle s
      show comp₀ (.inl (strandTriangle W z.1 z.2)) ∈ _
      rw [key]
      exact T.comp_notMem z
    · rcases T.cover j hj 1 0 (by norm_num) with ⟨x, m, rfl, -⟩ | ⟨ξ, a, rfl, -⟩ <;>
        exact ⟨_, key _⟩
  have htri : ∀ (ξ : W.Simplex 4) a, comp₀ (.inl (arcSimplex ξ a)) =
      comp (fingerSide W ξ ((A (isPositive W ξ)).endAt a false).1,
        ((A (isPositive W ξ)).endAt a false).2) := fun ξ a => by
    rw [hend, ← strandTriangle_arcEnd ξ a false]
    exact key (_, _)
  obtain ⟨Q, hregion, -, -, hstrand⟩ := S.exists_starPicture R T
    (fun ξ => (nonempty_levelBlockPicture ξ (P (isPositive W ξ))).some)
    (strand := fun s => comp₀ (.inl s)) (comp₀.injective.comp Sum.inl_injective) hrange htri
  refine ⟨Q, fun t y hy => ?_, fun z => by rw [hstrand]; exact key z⟩
  rw [hregion] at hy
  exact hy.2.2

end Canon.CraneYetter

end
