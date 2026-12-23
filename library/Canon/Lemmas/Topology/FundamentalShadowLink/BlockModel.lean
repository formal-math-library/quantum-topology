/-
Models of a fundamental shadow link by truncated tetrahedra.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.EdgeAngles
import Canon.Lemmas.Topology.FundamentalShadowLink.Fibres
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.TriangleMatching

/-!
# Block models

A block model for parameters `a` gives each block the shape of a truncated tetrahedron with the
angles `π |a|`, such that the truncation triangles match by isometries.  The pieces are the two
layers of each block; they cover the space without the cusps.

## Main results

* `FundamentalShadowLink.BlockModel`, `eventually_nonempty_blockModel`.
* `FundamentalShadowLink.BlockModel.glue_eq_iff`: the fibres of the pieces.
* `FundamentalShadowLink.BlockModel.isOpen_of_preimage`: the pieces give the topology.
-/

noncomputable section

open Matrix Set Topology Filter
open UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g) (a : ConnectedComponents D.link → ℝ)

/-- The points of the block of a vertex off the cusps. -/
def openBlock (v : Fin g) : Set Block :=
  {q | Quot.mk D.Glued (v, q, false) ∉ Hyperbolic.deformedLinkVolume.cusps D.link a}

/-- The block of a vertex without the cusps. -/
abbrev OpenBlock (v : Fin g) : Type := ↥(D.openBlock a v)

/-- The layer is irrelevant for being off the cusps. -/
theorem notMem_cusps_layer {v : Fin g} (q : D.OpenBlock a v) (b : Bool) :
    Quot.mk D.Glued (v, q.1, b) ∉ Hyperbolic.deformedLinkVolume.cusps D.link a := fun h =>
  q.2 ((D.mk_mem_cusps_iff a v q.1 false).2 ((D.mk_mem_cusps_iff a v q.1 b).1 h))

/-- Truncated tetrahedra with the angles of the parameters, as the blocks, with matched
triangles. -/
structure BlockModel where
  /-- The tetrahedron of a vertex. -/
  tet : Fin g → TruncatedTetrahedron
  angles_eq : ∀ v, (tet v).angles = D.edgeAngle a v
  nearRegular : ∀ v, IsNearRegular (tet v).vertexGram
  small : ∀ v j, Real.pi * |a (D.strand v j)| < Real.pi / 3
  /-- The point of the block of a point of the tetrahedron. -/
  block : ∀ v, (tet v).body ≃ₜ D.OpenBlock a v
  block_eq_zero : ∀ v X i, (block v X).1.1 i = 0 ↔ (tet v).faceCoord X.1 i = 0
  block_eq_two_thirds : ∀ v X i,
    (block v X).1.1 i = 2 / 3 ↔ ((tet v).vertexGram *ᵥ (tet v).faceCoord X.1) i = 0
  /-- The isometry across the triangle at an end. -/
  across : Fin g → Fin 4 → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace
  across_coord : ∀ v i X j, j ≠ i →
    (tet (D.partner (v, i)).1).faceCoord (across v i X) (D.gluing (v, i) j) =
      (tet v).faceCoord X j
  across_trunc : ∀ v i X,
    ((tet (D.partner (v, i)).1).vertexGram *ᵥ
        (tet (D.partner (v, i)).1).faceCoord (across v i X)) (D.gluing (v, i) i) /
        √(-(tet (D.partner (v, i)).1).vertexGram (D.gluing (v, i) i) (D.gluing (v, i) i)) =
      -(((tet v).vertexGram *ᵥ (tet v).faceCoord X) i / √(-(tet v).vertexGram i i))
  across_mem : ∀ v i X, X ∈ (tet v).body → ((tet v).vertexGram *ᵥ (tet v).faceCoord X) i = 0 →
    across v i X ∈ (tet (D.partner (v, i)).1).body
  block_across : ∀ v i (X : (tet v).body) (Y : (tet (D.partner (v, i)).1).body),
    ((tet v).vertexGram *ᵥ (tet v).faceCoord X.1) i = 0 → Y.1 = across v i X.1 →
    (block (D.partner (v, i)).1 Y).1 = permBlock (D.gluing (v, i)) (block v X).1

variable {a}

/-- **For small parameters there is a block model.** -/
theorem eventually_nonempty_blockModel :
    ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ), Nonempty (D.BlockModel a) := by
  filter_upwards [D.eventually_exists_tetrahedra] with a ⟨hsmall, T, hT⟩
  have hang : ∀ v i j k, j ≠ i → k ≠ i →
      gramMatrix (T (D.partner (v, i)).1).angles (D.gluing (v, i) j) (D.gluing (v, i) k) =
        gramMatrix (T v).angles j k :=
    fun v i j k => gramMatrix_edgeAngle_gluing (fun w => (hT w).1) v i j k
  choose G hG using fun v i => exists_matching (hang v i) (hT v).2 (hT (D.partner (v, i)).1).2
  have hblock : ∀ v, ∃ e : (T v).body ≃ₜ D.OpenBlock a v,
      ∀ (X : (T v).body) (i : Fin 4), ((e X).1.1 i = 0 ↔ (T v).faceCoord X.1 i = 0) ∧
        ((e X).1.1 i = 2 / 3 ↔ ((T v).vertexGram *ᵥ (T v).faceCoord X.1) i = 0) ∧
        (((T v).vertexGram *ᵥ (T v).faceCoord X.1) i = 0 → ∀ j, j ≠ i → (e X).1.1 j =
          (T v).faceCoord X.1 j / (3 * ∑ k ∈ Finset.univ.erase i, (T v).faceCoord X.1 k)) := by
    intro v
    obtain ⟨e₁, he₁⟩ := (T v).exists_homeomorph_openPolytope
    obtain ⟨e₂, he₂⟩ := exists_homeomorph_blockSet (hT v).2
    have hc : ∀ q : Block, q.1 ∈ cuspEdges (T v).vertexGram ↔
        Quot.mk D.Glued (v, q, false) ∈ Hyperbolic.deformedLinkVolume.cusps D.link a := by
      intro q
      rw [D.mk_mem_cusps_iff]
      refine exists_congr fun i => exists_congr fun j => and_congr_right fun hij => ?_
      rw [vertexGram_eq_sq_iff (fun w => (hT w).1) hsmall v hij, and_comm]
    let e₃ : ↥(blockSet \ cuspEdges (T v).vertexGram) ≃ₜ D.OpenBlock a v :=
      { toFun := fun b => ⟨(⟨b.1, b.2.1⟩ : Block), fun h => b.2.2 ((hc _).2 h)⟩
        invFun := fun q => ⟨q.1.1, q.1.2, fun h => q.2 ((hc q.1).1 h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by
          exact ((continuous_subtype_val.subtype_mk fun b => b.2.1 :
            Continuous fun b : ↥(blockSet \ cuspEdges (T v).vertexGram) =>
              (⟨b.1, b.2.1⟩ : Block))).subtype_mk _
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          have h1 : Continuous fun q : D.OpenBlock a v => (q.1 : Block) := continuous_subtype_val
          exact Continuous.comp (continuous_subtype_val (p := fun b => _)) h1 }
    refine ⟨(e₁.trans e₂).trans e₃, fun X i => ?_⟩
    have hs := ((T v).sum_faceCoord_pos X.2)
    obtain ⟨h0, h23, hf⟩ := he₂ (e₁ X) i
    rw [he₁ X, mulVec_smul] at h23 hf
    rw [he₁ X] at h0
    simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero, hs.ne', false_or] at h0 h23 hf
    refine ⟨h0, h23, fun hw j hj => (hf hw j hj).trans ?_⟩
    have := Finset.add_sum_erase Finset.univ ((T v).faceCoord X.1) (Finset.mem_univ i)
    rw [inv_mul_eq_div, inv_mul_eq_div, one_sub_div hs.ne', ← this, add_sub_cancel_left]
    field_simp
    exact mul_div_mul_right _ _ (this.trans_ne hs.ne')
  choose e he using hblock
  refine ⟨⟨T, fun v => (hT v).1, fun v => (hT v).2, hsmall, e, fun v X i => (he v X i).1,
    fun v X i => (he v X i).2.1, G, fun v i X j hj => (hG v i X).1 j hj,
    fun v i X => (hG v i X).2, ?_, ?_⟩⟩
  · intro v i X hX hw
    refine (mem_body_of_matched (hang v i) (hT _).2 hX hw (hG v i X).1 ?_).1
    have := (hG v i X).2
    rw [hw, zero_div, neg_zero, div_eq_zero_iff] at this
    exact this.resolve_right (Real.sqrt_pos.2
      (neg_pos.2 ((T _).minkowskiPairing_dualVertex_self_neg _))).ne'
  · intro v i X Y hw hY
    have hY0 : ((T (D.partner (v, i)).1).vertexGram *ᵥ (T (D.partner (v, i)).1).faceCoord Y.1)
        (D.gluing (v, i) i) = 0 := by
      have := (hG v i X.1).2
      rw [← hY, hw, zero_div, neg_zero, div_eq_zero_iff] at this
      exact this.resolve_right (Real.sqrt_pos.2
        (neg_pos.2 ((T _).minkowskiPairing_dualVertex_self_neg _))).ne'
    refine Subtype.ext (funext fun k => ?_)
    obtain ⟨j, rfl⟩ := (D.gluing (v, i)).surjective k
    simp only [permBlock, Equiv.symm_apply_apply]
    rcases eq_or_ne j i with rfl | hj
    · rw [((he _ Y (D.gluing (v, j) j)).2.1).2 hY0, ((he v X j).2.1).2 hw]
    · rw [(he _ Y _).2.2 hY0 _ ((D.gluing (v, i)).injective.ne hj), (he v X i).2.2 hw j hj, hY,
        (hG v i X.1).1 j hj]
      congr 2
      refine (Finset.sum_equiv (D.gluing (v, i)) (fun k => ?_) fun k hk => ?_).symm
      · simp [(D.gluing (v, i)).injective.eq_iff]
      · exact ((hG v i X.1).1 k (Finset.ne_of_mem_erase hk)).symm

variable (a) in
/-- The space without the cusps. -/
abbrev Punctured : Type := ↥(Hyperbolic.deformedLinkVolume.cusps D.link a)ᶜ

variable {D}

namespace BlockModel

variable (Y : D.BlockModel a)

/-- The piece of a vertex and a layer. -/
abbrev Piece (p : Fin g × Bool) : Type := ↥(Y.tet p.1).body

/-- The map of a piece to the space without the cusps. -/
def glue (p : Fin g × Bool) (X : Y.Piece p) : D.Punctured a :=
  ⟨Quot.mk D.Glued (p.1, (Y.block p.1 X).1, p.2), D.notMem_cusps_layer a _ p.2⟩

/-- The pieces map continuously. -/
theorem continuous_glue (p : Fin g × Bool) : Continuous (Y.glue p) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_quot_mk.comp (continuous_const.prodMk (Continuous.prodMk ?_ continuous_const))
  exact continuous_subtype_val.comp (Y.block p.1).continuous

/-- The pieces cover. -/
theorem exists_glue_eq (y : D.Punctured a) : ∃ p X, Y.glue p X = y := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨⟨v, q, b⟩, rfl⟩ := Quot.exists_rep y
  have hq : Quot.mk D.Glued (v, q, false) ∉ Hyperbolic.deformedLinkVolume.cusps D.link a :=
    fun h => hy ((D.mk_mem_cusps_iff a v q b).2 ((D.mk_mem_cusps_iff a v q false).1 h))
  refine ⟨(v, b), (Y.block v).symm ⟨q, hq⟩, Subtype.ext ?_⟩
  show Quot.mk D.Glued (v, ((Y.block v) ((Y.block v).symm ⟨q, hq⟩)).1, b) = _
  rw [Homeomorph.apply_symm_apply]

/-- Points of a face lie in both layers. -/
theorem glue_layer {v : Fin g} (X : (Y.tet v).body) {j : Fin 4}
    (hj : (Y.tet v).faceCoord X.1 j = 0) (b b' : Bool) : Y.glue (v, b) X = Y.glue (v, b') X :=
  Subtype.ext (Quot.sound (Or.inl ⟨rfl, rfl, j, (Y.block_eq_zero v X j).2 hj⟩))

/-- A point of a triangle is glued to its image. -/
theorem glue_across {v : Fin g} {i : Fin 4} (X : (Y.tet v).body)
    (Z : (Y.tet (D.partner (v, i)).1).body)
    (hw : ((Y.tet v).vertexGram *ᵥ (Y.tet v).faceCoord X.1) i = 0)
    (hZ : Z.1 = Y.across v i X.1) (b : Bool) :
    Y.glue (v, b) X = Y.glue ((D.partner (v, i)).1, D.flipLayer (v, i) b) Z := by
  refine Subtype.ext (Quot.sound (Or.inr ⟨i, (Y.block_eq_two_thirds v X i).2 hw, rfl, fun j => ?_,
    rfl⟩))
  simp only [Y.block_across v i X Z hw hZ, permBlock, Equiv.symm_apply_apply]

/-- **The fibres of the pieces.** -/
theorem glue_eq_iff {v v' : Fin g} {b b' : Bool} {X : (Y.tet v).body} {X' : (Y.tet v').body} :
    Y.glue (v, b) X = Y.glue (v', b') X' ↔
      (v = v' ∧ X.1 = X'.1 ∧ (b = b' ∨ ∃ j, (Y.tet v).faceCoord X.1 j = 0)) ∨
      ∃ i, ((Y.tet v).vertexGram *ᵥ (Y.tet v).faceCoord X.1) i = 0 ∧
        v' = (D.partner (v, i)).1 ∧ X'.1 = Y.across v i X.1 ∧
        (D.flipLayer (v, i) b = b' ∨ ∃ j, (Y.tet v).faceCoord X.1 j = 0) := by
  constructor
  · intro h
    rcases D.mk_eq_mk_iff.1 (congrArg Subtype.val h) with ⟨h1, h2, h3⟩ | ⟨i, hi, h1, h2, h3⟩
    · simp only at h1 h2 h3
      subst h1
      obtain rfl := (Y.block v).injective (Subtype.ext h2)
      exact Or.inl ⟨rfl, rfl, h3.imp id fun ⟨j, hj⟩ => ⟨j, (Y.block_eq_zero v X j).1 hj⟩⟩
    · simp only [acrossTriangle] at h1 h2 h3
      have hw := (Y.block_eq_two_thirds v X i).1 hi
      subst h1
      set Z : (Y.tet (D.partner (v, i)).1).body :=
        ⟨Y.across v i X.1, Y.across_mem v i X.1 X.2 hw⟩
      obtain rfl : Z = X' := (Y.block _).injective
        (Subtype.ext ((Y.block_across v i X Z hw rfl).trans h2))
      refine Or.inr ⟨i, hw, rfl, rfl, h3.imp id fun ⟨j, hj⟩ => ⟨(D.gluing (v, i)).symm j, ?_⟩⟩
      exact (Y.block_eq_zero v X _).1 hj
  · rintro (⟨rfl, hX, h⟩ | ⟨i, hw, rfl, hX, h⟩)
    · obtain rfl := Subtype.ext hX
      rcases h with rfl | ⟨j, hj⟩
      exacts [rfl, Y.glue_layer X hj b b']
    · rw [Y.glue_across X X' hw hX]
      rcases h with rfl | ⟨j, hj⟩
      · rfl
      · refine Y.glue_layer X' (j := D.gluing (v, i) j) ?_ _ _
        rw [hX, Y.across_coord v i X.1 j ?_, hj]
        rintro rfl
        have hs := (Y.tet v).sum_faceCoord_pos X.2
        have := (Y.nearRegular v).mulVec_pos_of_eq_zero
          (p := (∑ k, (Y.tet v).faceCoord X.1 k)⁻¹ • (Y.tet v).faceCoord X.1) (i := j)
          ⟨fun k => mul_nonneg (inv_nonneg.2 hs.le) (X.2 k).1, by
            simp [← Finset.mul_sum, inv_mul_cancel₀ hs.ne']⟩ (by simp [hj])
        simp [mulVec_smul, hw] at this

/-- A map from the space is open where the pieces say so. -/
theorem isOpen_of_preimage {U : Set (D.Punctured a)}
    (hU : ∀ p, IsOpen (Y.glue p ⁻¹' U)) : IsOpen U := by
  set K := Hyperbolic.deformedLinkVolume.cusps D.link a
  have hK : IsClosed K := by
    refine (isQuotientMap_quot_mk.isClosed_preimage (f := Quot.mk D.Glued)).1 ?_
    have hK' : Quot.mk D.Glued ⁻¹' K = ⋃ (p : Fin 4 × Fin 4) (v : Fin g),
        {x | p.1 ≠ p.2 ∧ a (D.strand v (strandBetween p.1 p.2)) = 0} ∩
          ({x | x.1 = v} ∩ ⋂ k ∈ {k : Fin 4 | k ≠ p.1 ∧ k ≠ p.2}, {x | x.2.1.1 k = 0}) := by
      ext ⟨v, q, b⟩
      refine (D.mk_mem_cusps_iff a v q b).trans ?_
      simp only [mem_iUnion, mem_inter_iff, mem_iInter, mem_ofPred_eq, Prod.exists]
      constructor
      · rintro ⟨i, j, hij, hq, h0⟩
        exact ⟨i, j, v, ⟨hij, h0⟩, rfl, fun k hk => hq k hk.1 hk.2⟩
      · rintro ⟨i, j, v, ⟨hij, h0⟩, rfl, hq⟩
        exact ⟨i, j, hij, fun k h1 h2 => hq k ⟨h1, h2⟩, h0⟩
    rw [hK']
    refine isClosed_iUnion_of_finite fun p => isClosed_iUnion_of_finite fun v =>
      isClosed_const.inter (IsClosed.inter (isClosed_eq continuous_fst continuous_const)
        (isClosed_biInter fun k _ => isClosed_eq ?_ continuous_const))
    exact (continuous_apply k).comp (continuous_subtype_val.comp (continuous_fst.comp
      continuous_snd))
  have hopen : IsOpen (Kᶜ) := hK.isOpen_compl
  rw [hopen.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen]
  refine (isQuotientMap_quot_mk.isOpen_preimage (f := Quot.mk D.Glued)).1 ?_
  have hpre : Quot.mk D.Glued ⁻¹' (Subtype.val '' U) =
      ⋃ p : Fin g × Bool, (fun x => (p.1, x, p.2)) ''
        (Subtype.val '' ((Y.block p.1).symm ⁻¹' (Y.glue p ⁻¹' U))) := by
    ext ⟨v, q, b⟩
    simp only [mem_preimage, mem_image, mem_iUnion, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨y, hy, he⟩
      have hq : Quot.mk D.Glued (v, q, b) ∉ K := he ▸ y.2
      have hq' : Quot.mk D.Glued (v, q, false) ∉ K := fun h =>
        hq ((D.mk_mem_cusps_iff a v q b).2 ((D.mk_mem_cusps_iff a v q false).1 h))
      refine ⟨v, b, q, ⟨⟨q, hq'⟩, ?_, rfl⟩, rfl, rfl, rfl⟩
      have he' : Y.glue (v, b) ((Y.block v).symm ⟨q, hq'⟩) = y := by
        refine Subtype.ext (Eq.trans ?_ he.symm)
        show Quot.mk D.Glued (v, ((Y.block v) ((Y.block v).symm ⟨q, hq'⟩)).1, b) = _
        rw [Homeomorph.apply_symm_apply]
      show Y.glue (v, b) ((Y.block v).symm ⟨q, hq'⟩) ∈ U
      exact he'.symm ▸ hy
    · rintro ⟨v', b', q', ⟨z, hz, rfl⟩, rfl, rfl, rfl⟩
      exact ⟨_, hz, by simp [glue]⟩
  refine Eq.mpr (congrArg IsOpen hpre) ?_
  refine isOpen_iUnion fun p => ?_
  have hblk : IsOpen {q : Block | Quot.mk D.Glued (p.1, q, false) ∉ K} :=
    hopen.preimage (continuous_quot_mk.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
  have h1 := hblk.isOpenEmbedding_subtypeVal.isOpenMap _
    ((hU p).preimage (Y.block p.1).symm.continuous)
  refine (Topology.IsOpenEmbedding.isOpenMap ?_) _ h1
  exact ⟨Topology.IsEmbedding.of_leftInverse (f := fun z : Fin g × Block × Bool => z.2.1)
    (fun _ => rfl) (continuous_fst.comp continuous_snd)
    (continuous_const.prodMk (continuous_id.prodMk continuous_const)), by
    have : range (fun x : Block => (p.1, x, p.2)) = {z | z.1 = p.1 ∧ z.2.2 = p.2} := by
      ext ⟨v, q, b⟩
      simp [eq_comm]
    rw [this]
    exact ((isOpen_discrete {p.1}).preimage continuous_fst).inter
      ((isOpen_discrete {p.2}).preimage (continuous_snd.comp continuous_snd))⟩

end BlockModel

end FundamentalShadowLink
