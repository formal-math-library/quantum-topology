import Canon.Topology.MappingClassGroup.StandardCurves
import Canon.Lemmas.Manifold.FlatTorusAtlas

/-!
# Charts on a chain of tori

Charts of the flat torus moved to `StandardSurface.ChainSpace g` along its pieces, and their
smooth compatibility once the neck map is smooth.
-/

open Set Topology Manifold StandardSurface LagrangianTorusModel
open scoped Manifold ContDiff

noncomputable section

namespace StandardSurface.TorusChain.Atlas

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

section Glue

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] {ι : Type*} (P : ι → OpenPartialHomeomorph X Y)
  (idx : X → ι) (hidx : ∀ x, x ∈ (P (idx x)).source)

/-- The charts of `X` glued from pieces `P i : X ⇀ Y`: a chart of `Y` moved along a piece. -/
@[reducible] def glueCharted : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X where
  atlas := {c | ∃ i, ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 2)) Y, c = P i ≫ₕ e}
  chartAt x := P (idx x) ≫ₕ chartAt (EuclideanSpace ℝ (Fin 2)) (P (idx x) x)
  mem_chart_source x := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hidx x, mem_chart_source _ _⟩
  chart_mem_atlas x := ⟨idx x, _, chart_mem_atlas _ _, rfl⟩

/-- The glued charts are `C^∞`-compatible as soon as the piece transitions `(P i)⁻¹ ≫ P j` are
`C^∞` on their sources. -/
theorem glue_isManifold [IsManifold (𝓡 2) ∞ Y]
    (hsm : ∀ i j, ContMDiffOn (𝓡 2) (𝓡 2) ∞ ((P i).symm ≫ₕ P j) ((P i).symm ≫ₕ P j).source) :
    @IsManifold ℝ _ _ _ _ _ _ (𝓡 2) ∞ X _ (glueCharted P idx hidx) := by
  let _ := glueCharted P idx hidx
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, e, he, rfl⟩ ⟨j, e', he', rfl⟩
  simp only [modelWithCornersSelf_coe, Function.id_comp, Function.comp_id,
    modelWithCornersSelf_coe_symm, range_id, inter_univ, preimage_id_eq]
  intro z hz
  simp only [mfld_simps] at hz
  set Φ := (P i).symm ≫ₕ P j
  have hy : e.symm z ∈ Φ.source := by
    simp only [Φ, mfld_simps]
    exact ⟨hz.1.2, hz.2.1⟩
  have hye : e.symm z ∈ e.source := e.map_target hz.1.1
  have hΦy : Φ (e.symm z) ∈ e'.source := hz.2.2
  have hΦ : ContMDiffAt (𝓡 2) (𝓡 2) ∞ Φ (e.symm z) :=
    (hsm i j _ hy).contMDiffAt (Φ.open_source.mem_nhds hy)
  have h := ((contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
    (IsManifold.subset_maximalAtlas he') hye hΦy).1 hΦ).2
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, contDiffWithinAt_univ,
    Function.id_comp, Function.comp_id, Function.comp_apply, e.right_inv hz.1.1] at h
  exact h.contDiffWithinAt

end Glue

/-- The quotient map on piece `k`, on the subtype of its region. -/
def pieceMap (g : ℕ) (k : Fin (chainLength g)) (p : chainRegion g k) : ChainSpace g :=
  Quot.mk (Neck g) ⟨(k, p.1), p.2⟩

/-- `PieceEmb`: each region is open, each piece map is an open embedding, and a class of the neck
relation has at most two points (`[a] = [b]` only for `a = b` or a neck pair). -/
def PieceEmb : Prop :=
  ∀ g, (∀ k, IsOpen (chainRegion g k)) ∧ (∀ k, IsOpenEmbedding (pieceMap g k)) ∧
    ∀ a b : ChainPiece g, (Quot.mk (Neck g) a : ChainSpace g) = Quot.mk (Neck g) b →
      a = b ∨ Neck g a b ∨ Neck g b a

/-- `S¹ × S¹ ≃ₜ (ℝ/ℤ)²`, the library's flat torus `Y2` (angle `θ ↦ θ / 2π`). -/
def toY2 : Circle × Circle ≃ₜ Y2 :=
  (AddCircle.homeomorphCircle one_ne_zero).symm.prodCongr
    (AddCircle.homeomorphCircle one_ne_zero).symm

/-- The neck annulus `1/4 < ρ < 1` about `(1, 1)`, where `neckMap` glues. -/
def neckSrc : Set (Circle × Circle) := {p | 1 / 16 < distSqOne p ∧ distSqOne p < 1}

/-- `neckMap` read on the flat torus `Y2`. -/
def neckY : Y2 → Y2 := toY2 ∘ neckMap ∘ toY2.symm

/-- `NeckSmooth`: `neckMap` is `C^∞` on the neck annulus, with a `C^∞` inverse on its image
(in the translation charts of `Y2`). -/
def NeckSmooth : Prop :=
  ContMDiffOn (𝓡 2) (𝓡 2) ∞ neckY (toY2 '' neckSrc) ∧
    ∃ ψ : Y2 → Y2, ContMDiffOn (𝓡 2) (𝓡 2) ∞ ψ (neckY '' (toY2 '' neckSrc)) ∧
      ∀ p ∈ toY2 '' neckSrc, ψ (neckY p) = p

/-- For `g = 1` the single region is the whole torus. -/
theorem chainRegion_one (k : Fin (chainLength 1)) : chainRegion 1 k = univ := by
  ext p
  have hk : (k : ℕ) = 0 := by
    have := k.isLt
    simp only [chainLength] at this
    omega
  simp only [chainRegion, hk, Nat.lt_irrefl, IsEmpty.forall_iff, and_self, mem_ofPred_eq,
    mem_univ]

/-- The pieces with a nonempty region. -/
abbrev Idx (g : ℕ) := {k : Fin (chainLength g) // (chainRegion g k).Nonempty}

/-- Piece `k` as an open partial homeomorphism `Σ_g ⇀ Y2`: the inverse of the piece map, then
the inclusion of the region, then `toY2`. -/
def piece (hP : PieceEmb) {g : ℕ} (k : Idx g) : OpenPartialHomeomorph (ChainSpace g) Y2 :=
  haveI : Nonempty (chainRegion g k.1) := k.2.to_subtype
  (((hP g).2.1 k.1).toOpenPartialHomeomorph (pieceMap g k.1)).symm ≫ₕ
    (((hP g).1 k.1).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val ≫ₕ
      toY2.toOpenPartialHomeomorph)

/-- The source of piece `k` is the image of its piece map. -/
theorem piece_source (hP : PieceEmb) {g : ℕ} (k : Idx g) :
    (piece hP k).source = range (pieceMap g k.1) := by
  simp only [piece, OpenPartialHomeomorph.trans_toPartialEquiv,
    OpenPartialHomeomorph.symm_toPartialEquiv, PartialEquiv.trans_source,
    PartialEquiv.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    PartialHomeomorph.coe_toPartialEquiv_symm, OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, PartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialHomeomorph, IsOpenEmbedding.toOpenPartialHomeomorph_apply,
    Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_self, inter_univ]

/-- Piece `k` sends `[k, p]` to `p`. -/
theorem piece_apply (hP : PieceEmb) {g : ℕ} (k : Idx g) (p : chainRegion g k.1) :
    piece hP k (pieceMap g k.1 p) = toY2 p.1 := by
  have : Nonempty (chainRegion g k.1) := k.2.to_subtype
  simp only [piece, OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply, Function.comp_apply,
    ((hP g).2.1 k.1).toOpenPartialHomeomorph_left_inv]

/-- The target of piece `k`, and its inverse there. -/
theorem piece_symm (hP : PieceEmb) {g : ℕ} (k : Idx g) {y : Y2} (hy : y ∈ (piece hP k).target) :
    ∃ h : toY2.symm y ∈ chainRegion g k.1, (piece hP k).symm y = pieceMap g k.1 ⟨_, h⟩ := by
  have : Nonempty (chainRegion g k.1) := k.2.to_subtype
  simp only [piece, OpenPartialHomeomorph.trans_toPartialEquiv,
    OpenPartialHomeomorph.symm_toPartialEquiv, PartialEquiv.trans_target,
    Homeomorph.toOpenPartialHomeomorph_target, PartialHomeomorph.coe_toPartialEquiv_symm,
    OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
    Homeomorph.toOpenPartialHomeomorph_symm_apply, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    Subtype.range_coe_subtype, ofPred_mem_eq, univ_inter, PartialEquiv.coe_trans_symm,
    PartialEquiv.symm_target, IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ,
    inter_univ, mem_preimage, OpenPartialHomeomorph.coe_trans_symm,
    OpenPartialHomeomorph.symm_symm, IsOpenEmbedding.toOpenPartialHomeomorph_apply,
    Function.comp_apply] at hy ⊢
  exact ⟨hy, congrArg (pieceMap g k.1)
    (((hP g).1 k.1).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv Subtype.val
      (x := ⟨_, hy⟩))⟩

/-- A point in the source of the transition `(piece k)⁻¹ ≫ piece j`: the same point of the same
piece, or a neck pair one way or the other. -/
theorem trans_cases (hP : PieceEmb) {g : ℕ} (k j : Idx g) {y : Y2}
    (hy : y ∈ ((piece hP k).symm ≫ₕ piece hP j).source) :
    (j.1 = k.1 ∧ ((piece hP k).symm ≫ₕ piece hP j) y = y) ∨
    (j.1.val = k.1.val + 1 ∧ y ∈ toY2 '' neckSrc ∧
      ((piece hP k).symm ≫ₕ piece hP j) y = neckY y) ∨
    (k.1.val = j.1.val + 1 ∧ ∃ q ∈ toY2 '' neckSrc, y = neckY q ∧
      ((piece hP k).symm ≫ₕ piece hP j) y = q) := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
  obtain ⟨hp, hk⟩ := piece_symm hP k hy.1
  have h2 := hy.2
  rw [mem_preimage, hk, piece_source] at h2
  obtain ⟨w, hw⟩ := h2
  have hval : ((piece hP k).symm ≫ₕ piece hP j) y = toY2 w.1 := by
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hk, ← hw, piece_apply]
  rcases (hP g).2.2 _ _ hw.symm with h | h | h
  · left
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    refine ⟨h.1.symm, ?_⟩
    rw [hval, ← h.2, Homeomorph.apply_symm_apply]
  · right; left
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, ⟨_, ⟨h2, h3⟩, Homeomorph.apply_symm_apply _ _⟩, ?_⟩
    rw [hval]
    exact congrArg toY2 h4
  · right; right
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, toY2 w.1, ⟨_, ⟨h2, h3⟩, rfl⟩, ?_, hval⟩
    have h4' : toY2.symm y = neckMap w.1 := h4
    simp only [neckY, Function.comp_apply, Homeomorph.symm_apply_apply, ← h4',
      Homeomorph.apply_symm_apply]

/-- `PieceEmb` and `NeckSmooth` make every piece transition `C^∞` on its source: the identity,
`neckMap`, or its inverse. -/
theorem trans_smooth (hP : PieceEmb) (hN : NeckSmooth) {g : ℕ} (k j : Idx g) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ ((piece hP k).symm ≫ₕ piece hP j)
      ((piece hP k).symm ≫ₕ piece hP j).source := by
  obtain ⟨hN1, ψ, hψ, hψinv⟩ := hN
  have hk := k.1.isLt
  by_cases h1 : j.1 = k.1
  · refine contMDiffOn_id.congr fun y hy => ?_
    rcases trans_cases hP k j hy with h | h | h
    · exact h.2
    · have := congrArg Fin.val h1; omega
    · have := congrArg Fin.val h1; omega
  by_cases h2 : j.1.val = k.1.val + 1
  · refine (hN1.mono fun y hy => ?_).congr fun y hy => ?_
    · rcases trans_cases hP k j hy with h | h | h
      · exact absurd h.1 h1
      · exact h.2.1
      · omega
    · rcases trans_cases hP k j hy with h | h | h
      · exact absurd h.1 h1
      · exact h.2.2
      · omega
  by_cases h3 : k.1.val = j.1.val + 1
  · refine (hψ.mono fun y hy => ?_).congr fun y hy => ?_
    · rcases trans_cases hP k j hy with h | h | h
      · exact absurd h.1 h1
      · omega
      · obtain ⟨-, q, hq, rfl, -⟩ := h
        exact ⟨q, hq, rfl⟩
    · rcases trans_cases hP k j hy with h | h | h
      · exact absurd h.1 h1
      · omega
      · obtain ⟨-, q, hq, rfl, h⟩ := h
        rw [h, hψinv q hq]
  · intro y hy
    rcases trans_cases hP k j hy with h | h | h
    · exact absurd h.1 h1
    · exact absurd h.1 h2
    · exact absurd h.1 h3

/-- The piece of a point: the piece of its chosen representative. -/
def pieceIdx {g : ℕ} (x : ChainSpace g) : Idx g :=
  ⟨(Quot.out x : ChainPiece g).1.1, ⟨_, (Quot.out x : ChainPiece g).2⟩⟩

/-- A point lies in the source of its own piece. -/
theorem mem_piece_source (hP : PieceEmb) {g : ℕ} (x : ChainSpace g) :
    x ∈ (piece hP (pieceIdx x)).source := by
  rw [piece_source]
  exact ⟨⟨_, (Quot.out x : ChainPiece g).2⟩, Quot.out_eq x⟩

/-- The charts of `Σ_g` on `ℝ²`: the translation charts of `Y2` moved along the pieces. -/
@[reducible] def chainCharted (hP : PieceEmb) (g : ℕ) : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (ChainSpace g) :=
  glueCharted (piece hP) pieceIdx (mem_piece_source hP)

/-- `Σ_g` is a `C^∞` surface in the charts `chainCharted`. -/
theorem chain_isManifold (hP : PieceEmb) (hN : NeckSmooth) (g : ℕ) :
    @IsManifold ℝ _ _ _ _ _ _ (𝓡 2) ∞ (ChainSpace g) _ (chainCharted hP g) :=
  glue_isManifold _ _ _ fun k j => trans_smooth hP hN k j

/-- `TangentSpace (𝓡 2) x` is `ℝ²` read in the chart of `x`'s piece, and between two charts of the same piece the tangent coordinate change is the identity (the
charts differ by a translation of `Y2`). -/
theorem tangentCoordChange_samePiece (hP : PieceEmb) (hN : NeckSmooth) {g : ℕ}
    {x₀ x : ChainSpace g} (hi : pieceIdx x = pieceIdx x₀) :
    letI := chainCharted hP g
    letI := chain_isManifold hP hN g
    x ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).source →
      tangentCoordChange (𝓡 2) x₀ x x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  let _ := chainCharted hP g
  let _ := chain_isManifold hP hN g
  intro hx
  set P := piece hP (pieceIdx x₀) with hPdef
  have hPx : piece hP (pieceIdx x) = P := by rw [hi]
  have hx' : x ∈ P.source ∧ P x ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) (P x₀)).source := hx
  rw [tangentCoordChange_def]
  set y := extChartAt (𝓡 2) x₀ x
  have hsy : (chartAt (EuclideanSpace ℝ (Fin 2)) (P x₀)).symm y = P x := (chartAt (EuclideanSpace ℝ (Fin 2)) (P x₀)).left_inv hx'.2
  obtain ⟨c, hc⟩ := trans2_eventuallyEq (ctr (P x₀).1) (ctr (P x₀).2) (ctr (P x).1) (ctr (P x).2)
    (z := y) (by
      change (chartAt (EuclideanSpace ℝ (Fin 2)) (P x₀)).symm y ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) (P x)).source
      rw [hsy]
      exact mem_chart_source _ _)
  have hopen : IsOpen ((chartAt (EuclideanSpace ℝ (Fin 2)) (P x₀)).target ∩ (chartAt (EuclideanSpace ℝ (Fin 2)) (P x₀)).symm ⁻¹' P.target) :=
    (chartAt (EuclideanSpace ℝ (Fin 2)) (P x₀)).isOpen_inter_preimage_symm P.open_target
  have hmem : y ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) (P x₀)).target ∩ (chartAt (EuclideanSpace ℝ (Fin 2)) (P x₀)).symm ⁻¹' P.target :=
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) (P x₀)).map_source hx'.2, by rw [mem_preimage, hsy]; exact P.map_source hx'.1⟩
  have hf : (extChartAt (𝓡 2) x ∘ (extChartAt (𝓡 2) x₀).symm) =ᶠ[𝓝 y] fun w => w + c := by
    filter_upwards [hc, hopen.mem_nhds hmem] with w hw hw'
    change chartAt (EuclideanSpace ℝ (Fin 2)) (piece hP (pieceIdx x) x)
      (piece hP (pieceIdx x) (P.symm ((chartAt (EuclideanSpace ℝ (Fin 2)) (P x₀)).symm w))) = w + c
    rw [hPx, P.right_inv hw'.2]
    exact hw
  have hyr : y ∈ range (𝓡 2) := by rw [modelWithCornersSelf_coe, range_id]; trivial
  have hf' : (extChartAt (𝓡 2) x ∘ (extChartAt (𝓡 2) x₀).symm) =ᶠ[𝓝[range (𝓡 2)] y]
      fun w => w + c := nhdsWithin_le_nhds hf
  exact (((hasFDerivAt_id y).add_const c).hasFDerivWithinAt.congr_of_eventuallyEq hf'
    (hf'.eq_of_nhdsWithin hyr)).fderivWithin ((𝓡 2).uniqueDiffOn _ hyr)

end StandardSurface.TorusChain.Atlas
