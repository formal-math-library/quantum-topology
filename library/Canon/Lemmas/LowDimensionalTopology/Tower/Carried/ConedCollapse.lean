/-
The collapse of a coned gluing away from its apexes.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConedGluing
import Canon.Lemmas.LowDimensionalTopology.Tower.TransportInjective

/-!
# Away from the apexes

The glued space of a coned gluing without its apexes collapses on the manifold: a point of a cone
goes to the point of the base below it.  The paths there get their classes in the fundamental
group, the places of the points follow them in each tetrahedron and differ across each face by
the translation.

* `LowDimensionalTopology.Tower.apexFree`: the space without its apexes.
* `LowDimensionalTopology.Tower.conedCollapse`: the collapse.
* `LowDimensionalTopology.Tower.conedTransport`, `LowDimensionalTopology.Tower.conedPlace`: classes and places.
* `LowDimensionalTopology.Tower.followsInTetrahedra_conedPlace`,
  `LowDimensionalTopology.Tower.differsByTranslations_conedPlace`: the two compatibilities.
-/

open Finset Topology NormalSurfaces.Haken
open Port (IsPLManifoldSet)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
  (hX : IsPLManifoldSet 3 K.space) {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The weighted sum of values at the vertices of a point of a tetrahedron. -/
def cornerSum (F : Option E → M) (p : Σ _ : Fin (conedTets hK).card, stdSimplex ℝ (Fin 4)) : M :=
  ∑ i, (p.2 : Fin 4 → ℝ) i • F (conedVertex hK hX p.1 i)

/-- Glued points have one weighted sum. -/
theorem cornerSum_eq_of_glued (F : Option E → M)
    {p q : Σ _ : Fin (conedTets hK).card, stdSimplex ℝ (Fin 4)}
    (h : (conedGluing hK hX).Glued p q) : cornerSum hK hX F p = cornerSum hK hX F q := by
  obtain ⟨a, ha, hq, hc⟩ := h
  refine Fintype.sum_equiv ((conedGluing hK hX).vertexMap (p.1, a)) _ _ fun i => ?_
  by_cases hi : i = a
  · subst hi
    rw [hc i, ha, zero_smul, zero_smul]
  · rw [hc i, ← hq, conedVertex_vertexMap hK hX (f := (p.1, a)) hi]

/-- The weighted sum of values at the vertices of a point of the glued space. -/
def vertexSum (F : Option E → M) : (conedGluing hK hX).space → M :=
  Quot.lift (cornerSum hK hX F) fun _ _ => cornerSum_eq_of_glued hK hX F

/-- The weighted sum is continuous. -/
theorem continuous_vertexSum [TopologicalSpace M] [ContinuousAdd M] [ContinuousSMul ℝ M]
    (F : Option E → M) : Continuous (vertexSum hK hX F) := by
  refine continuous_quot_lift _ (continuous_sigma fun t => ?_)
  show Continuous fun z : stdSimplex ℝ (Fin 4) =>
    ∑ i, (z : Fin 4 → ℝ) i • F (conedVertex hK hX t i)
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

/-- The weight at the apexes. -/
def apexWeight : (conedGluing hK hX).space → ℝ :=
  vertexSum hK hX fun o => o.elim 1 fun _ => 0

/-- The glued space without its apexes. -/
def apexFree : Set (conedGluing hK hX).space :=
  {x | apexWeight hK hX x ≠ 1}

/-- The point below a point of the glued space. -/
def collapsePoint (x : (conedGluing hK hX).space) : E :=
  (1 - apexWeight hK hX x)⁻¹ • vertexSum hK hX (fun o => o.elim 0 id) x

/-- A point that is no apex lies over the piece of its tetrahedron. -/
theorem collapsePoint_mem {t : Fin (conedTets hK).card} {z : stdSimplex ℝ (Fin 4)}
    (h : Quot.mk (conedGluing hK hX).Glued ⟨t, z⟩ ∈ apexFree hK hX) :
    collapsePoint hK hX (Quot.mk _ ⟨t, z⟩) ∈ conedPiece hK hX t := by
  obtain ⟨v₀, hv₀⟩ := K.nonempty_of_mem_faces (realVertices_mem_faces hK hX t)
  set α := apexWeight hK hX (Quot.mk _ ⟨t, z⟩) with hα
  have hα' : α = ∑ i, (z : Fin 4 → ℝ) i • (conedVertex hK hX t i).elim (1 : ℝ) fun _ => 0 := rfl
  have hsum : ∑ i, (z : Fin 4 → ℝ) i * (conedVertex hK hX t i).elim (0 : ℝ) (fun _ => 1) =
      1 - α := by
    rw [hα', eq_sub_iff_add_eq, ← sum_add_distrib]
    refine (sum_congr rfl fun i _ => ?_).trans z.2.2
    cases conedVertex hK hX t i <;> simp <;> rfl
  have hne : (1 - α) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have hpos : 0 ≤ 1 - α := hsum ▸ sum_nonneg fun i _ => by
    cases conedVertex hK hX t i <;> simp
  have e : collapsePoint hK hX (Quot.mk _ ⟨t, z⟩) =
      ∑ i, ((1 - α)⁻¹ * ((z : Fin 4 → ℝ) i *
        (conedVertex hK hX t i).elim (0 : ℝ) fun _ => 1)) • (conedVertex hK hX t i).getD v₀ := by
    show (1 - α)⁻¹ • (∑ i, (z : Fin 4 → ℝ) i • (conedVertex hK hX t i).elim (0 : E) id) = _
    rw [smul_sum]
    refine sum_congr rfl fun i _ => ?_
    cases conedVertex hK hX t i <;> simp [smul_smul]
  rw [e]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ fun i _ => subset_convexHull ℝ _ ?_
  · refine mul_nonneg (inv_nonneg.2 hpos) ?_
    cases conedVertex hK hX t i <;> simp
  · rw [← mul_sum, hsum, inv_mul_cancel₀ hne]
  · cases hv : conedVertex hK hX t i with
    | none => exact hv₀
    | some a => exact (mem_realVertices hK hX).2 ⟨i, hv⟩

/-- A point that is no apex lies over the manifold. -/
theorem collapsePoint_mem_space (x : apexFree hK hX) : collapsePoint hK hX x ∈ K.space := by
  obtain ⟨x, hx⟩ := x
  induction x using Quot.ind with
  | mk p => exact (isConvexPieces_conedPiece hK hX).subset p.1 (collapsePoint_mem hK hX hx)

/-- The collapse of the glued space without its apexes on the manifold. -/
def conedCollapse : C(apexFree hK hX, K.space) where
  toFun x := ⟨collapsePoint hK hX x, collapsePoint_mem_space hK hX x⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (((continuous_const.sub ((continuous_vertexSum hK hX _).comp
      continuous_subtype_val)).inv₀ fun x => sub_ne_zero.2 (Ne.symm x.2)).smul
      ((continuous_vertexSum hK hX _).comp continuous_subtype_val))

variable [PathConnectedSpace K.space] (x₀ : K.space)

/-- The classes of the paths that avoid the apexes. -/
def conedTransport : PathTransport (apexFree hK hX) (FundamentalGroup K.space x₀) :=
  PathTransport.comap
    { toFun := basedClass x₀
      map_trans := basedClass_trans x₀
      map_homotopic := basedClass_homotopic x₀ } (conedCollapse hK hX)

open Classical in
/-- The place of a point of a tetrahedron. -/
def conedPlace (p : Σ _ : Fin (conedTets hK).card, stdSimplex ℝ (Fin 4)) :
    FundamentalGroup K.space x₀ :=
  if h : Quot.mk (conedGluing hK hX).Glued p ∈ apexFree hK hX then
    (isConvexPieces_conedPiece hK hX).place x₀ p.1 (conedCollapse hK hX ⟨_, h⟩)
  else 1

/-- **The places follow the classes inside each tetrahedron.** -/
theorem followsInTetrahedra_conedPlace :
    FollowsInTetrahedra (apexFree hK hX) (conedTransport hK hX x₀) (conedPlace hK hX x₀) := by
  intro t z z' δ u v ρ hρ
  set P := isConvexPieces_conedPiece hK hX
  have hu : (u : (conedGluing hK hX).space) = Quot.mk _ ⟨t, z⟩ := by simpa using hρ 0
  have hv : (v : (conedGluing hK hX).space) = Quot.mk _ ⟨t, z'⟩ := by simpa using hρ 1
  have hz : Quot.mk (conedGluing hK hX).Glued ⟨t, z⟩ ∈ apexFree hK hX := hu ▸ u.2
  have hz' : Quot.mk (conedGluing hK hX).Glued ⟨t, z'⟩ ∈ apexFree hK hX := hv ▸ v.2
  have hpu : conedPlace hK hX x₀ ⟨t, z⟩ = P.place x₀ t (conedCollapse hK hX u) := by
    rw [conedPlace, dif_pos hz, show (⟨_, hz⟩ : apexFree hK hX) = u from Subtype.ext hu.symm]
  have hpv : conedPlace hK hX x₀ ⟨t, z'⟩ = P.place x₀ t (conedCollapse hK hX v) := by
    rw [conedPlace, dif_pos hz', show (⟨_, hz'⟩ : apexFree hK hX) = v from Subtype.ext hv.symm]
  have hmem : ∀ r, (conedCollapse hK hX (ρ r) : E) ∈ conedPiece hK hX t := fun r => by
    show collapsePoint hK hX (ρ r).1 ∈ _
    rw [hρ r]
    exact collapsePoint_mem hK hX (hρ r ▸ (ρ r).2)
  have hmu : (conedCollapse hK hX u : E) ∈ conedPiece hK hX t := by simpa using hmem 0
  have hmv : (conedCollapse hK hX v : E) ∈ conedPiece hK hX t := by simpa using hmem 1
  have : ContractibleSpace (conedPiece hK hX t) :=
    (P.convex t).contractibleSpace (P.nonempty t)
  rw [hpu, hpv, show (conedTransport hK hX x₀).toFun ρ =
      basedClass x₀ (ρ.map (conedCollapse hK hX).continuous) from rfl,
    basedClass_homotopic x₀ (IsConvexPieces.homotopic_of_contractible (P.subset t)
      (γ := ρ.map (conedCollapse hK hX).continuous) hmem
      (γ' := P.pieceSegment hmu hmv) fun r => P.pieceSegment_mem _ _ (P.convex t) hmu hmv r),
    P.place_mul_segment x₀]

/-- **The places differ across each face by the translation.** -/
theorem differsByTranslations_conedPlace :
    DiffersByTranslations (apexFree hK hX) (conedPlace hK hX x₀)
      (conedTranslation hK hX x₀) := by
  intro f z hz hmem
  have e : Quot.mk (conedGluing hK hX).Glued ⟨f.1, z⟩ =
      Quot.mk (conedGluing hK hX).Glued (gluedPoint (conedGluing hK hX) f z) := mk_gluedPoint hz
  have hmem' := e ▸ hmem
  have hpt : (conedCollapse hK hX ⟨_, hmem'⟩) = conedCollapse hK hX ⟨_, hmem⟩ :=
    congrArg _ (Subtype.ext e.symm)
  rw [conedPlace, conedPlace, dif_pos hmem, dif_pos hmem', hpt]
  refine ((isConvexPieces_conedPiece hK hX).pieceShift_eq x₀ (collapsePoint_mem hK hX hmem)
    ?_).symm
  show collapsePoint hK hX (Quot.mk (conedGluing hK hX).Glued ⟨f.1, z⟩) ∈ _
  rw [e]
  exact collapsePoint_mem hK hX hmem'

end LowDimensionalTopology.Tower
