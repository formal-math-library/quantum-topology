import Canon.CobordismGeneral.Values.Proofs.Forced.TwoSlabs
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairBoundary

/-!
# Two configurations force a unit in every value

In a bisimplicial space let two slabs over three edges cancel, and let two mirrored slabs cancel
whose corner, a square over a triangle, is joined to that of the first two.  Then every map to a
bisimplicial space with adjoints sends the corner to the unit of an adjunction.  The slabs fit
together strictly; what idles does so up to components.

## Main definitions

* `CobordismSingularities.IsIdle`: an edge in the component of a degenerate one.
* `CobordismSingularities.AreCornersJoined`: a path of squares over a path of triangles.
* `CobordismSingularities.IsConfiguration`, `IsMirroredConfiguration`: the cancelling slabs.

## Main results

* `CobordismSingularities.isUnitSquare_of_configurations`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
open CobordismLow.DimensionTwo.Generation (isIso_ofEdge_of_π₀_mk_eq_σ)

namespace CobordismSingularities

section Idle

variable {W W' : SimplicialObject SSet.{0}} {e : (W _⦋1⦌) _⦋0⦌}

/-- The edge lies in the component of a degenerate one. -/
def IsIdle (W : SimplicialObject SSet.{0}) (e : (W _⦋1⦌) _⦋0⦌) : Prop :=
  ∃ x : (W _⦋0⦌) _⦋0⦌, SSet.π₀.mk e = SSet.π₀.mk ((W.σ 0).app (op ⦋0⦌) x)

/-- Maps keep idle edges. -/
theorem IsIdle.map (h : IsIdle W e) (φ : W ⟶ W') :
    IsIdle W' ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨(φ.app (op ⦋0⦌)).app (op ⦋0⦌) x, ?_⟩
  rw [← SSet.mapπ₀_mk, hx, SSet.mapπ₀_mk]
  exact congrArg (fun f => SSet.π₀.mk (f.app (op ⦋0⦌) x))
    (φ.naturality (SimplexCategory.σ (0 : Fin 1)).op)

/-- Idle edges are invertible. -/
theorem IsIdle.isIso (h : IsIdle W e) (hW : IsSegalSpace W) : (HoArrow.ofEdge e).IsIso :=
  isIso_ofEdge_of_π₀_mk_eq_σ hW.1 h.choose_spec

/-- An edge with idle image has an invertible image. -/
theorem IsIdle.isIso_map {φ : W ⟶ W'} (h : IsIdle W' ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e))
    (hW' : IsSegalSpace W') : ((HoArrow.ofEdge e).map φ).IsIso :=
  HoArrow.map_ofEdge φ e ▸ h.isIso hW'

end Idle

variable {X Y : SimplicialObject (SimplicialObject SSet.{0})}

/-- A path of squares onto the long sides of a path of triangles joins two such pairs. -/
def AreCornersJoined (U U' : ((X _⦋1⦌) _⦋1⦌) _⦋0⦌) (z z' : levelPoint X 2) : Prop :=
  ∃ (u : SSet.Edge U U') (t : SSet.Edge z z'),
    ((X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋1⦌) u.edge =
      ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌)).app (op ⦋1⦌) t.edge

/-- **A cancelling configuration.**  The slab `U` ends at the triangle of `z` on `0`, `p`, `3` and
the slab `V` starts at the one on `0`, `q`, `3`; their long boxes compose to an idle one, and the
outer boxes, part of the bottom and part of the top idle.  A cancelling pair has `p = 1`, `q = 2`,
`i = 2`, `j = 0`, a mirrored one has `p = 2`, `q = 1`, `i = 0`, `j = 2`. -/
structure IsConfiguration (p q : Fin 4) (i j : Fin 3) (z : levelPoint X 3)
    (U V : ((X _⦋2⦌) _⦋1⦌) _⦋0⦌) (s : ((X _⦋1⦌) _⦋2⦌) _⦋0⦌) : Prop where
  /-- The end of the lower slab. -/
  lower : ((X _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U =
    triangleOf X z 0 p 3
  /-- The start of the upper slab. -/
  upper : ((X _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) V =
    triangleOf X z 0 q 3
  /-- The long box of the lower slab. -/
  first : ((X _⦋1⦌).δ (2 : Fin 3)).app (op ⦋0⦌) s = ((X.δ (1 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U
  /-- The long box of the upper slab. -/
  second : ((X _⦋1⦌).δ (0 : Fin 3)).app (op ⦋0⦌) s =
    ((X.δ (1 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) V
  /-- The composite of the two long boxes. -/
  long : IsIdle (X _⦋1⦌) (((X _⦋1⦌).δ (1 : Fin 3)).app (op ⦋0⦌) s)
  /-- The outer box of the lower slab. -/
  lowerBox : IsIdle (X _⦋1⦌) (((X.δ i).app (op ⦋1⦌)).app (op ⦋0⦌) U)
  /-- The outer box of the upper slab. -/
  upperBox : IsIdle (X _⦋1⦌) (((X.δ j).app (op ⦋1⦌)).app (op ⦋0⦌) V)
  /-- The bottom of the other box of the lower slab. -/
  bottom : IsIdle (X ⋙ (evaluation _ _).obj (op ⦋0⦌)) (levelMap (SimplexCategory.δ j)
    (((X _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) U))
  /-- The top of the other box of the upper slab. -/
  top : IsIdle (X ⋙ (evaluation _ _).obj (op ⦋0⦌)) (levelMap (SimplexCategory.δ i)
    (((X _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) V))

section Map

variable {p q : Fin 4} {i j : Fin 3} {z : levelPoint X 3} {U V : ((X _⦋2⦌) _⦋1⦌) _⦋0⦌}
  {s : ((X _⦋1⦌) _⦋2⦌) _⦋0⦌} (φ : X ⟶ Y)

/-- Maps keep configurations. -/
theorem IsConfiguration.map (h : IsConfiguration p q i j z U V s) :
    IsConfiguration p q i j (mapPoint φ z) (((φ.app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) U)
      (((φ.app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) V)
      (((φ.app (op ⦋1⦌)).app (op ⦋2⦌)).app (op ⦋0⦌) s) := by
  have hs : ∀ {a b b' : SimplexCategoryᵒᵖ} (f : b ⟶ b') (x : ((X.obj a).obj b) _⦋0⦌),
      ((Y.obj a).map f).app (op ⦋0⦌) (((φ.app a).app b).app (op ⦋0⦌) x) =
        ((φ.app a).app b').app (op ⦋0⦌) (((X.obj a).map f).app (op ⦋0⦌) x) := fun {a _ _} f x =>
    (congrArg (fun t => t.app (op ⦋0⦌) x) ((φ.app a).naturality f)).symm
  have hf : ∀ {a a' b : SimplexCategoryᵒᵖ} (f : a ⟶ a') (x : ((X.obj a).obj b) _⦋0⦌),
      ((Y.map f).app b).app (op ⦋0⦌) (((φ.app a).app b).app (op ⦋0⦌) x) =
        ((φ.app a').app b).app (op ⦋0⦌) (((X.map f).app b).app (op ⦋0⦌) x) := fun {_ _ b} f x =>
    (congrArg (fun t => (t.app b).app (op ⦋0⦌) x) (φ.naturality f)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hs _ U).trans ((congrArg (mapPoint φ) h.lower).trans (triangleOf_map φ z 0 p 3).symm)
  · exact (hs _ V).trans ((congrArg (mapPoint φ) h.upper).trans (triangleOf_map φ z 0 q 3).symm)
  · exact (hs _ s).trans ((congrArg _ h.first).trans (hf _ U).symm)
  · exact (hs _ s).trans ((congrArg _ h.second).trans (hf _ V).symm)
  · exact (congrArg (IsIdle _) (hs _ s)).mpr (h.long.map (φ.app (op ⦋1⦌)))
  · exact (congrArg (IsIdle _) (hf _ U)).mpr (h.lowerBox.map (φ.app (op ⦋1⦌)))
  · exact (congrArg (IsIdle _) (hf _ V)).mpr (h.upperBox.map (φ.app (op ⦋1⦌)))
  · exact (congrArg (IsIdle _) ((congrArg (levelMap _) (hs _ U)).trans (hf _ _))).mpr
      (h.bottom.map (Functor.whiskerRight φ ((evaluation _ _).obj (op ⦋0⦌))))
  · exact (congrArg (IsIdle _) ((congrArg (levelMap _) (hs _ V)).trans (hf _ _))).mpr
      (h.top.map (Functor.whiskerRight φ ((evaluation _ _).obj (op ⦋0⦌))))

end Map

section Corner

variable {U U' : ((X _⦋1⦌) _⦋1⦌) _⦋0⦌} {z z' : levelPoint X 2}

/-- Maps keep joined corners. -/
theorem AreCornersJoined.map (h : AreCornersJoined U U' z z') (φ : X ⟶ Y) :
    AreCornersJoined (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) U)
      (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) U') (mapPoint φ z) (mapPoint φ z') := by
  obtain ⟨u, t, h⟩ := h
  refine ⟨u.map ((φ.app (op ⦋1⦌)).app (op ⦋1⦌)), t.map ((φ.app (op ⦋2⦌)).app (op ⦋0⦌)), ?_⟩
  refine (congrArg (fun f => f.app (op ⦋1⦌) u.edge)
    ((φ.app (op ⦋1⦌)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).symm.trans
      ((congrArg (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋1⦌)) h).trans ?_)
  exact congrArg (fun f => (f.app (op ⦋0⦌)).app (op ⦋1⦌) t.edge)
    (φ.naturality (SimplexCategory.δ (1 : Fin 3)).op)

/-- A path of squares over a path of triangles, as maps out of the interval. -/
theorem AreCornersJoined.exists_paths (h : AreCornersJoined U U' z z') :
    ∃ (τU : (Δ[1] : SSet.{0}) ⟶ (X _⦋1⦌) _⦋1⦌) (τz : (Δ[1] : SSet.{0}) ⟶ (X _⦋2⦌) _⦋0⦌),
      τU ≫ (X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
          τz ≫ (X.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) ∧
        (intervalVertex 0 ≫ τU = SSet.const U ∧ intervalVertex 1 ≫ τU = SSet.const U') ∧
        intervalVertex 0 ≫ τz = SSet.const z ∧ intervalVertex 1 ≫ τz = SSet.const z' := by
  obtain ⟨u, t, h⟩ := h
  refine ⟨SSet.yonedaEquiv.symm u.edge, SSet.yonedaEquiv.symm t.edge, ?_,
    ⟨intervalVertex_zero_comp_edge u, intervalVertex_one_comp_edge u⟩,
    intervalVertex_zero_comp_edge t, intervalVertex_one_comp_edge t⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact h

end Corner

section Forcing

variable {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- The two long boxes of a configuration compose. -/
theorem IsConfiguration.isComposite {p q : Fin 4} {i j : Fin 3} {z : levelPoint Y 3}
    {U V : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌} {s : ((Y _⦋1⦌) _⦋2⦌) _⦋0⦌} (h : IsConfiguration p q i j z U V s) :
    HoArrow.IsComposite ((HoArrow.ofEdge U).map (Y.δ 1)) ((HoArrow.ofEdge V).map (Y.δ 1))
      (HoArrow.ofEdge (((Y _⦋1⦌).δ (1 : Fin 3)).app (op ⦋0⦌) s)) := by
  rw [HoArrow.map_ofEdge, HoArrow.map_ofEdge, ← h.first, ← h.second]
  exact HoArrow.isComposite_of_triangle s

/-- **Units move along joined corners.** -/
theorem isUnitSquare_of_areCornersJoined {U U' : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z z' : levelPoint Y 2}
    (h : AreCornersJoined U U' z z') (hU : IsUnitSquare hrows hcols U z) :
    IsUnitSquare hrows hcols U' z' := by
  obtain ⟨τU, τz, hτ, ⟨h₀, h₁⟩, h₂, h₃⟩ := h.exists_paths
  exact hU.of_path τU τz hτ h₀ h₁ h₂ h₃

variable (hrows hcols)

/-- **Two configurations force a unit.**  Let `U`, `V` cancel over `z`, let `U'`, `V'` cancel in the
mirrored way over `z'`, and let the two corners be joined.  Then a map to a bisimplicial space with
complete rows and adjointable edges sends the corner to the unit of an adjunction. -/
theorem isUnitSquare_of_configurations
    (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))
    (hc : ∀ a, IsCompleteSegalSpace (Y.obj a)) (hadj : ∀ f : levelPoint Y 1, IsAdjointable Y f)
    (φ : X ⟶ Y) {z z' : levelPoint X 3} {U V U' V' : ((X _⦋2⦌) _⦋1⦌) _⦋0⦌}
    {s s' : ((X _⦋1⦌) _⦋2⦌) _⦋0⦌} (h : IsConfiguration 1 2 2 0 z U V s)
    (h' : IsConfiguration 2 1 0 2 z' U' V' s')
    (hj : AreCornersJoined (((X.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U')
      (((X.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U) (triangleOf X z' 0 1 2)
      (triangleOf X z 1 2 3)) :
    IsUnitSquare hrows hcols (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
      (((X.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U)) (mapPoint φ (triangleOf X z 1 2 3)) := by
  have k := h.map φ
  have k' := h'.map φ
  have cap := hasSurjectiveCap_of_mirroredSlabs hrows hcols hY k'.lower k'.upper
    ((congrArg SSet.π₀.mk (congrArg (levelMap · _) (by decide))).trans k'.bottom.choose_spec)
    ((congrArg SSet.π₀.mk (congrArg (levelMap · _) (by decide))).trans k'.top.choose_spec)
    (k'.lowerBox.isIso_map (hrows _)) (k'.upperBox.isIso_map (hrows _)) k'.isComposite
    (k'.long.isIso (hrows _))
  have hf : ∀ (i : Fin 3) (W : ((X _⦋2⦌) _⦋1⦌) _⦋0⦌),
      ((Y.δ i).app (op ⦋1⦌)).app (op ⦋0⦌) (((φ.app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) W) =
        ((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (((X.δ i).app (op ⦋1⦌)).app (op ⦋0⦌) W) :=
    fun i W => (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌) W)
      (φ.naturality (SimplexCategory.δ i).op)).symm
  rw [hf, triangleOf_map] at cap
  obtain ⟨τU, τz, hτ, ⟨h₀, h₁⟩, h₂, h₃⟩ := (hj.map φ).exists_paths
  have cap' := cap.of_path τU τz hτ h₀ h₁ h₂ h₃
  rw [← hf, mapPoint, ← triangleOf_map] at cap' ⊢
  exact (isUnitSlab_of_twoSlabs hrows hcols hY (hc _) (hc _) k.lower k.upper
    ((congrArg SSet.π₀.mk (congrArg (levelMap · _) (by decide))).trans k.bottom.choose_spec)
    ((congrArg SSet.π₀.mk (congrArg (levelMap · _) (by decide))).trans k.top.choose_spec)
    (k.lowerBox.isIso_map (hrows _)) (k.upperBox.isIso_map (hrows _)) k.isComposite
    (k.long.isIso (hrows _)) (hadj _) cap').corner

end Forcing

end CobordismSingularities
