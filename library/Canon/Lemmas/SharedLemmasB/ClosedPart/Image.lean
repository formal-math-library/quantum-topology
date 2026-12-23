import Canon.Lemmas.SharedLemmasB.ClosedPart.Functor
import Canon.Lemmas.Bordism.Unoriented.TwoFaces
import Canon.Lemmas.OpenClosedBordism.GluingComponents
import Canon.Lemmas.OpenClosedTFT.Smoothing.Surface

/-!
# Open-closed cobordisms without free boundary

An open-closed cobordism between closed curves comes from a bordism exactly when it has no free
boundary: its surface has no corner points, so it is a surface with boundary.

## Main definitions

* `SharedLemmasB.ClosedPart.bordism h`: the bordism of an open-closed cobordism without free boundary.

## Main results

* `SharedLemmasB.ClosedPart.exists_cobordism_equiv_iff`: the cobordisms which come from bordisms.
* `SharedLemmasB.ClosedPart.exists_inclusion_map_eq_iff`: the same for morphisms.
-/

open CategoryTheory Manifold Set
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.ClosedPart

variable {M N : BordismB.ClosedOrientedManifold 1}

/-- A closed curve has no boundary points. -/
theorem boundary_curve (M : BordismB.ClosedOrientedManifold 1) :
    (𝓡∂ 1).boundary (curve M).carrier = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 1) (M := OverHalfSpace 1 M.carrier)

variable (V : OpenClosedBordism (curve M) (curve N))

/-- An open-closed cobordism between closed curves has no corner points, so there are no corners to
open. -/
def openings : OpenClosedTFT.CornerOpenings V.carrier Empty where
  collar i := i.elim
  isLocalDiffeomorph_collar i := i.elim
  injective_collar i := i.elim
  disjoint_range i := i.elim
  exists_corner v hv := by
    rcases V.corner_mem v hv with ⟨x, hx, -⟩ | ⟨y, hy, -⟩
    · exact absurd hx (boundary_curve M ▸ notMem_empty x)
    · exact absurd hy (boundary_curve N ▸ notMem_empty y)

/-- The surface of an open-closed cobordism between closed curves is a surface with boundary. -/
def toHalf : V.carrier ≃ₘ^∞⟮quarterPlane, 𝓡∂ 2⟯ (openings V).Opened :=
  IsLocalDiffeomorph.diffeomorphOfBijective (f := (openings V).toOpened)
    (fun v => (openings V).isLocalDiffeomorphAt_toOpened fun h => by
      obtain ⟨i, -⟩ := mem_iUnion.1 h
      exact i.elim)
    ⟨fun _ _ h => h, fun v => ⟨v, rfl⟩⟩

/-- The orientation of the surface, for its charts in the half plane. -/
def halfOrientation : Manifold.Orientation (𝓡∂ 2) (openings V).Opened :=
  V.orientation.comap (toHalf V).symm ((toHalf V).symm.contMDiff.of_le (by simp))
    fun x => ((toHalf V).symm.isLocalDiffeomorph x).bijective_mfderiv (by simp)

/-- The two atlases have the same orientation. -/
theorem preserves_toHalf_symm : (halfOrientation V).Preserves V.orientation (toHalf V).symm :=
  Manifold.Orientation.preserves_comap _ _ _ _

variable {V}

section Collar

variable {L : BordismB.ClosedOrientedManifold 1}
  {c : EuclideanHalfSpace 1 × (curve L).carrier → V.carrier}

/-- A collar in the surface with corners, read in the surface with boundary. -/
def halfCollar (c : EuclideanHalfSpace 1 × (curve L).carrier → V.carrier)
    (p : EuclideanHalfSpace 1 × L.carrier) : (openings V).Opened :=
  toHalf V (c ((collarDomain L).symm p))

/-- A collar stays a local diffeomorphism. -/
theorem isLocalDiffeomorph_halfCollar (hc : IsLocalDiffeomorph quarterPlane quarterPlane ∞ c) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (halfCollar c) := fun p =>
  IsLocalDiffeomorphAt.comp (𝓡∂ 2) (openings V).Opened
    (IsLocalDiffeomorphAt.comp quarterPlane V.carrier
      ((collarDomain L).symm.isLocalDiffeomorph p) (hc _))
    ((toHalf V).isLocalDiffeomorph _)

/-- An injective collar stays injective. -/
theorem injective_halfCollar (hc : Function.Injective c) : Function.Injective (halfCollar c) :=
  (toHalf V).injective.comp (hc.comp (collarDomain L).symm.injective)

/-- A collar which preserves orientation does so in the surface with boundary. -/
theorem preserves_halfCollar {o : Manifold.Orientation quarterPlane V.carrier}
    {o' : Manifold.Orientation (𝓡∂ 2) (openings V).Opened} (ho : o.Preserves o' (toHalf V))
    (hc : IsLocalDiffeomorph quarterPlane quarterPlane ∞ c)
    (h : (BordismB.halfLine.prod (curve L).orientation).Preserves o c) :
    (BordismB.halfLine.prod L.orientation).Preserves o' (halfCollar c) := by
  have h₁ := (preserves_collarDomain L).diffeomorph_symm
  intro p
  exact Manifold.Orientation.PreservesAt.comp (ho _)
    (Manifold.Orientation.PreservesAt.comp (h _) (h₁ p) ((hc _).mdifferentiableAt (by simp))
      ((collarDomain L).symm.mdifferentiable (by simp) p))
    ((toHalf V).mdifferentiable (by simp) _)
    (((hc _).mdifferentiableAt (by simp)).comp p
      ((collarDomain L).symm.mdifferentiable (by simp) p))

/-- A collar meets the boundary in its end. -/
theorem mem_image_halfCollar_iff (w : V.carrier) :
    toHalf V w ∈ halfCollar c '' {p | p.1.1 0 = 0} ↔ ∃ x, c (halfLineMk 0, x) = w := by
  rw [mem_image_halfLine_zero_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨toCurve L y, ((toHalf V).injective hy).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(toCurve L).symm x, rfl⟩

end Collar

/-- The bordism of an open-closed cobordism without free boundary: the same surface with the same
ends. -/
def bordism (h : V.freeBoundary = ∅) : BordismB M N where
  carrier := (openings V).Opened
  chartedSpace := inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) (openings V).Opened)
  isManifold := inferInstanceAs (IsManifold (𝓡∂ 2) ∞ (openings V).Opened)
  orientation := halfOrientation V
  inCollar := halfCollar V.inCollar
  outCollar := halfCollar V.outCollar
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_halfCollar V.isLocalDiffeomorph_inCollar
  injective_inCollar := injective_halfCollar V.injective_inCollar
  preserves_inCollar := preserves_halfCollar (preserves_toHalf_symm V).diffeomorph_symm
    V.isLocalDiffeomorph_inCollar V.preserves_inCollar
  isLocalDiffeomorph_outCollar := isLocalDiffeomorph_halfCollar V.isLocalDiffeomorph_outCollar
  injective_outCollar := injective_halfCollar V.injective_outCollar
  reverses_outCollar := by
    unfold Manifold.Orientation.Reverses
    exact preserves_halfCollar
      (Manifold.Orientation.preserves_neg_neg_iff.2 (preserves_toHalf_symm V).diffeomorph_symm)
      V.isLocalDiffeomorph_outCollar V.reverses_outCollar
  disjoint_range := disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hq⟩ =>
    disjoint_left.1 V.disjoint_range ⟨_, (toHalf V).injective hp⟩ ⟨_, (toHalf V).injective hq⟩
  boundary_eq := by
    ext w
    obtain ⟨w, rfl⟩ := (toHalf V).surjective w
    refine (((toHalf V).isLocalDiffeomorph w).isBoundaryPoint_iff (by simp)).symm.trans ?_
    refine Iff.trans ?_ (or_congr (mem_image_halfCollar_iff w) (mem_image_halfCollar_iff w)).symm
    have h0 : (halfLineMk 0).1 0 = 0 := by simp [halfLineMk]
    constructor
    · intro hw
      rcases not_not.1 fun hn => (h ▸ notMem_empty w) ⟨hw, hn⟩ with ⟨x, -, hx⟩ | ⟨y, -, hy⟩
      · exact Or.inl ⟨x, (V.inCollar_zero x).trans hx⟩
      · exact Or.inr ⟨y, (V.outCollar_zero y).trans hy⟩
    · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · exact ((V.isLocalDiffeomorph_inCollar _).isBoundaryPoint_iff (by simp)).1
          ((mem_boundary_halfLine_prod_iff _).2 (Or.inl h0))
      · exact ((V.isLocalDiffeomorph_outCollar _).isBoundaryPoint_iff (by simp)).1
          ((mem_boundary_halfLine_prod_iff _).2 (Or.inl h0))

/-- The cobordism of the bordism of an open-closed cobordism without free boundary is equivalent to
it. -/
theorem equiv_cobordism_bordism (h : V.freeBoundary = ∅) : (cobordism (bordism h)).Equiv V := by
  let ψ : (cobordism (bordism h)).carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ V.carrier :=
    (toQuarter (bordism h).carrier).symm.trans (toHalf V).symm
  exact ⟨ψ, (preserves_toQuarter (halfOrientation V)).diffeomorph_symm.diffeomorph_trans
      (preserves_toHalf_symm V),
    fun x => ((toHalf V).symm_apply_apply _).trans (V.inCollar_zero x),
    fun y => ((toHalf V).symm_apply_apply _).trans (V.outCollar_zero y)⟩

/-- An open-closed cobordism between closed curves comes from a bordism exactly when it has no free
boundary. -/
theorem exists_cobordism_equiv_iff (V : OpenClosedBordism (curve M) (curve N)) :
    (∃ W : BordismB M N, (cobordism W).Equiv V) ↔ V.freeBoundary = ∅ :=
  ⟨fun ⟨W, hW⟩ => not_nonempty_iff_eq_empty.1 fun hV =>
    (hW.symm.freeBoundary_nonempty hV).ne_empty (freeBoundary_cobordism W),
    fun h => ⟨bordism h, equiv_cobordism_bordism h⟩⟩

/-- A morphism of the open-closed category between closed curves comes from the bordism category
exactly when its surfaces have no free boundary. -/
theorem exists_inclusion_map_eq_iff (V : OpenClosedBordism (curve M) (curve N)) :
    (∃ f : M ⟶ N, inclusion.map f = OpenClosedBordism.Hom.mk V) ↔ V.freeBoundary = ∅ := by
  rw [← exists_cobordism_equiv_iff]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep f
    exact ⟨W, OpenClosedBordism.Hom.mk_eq_mk_iff.1 hf⟩
  · rintro ⟨W, hW⟩
    exact ⟨BordismB.Hom.mk W, OpenClosedBordism.Hom.mk_eq_mk_iff.2 hW⟩

end SharedLemmasB.ClosedPart
