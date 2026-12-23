import Canon.Lemmas.SharedLemmasB.ClosedPart.Surface
import Canon.Lemmas.Bordism.CollarUnique

/-!
# The bordism category of closed curves inside the open-closed category

Reading closed curves as compact curves and bordisms between them as open-closed cobordisms is a
faithful functor between the two categories.

## Main definitions

* `SharedLemmasB.ClosedPart.inclusion`: the functor.

## Main results

* `SharedLemmasB.ClosedPart.equiv_cobordism_iff`: two bordisms are equivalent exactly when the
  open-closed cobordisms are.
* `SharedLemmasB.ClosedPart.isGluing_cobordism`: a gluing of bordisms is a gluing of cobordisms.
-/

open CategoryTheory Manifold Set
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.ClosedPart

variable {M N P : BordismB.ClosedOrientedManifold 1}

/-- Equivalent bordisms are equivalent as open-closed cobordisms, and conversely. -/
theorem equiv_cobordism_iff {W W' : BordismB M N} :
    (cobordism W).Equiv (cobordism W') ↔ W.Equiv W' := by
  constructor
  · rintro ⟨ψ, ho, hi, hj⟩
    let φ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W'.carrier :=
      (toQuarter W.carrier).trans (ψ.trans (toQuarter W'.carrier).symm)
    exact BordismB.equiv_of_boundary φ
      ((preserves_toQuarter W.orientation).diffeomorph_trans
        (ho.diffeomorph_trans (preserves_toQuarter W'.orientation).diffeomorph_symm))
      (fun x => hi (toCurve M x)) fun y => hj (toCurve N y)
  · rintro ⟨φ, ho, ⟨ε, hε, hi⟩, ⟨δ, hδ, hj⟩⟩
    let ψ : (cobordism W).carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ (cobordism W').carrier :=
      (toQuarter W.carrier).symm.trans (φ.trans (toQuarter W'.carrier))
    have h0 : (halfLineMk 0).1 0 = 0 := by simp [halfLineMk]
    exact ⟨ψ, (preserves_toQuarter W.orientation).diffeomorph_symm.diffeomorph_trans
        (ho.diffeomorph_trans (preserves_toQuarter W'.orientation)),
      fun x => hi (halfLineMk 0, (toCurve M).symm x) (h0.trans_lt hε),
      fun y => hj (halfLineMk 0, (toCurve N).symm y) (h0.trans_lt hδ)⟩

/-- A map between bordisms, read between the open-closed cobordisms. -/
def cobordismMap {M' N' : BordismB.ClosedOrientedManifold 1} {W : BordismB M N}
    {V : BordismB M' N'} (j : W.carrier → V.carrier) (w : (cobordism W).carrier) :
    (cobordism V).carrier :=
  toQuarter V.carrier (j ((toQuarter W.carrier).symm w))

/-- A local diffeomorphism between bordisms which preserves orientation is one between the
open-closed cobordisms. -/
theorem isLocalDiffeomorphAt_cobordismMap {M' N' : BordismB.ClosedOrientedManifold 1}
    {W : BordismB M N} {V : BordismB M' N'} {j : W.carrier → V.carrier} {w : W.carrier}
    (h : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j w ∧ W.orientation.PreservesAt V.orientation j w) :
    IsLocalDiffeomorphAt quarterPlane quarterPlane ∞ (cobordismMap j) (toQuarter W.carrier w) ∧
      (cobordism W).orientation.PreservesAt (cobordism V).orientation (cobordismMap j)
        (toQuarter W.carrier w) := by
  have hW := (toQuarter W.carrier).symm.isLocalDiffeomorph (toQuarter W.carrier w)
  have hV := (toQuarter V.carrier).isLocalDiffeomorph (j w)
  have hj : IsLocalDiffeomorphAt quarterPlane (𝓡∂ 2) ∞ (j ∘ (toQuarter W.carrier).symm)
      (toQuarter W.carrier w) := IsLocalDiffeomorphAt.comp (𝓡∂ 2) V.carrier hW h.1
  refine ⟨IsLocalDiffeomorphAt.comp quarterPlane (OverQuarter V.carrier) hj hV, ?_⟩
  exact Manifold.Orientation.PreservesAt.comp (preserves_toQuarter V.orientation _)
    (Manifold.Orientation.PreservesAt.comp h.2
      ((preserves_toQuarter W.orientation).diffeomorph_symm _) (h.1.mdifferentiableAt (by simp))
      (hW.mdifferentiableAt (by simp)))
    (hV.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))

/-- A gluing of two bordisms is a gluing of the two open-closed cobordisms. -/
theorem isGluing_cobordism {W₁ : BordismB M N} {W₂ : BordismB N P} {V : BordismB M P}
    {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    (h : BordismB.IsGluing W₁ W₂ V j₁ j₂) :
    OpenClosedBordism.IsGluing (cobordism W₁) (cobordism W₂) (cobordism V) (cobordismMap j₁)
      (cobordismMap j₂) := by
  have hc₁ := isLocalDiffeomorph_quarterCollar W₁.isLocalDiffeomorph_outCollar
  have hc₂ := isLocalDiffeomorph_quarterCollar W₂.isLocalDiffeomorph_inCollar
  have hi₁ : Function.Injective (quarterCollar W₁.outCollar) :=
    fun _ _ h => (collarDomain N).injective (W₁.injective_outCollar h)
  have hi₂ : Function.Injective (quarterCollar W₂.inCollar) :=
    fun _ _ h => (collarDomain N).injective (W₂.injective_inCollar h)
  have h0 : (halfLineMk 0).1 0 = 0 := by simp [halfLineMk]
  refine ⟨⟨quarterCollar (W := W₁.carrier) W₁.outCollar,
    quarterCollar (W := W₂.carrier) W₂.inCollar, ⟨hc₁, hi₁, fun _ => rfl⟩,
    ⟨hc₂, hi₂, fun _ => rfl⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_,
    BordismB.isFaceCollar_of_compactSpace hc₁ hi₁, BordismB.isFaceCollar_of_compactSpace hc₂ hi₂⟩,
    ?_, ?_⟩
  · exact h.continuous_left
  · exact h.continuous_right
  · exact h.injective_left
  · exact h.injective_right
  · exact h.range_union
  · intro a b
    refine (h.eq_iff a b).trans ⟨fun ⟨y, ha, hb⟩ => ⟨toCurve N y, ha, hb⟩,
      fun ⟨y, ha, hb⟩ => ⟨(toCurve N).symm y, ha, hb⟩⟩
  · exact fun a ha => isLocalDiffeomorphAt_cobordismMap (w := (toQuarter W₁.carrier).symm a)
      (h.2.2.2.1 _ fun ⟨p, hp, hpa⟩ => ha ⟨(collarDomain N).symm p, hp, hpa⟩)
  · exact fun b hb => isLocalDiffeomorphAt_cobordismMap (w := (toQuarter W₂.carrier).symm b)
      (h.2.2.2.2.1 _ fun ⟨p, hp, hpb⟩ => hb ⟨(collarDomain N).symm p, hp, hpb⟩)
  · intro y
    let e : (ℝ × (curve N).carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡∂ 1), 𝓘(ℝ, ℝ).prod (𝓡 1)⟯
        (ℝ × N.carrier) := (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr (toCurve N).symm
    have key : BordismB.seamBicollar (quarterCollar (W := W₁.carrier) W₁.outCollar)
        (quarterCollar (W := W₂.carrier) W₂.inCollar) (cobordismMap (V := V) j₁)
        (cobordismMap (V := V) j₂) =
          toQuarter V.carrier ∘ BordismB.bicollar W₁ W₂ j₁ j₂ ∘ e := funext fun p =>
      (apply_ite (toQuarter V.carrier) (p.1 ≤ 0)
        (j₁ (W₁.outCollar (halfLineMk (-p.1), (toCurve N).symm p.2)))
        (j₂ (W₂.inCollar (halfLineMk p.1, (toCurve N).symm p.2)))).symm
    refine key ▸ ?_
    exact IsLocalDiffeomorphAt.comp quarterPlane (OverQuarter V.carrier)
      (IsLocalDiffeomorphAt.comp (𝓡∂ 2) V.carrier (e.isLocalDiffeomorph (0, y))
        (h.isLocalDiffeomorphAt_bicollar _)) ((toQuarter V.carrier).isLocalDiffeomorph _)
  · obtain ⟨ε, hε, hi⟩ := h.exists_inCollar
    exact fun x => hi (halfLineMk 0, (toCurve M).symm x) (h0.trans_lt hε)
  · obtain ⟨ε, hε, hi⟩ := h.exists_outCollar
    exact fun x => hi (halfLineMk 0, (toCurve P).symm x) (h0.trans_lt hε)

/-- The cylinder over a closed curve is the cylinder over the compact curve. -/
theorem equiv_cobordism_cylinder (M : BordismB.ClosedOrientedManifold 1) :
    (cobordism (BordismB.cylinder M)).Equiv (OpenClosedBordism.cylinder (curve M)) := by
  let e : (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), quarterPlane⟯
      (Icc (0 : ℝ) 1 × (curve M).carrier) :=
    (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr (toCurve M)
  have he : ((Manifold.Orientation.icc 0 1).prod M.orientation).Preserves
      ((Manifold.Orientation.icc 0 1).prod (curve M).orientation) e :=
    (Manifold.Orientation.preserves_diffeomorph_refl _).prodMap
      (preserves_toCurve_symm M).diffeomorph_symm
      ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).mdifferentiable (by simp))
      ((toCurve M).mdifferentiable (by simp))
  exact ⟨(toQuarter (BordismB.cylinder M).carrier).symm.trans
      ((BordismB.cylinderDiffeomorph M).trans e),
    (preserves_toQuarter _).diffeomorph_symm.diffeomorph_trans
      ((BordismB.preserves_cylinderDiffeomorph M).diffeomorph_trans he),
    fun _ => rfl, fun _ => rfl⟩

/-- The bordism category of closed oriented curves inside the category of open-closed
cobordisms. -/
def inclusion : BordismB.ClosedOrientedManifold 1 ⥤ CompactOrientedCurve where
  obj := curve
  map {M N} := Quotient.map (sa := BordismB.setoid M N)
    (sb := OpenClosedBordism.setoid (curve M) (curve N)) cobordism
    fun _ _ h => equiv_cobordism_iff.2 h
  map_id M := OpenClosedBordism.Hom.mk_eq_mk_iff.2 (equiv_cobordism_cylinder M)
  map_comp f g := by
    obtain ⟨W₁, rfl⟩ := BordismB.Hom.exists_rep f
    obtain ⟨W₂, rfl⟩ := BordismB.Hom.exists_rep g
    have h := BordismB.isGluing_glue W₁ W₂
    refine (congrArg _ (BordismB.Hom.comp_eq_of_isComp
      ⟨W₁, W₂, _, _, _, rfl, rfl, rfl, h⟩)).trans ?_
    exact (OpenClosedBordism.Hom.mk_comp_mk (isGluing_cobordism h)).symm

/-- The functor on the class of a bordism. -/
theorem inclusion_map_mk (W : BordismB M N) :
    inclusion.map (X := M) (Y := N) (BordismB.Hom.mk W) =
      OpenClosedBordism.Hom.mk (cobordism W) :=
  rfl

/-- The bordism category of closed oriented curves is a subcategory of the category of open-closed
cobordisms. -/
instance : inclusion.Faithful where
  map_injective {M N f g} h := by
    obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep f
    obtain ⟨W', rfl⟩ := BordismB.Hom.exists_rep g
    exact BordismB.Hom.mk_eq_mk_iff.2
      (equiv_cobordism_iff.1 (OpenClosedBordism.Hom.mk_eq_mk_iff.1 h))

/-- The open-closed cobordism of a bordism has no free boundary. -/
theorem freeBoundary_cobordism (W : BordismB M N) : (cobordism W).freeBoundary = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw => hw.2 ?_
  have hb := (ModelChange.boundary_eq (contMDiffOn_quarterChart 1) (contMDiffOn_quarterChart_symm 1)
    one_ne_zero W.carrier fun _ => mem_source_quarterChart _).subset hw.1
  obtain ⟨v, hv, rfl⟩ := hb
  rw [W.boundary_eq] at hv
  have hi : ∀ {L : BordismB.ClosedOrientedManifold 1} (x : (curve L).carrier),
      x ∈ (𝓡∂ 1).interior (curve L).carrier := fun {L} x =>
    BoundarylessManifold.isInteriorPoint (I := 𝓡∂ 1) (M := OverHalfSpace 1 L.carrier)
  rcases hv with h | h
  · obtain ⟨x, rfl⟩ := (mem_image_halfLine_zero_iff _ _).1 h
    exact Or.inl ⟨toCurve M x, hi _, rfl⟩
  · obtain ⟨x, rfl⟩ := (mem_image_halfLine_zero_iff _ _).1 h
    exact Or.inr ⟨toCurve N x, hi _, rfl⟩

end SharedLemmasB.ClosedPart
