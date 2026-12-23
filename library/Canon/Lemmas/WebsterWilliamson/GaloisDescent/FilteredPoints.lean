import Canon.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Mathlib.Algebra.Algebra.Subalgebra.Directed
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Points of algebraic quotient stacks in filtered colimits of algebras

The space and the group of an algebraic quotient stack over a field are locally of finite
presentation. So their points with values in a filtered colimit of algebras are the colimit of
their points with values in the algebras. In particular, if an algebra is the union of a directed
family of subalgebras, then each point comes from one of the subalgebras, and two points that agree
in the algebra agree in one of the subalgebras.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k]

/-- The functor of points of a scheme locally of finite presentation preserves filtered colimits of
algebras. -/
theorem preservesFilteredColimits_algSpec_yoneda (X : Over (Spec (.of k)))
    [LocallyOfFinitePresentation X.hom] :
    PreservesFilteredColimitsOfSize.{0, 0}
      ((algSpec (.of k)).rightOp ⋙ yoneda.obj X) where
  preserves_filtered_colimits J _ _ := by
    refine ⟨fun {K} ↦ ?_⟩
    let D : Jᵒᵖ ⥤ Over (Spec (.of k)) := (K ⋙ (algSpec (.of k)).rightOp).leftOp
    have (i : Jᵒᵖ) : IsAffine (D.obj i).left :=
      inferInstanceAs (IsAffine (Spec (.of (K.obj i.unop))))
    have {i j : Jᵒᵖ} (f : i ⟶ j) : IsAffineHom (D.map f).left := by infer_instance
    have h : PreservesColimit D.op (yoneda.obj X) := Scheme.preservesColimit_yoneda D X
    have : PreservesColimit (K ⋙ (algSpec (.of k)).rightOp) (yoneda.obj X) :=
      ⟨fun {c} hc ↦ ⟨IsColimit.ofWhiskerEquivalence (opOpEquivalence J)
        (h.preserves (hc.whiskerEquivalence (opOpEquivalence J))).some⟩⟩
    have : PreservesLimit K.op (algSpec (.of k)) :=
      (preservesLimitsOfSize_algSpec.{0, 0} (R := .of k)).preservesLimitsOfShape.preservesLimit
    have : PreservesColimit K (algSpec (.of k)).rightOp := preservesColimit_rightOp ..
    exact comp_preservesColimit _ _

section Functors

variable {S : QuotientStack k} [S.IsAlgebraic]

/-- The points of the space of an algebraic quotient stack with values in a filtered colimit of
algebras are the colimit of the points with values in the algebras. -/
theorem preservesFilteredColimits_space : PreservesFilteredColimitsOfSize.{0, 0} S.space := by
  obtain ⟨X, hX, -, -, ⟨e⟩⟩ := IsAlgebraic.exists_space (S := S)
  have := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 hX
  have := preservesFilteredColimits_algSpec_yoneda X
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso e.symm⟩

/-- The points of the group of an algebraic quotient stack with values in a filtered colimit of
algebras are the colimit of the points with values in the algebras. -/
theorem preservesFilteredColimits_group :
    PreservesFilteredColimitsOfSize.{0, 0} (S.group ⋙ forget GrpCat) := by
  obtain ⟨G, -, hG, ⟨e⟩⟩ := IsAlgebraic.exists_group (S := S)
  have := preservesFilteredColimits_algSpec_yoneda G
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso e.symm⟩

end Functors

section Union

variable {A ι : Type} [CommRing A] [Algebra k A] [Nonempty ι] {B : ι → Subalgebra k A}

/-- A functor on the algebras over a field that preserves filtered colimits, at the union of a
directed family of subalgebras: each element comes from one of the subalgebras, and two elements
over a subalgebra that agree in the algebra agree in a larger member of the family. -/
theorem exists_map_subalgebra_val (F : CommAlgCat.{0} k ⥤ Type)
    [PreservesFilteredColimitsOfSize.{0, 0} F] (hB : Directed (· ≤ ·) B) (h : ⨆ i, B i = ⊤) :
    (∀ x : F.obj (.of k A), ∃ (i : ι) (y : F.obj (.of k (B i))),
      F.map (CommAlgCat.ofHom (B i).val) y = x) ∧
      ∀ (i : ι) (y z : F.obj (.of k (B i))),
        F.map (CommAlgCat.ofHom (B i).val) y = F.map (CommAlgCat.ofHom (B i).val) z →
          ∃ (j : ι) (hij : B i ≤ B j), F.map (CommAlgCat.ofHom (Subalgebra.inclusion hij)) y =
            F.map (CommAlgCat.ofHom (Subalgebra.inclusion hij)) z := by
  let := Preorder.lift B
  have : IsDirected ι (· ≤ ·) := ⟨hB⟩
  let K : ι ⥤ CommAlgCat.{0} k :=
    { obj i := .of k (B i)
      map f := CommAlgCat.ofHom (Subalgebra.inclusion (leOfHom f)) }
  let c : Cocone K := ⟨.of k A, { app i := CommAlgCat.ofHom (B i).val }⟩
  let f (s : Cocone K) (i : ι) : B i →ₐ[k] s.pt := (s.ι.app i).hom
  have hf (s : Cocone K) (i j : ι) (hij : B i ≤ B j) :
      f s i = (f s j).comp (Subalgebra.inclusion hij) :=
    congrArg CommAlgCat.Hom.hom (s.w (homOfLE hij : i ⟶ j)).symm
  let lift (s : Cocone K) : A →ₐ[k] s.pt :=
    (Subalgebra.iSupLift B hB (f s) (hf s) ⊤ h.ge).comp Algebra.toTop
  have lift_apply (s : Cocone K) {i : ι} {x : A} (hx : x ∈ B i) : lift s x = f s i ⟨x, hx⟩ :=
    Subalgebra.iSupLift_of_mem B (dir := hB) (hf := hf s) (Algebra.toTop x) hx
  have hc : IsColimit c :=
    { desc s := CommAlgCat.ofHom (lift s)
      fac s i := by
        ext x
        exact lift_apply s x.2
      uniq s m hm := by
        ext x
        obtain ⟨i, hi⟩ : ∃ i, x ∈ B i := by
          have hx : x ∈ ⨆ i, B i := h ▸ Algebra.mem_top
          simpa [← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed hB] using hx
        exact congr(($(hm i)).hom ⟨x, hi⟩).trans (lift_apply s hi).symm }
  have hF := isColimitOfPreserves F hc
  refine ⟨fun x ↦ Types.jointly_surjective _ hF x, fun i y z hyz ↦ ?_⟩
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hF y z).1 hyz
  exact ⟨j, leOfHom f, hf⟩

variable {S : QuotientStack k} [S.IsAlgebraic]

/-- Let `A` be the union of a directed family of subalgebras. Each point of the space of an
algebraic quotient stack with values in `A` comes from one of the subalgebras. -/
theorem exists_mapPoint_val_eq (hB : Directed (· ≤ ·) B) (h : ⨆ i, B i = ⊤) (x : S.Points A) :
    ∃ (i : ι) (y : S.Points (B i)), mapPoint (B i).val y = x :=
  have := preservesFilteredColimits_space (S := S)
  (exists_map_subalgebra_val S.space hB h).1 x

/-- Let `A` be the union of a directed family of subalgebras. Two points of the space of an
algebraic quotient stack over one of the subalgebras that agree over `A` agree over a larger
subalgebra of the family. -/
theorem exists_mapPoint_inclusion_eq (hB : Directed (· ≤ ·) B) (h : ⨆ i, B i = ⊤) {i : ι}
    {x y : S.Points (B i)} (hxy : mapPoint (B i).val x = mapPoint (B i).val y) :
    ∃ (j : ι) (hij : B i ≤ B j),
      mapPoint (Subalgebra.inclusion hij) x = mapPoint (Subalgebra.inclusion hij) y :=
  have := preservesFilteredColimits_space (S := S)
  (exists_map_subalgebra_val S.space hB h).2 i x y hxy

/-- Let `A` be the union of a directed family of subalgebras. Each point of the group of an
algebraic quotient stack with values in `A` comes from one of the subalgebras. -/
theorem exists_mapGroup_val_eq (hB : Directed (· ≤ ·) B) (h : ⨆ i, B i = ⊤) (g : S.Group A) :
    ∃ (i : ι) (g' : S.Group (B i)), mapGroup (B i).val g' = g :=
  have := preservesFilteredColimits_group (S := S)
  (exists_map_subalgebra_val (S.group ⋙ forget GrpCat) hB h).1 g

/-- Let `A` be the union of a directed family of subalgebras. Two points of the group of an
algebraic quotient stack over one of the subalgebras that agree over `A` agree over a larger
subalgebra of the family. -/
theorem exists_mapGroup_inclusion_eq (hB : Directed (· ≤ ·) B) (h : ⨆ i, B i = ⊤) {i : ι}
    {g g' : S.Group (B i)} (hg : mapGroup (B i).val g = mapGroup (B i).val g') :
    ∃ (j : ι) (hij : B i ≤ B j),
      mapGroup (Subalgebra.inclusion hij) g = mapGroup (Subalgebra.inclusion hij) g' :=
  have := preservesFilteredColimits_group (S := S)
  (exists_map_subalgebra_val (S.group ⋙ forget GrpCat) hB h).2 i g g' hg

end Union

end WebsterWilliamson.QuotientStack
