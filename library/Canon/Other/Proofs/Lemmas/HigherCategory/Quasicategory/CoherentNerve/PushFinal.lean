import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.LandingFibre
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SlicePush
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SmallFinalOverBase

/-!
# Finality of moving the last vertex of slices along an arrow

Composing with an arrow between the objects of two vertices of a coherent nerve is, on the fibres
of the slices over a vertex, composition with it on the spaces of maps. So on the simplices lying
over a subcomplex it is final as soon as composition with the arrow is a weak equivalence on the
maps out of the objects of that subcomplex.

## Main definitions

* `Canon.coherentNerve.postcompHom`: composition with an arrow on spaces of maps.
* `Canon.coherentNerve.pushOver`: composition with an arrow on the simplices over a subcomplex.

## Main results

* `Canon.coherentNerve.precomp_iff_pushOver`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CategoryTheory.SimplicialNerve.HornFilling (pt)

universe u

namespace Canon.coherentNerve

variable {C : Type u} [EnrichedCategory SSet.{0} C]
  {v w : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}
  (φ : (point w ⟶[SSet.{0}] point v).obj (op ⦋0⦌))

/-- Composition with an arrow on the spaces of maps from an object. -/
noncomputable def postcompHom (A : C) {B B' : C} (φ : (B ⟶[SSet.{0}] B').obj (op ⦋0⦌)) :
    (A ⟶[SSet.{0}] B) ⟶ (A ⟶[SSet.{0}] B') where
  app L := ↾fun f ↦ compAt f (constAt φ L)
  naturality L L' g := ConcreteCategory.hom_ext _ _ fun f ↦ by
    change compAt _ (constAt φ L') = (A ⟶[SSet.{0}] B').map g (compAt f (constAt φ L))
    rw [map_compAt, map_constAt]
    rfl

/-- Composition with an arrow respects heterogeneous equality of maps. -/
theorem compAt_constAt_heq {A A' B B' : C} (e : A = A')
    (φ : (B ⟶[SSet.{0}] B').obj (op ⦋0⦌)) {L : SimplexCategoryᵒᵖ}
    {f : (A ⟶[SSet.{0}] B).obj L} {f' : (A' ⟶[SSet.{0}] B).obj L} (h : f ≍ f') :
    compAt f (constAt φ L) ≍ compAt f' (constAt φ L) := by
  subst e
  rw [eq_of_heq h]

variable {x : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}

/-- Composition with the arrow on the fibres over a vertex. -/
noncomputable def pushFibre : (fibre w x : SSet.{u}) ⟶ (fibre v x : SSet.{u}) where
  app m := ↾fun σ ↦ ⟨(push φ).app m σ.1,
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (push_comp_forget φ) m) σ.1 :)).trans σ.2⟩
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext (NatTrans.naturality_apply (push φ) g σ.1)

/-- The values on chains of a composed simplex are the values composed with the arrow. -/
theorem chainValue_pushFibre {m L : SimplexCategoryᵒᵖ} (σ : (fibre w x : SSet.{u}).obj m)
    (T : Chain.{u} m.unop L) :
    chainValue ((pushFibre φ).app m σ).2 T = compAt (chainValue σ.2 T) (constAt φ L) := by
  refine eq_of_heq ((castHom_heq _ _ _).trans ?_)
  let a : Fin (m.unop.len + 1 + 1) := (T.top 0).castSucc
  refine (pushed_map_heq_comp (a := pt.{0} a) (b := pt.{0} (Fin.last _))
    (Fin.castSucc_lt_last _).ne rfl (pathOf T)
    (f := castHom rfl (point_eq σ.1 (pt.{0} (Fin.last _)) rfl).symm
      ((σ.1.1.map (pt.{0} a) (pt.{0} (Fin.last _))).app L (pathOf T)))
    (castHom_heq _ _ _)).trans ?_
  exact compAt_constAt_heq (fibre_obj σ.2 _) φ
    ((castHom_heq _ _ _).trans (castHom_heq _ _ _).symm)

/-- On spaces of maps composition with the arrow is composition. -/
theorem fibreUnit_pushFibre :
    fibreUnit w x ≫ pushFibre φ =
      SSet.uliftFunctor.{u, 0}.map (postcompHom (point x) φ) ≫ fibreUnit v x := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun f ↦ ?_
  refine ((fibreIso v x).app m).toEquiv.injective ?_
  show valueMap ((pushFibre φ).app m ((fibreUnit w x).app m f)) =
    valueMap ((fibreUnit v x).app m
      ((SSet.uliftFunctor.{u, 0}.map (postcompHom (point x) φ)).app m f))
  refine SSet.hom_ext fun L ↦ ?_
  refine ConcreteCategory.hom_ext _ _ fun T ↦ ?_
  refine congrArg ULift.up ?_
  refine (chainValue_pushFibre φ _ T).trans ?_
  refine Eq.trans ?_ (chainValue_fibreUnit _ T).symm
  refine (congrArg (fun r ↦ compAt r (constAt φ L)) (chainValue_fibreUnit f T)).trans ?_
  exact ConcreteCategory.congr_hom ((postcompHom (point x) φ).naturality
    (Quiver.Hom.op (SimplexCategory.Hom.mk ⟨T.top, T.top_mono⟩ : L.unop ⟶ m.unop))) f.down

/-- Composition with the arrow is a weak equivalence on the fibres over a vertex when it is one
on the maps from its object. -/
theorem isWeakEquivalence_pushFibre [SSet.KanComplex (point x ⟶[SSet.{0}] point w)]
    [SSet.KanComplex (point x ⟶[SSet.{0}] point v)]
    (h : IsWeakEquivalence (SSet.uliftFunctor.{u, 0}.map (postcompHom (point x) φ))) :
    IsWeakEquivalence (pushFibre φ (x := x)) := by
  refine isWeakEquivalence_fibreUnit.comp_iff_right.1 ?_
  rw [fibreUnit_pushFibre]
  exact h.comp isWeakEquivalence_fibreUnit

variable (B : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).Subcomplex)

/-- Composition with the arrow on the simplices lying over a subcomplex. -/
noncomputable def pushOver : (B.preimage (SSet.overVertex.forget w) : SSet.{u}) ⟶
    (B.preimage (SSet.overVertex.forget v) : SSet.{u}) :=
  SSet.Subcomplex.lift ((B.preimage (SSet.overVertex.forget w)).ι ≫ push φ) (by
    rintro m - ⟨σ, rfl⟩
    show (SSet.overVertex.forget v).app m ((push φ).app m σ.1) ∈ B.obj m
    have e : (SSet.overVertex.forget v).app m ((push φ).app m σ.1) =
        (SSet.overVertex.forget w).app m σ.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (push_comp_forget φ) m) σ.1
    rw [e]
    exact σ.2)

/-- Composition with an arrow is over the subcomplex. -/
theorem pushOver_fromPreimage : pushOver φ B ≫ B.fromPreimage (SSet.overVertex.forget v) =
    B.fromPreimage (SSet.overVertex.forget w) :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
    fun σ : (B.preimage (SSet.overVertex.forget w) : SSet.{u}).obj m ↦ Subtype.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app (push_comp_forget φ) m) σ.1 :)

variable {B}

/-- The fibre of the simplices over a subcomplex in the fibre of the slice. -/
noncomputable def fibreOver (s : (Δ[0] : SSet.{u}) ⟶ (B : SSet.{u}))
    (v : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)) :
    (SSet.vertexFibre (B.fromPreimage (SSet.overVertex.forget v)) s : SSet.{u}) ⟶
      (fibre v (SSet.yonedaEquiv s).1 : SSet.{u}) where
  app m := ↾fun z ↦ ⟨z.1.1, (mem_fibre_iff _).2 (by
    obtain ⟨y, hy⟩ := z.2
    refine ⟨y, ?_⟩
    show (SSet.yonedaEquiv.symm (SSet.yonedaEquiv s).1).app m y = _
    rw [show SSet.yonedaEquiv.symm (SSet.yonedaEquiv s).1 = s ≫ B.ι from
      SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
        (SSet.yonedaEquiv_comp s B.ι).symm)]
    exact congrArg Subtype.val hy)⟩
  naturality _ _ _ := rfl

/-- The fibres of the simplices over a subcomplex are those of the slice. -/
theorem isIso_fibreOver (s : (Δ[0] : SSet.{u}) ⟶ (B : SSet.{u}))
    (v : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)) :
    IsIso (fibreOver s v) := by
  have h : ∀ m (σ : (fibre v (SSet.yonedaEquiv s).1 : SSet.{u}).obj m),
      ∃ y, (s.app m y).1 = (SSet.overVertex.forget v).app m σ.1 := fun m σ ↦ by
    obtain ⟨y, hy⟩ := (mem_fibre_iff _).1 σ.2
    refine ⟨y, Eq.trans ?_ hy⟩
    rw [show SSet.yonedaEquiv.symm (SSet.yonedaEquiv s).1 = s ≫ B.ι from
      SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
        (SSet.yonedaEquiv_comp s B.ι).symm)]
    rfl
  exact ⟨{ app := fun m ↦ ↾fun σ ↦
      ⟨⟨σ.1, by
        obtain ⟨y, hy⟩ := h m σ
        show (SSet.overVertex.forget v).app m σ.1 ∈ B.obj m
        exact hy ▸ (s.app m y).2⟩, by
        obtain ⟨y, hy⟩ := h m σ
        exact ⟨y, Subtype.ext hy⟩⟩
           naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩

variable [SSet.Quasicategory (SimplicialNerve (ForgetEnrichment SSet.{0} C))]
  [∀ A A' : C, SSet.KanComplex (A ⟶[SSet.{0}] A')]

/-- If composition with the arrow is a weak equivalence on the maps from the objects of the
vertices of a quasicategory of simplices, it is one on the base changes of the simplices over them
along the slices under these vertices. -/
theorem isWeakEquivalence_baseChange_pushOver
    (h : ∀ x ∈ B.obj (op ⦋0⦌),
      IsWeakEquivalence (SSet.uliftFunctor.{u, 0}.map (postcompHom (point x) φ)))
    (s : (Δ[0] : SSet.{u}) ⟶ (B : SSet.{u})) :
    IsWeakEquivalence (SSet.baseChange.map (SSet.coconeSpace_o.apex s)
      (π := pushOver φ B ≫ B.fromPreimage (SSet.overVertex.forget v))
      (π' := B.fromPreimage (SSet.overVertex.forget v)) (pushOver φ B) rfl) := by
  have hfib : ∀ y, SSet.IsRightFibration_o (B.fromPreimage (SSet.overVertex.forget y)) := fun y ↦
    (SSet.isRightFibration_overVertex_forget y).fromPreimage B
  let ω := SSet.coconeSpace_o.apex s
  have hs := SSet.coconeSpace_o.constantCocone_apex s
  let π := pushOver φ B ≫ B.fromPreimage (SSet.overVertex.forget v)
  have hπ : SSet.IsRightFibration_o π :=
    (congrArg SSet.IsRightFibration_o (pushOver_fromPreimage φ B)).mpr (hfib w)
  let g : (SSet.vertexFibre π s : SSet.{u}) ⟶
      (SSet.vertexFibre (B.fromPreimage (SSet.overVertex.forget v)) s : SSet.{u}) :=
    SSet.Subcomplex.lift ((SSet.vertexFibre π s).ι ≫ pushOver φ B)
      (by rintro m - ⟨z, rfl⟩; exact z.2)
  have hg : IsWeakEquivalence g := by
    have := isIso_fibreOver s v
    have := isIso_fibreOver s w
    let e : (SSet.vertexFibre π s : SSet.{u}) ⟶
        (SSet.vertexFibre (B.fromPreimage (SSet.overVertex.forget w)) s : SSet.{u}) :=
      SSet.Subcomplex.lift (SSet.vertexFibre π s).ι (by
        rintro m - ⟨z, rfl⟩
        obtain ⟨y, hy⟩ := z.2
        exact ⟨y, hy.trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (pushOver_fromPreimage φ B) m) z.1)⟩)
    have : IsIso e := ⟨SSet.Subcomplex.lift
      (SSet.vertexFibre (B.fromPreimage (SSet.overVertex.forget w)) s).ι (by
        rintro m - ⟨z, rfl⟩
        obtain ⟨y, hy⟩ := z.2
        exact ⟨y, hy.trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app (pushOver_fromPreimage φ B) m) z.1).symm⟩),
      rfl, rfl⟩
    have hsq : g ≫ fibreOver s v = e ≫ fibreOver s w ≫ pushFibre φ := rfl
    refine (IsWeakEquivalence.of_isIso (fibreOver s v)).comp_iff_left.1 ?_
    rw [hsq]
    exact (IsWeakEquivalence.of_isIso e).comp ((IsWeakEquivalence.of_isIso (fibreOver s w)).comp
      (isWeakEquivalence_pushFibre φ (h _ (SSet.yonedaEquiv s).2)))
  refine (SSet.coconeSpace_o.isWeakEquivalence_fibreInclusion s hπ).comp_iff_right.1 ?_
  have hsq : SSet.baseChange.fibreInclusion ω hs π ≫
      SSet.baseChange.map ω (π := π) (pushOver φ B) rfl =
      g ≫ SSet.baseChange.fibreInclusion ω hs (B.fromPreimage (SSet.overVertex.forget v)) := rfl
  rw [hsq]
  exact hg.comp (SSet.coconeSpace_o.isWeakEquivalence_fibreInclusion s (hfib v))

end Canon.coherentNerve

namespace Canon.coherentNerve

variable {C : Type} [EnrichedCategory SSet.{0} C]
  {v w : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}
  (φ : (point w ⟶[SSet.{0}] point v).obj (op ⦋0⦌))
  {B : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).Subcomplex}
  [SSet.Quasicategory (SimplicialNerve (ForgetEnrichment SSet.{0} C))]
  [SSet.Quasicategory (B : SSet.{0})] [∀ A A' : C, SSet.KanComplex (A ⟶[SSet.{0}] A')]

/-- **Finality of composition with an arrow.** If composition with the arrow is a weak
equivalence on the maps from the objects of the vertices of a small quasicategory of simplices,
then colimit cocones on the simplices over them are kept and reflected by it, in any universe. -/
theorem precomp_iff_pushOver
    (h : ∀ x ∈ B.obj (op ⦋0⦌), IsWeakEquivalence (postcompHom (point x) φ))
    {Y : SSet.{u}} [SSet.Quasicategory Y]
    {k : SSet.uliftFunctor.{u, 0}.obj (B.preimage (SSet.overVertex.forget v) : SSet.{0}) ⊗ Δ[1] ⟶ Y}
    {z : Y _⦋0⦌} (hk : SSet.ι₁ ≫ k = SSet.const z) :
    SSet.IsColimitCylinder (SSet.uliftFunctor.{u, 0}.map (pushOver φ B) ▷ Δ[1] ≫ k) z ↔
      SSet.IsColimitCylinder k z :=
  SSet.IsColimitCylinder.precomp_iff_over_ulift
    ((SSet.isRightFibration_overVertex_forget v).fromPreimage B) (pushOver φ B)
    (isWeakEquivalence_baseChange_pushOver φ fun x hx ↦ (h x hx).uliftFunctor_map) hk

end Canon.coherentNerve
