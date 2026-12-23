import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceTwist
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreflectionColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.SliceArrow

/-!
# Composition with a split arrow on slices

Let an arrow between the objects of two vertices of a coherent nerve have a section, and let the
resulting idempotent act on the maps from the objects in a class as natural endomorphisms of their
sources. Then composition with the section keeps the colimit cocone of a section on the slice,
pushed along an arrow after which the section inverts these endomorphisms.

## Main definitions

* `Canon.RelativeExtension.twistHomotopy`

## Main results

* `Canon.RelativeExtension.isColimitCylinder_slicePush_of_twist`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.RelativeExtension

open coherentNerve

variable {C : Type} [EnrichedCategory SSet.{0} C] {I : Type} [SmallCategory I]
  {P : CoherentProjection C I} {F : I ⥤ SSet.{u}} {Q : C → Prop}
  {v w : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)} {m : SimplexCategoryᵒᵖ}

/-- A simplex of a slice in the nerve of the universe of a diagram, in the small nerve. -/
abbrev downSlice
    (x : (slice (X := SSet.uliftFunctor.{u, 0}.obj (SimplicialNerve (ForgetEnrichment SSet.{0} C)))
      (objProp Q) ⟨v⟩ : SSet.{u}).obj m) : (SSet.overVertex v).obj m :=
  ⟨x.1.1.down, congrArg ULift.down x.1.2⟩

theorem downSlice_obj
    (x : (slice (X := SSet.uliftFunctor.{u, 0}.obj (SimplicialNerve (ForgetEnrichment SSet.{0} C)))
      (objProp Q) ⟨v⟩ : SSet.{u}).obj m)
    (z : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))))
    (hz : z.as.down ≠ Fin.last _) : Q (objAt (downSlice x).1 z) := by
  obtain ⟨⟨z⟩⟩ := z
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hz
  exact x.2 i

variable {φ : (point v ⟶[SSet.{0}] point w).obj (op ⦋0⦌)}
  {ψ : (point w ⟶[SSet.{0}] point v).obj (op ⦋0⦌)}

theorem objAt_forget_twisted {χ : (point v ⟶[SSet.{0}] point v).obj (op ⦋0⦌)}
    (R : SliceTwist P Q χ) (x : (SSet.overVertex v).obj m)
    (hx : ∀ z : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))),
      z.as.down ≠ Fin.last _ → Q (objAt x.1 z)) (θ : m.unop ⟶ ⦋1⦌) (i : Fin (m.unop.len + 1)) :
    objAt ((SSet.overVertex.forget v).app m (R.twisted x hx θ)) ⟨⟨i⟩⟩ =
      objAt ((SSet.overVertex.forget v).app m x) ⟨⟨i⟩⟩ :=
  rfl

/-- A simplex of the slice in the universe of a diagram, twisted at the switches. -/
noncomputable def twistSlice {χ : (point v ⟶[SSet.{0}] point v).obj (op ⦋0⦌)}
    (R : SliceTwist P Q χ)
    (x : (slice (X := SSet.uliftFunctor.{u, 0}.obj (SimplicialNerve (ForgetEnrichment SSet.{0} C)))
      (objProp Q) ⟨v⟩ : SSet.{u}).obj m) (θ : m.unop ⟶ ⦋1⦌) :
    (slice (X := SSet.uliftFunctor.{u, 0}.obj (SimplicialNerve (ForgetEnrichment SSet.{0} C)))
      (objProp Q) ⟨v⟩ : SSet.{u}).obj m :=
  ⟨⟨⟨(R.twisted (downSlice x) (downSlice_obj x) θ).1⟩,
    congrArg ULift.up (R.twist_last (downSlice x) (downSlice_obj x) θ)⟩, fun i ↦
      (congrArg Q (objAt_forget_twisted R (downSlice x) (downSlice_obj x) θ i)).mpr (x.2 i)⟩

theorem twistSlice_map {χ : (point v ⟶[SSet.{0}] point v).obj (op ⦋0⦌)}
    (R : SliceTwist P Q χ) {m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (x : (slice (X := SSet.uliftFunctor.{u, 0}.obj (SimplicialNerve (ForgetEnrichment SSet.{0} C)))
      (objProp Q) ⟨v⟩ : SSet.{u}).obj m) (θ : m.unop ⟶ ⦋1⦌) :
    twistSlice R ((slice (objProp Q) ⟨v⟩ : SSet.{u}).map g x) (g.unop ≫ θ) =
      (slice (objProp Q) ⟨v⟩ : SSet.{u}).map g (twistSlice R x θ) :=
  Subtype.ext (Subtype.ext (congrArg ULift.up (congrArg Subtype.val
    (R.map_twisted (downSlice x) (downSlice_obj x) θ g
      (downSlice_obj (m := m') ((slice (objProp Q) ⟨v⟩ : SSet.{u}).map g x))))))

/-- The twist deforms composition with the idempotent into the identity of the slice. -/
noncomputable def twistHomotopy (R : SliceTwist P Q (compAt φ ψ)) :
    SSet.Homotopy (slicePush.{u} Q φ ≫ slicePush.{u} Q ψ) (𝟙 _) :=
  SSet.Homotopy.ofCylinder
    { app := fun _ ↦ ↾fun p ↦ twistSlice R p.1 (SSet.stdSimplex.objEquiv p.2)
      naturality := fun _ _ g ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        twistSlice_map R g p.1 (SSet.stdSimplex.objEquiv p.2) }
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Subtype.ext
      (congrArg ULift.up (congrArg Subtype.val (R.twisted_of_eq_zero (downSlice x) (downSlice_obj x)
        _ (fun _ ↦ rfl) (φ := φ) (ψ := ψ) rfl)))))
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Subtype.ext
      (congrArg ULift.up (congrArg Subtype.val
        (R.twisted_of_eq_one (downSlice x) (downSlice_obj x) _ fun _ ↦ rfl)))))

/-- The edge of the deformation at a vertex is that of the endomorphism. -/
theorem forget_twistHomotopy_track (R : SliceTwist P Q (compAt φ ψ))
    (x : (slice (X := SSet.uliftFunctor.{u, 0}.obj (SimplicialNerve (ForgetEnrichment SSet.{0} C)))
      (objProp Q) ⟨v⟩ : SSet.{u}).obj (op ⦋0⦌)) :
    (SSet.overVertex.forget v).app (op ⦋1⦌) (downSlice ((twistHomotopy R).track x).edge) =
      coherentEdge (R.endo (arrowToPoint P (downSlice x) ⟨⟨Fin.castSucc 0⟩⟩)) := by
  have hθ : SSet.stdSimplex.objEquiv (SSet.stdSimplex.objMk₁.{u} (n := 1) 1) = 𝟙 ⦋1⦌ := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
    fin_cases i <;> rfl
  have key : ∀ (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌), θ = 𝟙 _ →
      ∀ (y : (SSet.overVertex v).obj (op ⦋1⦌)) (hy : ∀ z, z.as.down ≠ Fin.last _ → Q (objAt y.1 z))
        (g : (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋1⦌),
        y = (SSet.overVertex v).map g (downSlice x) →
        (SSet.overVertex.forget v).app (op ⦋1⦌) (R.twisted y hy θ) =
          coherentEdge (R.endo (arrowToPoint P (downSlice x) ⟨⟨Fin.castSucc 0⟩⟩)) := by
    rintro _ rfl _ hy g rfl
    exact R.forget_twisted_degenerate (downSlice x) g hy
  refine (congrArg ((SSet.overVertex.forget v).app (op ⦋1⦌)) (Subtype.ext ?_)).trans
    (key _ hθ (downSlice (SSet.Edge.id x).edge) (downSlice_obj _)
      (SimplexCategory.σ (0 : Fin 1)).op (by rw [SSet.Edge.id_edge]; rfl))
  rfl

open SSet in
/-- Composition with the section of an arrow keeps the colimit cocone of a section of a slice,
pushed along an arrow after which the section sends the endomorphisms of the twist to
equivalences. -/
theorem isColimitCylinder_slicePush_of_twist (R : SliceTwist P Q (compAt φ ψ))
    (hψ : compAt ψ φ = (eId SSet.{0} (point w)).app (op ⦋0⦌) PUnit.unit)
    (Φ : PartialSection (upMap.{u} P.toNerve) F fun {_} _ ↦ True) {c : I}
    [Quasicategory (F.obj c)] (g : vertexObj (upMap.{u} P.toNerve) ⟨v⟩ ⟶ c)
    (hv : IsColimitCylinder (sliceCocone (upMap.{u} P.toNerve) (P := objProp Q) Φ ⟨v⟩ g)
      (vertexValue (upMap.{u} P.toNerve) Φ ⟨v⟩ g))
    (hR : ∀ (B : C), Q B → ∀ u : P.obj B ⟶ P.obj (point v),
      IsEquivalenceEdge_o (Edge.mk' ((F.map (u ≫ g)).app (op ⦋1⦌)
        (Φ.toNerveSection.app (m := op ⦋1⦌) (coherentEdge (R.endo u)))))) :
    IsColimitCylinder
      (slicePush.{u} Q ψ ▷ Δ[1] ≫ sliceCocone (upMap.{u} P.toNerve) (P := objProp Q) Φ ⟨v⟩ g)
      (vertexValue (upMap.{u} P.toNerve) Φ ⟨v⟩ g) := by
  refine hv.precomp_coreflection (r := slicePush.{u} Q φ) ?_ (twistHomotopy R) fun x ↦ ?_
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun y ↦ Subtype.ext (Subtype.ext
      (congrArg ULift.up (congrArg Subtype.val (push_push_eq (φ := ψ) (ψ := φ) (downSlice y)
        (downSlice y) (fun _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ HEq.rfl) fun a b _ _ L p f hf ↦ ?_))))
    refine hf.symm.trans (heq_of_eq ?_)
    rw [hψ, constAt_eId]
    exact (coherentTriangle.comp_eId_apply _).symm
  let E := ((twistHomotopy R).track x).edge
  let z₀ : SimplicialThickening (ULift.{0} (Fin (0 + 1 + 1))) := ⟨⟨Fin.castSucc 0⟩⟩
  let z₁ : SimplicialThickening (ULift.{0} (Fin (1 + 1 + 1))) := ⟨⟨Fin.castSucc 1⟩⟩
  let α : P.obj (objAt (downSlice x).1 z₀) ⟶ P.obj (point v) := arrowToPoint P (downSlice x) z₀
  let y := (over (upMap.{u} P.toNerve) c : SSet.{u}).map (overVertex.initialFace ⦋1⦌).op
    (extendOver (upMap.{u} P.toNerve) g E)
  have hval : (ι₀ ≫ sliceCocone (upMap.{u} P.toNerve) (P := objProp Q) Φ ⟨v⟩ g).app (op ⦋1⦌) E =
      Φ.val c y trivial := by
    refine Φ.val_congr ?_ _ trivial
    refine congrArg (fun θ ↦ (over (upMap.{u} P.toNerve) c : SSet.{u}).map θ _)
      (congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))))
    show (if (0 : Fin 2) = 0 then i.castSucc else Fin.last _) = i.castSucc
    exact if_pos rfl
  have hy : (under y).down = coherentEdge (R.endo α) := forget_twistHomotopy_track R x
  have hα : lastHom y ≍ α ≫ g := by
    have h₁ : arrowToPoint P (downSlice E) z₁ ≍ α := by
      have h := arrowToPoint_map P (SimplexCategory.δ (0 : Fin 2)).op (downSlice E) z₀
      refine (heq_of_eq h.symm).trans ?_
      exact congr_arg_heq (fun s ↦ arrowToPoint P (downSlice s) z₀)
        ((twistHomotopy R).track x).tgt_eq
    have h₂ : lastHom y =
        eqToHom (Functor.congr_obj (baseChain_map (upMap.{u} P.toNerve)
          (overVertex.initialFace ⦋1⦌).op E.1.1) (Fin.last 1)) ≫
        P.ofPath E.1.1.down (CoherentProjection.twoPointPath z₁ (coneVertex (op ⦋1⦌))
          (Fin.le_last _)) ≫ eqToHom (last_obj (upMap.{u} P.toNerve) E) ≫ g :=
      (lastHom_map _ _).trans ((congrArg (restrictHom _ _ _ ≫ ·) (lastHom_mk _ _)).trans
        (Category.assoc _ _ _))
    refine (heq_of_eq h₂).trans ((eqToHom_comp_heq _ _).trans ?_)
    have key : ∀ {a a' : I} (_ : a = a') (k : a ⟶ P.obj (point v))
        (k' : a' ⟶ P.obj (point v)), k ≍ k' → (k ≫ g) ≍ (k' ≫ g) := by
      rintro a _ rfl k k' h
      cases h
      rfl
    refine (heq_of_eq (Category.assoc _ _ _).symm).trans (key ?_ _ _ h₁)
    exact congrArg (fun s ↦ P.obj (objAt (downSlice s).1 z₀))
      ((twistHomotopy R).track x).tgt_eq
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
    (hR _ (downSlice_obj x z₀ (Fin.castSucc_lt_last _).ne) α)
  refine Eq.trans ?_ ((hval.trans (Φ.val_eq_toNerveSection y)).symm)
  have key : ∀ {σ τ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋1⦌)}, σ = τ →
      ∀ (a : (NerveSection.chain P.toNerve σ).right ⟶ c)
        (b : (NerveSection.chain P.toNerve τ).right ⟶ c), a ≍ b →
        (F.map b).app (op ⦋1⦌) (Φ.toNerveSection.app (m := op ⦋1⦌) τ) =
          (F.map a).app (op ⦋1⦌) (Φ.toNerveSection.app (m := op ⦋1⦌) σ) := by
    rintro σ _ rfl a b h
    cases h
    rfl
  exact key hy _ _ hα

end Canon.RelativeExtension
