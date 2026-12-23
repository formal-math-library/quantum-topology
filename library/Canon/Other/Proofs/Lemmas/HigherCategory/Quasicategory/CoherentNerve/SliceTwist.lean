import Canon.Other.Proofs.Lemmas.HigherCategory.CoherentEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SlicePush
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceRetraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Twist

/-!
# Deforming composition with an endomorphism of the vertex of a slice

Let an endomorphism of the object of a vertex act on the maps to it from the objects in a class as
endomorphisms of their sources, natural in the maps over the vertex. Twisting the simplices of the
slice over the vertex at the switches deforms composition with the endomorphism at the last vertex
into the identity, along the endomorphisms of the sources.

## Main definitions

* `Canon.coherentNerve.SliceTwist`
* `Canon.coherentNerve.SliceTwist.twisted`

## Main results

* `Canon.coherentNerve.SliceTwist.twisted_of_eq_zero`
* `Canon.coherentNerve.SliceTwist.forget_twisted_degenerate`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon.coherentNerve

variable {C : Type} [EnrichedCategory SSet.{0} C] {m m' : SimplexCategoryᵒᵖ}
  {u v w : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}

/-- A simplex is the result of composing another one twice at the last vertex if it has the same
maps away from the last vertex and composite maps into it. -/
theorem push_push_eq {φ : (point w ⟶[SSet.{0}] point v).obj (op ⦋0⦌)}
    {ψ : (point v ⟶[SSet.{0}] point u).obj (op ⦋0⦌)} (x : (SSet.overVertex w).obj m)
    (y : (SSet.overVertex u).obj m)
    (hobj : ∀ a, a.as.down ≠ Fin.last _ → objAt y.1 a = objAt x.1 a)
    (hmap : ∀ a b, a.as.down ≠ Fin.last _ → b.as.down ≠ Fin.last _ → ∀ L
      (p : (nerve (a ⟶ b)).obj L), (y.1.map a b).app L p ≍ (x.1.map a b).app L p)
    (hlast : ∀ a b, a.as.down ≠ Fin.last _ → b.as.down = Fin.last _ → ∀ L
      (p : (nerve (a ⟶ b)).obj L) (f : (objAt x.1 a ⟶[SSet.{0}] point w).obj L),
        f ≍ (x.1.map a b).app L p →
          (y.1.map a b).app L p ≍ compAt f (constAt (compAt φ ψ) L)) :
    (push ψ).app m ((push φ).app m x) = y := by
  let x₁ := (push φ).app m x
  have h₀ : ∀ a, a.as.down ≠ Fin.last _ → objAt x₁.1 a = objAt x.1 a := fun a ha ↦
    congrArg Out.obj (dif_neg ha : outArrow φ x a = _)
  have hobj' : ∀ a, objAt ((push ψ).app m x₁).1 a = objAt y.1 a := fun a ↦ by
    by_cases ha : a.as.down = Fin.last _
    · exact (point_eq _ a ha).symm.trans (point_eq y a ha)
    · exact ((congrArg Out.obj (dif_neg ha : outArrow ψ x₁ a = _)).trans (h₀ a ha)).trans
        (hobj a ha).symm
  refine Subtype.ext (simplex_hext hobj' fun a b L p ↦ ?_)
  by_cases ha : a.as.down = Fin.last _
  · obtain rfl := eq_last_of_path p ha
    rw [map_self_eq_eId, map_self_eq_eId]
    exact congr_arg_heq (fun B ↦ (eId SSet.{0} B).app L PUnit.unit) (hobj' a)
  by_cases hb : b.as.down = Fin.last _
  · have key : ∀ {A B : C} (e : B = point w) (g : (A ⟶[SSet.{0}] B).obj L),
        ∃ f : (A ⟶[SSet.{0}] point w).obj L, f ≍ g := by
      rintro A _ rfl g
      exact ⟨g, HEq.rfl⟩
    obtain ⟨f, hf⟩ := key (point_eq x b hb).symm ((x.1.map a b).app L p)
    let g : (objAt x.1 a ⟶[SSet.{0}] point v).obj L := compAt f (constAt φ L)
    have hg : (x₁.1.map a b).app L p ≍ g := pushed_map_heq_comp ha hb p hf
    have cast' : ∀ {A A' : C} (e : A = A') (g : (A' ⟶[SSet.{0}] point v).obj L),
        ∃ g' : (A ⟶[SSet.{0}] point v).obj L, g' ≍ g ∧
          compAt g' (constAt ψ L) ≍ compAt g (constAt ψ L) := by
      rintro A _ rfl g
      exact ⟨g, HEq.rfl, HEq.rfl⟩
    obtain ⟨g', hg', hg''⟩ := cast' (h₀ a ha) g
    refine (pushed_map_heq_comp ha hb p (f := g') (hg'.trans hg.symm)).trans (hg''.trans ?_)
    refine HEq.trans (heq_of_eq ?_) (hlast a b ha hb L p f hf).symm
    refine (compAt_assoc _ _ _).trans (congrArg (compAt f) ?_)
    exact (map_compAt _ φ ψ).symm
  · exact ((pushed_map_heq ha hb p).trans (pushed_map_heq ha hb p)).trans (hmap a b ha hb L p).symm

variable {D : Type} [Category.{0} D] (P : CoherentProjection C D) (Q : C → Prop)

/-- An endomorphism of the object of a vertex, acting on the maps to it from the objects in a
class as endomorphisms of their sources, natural in the maps over the vertex. -/
structure SliceTwist (χ : (point v ⟶[SSet.{0}] point v).obj (op ⦋0⦌)) where
  /-- The endomorphism at an arrow to the vertex. -/
  endo : ∀ {B : C}, (P.obj B ⟶ P.obj (point v)) → (B ⟶[SSet.{0}] B).obj (op ⦋0⦌)
  comp_endo : ∀ {A B : C}, Q A → Q B → ∀ {L : SimplexCategoryᵒᵖ} (f : (A ⟶[SSet.{0}] B).obj L)
    (g : P.obj B ⟶ P.obj (point v)),
      compAt (constAt (endo (P.map f ≫ g)) L) f = compAt f (constAt (endo g) L)
  endo_comp : ∀ {B : C}, Q B → ∀ {L : SimplexCategoryᵒᵖ}
    (f : (B ⟶[SSet.{0}] point v).obj L),
      compAt (constAt (endo (P.map f)) L) f = compAt f (constAt χ L)

namespace SliceTwist

variable {P Q} {χ : (point v ⟶[SSet.{0}] point v).obj (op ⦋0⦌)} (R : SliceTwist P Q χ)
  (x : (SSet.overVertex v).obj m)

/-- The endomorphisms of the objects of a simplex of the slice. -/
noncomputable def endoAt (z : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))) :
    (objAt x.1 z ⟶[SSet.{0}] objAt x.1 z).obj (op ⦋0⦌) :=
  R.endo (arrowToPoint P x z)

variable (hx : ∀ z : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))),
  z.as.down ≠ Fin.last _ → Q (objAt x.1 z)) (θ : m.unop ⟶ ⦋1⦌)

include hx in
theorem isTwist : IsTwist x.1 (R.endoAt x) fun z ↦ Moved θ z.as.down where
  mono p h := h.mono (CoherentInclusion.down_le p)
  comm {a b} L p ha hb := by
    have e : R.endoAt x a = R.endo (P.map ((x.1.map a b).app L p) ≫ arrowToPoint P x b) :=
      congrArg R.endo (map_comp_arrowToPoint P x p).symm
    rw [e]
    exact R.comp_endo (hx a fun h ↦ ha fun h' ↦ absurd h h') (hx b fun h ↦ hb fun h' ↦ absurd h h')
      _ _

/-- Twisting keeps the vertex of the slice. -/
theorem twist_last :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
      (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)).op
      (twist x.1 _ _ (R.isTwist x hx θ)) = v := by
  rw [map_twist]
  exact (twist_of_forall _ fun _ h ↦ absurd rfl h).trans x.2

/-- A simplex of the slice with the maps entering the switched vertices twisted. -/
noncomputable def twisted : (SSet.overVertex v).obj m :=
  ⟨twist x.1 _ _ (R.isTwist x hx θ), R.twist_last x hx θ⟩

/-- When all vertices are switched the simplex is unchanged. -/
theorem twisted_of_eq_one (hθ : ∀ i, θ.toOrderHom i = 1) : R.twisted x hx θ = x :=
  Subtype.ext (twist_of_forall (R.isTwist x hx θ) fun _ _ ↦ hθ _)

/-- When no vertex is switched the twist is composition with the endomorphism of the vertex. -/
theorem twisted_of_eq_zero (hθ : ∀ i, θ.toOrderHom i = 0)
    {φ : (point v ⟶[SSet.{0}] point w).obj (op ⦋0⦌)}
    {ψ : (point w ⟶[SSet.{0}] point v).obj (op ⦋0⦌)} (hχ : compAt φ ψ = χ) :
    R.twisted x hx θ = (push ψ).app m ((push φ).app m x) := by
  have hne : ∀ a : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))),
      a.as.down ≠ Fin.last _ → ¬Moved θ a.as.down := fun a ha h ↦
    absurd ((hθ _).symm.trans (h ha)) (by decide)
  refine (push_push_eq (φ := φ) (ψ := ψ) x (R.twisted x hx θ) (fun _ _ ↦ rfl)
    (fun a b ha hb L p ↦ ?_) fun a b ha hb L p f hf ↦ ?_).symm
  · exact heq_of_eq (twistMap_of_not (σ := x.1) (e := R.endoAt x)
      (S := fun z ↦ Moved θ z.as.down) p fun h ↦ hne b hb h.2)
  · refine (heq_of_eq (twistMap_of_enters (σ := x.1) (e := R.endoAt x)
      (S := fun z ↦ Moved θ z.as.down) p (hne a ha) fun h ↦ absurd hb h)).trans ?_
    have key : ∀ {B : C} (e : point v = B) (g : (objAt x.1 a ⟶[SSet.{0}] B).obj L), f ≍ g →
        ∀ E : P.obj (objAt x.1 a) ⟶ P.obj (point v),
          P.map g ≫ eqToHom (congrArg P.obj e.symm) = E →
            compAt (constAt (R.endo E) L) g ≍ compAt f (constAt χ L) := by
      rintro _ rfl g hg E rfl
      obtain rfl := eq_of_heq hg
      rw [eqToHom_refl, Category.comp_id]
      exact heq_of_eq (R.endo_comp (hx a ha) f)
    refine (key (point_eq x b hb) _ hf _ ?_).trans (by rw [hχ])
    exact (congrArg (_ ≫ ·) (arrowToPoint_of_eq_last P x hb).symm).trans
      (map_comp_arrowToPoint P x p)

/-- Restriction commutes with twisting. -/
theorem map_twisted (g : m ⟶ m')
    (hx' : ∀ z : SimplicialThickening (ULift.{0} (Fin (m'.unop.len + 1 + 1))),
      z.as.down ≠ Fin.last _ → Q (objAt ((SSet.overVertex v).map g x).1 z)) :
    R.twisted ((SSet.overVertex v).map g x) hx' (g.unop ≫ θ) =
      (SSet.overVertex v).map g (R.twisted x hx θ) := by
  refine Subtype.ext (Eq.trans ?_
    (map_twist (SSet.overVertex.extendLast g.unop).op (R.isTwist x hx θ)).symm)
  exact twist_congr (σ' := (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
      (SSet.overVertex.extendLast g.unop).op x.1) rfl
    (fun z ↦ heq_of_eq (congrArg R.endo (arrowToPoint_map P g x z)))
    (fun z ↦ (moved_comp_iff g.unop θ z.as.down :))
    (R.isTwist ((SSet.overVertex v).map g x) hx' (g.unop ≫ θ)) _

/-- The edge along which a degenerate edge is twisted at its second vertex is that of the
endomorphism at the object. -/
theorem forget_twisted_degenerate (y : (SSet.overVertex v).obj (op ⦋0⦌))
    (g : (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋1⦌)
    (hx : ∀ z : SimplicialThickening (ULift.{0} (Fin (1 + 1 + 1))),
      z.as.down ≠ Fin.last _ → Q (objAt ((SSet.overVertex v).map g y).1 z)) :
    (SSet.overVertex.forget v).app (op ⦋1⦌)
        (R.twisted ((SSet.overVertex v).map g y) hx (𝟙 ⦋1⦌)) =
      coherentEdge (R.endo (arrowToPoint P y ⟨⟨Fin.castSucc 0⟩⟩)) := by
  obtain rfl : g = (SimplexCategory.σ (0 : Fin 1)).op :=
    Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))
  let x := (SSet.overVertex v).map (SimplexCategory.σ (0 : Fin 1)).op y
  refine edge_ext rfl rfl (HEq.trans ?_ (heq_of_eq (edgeMap_coherentEdge _).symm))
  let z₀ : SimplicialThickening (ULift.{0} (Fin (1 + 1 + 1))) := ⟨⟨Fin.castSucc 0⟩⟩
  let z₁ : SimplicialThickening (ULift.{0} (Fin (1 + 1 + 1))) := ⟨⟨Fin.castSucc 1⟩⟩
  let F := SimplicialThickening.functor (SSet.overVertex.initialFace ⦋1⦌).toOrderHom.uliftMap
  let c : (nerve (z₀ ⟶ z₁)).obj (op ⦋0⦌) := (F.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _
    (ComposableArrows.mk₀ (CoherentProjection.twoPointPath _ _ (Fin.zero_le _)))
  have h₀ : ¬Moved (𝟙 ⦋1⦌) z₀.as.down := fun h ↦
    absurd (h (Fin.castSucc_lt_last (0 : Fin 2)).ne) (show ¬(0 : Fin 2) = 1 by decide)
  have h₁ : Moved (𝟙 ⦋1⦌) z₁.as.down := fun _ ↦ rfl
  refine (heq_of_eq (twistMap_of_enters (σ := x.1) (e := R.endoAt x)
    (S := fun z ↦ Moved (𝟙 ⦋1⦌) z.as.down) c h₀ h₁)).trans ?_
  have key : ∀ {a b : SimplicialThickening (ULift.{0} (Fin (0 + 1 + 1)))} (_ : a = b)
      (q : (nerve (a ⟶ b)).obj (op ⦋0⦌))
      (h : (objAt y.1 a ⟶[SSet.{0}] objAt y.1 a).obj (op ⦋0⦌)),
      compAt (constAt h (op ⦋0⦌)) ((y.1.map a b).app _ q) ≍ h := by
    rintro a _ rfl q h
    rw [map_self_eq_eId y.1 a _ q]
    refine heq_of_eq ((coherentTriangle.comp_eId_apply _).trans ?_)
    show (objAt y.1 a ⟶[SSet.{0}] objAt y.1 a).map _ h = h
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
    exact (objAt y.1 a ⟶[SSet.{0}] objAt y.1 a).map_id_apply _ _
  refine (key (a := (SimplicialThickening.functor (SSet.overVertex.extendLast
    (SimplexCategory.σ (0 : Fin 1))).toOrderHom.uliftMap).obj z₀) rfl _ _).trans ?_
  exact heq_of_eq (congrArg R.endo (arrowToPoint_map P (SimplexCategory.σ (0 : Fin 1)).op y z₀))

end SliceTwist

end Canon.coherentNerve
