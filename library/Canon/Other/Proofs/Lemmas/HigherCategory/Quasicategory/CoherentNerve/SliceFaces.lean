import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceTriangle

/-!
# Faces of the triangle of a family of parts

The long face of the triangle of a family of parts is the tautological cocone of the slice, the
last face is the cylinder on the parts, and over a single index the first face is the tautological
cocone of the slice over the part, to which the simplices landing in the part map.

## Main definitions

* `Canon.coherentNerve.partVertex`
* `Canon.coherentNerve.toPart`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.coherentNerve

variable {C : Type u} [EnrichedCategory SSet.{0} C] {m m' : SimplexCategoryᵒᵖ}
  {v : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}

/-- Factoring through identities changes nothing. -/
theorem lift_refl {σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m}
    {D : ∀ x, Sub (objAt σ x)} (hD : ∀ x, D x = Sub.refl _) (h : Lifts σ D) :
    coherentNerve.lift σ D h = σ := by
  obtain rfl : D = fun x ↦ Sub.refl _ := funext hD
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ (Category.comp_id _).trans ?_
  refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    (Sub.refl (objAt σ y)).injective _ L ((h.map_comp_hom p).trans ?_))
  exact ((congrArg (fun f ↦ compAt f ((σ.map x y).app L p)) (constAt_eId _ L)).trans
    (coherentTriangle.eId_comp_apply _)).trans
      ((congrArg (compAt _) (constAt_eId _ L)).trans (coherentTriangle.comp_eId_apply _)).symm

/-- The source of an arrow to the vertex, as a vertex. -/
noncomputable def partVertex (D : Sub (point v)) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌) :=
  coherentNerve.lift (constSimplex (v := v) (op ⦋0⦌)) (fun _ ↦ D) fun a b L p ↦
    exists_lift_self (σ := constSimplex (v := v) (op ⦋0⦌))
      (congrArg SimplicialThickening.mk
        (Subsingleton.elim (α := ULift (Fin 1)) a.as b.as)) rfl rfl D D
      ⟨(eId SSet.{0} D.obj).app (op ⦋0⦌) PUnit.unit, coherentTriangle.eId_comp_apply _⟩ L p

theorem constSimplex_zero : constSimplex (v := v) (op ⦋0⦌) = v := by
  show (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map _ v = v
  rw [Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (SimplexCategory.const _ _ 0) (𝟙 _), op_id]
  exact (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map_id_apply _ _

/-- The arrow at the last vertex, identities at the others. -/
noncomputable def lastCorner (D : Sub (point v)) (x : (SSet.overVertex v).obj m)
    (a : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))) : Sub (objAt x.1 a) :=
  if h : a.as.down = Fin.last _ then D.ofEq (point_eq x a h) else Sub.refl _

theorem lifts_lastCorner {D : Sub (point v)} {x : (SSet.overVertex v).obj m}
    (hx : x ∈ (landing D).obj m) : Lifts x.1 (lastCorner D x) := by
  intro a b L p
  by_cases hb : b.as.down = Fin.last _
  · rw [show lastCorner D x b = D.ofEq (point_eq x b hb) from dif_pos hb]
    by_cases ha : a.as.down = Fin.last _
    · rw [show lastCorner D x a = D.ofEq (point_eq x a ha) from dif_pos ha]
      exact exists_lift_self (σ := x.1) (congrArg (fun i ↦ (⟨⟨i⟩⟩ : SimplicialThickening _))
        (ha.trans hb.symm)) _ _ _ _
          ⟨(eId SSet.{0} D.obj).app (op ⦋0⦌) PUnit.unit, coherentTriangle.eId_comp_apply _⟩ L p
    · rw [show lastCorner D x a = Sub.refl _ from dif_neg ha]
      obtain ⟨ψ, hψ⟩ := hx a b _ hb ha L p
      exact ⟨ψ, hψ.trans ((congrArg (fun f ↦ compAt f _) (constAt_eId _ L)).trans
        (coherentTriangle.eId_comp_apply _)).symm⟩
  · rw [show lastCorner D x b = Sub.refl _ from dif_neg hb]
    refine ⟨compAt (constAt (lastCorner D x a).hom L) ((x.1.map a b).app L p), ?_⟩
    exact (congrArg (compAt _) (constAt_eId _ L)).trans (coherentTriangle.comp_eId_apply _)

/-- The simplices landing in a part map to the slice over it. -/
noncomputable def toPart (D : Sub (point v)) :
    (landing D : SSet.{u}) ⟶ SSet.overVertex (partVertex D) where
  app m := ↾fun x ↦ ⟨coherentNerve.lift x.1.1 (lastCorner D x.1) (lifts_lastCorner x.2), by
    rw [map_lift]
    refine lift_congr (x.1.2.trans constSimplex_zero.symm) (fun a ↦ ?_) _ _
    let a' := (SimplicialThickening.functor (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌
      (Fin.last _)).toOrderHom.uliftMap).obj a
    have h : a'.as.down = Fin.last (m.unop.len + 1) := rfl
    show lastCorner D x.1 a' ≍ D
    exact (heq_of_eq (dif_pos h : lastCorner D x.1 a' = _)).trans (Sub.ofEq_heq _ _)⟩
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (by
    let x' := (landing D : SSet.{u}).map g x
    show coherentNerve.lift x'.1.1 (lastCorner D x'.1) (lifts_lastCorner x'.2) =
      (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
        (SSet.overVertex.extendLast g.unop).op
        (coherentNerve.lift x.1.1 (lastCorner D x.1) (lifts_lastCorner x.2))
    rw [map_lift]
    refine lift_congr rfl (fun a ↦ ?_) _ _
    let a' := (SimplicialThickening.functor
      (SSet.overVertex.extendLast g.unop).toOrderHom.uliftMap).obj a
    show lastCorner D x'.1 a ≍ lastCorner D x.1 a'
    by_cases h : a.as.down = Fin.last _
    · have h' : a'.as.down = Fin.last _ :=
        (congrArg (SSet.overVertex.extendLast g.unop).toOrderHom h).trans
          (SSet.overVertex.extendLast_last g.unop)
      exact (heq_of_eq (dif_pos h : lastCorner D x'.1 a = _)).trans ((Sub.ofEq_heq _ _).trans
        ((heq_of_eq (dif_pos h' : lastCorner D x.1 a' = _)).trans (Sub.ofEq_heq _ _)).symm)
    · have h' : a'.as.down ≠ Fin.last _ := extendLast_ne_last g.unop h
      exact (heq_of_eq (dif_neg h : lastCorner D x'.1 a = _)).trans
        (heq_of_eq (dif_neg h' : lastCorner D x.1 a' = _)).symm)

/-- The map to the slice over a part is over the projections. -/
theorem toPart_comp_forget (D : Sub (point v)) :
    toPart D ≫ SSet.overVertex.forget _ = (landing D).ι ≫ SSet.overVertex.forget v := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  show (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
    (SSet.overVertex.initialFace m.unop).op
    (coherentNerve.lift x.1.1 (lastCorner D x.1) (lifts_lastCorner x.2)) = _
  rw [map_lift]
  exact lift_refl (fun a ↦ dif_neg (Fin.castSucc_lt_last a.as.down).ne) _

variable {T K : SSet.{u}} {part : T _⦋0⦌ → Sub (point v)} {j : K ⟶ SSet.overVertex v}

/-- The long face of the triangle is the tautological cocone of the slice. -/
theorem δ_one_triangle (hp : IsPartFamily part) :
    (SSet.mappingSimplex (landingFamily part j) : SSet.{u}) ◁ SSet.stdSimplex.δ 1 ≫
        triangle hp =
      ((SSet.mappingSimplex (landingFamily part j)).ι ≫ snd _ _ ≫ j) ▷ Δ[1] ≫
        (SSet.overVertex.toConst v).h := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_
  let τ₁ := SSet.stdSimplex.objEquiv q.2
  show fill (j.app m q.1.1.2) (partsAt part q.1.1.1) (τ₁ ≫ SimplexCategory.δ 1)
      (hp.isMonotone _) (fun i ↦ q.1.2 i) =
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
      (SSet.overVertex.collapseMap m.unop τ₁).op (j.app m q.1.1.2).1
  refine Eq.trans (lift_refl (fun a ↦ corner_of_ne _ _ _ a ?_) _) ?_
  · show (SimplexCategory.δ (1 : Fin 3)).toOrderHom (τ₁.toOrderHom a.as.down) ≠ 1
    exact Fin.succAbove_ne _ _
  · exact congrArg (fun t ↦ (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
      (SSet.overVertex.collapseMap m.unop t).op (j.app m q.1.1.2).1)
      ((Category.assoc _ _ _).trans ((congrArg (τ₁ ≫ ·)
        SimplexCategory.δ_comp_σ_self).trans (Category.comp_id _)))

/-- The last face of the triangle is the cylinder on the parts. -/
theorem δ_zero_triangle (hp : IsPartFamily part) :
    (SSet.mappingSimplex (landingFamily part j) : SSet.{u}) ◁ SSet.stdSimplex.δ 0 ≫
        triangle hp =
      ((SSet.mappingSimplex (landingFamily part j)).ι ≫ fst _ _) ▷ Δ[1] ≫ partCylinder hp := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_
  let τ₁ := SSet.stdSimplex.objEquiv q.2
  let x := j.app m q.1.1.2
  show fill x (partsAt part q.1.1.1) (τ₁ ≫ SimplexCategory.δ 0)
      (hp.isMonotone _) (fun i ↦ q.1.2 i) =
    coherentNerve.lift (constSimplex (v := v) m) (endCorner (partsAt part q.1.1.1) τ₁)
      (lifts_endCorner (hp.isMonotone _) _)
  have e : base x (τ₁ ≫ SimplexCategory.δ 0) = constSimplex (v := v) m := by
    refine Eq.trans ?_ (congrArg
      ((SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
        (SimplexCategory.const m.unop ⦋0⦌ 0).op) x.2)
    rw [← Functor.map_comp_apply]
    refine congrArg (fun k ↦ (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map k x.1)
      (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))))
    exact collapseMap_eq_last (τ := τ₁ ≫ SimplexCategory.δ 0)
      (Fin.succAbove_ne (0 : Fin 3) (τ₁.toOrderHom i))
  refine lift_congr e (fun a ↦ ?_) _ _
  by_cases h : τ₁.toOrderHom a.as.down = 0
  · refine (corner_heq_of_eq x _ _ a ?_).trans
      (heq_of_eq (if_pos h : endCorner _ τ₁ a = _)).symm
    show (SimplexCategory.δ (0 : Fin 3)).toOrderHom (τ₁.toOrderHom a.as.down) = 1
    rw [h]
    rfl
  · refine (heq_of_eq (corner_of_ne x _ _ a fun h' ↦ h ?_)).trans
      ((Sub.refl_heq (congrArg (fun s ↦ objAt s a) e)).trans
        (heq_of_eq (if_neg h : endCorner _ τ₁ a = _)).symm)
    exact Fin.succAbove_right_injective (p := (0 : Fin 3))
      (h'.trans (by rfl : (1 : Fin 3) = (0 : Fin 3).succAbove 0))

/-- At one index the first face is the cocone of the slice over the part. -/
theorem fibre_δ_two_triangle (hp : IsPartFamily part) (t : T _⦋0⦌)
    (k : (landingFamily part j t : SSet.{u}) ⟶ (landing (part t) : SSet.{u}))
    (hk : k ≫ (landing (part t)).ι = (landingFamily part j t).ι ≫ j) :
    SSet.mappingSimplex.fibre (landingFamily part j) t ▷ Δ[1] ≫
        _ ◁ SSet.stdSimplex.δ 2 ≫ triangle hp =
      (k ≫ toPart (part t)) ▷ Δ[1] ≫ (SSet.overVertex.toConst _).h := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_
  let τ₁ := SSet.stdSimplex.objEquiv q.2
  have hx : (k.app m q.1).1 = j.app m q.1.1 :=
    congr_arg (fun f ↦ f.app m q.1) hk
  let y := (k.app m q.1)
  show fill (j.app m q.1.1) (partsAt part (T.map (SimplexCategory.const m.unop ⦋0⦌ 0).op t))
      (τ₁ ≫ SimplexCategory.δ 2) (hp.isMonotone _)
      (fun i ↦ ((SSet.mappingSimplex.fibre (landingFamily part j) t).app m q.1).2 i) =
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
      (SSet.overVertex.collapseMap m.unop τ₁).op
      (coherentNerve.lift y.1.1 (lastCorner (part t) y.1) (lifts_lastCorner y.2))
  rw [map_lift]
  have e : (τ₁ ≫ SimplexCategory.δ 2) ≫ endsMap = τ₁ :=
    (Category.assoc _ _ _).trans ((congrArg (τ₁ ≫ ·)
      SimplexCategory.δ_comp_σ_succ).trans (Category.comp_id _))
  have e' : base (j.app m q.1.1) (τ₁ ≫ SimplexCategory.δ 2) =
      (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
        (SSet.overVertex.collapseMap m.unop τ₁).op y.1.1 := by
    show (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map _ _ = _
    rw [e, ← hx]
  refine lift_congr e' (fun a ↦ ?_) _ _
  let a' := (SimplicialThickening.functor
    (SSet.overVertex.collapseMap m.unop τ₁).toOrderHom.uliftMap).obj a
  show corner _ _ _ a ≍ lastCorner (part t) y.1 a'
  by_cases h : τ₁.toOrderHom a.as.down = 0
  · have h' : a'.as.down ≠ Fin.last _ := by
      show (if τ₁.toOrderHom a.as.down = 0 then a.as.down.castSucc else Fin.last _) ≠ _
      rw [if_pos h]
      exact (Fin.castSucc_lt_last _).ne
    refine (heq_of_eq (corner_of_ne _ _ _ a ?_)).trans
      ((Sub.refl_heq (congrArg (fun s ↦ objAt s a) e')).trans
        (heq_of_eq (dif_neg h' : lastCorner _ y.1 a' = _)).symm)
    show (SimplexCategory.δ (2 : Fin 3)).toOrderHom (τ₁.toOrderHom a.as.down) ≠ 1
    rw [h]
    decide
  · have h' : a'.as.down = Fin.last _ := if_neg h
    refine (corner_heq_of_eq _ _ _ a ?_).trans (HEq.trans ?_
      ((heq_of_eq (dif_pos h' : lastCorner _ y.1 a' = _)).trans (Sub.ofEq_heq _ _)).symm)
    · show (SimplexCategory.δ (2 : Fin 3)).toOrderHom (τ₁.toOrderHom a.as.down) = 1
      rw [Fin.eq_one_of_ne_zero _ h]
      rfl
    · refine heq_of_eq (congrArg part ?_)
      rw [← Functor.map_comp_apply, ← op_comp,
        Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), op_id, T.map_id_apply]

end Canon.coherentNerve
