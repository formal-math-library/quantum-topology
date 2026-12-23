/-
Endomorphism objects in sets.
-/
import Canon.Lemmas.ChainFactorization.SmashInert
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.InertModules
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PointedModules
import Canon.Models.FurtherTheory.SetCentres.FinalSections
import Canon.Models.FurtherNotions.SetEndomorphisms.Homotopies

/-!
# Endomorphism objects in sets

## Main results

* `FurtherNotions.SetEndomorphisms.isHomTerminal_selfActions`: an action on an algebra in sets is final
  when each action of an element on the algebra is that of exactly one of its elements.
-/

open CategoryTheory CategoryTheory.Prod SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat ChainFactorization FieldTheoryResults.DefectTriple FurtherTheory.SetCentres

noncomputable section

namespace FurtherNotions.SetEndomorphisms

variable {K : Type 1} [Category.{0} K] {σ : K ⥤ FinPtd.{1}} {k₀ : K}

variable {O : SSet.{1}} {p : O ⟶ NFin.{1}} {A : O ⟶ nerve TypeProd} {X : O _⦋0⦌}
  (a : nerve K ≅ altSlice (SSet.const X : (Δ[0] : SSet.{1}) ⟶ O))
  (z : (selfActions p TypeProd.proj A X : SSet.{1}) _⦋0⦌)

/-- Small families and objects of `K` as objects with at most one point of each colour and arrows
out of `X`. -/
def domainIso : nerve SmallFamily.{1} ⊗ nerve K ≅
    (pointedModules.{1} : SSet.{1}) ⊗ altSlice (SSet.const X : (Δ[0] : SSet.{1}) ⟶ O) :=
  pointedIsoSmall.symm ⊗ᵢ a

/-- An action as a map on small families and the objects of `K`. -/
def reading : nerve SmallFamily.{1} ⊗ nerve K ⟶ nerve TypeProd :=
  (domainIso a).hom ≫ (homVertexEquiv _ (nerve TypeProd)).symm z.1

/-- The module colour, as an object with at most one point of each colour. -/
theorem smallToPointed_module :
    smallToPointed.{1}.app (op ⦋0⦌) (nerveEquiv.symm smallModule) = pointedModules.module :=
  Subtype.ext (Subtype.ext (ComposableArrows.ext₀ rfl))

/-- The module colour under the isomorphism. -/
theorem atModule_domainIso : atModule K ≫ (domainIso a).hom =
    a.hom ≫ lift (SSet.const pointedModules.module) (𝟙 _) := by
  refine (lift_map _ _ _ _).trans (Eq.trans ?_ (comp_lift _ _ _).symm)
  rw [Category.id_comp, Category.comp_id]
  exact congrArg (fun f => lift f a.hom) ((const_comp _ _).trans
    ((congrArg SSet.const smallToPointed_module).trans (comp_const _ _).symm))

/-- The module colour under the inverse isomorphism. -/
theorem module_domainIso_inv : lift (SSet.const pointedModules.module) (𝟙 _) ≫ (domainIso a).inv =
    a.inv ≫ atModule K := by
  rw [Iso.comp_inv_eq, Category.assoc, atModule_domainIso, a.inv_hom_id_assoc]

/-- At the module colour an action is the algebra. -/
theorem atModule_reading : atModule K ≫ reading a z = a.hom ≫ altSlice.forget _ ≫ A := by
  have h : lift (SSet.const pointedModules.module) (𝟙 _) ≫
      (homVertexEquiv _ (nerve TypeProd)).symm z.1 = altSlice.forget _ ≫ A := by
    rw [← homVertexEquiv_symm_pre_app, (vertex_mem_fibre_iff _ _ _).1 z.2.2,
      Equiv.symm_apply_apply]
  rw [reading, ← Category.assoc, atModule_domainIso, Category.assoc, h]

/-- An action lies over the smash product. -/
theorem reading_comp_proj (hσ : a.hom ≫ altSlice.forget _ ≫ p = nerveMap σ) :
    reading a z ≫ TypeProd.proj = smashProj smallEnvelope (nerveMap σ) := by
  have h : (homVertexEquiv _ (nerve TypeProd)).symm z.1 ≫ TypeProd.proj =
      smashProj (pointedModules.ι ≫ moduleOperad.proj) (altSlice.forget _ ≫ p) := by
    rw [← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 z.2.1.1,
      Equiv.symm_apply_apply]
  rw [reading, Category.assoc, h, ← hσ]
  rfl

/-- An action has coCartesian values at pairs of inert edges and at the algebra colours. -/
theorem isPointedAction_reading : IsPointedAction TypeProd.proj
    {l | IsInertEdgeOver p ((altSlice.forget _).app _ (a.hom.app _ l))} Set.univ (reading a z) := by
  obtain ⟨h, h'⟩ := (vertex_mem_fullSubcomplex_iff _).1 z.2.1.2
  refine ⟨fun e l hl he => ?_, fun x hx l _ => ?_⟩
  · exact (h (smallToPointed.app _ e) _ ((isInertEdgeOver_moduleOperad_iff _).2 he) hl).2
  · exact h' (smallToPointed.app _ (nerveEquiv.symm x)) (Set.eq_empty_of_forall_notMem hx) _

omit z in
/-- A map on small families and the objects of `K` with the values of the algebra at the module
colour and coCartesian values where these are needed is an action. -/
theorem exists_reading_eq {G : nerve SmallFamily.{1} ⊗ nerve K ⟶ nerve TypeProd}
    (hσ : a.hom ≫ altSlice.forget _ ≫ p = nerveMap σ)
    (hG : G ≫ TypeProd.proj = smashProj smallEnvelope (nerveMap σ))
    (cG : IsPointedAction TypeProd.proj
      {l | IsInertEdgeOver p ((altSlice.forget _).app _ (a.hom.app _ l))} Set.univ G)
    (mG : atModule K ≫ G = a.hom ≫ altSlice.forget _ ≫ A) :
    ∃ z : (selfActions p TypeProd.proj A X : SSet.{1}) _⦋0⦌, reading a z = G := by
  let F := (domainIso a).inv ≫ G
  have hF : F ≫ TypeProd.proj =
      smashProj (pointedModules.ι ≫ moduleOperad.proj) (altSlice.forget _ ≫ p) := by
    rw [Category.assoc, hG, ← hσ]
    exact (Iso.inv_comp_eq _).2 rfl
  refine ⟨⟨homVertexEquiv _ (nerve TypeProd) F, ⟨(vertex_mem_fibre_iff _ _ _).2 ?_,
    (vertex_mem_fullSubcomplex_iff _).2 ?_⟩, (vertex_mem_fibre_iff _ _ _).2 ?_⟩, ?_⟩
  · apply (homVertexEquiv _ NFin.{1}).symm.injective
    rw [homVertexEquiv_symm_map_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hF]
  · have key : (∀ e l, IsInertEdgeOver moduleOperad.proj e.1 →
        IsInertEdgeOver p ((altSlice.forget _).app _ l) →
          IsInertEdgeOver TypeProd.proj (F.app (op ⦋1⦌) (e, l))) ∧
        ∀ w : (pointedModules.{1} : SSet.{1}) _⦋0⦌, (nerveEquiv w.1.1).points.2 = ∅ → ∀ l,
          IsCoCartesianEdge TypeProd.proj (F.app (op ⦋1⦌)
            ((pointedModules : SSet.{1}).σ 0 w, l)) := by
      have hl (l) : a.hom.app (op ⦋1⦌) (a.inv.app (op ⦋1⦌) l) = l :=
        congrArg (fun f => f.app (op ⦋1⦌) l) a.inv_hom_id
      refine ⟨fun e l he hl' => ⟨?_, ?_⟩, fun w hw l => ?_⟩
      · exact (congrArg (fun f => NFin.IsInertEdge (f.app (op ⦋1⦌) (e, l))) hF).mpr
          (isInertEdge_smashProj _ _ he.1 hl'.1)
      · exact cG.1 (pointedToSmall.app _ e) (a.inv.app (op ⦋1⦌) l) ((congrArg (fun l =>
          IsInertEdgeOver p ((altSlice.forget _).app (op ⦋1⦌) l)) (hl l)).mpr hl')
            ((isInertEdgeOver_moduleOperad_iff e.1).1 he)
      · exact (congrArg (fun v => IsCoCartesianEdge TypeProd.proj (G.app (op ⦋1⦌)
          ((nerve SmallFamily.{1}).σ 0 v, a.inv.app (op ⦋1⦌) l)))
            (nerveEquiv.symm_apply_apply _)).mp (cG.2 (nerveEquiv (pointedToSmall.app _ w))
              (fun i hi => (hw ▸ hi : i ∈ (∅ : Set _))) _ trivial)
    rwa [← Equiv.symm_apply_apply (homVertexEquiv _ (nerve TypeProd)) F] at key
  · apply (homVertexEquiv _ (nerve TypeProd)).symm.injective
    rw [homVertexEquiv_symm_pre_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      ← Category.assoc, module_domainIso_inv, Category.assoc, mG, a.inv_hom_id_assoc]
  · exact (congrArg ((domainIso a).hom ≫ ·) (Equiv.symm_apply_apply _ F)).trans
      (Iso.hom_inv_id_assoc _ _)

variable (ha : a.hom.app (op ⦋0⦌) (nerveEquiv.symm k₀) = identityArrow X)

include ha in
/-- The value at the module colour and the identity of `X` is that of the algebra at `X`. -/
theorem reading_module : nerveEquiv ((reading a z).app (op ⦋0⦌)
    (nerveEquiv.symm smallModule, nerveEquiv.symm k₀)) = nerveEquiv (A.app _ X) := by
  have h := congrArg (fun f : nerve K ⟶ nerve TypeProd => f.app (op ⦋0⦌) (nerveEquiv.symm k₀))
    (atModule_reading a z)
  refine congrArg nerveEquiv (h.trans ?_)
  refine congrArg (fun x => A.app (op ⦋0⦌) ((altSlice.forget _).app (op ⦋0⦌) x)) ha |>.trans ?_
  exact congrArg (A.app (op ⦋0⦌)) (SSet.yonedaEquiv_const X)

include ha in
/-- The part of an action at the identity of `X`. -/
theorem identity_app (s : SmallFamily.{1}) : (lift (𝟙 _) (SSet.const (identityArrow X)) ≫
    (homVertexEquiv _ (nerve TypeProd)).symm z.1).app (op ⦋0⦌)
      (smallToPointed.app (op ⦋0⦌) (nerveEquiv.symm s)) =
        (reading a z).app (op ⦋0⦌) (nerveEquiv.symm s, nerveEquiv.symm k₀) :=
  congrArg (fun l => ((homVertexEquiv _ (nerve TypeProd)).symm z.1).app (op ⦋0⦌)
    (smallToPointed.app (op ⦋0⦌) (nerveEquiv.symm s), l))
      ((SSet.const_app_vertex (Z := pointedModules.{1}) (identityArrow X)
        (smallToPointed.app (op ⦋0⦌) (nerveEquiv.symm s))).trans ha.symm)

/-- An element of an action *acts by* the map `α` of the algebra at `X`. -/
abbrev ActsBy (u : (totals (reading a z)).obj (SmallFamily.algebra, k₀))
    (α : total.obj (nerveEquiv (A.app _ X)) → total.obj (nerveEquiv (A.app _ X))) : Prop :=
  ActsThrough (reading_module a z ha) u α

/-- The algebra has elements at the module colour. -/
theorem nonempty_reading (hA : ∀ x i, Nonempty ((nerveEquiv (A.app (op ⦋0⦌) x)).mem i)) (k : K) :
    Nonempty ((totals (reading a z)).obj (smallModule, k)) := by
  have h := congrArg (fun f : nerve K ⟶ nerve TypeProd => f.app (op ⦋0⦌) (nerveEquiv.symm k))
    (atModule_reading a z)
  refine (congrArg (fun x => Nonempty (total.obj (nerveEquiv x))) h).mpr ?_
  exact ⟨fun i => (hA _ i).some⟩

variable {a z}

/-- An action is final when exactly one homotopy of actions goes to it from each action. -/
theorem isHomTerminal_of_existsUnique {V : SSet.{1}} [V.IsStrictSegal] {q : V ⟶ NFin.{1}}
    {A : O ⟶ V} (z : (selfActions p q A X : SSet.{1}) _⦋0⦌)
    (h : ∀ z' : (selfActions p q A X : SSet.{1}) _⦋0⦌,
      ∃! H : ((pointedModules.{1} : SSet.{1}) ⊗
          altSlice (SSet.const X : (Δ[0] : SSet.{1}) ⟶ O)) ⊗ Δ[1] ⟶ V,
        (ι₀ ≫ H = (homVertexEquiv _ V).symm z'.1 ∧ ι₁ ≫ H = (homVertexEquiv _ V).symm z.1) ∧
          H ≫ q = fst _ _ ≫ smashProj (pointedModules.ι ≫ moduleOperad.proj)
            (altSlice.forget _ ≫ p) ∧
          lift (SSet.const pointedModules.module) (𝟙 _) ▷ Δ[1] ≫ H =
            fst _ _ ≫ altSlice.forget _ ≫ A) :
    IsHomTerminal (selfActions p q A X : SSet.{1}) z :=
  isHomTerminal_relativeSections (q := q) (m := lift (SSet.const pointedModules.module) (𝟙 _))
    (v := smashProj (pointedModules.ι ≫ moduleOperad.proj) (altSlice.forget _ ≫ p))
    (P := fun F => (∀ e l, IsInertEdgeOver moduleOperad.proj e.1 →
        IsInertEdgeOver p ((altSlice.forget _).app _ l) → IsInertEdgeOver q (F.app _ (e, l))) ∧
      ∀ w : (pointedModules.{1} : SSet.{1}) _⦋0⦌, (nerveEquiv w.1.1).points.2 = ∅ → ∀ l,
        IsCoCartesianEdge q (F.app _ ((pointedModules : SSet.{1}).σ 0 w, l)))
    (B := altSlice.forget _ ≫ A) z h

/-- **An action on an algebra in sets is final when each action of an element on the algebra is that
of exactly one of its elements.** -/
theorem isHomTerminal_selfActions (hσ : a.hom ≫ altSlice.forget _ ≫ p = nerveMap σ)
    (hK : IsPointed σ {l | IsInertEdgeOver p ((altSlice.forget _).app _ (a.hom.app _ l))} k₀)
    (hk₀ : Limits.IsInitial k₀) (hA : ∀ x i, Nonempty ((nerveEquiv (A.app (op ⦋0⦌) x)).mem i))
    (h : ∀ (z' : (selfActions p TypeProd.proj A X : SSet.{1}) _⦋0⦌) (w) (α),
      ActsBy a z' ha w α → ∃! u, ActsBy a z ha u α) :
    IsHomTerminal (selfActions p TypeProd.proj A X : SSet.{1}) z := by
  have hs (z : (selfActions p TypeProd.proj A X : SSet.{1}) _⦋0⦌) :
      IsSplit (totals (reading a z)) :=
    (isAction_totals hK (reading_comp_proj a z hσ) (isPointedAction_reading a z) hk₀).toIsSplit
  refine isHomTerminal_of_existsUnique z fun z' => ?_
  have hm : atModule K ≫ reading a z' = atModule K ≫ reading a z :=
    (atModule_reading a z').trans (atModule_reading a z).symm
  obtain ⟨H, ⟨⟨h₀, h₁⟩, hH, hH'⟩, hu⟩ := existsUnique_cylinder hK hk₀ (reading_comp_proj a z' hσ)
    (reading_comp_proj a z hσ) (isPointedAction_reading a z') (isPointedAction_reading a z) hm
    (nonempty_reading a z' hA) fun w => by
      obtain ⟨α, hα⟩ := exists_actsThrough (reading_module a z' ha) (hs z') w
      exact (existsUnique_congr (actsAs_iff (reading_module a z' ha) (reading_module a z ha)
        (hs z') hm hα)).2 (h z' w α hα)
  let r := domainIso a
  have hr (z : (selfActions p TypeProd.proj A X : SSet.{1}) _⦋0⦌) :
      r.inv ≫ reading a z = (homVertexEquiv _ (nerve TypeProd)).symm z.1 :=
    (Iso.inv_comp_eq r).2 rfl
  have hp (z : (selfActions p TypeProd.proj A X : SSet.{1}) _⦋0⦌) :
      (homVertexEquiv _ (nerve TypeProd)).symm z.1 ≫ TypeProd.proj =
        smashProj (pointedModules.ι ≫ moduleOperad.proj) (altSlice.forget _ ≫ p) := by
    rw [← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 z.2.1.1,
      Equiv.symm_apply_apply]
  refine ⟨r.inv ▷ Δ[1] ≫ H, ⟨⟨?_, ?_⟩, ?_, ?_⟩, fun H' hH' => ?_⟩
  · rw [ι₀_comp_assoc, h₀, hr]
  · rw [ι₁_comp_assoc, h₁, hr]
  · rw [Category.assoc, hH, whiskerRight_fst_assoc, ← Category.assoc r.inv, hr, hp]
  · rw [← comp_whiskerRight_assoc, module_domainIso_inv, comp_whiskerRight_assoc, hH',
      whiskerRight_fst_assoc,
      atModule_reading, a.inv_hom_id_assoc]
  · obtain ⟨⟨e₀, e₁⟩, eq, em⟩ := hH'
    have : r.hom ▷ Δ[1] ≫ H' = H := by
      refine hu _ ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [ι₀_comp_assoc, e₀]
        rfl
      · rw [ι₁_comp_assoc, e₁]
        rfl
      · rw [Category.assoc, eq, whiskerRight_fst_assoc, reading, Category.assoc, hp]
      · rw [← comp_whiskerRight_assoc, atModule_domainIso, comp_whiskerRight_assoc, em,
          whiskerRight_fst_assoc,
          atModule_reading]
    rw [← this, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

end FurtherNotions.SetEndomorphisms

end
