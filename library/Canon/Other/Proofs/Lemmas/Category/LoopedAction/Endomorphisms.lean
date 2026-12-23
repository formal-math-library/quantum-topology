import Canon.Other.Proofs.Category.HamiltonianReduction
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MomentMap
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.Reduced
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Endomorphisms of a reduced quotient

When the internal maps out of `O` preserve colimits, those into its reduced quotient are the
reduction of the internal endomorphisms of `O` along the moment map and the counit, so the
endomorphisms of the reduced quotient are the invariants of this reduction.

## Main results

* `Canon.LoopedAction.exists_linearEquiv_end_reflection`
-/

open CategoryTheory Limits MonoidalCategory ExactPairing

noncomputable section

namespace Canon

universe w v u uE

attribute [local instance] endofunctorMonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal RightActionEnd

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {E : Type uE} [Category.{v} E] [Abelian E] [HasColimitsOfSize.{v, v} E]
  {act : A ⥤ E ⥤ E} [act.Monoidal]

namespace RightActionEnd

omit [BraidedCategory A] [Abelian E] [HasColimitsOfSize.{v, v} E] in
/-- Acting on `G P` by a transpose is the projection formula followed by `G`. -/
@[reassoc]
theorem whiskerLeft_transpose_actOn {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G) {a : A} {P : E}
    (f : (act.obj a).obj O ⟶ P) :
    G.obj O ◁ transpose adj f ≫ actOn adj P = tau adj O a ≫ G.map f := by
  rw [actOn, tau_naturality_right_assoc, ← Functor.map_comp, transpose_ev]

end RightActionEnd

/-- A pair has a left dual. -/
@[instance_reducible]
def hasLeftDualPair (V : A) [HasRightDual V] : HasLeftDual ((Vᘁ : A) ⊗ V) where
  leftDual := (Vᘁ : A) ⊗ V
  exact := @ExactPairing.tensor A _ _ (Vᘁ : A) V V (Vᘁ : A)
    (BraidedCategory.exactPairing_swap V (Vᘁ : A)) inferInstance

variable [Abelian A] [HasColimitsOfSize.{v, v} A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [∀ X : A, (tensorLeft X).IsLeftAdjoint]

namespace LoopedAction

variable (L : LoopedAction act) (S : RightDualFamily A) {O : E} {G : E ⥤ A}
  (adj : act.flip.obj O ⊣ G) (F : CoendAlgebra A)

omit [Abelian A] [HasColimitsOfSize.{v, v} A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [∀ X : A, (tensorLeft X).IsLeftAdjoint] [Abelian E] [HasColimitsOfSize.{v, v} E] in
theorem whiskerLeft_ι_counit_unitor (V : A) [HasRightDual V] :
    G.obj O ◁ (F.ι V ≫ F.counitHom) ≫ (ρ_ (G.obj O)).hom =
      tau adj O ((Vᘁ : A) ⊗ V) ≫ G.map (pairEval act O V) := by
  rw [F.ι_counitHom, pairEval, Functor.map_comp, ← tau_naturality_right_assoc, tau_unit]

omit [Abelian A] [HasColimitsOfSize.{v, v} A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The moment map and the counit agree after projecting to the reduced quotient. -/
theorem momentHom_actOn_toReducedQuotient :
    G.obj O ◁ L.momentHom adj F ≫ actOn adj O ≫ G.map (L.toReducedQuotient S O) =
      G.obj O ◁ F.counitHom ≫ (ρ_ (G.obj O)).hom ≫ G.map (L.toReducedQuotient S O) :=
  F.isUniversal.whiskerLeft_hom_ext _ fun V _ => by
    rw [← whiskerLeft_comp_assoc, L.ι_momentHom, ← whiskerLeft_comp_assoc,
      whiskerLeft_transpose_actOn_assoc, reassoc_of% (whiskerLeft_ι_counit_unitor adj F V),
      ← Functor.map_comp, ← Functor.map_comp, L.contraction_toReducedQuotient]

omit [Abelian A] [HasColimitsOfSize.{v, v} A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
theorem momentHom_actOn_toReducedQuotient' :
    (G.obj O ◁ L.momentHom adj F ≫ actOn adj O) ▷ 𝟙_ A ≫
        (ρ_ (G.obj O)).hom ≫ G.map (L.toReducedQuotient S O) =
      ((α_ (G.obj O) F.pt (𝟙_ A)).hom ≫ G.obj O ◁ (F.counitHom ▷ 𝟙_ A ≫ (λ_ (𝟙_ A)).hom)) ≫
        (ρ_ (G.obj O)).hom ≫ G.map (L.toReducedQuotient S O) := by
  rw [rightUnitor_naturality_assoc, Category.assoc, L.momentHom_actOn_toReducedQuotient S adj F]
  simp [unitors_equal]

omit [BraidedCategory A] [Abelian A] [HasColimitsOfSize.{v, v} A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [∀ X : A, (tensorLeft X).IsLeftAdjoint] in
/-- The two maps out of `X ⊗ pt` identified in a reduction along the counit. -/
theorem whiskerLeft_comp_eq {X P Y : A} (m : X ⊗ P ⟶ X) (e : P ⟶ 𝟙_ A) (q : X ⊗ 𝟙_ A ⟶ Y)
    (h : m ▷ 𝟙_ A ≫ q = ((α_ X P (𝟙_ A)).hom ≫ X ◁ (e ▷ 𝟙_ A ≫ (λ_ (𝟙_ A)).hom)) ≫ q) :
    m ≫ (ρ_ X).inv ≫ q = X ◁ e ≫ q := by
  rw [← cancel_epi (ρ_ (X ⊗ P)).hom, ← rightUnitor_naturality_assoc, Iso.hom_inv_id_assoc, h]
  simp [unitors_equal]

/-- The projection to the reduction along the moment map and the counit. -/
def reductionπ : G.obj O ⊗ 𝟙_ A ⟶ (reductionBimodule (L.momentMap adj F) F.counit).X :=
  coequalizer.π _ _

omit [HasColimitsOfSize.{v, v} A] [∀ X : A, (tensorLeft X).IsLeftAdjoint] [Abelian E]
  [HasColimitsOfSize.{v, v} E] in
theorem reductionπ_condition :
    (G.obj O ◁ L.momentHom adj F ≫ actOn adj O) ≫ (ρ_ (G.obj O)).inv ≫ L.reductionπ adj F =
      G.obj O ◁ F.counitHom ≫ L.reductionπ adj F :=
  whiskerLeft_comp_eq _ _ _ (coequalizer.condition _ _)

/-- The left action of the internal endomorphisms of `O` on the reduction. -/
def reductionActLeft : G.obj O ⊗ (reductionBimodule (L.momentMap adj F) F.counit).X ⟶
    (reductionBimodule (L.momentMap adj F) F.counit).X :=
  (reductionBimodule (L.momentMap adj F) F.counit).actLeft

omit [HasColimitsOfSize.{v, v} A] [∀ X : A, (tensorLeft X).IsLeftAdjoint] [Abelian E]
  [HasColimitsOfSize.{v, v} E] in
theorem whiskerLeft_reductionπ_actLeft :
    G.obj O ◁ L.reductionπ adj F ≫ L.reductionActLeft adj F =
      (α_ (G.obj O) (G.obj O) (𝟙_ A)).inv ≫ actOn adj O ▷ 𝟙_ A ≫ L.reductionπ adj F :=
  Bimod.TensorBimod.whiskerLeft_π_actLeft (restrictRight (L.momentMap adj F))
    (restrictLeft F.counit)

instance : Epi (L.reductionπ adj F) :=
  ⟨fun _ _ e => coequalizer.hom_ext e⟩

/-- The projection of the reduction to the internal maps into the reduced quotient. -/
def reductionToInternal :
    (reductionBimodule (L.momentMap adj F) F.counit).X ⟶ G.obj (L.reducedQuotient S O) :=
  coequalizer.desc ((ρ_ (G.obj O)).hom ≫ G.map (L.toReducedQuotient S O))
    (L.momentHom_actOn_toReducedQuotient' S adj F)

omit [HasColimitsOfSize.{v, v} A] in
@[reassoc]
theorem π_reductionToInternal :
    L.reductionπ adj F ≫ L.reductionToInternal S adj F =
      (ρ_ (G.obj O)).hom ≫ G.map (L.toReducedQuotient S O) :=
  coequalizer.π_desc _ _

variable [PreservesColimitsOfSize.{v, v} G] [G.Additive]

omit [∀ X : A, (tensorLeft X).IsLeftAdjoint] in
/-- The internal maps into the reduced quotient map to the reduction. -/
theorem exists_internalToReduction :
    ∃ ψ : G.obj (L.reducedQuotient S O) ⟶ (reductionBimodule (L.momentMap adj F) F.counit).X,
      G.map (L.toReducedQuotient S O) ≫ ψ = (ρ_ (G.obj O)).inv ≫ L.reductionπ adj F := by
  have h : G.map (L.reducingMap S O) ≫ (ρ_ (G.obj O)).inv ≫ L.reductionπ adj F = 0 := by
    rw [← cancel_epi (sigmaComparison G _), comp_zero]
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [comp_zero, ι_comp_sigmaComparison_assoc, ← Functor.map_comp_assoc, reducingMap,
      Sigma.ι_desc, G.map_sub, Preadditive.sub_comp, sub_eq_zero]
    let _ := hasLeftDualPair (S.obj i)
    rw [← cancel_epi (tauIso adj O ((S.obj i)ᘁ ⊗ S.obj i)).hom]
    change tau adj O _ ≫ _ = tau adj O _ ≫ _
    rw [← whiskerLeft_transpose_actOn_assoc, ← L.ι_momentHom adj F (S.obj i),
      ← reassoc_of% (whiskerLeft_ι_counit_unitor adj F (S.obj i)),
      whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc]
    congr 1
    exact (Category.assoc _ _ _).symm.trans (L.reductionπ_condition adj F)
  have : PreservesColimitsOfSize.{0, 0} G := preservesSmallestColimits_of_preservesColimits G
  have : PreservesColimit (parallelPair (L.reducingMap S O) 0) G :=
    PreservesColimitsOfShape.preservesColimit
  exact ⟨(PreservesCokernel.iso G (L.reducingMap S O)).hom ≫ cokernel.desc _ _ h,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (PreservesCokernel.π_iso_hom G (L.reducingMap S O))).trans (cokernel.π_desc _ _ _))⟩

/-- The reduction is the object of internal maps into the reduced quotient. -/
def reductionIso :
    (reductionBimodule (L.momentMap adj F) F.counit).X ≅ G.obj (L.reducedQuotient S O) where
  hom := L.reductionToInternal S adj F
  inv := (L.exists_internalToReduction S adj F).choose
  hom_inv_id := by
    rw [← cancel_epi (L.reductionπ adj F), π_reductionToInternal_assoc,
      (L.exists_internalToReduction S adj F).choose_spec, Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := by
    have : Epi (G.map (L.toReducedQuotient S O)) :=
      have := preservesSmallestColimits_of_preservesColimits G
      inferInstance
    rw [← cancel_epi (G.map (L.toReducedQuotient S O)),
      reassoc_of% (L.exists_internalToReduction S adj F).choose_spec, π_reductionToInternal,
      Iso.inv_hom_id_assoc, Category.comp_id]

theorem reductionIso_hom : (L.reductionIso S adj F).hom = L.reductionToInternal S adj F :=
  rfl

/-- The left action on the reduction is that on internal maps. -/
theorem actLeft_reductionIso :
    L.reductionActLeft adj F ≫ (L.reductionIso S adj F).hom =
      G.obj O ◁ (L.reductionIso S adj F).hom ≫ actOn adj (L.reducedQuotient S O) := by
  have : Epi (G.obj O ◁ L.reductionπ adj F) :=
    inferInstanceAs (Epi ((tensorLeft (G.obj O)).map _))
  refine (cancel_epi (G.obj O ◁ L.reductionπ adj F)).1 ?_
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (L.whiskerLeft_reductionπ_actLeft adj F))).trans ?_
  rw [← whiskerLeft_comp_assoc, reductionIso_hom,
    π_reductionToInternal, whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc,
    π_reductionToInternal, rightUnitor_naturality_assoc, actOn_natural]
  simp

theorem actLeft_map (f : L.reducedQuotient S O ⟶ L.reducedQuotient S O) :
    L.reductionActLeft adj F ≫
        (L.reductionIso S adj F).hom ≫ G.map f ≫ (L.reductionIso S adj F).inv =
      G.obj O ◁ ((L.reductionIso S adj F).hom ≫ G.map f ≫ (L.reductionIso S adj F).inv) ≫
        L.reductionActLeft adj F := by
  rw [← cancel_mono (L.reductionIso S adj F).hom, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, L.actLeft_reductionIso S adj F,
    ← whiskerLeft_comp_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← Category.assoc, L.actLeft_reductionIso S adj F, Category.assoc, ← actOn_natural,
    ← whiskerLeft_comp_assoc]

/-- An endomorphism of the reduced quotient as one of the reduction. -/
def reductionEnd (f : L.reducedQuotient S O ⟶ L.reducedQuotient S O) :
    reductionBimodule (L.momentMap adj F) F.counit ⟶
      reductionBimodule (L.momentMap adj F) F.counit where
  hom := (L.reductionIso S adj F).hom ≫ G.map f ≫ (L.reductionIso S adj F).inv
  left_act_hom := L.actLeft_map S adj F f
  right_act_hom := by
    have h := (reductionBimodule (L.momentMap adj F) F.counit).actRight_one
    have h' : (reductionBimodule (L.momentMap adj F) F.counit).actRight =
        (ρ_ (reductionBimodule (L.momentMap adj F) F.counit).X).hom := by
      rw [← h]
      exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) (whiskerLeft_id _ _).symm)
    rw [h']
    exact (rightUnitor_naturality _).symm

/-- The identity of `O` followed by the projection to the reduced quotient. -/
def toInternal : 𝟙_ A ⟶ G.obj (L.reducedQuotient S O) :=
  one adj ≫ G.map (L.toReducedQuotient S O)

variable (k : Type w) [CommRing k] [Linear k E] [Linear k A] [G.Linear k]

/-- The endomorphisms of the reflection of `O` are the invariants of the reduction of its internal
endomorphisms along the moment map and the counit, and compose as these multiply. -/
theorem exists_linearEquiv_end_reflection [∀ a : A, PreservesColimitsOfSize.{v, v} (act.obj a)] :
    ∃ φ : End ((L.reflection S).obj O) ≃ₗ[k]
        (𝟙_ A ⟶ (reductionBimodule (L.momentMap adj F) F.counit).X),
      (∀ h, IsReductionProduct (L.momentMap adj F) F.counit (φ 1) h h) ∧
        ∀ f g, IsReductionProduct (L.momentMap adj F) F.counit (φ f) (φ g) (φ (f * g)) := by
  let i := L.reductionIso S adj F
  let R := L.reducedQuotient S O
  let u : 𝟙_ A ⟶ G.obj R := L.toInternal S adj
  let fwd : (R ⟶ R) →ₗ[k] (𝟙_ A ⟶ (reductionBimodule (L.momentMap adj F) F.counit).X) :=
    { toFun := fun f => u ≫ G.map f ≫ i.inv
      map_add' := fun f g => by simp
      map_smul' := fun r f => by simp }
  have hu (f : R ⟶ R) : u ≫ G.map f =
      transpose adj ((η act).app O ≫ L.toReducedQuotient S O ≫ f) :=
    RightActionEnd.hom_ext adj (by
      rw [transpose_ev, show u = one adj ≫ G.map (L.toReducedQuotient S O) from rfl,
        Category.assoc, ← G.map_comp, Functor.map_comp, NatTrans.comp_app, Category.assoc,
        map_ev, one, transpose_ev_assoc])
  have hone : reductionOne (L.momentMap adj F) F.counit ≫ i.hom = u := by
    change ((λ_ (𝟙_ A)).inv ≫ (one adj ⊗ₘ 𝟙 (𝟙_ A)) ≫ L.reductionπ adj F) ≫
      L.reductionToInternal S adj F = u
    simp [u, toInternal, π_reductionToInternal, tensorHom_id]
    rw [← unitors_equal, Iso.inv_hom_id_assoc]
  have hcomp (a b : R ⟶ R) :
      (u ≫ G.map b ≫ i.inv) ≫ i.hom ≫ G.map a ≫ i.inv = u ≫ G.map (b ≫ a) ≫ i.inv := by simp
  have hbij : Function.Bijective fwd := by
    refine ⟨fun f g h => ?_, fun t => ?_⟩
    · have h' : u ≫ G.map f = u ≫ G.map g := by
        rw [← cancel_mono i.inv, Category.assoc, Category.assoc]
        exact h
      rw [hu, hu] at h'
      exact (cancel_epi (L.toReducedQuotient S O)).1 ((cancel_epi ((η act).app O)).1
        ((adj.homEquiv _ _).injective h'))
    · refine ⟨(L.reducedQuotientEquiv S O (L.isReduced_reducedQuotient S O)).symm
        ((ε act).app O ≫ (act.map (t ≫ i.hom)).app O ≫ ev adj R), ?_⟩
      change u ≫ G.map _ ≫ i.inv = t
      rw [← Category.assoc, Iso.comp_inv_eq, hu]
      refine (congrArg (transpose adj) ?_).trans (transpose_eq adj _)
      refine (congrArg ((η act).app O ≫ ·)
        ((L.reducedQuotientEquiv S O _).apply_symm_apply _)).trans ?_
      rw [← Category.assoc, ← NatTrans.comp_app, Functor.Monoidal.η_ε, NatTrans.id_app]
      exact Category.id_comp _
  refine ⟨InducedCategory.homLinearEquiv.trans (LinearEquiv.ofBijective fwd hbij),
    fun h => ⟨𝟙 _, ?_, Category.comp_id h⟩, fun f g => ?_⟩
  · change reductionOne _ _ ≫ 𝟙 _ = u ≫ G.map (𝟙 R) ≫ i.inv
    rw [G.map_id, Category.id_comp, Category.comp_id]
    exact (Iso.eq_comp_inv i).2 hone
  · refine ⟨L.reductionEnd S adj F f.hom, ?_, ?_⟩
    · change reductionOne _ _ ≫ i.hom ≫ G.map f.hom ≫ i.inv = u ≫ G.map f.hom ≫ i.inv
      rw [← Category.assoc, hone]
    · change (u ≫ G.map g.hom ≫ i.inv) ≫ i.hom ≫ G.map f.hom ≫ i.inv =
        u ≫ G.map (g.hom ≫ f.hom) ≫ i.inv
      exact hcomp _ _

end LoopedAction

end Canon

end
