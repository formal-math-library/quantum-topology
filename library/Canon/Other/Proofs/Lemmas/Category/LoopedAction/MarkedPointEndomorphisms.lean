import Canon.Other.Proofs.Category.HamiltonianReduction
import Canon.Other.Proofs.Lemmas.Category.Coend.Whiskering
import Canon.Other.Proofs.Lemmas.Category.InternalEnd.Algebra
import Canon.Other.Proofs.Lemmas.Category.InternalEnd.Lineator
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointPairs
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Endomorphisms of an object inserted at a marked point

For `N` in a braided module category whose internal morphisms preserve colimits, those into the
inserted `N` are the reduction of `G O` and the internal endomorphisms of `N` along the two moment
maps, so the endomorphisms of the inserted `N` are the invariants of that reduction, as algebras.

See more: Ben-Zvi, Brochier, Jordan, *Quantum character varieties and braided module categories*,
Section 5.

## Main results

* `Canon.exists_linearEquiv_end_loopTensor`
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

noncomputable section

namespace Canon

universe w v u u' uE vE

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalLeftAction A M] [BraidedModuleCategory A M]
  {E : Type uE} [Category.{vE} E]

attribute [local instance] endofunctorMonoidalCategory

open RightActionEnd (algebra actOn transpose)

variable {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)
  (L : LoopedAction act) (c : CoendCowedge A) (hc : c.IsUniversal)
  (μ₀ : c.pt ⟶ G.obj O)
  (hμ : ∀ (V : A) [HasRightDual V], c.ι V ≫ μ₀ = transpose adj (L.contraction O V))
  (hA : RightDualFamily.{v} A) [HasColimitsOfSize.{v, v} M]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]
  {N : M} {U : M ⥤ A} (adjN : actionRight A N ⊣ U)
  (ρ₀ : c.pt ⟶ U.obj N)
  (hρ : ∀ (V : A) [HasRightDual V],
    (c.ι V ≫ ρ₀) ⊵ₗ N ≫ InternalEnd.ev adjN N = loopContraction N V)

/-- The projection of the free module on `N` to the inserted object, in `M`. -/
abbrev insertionπ (N : M) : G.obj O ⊙ₗ N ⟶
    (loopModuleQuotient (B := algebra adj) c μ₀ hA.obj (pureModule adj M O N)).A :=
  (loopModuleπ (B := algebra adj) c μ₀ hA.obj (pureModule adj M O N)).f

/-- The projection from `G O ⊗ U N` to the internal maps into the inserted object. -/
def insertionHom : G.obj O ⊗ U.obj N ⟶
    U.obj (loopModuleQuotient (B := algebra adj) c μ₀ hA.obj (pureModule adj M O N)).A :=
  InternalEnd.tau adjN (G.obj O) N ≫ U.map (insertionπ adj c μ₀ hA N)

omit [BraidedCategory A] [BraidedModuleCategory A M] [HasColimitsOfSize.{v, v} M]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)] in
/-- Multiplying by a pair, in internal morphisms. -/
theorem tau_pairMul (V : A) [HasRightDual V] :
    (G.obj O ◁ (c.ι V ≫ μ₀) ≫ actOn adj O) ▷ U.obj N ≫ InternalEnd.tau adjN (G.obj O) N =
      InternalEnd.tau adjN (G.obj O ⊗ ((Vᘁ : A) ⊗ V)) N ≫
        U.map (pairMul adj c μ₀ V N) :=
  InternalEnd.tau_naturality_left adjN _ N

include hρ in
omit [HasColimitsOfSize.{v, v} M]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)] in
/-- A looping pair, in internal morphisms. -/
theorem tau_pairLoop (B V : A) [HasRightDual V] :
    (α_ B ((Vᘁ : A) ⊗ V) (U.obj N)).hom ≫
        B ◁ ((c.ι V ≫ ρ₀) ▷ U.obj N ≫ InternalEnd.act adjN N) ≫ InternalEnd.tau adjN B N =
      InternalEnd.tau adjN (B ⊗ ((Vᘁ : A) ⊗ V)) N ≫ U.map (pairLoop B V N) := by
  have h : InternalEnd.tau adjN ((Vᘁ : A) ⊗ V) N ≫ U.map (loopContraction N V) =
      (c.ι V ≫ ρ₀) ▷ U.obj N ≫ InternalEnd.act adjN N := by
    refine InternalEnd.ext adjN ?_
    simp only [comp_actionHomLeft, Category.assoc, InternalEnd.map_ev, InternalEnd.tau_ev_assoc,
      InternalEnd.act_ev]
    rw [reassoc_of% (show ((c.ι V ≫ ρ₀) ▷ U.obj N) ⊵ₗ N ≫ (αₗ (U.obj N) (U.obj N) N).hom =
        (αₗ ((Vᘁ : A) ⊗ V) (U.obj N) N).hom ≫ (c.ι V ≫ ρ₀) ⊵ₗ (U.obj N ⊙ₗ N) by
      simp [whiskerRight_actionHomLeft, -actionHomLeft_action])]
    rw [← action_exchange_assoc, hρ V]
  rw [pairLoop, Functor.map_comp, reassoc_of% (InternalEnd.tau_assoc adjN B ((Vᘁ : A) ⊗ V) N),
    ← InternalEnd.tau_naturality_right, ← MonoidalCategory.whiskerLeft_comp_assoc, h]

/-- The two relations agree in the inserted object. -/
theorem pairMul_insertionπ (V : A) [HasRightDual V] :
    pairMul adj c μ₀ V N ≫ insertionπ adj c μ₀ hA N =
      pairLoop (G.obj O) V N ≫ insertionπ adj c μ₀ hA N := by
  let Q := loopModuleQuotient (B := algebra adj) c μ₀ hA.obj (pureModule adj M O N)
  let q : G.obj O ⊙ₗ N ⟶ Q.A := insertionπ adj c μ₀ hA N
  let x : (Vᘁ : A) ⊗ V ⟶ G.obj O := c.ι V ≫ μ₀
  have hQ : x ⊵ₗ Q.A ≫ endAct adj Q = loopContraction Q.A V :=
    loopModules_quotient (B := algebra adj) (c := c) (μ := μ₀) (X := pureModule adj M O N)
      hA.exists_iso V
  have hfac : q = G.obj O ⊴ₗ (pureGenerator adj N ≫ q) ≫ endAct adj Q :=
    pureModule_hom_f adj (loopModuleπ (B := algebra adj) c μ₀ hA.obj (pureModule adj M O N))
  have hgen : x ⊵ₗ N ≫ q = loopContraction N V ≫ pureGenerator adj N ≫ q := by
    conv_lhs => rw [hfac]
    rw [← action_exchange_assoc, hQ, loopContraction_natural]
  have hmul : pairMul adj c μ₀ V N =
      (αₗ (G.obj O) ((Vᘁ : A) ⊗ V) N).hom ≫ G.obj O ⊴ₗ x ⊵ₗ N ≫
        (αₗ (G.obj O) (G.obj O) N).inv ≫ actOn adj O ⊵ₗ N := by
    rw [pairMul, comp_actionHomLeft, whiskerLeft_actionHomLeft]
    simp [x]
  have hq : G.obj O ⊴ₗ q ≫ endAct adj Q =
      ((αₗ (G.obj O) (G.obj O) N).inv ≫ actOn adj O ⊵ₗ N) ≫ q :=
    endAct_comm adj (loopModuleπ (B := algebra adj) c μ₀ hA.obj (pureModule adj M O N))
  change pairMul adj c μ₀ V N ≫ q = pairLoop (G.obj O) V N ≫ q
  rw [hmul, pairLoop]
  simp only [Category.assoc] at hq ⊢
  rw [← hq, ← actionHomRight_comp_assoc, hgen, actionHomRight_comp_assoc, ← hfac]

variable [∀ X : A, (tensorLeft X).IsLeftAdjoint]

include hc hρ in
/-- The two actions of the coend algebra agree on the internal maps into the inserted object. -/
theorem insertionHom_condition :
    (G.obj O ◁ μ₀ ≫ actOn adj O) ▷ U.obj N ≫ insertionHom adj c μ₀ hA adjN =
      ((α_ (G.obj O) c.pt (U.obj N)).hom ≫
        G.obj O ◁ (ρ₀ ▷ U.obj N ≫ InternalEnd.act adjN N)) ≫ insertionHom adj c μ₀ hA adjN := by
  rw [← cancel_epi (α_ (G.obj O) c.pt (U.obj N)).inv]
  let adj' := Adjunction.ofIsLeftAdjoint (tensorLeft (G.obj O))
  refine (adj'.homEquiv _ _).injective (hc.whiskerRight_hom_ext _ fun V _ => ?_)
  rw [← adj'.homEquiv_naturality_left, ← adj'.homEquiv_naturality_left]
  refine congrArg _ ?_
  change G.obj O ◁ (c.ι V ▷ U.obj N) ≫ _ = G.obj O ◁ (c.ι V ▷ U.obj N) ≫ _
  rw [← cancel_epi (α_ (G.obj O) ((Vᘁ : A) ⊗ V) (U.obj N)).hom]
  have hl := congrArg (· ≫ U.map (insertionπ adj c μ₀ hA N)) (tau_pairMul adj c μ₀ adjN (N := N) V)
  have hr := congrArg (· ≫ U.map (insertionπ adj c μ₀ hA N))
    (tau_pairLoop c adjN ρ₀ hρ (G.obj O) V)
  simp only [Category.assoc, ← Functor.map_comp,
    ← pairMul_insertionπ adj c μ₀ hA V] at hl hr
  simp only [insertionHom, Category.assoc, Iso.inv_hom_id_assoc,
    associator_inv_naturality_middle_assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, ← Category.assoc (G.obj O ◁ c.ι V),
    ← MonoidalCategory.whiskerLeft_comp]
  refine hl.trans (Eq.trans hr.symm ?_)
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (G.obj O) (c.ι V ▷ U.obj N),
    ← comp_whiskerRight_assoc]

variable [PreservesColimitsOfSize.{v, v} U]

include hμ in
omit [∀ X : A, (tensorLeft X).IsLeftAdjoint] in
/-- A map out of `U (G O ⊙ N)` which identifies the relations at the generators identifies all. -/
theorem map_pairs_eq {Z : A} (s : U.obj (G.obj O ⊙ₗ N) ⟶ Z)
    (h : ∀ (V : A) [HasRightDual V], U.map (pairMul adj c μ₀ V N) ≫ s =
      U.map (pairLoop (G.obj O) V N) ≫ s) :
    U.map (pairsTop (B := algebra adj) c μ₀ hA.obj (pureModule adj M O N)).f ≫ s =
      U.map (pairsBottom (B := algebra adj) hA.obj (pureModule adj M O N)).f ≫ s := by
  refine (isColimitOfPreserves (actionLeft M (G.obj O) ⋙ U) (coproductIsCoproduct
    (fun j ↦ ((hA.obj j)ᘁ ⊗ hA.obj j : A) ⊙ₗ (pureModule adj M O N).A))).hom_ext fun ⟨i⟩ => ?_
  have : IsIso (LoopedAction.linkPair (G.obj O) (hA.obj i)) := by
    rw [LoopedAction.linkPair]; infer_instance
  let e : G.obj O ⊙ₗ ((G.obj O ⊗ ((hA.obj i)ᘁ ⊗ hA.obj i)) ⊙ₗ N) ⟶
      G.obj O ⊙ₗ (((hA.obj i)ᘁ ⊗ hA.obj i) ⊙ₗ (pureModule adj M O N).A) :=
    G.obj O ⊴ₗ ((LoopedAction.linkPair (G.obj O) (hA.obj i)) ⊵ₗ N ≫
      (αₗ (((hA.obj i)ᘁ : A) ⊗ hA.obj i) (G.obj O) N).hom)
  have : IsIso e := ((actionLeft M (G.obj O)).mapIso ((actionRight A N).mapIso
    (asIso (LoopedAction.linkPair (G.obj O) (hA.obj i))) ≪≫
      αₗ (((hA.obj i)ᘁ : A) ⊗ hA.obj i) (G.obj O) N)).isIso_hom
  refine (cancel_epi (U.map e)).1 ?_
  change U.map e ≫ U.map (G.obj O ⊴ₗ _) ≫ _ = U.map e ≫ U.map (G.obj O ⊴ₗ _) ≫ _
  have key : ∀ {P Q R S : M} (a : P ⟶ Q) (b : Q ⟶ R) (d : R ⟶ S) (t : U.obj S ⟶ Z),
      U.map a ≫ U.map b ≫ U.map d ≫ t = U.map (a ≫ b ≫ d) ≫ t := by simp
  refine (key _ _ _ _).trans (Eq.trans ?_ (key _ _ _ _).symm)
  refine (congrArg (U.map · ≫ s) ((freeModule_pairsTop adj L c μ₀ hμ hA N i).trans
    (pairMul_act adj c μ₀ (hA.obj i) N))).trans (Eq.trans ?_ (congrArg (U.map · ≫ s)
      ((freeModule_pairsBottom adj hA N i).trans (pairLoop_act adj (hA.obj i) N))).symm)
  simp only [U.map_comp, Category.assoc, h]

variable [HasCoequalizers A] [∀ c n, IsIso (InternalEnd.tau adjN c n)]

include hc hμ hρ in
/-- The internal maps into the inserted object are the reduction, with both actions. -/
theorem exists_iso_insertion :
    ∃ j : coequalizer ((G.obj O ◁ μ₀ ≫ actOn adj O) ▷ U.obj N)
          ((α_ (G.obj O) c.pt (U.obj N)).hom ≫
            G.obj O ◁ (ρ₀ ▷ U.obj N ≫ InternalEnd.act adjN N)) ≅
        U.obj (loopModuleQuotient (B := algebra adj) c μ₀ hA.obj (pureModule adj M O N)).A,
      coequalizer.π _ _ ≫ j.hom = insertionHom adj c μ₀ hA adjN := by
  let π₀ := coequalizer.π ((G.obj O ◁ μ₀ ≫ actOn adj O) ▷ U.obj N)
    ((α_ (G.obj O) c.pt (U.obj N)).hom ≫
      G.obj O ◁ (ρ₀ ▷ U.obj N ≫ InternalEnd.act adjN N))
  have hπ₀ : (G.obj O ◁ μ₀ ≫ actOn adj O) ▷ U.obj N ≫ π₀ =
      ((α_ (G.obj O) c.pt (U.obj N)).hom ≫
        G.obj O ◁ (ρ₀ ▷ U.obj N ≫ InternalEnd.act adjN N)) ≫ π₀ := coequalizer.condition _ _
  let τ := asIso (InternalEnd.tau adjN (G.obj O) N)
  have hs : ∀ (V : A) [HasRightDual V],
      U.map (pairMul adj c μ₀ V N) ≫ τ.inv ≫ π₀ =
        U.map (pairLoop (G.obj O) V N) ≫ τ.inv ≫ π₀ := fun V _ => by
    rw [← cancel_epi (InternalEnd.tau adjN (G.obj O ⊗ ((Vᘁ : A) ⊗ V)) N),
      ← reassoc_of% (tau_pairMul adj c μ₀ adjN (N := N) V),
      ← reassoc_of% (tau_pairLoop c adjN ρ₀ hρ (G.obj O) V)]
    simp only [τ, asIso_inv, IsIso.hom_inv_id_assoc]
    have h := congrArg ((G.obj O ◁ c.ι V) ▷ U.obj N ≫ ·) hπ₀
    simp only [Category.assoc, associator_naturality_middle_assoc] at h
    rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc (G.obj O) (c.ι V ▷ U.obj N),
      ← comp_whiskerRight_assoc] at h
    exact h
  have := preservesSmallestColimits_of_preservesColimits U
  have : HasColimitsOfSize.{0, 0} M := hasSmallestColimitsOfHasColimits M
  have := preservesSmallestColimits_of_preservesColimits
    ((actionMonad (algebra adj) M) : M ⥤ M)
  let X := pureModule adj M O N
  have hcol := isColimitCoforkMapOfIsColimit ((actionMonad (algebra adj) M).forget ⋙ U) _
    (coequalizerIsCoequalizer (pairsTop (B := algebra adj) c μ₀ hA.obj X)
      (pairsBottom (B := algebra adj) hA.obj X))
  refine ⟨
    { hom := coequalizer.desc (insertionHom adj c μ₀ hA adjN)
        (insertionHom_condition adj c hc μ₀ hA adjN ρ₀ hρ)
      inv := Cofork.IsColimit.desc hcol (τ.inv ≫ π₀) (map_pairs_eq adj L c μ₀ hμ hA _ hs)
      hom_inv_id := coequalizer.hom_ext ?_
      inv_hom_id := Cofork.IsColimit.hom_ext hcol ?_ }, coequalizer.π_desc _ _⟩
  · change π₀ ≫ coequalizer.desc _ _ ≫ _ = π₀ ≫ 𝟙 _
    erw [coequalizer.π_desc_assoc, Category.assoc, Cofork.IsColimit.π_desc' hcol,
      IsIso.hom_inv_id_assoc, Category.comp_id]
  · refine (Category.assoc _ _ _).symm.trans ?_
    erw [Cofork.IsColimit.π_desc' hcol, Category.assoc, coequalizer.π_desc]
    exact (τ.inv_hom_id_assoc _).trans (Category.comp_id _).symm

variable [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

variable (F : CoendAlgebra A) (μB : F.toMon ⟶ algebra adj) (ρ : F.toMon ⟶ InternalEnd.alg adjN)
  {k : Type w} [CommRing k] [Preadditive A] [Linear k A] [Preadditive M] [Linear k M]
  [∀ X : A, (actionLeft M X).Additive] [∀ X : A, (actionLeft M X).Linear k]
  [U.Additive] [U.Linear k]

/-- The endomorphisms of an inserted object are the invariants of the reduction, as algebras. -/
theorem exists_linearEquiv_end_loopTensor
    (hμB : ∀ (V : A) [HasRightDual V], F.ι V ≫ μB.hom = transpose adj (L.contraction O V))
    (hρF : ∀ (V : A) [HasRightDual V],
      (F.ι V ≫ ρ.hom) ⊵ₗ N ≫ InternalEnd.ev adjN N = loopContraction N V) :
    ∃ Φ : End (((loopTensor adj M F.toCoendCowedge μB.hom hA).obj O).obj N) ≃ₗ[k]
        (𝟙_ A ⟶ (reductionBimodule μB ρ).X),
      (∀ h, IsReductionProduct μB ρ (Φ 1) h h) ∧
        ∀ f g, IsReductionProduct μB ρ (Φ f) (Φ g) (Φ (f * g)) := by
  obtain ⟨j, hj⟩ := exists_iso_insertion adj L F.toCoendCowedge F.isUniversal μB.hom hμB hA adjN
    ρ.hom hρF
  let X := pureModule adj M O N
  let Y := ((loopTensor adj M F.toCoendCowedge μB.hom hA).obj O).obj N
  let q : G.obj O ⊙ₗ N ⟶ Y.obj.A := insertionπ adj F.toCoendCowedge μB.hom hA N
  let R : A := coequalizer ((G.obj O ◁ μB.hom ≫ actOn adj O) ▷ U.obj N)
    ((α_ (G.obj O) F.pt (U.obj N)).hom ≫
      G.obj O ◁ (ρ.hom ▷ U.obj N ≫ InternalEnd.act adjN N))
  let j' : R ≅ U.obj Y.obj.A := j
  let π₀ : G.obj O ⊗ U.obj N ⟶ R := coequalizer.π _ _
  let aL : G.obj O ⊗ R ⟶ R := (reductionBimodule μB ρ).actLeft
  let aR : R ⊗ U.obj N ⟶ R := (reductionBimodule μB ρ).actRight
  have hj' : π₀ ≫ j'.hom = InternalEnd.tau adjN (G.obj O) N ≫ U.map q := hj
  let l : G.obj O ⊗ U.obj Y.obj.A ⟶ U.obj Y.obj.A :=
    InternalEnd.tau adjN (G.obj O) Y.obj.A ≫ U.map (endAct adj Y.obj)
  have hl : aL ≫ j'.hom = G.obj O ◁ j'.hom ≫ l := by
    have : Epi π₀ := coequalizer.π_epi
    have : Epi (G.obj O ◁ π₀) := (tensorLeft (G.obj O)).map_epi π₀
    refine (cancel_epi (G.obj O ◁ π₀)).1 ?_
    have h : G.obj O ◁ π₀ ≫ aL =
        (α_ (G.obj O) (G.obj O) (U.obj N)).inv ≫ actOn adj O ▷ U.obj N ≫ π₀ :=
      Bimod.TensorBimod.whiskerLeft_π_actLeft (restrictRight μB) (restrictLeft ρ)
    have hq : G.obj O ⊴ₗ q ≫ endAct adj Y.obj =
        ((αₗ (G.obj O) (G.obj O) N).inv ≫ actOn adj O ⊵ₗ N) ≫ q :=
      endAct_comm adj (loopModuleπ F.toCoendCowedge μB.hom hA.obj X)
    rw [reassoc_of% h, hj', ← MonoidalCategory.whiskerLeft_comp_assoc, hj',
      MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [l]
    rw [reassoc_of% (InternalEnd.tau_naturality_right adjN (G.obj O) q), ← U.map_comp, hq]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% (InternalEnd.tau_naturality_left adjN (actOn adj O) N),
      ← cancel_epi (α_ (G.obj O) (G.obj O) (U.obj N)).hom, Iso.hom_inv_id_assoc,
      ← reassoc_of% (InternalEnd.tau_assoc adjN (G.obj O) (G.obj O) N)]
    rw [Iso.map_hom_inv_id_assoc]
  have hr : aR ≫ j'.hom =
      j'.hom ▷ U.obj N ≫ InternalEnd.act adjN Y.obj.A := by
    have : Epi π₀ := coequalizer.π_epi
    have : Epi (π₀ ▷ U.obj N) := (tensorRight (U.obj N)).map_epi π₀
    refine (cancel_epi (π₀ ▷ U.obj N)).1 ?_
    have h : π₀ ▷ U.obj N ≫ aR =
        (α_ (G.obj O) (U.obj N) (U.obj N)).hom ≫ G.obj O ◁ InternalEnd.act adjN N ≫ π₀ :=
      Bimod.TensorBimod.π_tensor_id_actRight (restrictRight μB) (restrictLeft ρ)
    rw [reassoc_of% h, hj', ← comp_whiskerRight_assoc, hj', comp_whiskerRight_assoc,
      ← InternalEnd.act_naturality, ← reassoc_of% (InternalEnd.tau_act adjN (G.obj O) N)]
  let u : N ⟶ Y.obj.A := pureGenerator adj N ≫ q
  let o : 𝟙_ A ⟶ R := reductionOne μB ρ
  have hone : o ≫ j'.hom = InternalEnd.one adjN ≫ U.map u := by
    change ((λ_ (𝟙_ A)).inv ≫ (RightActionEnd.one adj ⊗ₘ InternalEnd.one adjN) ≫ π₀) ≫ _ = _
    simp only [Category.assoc, hj', u, pureGenerator, Functor.map_comp,
      MonoidalCategory.tensorHom_def']
    have hu : (λ_ (U.obj N)).inv ≫ InternalEnd.tau adjN (𝟙_ A) N = U.map (λₗ[A] N).inv := by
      rw [Iso.inv_comp_eq, ← InternalEnd.tau_unit adjN N, Category.assoc, Iso.map_hom_inv_id,
        Category.comp_id]
    rw [reassoc_of% (InternalEnd.tau_naturality_left adjN (RightActionEnd.one adj) N),
      ← leftUnitor_inv_naturality_assoc, reassoc_of% hu]
  let Ψ : End Y →ₗ[k] (𝟙_ A ⟶ (reductionBimodule μB ρ).X) :=
    { toFun := fun f => InternalEnd.one adjN ≫ U.map (u ≫ f.hom.f) ≫ j'.inv
      map_add' := fun f g => by
        change InternalEnd.one adjN ≫ U.map (u ≫ (f.hom.f + g.hom.f)) ≫ j'.inv = _
        simp only [Preadditive.comp_add, Functor.map_add, Preadditive.add_comp]
        rfl
      map_smul' := fun r f => by
        change InternalEnd.one adjN ≫ U.map (u ≫ (r • f.hom.f)) ≫ j'.inv = _
        simp only [Linear.comp_smul, Functor.map_smul, Linear.smul_comp, RingHom.id_apply]
        rfl }
  have hΨ : Function.Bijective Ψ := by
    have h₁ : Function.Bijective fun f : End Y => u ≫ f.hom.f := by
      have h₀ : Function.Bijective fun f : End Y => f.hom :=
        ⟨fun _ _ h => InducedCategory.Hom.ext h, fun g => ⟨⟨g⟩, rfl⟩⟩
      have h := ((actionMonad (algebra adj) M).adj.homEquiv N Y.obj).bijective.comp
        ((loopModuleHomEquiv F.toCoendCowedge μB.hom hA.obj X Y.property).bijective.comp h₀)
      refine (congrArg Function.Bijective (funext fun f => ?_)).mp h
      refine (((actionMonad (algebra adj) M).adj.homEquiv_unit _ _ _).trans ?_)
      refine Eq.trans ?_ (Category.assoc (pureGenerator adj N) q f.hom.f).symm
      rw [Monad.adj_unit]
      rfl
    have h₂ : Function.Bijective fun t : N ⟶ Y.obj.A => InternalEnd.one adjN ≫ U.map t := by
      have h : (fun t : N ⟶ Y.obj.A => InternalEnd.one adjN ≫ U.map t) =
          fun t => adjN.homEquiv _ _ ((λₗ[A] N).hom ≫ t) :=
        funext fun t => (adjN.homEquiv_naturality_right _ t).symm
      rw [h]
      exact (adjN.homEquiv _ _).bijective.comp ((λₗ[A] N).symm.homFromEquiv.bijective)
    have h := j'.symm.homToEquiv.bijective.comp (h₂.comp h₁)
    exact (funext fun f => Category.assoc _ _ _ : _ = ⇑Ψ) ▸ h
  have hΨf (f : End Y) : Ψ f = InternalEnd.one adjN ≫ U.map (u ≫ f.hom.f) ≫ j'.inv := rfl
  refine ⟨LinearEquiv.ofBijective Ψ hΨ, fun h => ⟨𝟙 _, ?_, Category.comp_id h⟩, fun f g => ?_⟩
  · change o ≫ 𝟙 R = InternalEnd.one adjN ≫ U.map (u ≫ 𝟙 Y.obj.A) ≫ j'.inv
    rw [Category.comp_id, Category.comp_id, ← reassoc_of% hone, Iso.hom_inv_id, Category.comp_id]
  · let e : reductionBimodule μB ρ ⟶ reductionBimodule μB ρ :=
      { hom := j'.hom ≫ U.map f.hom.f ≫ j'.inv
        left_act_hom := by
          change aL ≫ (j'.hom ≫ U.map f.hom.f ≫ j'.inv) =
            G.obj O ◁ (j'.hom ≫ U.map f.hom.f ≫ j'.inv) ≫ aL
          have hf : G.obj O ◁ U.map f.hom.f ≫ l = l ≫ U.map f.hom.f := by
            refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ U.map (endAct adj Y.obj))
              (InternalEnd.tau_naturality_right adjN (G.obj O) f.hom.f))).trans ?_
            refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·)
              ((U.map_comp _ _).symm.trans ((congrArg (fun t => U.map t)
                (endAct_comm adj f.hom)).trans (U.map_comp _ _)))) (Category.assoc _ _ _).symm)
          rw [← cancel_mono j'.hom]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hl,
            MonoidalCategory.whiskerLeft_comp]
          rw [reassoc_of% hl, ← hf, ← MonoidalCategory.whiskerLeft_comp_assoc _ j'.inv,
            Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
        right_act_hom := by
          change aR ≫ (j'.hom ≫ U.map f.hom.f ≫ j'.inv) =
            (j'.hom ≫ U.map f.hom.f ≫ j'.inv) ▷ U.obj N ≫ aR
          rw [← cancel_mono j'.hom]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hr, comp_whiskerRight]
          rw [reassoc_of% hr, InternalEnd.act_naturality, ← comp_whiskerRight_assoc j'.inv,
            Iso.inv_hom_id, id_whiskerRight, Category.id_comp] }
    refine ⟨e, ?_, ?_⟩
    · change o ≫ j'.hom ≫ U.map f.hom.f ≫ j'.inv = Ψ f
      rw [reassoc_of% hone, hΨf]
      simp only [u, U.map_comp, Category.assoc]
    · change Ψ g ≫ j'.hom ≫ U.map f.hom.f ≫ j'.inv =
        InternalEnd.one adjN ≫ U.map (u ≫ g.hom.f ≫ f.hom.f) ≫ j'.inv
      rw [hΨf]
      exact (by simp : (InternalEnd.one adjN ≫ U.map (u ≫ g.hom.f) ≫ j'.inv) ≫
        (j'.hom ≫ U.map f.hom.f ≫ j'.inv) =
          InternalEnd.one adjN ≫ U.map (u ≫ g.hom.f ≫ f.hom.f) ≫ j'.inv)

end Canon

end
