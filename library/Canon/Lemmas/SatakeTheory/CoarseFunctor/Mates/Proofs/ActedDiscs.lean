import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActedBijective
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.HeckeDiscs
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.RootedArrow

/-!
# The disc of a chain over a Hecke action

Let a Hecke colour act on the module without labels, and let the module get further labels then.  A
chain over this operation is one over the Hecke map and one over the action of the colour at some
labels of the module.  Both have the same disc around the points of the colour.

## Main results

* `SatakeTheory.CoarseFunctor.pullbackClass_discs`
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry ClassicalLanglands SSet
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.Tori
  SatakeTheory.ModuleFibre LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass SheafClasses)

namespace LanglandsTheory.Hecke

section General

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B] {C : Type (u + 1)}
  [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {Z Z' : ClassicalPrestack k} {ρ σ : B}

/-- A transformation joins the values of two morphisms. -/
theorem NatOver.of_hom
    {Ψ Ψ' : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory} (α : Ψ ⟶ Ψ') :
    NatOver (𝟙 ρ) Ψ Ψ' := by
  refine ⟨fun a => (α.toNatTrans.app a).1, fun a => ?_,
    fun a b φ => congrArg Subtype.val (α.toNatTrans.naturality φ)⟩
  refine ⟨(Ψ.obj a).2, (Ψ'.obj a).2, (Ψ.w_obj a).trans (Ψ'.w_obj a).symm, Prod.ext
    ((fiber_map_fst p (α.toNatTrans.app a)).trans (by simp)) ?_⟩
  exact (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ (α.isHomLift' a)).trans (by simp; rfl)

/-- A relation pulls back. -/
theorem NatOver.precomp {g : ρ ⟶ σ}
    {Ψ : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory}
    {Ψ' : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac σ).toBasedCategory}
    (h : NatOver g Ψ Ψ') (F : Z'.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    NatOver g (F.comp Ψ) (F.comp Ψ') := by
  obtain ⟨m, hm, hn⟩ := h
  exact ⟨fun a => m (F.obj a), fun a => hm _, fun _ _ φ => hn (F.map φ)⟩

end General

end LanglandsTheory.Hecke

namespace SatakeTheory.CoarseFunctor

section Disc

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The chain on the disc, over the identity of the colour. -/
def ofDiscPoint {s : ℕ} (c : (colourFibre hG s).obj) : (discPoint hG s).obj c ⟶
    (⟨actingColour.{u} s, ((discPoint hG s).obj c).point, discPoint_operation hG s c⟩ :
      RootedColourChain.{u, u + 1} k H X) :=
  ⟨eqToHom (discPoint_obj_operation hG s c), 𝟙 _, by
    refine Eq.trans ?_ (eqToHom_map ColourOperation.toFactorisation _).symm
    exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)⟩

/-- It lies over the identities of the colour and of the algebra. -/
theorem isMapOver_ofDiscPoint {s : ℕ} (c : (colourFibre hG s).obj) :
    IsMapOver (HeckeChain.toBase χ hχ) (𝟙 (actingColour.{u} s).whole)
      (eqToHom (colourChainInclusion_obj_discPoint hG s c).symm ≫
        (colourChainInclusion χ hχ).map (ofDiscPoint hG c)) := by
  refine ⟨c.2, rfl, (congrArg (fun d => ((HeckeChain.toBase χ hχ).obj d).2)
    (colourChainInclusion_obj_discPoint hG s c).symm :), ?_⟩
  rw [Functor.map_comp, eqToHom_map]
  refine Prod.ext ?_ ?_
  · refine (congrArg₂ (· ≫ ·) (eqToHom_fst _) (show _ = eqToHom _ from
      eqToHom_map (KeptOperation.toWhole algebraEmbedding) (discPoint_obj_operation hG s c))).trans
        ?_
    exact (eqToHom_trans _ _).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (Category.comp_id _)).trans (eqToHom_trans _ _))).symm
  · exact (congrArg (· ≫ _) (eqToHom_snd _)).trans (Category.comp_id _)

/-- **The disc of a chain over the identity of a colour** is the given chain. -/
theorem natOver_discChain (s : ℕ) : NatOver (hfac := existsUnique_factor_of_leftFibrations hG)
    (𝟙 (actingColour.{u} s).whole) (BasedFunctor.id _) ((discChain hL hG s).comp
      (Hecke.colourChains χ hχ (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) (actingColour.{u} s))) := by
  refine ⟨fun c => eqToHom (colourChainInclusion_obj_discPoint hG s c).symm ≫
    (colourChainInclusion χ hχ).map (ofDiscPoint hG c), isMapOver_ofDiscPoint hG, fun c d φ => ?_⟩
  let D := discChain hL hG s
  let ψ := colourHom (τ := actingColour.{u} s) (a := D.obj c) (b := D.obj d) (D.map φ)
  have h : (discPoint hG s).map φ ≫ ofDiscPoint hG d = ofDiscPoint hG c ≫ ψ :=
    RootedColourChain.Hom.ext' ((congrArg (· ≫ eqToHom (discPoint_obj_operation hG s d))
      (discPoint_map_operation hG s φ)).trans ((eqToHom_trans _ _).trans
        (Category.comp_id (eqToHom (discPoint_obj_operation hG s c))).symm))
      ((Category.comp_id ((discPoint hG s).map φ).point).trans (Category.id_comp _).symm)
  have key : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : D ⥤ C) {A B A' B' : D}
      {x y : C} (hx : F.obj A = x) (hy : F.obj B = y) {f : x ⟶ y} {g : A ⟶ B}
      (_ : F.map g = eqToHom hx ≫ f ≫ eqToHom hy.symm) {a : A ⟶ A'} {b : B ⟶ B'} {ψ : A' ⟶ B'}
      (_ : g ≫ b = a ≫ ψ), f ≫ eqToHom hy.symm ≫ F.map b =
        (eqToHom hx.symm ≫ F.map a) ≫ F.map ψ := by
    rintro C D _ _ F A B A' B' _ _ rfl rfl f g hg a b ψ h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg ⊢
    rw [← hg, ← F.map_comp, ← F.map_comp, h]
  exact key (colourChainInclusion χ hχ) (colourChainInclusion_obj_discPoint hG s c)
    (colourChainInclusion_obj_discPoint hG s d) (colourChainInclusion_map_discPoint hG s φ) h

/-- Transport of chains on the curve is that of chains of all outputs. -/
theorem natOver_chainInclusion {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ) :
    NatOver (hfac := existsUnique_factor_of_leftFibrations hG) (ModuleOperation.toOperation.map o)
      (chainInclusion hG ρ) ((rootedCurveTransport L o).comp (chainInclusion hG σ)) :=
  ((NatOver.transport (chainInclusion hG ρ) (ModuleOperation.toOperation.map o)).comp
    (NatOver.of_hom (inclusionTransport hG o)).symm).congr (Category.comp_id _)

end Disc

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- **The discs of a chain of the action agree.** -/
theorem pullbackClass_discs {s : ℕ} (e : Fin (0 + 1) → Fin s)
    (c : SheafClasses (discFibre hL).deRham) :
    pullbackClass (deRhamMap ((rootedCurveTransport L (toColourAction 0 e)).comp
        ((chainColour hG e).comp (discChain hL hG s)))) c =
      pullbackClass (deRhamMap ((heckeInclusion χ hχ hG 0 e).comp (heckeDisc hG hL))) c := by
  -- the colour operation between
  let κ : ColourOperation.{u + 1} :=
    ⟨heckeObject 0, besideColour s, relabelModule _ Fin.elim0, (0 : Fin 1)⟩
  let t : ModuleOperation.toOperation.obj (actedModule.{u} 0 e) ⟶ κ.whole :=
    ⟨𝟙 _, colourAction 0 e, (Category.id_comp _).trans (heckeMap_comp_relabelModule 0 e).symm, rfl⟩
  let a : κ ⟶ actingColour.{u} s := (⟨relabelModule _ Fin.elim0, 𝟙 _,
    (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _),
    congrFun (positionMap_id (π := toFinPtd) _) _⟩ : κ.whole ⟶ (actingColour.{u} s).whole)
  let b : κ ⟶ LanglandsTheory.colourIdentity.{u} 0 := (⟨𝟙 _, relabelModule _ Fin.elim0,
    (Category.id_comp _).trans (Category.id_comp _), rfl⟩ :
      κ.whole ⟶ (LanglandsTheory.colourIdentity.{u} 0).whole)
  -- the chains over it
  obtain ⟨φ, hφ⟩ := Hecke.exists_colourLift (hR := exists_isHomLift_of_leftFibrations hL)
    (hR' := existsUnique_factor_of_leftFibrations hL) (τ := κ)
    ((chainInclusion hG (actedModule.{u} 0 e)).comp (operationTransport (HeckeChain.toBase χ hχ)
      (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) t))
  have hφ' := ((NatOver.transport (chainInclusion hG (actedModule.{u} 0 e)) t).comp hφ.symm).congr
    (Category.comp_id _)
  have e₁ : t ≫ (KeptOperation.toWhole algebraEmbedding).map a =
      (ModuleOperation.toOperation.map (toColourAction 0 e) ≫ toActing e) ≫ 𝟙 _ :=
    Operation.Hom.ext
      ((Category.id_comp _).trans ((Category.comp_id _).trans (Category.comp_id _)).symm)
      ((Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have e₂ : t ≫ (KeptOperation.toWhole algebraEmbedding).map b =
      ModuleOperation.toOperation.map (toHeckeMap 0 e) ≫ actedToColour :=
    Operation.Hom.ext rfl (heckeMap_comp_relabelModule 0 e).symm
  have h₁ : NatOver ((KeptOperation.toWhole algebraEmbedding).map a) _ _ := hφ'.factor
    (((natOver_chainInclusion hG (toColourAction 0 e)).comp (NatOver.transport _ (toActing e))).comp
      ((natOver_discChain hG hL s).precomp ((rootedCurveTransport L (toColourAction 0 e)).comp
        (chainColour hG e)))) e₁
  have h₂ : NatOver ((KeptOperation.toWhole algebraEmbedding).map b) _ _ := hφ'.factor
    ((natOver_chainInclusion hG (toHeckeMap 0 e)).comp
      ((natOver_heckeDisc hG hL).precomp (heckeInclusion χ hχ hG 0 e))) e₂
  have h₃ : NatOver (𝟙 (ColourOperation.toFactorisation.obj κ)) φ
      ((rootedCurveTransport L (toColourAction 0 e)).comp
        ((chainColour hG e).comp (discChain hL hG s))) :=
    NatOver.congr (Operation.Hom.ext rfl rfl) (NatOver.of_colourChains (g := a) h₁)
  have h₄ : NatOver (𝟙 (ColourOperation.toFactorisation.obj κ)) φ
      ((heckeInclusion χ hχ hG 0 e).comp (heckeDisc hG hL)) :=
    NatOver.congr (Operation.Hom.ext rfl rfl) (NatOver.of_colourChains (g := b) h₂)
  exact ((h₃.symm.comp h₄).congr (Category.comp_id _)).pullbackClass_eq c

end SatakeTheory.CoarseFunctor
