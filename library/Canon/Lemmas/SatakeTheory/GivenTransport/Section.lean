import Canon.Lemmas.LanglandsTheory.Family.RestrictedValues
import Canon.Lemmas.LanglandsTheory.Hecke.LeafParts
import Canon.Lemmas.LanglandsSpectral.HK.Family.CylinderIso
import Canon.Lemmas.SatakeTheory.GivenTransport.StartTuple
import Canon.Lemmas.SatakeTheory.GivenTransport.TupleObjects

/-!
# Sections over an operator with given tuples and arrows

In a family on correspondences let an object over the start of an operator be given, with, at each
output, a tuple of the pullbacks of its values at the inputs and an arrow from it to the pullback
of an object.  Then there is a section over the operator from the given object to the tuple of
these, whose arrows are the given ones.

## Main results

* `SatakeTheory.exists_iso_of_isOperatorTuple`: tuples are unique.
* `SatakeTheory.exists_section_of_tuples`: the section.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory InfinityCat.Operators
open LanglandsTheory.Hecke (leafPart leafHom leafHom_rho card_leaves_eq_one)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- **Two tuples of the same objects are isomorphic** by an isomorphism that commutes with the
projections. -/
theorem exists_iso_of_isOperatorTuple {E : Type*} [Category* E] {P : E ⥤ FinPtd.{w}}
    (hP : IsOperatorCategory P) {n : ℕ} {a a' : E} {x : Fin n → E} {ϖ : ∀ i, a ⟶ x i}
    {ϖ' : ∀ i, a' ⟶ x i} (hϖ : IsOperatorTuple P ϖ) (hϖ' : IsOperatorTuple P ϖ')
    (ha : P.obj a = FinPtd.of n) (ha' : P.obj a' = FinPtd.of n) :
    ∃ ξ : a ≅ a', (∀ i, ξ.hom ≫ ϖ' i = ϖ i) ∧ P.map ξ.hom = eqToHom (ha.trans ha'.symm) := by
  have key : ∀ {b b' : E} {ρ : ∀ i, b ⟶ x i} {ρ' : ∀ i, b' ⟶ x i} (_ : IsOperatorTuple P ρ)
      (_ : IsOperatorTuple P ρ') (hb : P.obj b = FinPtd.of n) (hb' : P.obj b' = FinPtd.of n),
      ∃ k : b ⟶ b', P.map k = eqToHom (hb.trans hb'.symm) ∧ ∀ i, k ≫ ρ' i = ρ i := by
    intro b b' ρ ρ' hρ hρ' hb hb'
    obtain ⟨k, ⟨hk, hkρ⟩, -⟩ := hP.existsUnique_components ρ' hb' hρ' b (eqToHom hb) ρ fun i => by
      have := (hρ i).toIsHomLift
      infer_instance
    exact ⟨k, by simpa using IsHomLift.fac' P (eqToHom hb) k, hkρ⟩
  obtain ⟨k, hk, hkϖ⟩ := key hϖ hϖ' ha ha'
  obtain ⟨k', hk', hkϖ'⟩ := key hϖ' hϖ ha' ha
  exact ⟨⟨k, k', hϖ.hom_ext hP ha fun i => by simp [hkϖ, hkϖ'],
    hϖ'.hom_ext hP ha' fun i => by simp [hkϖ, hkϖ']⟩, hkϖ, hk⟩

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ : ComposableArrows O 1}

/-- Arrows over identities may be composed to an arrow without changing what it lies over. -/
theorem isHomLift_comp_comp {C D : Type*} [Category* C] [Category* D] {P : C ⥤ D} {R S : D}
    {f : R ⟶ S} {a b c d : C} {α : a ⟶ b} {φ : b ⟶ c} {γ : c ⟶ d} [P.IsHomLift f φ] {e e'}
    (hα : P.map α = eqToHom e) (hγ : P.map γ = eqToHom e') : P.IsHomLift f (α ≫ φ ≫ γ) := by
  have hb := IsHomLift.domain_eq P f φ
  have hc := IsHomLift.codomain_eq P f φ
  refine IsHomLift.of_fac' P f _ (e.trans hb) (e'.symm.trans hc) ?_
  rw [P.map_comp, P.map_comp, hα, hγ, IsHomLift.fac' P f φ]
  simp

/-- Composition with a natural isomorphism respects equality of objects. -/
theorem comp_app_heq {C D : Type*} [Category* C] [Category* D] {F G : D ⥤ C} (i : F ≅ G) {a a' : C}
    {y y' : D} (ha : a = a') (hy : y = y') {u : a ⟶ F.obj y} {u' : a' ⟶ F.obj y'} (hu : u ≍ u') :
    u ≫ i.hom.app y ≍ u' ≫ i.hom.app y' := by
  subst ha hy hu
  rfl

/-- Universal arrows to the inputs of an output form a tuple. -/
theorem isOperatorTuple_leafHom {C : Type*} [Category* C] {P : C ⥤ FinPtd.{w}}
    {c : Fin (π.obj (σ.obj 1)).card} {a : C}
    {x : Fin (startPart (π := π) (σ := σ) c).leaves.card → C} {ϖ : ∀ i, a ⟶ x i}
    (hϖ : ∀ i, P.IsHomLift ((SubOperation.toFinPtd σ).map (leafHom c i)) (ϖ i))
    (hu : ∀ i, IsUniversalArrow P (ϖ i)) : IsOperatorTuple P ϖ := fun i => by
  refine (hu i).isStronglyCocartesian ?_
  rw [← leafHom_rho]
  exact (IsHomLift.lift_comp_eqToHom_iff P _ _ _).2 (hϖ i)

variable [Quasicategory B]

/-- **Sections over an operator with given tuples and arrows.** -/
theorem exists_section_of_tuples (hW : leftFibrations (lift ω β)) (hq : IsCoCartesianFamily p)
    {s₀ : partPoints ω (startTuple σ) ⟶ E} (hs₀ : IsCorrespondenceSection ω β p _ s₀)
    {v : ∀ c i, (sectionsOn p (partSpace.base ω β (leafPart (ρ := σ) c i))) _⦋0⦌}
    (hv₁ : ∀ c i, pointedSetAt p _ (v c i) = positionsVertex (leafPart c i))
    (hv : ∀ c i, familyAt (v c i) = toPoints ω (startTuple σ)
      (tuplePart ((startPart (π := π) c).leaves.orderEmbOfFin rfl i)) ≫ s₀)
    {x : ∀ c, PartSections ω β p (startPart (σ := σ) c)}
    (t : ∀ c i, PartTransport ω β (leafHom (ρ := σ) c i))
    (ϖ : ∀ c i, x c ⟶ ((t c i).pullFunctor p).obj (HomotopyCategory.mk (v c i)))
    (hϖ : ∀ c i, (PartSections.index ω β p (startPart c)).IsHomLift
      ((SubOperation.toFinPtd σ).map (leafHom c i)) (ϖ c i))
    (hϖu : ∀ c i, IsUniversalArrow (PartSections.index ω β p (startPart c)) (ϖ c i))
    {y : ∀ c, (sectionsOn p (partSpace.base ω β (endPart (σ := σ) c))) _⦋0⦌}
    (hy₁ : ∀ c, pointedSetAt p _ (y c) = positionsVertex (endPart c))
    (h : ∀ c, PartTransport ω β (pushHom (σ := σ) c))
    (θ : ∀ c, x c ⟶ ((h c).pullFunctor p).obj (HomotopyCategory.mk (y c)))
    (hθ : ∀ c, (PartSections.index ω β p (startPart c)).IsHomLift
      ((SubOperation.toFinPtd σ).map (pushHom c)) (θ c)) :
    ∃ (s : partPoints ω σ ⟶ E) (hs : IsCorrespondenceSection ω β p σ s),
      partPoints.restrict ω σ (SimplexCategory.δ 1).toOrderHom ≫ s = s₀ ∧
      ∀ c, SSet.yonedaEquiv (partValue (endPart c) hs) = y c ∧
        ∃ ξ : valueObj hs (startPart c) ≅ x c,
          (∃ e, (PartSections.index ω β p (startPart c)).map ξ.hom = eqToHom e) ∧
          (h c).valueHom hs ≍ ξ.hom ≫ θ c := by
  have := quasicategory_tensor_NFin B
  have hp := hq.1
  have hpart := hasPartitionExtensions_of_isCoCartesianFamily hq
  obtain ⟨g, hgp, hgM, hg⟩ := exists_section_start σ hs₀
  obtain ⟨G, hGp, hGM, hGg⟩ := exists_section_levelZero hW hp hpart σ g hgp hgM
  obtain ⟨H, hH⟩ := exists_lift_move (partsToBase ω β σ) (leftFibrations_partsToBase σ hW)
    (isMove_raiseMap (k := (1 : Fin 2)) (π := π) (σ := σ))
  choose h' hh' ht' using exists_raiseTransport hH
  choose x' hx₁' hx' using fun c => exists_familyAt_eq (p := p)
    (a := partSpace.base ω β (startPart c)) (inStart ω (startPart c) rfl ≫ G)
    (positionsVertex (startPart c))
    ((Category.assoc _ _ _).trans ((congrArg (inStart ω (startPart c) rfl ≫ ·) hGp).trans
      ((Subcomplex.lift_ι_assoc _ _ _).trans (toPoints_base _))))
    fun e => hGM ((inStart ω (startPart c) rfl).app _ e)
  have hv' : ∀ c i, familyAt (v c i) = inStart ω (leafPart c i) rfl ≫ G := fun c i => by
    ext d z
    let r : SubOperation π (startTuple σ) :=
      tuplePart ((startPart (π := π) (σ := σ) c).leaves.orderEmbOfFin rfl i)
    obtain ⟨hm, hz⟩ := hg d ((toPoints ω _ r).app d z)
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      (toPoints_restrict (ω := ω) (SimplexCategory.δ (1 : Fin 2)).toOrderHom r) d) z
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hv c i) d) z).trans (hz.symm.trans ?_)
    exact (hGg d _ hm).symm.trans (congrArg (G.app d) (Subtype.ext e))
  choose e he heu using fun c i => exists_startEdge hq hGp hGM (f := leafHom c i) rfl rfl (t c i)
    (hx₁' c) (hv₁ c i) (hx' c) (hv' c i)
  have hP := fun c =>
    isOperatorCategory_sectionsIndex hq (partSpace.base ω β (startPart (σ := σ) c))
  have hx₀ : ∀ c, (PartSections.index ω β p (startPart c)).obj (HomotopyCategory.mk (x' c)) =
      FinPtd.of (startPart (π := π) (σ := σ) c).leaves.card := fun c =>
    (congrArg (fun d => nerveEquiv d) ((hx₁' c).trans (positionsVertex_eq _))).trans
      (Equiv.apply_symm_apply _ _)
  have hx₂ : ∀ c, (PartSections.index ω β p (startPart c)).obj (x c) =
      FinPtd.of (startPart (π := π) (σ := σ) c).leaves.card := fun c =>
    @IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _ (hθ c)
  choose ξ hξ hξP using fun c => exists_iso_of_isOperatorTuple (hP c)
    (isOperatorTuple_leafHom (he c) (heu c)) (isOperatorTuple_leafHom (hϖ c) (hϖu c)) (hx₀ c)
    (hx₂ c)
  choose r hr using fun c => PartTransport.exists_cylinder hW (h' c) (h c)
  let θ' : ∀ c, (HomotopyCategory.mk (x' c) : PartSections ω β p (startPart c)) ⟶
      ((h' c).pullFunctor p).obj (HomotopyCategory.mk (y c)) := fun c =>
    (ξ c).hom ≫ θ c ≫ ((hr c).pullIso hp).inv.app (HomotopyCategory.mk (y c))
  have hθ' : ∀ c, (PartSections.index ω β p (startPart c)).IsHomLift
      ((SubOperation.toFinPtd σ).map (pushHom c)) (θ' c) := fun c => by
    have := hθ c
    obtain ⟨e₁, h₁⟩ := (hr c).index_map_pullIso hp (HomotopyCategory.mk (y c))
    have h₁' : (PartSections.index ω β p (startPart c)).map
        (((hr c).pullIso hp).inv.app (HomotopyCategory.mk (y c))) = eqToHom e₁.symm := by
      rw [← cancel_epi ((PartSections.index ω β p (startPart c)).map
        (((hr c).pullIso hp).hom.app (HomotopyCategory.mk (y c)))), ← Functor.map_comp,
        Iso.hom_inv_id_app, h₁]
      simp
    exact isHomLift_comp_comp (hξP c) h₁'
  obtain ⟨s, hs, hsG, hsv⟩ := exists_section_valueEdge hp hH hGp hGM hh' ht' hx₁' hx' hy₁ θ' hθ'
  refine ⟨s, hs, ?_, fun c => ?_⟩
  · ext d z
    obtain ⟨hz, hz'⟩ := hg d z
    exact ((hsG d ⟨_, Or.inl hz⟩).trans (hGg d _ hz)).trans hz'
  · obtain ⟨hval, hend, e', he', heθ⟩ := hsv c
    have hX : valueObj hs (startPart c) = HomotopyCategory.mk (x' c) :=
      congrArg HomotopyCategory.mk hval
    refine ⟨hend, eqToIso hX ≪≫ ξ c, ⟨((congrArg _ hX).trans (hx₀ c)).trans (hx₂ c).symm, ?_⟩, ?_⟩
    · rw [Iso.trans_hom, Functor.map_comp, eqToIso.hom, eqToHom_map]
      exact (congrArg (_ ≫ ·) (hξP c)).trans (eqToHom_trans _ _)
    · have hY : valueObj hs (endPart c) = HomotopyCategory.mk (y c) :=
        congrArg HomotopyCategory.mk hend
      have hu : (h' c).valueHom hs ≍ θ' c :=
        (LanglandsTheory.homMk_heq hval (congrArg _ hend) _ e' he').trans (heq_of_eq heθ)
      rw [← (hr c).valueHom_pullIso hp hs]
      have hθ₀ : θ' c ≫ ((hr c).pullIso hp).hom.app (HomotopyCategory.mk (y c)) =
          (ξ c).hom ≫ θ c := by simp [θ']
      refine (comp_app_heq ((hr c).pullIso hp) hX hY hu).trans ((heq_of_eq hθ₀).trans ?_)
      rw [Iso.trans_hom, eqToIso.hom, Category.assoc]
      exact (eqToHom_comp_heq _ _).symm

end SatakeTheory

end
