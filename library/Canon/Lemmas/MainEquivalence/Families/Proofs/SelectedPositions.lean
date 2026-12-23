import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.MainEquivalence.Families.Proofs.HomotopyReadings
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ConstantMonoidal

/-!
# Readings keep selections of positions

A selection of some of the positions of a tuple is an arrow of the base whose arrow in the family is
an identity.  The reading of this identity selects the sheaves at these positions: its sections are
coCartesian everywhere, as they come from one tuple, so it is a strongly cocartesian arrow.

## Main results

* `SatakeTheory.MainEquivalence.isCoCartesianEdge_span_degenerate`: maps of families over a span send
  degenerate edges to coCartesian edges.
* `SatakeTheory.MainEquivalence.isStronglyCocartesian_baseChangeHo`: identities over arrows of the
  base.
* `SatakeTheory.MainEquivalence.isStronglyCocartesian_homotopyReading`: readings keep selections.
-/

universe w u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory.Sections SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Span

variable {O O₁ O₂ : Type w} [Category.{0} O] [Category.{0} O₁] [Category.{0} O₂] {Ψ₁ : O ⥤ O₁}
  {Ψ₂ : O ⥤ O₂} {π₁ : O₁ ⥤ FinPtd.{w}} {π₂ : O₂ ⥤ FinPtd.{w}}
  (ι : PositionEmbedding Ψ₂ (Ψ₁ ⋙ π₁) π₂) {B E W₁ W₂ : SSet.{w}} [Quasicategory B]
  {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B} {ω₂ : W₂ ⟶ nerve (Operation π₂)} {β₂ : W₂ ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}}

omit [Quasicategory B] in
/-- The sections of a degenerate edge are coCartesian. -/
theorem isCoCartesianEdge_app_degenerate (z : (correspondenceFamily ω₁ β₁ p) _⦋0⦌)
    {x : (correspondenceFamily ω₁ β₁ p) _⦋1⦌} (hx : x = (correspondenceFamily ω₁ β₁ p).σ 0 z)
    (e : (partPoints ω₁ x.1) _⦋1⦌) : IsCoCartesianEdge p (x.2.1.app _ e) := by
  subst hx
  exact z.2.2.2 _ (Subsingleton.elim (α := Fin 1) _ _)

/-- **Maps of families over a span send constant tuples to coCartesian edges.** -/
theorem isCoCartesianEdge_span_degenerate (hW₂ : leftFibrations (lift ω₂ β₂))
    (hO₂ : LiftsAlongOutputs ω₂ β₂) (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p)
    (α : pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⟶ W₁)
    (hω : α ≫ ω₁ =
      pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁))
    (hβ : α ≫ β₁ = pullback.snd _ _ ≫ β₂)
    {e : (pullback (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)) _⦋1⦌}
    {z : (correspondenceFamily ω₁ β₁ p) _⦋0⦌}
    (he : (pullback.snd (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)).app _ e =
      (correspondenceFamily ω₁ β₁ p).σ 0 z) :
    IsCoCartesianEdge (correspondenceFamily.proj ω₂ β₂ p)
      ((correspondenceFamily.span ι p α hω hβ).app _ e) := by
  have := quasicategory_tensor_NFin B
  let σ : ComposableArrows O 1 :=
    (pullback.fst (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)).app _ e
  have hσ := CorrespondenceSimplex.fst_comp p e
  obtain ⟨⟨τ, s⟩, hx⟩ : ∃ x, (pullback.snd (nerveMap Ψ₁)
    (correspondenceFamily.proj ω₁ β₁ p)).app _ e = x := ⟨_, rfl⟩
  have hc := isCoCartesianEdge_app_degenerate z (hx.symm.trans he)
  rw [hx] at hσ
  change σ ⋙ Ψ₁ = τ at hσ
  subst hσ
  rw [correspondenceFamily.span_app ι p α hω hβ e σ rfl s hx]
  exact isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW₂ hp hpart)
    (extendsFromEdge_of_coCartesian hW₂ hO₂ hp hpart
      fun x => hc ((partPoints.span ι α hω σ).app _ x))

end Span

section Constant

variable {D D' S : Type u} [Category.{0} D] [Category.{0} D'] [Category.{0} S] {X T : SSet.{u}}
  {κ : D ⥤ S} {κ' : D ⥤ D'} {p : X ⟶ nerve S} (hp : IsCoCartesianFibration p) {q : T ⟶ nerve D'}
  [Quasicategory T] {g : pullback (nerveMap κ) p ⟶ T} (hgq : g ≫ q = pullback.fst _ _ ≫ nerveMap κ')
  (hg : ∀ (e : (pullback (nerveMap κ) p) _⦋1⦌) (v : X _⦋0⦌),
    (pullback.snd (nerveMap κ) p).app _ e = X.σ 0 v → IsCoCartesianEdge q (g.app _ e))

/-- The class of an edge that is degenerate. -/
theorem homMk_eq_eqToHom {X : SSet.{u}} {a b : X _⦋0⦌} (e : Edge a b) {v : X _⦋0⦌}
    (he : e.edge = X.σ 0 v) (h : (HomotopyCategory.mk a : ((truncation 2).obj X).HomotopyCategory) =
      HomotopyCategory.mk b) : HomotopyCategory.homMk e.toTruncated = eqToHom h := by
  obtain rfl : a = v := e.src_eq.symm.trans ((congrArg _ he).trans (δ_comp_σ_succ_apply (i := 0) v))
  obtain rfl : b = a := e.tgt_eq.symm.trans ((congrArg _ he).trans (δ_comp_σ_self_apply (i := 0) a))
  obtain rfl : e = Edge.id b := Edge.ext he
  exact HomotopyCategory.homMk_id _

include hp hgq hg in
/-- **Arrows of the base change that are constant in the family** give strongly cocartesian arrows
if the edges that are constant there go to coCartesian edges. -/
theorem isStronglyCocartesian_mapHo_of_eqToHom {Y Y' : D} {f : Y ⟶ Y'}
    {c d : ((truncation 2).obj (pullback (nerveMap κ) p)).HomotopyCategory} {φ : c ⟶ d}
    (hφ : (indexFunctor (pullback.fst (nerveMap κ) p)).IsHomLift f φ)
    {w : (mapHo (pullback.snd (nerveMap κ) p)).obj c = (mapHo (pullback.snd _ _)).obj d}
    (hw : (mapHo (pullback.snd (nerveMap κ) p)).map φ = eqToHom w) :
    (indexFunctor q).IsStronglyCocartesian (κ'.map f) ((mapHo g).map φ) := by
  have H := isPullbackFunctor_baseChange κ hp
  obtain ⟨a, rfl⟩ : ∃ a : (pullback (nerveMap κ) p) _⦋0⦌, HomotopyCategory.mk a = c :=
    HomotopyCategory.mk_surjective c
  obtain ⟨b, rfl⟩ : ∃ b : (pullback (nerveMap κ) p) _⦋0⦌, HomotopyCategory.mk b = d :=
    HomotopyCategory.mk_surjective d
  obtain rfl := IsHomLift.domain_eq (indexFunctor (pullback.fst (nerveMap κ) p)) f φ
  obtain rfl := IsHomLift.codomain_eq (indexFunctor (pullback.fst (nerveMap κ) p)) f φ
  have w' : (pullback.snd (nerveMap κ) p).app (op ⦋0⦌) a =
      (pullback.snd (nerveMap κ) p).app (op ⦋0⦌) b :=
    congrArg (fun x : ((truncation 2).obj X).HomotopyCategory => x.as.as) w
  have hs₀ := δ_comp_σ_succ_apply (i := 0) ((pullback.snd (nerveMap κ) p).app (op ⦋0⦌) a)
  have ht₀ := δ_comp_σ_self_apply (i := 0) ((pullback.snd (nerveMap κ) p).app (op ⦋0⦌) a)
  let E₀ : Edge ((pullback.snd (nerveMap κ) p).app (op ⦋0⦌) a)
    ((pullback.snd (nerveMap κ) p).app (op ⦋0⦌) b) := Edge.mk (X.σ 0 _) hs₀ (ht₀.trans w')
  have hE₀ := homMk_eq_eqToHom E₀ rfl w
  have hκ : (nerveMap κ).app (op ⦋1⦌) (nerve.edgeMk f).edge = p.app _ E₀.edge := by
    have h : (indexFunctor p).IsHomLift (κ.map f) (HomotopyCategory.homMk E₀.toTruncated) := by
      rw [hE₀]
      exact hw ▸ H.isHomLift_map f φ hφ
    refine (CategoryTheory.nerveMap_app_mk₁ κ f).trans ((congrArg ComposableArrows.arrowEquiv.symm
      (arrowMk_eq_of_isHomLift (indexFunctor p) (κ.map f)
        (HomotopyCategory.homMk E₀.toTruncated)).symm).trans ?_)
    exact (congrArg ComposableArrows.mk₁ (indexFunctor_map p E₀)).trans (mk₁_arrowBelow p E₀)
  obtain ⟨e, he₁, he₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (nerveMap κ) p)
    (nerve.edgeMk f).edge E₀.edge hκ
  have hs : (pullback (nerveMap κ) p).δ 1 e = a := by
    refine pullback_simplex_ext ?_ ?_
    · rw [δ_naturality_apply, he₁]
      exact (nerve.edgeMk f).src_eq.trans (nerveEquiv.symm_apply_apply _)
    · rw [δ_naturality_apply, he₂]
      exact hs₀
  have ht : (pullback (nerveMap κ) p).δ 0 e = b := by
    refine pullback_simplex_ext ?_ ?_
    · rw [δ_naturality_apply, he₁]
      exact (nerve.edgeMk f).tgt_eq.trans (nerveEquiv.symm_apply_apply _)
    · rw [δ_naturality_apply, he₂]
      exact ht₀.trans w'
  let E : Edge a b := Edge.mk e hs ht
  have hE : φ = HomotopyCategory.homMk E.toTruncated :=
    H.hom_ext f hφ (isHomLift_homMk _ E f he₁) (hw.trans (homMk_eq_eqToHom (E.map _) he₂ w).symm)
  rw [hE]
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk (e := E.map g) (hg e _ he₂) (κ'.map f) ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hgq (op ⦋1⦌)) e
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, he₁] at h
  exact h.trans (CategoryTheory.nerveMap_app_mk₁ κ' f)

include hp hgq hg in
/-- **Identities over arrows of the base** give strongly cocartesian arrows. -/
theorem isStronglyCocartesian_baseChangeHo {x : ((truncation 2).obj X).HomotopyCategory} {Y Y' : D}
    (f : Y ⟶ Y') (h : (indexFunctor p).obj x = κ.obj Y) (h' : (indexFunctor p).obj x = κ.obj Y')
    (e : (indexFunctor p).IsHomLift (κ.map f) (𝟙 x)) :
    (indexFunctor q).IsStronglyCocartesian (κ'.map f) ((baseChangeHo κ hp ⋙ mapHo g).map
      (⟨f, 𝟙 x, e⟩ : (⟨Y, x, h⟩ : BaseChange κ (indexFunctor p)) ⟶ ⟨Y', x, h'⟩)) := by
  let φ : (⟨Y, x, h⟩ : BaseChange κ (indexFunctor p)) ⟶ ⟨Y', x, h'⟩ := ⟨f, 𝟙 x, e⟩
  refine isStronglyCocartesian_mapHo_of_eqToHom hp hgq hg
    (isHomLift_of_comp_eq (baseChangeHo_comp_index κ hp) φ) (w := ?_) ?_
  · exact (Functor.congr_obj (baseChangeHo_comp_mapHo κ hp) ⟨Y, x, h⟩).trans
      (Functor.congr_obj (baseChangeHo_comp_mapHo κ hp) ⟨Y', x, h'⟩).symm
  · exact (Functor.congr_hom (baseChangeHo_comp_mapHo κ hp) φ).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))

end Constant

section Reading

variable {k : Type u} [CommRing k] [Algebra ℚ k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {C Q : Type (u + 1)} [Category.{u} C] [Category.{u} Q]
  {p : C ⥤ Operation π × CommAlgCat.{u} k} {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ C} (hF : F ⋙ p = q) {A : SSet.{u + 1}} {α : A ⟶ nerve O} (hα : IsCoCartesianFibration α)
  (m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
    (moduleFamilyProj k)) (hm : m ≫ correspondenceFamily.proj _ _ _ = α) {ρ : Operation π}

/-- **Readings keep selections**: the reading of an identity over a selection of positions selects
the sheaves at these positions. -/
theorem isStronglyCocartesian_homotopyReading {x : ((truncation 2).obj A).HomotopyCategory}
    {Y Y' : RootTuple ρ} (f : Y ⟶ Y') (h : (indexFunctor α).obj x = (RootTuple.operator ρ).obj Y)
    (h' : (indexFunctor α).obj x = (RootTuple.operator ρ).obj Y')
    (e : (indexFunctor α).IsHomLift ((RootTuple.operator ρ).map f) (𝟙 x)) :
    (homotopyIndex (constantFamily.proj _ _)).IsStronglyCocartesian ((RootTuple.part ρ).map f)
      ((homotopyReading (hlift := hlift) (hfac := hfac) hc hF hα m hm ρ).map
        (⟨f, 𝟙 x, e⟩ : (⟨Y, x, h⟩ : BaseChange _ _) ⟶ ⟨Y', x, h'⟩)) := by
  have := quasicategory_dgAlgebra k
  have hb := Prestack.leftFibrations_dgPointsAlgebra (imagedPrestack q hlift hfac ρ).deRham
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hp := (isCoCartesianFamily_moduleFamilyProj k).1
  have hS := (isSymmetricMonoidal_constantFamily hb hp hpart).1
  have := hS.1
  have := quasicategory_of_innerFibration (constantFamily.proj (Prestack.dgPoints.algebra
    (imagedPrestack q hlift hfac ρ).deRham) (moduleFamilyProj k))
  let ℓ := pullback.lift (pullback.fst (nerveMap (RootTuple.operator ρ)) α)
    (pullback.snd (nerveMap (RootTuple.operator ρ)) α ≫ m) (familyMap_condition m hm _)
  refine isStronglyCocartesian_baseChangeHo (κ' := RootTuple.part ρ) (q := constantFamily.proj _ _)
    hα (g := ℓ ≫ imagedReading hc hF ρ) ?_ (fun e v he => ?_) f h h' e
  · refine (Category.assoc _ _ _).trans ((congrArg (ℓ ≫ ·)
      (correspondenceFamily.span_proj _ _ _ _ _)).trans ?_)
    exact pullback.lift_fst_assoc _ _ _ _
  · have hℓ : ℓ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ m := pullback.lift_snd _ _ _
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hℓ (op ⦋1⦌)) e
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, he, σ_naturality_apply] at h₁
    exact isCoCartesianEdge_span_degenerate (RootTuple.positions ρ)
      (leftFibrations_constantOperations hb) (fun _ θ _ =>
        liftsBackwardsAlong_constantOperations (fun _ => True) θ fun _ => trivial) hp hpart
        (rootTuplePoints (imagedFamily hc hF ρ)) (rootTuplePoints_operation _)
          (rootTuplePoints_base _) h₁

end Reading

end SatakeTheory.MainEquivalence

end
