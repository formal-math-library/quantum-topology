import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadArrows
import Canon.Lemmas.MainEquivalence.Families.UniversalRootReadings
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanColimits

/-!
# Readings over a tuple with one position

Over a tuple a family on correspondences consists of sections, and the map of families over a span
restricts them along a map of points.  It is an equivalence there if sections descend along this
map.  For the points over the identity of the only position of a tuple this is so if sections
descend along the points at the identity itself.

## Main results

* `SatakeTheory.MainEquivalence.exists_isEquivalence_span`: maps of families over a tuple.
* `SatakeTheory.MainEquivalence.descends_rootTuplePoints`: descent to the points over the identity.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair LanglandsTheory.Sections
open SatakeTheory.CoarseFunctor (constantOperations)
open LanglandsSpectral (constantChain vertexBase vertexSections toFamily toFibre tupleFibre
  operationPoints operationPoints.base)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Span

variable {O O₁ O₂ : Type w} [Category.{0} O] [Category.{0} O₁] [Category.{0} O₂] {Ψ₁ : O ⥤ O₁}
  {Ψ₂ : O ⥤ O₂} {π₁ : O₁ ⥤ FinPtd.{w}} {π₂ : O₂ ⥤ FinPtd.{w}}
  (ι : PositionEmbedding Ψ₂ (Ψ₁ ⋙ π₁) π₂) {B E W₁ W₂ : SSet.{w}}
  {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B} {ω₂ : W₂ ⟶ nerve (Operation π₂)} {β₂ : W₂ ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} (α : pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⟶ W₁)
  (hω : α ≫ ω₁ = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁))
  (hβ : α ≫ β₁ = pullback.snd _ _ ≫ β₂) (σ₀ : ComposableArrows O 0)

/-- **The map of families over a span is an equivalence over a tuple** if sections descend along the
map of points. -/
theorem exists_isEquivalence_span [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)
    (h₁ : InnerFibration (correspondenceFamily.proj ω₁ β₁ p))
    (h₂ : InnerFibration (correspondenceFamily.proj ω₂ β₂ p))
    (h : Descends p (vertexBase ω₁ β₁ (σ₀ ⋙ Ψ₁)) (spanPoints ι α hω σ₀))
    (v : (SSet.const (σ₀ : (nerve O) _⦋0⦌) : tupleFibre ω₁ β₁ p (σ₀ ⋙ Ψ₁) ⟶ _) ≫ nerveMap Ψ₁ =
      (fibre (correspondenceFamily.proj ω₁ β₁ p) (σ₀ ⋙ Ψ₁)).ι ≫ correspondenceFamily.proj ω₁ β₁ p) :
    ∃ e : tupleFibre ω₁ β₁ p (σ₀ ⋙ Ψ₁) ⟶ tupleFibre ω₂ β₂ p (σ₀ ⋙ Ψ₂),
      e ≫ (fibre (correspondenceFamily.proj ω₂ β₂ p) (σ₀ ⋙ Ψ₂)).ι =
        pullback.lift _ _ v ≫ correspondenceFamily.span ι p α hω hβ ∧ IsEquivalence e := by
  have hr : (pullback.lift _ _ v ≫ correspondenceFamily.span ι p α hω hβ) ≫
      correspondenceFamily.proj ω₂ β₂ p = SSet.const (σ₀ ⋙ Ψ₂ : ComposableArrows O₂ 0) :=
    (Category.assoc _ _ _).trans ((congrArg (pullback.lift _ _ v ≫ ·)
      (correspondenceFamily.span_proj ι p α hω hβ)).trans (pullback.lift_fst_assoc _ _ v _))
  refine ⟨Subcomplex.lift _ (range_le_fibre _ _ _ hr), Subcomplex.lift_ι _ _, ?_⟩
  have : Quasicategory (tupleFibre ω₁ β₁ p (σ₀ ⋙ Ψ₁)) := quasicategory_fibre _ _
  have : Quasicategory (tupleFibre ω₂ β₂ p (σ₀ ⋙ Ψ₂)) := quasicategory_fibre _ _
  have w : (SSet.const (σ₀ : (nerve O) _⦋0⦌) : vertexSections ω₁ β₁ p (σ₀ ⋙ Ψ₁) ⟶ _) ≫
      nerveMap Ψ₁ = toFamily ω₁ β₁ p (σ₀ ⋙ Ψ₁) ≫ correspondenceFamily.proj ω₁ β₁ p := by
    ext ⟨⟨n⟩⟩ x
    rfl
  have := quasicategory_sectionsOver hp.1 (vertexBase ω₂ β₂ (σ₀ ⋙ Ψ₂))
  refine (LanglandsTheory.LevelFibre.isEquivalence_toFibre ω₁ β₁ p (σ₀ ⋙ Ψ₁) hp).of_comp_left ?_
  have key : toFibre ω₁ β₁ p (σ₀ ⋙ Ψ₁) ≫ Subcomplex.lift _ (range_le_fibre _ _ _ hr) =
      restriction p (spanPoints ι α hω σ₀) (spanPoints_base ι α hω hβ σ₀) ≫
        toFibre ω₂ β₂ p (σ₀ ⋙ Ψ₂) := by
    refine (cancel_mono (fibre (correspondenceFamily.proj ω₂ β₂ p) (σ₀ ⋙ Ψ₂)).ι).1 ?_
    refine Eq.trans ?_ ((restriction_toFamily ι p α hω hβ σ₀ w).symm.trans
      ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _).symm).trans (Category.assoc _ _ _).symm))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ v)).trans
        (pullback.lift_fst _ _ w).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ v)).trans
        (pullback.lift_snd _ _ w).symm)
  exact key ▸ ((descends_iff_isEquivalence _).1 h).comp
    (LanglandsTheory.LevelFibre.isEquivalence_toFibre ω₂ β₂ p (σ₀ ⋙ Ψ₂) hp)

end Span

section Points

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B W K : SSet.{w}}

/-- The points over a tuple with one position are those over its identity. -/
theorem exists_isIso_identityPoints (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) {X : O}
    {r : Fin (π.obj X).card} (hr : ∀ s, s = r) {s : ComposableArrows O 0}
    (hs : s = ComposableArrows.mk₀ X) :
    ∃ i : partPoints ω (constantChain s 0) ⟶ operationPoints ω (Operation.identity X r),
      IsIso i ∧ i ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        i ≫ lift (operationPoints.base ω β _) (SSet.const (NFin.pt 1)) = vertexBase ω β s := by
  subst hs
  exact ⟨partPoints.toIdentity hr ω 0, LanglandsTheory.LevelFibre.isIso_toIdentity hr ω,
    pullback.lift_snd _ _ _, (congrArg (· ≫ _) (Category.comp_id _)).symm.trans
      (LanglandsTheory.LevelFibre.toIdentity_comp_base hr ω β _ (𝟙 _) (Category.id_comp _))⟩

/-- The points of a space over one operation of tuples of sections. -/
theorem isIso_constantPoints (ρ : Operation (𝟭 FinPtd.{w})) :
    IsIso (pullback.snd _ _ ≫ snd _ _ : operationPoints (constantOperations K) ρ ⟶ K) := by
  let j : operationPoints (constantOperations K) ρ ⟶ K := pullback.snd _ _ ≫ snd _ _
  refine ⟨pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (lift (SSet.const _) (𝟙 K))
    ((SSet.comp_const _ _).trans (lift_fst _ _).symm), ?_, ?_⟩
  · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    refine (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Eq.trans ?_ (Category.id_comp _).symm))
    exact CartesianMonoidalCategory.hom_ext _ _ ((Category.assoc _ _ _).trans
      ((congrArg (j ≫ ·) (lift_fst _ _)).trans ((SSet.comp_const _ _).trans
        ((SSet.comp_const _ _).symm.trans pullback.condition)))) ((Category.assoc _ _ _).trans
          ((congrArg (j ≫ ·) (lift_snd _ _)).trans (Category.comp_id _)))
  · exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_snd _ _)

variable {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {a : K ⟶ B} {ρ : Operation π}

/-- The chosen position of the output is its only one. -/
theorem exists_position_output (ρ : Operation π) :
    ∃ r : Fin ((RootTuple.part ρ).obj (RootTuple.output ρ)).card, ∀ s, s = r := by
  let y : PartTuple π := PartTuple.ofSet ρ.tgt {ρ.root}
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (mt (PartTuple.select_ofSet (F := π)
    (s := {ρ.root}) (i := ρ.root)).1 (not_not.2 rfl))
  exact ⟨j, fun s => y.strictMono.injective ((PartTuple.position_mem_ofSet (s := {ρ.root}) s).trans
    (y.select_eq_some.1 hj).symm)⟩

/-- Over the identity of a position there is only the identity. -/
theorem toUnder_eq {t : O} {r : Fin (π.obj t).card} (hr : ∀ s, s = r)
    {r' : Fin ((RootTuple.part (Operation.identity t r)).obj (RootTuple.output _)).card}
    (hr' : ∀ s, s = r') :
    SubOperation.toKeptOperation (RootTuple.positions (Operation.identity t r))
      (constantChain (ComposableArrows.mk₀ (RootTuple.output _)) 0) ⋙ RootTuple.toUnder _ =
        (Functor.const _).obj (Under.mk (𝟙 _)) := by
  have key : ∀ {r'' : Fin (π.obj t).card} (_ : r'' = r) (g : Operation.identity t r ⟶
      (⟨t, t, 𝟙 t, r''⟩ : Operation π)), g.pre = 𝟙 t → g.post = 𝟙 t →
        Under.mk g = Under.mk (𝟙 (Operation.identity t r)) := by
    rintro _ rfl g h₁ h₂
    exact congrArg Under.mk (Operation.Hom.ext h₁ h₂)
  have hi : ∀ {a b : Under (Operation.identity t r)} (_ : a = b), HEq (𝟙 a) (𝟙 b) := by
    rintro _ _ rfl
    rfl
  refine CategoryTheory.Functor.hext (fun x => key (hr _) _ rfl rfl) fun x y f => ?_
  have e : x = y := by
    clear f
    obtain ⟨f, l, t, h, h', s⟩ := x
    obtain ⟨f', l', t', g, g', s'⟩ := y
    obtain rfl := Subsingleton.elim (α := Fin 1) f f'
    obtain rfl := Subsingleton.elim (α := Fin 1) l l'
    obtain rfl := Subsingleton.elim (α := Fin 1) t t'
    obtain rfl := (hr' s).trans (hr' s').symm
    rfl
  subst e
  obtain rfl := Subsingleton.elim (α := SubOperation.Hom _ _) f (𝟙 x)
  exact (heq_of_eq (CategoryTheory.Functor.map_id _ _)).trans (hi (key (hr _) _ rfl rfl))

/-- **Sections descend to the points over a tuple with one position.** -/
theorem descends_rootTuplePoints {E : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} (hp : InnerFibration p)
    {t : O} {r : Fin (π.obj t).card} (hr : ∀ s, s = r)
    (P : UnderFamily ω β a (Operation.identity t r))
    (h : Descends p (lift (operationPoints.base ω β _) (SSet.const (NFin.pt 1)))
      (underPoint P (Under.mk (𝟙 _)))) :
    Descends p (vertexBase ω β (ComposableArrows.mk₀ (RootTuple.output (Operation.identity t r)) ⋙
      RootTuple.operator _)) (spanPoints (RootTuple.positions _) (rootTuplePoints P)
        (rootTuplePoints_operation P) (ComposableArrows.mk₀ (RootTuple.output _))) := by
  obtain ⟨i₁, h₁, h₁', hb₁⟩ := exists_isIso_identityPoints ω β hr
    (s := ComposableArrows.mk₀ (RootTuple.output (Operation.identity t r)) ⋙ RootTuple.operator _)
      (ComposableArrows.ext₀ rfl)
  obtain ⟨r₂, hr₂⟩ := exists_position_output (Operation.identity t r)
  obtain ⟨i₂, h₂, h₂', -⟩ := exists_isIso_identityPoints (constantOperations K)
    (snd _ _ ≫ a) hr₂ (s := ComposableArrows.mk₀ (RootTuple.output (Operation.identity t r)) ⋙
      RootTuple.part _) (ComposableArrows.ext₀ rfl)
  have := isIso_constantPoints (K := K) (Operation.identity (π := 𝟭 FinPtd.{w}) _ r₂)
  rw [← hb₁]
  refine (descends_of_isIso hp i₁).of_comp_left ?_
  have key : spanPoints (RootTuple.positions _) (rootTuplePoints P) (rootTuplePoints_operation P)
      (ComposableArrows.mk₀ (RootTuple.output _)) ≫ i₁ =
        (i₂ ≫ pullback.snd _ _ ≫ snd _ _) ≫ underPoint P (Under.mk (𝟙 _)) := by
    refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁').trans
      ((partPoints.span_snd _ _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.path) ?_).trans
      (Category.assoc _ _ _))
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans ?_)
      refine (pullback.lift_snd_assoc _ _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (lift_fst _ _)).trans (Category.comp_id _))).symm)
      exact (congrArg (· ≫ snd _ _) h₂').symm.trans (Category.assoc _ _ _)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ?_)
      refine (pullback.lift_fst_assoc _ _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (lift_snd _ _))).symm)
      exact (Category.assoc _ _ _).trans (congrArg (fun F => pullback.fst _ _ ≫ nerveMap F)
        (toUnder_eq hr hr₂))
  rw [key]
  exact h.comp (descends_of_isIso hp _)

end Points

end SatakeTheory.MainEquivalence

end
