import Canon.Lemmas.SatakeTheory.Tori.Localisation.Reading
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.MovedScalars
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.ColourPoints

/-!
# Objects without scalars when scalars are colours

Where there are no scalars, nothing changes when scalars become colours.  So objects without scalars
are only transported to the new label of the module, for example crystals on the bundles.

## Main results

* `SatakeTheory.comp_family_of_plain`: sheaves over operators without scalars.
* `SatakeTheory.isTransportOf_addLabel_of_plain`, `SatakeTheory.isTransportOf_addLabel`: transport to
  the new label.
-/

universe w u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- The points over the parts of equal chains. -/
theorem eqToHom_partPoints_comp {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ}
    {σ τ : ComposableArrows O n} {W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} (h : σ = τ)
    (F : SubOperation π σ ⥤ SubOperation π τ)
    (hF : ∀ x, (F.obj x).first = x.first ∧ (F.obj x).level = x.level ∧ (F.obj x).last = x.last ∧
      (F.obj x).root.val = x.root.val) :
    eqToHom (congrArg (partPoints ω) h) ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap F := by
  subst h
  have e : F = 𝟭 _ := CategoryTheory.Functor.ext (fun x => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hF x
      obtain ⟨a, b, c, _, _, r⟩ := x
      generalize F.obj _ = y at h₁ h₂ h₃ h₄
      obtain ⟨a', b', c', _, _, r'⟩ := y
      obtain rfl : a' = a := h₁
      obtain rfl : b' = b := h₂
      obtain rfl : c' = c := h₃
      obtain rfl : r' = r := Fin.ext h₄
      rfl) fun _ _ _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  rw [e]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  [CharZero k] {d : ColourPoints χ hχ} (hd : ∀ {C : SSet.{u + 1}}
    (f : C ⟶ pullback (nerveMap (KeptOperation.toKept labelPositions)) (globalOperations χ hχ)),
    (∀ z : C _⦋0⦌, ColourScalarOperation.IsPlain (nerveEquiv ((f ≫ pullback.fst _ _).app _ z))) →
      f ≫ d.map = f ≫ pullback.snd _ _)

include hd

omit [CharZero k] in
/-- **Without scalars** sheaves over the operators with a further label are not changed. -/
theorem comp_family_of_plain {K : SSet.{u + 1}} {t : K ⟶ nerve PlainOperator.{u + 1}}
    {y : K ⟶ pullback (nerveMap furtherLabel) (correspondenceFamily.proj (globalOperations χ hχ)
      (globalAlgebras χ hχ) (moduleFamilyProj k))}
    (hy : y ≫ pullback.fst _ _ = t ≫ nerveMap PlainOperator.toHecke) :
    y ≫ d.family = y ≫ pullback.snd _ _ := by
  let p := moduleFamilyProj k
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_)
  let ρ : ComposableArrows PlainOperator.{u + 1} m.unop.len := t.app m z
  let σ := ρ ⋙ PlainOperator.toHecke
  have hσ : (pullback.fst (nerveMap furtherLabel) (correspondenceFamily.proj (globalOperations χ hχ)
      (globalAlgebras χ hχ) p)).app m (y.app m z) = σ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hy m) z
  obtain ⟨⟨τ, s⟩, hx⟩ : ∃ x, (pullback.snd (nerveMap furtherLabel) (correspondenceFamily.proj
    (globalOperations χ hχ) (globalAlgebras χ hχ) p)).app m (y.app m z) = x := ⟨_, rfl⟩
  have hτ := CorrespondenceSimplex.fst_comp p (y.app m z)
  rw [hσ, hx] at hτ
  change σ ⋙ furtherLabel = τ at hτ
  subst hτ
  refine (correspondenceFamily.span_app labelPositions p d.map d.map_operation d.map_base
    (y.app m z) σ hσ s hx).trans (Eq.trans ?_ hx.symm)
  have h : σ ⋙ asColours = σ ⋙ furtherLabel := congrArg (ρ ⋙ ·) toHecke_furtherLabel.symm
  refine CorrespondenceSimplex.ext _ _ _ h (congrArg (· ≫ s.1) ?_)
  refine pullback.hom_ext ((partPoints.span_fst _ _ _ _).trans (eqToHom_partPoints_comp h _
    fun x => ⟨rfl, rfl, rfl, rfl⟩).symm) ((partPoints.span_snd _ _ _ _).trans ?_)
  refine (hd _ fun z => ?_).trans ((pullback.lift_snd _ _ _).trans (eqToHom_partPoints_snd h).symm)
  have e : partPoints.toKept labelPositions σ ≫ pullback.fst _ (globalOperations χ hχ) =
    pullback.fst _ _ ≫ nerveMap _ := pullback.lift_fst _ _ _
  rw [e]
  exact ⟨rfl, rfl⟩

variable
  {T m : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶ (globalAutomorphicFamily χ hχ : SSet)}
  (hT : IsTransportOf (globalAutomorphicFamily.proj χ hχ) toFurtherLabel
    (globalAutomorphicFamily.proj χ hχ) (𝟙 _) T)
  {f : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶
    pullback (nerveMap furtherLabel) (correspondenceFamily.proj (globalOperations χ hχ)
      (globalAlgebras χ hχ) (moduleFamilyProj k))}
  (hf : f ≫ pullback.fst _ _ = globalAutomorphicFamily.proj χ hχ)
  (hf' : f ≫ pullback.snd _ _ = T ≫ (globalAutomorphicFamily χ hχ).ι)
  (hm : m ≫ (globalAutomorphicFamily χ hχ).ι = f ≫ d.family)

include hT hf hf' hm

/-- **Objects without scalars** are transported to the new label. -/
theorem isTransportOf_addLabel_of_plain {K : SSet.{u + 1}} {t : K ⟶ nerve PlainOperator.{u + 1}}
    {b : K ⟶ (globalAutomorphicFamily χ hχ : SSet.{u + 1})}
    (hb : b ≫ globalAutomorphicFamily.proj χ hχ = t ≫ nerveMap PlainOperator.toHecke) :
    IsTransportOf (globalAutomorphicFamily.proj χ hχ)
      (Functor.whiskerRight addLabel PlainOperator.toHecke) t b (b ≫ m) := by
  have h := hT.comp_left b
  have e : b ≫ m = b ≫ T := (cancel_mono (globalAutomorphicFamily χ hχ).ι).1 <| by
    rw [Category.assoc, hm, Category.assoc, ← hf', ← Category.assoc, ← Category.assoc]
    exact comp_family_of_plain hd (by rw [Category.assoc, hf, hb])
  rw [hb, Category.comp_id, ← e] at h
  exact isTransportOf_toFurtherLabel_iff.1 h

/-- **Crystals on the bundles** are transported to the new label. -/
theorem isTransportOf_addLabel : IsTransportOf (globalAutomorphicFamily.proj χ hχ)
    (Functor.whiskerRight addLabel PlainOperator.toHecke)
    (SSet.const (nerveEquiv.symm (PlainOperator.moduleObject 0))) (bunObjects χ hχ)
    (bunObjects χ hχ ≫ m) :=
  isTransportOf_addLabel_of_plain hd hT hf hf' hm ((Category.assoc _ _ _).trans
    ((_ ≫= fibre_ι_comp _ _).trans ((SSet.comp_const _ _).trans ((congrArg SSet.const
      (ComposableArrows.ext₀ rfl)).trans (SSet.const_comp _ _).symm))))

end SatakeTheory

end
