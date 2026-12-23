import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.Union
import Canon.Lemmas.SatakeTheory.Existence.Values.Purity.SupportedGenerators
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TestPushforwards

/-!
# The sheaf of a union of representations

Let a representation of an affine group be the union of a sequence of representations, each with one
map to the next up to scalars.  Its sheaf on the classifying stack is the telescope of their sheaves
along any maps that are not zero.

## Main results

* `MainEquivalence.isRepresentationClass_of_union`: the statement.
* `MainEquivalence.exists_couniversal_colours`: couniversal arrows of sheaves, in the monoidal
  homotopy categories.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick Opposite Simplicial SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack InfinityCat.Operators LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
open InfinityCat.SymmetricMonoidalInfinityCategory

namespace MainEquivalence

/-- Two telescopes are isomorphic if each isomorphism of a term extends to the next term. -/
theorem nonempty_iso_of_telescopes {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCoproducts.{u} C] {E F : ℕ → C} {s : ∀ n, E n ⟶ E (n + 1)} {t : ∀ n, F n ⟶ F (n + 1)}
    {Q R : C} {a : _ ⟶ Q} {b : Q ⟶ _} {a' : _ ⟶ R} {b' : R ⟶ _}
    (hQ : Triangle.mk (telescopeMap.{u} E s) a b ∈ distTriang C)
    (hR : Triangle.mk (telescopeMap.{u} F t) a' b' ∈ distTriang C) (e : E 0 ≅ F 0)
    (he : ∀ n (e : E n ≅ F n), ∃ e' : E (n + 1) ≅ F (n + 1), s n ≫ e'.hom = e.hom ≫ t n) :
    Nonempty (Q ≅ R) := by
  let e' : ∀ n, E n ≅ F n := fun n => Nat.rec e (fun n e => (he n e).choose) n
  have he' (n : ℕ) : s n ≫ (e' (n + 1)).hom = (e' n).hom ≫ t n := (he n (e' n)).choose_spec
  let σ : (∐ fun n : ULift.{u} ℕ => E n.down) ≅ ∐ fun n : ULift.{u} ℕ => F n.down :=
    Sigma.mapIso fun n => e' n.down
  have hσ (n : ULift.{u} ℕ) : Sigma.ι (fun n : ULift.{u} ℕ => E n.down) n ≫ σ.hom =
      (e' n.down).hom ≫ Sigma.ι (fun n : ULift.{u} ℕ => F n.down) n :=
    Sigma.ι_map (fun n : ULift.{u} ℕ => (e' n.down).hom) n
  refine ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ hQ hR σ σ (Sigma.hom_ext _ _ fun n => ?_))⟩
  change _ ≫ telescopeMap.{u} E s ≫ σ.hom = _ ≫ σ.hom ≫ telescopeMap.{u} F t
  rw [reassoc_of% hσ, telescopeMap, telescopeMap, Sigma.ι_desc_assoc, Sigma.ι_desc,
    Preadditive.sub_comp, Preadditive.comp_sub, hσ, Category.assoc, hσ, reassoc_of% he']


variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y Z : Prestack k}

/-- **Couniversal arrows of sheaves** are couniversal in the monoidal homotopy categories. -/
theorem exists_couniversal_colours {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (f : Y ⟶ Z)
    (h : ∃ α : (sheafPullback f).obj (hoObj M) ⟶ Tori.unitSheaf Y,
      ∀ N, Function.Bijective fun φ : N ⟶ hoObj M => (sheafPullback f).map φ ≫ α)
    {T : ColoursQCoh hm Z} (e : toSkeleton T = sheafClass M) :
    ∃ α : (pullbackColourMap hm f).obj T ⟶ MonoidalCategory.tensorUnit _, ∀ N : ColoursQCoh hm Z,
      Function.Bijective fun φ : N ⟶ T => (pullbackColourMap hm f).map φ ≫ α := by
  have : (hoToColours hm Z).IsEquivalence := isEquivalence_underlyingToColours _
  have : (hoToColours hm Y).IsEquivalence := isEquivalence_underlyingToColours _
  rw [← Tori.sheafMap_underlyingPullback] at h
  obtain ⟨α, hα⟩ := h
  let L := hoToColours hm Z
  let L' := hoToColours hm Y
  let κ : L ⋙ pullbackColourMap hm f ≅ hoPullback f ⋙ L' :=
    underlyingToColoursIso (C := qcohMonoidal hm Z) (D := qcohMonoidal hm Y)
      (isSymMonFunctor_pullback hm f)
  let κ' : L.inv ⋙ hoPullback f ≅ pullbackColourMap hm f ⋙ L'.inv :=
    Functor.isoWhiskerLeft L.inv (Functor.isoWhiskerLeft (hoPullback f) L'.asEquivalence.unitIso ≪≫
      Functor.isoWhiskerRight κ.symm L'.inv) ≪≫
        Functor.isoWhiskerRight L.asEquivalence.counitIso (pullbackColourMap hm f ⋙ L'.inv)
  obtain ⟨i⟩ : Nonempty (L.obj (hoObj M) ≅ T) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 e.symm
  let j : L.inv.obj T ≅ hoObj M := L.inv.mapIso i.symm ≪≫ (L.asEquivalence.unitIso.app _).symm
  refine Tori.exists_couniversal_of_square κ' (M := T) (L'.inv.mapIso (colourUnit hm Y) ≪≫
    (L'.asEquivalence.unitIso.app _).symm) (v := (hoPullback f).map j.hom ≫ α) fun N => ?_
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    ((hα N).comp j.homToEquiv.bijective)
  exact (congrArg (· ≫ α) ((hoPullback f).map_comp φ j.hom)).trans (Category.assoc _ _ _)

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {η : classifyingPoints k H ⟶ Z.obj}

/-- **The sheaf of a union of representations** is the telescope of their sheaves, along any maps
that are not zero, if the maps from each to the next are the multiples of the inclusion. -/
theorem isRepresentationClass_of_union (hη : IsClassifyingStack k H η) {Q : Comod.{u, u, u} k H}
    {V : ℕ → Comod.{u, u, u} k H} {q : ∀ n, V n ⟶ Q} (hq : ∀ n, Mono (q n))
    {w : ∀ n, V n ⟶ V (n + 1)} (hw : ∀ n, w n ≫ q (n + 1) = q n)
    (hV : ∀ r : Q, ∃ n, r ∈ LinearMap.range (Comod.Hom.toLinearMap (q n)))
    (hw' : ∀ n (w' : V n ⟶ V (n + 1)), ∃ a : k, w' = a • w n) {E : ℕ → ColoursQCoh hm Z}
    (hE : ∀ n, IsRepresentationClass η (inDegreeZero (V n)) (toSkeleton (E n)))
    {u : ∀ n, E n ⟶ E (n + 1)} (hu : ∀ n, u n ≠ 0) {T : ColoursQCoh hm Z} {a : _ ⟶ T} {b : T ⟶ _}
    (hT : Triangle.mk (telescopeMap.{u} E u) a b ∈ distTriang (ColoursQCoh hm Z)) :
    IsRepresentationClass η (inDegreeZero Q) (toSkeleton T) := by
  obtain ⟨Ψ, hf, hf', hexact, hcop, hclass⟩ := exists_representationColours (hm := hm) hη
  have : Ψ.Additive := additive_of_preservesCoproducts.{u}
  have hepi : Epi (Sigma.desc fun n : ULift.{u} ℕ => q n.down) := by
    refine (Comod.forget k H).epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2 fun r => ?_)
    obtain ⟨n, x, rfl⟩ := hV r
    exact ⟨Comod.Hom.toLinearMap (Sigma.ι (fun n : ULift.{u} ℕ => V n.down) ⟨n⟩) x,
      LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap
        (Sigma.ι_desc (fun n : ULift.{u} ℕ => q n.down) ⟨n⟩)) x⟩
  obtain ⟨p, δ, hp, -⟩ := SatakeTheory.CoarseFunctor.exists_telescopeMap_distinguished V w q hw hepi
    (Θ := Ψ) hexact
  obtain ⟨i⟩ : Nonempty (T ≅ Ψ.obj (Q)) :=
    nonempty_iso_of_telescopes hT hp (hclass _ _ (hE 0)).some.symm fun n e => by
      let e₁ := (hclass _ _ (hE (n + 1))).some
      obtain ⟨w', h'⟩ := Ψ.map_surjective (e.inv ≫ u n ≫ e₁.inv)
      obtain ⟨r, rfl⟩ := hw' n w'
      have hr : r ≠ 0 := fun hr => hu n (by
        rw [hr, zero_smul, Ψ.map_zero] at h'
        simpa using congr(e.hom ≫ $h' ≫ e₁.hom).symm)
      let s : V (n + 1) ≅ V (n + 1) := ⟨r⁻¹ • 𝟙 _, r • 𝟙 _, by simp [hr], by simp [hr]⟩
      refine ⟨e₁.symm ≪≫ Ψ.mapIso s, ?_⟩
      have h₁ : Ψ.map (r • w n) ≫ Ψ.map (r⁻¹ • 𝟙 (V (n + 1))) = Ψ.map (w n) := by
        rw [← Ψ.map_comp]
        simp [hr]
      rw [← h₁, h']
      simp [s]
  obtain ⟨x, hx, -⟩ := exists_isRepresentationClass hη
  obtain ⟨F, hF⟩ := exists_sheafClass_eq (x (inDegreeZero Q))
  have hF' : IsRepresentationClass η (inDegreeZero Q) (sheafClass F) := hF ▸ hx _
  exact (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
    ⟨i ≪≫ (hclass _ ((hoToColours hm Z).obj (hoObj F)) hF').some⟩ :
      toSkeleton T = sheafClass F) ▸ hF'

end MainEquivalence

end
