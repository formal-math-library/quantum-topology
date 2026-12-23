import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Product
import Canon.Other.Proofs.Lemmas.Category.SplitSimpleFamily.Extension
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# Deligne–Kelly products of ind-completions of finite semisimple categories

Let `M`, `N` and `P` be ind-completions of finite semisimple categories with split families of
simple objects indexed by `ι`, `κ` and `ι × κ`. There is a bifunctor from `M` and `N` to `P`,
linear and cocontinuous in each variable, carrying each pair of simples to the simple with the
paired index, and every such bifunctor exhibits `P` as the Deligne–Kelly product of `M` and `N`.
Over an
algebraically closed field this gives the product of any two of them, with `ι`-indexed families of
objects of `N` as the underlying category.
-/

universe w v u u' u''

namespace Canon

open CategoryTheory Limits

variable {k : Type w} [Field k]

attribute [local instance] Cardinal.fact_isRegular_aleph0 in
variable (k) in
/-- The ind-completion of a finite semisimple category is locally finitely presentable. -/
theorem IsIndFiniteSemisimple.isLocallyFinitelyPresentable {M : Type u} [Category.{v} M]
    [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M] :
    IsLocallyFinitelyPresentable.{v} M := by
  have := hasCoproducts (k := k) (M := M)
  have := hasColimits k (M := M)
  have := finite_simpleClass (k := k) (M := M)
  let P : ObjectProperty M := ObjectProperty.ofObj fun s : SimpleClass M ↦ s.rep
  have : ObjectProperty.Small.{v} P := inferInstance
  refine (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator M _).2
    ⟨P, inferInstance, ?_, ?_⟩
  · have hP : ∀ S : M, Simple S → ∃ G, P G ∧ Nonempty (G ≅ S) := fun S _ ↦
      ⟨_, ⟨SimpleClass.mk S⟩, nonempty_iso_rep S⟩
    refine ObjectProperty.isStrongGenerator_iff.2 ⟨fun X Y f g h ↦ ?_, fun X Y i _ h ↦ ?_⟩
    · obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) X
      rw [← cancel_epi a.hom]
      refine Cofan.IsColimit.hom_ext hc _ _ fun b ↦ ?_
      obtain ⟨G, hG, ⟨e⟩⟩ := hP _ (hS b)
      rw [← cancel_epi e.hom]
      simpa using h G hG (e.hom ≫ c.inj b ≫ a.hom)
    · refine isIso_of_bijective_simple k i fun S hS ↦
        ⟨fun g g' e ↦ (cancel_mono i).1 e, fun g ↦ ?_⟩
      obtain ⟨G, hG, ⟨e⟩⟩ := hP S hS
      obtain ⟨l, hl⟩ := h G hG (e.hom ≫ g)
      exact ⟨e.inv ≫ l, by simp [show l ≫ i = e.hom ≫ g from hl]⟩
  · rintro _ ⟨s⟩
    exact isFinitelyPresentable_simple (k := k) _ inferInstance

variable (k) in
/-- The ind-completion of a finite semisimple category is locally presentable. -/
theorem IsIndFiniteSemisimple.isLocallyPresentable {M : Type u} [Category.{v} M] [Abelian M]
    [Linear k M] [IsIndFiniteSemisimple k M] : IsLocallyPresentable.{v} M :=
  ⟨_, Cardinal.fact_isRegular_aleph0, isLocallyFinitelyPresentable k⟩

namespace IsSplitSimpleFamily

variable {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M]
  {N : Type u'} [Category.{v} N] [Abelian N] [Linear k N] [IsIndFiniteSemisimple k N]
  {ι κ : Type} {r : ι → M} {s : κ → N}
  (hr : IsSplitSimpleFamily k r) (hs : IsSplitSimpleFamily k s)

section

variable {L : Type u''} [Category.{v} L] [Preadditive L] [Linear k L] {B B' : M ⥤ N ⥤ L}
  (hB : IsCocontinuousBilinear k B) (hB' : IsCocontinuousBilinear k B')

include hr hs hB

/-- Transformations of bifunctors cocontinuous in each variable agree if they agree at all pairs
of simples. -/
theorem bilinear_natTrans_ext {η η' : B ⟶ B'}
    (h : ∀ i j, (η.app (r i)).app (s j) = (η'.app (r i)).app (s j)) : η = η' := by
  refine NatTrans.ext (funext fun X ↦ hs.natTrans_ext (hB.cocontinuousLinear_left X) fun j ↦ ?_)
  have := hr.natTrans_ext (hB.cocontinuousLinear_right (s j))
    (η := ((flipFunctor M N L).map η).app (s j)) (η' := ((flipFunctor M N L).map η').app (s j))
    fun i ↦ h i j
  exact congrArg (fun t : B.flip.obj (s j) ⟶ B'.flip.obj (s j) ↦ t.app X) this

include hB' in
/-- Isomorphisms between the values at all pairs of simples extend to an isomorphism of bifunctors
cocontinuous in each variable. -/
theorem exists_bilinear_iso (e : ∀ i j, (B.obj (r i)).obj (s j) ≅ (B'.obj (r i)).obj (s j)) :
    Nonempty (B ≅ B') := by
  choose α hα using fun j ↦ hr.exists_natIso (hB.cocontinuousLinear_right (s j))
    (hB'.cocontinuousLinear_right (s j)) fun i ↦ e i j
  choose β hβ using fun X ↦ hs.exists_natIso (hB.cocontinuousLinear_left X)
    (hB'.cocontinuousLinear_left X) fun j ↦ (α j).app X
  refine ⟨NatIso.ofComponents β fun {X X'} m ↦ ?_⟩
  refine hs.natTrans_ext (hB.cocontinuousLinear_left X) fun j ↦ ?_
  simp only [NatTrans.comp_app, hβ, Iso.app_hom]
  exact (α j).hom.naturality m

end

include hr hs

/-- A bifunctor, linear and cocontinuous in each variable, which carries the pairs of simples to
the members of a split family of the target, one each, exhibits the target as the Deligne–Kelly
product. -/
theorem isDeligneKellyProduct {P : Type u''} [Category.{v} P] [Abelian P] [Linear k P]
    [IsIndFiniteSemisimple k P] {p : ι × κ → P} (hp : IsSplitSimpleFamily k p) {B : M ⥤ N ⥤ P}
    (hB : IsCocontinuousBilinear k B) (e : ∀ i j, (B.obj (r i)).obj (s j) ≅ p (i, j)) :
    IsDeligneKellyProduct k B := by
  refine ⟨IsIndFiniteSemisimple.isLocallyPresentable k, hB, fun L _ _ _ _ ↦ ?_⟩
  obtain ⟨c, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} L
  have : HasColimitsOfSize.{v, v} L := IsCardinalLocallyPresentable.toHasColimitsOfSize c
  let Φ := hB.postcomp k L
  have hfaith : Φ.Faithful := ⟨fun {G G'} η η' h ↦
    InducedCategory.hom_ext (hp.natTrans_ext G.property fun a ↦ by
      have h' : (η.hom).app ((B.obj (r a.1)).obj (s a.2)) =
          (η'.hom).app ((B.obj (r a.1)).obj (s a.2)) :=
        congrArg (fun t : Φ.obj G ⟶ Φ.obj G' ↦ (t.hom.app (r a.1)).app (s a.2)) h
      rw [← cancel_epi (G.obj.map (e a.1 a.2).hom), η.hom.naturality, η'.hom.naturality, h'])⟩
  have hfull : Φ.Full := ⟨fun {G G'} τ ↦ by
    obtain ⟨η, hη, -⟩ := hp.existsUnique_natTrans G.property G'.property fun a ↦
      G.obj.map (e a.1 a.2).inv ≫ (τ.hom.app (r a.1)).app (s a.2) ≫
        G'.obj.map (e a.1 a.2).hom
    refine ⟨⟨η⟩, InducedCategory.hom_ext
      (hr.bilinear_natTrans_ext hs (Φ.obj G).property fun i j ↦ ?_)⟩
    refine (cancel_mono (G'.obj.map (e i j).hom)).1 ?_
    refine (η.naturality (e i j).hom).symm.trans ?_
    rw [hη, ← G.obj.map_comp_assoc, Iso.hom_inv_id, G.obj.map_id, Category.id_comp]
    rfl⟩
  have hsurj : Φ.EssSurj := ⟨fun B' ↦ by
    obtain ⟨F, hF, hFe⟩ := hp.exists_cocontinuousLinear (L := L)
      fun a ↦ (B'.obj.obj (r a.1)).obj (s a.2)
    obtain ⟨E⟩ := hr.exists_bilinear_iso hs (Φ.obj ⟨F, hF⟩).property B'.property fun i j ↦
      F.mapIso (e i j) ≪≫ (hFe (i, j)).some
    exact ⟨⟨F, hF⟩, ⟨ObjectProperty.isoMk _ E⟩⟩⟩
  have : Φ.IsEquivalence := { }
  exact inferInstanceAs Φ.asEquivalence.core.functor.IsEquivalence

/-- There is a bifunctor, linear and cocontinuous in each variable, carrying the pairs of simples
to any prescribed objects of a category with colimits. -/
theorem exists_bilinear {P : Type u''} [Category.{v} P] [Preadditive P] [Linear k P]
    [HasColimitsOfSize.{v, v} P] (p : ι × κ → P) :
    ∃ B : M ⥤ N ⥤ P, IsCocontinuousBilinear k B ∧
      ∀ i j, Nonempty ((B.obj (r i)).obj (s j) ≅ p (i, j)) := by
  choose G hG hGe using fun j ↦ hr.exists_cocontinuousLinear (L := P) fun i ↦ p (i, j)
  choose H hH hHe using fun X ↦ hs.exists_cocontinuousLinear (L := P) fun j ↦ (G j).obj X
  let ε : ∀ X j, (H X).obj (s j) ≅ (G j).obj X := fun X j ↦ (hHe X j).some
  choose τ hτ using fun (X X' : M) (m : X ⟶ X') ↦ (hs.existsUnique_natTrans (hH X) (hH X')
    fun j ↦ (ε X j).hom ≫ (G j).map m ≫ (ε X' j).inv).exists
  let B : M ⥤ N ⥤ P :=
    { obj := H
      map := fun {X X'} m ↦ τ X X' m
      map_id := fun X ↦ hs.natTrans_ext (hH X) fun j ↦ by simp [hτ]
      map_comp := fun m m' ↦ hs.natTrans_ext (hH _) fun j ↦ by simp [hτ] }
  have hB : ∀ {X X' : M} (m : X ⟶ X') j,
      (B.map m).app (s j) = (ε X j).hom ≫ (G j).map m ≫ (ε X' j).inv := fun m j ↦ hτ _ _ m j
  have hflip : ∀ Y : N, IsCocontinuousLinear k (B.flip.obj Y) := fun Y ↦ by
    have hadd : (B.flip.obj Y).Additive := ⟨fun {X X' m m'} ↦ congrArg (fun t ↦ t.app Y)
      (show B.map (m + m') = B.map m + B.map m' from hs.natTrans_ext (hH X) fun j ↦ by
        have := (hG j).additive
        simp [hB])⟩
    have hlin : (B.flip.obj Y).Linear k := ⟨fun {X X'} m c ↦ congrArg (fun t ↦ t.app Y)
      (show B.map (c • m) = c • B.map m from hs.natTrans_ext (hH X) fun j ↦ by
        have := (hG j).additive
        have := (hG j).linear
        simp [hB])⟩
    refine hr.isCocontinuousLinear_of_existsUnique_desc _ fun X Z φ ↦ ?_
    have key : ∀ j (y : s j ⟶ Y), ∃! χ : (G j).obj X ⟶ Z,
        ∀ i (g : r i ⟶ X), (G j).map g ≫ χ = (ε (r i) j).inv ≫ (H (r i)).map y ≫ φ i g :=
      fun j y ↦ hr.existsUnique_desc (hG j) X Z fun i ↦
        Linear.leftComp k Z ((ε (r i) j).inv ≫ (H (r i)).map y) ∘ₗ φ i |>.copy
          (fun g ↦ (ε (r i) j).inv ≫ (H (r i)).map y ≫ φ i g)
          (funext fun g ↦ (Category.assoc _ _ _).symm)
    choose χ hχ hχu using key
    let ψ : ∀ j, (s j ⟶ Y) →ₗ[k] ((H X).obj (s j) ⟶ Z) := fun j ↦
      { toFun := fun y ↦ (ε X j).hom ≫ χ j y
        map_add' := fun y y' ↦ by
          rw [← Preadditive.comp_add]
          congr 1
          refine hr.hom_ext (hG j) fun i g ↦ ?_
          have := (hH (r i)).additive
          simp [hχ]
        map_smul' := fun c y ↦ by
          rw [RingHom.id_apply, ← Linear.comp_smul]
          congr 1
          refine hr.hom_ext (hG j) fun i g ↦ ?_
          have := (hH (r i)).additive
          have := (hH (r i)).linear
          simp [hχ] }
    obtain ⟨h, hh, hhu⟩ := hs.existsUnique_desc (hH X) Y Z ψ
    refine ⟨h, fun i g ↦ hs.hom_ext (hH (r i)) fun j y ↦ ?_,
      fun h' hh' ↦ hhu h' fun j y ↦ ?_⟩
    · change (H (r i)).map y ≫ (B.map g).app Y ≫ h = _
      rw [← Category.assoc, (B.map g).naturality, Category.assoc]
      change (B.map g).app (s j) ≫ (H X).map y ≫ h = _
      rw [hh, hB]
      simp [ψ, hχ]
    · change (H X).map y ≫ h' = (ε X j).hom ≫ χ j y
      rw [← Iso.inv_comp_eq]
      refine hχu j y _ fun i g ↦ ?_
      have h1 : (G j).map g ≫ (ε X j).inv = (ε (r i) j).inv ≫ (B.map g).app (s j) := by
        rw [hB, Iso.inv_hom_id_assoc]
      rw [reassoc_of% h1]
      change _ ≫ (B.map g).app (s j) ≫ (H X).map y ≫ h' = _
      rw [← Category.assoc ((B.map g).app (s j)), ← (B.map g).naturality, Category.assoc]
      exact congrArg _ (congrArg _ (hh' i g))
  exact ⟨B, ⟨hH, hflip⟩, fun i j ↦ ⟨ε (r i) j ≪≫ (hGe j i).some⟩⟩

/-- Given split families of simples on `M`, `N` and, indexed by the pairs, on `P`, some bifunctor
exhibits `P` as the Deligne–Kelly product of `M` and `N`. -/
theorem exists_isDeligneKellyProduct {P : Type u''} [Category.{v} P] [Abelian P] [Linear k P]
    [IsIndFiniteSemisimple k P] {p : ι × κ → P} (hp : IsSplitSimpleFamily k p) :
    ∃ B : M ⥤ N ⥤ P, IsDeligneKellyProduct k B := by
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := P)
  have := IsIndFiniteSemisimple.hasColimits k (M := P)
  obtain ⟨B, hB, he⟩ := hr.exists_bilinear hs p
  exact ⟨B, hr.isDeligneKellyProduct hs hp hB fun i j ↦ (he i j).some⟩

end IsSplitSimpleFamily

namespace IsIndFiniteSemisimple

/-- Over an algebraically closed field two ind-completions of finite semisimple categories have a
Deligne–Kelly product, which is again of this kind: finitely many copies of the second one. -/
theorem exists_isDeligneKellyProduct (k : Type w) [Field k] [IsAlgClosed k]
    (M : Type u) [Category.{v} M] [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M]
    (N : Type u') [Category.{v} N] [Abelian N] [Linear k N] [IsIndFiniteSemisimple k N] :
    ∃ (ι : Type) (_ : Finite ι) (B : M ⥤ N ⥤ (Discrete ι ⥤ N)),
      IsIndFiniteSemisimple k (Discrete ι ⥤ N) ∧ IsDeligneKellyProduct k B := by
  have := hasCoproducts (k := k) (M := N)
  have : HasCoproducts.{0} N := fun J ↦
    hasColimitsOfShape_of_equivalence (Discrete.equivalence (Equiv.ulift.{v} (α := J)))
  obtain ⟨ι, _, r, hr⟩ := exists_isSplitSimpleFamily k (M := M)
  obtain ⟨κ, _, s, hs⟩ := exists_isSplitSimpleFamily k (M := N)
  have hP := discrete_functor (ι := ι) k (M := N)
  obtain ⟨B, hB⟩ := hr.exists_isDeligneKellyProduct hs (hs.singleAt (ι := ι))
  exact ⟨ι, ‹_›, B, hP, hB⟩

end IsIndFiniteSemisimple

end Canon
