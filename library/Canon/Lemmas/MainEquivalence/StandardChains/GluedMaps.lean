import Canon.Lemmas.MainEquivalence.StandardChains.GluedSteps

/-!
# Images of modifications that are glued by a cocharacter

Frames of two bundles on the disc around a tuple of points, and equations of the points, pass to
inverse images along a map of algebras.  So the inverse image of a modification that is glued by a
cocharacter is glued by it.

## Main results

* `MainEquivalence.IsDiscEquation.map`: images of equations are equations.
* `MainEquivalence.IsGluedBy.of_hom`: images of modifications that are glued by a cocharacter.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement HopfAlgebra
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace MainEquivalence

/-- Sections that an isomorphism off a closed subset takes to each other, moved by a point of the
group, pass to inverse images. -/
private theorem exists_moved_sections {B : Scheme.{u}} {G : Over B} [GrpObj G]
    {Y Y' U U' D D' E E' : Over B} {a : Y' ⟶ Y} {P₁ P₂ : SchemeTorsor G Y}
    {Q₁ Q₂ : SchemeTorsor G Y'} (S₁ : SchemeTorsor.MapOver a Q₁ P₁)
    (S₂ : SchemeTorsor.MapOver a Q₂ P₂) {j : U ⟶ Y} {j' : U' ⟶ Y'} [Mono j] {b : U' ⟶ U}
    (hb : b ≫ j = j' ≫ a) {α : P₁.pullback j ≅ P₂.pullback j}
    {α' : Q₁.pullback j' ≅ Q₂.pullback j'}
    (hα : α'.hom.hom ≫ Q₂.pullbackFst j' ≫ S₂.hom =
      (S₁.restrict b hb).hom ≫ α.hom.hom ≫ P₂.pullbackFst j)
    {i : D ⟶ Y} {i' : D' ⟶ Y'} {p : E ⟶ D} {p' : E' ⟶ D'} {d : D' ⟶ D} {e : E' ⟶ E}
    {q : E' ⟶ U'} (hd : d ≫ i = i' ≫ a) (hp : e ≫ p = p' ≫ d) (hq : q ≫ j' = p' ≫ i')
    {s : D ⟶ P₁.tot} {t : D ⟶ P₂.tot} {w : E ⟶ (P₁.pullback j).tot} {c : E ⟶ G}
    (hs : s ≫ P₁.proj = i) (ht : t ≫ P₂.proj = i) (hw : w ≫ P₁.pullbackFst j = p ≫ s)
    (h : (lift w c ≫ (P₁.pullback j).act) ≫ α.hom.hom ≫ P₂.pullbackFst j = p ≫ t) :
    ∃ s' t' w', s' ≫ Q₁.proj = i' ∧ t' ≫ Q₂.proj = i' ∧ w' ≫ Q₁.pullbackFst j' = p' ≫ s' ∧
      (lift w' (e ≫ c) ≫ (Q₁.pullback j').act) ≫ α'.hom.hom ≫ Q₂.pullbackFst j' = p' ≫ t' := by
  have hs' : (d ≫ s) ≫ P₁.proj = i' ≫ a := by rw [Category.assoc, hs, hd]
  have ht' : (d ≫ t) ≫ P₂.proj = i' ≫ a := by rw [Category.assoc, ht, hd]
  let s' := S₁.isPullback.lift _ _ hs'
  let t' := S₂.isPullback.lift _ _ ht'
  have h₁ : s' ≫ S₁.hom = d ≫ s := S₁.isPullback.lift_fst _ _ _
  have h₂ : s' ≫ Q₁.proj = i' := S₁.isPullback.lift_snd _ _ _
  have h₃ : t' ≫ S₂.hom = d ≫ t := S₂.isPullback.lift_fst _ _ _
  have h₄ : t' ≫ Q₂.proj = i' := S₂.isPullback.lift_snd _ _ _
  have hw' : (p' ≫ s') ≫ Q₁.proj = q ≫ j' := by rw [Category.assoc, h₂, hq]
  let w' := (Q₁.isPullback_pullbackFst j').lift _ _ hw'
  have h₅ : w' ≫ Q₁.pullbackFst j' = p' ≫ s' := IsPullback.lift_fst _ _ _ _
  have h₆ : w' ≫ (Q₁.pullback j').proj = q := IsPullback.lift_snd _ _ _ _
  clear_value s' t' w'
  have h₇ : w' ≫ (S₁.restrict b hb).hom = e ≫ w := by
    have h₈ := (P₁.isPullback_pullbackFst j).w
    refine (P₁.isPullback_pullbackFst j).hom_ext ?_ ((cancel_mono j).1 ?_)
    · rw [Category.assoc, SchemeTorsor.MapOver.restrict_hom_fst, reassoc_of% h₅, h₁,
        Category.assoc, hw, reassoc_of% hp]
    · simp only [Category.assoc]
      rw [SchemeTorsor.MapOver.restrict_hom_proj_assoc, reassoc_of% h₆, hb, reassoc_of% hq, ← h₈,
        reassoc_of% hw, hs, reassoc_of% hp, hd]
  refine ⟨s', t', w', h₂, h₄, h₅, S₂.isPullback.hom_ext ?_ ?_⟩
  · have h₈ := congrArg (e ≫ ·) h
    have h₉ := (S₁.restrict b hb).act_hom
    simp only [Category.assoc] at h₈ ⊢
    rw [hα, h₃, ← reassoc_of% hp, ← h₈, reassoc_of% h₉, comp_lift_assoc, comp_lift_assoc,
      lift_fst_assoc, lift_snd, h₇]
  · have h₈ := (Q₂.isPullback_pullbackFst j').w
    simp only [Category.assoc]
    rw [h₈, h₄, ← hq, SchemeTorsor.Hom.hom_proj_assoc, reassoc_of% (Q₁.pullback j').act_proj,
      lift_fst_assoc, reassoc_of% h₆]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ι : Type} [Fintype ι]

/-- The inverse image of the ideal that a function generates. -/
theorem comap_ofIdealTop_span {A B : CommRingCat.{u}} (g : A ⟶ B) (a : A) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {(Scheme.ΓSpecIso A).inv a})).comap (Spec.map g) =
      .ofIdealTop (Ideal.span {(Scheme.ΓSpecIso B).inv (g a)}) := by
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  have e (Y : Scheme.{u}) [IsAffine Y] (I : Ideal Γ(Y, ⊤)) :
      (Scheme.IdealSheafData.ofIdealTop I).ideal ⟨⊤, isAffineOpen_top Y⟩ = I :=
    Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply I
  rw [Scheme.IdealSheafData.ideal_comap_top_of_isAffine, e, e, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun x => Ideal.span {x})
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality g) a).symm

/-- Images of equations are equations. -/
theorem IsDiscEquation.map {R R' : CommAlgCat.{u} k} {x : ULift.{u} ι → (testScheme R ⟶ X)}
    {x' : ULift.{u} ι → (testScheme R' ⟶ X)}
    {f : ι → functionsFunctor.obj (tupleDisc (x ∘ ULift.up) ∅)} (hf : IsDiscEquation x f)
    (φ : R ⟶ R') (h : ∀ i, x' i = testHom φ ≫ x i) :
    IsDiscEquation x' fun i => (functionsFunctor.map (tupleDiscHom (x := x ∘ ULift.up)
      (x' := x' ∘ ULift.up) φ (fun i => h (ULift.up i)) (subset_refl ∅))).hom (f i) := by
  intro i
  have h₁ := comap_graphsIdeal (X := X) (testHom φ) fun _ : PUnit.{u + 1} => x ⟨i⟩
  have h₂ := congrArg Over.Hom.left (tupleDiscMap_toCurve φ h)
  refine Eq.trans ?_ (comap_ofIdealTop_span _ (f i))
  rw [h ⟨i⟩, ← h₁]
  refine (Scheme.IdealSheafData.comap_comp _ _ _).symm.trans ?_
  refine (congrArg (Scheme.IdealSheafData.comap _) h₂.symm).trans ?_
  rw [Over.comp_left, Scheme.IdealSheafData.comap_comp, hf i]
  rfl

omit [IsAlgClosed k] in
/-- Values of products in a commutative square. -/
private theorem map_prod_eq_units_map {A B A' B' : CommAlgCat.{u} k} {p : A ⟶ B} {p' : A' ⟶ B'}
    {g : A ⟶ A'} {g' : B ⟶ B'} (h : g ≫ p' = p ≫ g') {f : ι → A} {v : (B : Type u)ˣ}
    (hv : p.hom (∏ i, f i) = v) : p'.hom (∏ i, g.hom (f i)) =
      (Units.map g'.hom.toRingHom.toMonoidHom v : (B' : Type u)ˣ) := by
  rw [← map_prod]
  exact (ConcreteCategory.congr_hom h (∏ i, f i)).trans (congrArg g'.hom hv)

variable {T : BorelTorus k H Λ} {κ : Λ →+ ℤ} {C C' : HeckePoint X (hopfGroup k H) (ULift.{u} ι)}

/-- **Images of modifications** that are glued by a cocharacter are glued by it. -/
theorem IsGluedBy.of_hom (h : IsGluedBy T κ C) (m : C ⟶ C') : IsGluedBy T κ C' := by
  obtain ⟨f, v, s, t, w, hf, hv, hs, ht, hw, h⟩ := h
  let φ : C.algebra ⟶ C'.algebra := HeckePoint.Hom.map m
  have hx : ∀ i, C'.points i = testHom φ ≫ C.points i := HeckePoint.Hom.points_eq m
  let g (a : Set ι) : tupleDisc (C.points ∘ ULift.up) a ⟶ tupleDisc (C'.points ∘ ULift.up) a :=
    tupleDiscHom φ (fun i => hx ⟨i⟩) subset_rfl
  have hg : functionsFunctor.map (g ∅) ≫ offPoints (C'.points ∘ ULift.up) =
      offPoints (C.points ∘ ULift.up) ≫ functionsFunctor.map (g Set.univ) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (PuncturedDiscData.Hom.ext
      ((Category.comp_id φ).trans (Category.id_comp φ).symm))
  obtain ⟨s', t', w', hs', ht', hw', h'⟩ := exists_moved_sections (HeckePoint.Hom.source m)
    (HeckePoint.Hom.target m) (graphsComplementMap_ι (testHom φ) C.points C'.points hx)
    (HeckePoint.Hom.modification_comm m) (tupleDiscMap_toCurve φ hx) (tupleDiscMap_puncture φ _)
    (tuplePuncturedToCurve_ι C'.points) hs ht hw h
  refine ⟨_, Units.map (functionsFunctor.map (g Set.univ)).hom.toRingHom.toMonoidHom v, s', t', w',
    hf.map φ hx, map_prod_eq_units_map hg hv, hs', ht', hw', ?_⟩
  rwa [← LanglandsTheory.cocharacterPoint_comp κ v (functionsFunctor.map (g Set.univ))]

end MainEquivalence

end
