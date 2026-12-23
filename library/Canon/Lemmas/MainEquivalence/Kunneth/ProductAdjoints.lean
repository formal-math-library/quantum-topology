import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.PrLLimits.ProductColimit

/-!
# Adjoints on products of quasicategories

A functor between products of quasicategories that is given on each factor by a left adjoint is a
left adjoint, and its right adjoint is given on each factor by the right adjoint there.  When these
preserve small colimits, so does it.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 2.1.7.
See more: Riehl–Verity, Infinity category theory from scratch, Proposition 1.3.7.

## Main results

* `InfinityCat.Adjunction.exists_of_isLimit_fan`
* `InfinityCat.preservesSmallColimits_of_isLimit_fan`
-/

universe u w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

/-- **A functor of products that is a left adjoint on each factor** is a left adjoint, and its right
adjoint is that of each factor. -/
theorem Adjunction.exists_of_isLimit_fan {ι : Type*} {C D : SSet.QCat.{w}}
    {Cs Ds : ι → SSet.QCat.{w}} {E : ∀ i, C.obj ⟶ (Cs i).obj} {E' : ∀ i, D.obj ⟶ (Ds i).obj}
    {F : C ⟶ D} {Fs : ∀ i, Cs i ⟶ Ds i} {G : ∀ i, Ds i ⟶ Cs i} (hE : IsLimit (Fan.mk C.obj E))
    (hE' : IsLimit (Fan.mk D.obj E')) (hF : ∀ i, F.hom ≫ E' i = E i ≫ (Fs i).hom)
    (adj : ∀ i, Adjunction (Fs i) (G i)) :
    ∃ (R : D ⟶ C) (_ : Adjunction F R), ∀ i, R.hom ≫ E i = E' i ≫ (G i).hom := by
  let g {L : SSet.{w}} (f : ∀ i, L ⟶ (Cs i).obj) : L ⟶ C.obj := Fan.IsLimit.lift hE f
  let g' {L : SSet.{w}} (f : ∀ i, L ⟶ (Ds i).obj) : L ⟶ D.obj := Fan.IsLimit.lift hE' f
  have hg {L : SSet.{w}} (f : ∀ i, L ⟶ (Cs i).obj) (i : ι) : g f ≫ E i = f i :=
    hE.fac (Fan.mk L f) ⟨i⟩
  have hg' {L : SSet.{w}} (f : ∀ i, L ⟶ (Ds i).obj) (i : ι) : g' f ≫ E' i = f i :=
    hE'.fac (Fan.mk L f) ⟨i⟩
  have ext {L : SSet.{w}} {a b : L ⟶ C.obj} (h : ∀ i, a ≫ E i = b ≫ E i) : a = b :=
    hE.hom_ext fun i => h i.as
  have ext' {L : SSet.{w}} {a b : L ⟶ D.obj} (h : ∀ i, a ≫ E' i = b ≫ E' i) : a = b :=
    hE'.hom_ext fun i => h i.as
  let R : D.obj ⟶ C.obj := g fun i => E' i ≫ (G i).hom
  have hR (i) : R ≫ E i = E' i ≫ (G i).hom := hg _ i
  let η : C.obj ⊗ Δ[1] ⟶ C.obj := g fun i => E i ▷ Δ[1] ≫ (adj i).unit
  have hη (i) : η ≫ E i = E i ▷ Δ[1] ≫ (adj i).unit := hg _ i
  let ε : D.obj ⊗ Δ[1] ⟶ D.obj := g' fun i => E' i ▷ Δ[1] ≫ (adj i).counit
  have hε (i) : ε ≫ E' i = E' i ▷ Δ[1] ≫ (adj i).counit := hg' _ i
  let σ : C.obj ⊗ Δ[2] ⟶ D.obj := g' fun i => E i ▷ Δ[2] ≫ (adj i).left_triangle.choose
  have hσ (i) : σ ≫ E' i = E i ▷ Δ[2] ≫ (adj i).left_triangle.choose := hg' _ i
  let τ : D.obj ⊗ Δ[2] ⟶ C.obj := g fun i => E' i ▷ Δ[2] ≫ (adj i).right_triangle.choose
  have hτ (i) : τ ≫ E i = E' i ▷ Δ[2] ≫ (adj i).right_triangle.choose := hg _ i
  have hσ' := fun i => (adj i).left_triangle.choose_spec
  have hτ' := fun i => (adj i).right_triangle.choose_spec
  refine ⟨ObjectProperty.homMk R, {
    unit := η
    counit := ε
    ι₀_unit := ext fun i => by
      rw [Category.assoc, hη, ι₀_comp_assoc, (adj i).ι₀_unit, Category.id_comp, Category.comp_id]
    ι₁_unit := ext fun i => by
      rw [Category.assoc, hη, ι₁_comp_assoc, (adj i).ι₁_unit]
      simp only [ObjectProperty.homMk_hom, Category.assoc, hR]
      rw [reassoc_of% (hF i)]
    ι₀_counit := ext' fun i => by
      rw [Category.assoc, hε, ι₀_comp_assoc, (adj i).ι₀_counit]
      simp only [ObjectProperty.homMk_hom, Category.assoc, hF]
      rw [reassoc_of% (hR i)]
    ι₁_counit := ext' fun i => by
      rw [Category.assoc, hε, ι₁_comp_assoc, (adj i).ι₁_counit, Category.id_comp, Category.comp_id]
    left_triangle := by
      refine ⟨σ, ext' fun i => ?_, ext' fun i => ?_, ext' fun i => ?_⟩
      all_goals simp only [Category.assoc, hF, hσ, hε]
      all_goals rw [whisker_exchange_assoc]
      · rw [(hσ' i).1, reassoc_of% (hη i)]
      · rw [(hσ' i).2.1, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hF]
      · rw [(hσ' i).2.2, whiskerRight_fst_assoc]
    right_triangle := by
      refine ⟨τ, ext fun i => ?_, ext fun i => ?_, ext fun i => ?_⟩
      all_goals simp only [Category.assoc, hR, hτ, hη, ObjectProperty.homMk_hom]
      all_goals rw [whisker_exchange_assoc]
      · rw [(hτ' i).1, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hR]
      · rw [(hτ' i).2.1, reassoc_of% (hε i)]
      · rw [(hτ' i).2.2, whiskerRight_fst_assoc] }, hR⟩

/-- **A functor of products that preserves small colimits on each factor** preserves them. -/
theorem preservesSmallColimits_of_isLimit_fan {ι : Type*} {C D : SSet.{u}} {Cs Ds : ι → SSet.{u}}
    [Quasicategory C] [Quasicategory D] [∀ i, Quasicategory (Cs i)] [∀ i, Quasicategory (Ds i)]
    {E : ∀ i, C ⟶ Cs i} {E' : ∀ i, D ⟶ Ds i} (hE : IsLimit (Fan.mk C E))
    (hE' : IsLimit (Fan.mk D E')) (hD : ∀ i, SSet.IsCocomplete.{w} (Ds i)) {R : D ⟶ C}
    {G : ∀ i, Ds i ⟶ Cs i} (hR : ∀ i, R ≫ E i = E' i ≫ G i)
    (hG : ∀ i, SSet.PreservesSmallColimits.{w} (G i)) : SSet.PreservesSmallColimits.{w} R := by
  refine (preservesSmallColimits_iff _).2 fun K hK h x hh =>
    .of_isLimit_fan hE (ι₁_comp_comp_eq_const _ hh.1) fun i => ?_
  have h₁ := preservesColimitsOfShape_fan_proj hE'
    (fun i => hasColimitsOfShape_of_isCocomplete (hD i) hK) i h x hh
  have h₂ := (preservesSmallColimits_iff _).1 (hG i) K hK _ _ h₁
  change IsColimitCocone ((h ≫ R) ≫ E i) ((R ≫ E i).app _ x)
  rw [Category.assoc, hR]
  rwa [Category.assoc] at h₂

end InfinityCat
