import Canon.Lemmas.DerivedGeometry.FamilyPullback
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.SatakeTheory.IndProper.PointCohomology.ScalarPullback

/-!
# Pullback in a family of modules, naturally

In a family of modules over a category `T` of objects on varying schemes, natural coCartesian maps
over `f : c' ⟶ c` from objects over `c` to objects over `c'` make the functors of `c` and `c'` to
quasi-coherent sheaves commute with pullback along `f`.

## Main results

* `DerivedGeometry.IsFamilyOver.areNaturallyEquivalent_pullback`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

/-- An arrow that is an identity up to equalities of objects. -/
theorem eq_eqToHom_of_heq_id {E : Type*} [Category E] {x y e : E} {φ : x ⟶ y} (hx : x = e)
    (hy : y = e) (h : φ ≍ 𝟙 e) : φ = eqToHom (hx.trans hy.symm) := by
  subst hx hy
  exact eq_of_heq h

theorem eqToHom_heq_id {E : Type*} [Category E] {x y e : E} (h : x = y) (hx : x = e) :
    eqToHom h ≍ 𝟙 e := by
  subst h hx
  rfl

/-- Maps to a fibre that are naturally equivalent over the base are naturally equivalent. -/
theorem areNaturallyEquivalent_of_ι {Z Y S : SSet.{u}} {q : Y ⟶ S} {s : S _⦋0⦌}
    {l l' : Z ⟶ fibre q s}
    (h : AreNaturallyEquivalentOver q (l ≫ (fibre q s).ι) (l' ≫ (fibre q s).ι)) :
    AreNaturallyEquivalent l l' := by
  have hl : ∀ l : Z ⟶ fibre q s, (l ≫ (fibre q s).ι) ≫ q = SSet.const s := fun l => by
    rw [Category.assoc, InfinityCat.fibre_ι_comp, SSet.comp_const]
  have e : ∀ l : Z ⟶ fibre q s,
      Subcomplex.lift (l ≫ (fibre q s).ι) (range_le_fibre q s _ (hl l)) = l := fun l =>
    (cancel_mono (fibre q s).ι).1 (Subcomplex.lift_ι _ _)
  exact (congrArg₂ AreNaturallyEquivalent (e l) (e l')).mp
    (SatakeTheory.PointCohomology.lift_fibre h (hl l) (hl l'))

section Cylinder

variable {A D : Type (u + 1)} [Category.{u} A] [Category.{u} D] {F F' : A ⥤ D} (α : F ⟶ F')

/-- The component of the cylinder of a natural transformation is its component. -/
theorem component_nerveHomotopyMap (a : A) :
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫
      HigherCat.nerveHomotopyMap α) = ComposableArrows.mk₁ (α.app a) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (HigherCat.natTransCylinder α).map (X := ((0 : Fin 2), a)) (Y := ((1 : Fin 2), a))
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide), 𝟙 a) = 𝟙 _ ≫ α.app a ≫ 𝟙 _
  simp [HigherCat.natTransCylinder]

/-- The cylinder of a natural transformation over one object. -/
theorem nerveHomotopyMap_comp_const.{v} {E : Type (u + 1)} [Category.{v} E] (P : D ⥤ E) (e : E)
    (h₀ : ∀ a, P.obj (F.obj a) = e) (h₁ : ∀ a, P.obj (F'.obj a) = e)
    (hF : ∀ {a b} (φ : a ⟶ b), P.map (F.map φ) ≍ 𝟙 e)
    (hF' : ∀ {a b} (φ : a ⟶ b), P.map (F'.map φ) ≍ 𝟙 e) (hα : ∀ a, P.map (α.app a) ≍ 𝟙 e)
    (d : SimplexCategoryᵒᵖ) (x : (nerve A ⊗ (Δ[1] : SSet.{u + 1})).obj d) :
    (show ComposableArrows D d.unop.len from (HigherCat.nerveHomotopyMap α).app d x) ⋙ P =
      (CategoryTheory.Functor.const _).obj e := by
  have hobj : ∀ z : Fin 2 × A, P.obj ((HigherCat.natTransCylinder α).obj z) = e := by
    rintro ⟨i, a⟩
    fin_cases i
    · exact h₀ a
    · exact h₁ a
  have hmap : ∀ {z w : Fin 2 × A} (φ : z ⟶ w),
      P.map ((HigherCat.natTransCylinder α).map φ) ≍ 𝟙 e := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨h, g⟩
    fin_cases i <;> fin_cases j
    · exact (congr_arg_heq P.map (HigherCat.natTransCylinder_map_zero α g h)).trans (hF g)
    · change P.map (α.app a ≫ F'.map g) ≍ _
      rw [Functor.map_comp, eq_eqToHom_of_heq_id (h₀ a) (h₁ a) (hα a),
        eq_eqToHom_of_heq_id (h₁ a) (h₁ b) (hF' g), eqToHom_trans]
      exact eqToHom_heq_id _ (h₀ a)
    · exact absurd (leOfHom h) (by simp)
    · exact (congr_arg_heq P.map (HigherCat.natTransCylinder_map_one α g h)).trans (hF' g)
  exact CategoryTheory.Functor.hext (fun i => hobj _) fun i j φ => hmap _

end Cylinder

open Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]
  {T : Type (u + 1)} [Category.{u} T] {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}} {G : C ⥤ Prestack k}
  {Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k}
  {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)}

/-- Natural coCartesian maps in a family are natural equivalences. -/
theorem IsFamilyOver.areNaturallyEquivalentOver_of_under (h : IsFamilyOver pr G Φ Λ) {c' : C}
    {A : Type (u + 1)} [Category.{u} A] {U₀ U₁ : A ⥤ ObjectsUnder pr c'} (θ : U₀ ⟶ U₁)
    (hpt : HigherCat.nerveHomotopyMap θ ≫ underMap (pr := pr) c' ≫ operatorToNFin pr =
      SSet.const (NFin.pt.{u + 1} 1))
    (hc : ∀ a, pr.IsStronglyCocartesian (pr.map (θ.app a).left) (θ.app a).left)
    {c₀ c₁ : C} (q₀ : c' ⟶ c₀) (q₁ : c' ⟶ c₁) (h₀ : ∀ a, (U₀.obj a).hom ≍ q₀.op)
    (h₁ : ∀ a, (U₁.obj a).hom ≍ q₁.op) {s₀ : nerve A ⟶ operatorFibre pr c₀}
    (hs₀ : s₀ ≫ (operatorFibre pr c₀).ι = nerveMap U₀ ≫ underMap c')
    {s₁ : nerve A ⟶ operatorFibre pr c₁}
    (hs₁ : s₁ ≫ (operatorFibre pr c₁).ι = nerveMap U₁ ≫ underMap c') :
    AreNaturallyEquivalentOver (qcohProj (G.obj c')) (s₀ ≫ Λ c₀ ≫ pullback (G.map q₀))
      (s₁ ≫ Λ c₁ ≫ pullback (G.map q₁)) := by
  obtain ⟨Ψ, hΨ₁, hΨ₂, hΨ₃⟩ := h.exists_chainsFunctor c'
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    (G.obj c')).1
  have e₀ : ι₀ ≫ HigherCat.nerveHomotopyMap θ ≫ Ψ = s₀ ≫ Λ c₀ ≫ pullback (G.map q₀) := by
    rw [← Category.assoc, HigherCat.nerveHomotopyMap_ι₀]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
    exact hΨ₂ c₀ q₀ _ ((nerveMap U₀).app d σ) (s₀.app d σ)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs₀ d) σ).symm fun j => h₀ _
  have e₁ : ι₁ ≫ HigherCat.nerveHomotopyMap θ ≫ Ψ = s₁ ≫ Λ c₁ ≫ pullback (G.map q₁) := by
    rw [← Category.assoc, HigherCat.nerveHomotopyMap_ι₁]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
    exact hΨ₂ c₁ q₁ _ ((nerveMap U₁).app d σ) (s₁.app d σ)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs₁ d) σ).symm fun j => h₁ _
  have hb : (HigherCat.nerveHomotopyMap θ ≫ Ψ) ≫ qcohProj (G.obj c') =
      SSet.const (NFin.pt.{u + 1} 1) := by
    rw [Category.assoc, hΨ₁, hpt]
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).2
    ⟨HigherCat.nerveHomotopyMap θ ≫ Ψ, ⟨?_, fun z => ?_⟩, e₀, e₁⟩
  · refine hb.trans (Eq.trans ?_ (congrArg (fst _ _ ≫ · ≫ qcohProj (G.obj c')) e₀))
    rw [Category.assoc ι₀, hb, SSet.comp_const, SSet.comp_const]
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective z
    rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopyMap]
    exact hΨ₃ (ComposableArrows.mk₁ (θ.app a)) (hc a)

/-- **Pullback in a family**: the functors on objects over `c` and `c'` commute with pullback along
`f : c' ⟶ c`, by natural coCartesian maps. -/
theorem IsFamilyOver.areNaturallyEquivalent_pullback (h : IsFamilyOver pr G Φ Λ) {c c' : C}
    (f : c' ⟶ c) {A A' : Type (u + 1)} [Category.{u} A] [Category.{u} A'] {S : A ⥤ T}
    {S' : A' ⥤ T} {R : A ⥤ A'} (τ : S ⟶ R ⋙ S')
    (hS : ∀ a, pr.obj (S.obj a) = (op c, FinPtd.of 1))
    (hS' : ∀ a, pr.obj (S'.obj a) = (op c', FinPtd.of 1))
    (hSm : ∀ {a b} (φ : a ⟶ b), pr.map (S.map φ) ≍ 𝟙 ((op c, FinPtd.of.{u + 1} 1) : _ × _))
    (hSm' : ∀ {a b} (φ : a ⟶ b), pr.map (S'.map φ) ≍ 𝟙 ((op c', FinPtd.of.{u + 1} 1) : _ × _))
    (hτ : ∀ a, pr.map (τ.app a) ≍ ((f.op, 𝟙 _) : (op c, FinPtd.of.{u + 1} 1) ⟶ (op c', _)))
    (hc : ∀ a, pr.IsStronglyCocartesian (pr.map (τ.app a)) (τ.app a))
    {s : nerve A ⟶ operatorFibre pr c} (hs : s ≫ (operatorFibre pr c).ι = nerveMap S)
    {s' : nerve A' ⟶ operatorFibre pr c'} (hs' : s' ≫ (operatorFibre pr c').ι = nerveMap S')
    {l : nerve A ⟶ QCoh (G.obj c)} (hl : l ≫ (QCoh (G.obj c)).ι = s ≫ Λ c)
    {l' : nerve A' ⟶ QCoh (G.obj c')} (hl' : l' ≫ (QCoh (G.obj c')).ι = s' ≫ Λ c') :
    AreNaturallyEquivalent (l ≫ underlyingPullback (G.map f)) (nerveMap R ≫ l') := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  let p₁ : T ⥤ Cᵒᵖ := pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1}
  have hSe : ∀ {a b} (φ : a ⟶ b), pr.map (S.map φ) = eqToHom ((hS a).trans (hS b).symm) :=
    fun {a b} φ => eq_eqToHom_of_heq_id (hS a) (hS b) (hSm φ)
  have hSe' : ∀ {a b} (φ : a ⟶ b), pr.map (S'.map φ) = eqToHom ((hS' a).trans (hS' b).symm) :=
    fun {a b} φ => eq_eqToHom_of_heq_id (hS' a) (hS' b) (hSm' φ)
  have hτe := fun a => (conj_eqToHom_iff_heq _ _ (hS a) (hS' (R.obj a))).2 (hτ a)
  let U₀ : A ⥤ ObjectsUnder pr c' := S.toCostructuredArrow p₁ (op c')
    (fun a => eqToHom (congrArg Prod.fst (hS a)) ≫ f.op) fun φ => by
      change (pr.map (S.map φ)).1 ≫ _ = _
      rw [hSe φ, eqToHom_fst, eqToHom_trans_assoc]
  let U₁ : A ⥤ ObjectsUnder pr c' := (R ⋙ S').toCostructuredArrow p₁ (op c')
    (fun a => eqToHom (congrArg Prod.fst (hS' (R.obj a)))) fun φ => by
      change (pr.map (S'.map (R.map φ))).1 ≫ _ = _
      rw [hSe' (R.map φ), eqToHom_fst, eqToHom_trans]
  have hθ : ∀ a, (pr.map (τ.app a)).1 ≫ eqToHom (congrArg Prod.fst (hS' (R.obj a))) =
      eqToHom (congrArg Prod.fst (hS a)) ≫ f.op := fun a => by
    rw [hτe]
    simp [eqToHom_fst]
  let θ : U₀ ⟶ U₁ :=
    { app := fun a => CostructuredArrow.homMk (τ.app a) (hθ a)
      naturality := fun a b φ => CostructuredArrow.hom_ext _ _ (τ.naturality φ) }
  have main := h.areNaturallyEquivalentOver_of_under θ ?_ hc f (𝟙 c')
    (fun a => eqToHom_comp_heq _ _)
    (fun a => eqToHom_heq_id_cod _ _ (congrArg Prod.fst (hS' (R.obj a))))
    (s₀ := s) hs (s₁ := nerveMap R ≫ s') ?_
  · refine areNaturallyEquivalent_of_ι ((congrArg₂ (AreNaturallyEquivalentOver
      (qcohProj (G.obj c'))) ?_ ?_).mp main)
    · rw [← Category.assoc, ← hl]
      rfl
    · rw [G.map_id, pullback_id, Category.comp_id, Category.assoc, ← hl']
      rfl
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine nerveHomotopyMap_comp_const θ (CostructuredArrow.proj _ _ ⋙ pr ⋙
      CategoryTheory.Prod.snd Cᵒᵖ FinPtd.{u + 1}) (FinPtd.of.{u + 1} 1)
      (fun a => congrArg Prod.snd (hS a)) (fun a => congrArg Prod.snd (hS' (R.obj a)))
      (fun φ => ?_) (fun φ => ?_) (fun a => ?_) d x
    · change (pr.map (S.map φ)).2 ≍ 𝟙 (FinPtd.of.{u + 1} 1)
      rw [hSe φ, eqToHom_snd]
      exact eqToHom_heq_id _ (congrArg Prod.snd (hS _))
    · change (pr.map (S'.map (R.map φ))).2 ≍ 𝟙 (FinPtd.of.{u + 1} 1)
      rw [hSe' (R.map φ), eqToHom_snd]
      exact eqToHom_heq_id _ (congrArg Prod.snd (hS' _))
    · change (pr.map (τ.app a)).2 ≍ 𝟙 (FinPtd.of.{u + 1} 1)
      have e : (pr.map (τ.app a)).2 = eqToHom (congrArg Prod.snd (hS a)) ≫
          eqToHom (congrArg Prod.snd (hS' (R.obj a))).symm := by
        rw [hτe]
        simp [eqToHom_snd]
      rw [e, eqToHom_trans]
      exact eqToHom_heq_id _ (congrArg Prod.snd (hS a))
  · rw [Category.assoc, hs']
    rfl

end DerivedGeometry

end
