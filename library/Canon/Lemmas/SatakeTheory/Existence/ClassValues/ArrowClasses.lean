import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ArrowValues
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.UniqueValues

/-!
# Arrows of sheaves are maps on classes

An arrow between sheaves over tuples of colours has one value on classes at the inputs of an
operation at a test point, and composites have the values of the values.

## Main results

* `SatakeTheory.ArrowValue.unique`: values are unique.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Koszul
  LanglandsTheory LanglandsSpectral
open SSet (Quasicategory)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

/-- Inputs of one position are not regrouped. -/
theorem crossing_eq_zero_of_forall_eq {p q : ℕ} {α : Fin p → Option (Fin q)} {S : Finset (Fin p)}
    {b : Fin q} (h : ∀ a ∈ S, α a = some b) (v : Fin p → ℤ) : crossing α S v = 0 := by
  refine crossing_eq_zero v fun a ha a' ha' => ?_
  rintro ⟨-, q, q', hq, hq', hlt⟩
  rw [h a ha, Option.some_inj] at hq
  rw [h a' ha', Option.some_inj] at hq'
  exact lt_irrefl _ (hq ▸ hq' ▸ hlt)

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {R S U : O}
  {k : Type u} [CommRing k] {T : Type (u + 1)} [Category.{u} T] {o : T ⥤ Operation π}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest o) ⟶ W} (hG : G ≫ ω = smallNerveMap (Comma.snd _ _))
  {A B C : SheafHo ω β}

/-- The identity of a sheaf is represented by an edge that keeps classes. -/
theorem exists_isRepresentedBy_id
    (hB : (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).obj B = S) :
    ∃ (s : partPoints ω (ComposableArrows.mk₁ (𝟙 S)) ⟶ moduleFamily k)
      (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) (ComposableArrows.mk₁ (𝟙 S)) s),
      IsRepresentedBy (𝟙 B) ⟨ComposableArrows.mk₁ (𝟙 S), s, hs⟩ ∧
        ∀ {b : Fin (π.obj S).card} {z : T} {g : o.obj z ⟶ operationAt (𝟙 S) b}
          {ξ : Fin (π.obj S).card → ClassTuple k} {η : ClassTuple k},
          IsValue hG s (i := 0) (j := 1) (Fin.zero_le 1) b g ξ η → η = ξ b := by
  obtain ⟨x, rfl⟩ : ∃ x, HomotopyCategory.mk x = B := ⟨B.as.as, rfl⟩
  obtain ⟨σ₀, s₀, hs₀⟩ := x
  obtain ⟨S', rfl⟩ := σ₀.mk₀_surjective
  obtain rfl : S' = S := hB
  obtain ⟨⟨σ, s, hs⟩, he⟩ : ∃ τ, τ = (correspondenceFamily ω β (moduleFamilyProj k)).σ 0
    ⟨ComposableArrows.mk₀ S', s₀, hs₀⟩ := ⟨_, rfl⟩
  obtain rfl : σ = ComposableArrows.mk₁ (𝟙 S') :=
    (congrArg Sigma.fst he).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.id_comp _)).symm)
  refine ⟨s, hs, ⟨SSet.Edge.id _, he.symm, HomotopyCategory.homMk_id _⟩, fun {b z g ξ η} h => ?_⟩
  replace h := (isValue_congr hG he HEq.rfl HEq.rfl HEq.rfl).1 h
  replace h := (isValue_restrict_iff hG s₀ (SimplexCategory.σ (n := 0) 0).toOrderHom
    (i := 0) (j := 1) (Fin.zero_le 1) b g ξ η).1 h
  exact IsValue.eq_of_refl hG h

variable [Algebra ℚ k] [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]
  {α : nerve T ⟶ DGAlgebra k} (hα : G ≫ β = nerveMap (Comma.fst o (𝟭 _)) ≫ α)

include hα in
/-- **Values of arrows are unique.** -/
theorem ArrowValue.unique {f : R ⟶ S} {φ : A ⟶ B} {b : Fin (π.obj S).card} {z : T}
    {g : o.obj z ⟶ operationAt f b} {ξ : Fin (π.obj R).card → ClassTuple k} {η η' : ClassTuple k}
    (h : ArrowValue hG f φ b g ξ η) (h' : ArrowValue hG f φ b g ξ η') : η = η' := by
  obtain ⟨s, hs, hφ, h⟩ := h
  obtain ⟨s', hs', hφ', h'⟩ := h'
  have hB : (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).obj B = S := by
    obtain ⟨e, he, -⟩ := hφ
    exact congrArg (fun x : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌ => x.1.obj 0)
      (e.tgt_eq.symm.trans (congrArg _ he))
  obtain ⟨s₁, hs₁, h₁, hid⟩ := exists_isRepresentedBy_id hG hB
  obtain ⟨t, ht, t₂, t₀, t₁⟩ := exists_section_of_comp hφ h₁ ((Category.comp_id φ).symm ▸ hφ')
  obtain ⟨e, he⟩ := h'.exists_degree hG hs'
  obtain ⟨η₁, hη, hη'⟩ := exists_isValue_comp hG (i := 0) (j := 1) (l := 2) (Fin.zero_le 1)
    (Fin.le_last 1) ht ((isValue_comp_iff hG (Category.comp_id f) t₁).1 h') (e := e) 
    fun a ha => he a ((congrArg (positionMap π · a) (Category.comp_id f)).symm.trans ha)
  have hb : positionMap π (𝟙 S) b = some b := by rw [positionMap_id]
  have h₂ : IsValue hG s (i := 0) (j := 1) (Fin.zero_le 1) b g ξ (η₁ b) :=
    (isValue_first_iff hG t₂).2 ((congrArg
      (fun g' => IsValue hG t (i := 0) (j := 1) (Fin.zero_le 1) b g' ξ (η₁ b))
      (Operation.Hom.ext (Category.comp_id _) (Category.id_comp _))).mp (hη b hb))
  refine (h.unique hG hs hα (Fin.zero_le 1) h₂).trans ?_
  have hc : crossing (positionMap π f)
      ({a | positionMap π (f ≫ 𝟙 S) a = some b} : Finset _) e = 0 :=
    crossing_eq_zero_of_forall_eq (b := b) (fun a ha =>
      (congrArg (positionMap π · a) (Category.comp_id f)).symm.trans (Finset.mem_filter.1 ha).2) e
  exact (hid ((isValue_second_iff hG t₀).2 hη')).symm.trans ((congrArg
    (fun n : ℤ => η'.smul n.negOnePow) hc).trans (by rw [Int.negOnePow_zero, η'.smul_one]))

end SatakeTheory
