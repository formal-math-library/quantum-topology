import Canon.AlgebraicTopology.Quasicategory.Yoneda
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.SSet.FilteredContractible

/-!
# Weak equivalences over a discrete base

Let `i : A ⟶ C` be a map over a discrete simplicial set.  If in every fibre of `A` and in every
fibre of `C` each map from a finite simplicial set is homotopic to a constant map, then both sets
of fibres are weakly contractible, and `i` is a weak equivalence: a map from `A` to a Kan complex
is homotopic to one that is constant on each fibre, and so is a map from `C`.

## Main results

* `SSet.DiscreteBase.exists_glue`: maps on the fibres over the points glue.
* `SSet.isWeakEquivalence_of_finite_nullhomotopic_fibres`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

namespace DiscreteBase

variable {I : Type u} {A : SSet.{u}} (π : A ⟶ HigherCat.discrete.obj I)

/-- The fibre over a point of a discrete base. -/
def fibre (i : I) : A.Subcomplex where
  obj n := {x | π.app n x = i}
  map := fun f x (hx : π.app _ x = i) => (HigherCat.discrete_app_map π f x).trans hx

/-- Maps on the fibres over the points of a discrete base glue. -/
theorem exists_glue {L : SSet.{u}} (g : ∀ i, (fibre π i : SSet.{u}) ⟶ L) :
    ∃ G : A ⟶ L, ∀ i, (fibre π i).ι ≫ G = g i := by
  have key : ∀ {n : SimplexCategoryᵒᵖ} (x : A.obj n) (i : I) (h : π.app n x = i),
      (g (π.app n x)).app n ⟨x, rfl⟩ = (g i).app n ⟨x, h⟩ := by
    intro n x i h
    subst h
    rfl
  refine ⟨{ app := fun n => ↾fun x => (g (π.app n x)).app n ⟨x, rfl⟩
            naturality := fun n m f => ?_ }, fun i => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (key (A.map f x) _ (HigherCat.discrete_app_map π f x)).trans
      (NatTrans.naturality_apply (g (π.app n x)) f ⟨x, rfl⟩)
  · ext n x
    exact key x.1 i x.2

/-- Two maps are equal when they agree on every fibre. -/
theorem hom_ext {L : SSet.{u}} {a b : A ⟶ L}
    (h : ∀ i, (fibre π i).ι ≫ a = (fibre π i).ι ≫ b) : a = b := by
  ext n x
  exact congrArg (fun φ : (fibre π (π.app n x) : SSet.{u}) ⟶ L => φ.app n ⟨x, rfl⟩)
    (h (π.app n x))

/-- Two maps into a Kan complex that are homotopic on every fibre are homotopic. -/
theorem nonempty_homotopy_of_fibres {L : SSet.{u}} {a b : A ⟶ L}
    (h : ∀ i, Nonempty (Homotopy ((fibre π i).ι ≫ a) ((fibre π i).ι ≫ b))) :
    Nonempty (Homotopy a b) := by
  have H := fun i => (h i).some
  let π' : A ⊗ Δ[1] ⟶ HigherCat.discrete.obj I := fst _ _ ≫ π
  let r (i : I) : (fibre π' i : SSet.{u}) ⟶ (fibre π i : SSet.{u}) ⊗ Δ[1] :=
    lift (Subfunctor.lift ((fibre π' i).ι ≫ fst _ _) (by
      rintro n _ ⟨x, rfl⟩
      exact x.2)) ((fibre π' i).ι ≫ snd _ _)
  obtain ⟨G, hG⟩ := exists_glue π' fun i => r i ≫ (H i).h
  have hend : ∀ (t : A ⟶ A ⊗ Δ[1]) (t' : ∀ i, (fibre π i : SSet.{u}) ⟶ fibre π i ⊗ Δ[1])
      (c : A ⟶ L), t ≫ fst _ _ = 𝟙 _ →
      (∀ i, t' i ≫ ((fibre π i).ι ▷ Δ[1]) = (fibre π i).ι ≫ t) →
      (∀ i, t' i ≫ (H i).h = (fibre π i).ι ≫ c) → t ≫ G = c := by
    intro t t' c ht ht' hc
    refine hom_ext π fun i => ?_
    rw [← Category.assoc]
    let s : (fibre π i : SSet.{u}) ⟶ (fibre π' i : SSet.{u}) :=
      Subfunctor.lift ((fibre π i).ι ≫ t) (by
        rintro n _ ⟨x, rfl⟩
        change π.app n ((t ≫ fst _ _).app n x.1) = i
        rw [ht]
        exact x.2)
    have hs : s ≫ (fibre π' i).ι = (fibre π i).ι ≫ t := rfl
    have hr : s ≫ r i = t' i := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [← cancel_mono (fibre π i).ι]
        simp only [Category.assoc]
        have e := congrArg (· ≫ fst _ _) (ht' i)
        simp only [Category.assoc, whiskerRight_fst] at e
        rw [e]
        exact rfl
      · have e := congrArg (· ≫ snd _ _) (ht' i)
        simp only [Category.assoc, whiskerRight_snd] at e
        rw [e]
        exact rfl
    rw [← hs, Category.assoc, hG, reassoc_of% hr]
    exact hc i
  refine ⟨RelativeMorphism.Homotopy.mk G
    (hend ι₀ (fun _ => ι₀) a (ι₀_fst _) (fun _ => ι₀_comp _) (fun i => (H i).h₀))
    (hend ι₁ (fun _ => ι₁) b (ι₁_fst _) (fun _ => ι₁_comp _) (fun i => (H i).h₁))
    (by ext k ⟨⟨x, hx⟩, _⟩; exact False.elim hx)⟩

/-- A fibre in which every map from a finite simplicial set is null homotopic is weakly
contractible. -/
theorem isContractible_fibre {i : I}
    (hA : ∀ (S : SSet.{u}) [S.Finite] (s : S ⟶ A), (∀ z : S _⦋0⦌, π.app _ (s.app _ z) = i) →
      ∃ (v : A _⦋0⦌) (H : S ⊗ Δ[1] ⟶ A), π.app _ v = i ∧ ι₀ ≫ H = s ∧ ι₁ ≫ H = const v) :
    IsContractible (fibre π i : SSet.{u}) := by
  refine isContractible_of_finite_nullhomotopic fun S _ s => ?_
  obtain ⟨v, H, hv, h₀, h₁⟩ := hA S (s ≫ (fibre π i).ι) fun z => (s.app _ z).2
  have hz : ∀ (z : (S ⊗ Δ[1] : SSet.{u}) _⦋0⦌), π.app _ (H.app _ z) = i := by
    rintro ⟨z, τ⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective τ
    have e₀ : (H ≫ π).app _ (z, stdSimplex.obj₀Equiv.symm 0) = i := by
      rw [← InfinityCat.ι₀_app_zero]
      exact (congrArg (fun φ : S ⟶ A => π.app _ (φ.app _ z)) h₀).trans (s.app _ z).2
    have e₁ : (H ≫ π).app _ (z, stdSimplex.obj₀Equiv.symm 1) = i := by
      rw [← InfinityCat.ι₁_app_zero]
      exact (congrArg (fun φ : S ⟶ A => π.app _ (φ.app _ z)) h₁).trans
        ((congrArg (π.app _) (InitialVertex.const_app_zero v z)).trans hv)
    fin_cases j
    exacts [e₀, e₁]
  have hH : ∀ {n : SimplexCategoryᵒᵖ} (w : (S ⊗ Δ[1] : SSet.{u}).obj n),
      π.app n (H.app n w) = i := fun {n} w =>
    ((HigherCat.discrete_app_map (H ≫ π) (SimplexCategory.const ⦋0⦌ n.unop 0).op w).symm.trans
      (hz _) : _)
  refine ⟨⟨v, hv⟩, Subfunctor.lift H (by rintro n _ ⟨w, rfl⟩; exact hH w), ?_, ?_⟩
  · rw [← cancel_mono (fibre π i).ι, Category.assoc]
    exact h₀
  · rw [← cancel_mono (fibre π i).ι, Category.assoc]
    refine h₁.trans ?_
    ext n x
    rfl

end DiscreteBase

open DiscreteBase in
/-- A map over a discrete base is a weak equivalence when, in every fibre of its source and of
its target, every map from a finite simplicial set is null homotopic. -/
theorem isWeakEquivalence_of_finite_nullhomotopic_fibres {I : Type u} {A C : SSet.{u}}
    (f : A ⟶ C) (π : C ⟶ HigherCat.discrete.obj I)
    (hA : ∀ (i : I) (S : SSet.{u}) [S.Finite] (s : S ⟶ A),
      (∀ z : S _⦋0⦌, π.app _ (f.app _ (s.app _ z)) = i) → ∃ (v : A _⦋0⦌) (H : S ⊗ Δ[1] ⟶ A),
        π.app _ (f.app _ v) = i ∧ ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hC : ∀ (i : I) (S : SSet.{u}) [S.Finite] (s : S ⟶ C),
      (∀ z : S _⦋0⦌, π.app _ (s.app _ z) = i) → ∃ (v : C _⦋0⦌) (H : S ⊗ Δ[1] ⟶ C),
        π.app _ v = i ∧ ι₀ ≫ H = s ∧ ι₁ ≫ H = const v) :
    IsWeakEquivalence f := by
  intro L _
  have key : ∀ {X : SSet.{u}} {a b : X ⟶ L},
      Relation.EqvGen (fun a b => Nonempty (Homotopy a b)) a b → Nonempty (Homotopy a b) := by
    intro X a b hab
    induction hab with
    | rel _ _ h => exact h
    | refl _ => exact ⟨RelativeMorphism.Homotopy.refl _⟩
    | symm _ _ _ ih => exact KanHomotopy.homotopy_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact KanHomotopy.homotopy_trans ih₁ ih₂
  have cA : ∀ i, IsContractible (fibre (f ≫ π) i : SSet.{u}) := fun i =>
    isContractible_fibre _ (hA i)
  have cC : ∀ i, IsContractible (fibre π i : SSet.{u}) := fun i => isContractible_fibre _ (hC i)
  refine ⟨fun g => ?_, fun a b hab => ?_⟩
  · choose k hk using fun i => (cA i L).1 ((fibre (f ≫ π) i).ι ≫ g)
    obtain ⟨G, hG⟩ := exists_glue π fun i =>
      stdSimplex.isTerminalObj₀.from (fibre π i : SSet.{u}) ≫ k i
    refine ⟨G, .rel _ _ (nonempty_homotopy_of_fibres (f ≫ π) fun i => ?_)⟩
    let f' : (fibre (f ≫ π) i : SSet.{u}) ⟶ (fibre π i : SSet.{u}) :=
      Subfunctor.lift ((fibre (f ≫ π) i).ι ≫ f) (by rintro n _ ⟨x, rfl⟩; exact x.2)
    have hf' : (fibre (f ≫ π) i).ι ≫ f = f' ≫ (fibre π i).ι := rfl
    rw [reassoc_of% hf', hG, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (f' ≫ _) (stdSimplex.isTerminalObj₀.from _)]
    exact key (hk i)
  · refine .rel _ _ (nonempty_homotopy_of_fibres π fun i => key ?_)
    let f' : (fibre (f ≫ π) i : SSet.{u}) ⟶ (fibre π i : SSet.{u}) :=
      Subfunctor.lift ((fibre (f ≫ π) i).ι ≫ f) (by rintro n _ ⟨x, rfl⟩; exact x.2)
    have hf' : (fibre (f ≫ π) i).ι ≫ f = f' ≫ (fibre π i).ι := rfl
    obtain ⟨ka, hka⟩ := (cC i L).1 ((fibre π i).ι ≫ a)
    obtain ⟨kb, hkb⟩ := (cC i L).1 ((fibre π i).ι ≫ b)
    refine .trans _ _ _ (.symm _ _ hka) (.trans _ _ _ (eqvGen_homotopy_precomp _ ?_) hkb)
    refine (cA i L).2 _ _ ?_
    have e := eqvGen_homotopy_precomp (fibre (f ≫ π) i).ι hab
    rw [reassoc_of% hf', reassoc_of% hf'] at e
    have ea := eqvGen_homotopy_precomp f' hka
    have eb := eqvGen_homotopy_precomp f' hkb
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (f' ≫ _)
      (stdSimplex.isTerminalObj₀.from _)] at ea eb
    exact .trans _ _ _ ea (.trans _ _ _ e (.symm _ _ eb))

end SSet
