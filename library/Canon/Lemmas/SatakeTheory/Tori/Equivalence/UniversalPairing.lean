import Canon.Lemmas.SatakeTheory.Tori.Equivalence.UnitPairing
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Classes of degree two that detect morphisms of degree minus one

Let a morphism `κ : e ⟶ V O` represent the values of a functor `V`, where `e` is a unit: it has only
scalar endomorphisms and no maps to its other shifts.  Let `V K` be isomorphic to `e`, and let
`F` be a triangulated functor with `F K ≅ K` and a universal morphism `η : O ⟶ F O`.  Then `η`
kills no morphism `O⟦1⟧ ⟶ O` if `F` takes no combination of given classes of degree two on `K`,
other than zero, to a class that pairs to zero with all these morphisms.

## Main results

* `SatakeTheory.Tori.bijective_shift_of_represents`: shifts of universal morphisms.
* `SatakeTheory.Tori.eq_zero_of_comp_universal`: morphisms of degree minus one are detected.
-/

open CategoryTheory Category Limits Pretriangulated

namespace SatakeTheory.Tori

variable {P C : Type*} [Category* P] [Category* C] [HasShift P ℤ] [HasShift C ℤ] {V : P ⥤ C}
  [V.CommShift ℤ] {O K : P} {e : C} {κ : e ⟶ V.obj O}
  (hκ : ∀ N, Function.Bijective fun w : O ⟶ N => κ ≫ V.map w)

include hκ

/-- Shifts of universal morphisms are universal. -/
theorem bijective_shift_of_represents (n : ℤ) (N : P) : Function.Bijective fun w : O⟦n⟧ ⟶ N =>
    κ⟦n⟧' ≫ (V.commShiftIso n).inv.app O ≫ V.map w := by
  obtain ⟨M, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := shiftFunctor P n) N
  have ha : Function.Bijective fun w : O ⟶ M => w⟦n⟧' ≫ i.hom :=
    (i.homToEquiv (Z := O⟦n⟧)).bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor P n)).map_bijective O M)
  refine (Function.Bijective.of_comp_iff _ ha).1 (Eq.mp (congrArg Function.Bijective
    (funext fun w => ?_)) (((((V.commShiftIso n).app M).symm ≪≫ V.mapIso i).homToEquiv
      (Z := e⟦n⟧)).bijective.comp (((Functor.FullyFaithful.ofFullyFaithful
        (shiftFunctor C n)).map_bijective _ _).comp (hκ M))))
  simp

variable [Preadditive P] [Preadditive C] [∀ n : ℤ, (shiftFunctor P n).Additive] [V.Additive]
  (i : V.obj K ≅ e) (he : ∀ n : ℤ, n ≠ 0 → ∀ θ : e ⟶ e⟦n⟧, θ = 0)

include i he

/-- There are no morphisms between other shifts of `O` and `K`. -/
theorem eq_zero_of_represents {m n : ℤ} (h : m ≠ n) (x : O⟦m⟧ ⟶ K⟦n⟧) : x = 0 := by
  let a := (shiftFunctorCompIsoId P m (-m) (by omega)).app O
  let b := (shiftFunctorAdd' P n (-m) (n - m) (by omega)).app K
  have hy : a.inv ≫ x⟦-m⟧' ≫ b.inv = 0 := (hκ _).1 (by
    dsimp only
    rw [V.map_zero, comp_zero, ← cancel_mono ((V.commShiftIso (n - m)).hom.app K ≫
      (shiftFunctor C (n - m)).map i.hom), zero_comp]
    exact he (n - m) (sub_ne_zero.2 h.symm) _)
  refine (shiftFunctor P (-m)).map_injective ?_
  rw [Functor.map_zero, ← cancel_epi a.inv, ← cancel_mono b.inv, comp_zero, zero_comp, assoc]
  exact hy

variable [HasZeroObject P] [Pretriangulated P]

/-- **Morphisms of degree minus one are detected** by a universal morphism `η : O ⟶ F O` if `F`
takes no combination of classes of degree two on `K`, other than zero, to a class that pairs to zero
with all of them. -/
theorem eq_zero_of_comp_universal {k : Type*} [Field k] {J : Type*} [Fintype J] (he₀ : 𝟙 e ≠ 0)
    -- classes of degree two
    {K₂ : P} (i₂ : K₂ ≅ K⟦(2 : ℤ)⟧) {s : k →+* End K₂}
    (hs : ∀ θ : V.obj K₂ ⟶ V.obj K₂, ∃ c, θ = V.map (s c)) {t : J → (K ⟶ K₂)}
    -- a functor
    {F : P ⥤ P} [F.CommShift ℤ] [F.IsTriangulated] (hK : Nonempty (F.obj K ≅ K))
    {η : O ⟶ F.obj O} (hη : ∀ N, Function.Bijective fun w : O ⟶ N => η ≫ F.map w)
    -- the morphisms of degree minus one
    (hO : ∀ x : O⟦(1 : ℤ)⟧ ⟶ O⟦(1 : ℤ)⟧, x ≠ 0 → IsIso x) {g : J → (O⟦(1 : ℤ)⟧ ⟶ O)}
    (hg : ∀ v, ∃ x : J → (O⟦(1 : ℤ)⟧ ⟶ O⟦(1 : ℤ)⟧), v = ∑ j, x j ≫ g j)
    (h : ∀ (a : J → k) {M : P} {p : M ⟶ F.obj K} {δ : F.obj K₂ ⟶ M⟦(1 : ℤ)⟧},
      Triangle.mk p (F.map (∑ j, t j ≫ s (a j))) δ ∈ distTriang P → ∀ f : O ⟶ M, f ≫ p ≠ 0 →
        (∀ v : O⟦(1 : ℤ)⟧ ⟶ O, v ≫ f = 0) → a = 0)
    {v : O⟦(1 : ℤ)⟧ ⟶ O} (hv : v ≫ η = 0) : v = 0 := by
  obtain ⟨iK⟩ := hK
  -- a morphism from `O` to `K`
  obtain ⟨u, hu⟩ : ∃ u : O ⟶ K, κ ≫ V.map u = i.inv := (hκ K).2 i.inv
  have hu₀ : u ≠ 0 := by
    rintro rfl
    refine he₀ ?_
    rw [← i.inv_hom_id, ← hu, V.map_zero, comp_zero, zero_comp]
  have h₂ (m : ℤ) (hm : m ≠ 2) (x : O⟦m⟧ ⟶ K₂) : x = 0 := by
    rw [← cancel_mono i₂.hom, zero_comp]
    exact eq_zero_of_represents hκ i he hm _
  have ht (j : J) : u ≫ t j = 0 := by
    rw [← cancel_epi ((shiftFunctorZero P ℤ).hom.app O), comp_zero]
    exact h₂ 0 (by decide) _
  have h₁ (x : O⟦(1 : ℤ)⟧ ⟶ K) : x = 0 := by
    rw [← cancel_mono ((shiftFunctorZero P ℤ).inv.app K), zero_comp]
    exact eq_zero_of_represents hκ i he (by decide) _
  let j₂ : F.obj K₂ ≅ K₂ :=
    F.mapIso i₂ ≪≫ (F.commShiftIso (2 : ℤ)).app K ≪≫ (shiftFunctor P (2 : ℤ)).mapIso iK ≪≫ i₂.symm
  -- and one of degree two
  let r : e⟦(2 : ℤ)⟧ ≅ V.obj K₂ := ((shiftFunctor C (2 : ℤ)).mapIso i).symm ≪≫
    ((V.commShiftIso (2 : ℤ)).app K).symm ≪≫ V.mapIso i₂.symm
  obtain ⟨u₂, hu₂⟩ := (bijective_shift_of_represents hκ 2 K₂).2 r.hom
  have hgen (w : O⟦(2 : ℤ)⟧ ⟶ K₂) : ∃ c, w = u₂ ≫ s c := by
    obtain ⟨c, hc⟩ := hs (r.inv ≫ κ⟦(2 : ℤ)⟧' ≫ (V.commShiftIso (2 : ℤ)).inv.app O ≫ V.map w)
    refine ⟨c, (bijective_shift_of_represents hκ 2 K₂).1 ?_⟩
    dsimp only at hu₂ ⊢
    rw [V.map_comp, reassoc_of% hu₂, ← hc, r.hom_inv_id_assoc]
  let φ : O⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧ ≅ O⟦(2 : ℤ)⟧ :=
    ((shiftFunctorAdd' P (1 : ℤ) 1 2 (by omega)).app O).symm
  let η₂ : O⟦(2 : ℤ)⟧ ⟶ F.obj (O⟦(2 : ℤ)⟧) := η⟦(2 : ℤ)⟧' ≫ (F.commShiftIso (2 : ℤ)).inv.app O
  refine eq_zero_of_comp_unit_eq_zero hO hg (F := F) (η := η) (u := u) (s := s) (t := t) ht
    (fun x => ?_) (fun x => ?_) (x₀ := φ.hom ≫ η₂ ≫ F.map u₂) (fun x => ?_) (fun a ha => ?_) hv
  · rw [← cancel_mono iK.hom, zero_comp]
    exact h₁ _
  · rw [← cancel_mono j₂.hom, zero_comp]
    exact h₂ 1 (by decide) _
  · obtain ⟨w, hw⟩ := (bijective_shift_of_represents hη 2 K₂).2 (φ.inv ≫ x)
    obtain ⟨c, rfl⟩ := hgen w
    refine ⟨c, ?_⟩
    rw [← cancel_epi φ.inv, ← hw]
    simp [η₂]
  · obtain ⟨M, p, δ, hM⟩ := distinguished_cocone_triangle₁ (F.map (∑ j, t j ≫ s (a j)))
    obtain ⟨f, hf⟩ : ∃ f : O ⟶ M, η ≫ F.map u = f ≫ p := Triangle.coyoneda_exact₂ _ hM _ (by
      change (η ≫ F.map u) ≫ F.map (∑ j, t j ≫ s (a j)) = 0
      rw [assoc, ← F.map_comp, Preadditive.comp_sum, Finset.sum_eq_zero fun j _ => by
        rw [← assoc, ht, zero_comp], F.map_zero, comp_zero])
    refine h a hM f (fun h₀ => hu₀ ((hη K).1 ?_)) (ha hM f hf.symm)
    dsimp only
    rw [hf, h₀, F.map_zero, comp_zero]

end SatakeTheory.Tori
