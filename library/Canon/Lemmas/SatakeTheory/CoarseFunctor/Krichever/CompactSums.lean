import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick

/-!
# Maps from compact objects to values of exact functors

In a triangulated category with coproducts let `O` be a compact object without maps from its
negative shifts, and call an object connective if it has no maps from these.  Every connective
object `K` receives an arrow from a coproduct of copies of `O` through which all maps from `O`
factor, and its cone is the suspension of a connective object.  So if an exact functor `F` keeps
coproducts and takes connective objects to objects without maps from the negative shifts of a
compact object `T`, then every map from `T` to `F K` is a finite sum of maps that factor through
`F O`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_sum_comp_map`: the sums.
-/

universe w

open CategoryTheory Category Limits Pretriangulated
open CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Maps between shifts of two objects. -/
theorem subsingleton_shift_hom_shift_iff {C : Type*} [Category* C] [HasShift C ℤ] {a b m : ℤ}
    (h : a = b + m) (X Y : C) : Subsingleton (X⟦a⟧ ⟶ Y⟦m⟧) ↔ Subsingleton (X⟦b⟧ ⟶ Y) :=
  ((((shiftFunctorAdd' C b m a h.symm).app X).homCongr (Iso.refl _)).trans
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C m)).homEquiv.symm).subsingleton_congr

/-- Compact objects without maps to the members of a coproduct have none to the coproduct. -/
theorem subsingleton_hom_sigma {C : Type*} [Category* C] [Preadditive C] {X : C}
    (hX : factorsFiniteSums.{w} C X) {J : Type w} (Y : J → C) [HasCoproduct Y]
    (h : ∀ j, Subsingleton (X ⟶ Y j)) : Subsingleton (X ⟶ ∐ Y) := by
  refine subsingleton_of_forall_eq 0 fun f => ?_
  obtain ⟨s, hs⟩ := hX Y f
  rw [← hs, sigmaRestrict, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [← assoc, (h j).elim (f ≫ sigmaProj Y j) 0, zero_comp]

/-- Maps from a compact object to the value of a functor at a coproduct are finite sums. -/
theorem exists_sum_comp_sigma {C D : Type*} [Category* C] [Category* D] [Preadditive D] {F : C ⥤ D}
    {T : D} (hT : factorsFiniteSums.{w} D T) {J : Type w} (Y : J → C) [HasCoproduct Y]
    [HasCoproduct fun j => F.obj (Y j)] [PreservesColimit (Discrete.functor Y) F]
    (s : T ⟶ F.obj (∐ Y)) :
    ∃ (t : Finset J) (c : ∀ j, T ⟶ F.obj (Y j)), s = ∑ j ∈ t, c j ≫ F.map (Sigma.ι Y j) := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' ≫ sigmaComparison F Y :=
    ⟨s ≫ inv (sigmaComparison F Y), by rw [assoc, IsIso.inv_hom_id, comp_id]⟩
  obtain ⟨t, ht⟩ := hT (fun j => F.obj (Y j)) s
  refine ⟨t, fun j => s ≫ sigmaProj _ j, ?_⟩
  conv_lhs => rw [← ht, sigmaRestrict, Preadditive.comp_sum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [← ι_comp_sigmaComparison, assoc, assoc, assoc]

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [HasZeroObject C] [HasZeroObject D] [Pretriangulated C]
  [Pretriangulated D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]

/-- The cone of a cover of a connective object by copies of a compact object has no maps from this
object and its negative shifts. -/
theorem subsingleton_hom_cone {O K : C} (hO : factorsFiniteSums.{w} C O)
    (hO' : ∀ n : ℤ, n < 0 → Subsingleton (O⟦n⟧ ⟶ O))
    (hK : ∀ n : ℤ, n < 0 → Subsingleton (O⟦n⟧ ⟶ K)) {J : Type w} {a : J → (O ⟶ K)}
    (ha : Function.Surjective a) {Z : C} {q : K ⟶ Z} {δ : Z ⟶ (∐ fun _ : J => O)⟦(1 : ℤ)⟧}
    (hZ : Triangle.mk (Sigma.desc a) q δ ∈ distTriang C) {n : ℤ} (hn : n ≤ 0) :
    Subsingleton (O⟦n⟧ ⟶ Z) := by
  refine subsingleton_of_forall_eq 0 fun f => ?_
  have h₁ : Subsingleton (O⟦n⟧ ⟶ (∐ fun _ : J => O)⟦(1 : ℤ)⟧) :=
    (subsingleton_shift_hom_shift_iff (b := n - 1) (by ring) _ _).2
      (subsingleton_hom_sigma ((factorsFiniteSums.{w} C).le_shift _ _ hO) _
        fun _ => hO' _ (by omega))
  obtain ⟨g, rfl⟩ : ∃ g : O⟦n⟧ ⟶ K, f = g ≫ q :=
    Triangle.coyoneda_exact₃ _ hZ f (h₁.elim _ _)
  obtain hn | rfl := hn.lt_or_eq
  · have := hK n hn
    rw [Subsingleton.elim g 0, zero_comp]
  · obtain ⟨j, hj⟩ := ha ((shiftFunctorZero C ℤ).inv.app O ≫ g)
    have h₀ : Sigma.desc a ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hZ
    rw [← cancel_epi ((shiftFunctorZero C ℤ).inv.app O), ← assoc, ← hj,
      ← Sigma.ι_desc a j, assoc, h₀, comp_zero, comp_zero]

/-- **Maps from a compact object to a value of an exact functor** at a connective object are finite
sums of maps through the value at the generator. -/
theorem exists_sum_comp_map {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] {O K : C} {T : D}
    (hO : factorsFiniteSums.{w} C O) (hT : factorsFiniteSums.{w} D T)
    (hO' : ∀ n : ℤ, n < 0 → Subsingleton (O⟦n⟧ ⟶ O))
    (hK : ∀ n : ℤ, n < 0 → Subsingleton (O⟦n⟧ ⟶ K)) [Small.{w} (O ⟶ K)]
    (hF : ∀ X : C, (∀ n : ℤ, n < 0 → Subsingleton (O⟦n⟧ ⟶ X)) →
      Subsingleton (T⟦(-1 : ℤ)⟧ ⟶ F.obj X)) (s : T ⟶ F.obj K) :
    ∃ (n : ℕ) (c : Fin n → (T ⟶ F.obj O)) (a : Fin n → (O ⟶ K)), s = ∑ i, c i ≫ F.map (a i) := by
  let a := (equivShrink.{w} (O ⟶ K)).symm
  obtain ⟨Z, q, δ, hZ⟩ := distinguished_cocone_triangle (Sigma.desc a)
  have h : Subsingleton (T ⟶ F.obj Z) := by
    have h₁ := hF (Z⟦(-1 : ℤ)⟧) fun n hn =>
      (subsingleton_shift_hom_shift_iff (b := n + 1) (by ring) _ _).2
        (subsingleton_hom_cone hO hO' hK a.surjective hZ (by omega))
    exact (Functor.FullyFaithful.ofFullyFaithful
      (shiftFunctor D (-1 : ℤ))).homEquiv.subsingleton_congr.2 (((Iso.refl _).homCongr
        ((F.commShiftIso (-1 : ℤ)).app Z)).subsingleton_congr.1 h₁)
  obtain ⟨s', hs'⟩ : ∃ s' : T ⟶ F.obj (∐ fun _ => O), s = s' ≫ F.map (Sigma.desc a) :=
    Triangle.coyoneda_exact₂ _ (F.map_distinguished _ hZ) s (h.elim _ _)
  obtain ⟨t, c, hc⟩ := exists_sum_comp_sigma hT _ s'
  refine ⟨t.card, fun i => c (t.equivFin.symm i), fun i => a (t.equivFin.symm i), ?_⟩
  rw [hs', hc, Preadditive.sum_comp, ← Finset.sum_coe_sort, ← t.equivFin.symm.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [assoc, ← F.map_comp, Sigma.ι_desc]

end SatakeTheory.CoarseFunctor

end
