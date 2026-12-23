import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PowerBasis

/-!
# Coefficients of functions outside the gaps

Let a functor on the D-modules on a curve be like the fibre at a point `x`.  It carries the
differential operators with zeros of order at least `n` at `x` to an object whose maps have
coefficients.  If the expansions at `x` of the functions regular away from `x` have a complement
spanned by powers of the coordinate, then the maps of D-modules from these operators to the
functions are given by their coefficients in the other degrees.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_comp_shift`: maps to shifts.
* `SatakeTheory.CoarseFunctor.IsPowerBasis.bijective_poleCoef_gaps`: the coefficients.
-/

universe w u

open AlgebraicGeometry CategoryTheory Limits Opposite
open ClassicalLanglands DerivedGeometry DerivedGeometry.SmoothCrystals LaurentSeries

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Maps to the shifts of an object are given by arbitrary values on vectors if this holds for the
object itself and there are no others. -/
theorem bijective_comp_shift {C D I : Type*} [Category* C] [Category* D] [Preadditive C]
    [HasShift C ℤ] {G : C ⥤ D} {A O : C} {u : D} {c : I → (u ⟶ G.obj A)}
    (h : Function.Bijective fun (f : A ⟶ O) i => c i ≫ G.map f)
    (h₁ : ∀ m : ℤ, m ≠ 0 → Subsingleton (A ⟶ O⟦m⟧))
    (h₂ : ∀ m : ℤ, m ≠ 0 → Subsingleton (u ⟶ G.obj (O⟦m⟧))) (m : ℤ) :
    Function.Bijective fun (f : A ⟶ O⟦m⟧) i => c i ≫ G.map f := by
  obtain rfl | hm := eq_or_ne m 0
  · let e := (shiftFunctorZero C ℤ).app O
    have := (Equiv.piCongrRight fun _ : I => (G.mapIso e.symm).homToEquiv (Z := u)).bijective.comp
      (h.comp e.homToEquiv.bijective)
    convert! this using 1
    funext f i
    change _ = (c i ≫ G.map (f ≫ e.hom)) ≫ G.map e.inv
    rw [Category.assoc, ← G.map_comp, Category.assoc, e.hom_inv_id, Category.comp_id]
  · have := h₁ m hm
    have := h₂ m hm
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
  [X.left.IsSeparated] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)
  (hW₀ : ∀ y, y ∈ W₀ ↔ y ≠ ratPointImage x) (hW : W₀ ⊔ W₁ = ⊤)
  [Nonempty W₀] [Nonempty W₁] [hne : Nonempty (W₀ ⊓ W₁ : X.left.Opens)] {s : Γ(X.left, W₁)}
  (hs : W₀ ⊓ W₁ ≤ X.left.basicOpen s)
  (hx : ratPointImage x ∈ W₁) (hst : X.left.presheaf.germ W₁ _ hx s = t)
  {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  {Φ : DModule X ⥤ D} {u : D} [∀ n : ℤ, IsIso (Φ.map (gluedSnd h₀ h₁ (polePower hs n)))]
  [IsIso (Φ.map (extendUnit h₁ (DModule.structureSheaf X)))]
  {σ : Γ(X.left, W₁) →+* PowerSeries k} {δ : ℕ → (u ⟶ Φ.obj (extendOperators h₁))}
  (hδ : IsPowerBasis h₁ Φ σ s δ) (hσ : σ s = PowerSeries.X)
  (hE : ∀ f, ht.laurentExpansion (X.left.germToFunctionField W₁ f) = σ f)
  (ho : ∀ a b : u ⟶ Φ.obj (DModule.structureSheaf X), a ≠ 0 → ∃ c : k, b = c • a)

include hW₀ hW hx hst hδ hσ hE ho in
/-- **The coefficients outside the gaps** of maps from operators with zeros to the functions are
arbitrary and determine the map. -/
theorem IsPowerBasis.bijective_poleCoef_gaps {J : Set ℤ} {M n : ℤ} (hJ : ∀ m ∈ J, -M ≤ m)
    (hn : M ≤ n) (h : ∀ w : k⸨X⸩, ∃ a : Γ(X.left, W₀), ∀ m ∉ J,
      (ht.laurentExpansion (X.left.germToFunctionField W₀ a)).coeff m = w.coeff m)
    (h' : ∀ a : Γ(X.left, W₀), (∀ m ∉ J,
      (ht.laurentExpansion (X.left.germToFunctionField W₀ a)).coeff m = 0) → a = 0) :
    Function.Bijective fun (l : glued h₀ h₁ (polePower hs (-n)) ⟶ DModule.structureSheaf X)
      (i : {i : ℤ // -n ≤ i ∧ i ∉ J}) => poleCoef h₀ h₁ hs δ n i ≫ Φ.map l := by
  have i₀ := isIso_operatorSections_gluedFst h₀ h₁ (polePower hs (-n) : OperatorsOn (W₀ ⊓ W₁))
  have i₁ := isIso_operatorSections_gluedSnd h₀ h₁ (σ := polePower hs (-n)) (Units.isUnit _)
  obtain ⟨g₀, hg₀⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 i₀).2
    (1 : OperatorsOn (W₀ ⊓ W₀))
  obtain ⟨g₁, hg₁⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 i₁).2
    (1 : OperatorsOn (W₁ ⊓ W₁))
  let e := asIso (Φ.map (extendUnit h₁ (DModule.structureSheaf X)))
  let o := (δ 0 ≫ Φ.map (timesFunction h₁ 1)) ≫ e.inv
  have ho₀ : o ≠ 0 := fun h => by
    refine (hδ.comp_one 0).1 ?_ rfl
    rw [← cancel_mono e.inv, zero_comp]
    exact h
  have hc (l : glued h₀ h₁ (polePower hs (-n)) ⟶ DModule.structureSheaf X) (i : ℤ) :
      poleCoef h₀ h₁ hs δ n i ≫ Φ.map l = (ht.laurentExpansion
        (X.left.germToFunctionField W₀ (poleFunction h₀ h₁ hs g₀ l))).coeff i • o := by
    have h := hδ.poleCoef_comp_hom h₀ h₁ hs hσ (E := ht.laurentExpansion) hE hW hg₀ hg₁ l i
    rw [Φ.map_comp, ← Category.assoc] at h
    exact ((Iso.eq_comp_inv e).2 h).trans (Linear.smul_comp _ _ _ _ _ _)
  have hb : Function.Bijective fun c : k => c • o :=
    ⟨smul_left_injective k ho₀, fun b => (ho o b ho₀).imp fun _ h => h.symm⟩
  have := (Equiv.piCongrRight fun _ : {i : ℤ // -n ≤ i ∧ i ∉ J} =>
    Equiv.ofBijective _ hb).bijective.comp (bijective_coeff_poleFunction ht h₀ h₁ hW₀ hW hs hx hst
      hg₀ hg₁ hJ (neg_le_neg hn) h h')
  convert! this using 1
  funext l i
  exact hc l i

end SatakeTheory.CoarseFunctor

end
