import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.UnitInvertible
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.UnitAlgebra

/-!
# Functors that keep the values of sheaves

Let `W` be a perfect stack and let the transform of an invertible class on `W × D`, trivial at a
point of `D`, be an equivalence.  Let `F` be a functor of sheaves on `W` that changes neither global
sections nor the values of the transform along maps into `D`, which detect isomorphisms.  Then a
constant sheaf `O` has a universal morphism `O ⟶ F O`.  It is invertible if the endomorphisms of `O`
are generated in degree minus one and it kills none of these.

## Main results

* `SatakeTheory.Tori.exists_isIso_unit`
-/

universe u

open CategoryTheory Limits Opposite InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {W D : Prestack k}

/-- The constant sheaf with a given value. -/
abbrev constantSheaf (W : Prestack k) (K : qcohHo.obj (op (point k))) : qcohHo.obj (op W) :=
  (sheafPullback (toPoint W)).obj K

/-- **A functor that keeps the values of sheaves** has a universal morphism `O ⟶ F O` for constant
sheaves `O`, which is invertible if it kills no endomorphism of degree minus one and these generate
all others. -/
theorem exists_isIso_unit (hW : IsPerfectArtinStack W)
    -- an equivalence given by an invertible class
    (c : (SheafClasses (prod W D))ˣ) {e : point k ⟶ D}
    (he : pullbackClass (prod.map (𝟙 W) e) (c : SheafClasses (prod W D)) = 1)
    {R : qcohHo.obj (op (prod W D)) ⥤ qcohHo.obj (op D)} (A : sheafPullback (prod.snd W D) ⊣ R)
    [(classTransform (c : SheafClasses (prod W D)) R).IsEquivalence]
    {Γ : qcohHo.obj (op W) ⥤ qcohHo.obj (op (point k))} (AΓ : sheafPullback (toPoint W) ⊣ Γ)
    -- its values along maps into `D`
    {ι : Type*} {S : ι → Prestack k} (a : ∀ t, S t ⟶ D)
    {G : ∀ t, qcohHo.obj (op W) ⥤ qcohHo.obj (op (S t))}
    (hG : ∀ {M N : qcohHo.obj (op W)} (f : M ⟶ N), (∀ t, IsIso ((G t).map f)) → IsIso f)
    {R' : ∀ t, qcohHo.obj (op (prod W (S t))) ⥤ qcohHo.obj (op (S t))}
    (A' : ∀ t, sheafPullback (prod.snd W (S t)) ⊣ R' t)
    (g : ∀ t, Nonempty (G t ≅
      classTransform (pullbackClass (prod.map (𝟙 W) (a t)) (c : SheafClasses (prod W D))) (R' t)))
    [∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
    [∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
    [∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
    [∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
    [∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
    [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
    -- a functor that keeps global sections and these values
    (F : qcohHo.obj (op W) ⥤ qcohHo.obj (op W)) [F.Additive] [F.CommShift ℤ]
    (i : Nonempty (F ⋙ Γ ≅ Γ)) (hF : ∀ t, Nonempty (F ⋙ G t ≅ G t))
    -- a constant sheaf
    {K : qcohHo.obj (op (point k))} (hK : ∀ x, (∀ (n : ℤ) (g : K⟦n⟧ ⟶ x), g = 0) → IsZero x)
    (hend : ∀ v : constantSheaf W K ⟶ constantSheaf W K, ∃ w, (sheafPullback (toPoint W)).map w = v)
    (hO : ∀ v : constantSheaf W K ⟶ constantSheaf W K, v ≠ 0 → IsIso v)
    (h₀ : ∀ n : ℤ, n < 0 → ∀ v : (constantSheaf W K)⟦n⟧ ⟶ constantSheaf W K, v = 0) {J : Type*}
    [Fintype J] {v : J → ((constantSheaf W K)⟦(1 : ℤ)⟧ ⟶ constantSheaf W K)}
    (hv : ∀ (n : ℕ) (f : (constantSheaf W K)⟦(n : ℤ)⟧⟦(1 : ℤ)⟧ ⟶ constantSheaf W K),
      ∃ g : J → ((constantSheaf W K)⟦(n : ℤ)⟧ ⟶ constantSheaf W K),
        f = ∑ j, (g j)⟦(1 : ℤ)⟧' ≫ v j)
    (h₁ : ∀ η : constantSheaf W K ⟶ F.obj (constantSheaf W K),
      (∀ M, Function.Bijective fun g : constantSheaf W K ⟶ M => η ≫ F.map g) →
        ∀ v : (constantSheaf W K)⟦(1 : ℤ)⟧ ⟶ constantSheaf W K, v ≫ η = 0 → v = 0) :
    ∃ η : constantSheaf W K ⟶ F.obj (constantSheaf W K),
      IsIso η ∧ ∀ M, Function.Bijective fun g : constantSheaf W K ⟶ M => η ≫ F.map g := by
  obtain ⟨i⟩ := i
  obtain ⟨η, hη, hs⟩ := exists_universal_of_iso AΓ F i K
  refine ⟨η, ?_, hη⟩
  have := isIso_map_rightAdjoint_of_bijective AΓ hK η
    (bijective_comp_unit F hη (fun v => ?_) hO h₀ hv (h₁ η hη))
  · exact isIso_of_isIso_sections hW c he A AΓ η a hG A' g fun t => ⟨(hF t).some.app _⟩
  · obtain ⟨w, rfl⟩ := hend v
    exact hs w

end SatakeTheory.Tori

end
