import Canon.Lemmas.SatakeTheory.CrystalMaps.FieldSums

/-!
# Objects over a field in degree zero

Let `O` be a compact generator of a triangulated category with a field as endomorphisms and without
arrows between different shifts.  If an object has no arrows from the other shifts of `O`, a basis
of the arrows from `O` exhibits it as a coproduct of copies of `O`.

## Main result

* `MainEquivalence.nonempty_isColimit_of_bijective_sum`
-/

universe w

noncomputable section

open CategoryTheory Category Limits Pretriangulated LanglandsTheory SatakeTheory
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

namespace MainEquivalence

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
  [HasCoproducts.{w} C] {O : C} {K : Type*} [Field K] {ρ : K →+* End O}
  (hρ : Function.Bijective ρ) (hc : factorsFiniteSums.{w} C O)
  (hgen : ∀ X : C, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ X), f = 0) → IsZero X)
  (hO : ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0)

include hρ hc hgen hO in
/-- **A basis of the arrows from the generator** exhibits an object without arrows from its other
shifts as a coproduct of copies. -/
theorem nonempty_isColimit_of_bijective_sum {V : C}
    (hV : ∀ n : ℤ, n ≠ 0 → Subsingleton (O⟦n⟧ ⟶ V)) {I : Type*} [Small.{w} I] {v : I → (O ⟶ V)}
    (hv : Function.Bijective fun c : I →₀ K => c.sum fun i a => (ρ a : O ⟶ O) ≫ v i) :
    Nonempty (IsColimit (Cofan.mk V v)) := by
  let J := Shrink.{w} I
  let u : J → (O ⟶ V) := v ∘ (equivShrink I).symm
  have hu : Function.Bijective fun c : J →₀ K => c.sum fun j a => (ρ a : O ⟶ O) ≫ u j := by
    refine (congrArg Function.Bijective (funext fun c => ?_)).mp
      (hv.comp (Finsupp.equivCongrLeft (M := K) (equivShrink I).symm).bijective)
    exact Finsupp.sum_equivMapDomain (equivShrink I).symm c fun i a => (ρ a : O ⟶ O) ≫ v i
  have huv : (fun i => u (equivShrink I i)) = v := funext fun i =>
    congrArg v ((equivShrink I).symm_apply_apply i)
  suffices h : Nonempty (IsColimit (Cofan.mk V u)) from
    huv ▸ h.map fun h => Cofan.isColimitEquivOfEquiv (equivShrink I) _ h
  let : ∀ n : ℤ, Module K (O⟦n⟧ ⟶ V) := fun n => scalarModule ρ n V
  have hb (n : ℤ) : ∃ b : Module.Basis {_j : J // n = 0} K (O⟦n⟧ ⟶ V),
      ∀ j, b j = ((shiftFunctorZero' C n j.2).app O).hom ≫ u j.1 := by
    rcases eq_or_ne n 0 with rfl | hn
    · let e : O⟦(0 : ℤ)⟧ ≅ O := (shiftFunctorZero' C 0 rfl).app O
      let l := Finsupp.linearCombination K fun j => e.hom ≫ u j
      have hl : Function.Bijective l := by
        refine (congrArg Function.Bijective (funext fun c => ?_)).mp
          (e.symm.homFromEquiv.bijective.comp hu)
        refine (Preadditive.comp_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
        have h := (shiftFunctorZero' C (0 : ℤ) rfl).hom.naturality (ρ (c j) : O ⟶ O)
        exact (assoc _ _ _).symm.trans ((congrArg (· ≫ u j) h.symm).trans (assoc _ _ _))
      exact ⟨(Module.Basis.ofRepr (LinearEquiv.ofBijective l hl).symm).reindex
        ⟨fun j => ⟨j, rfl⟩, fun j => j.1, fun _ => rfl, fun _ => rfl⟩, fun j => by
          simp [l, e]⟩
    · have := hV n hn
      have : IsEmpty {_j : J // n = 0} := ⟨fun j => hn j.2⟩
      exact ⟨Module.Basis.empty _, isEmptyElim⟩
  choose b hb using hb
  obtain ⟨h⟩ := nonempty_isColimit_of_basis hρ hc hgen hO b
  let e (j : Σ n : ℤ, {_j : J // n = 0}) : O⟦j.1⟧ ≅ O := (shiftFunctorZero' C j.1 j.2.2).app O
  refine ⟨Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc h fun j => (e j).hom ≫ s.inj j.2.1)
    (fun s j => ?_) fun s m hm => Cofan.IsColimit.hom_ext h _ _ fun j => ?_⟩
  · have h₁ : b 0 ⟨j, rfl⟩ ≫ _ = _ :=
      Cofan.IsColimit.fac h (fun j => (e j).hom ≫ s.inj j.2.1) ⟨0, j, rfl⟩
    rw [hb, assoc] at h₁
    exact (cancel_epi (e ⟨0, j, rfl⟩).hom).1 h₁
  · have h₁ : b j.1 j.2 ≫ m = (e j).hom ≫ s.inj j.2.1 := by
      rw [hb, assoc]
      exact congrArg ((e j).hom ≫ ·) (hm j.2.1)
    exact h₁.trans (Cofan.IsColimit.fac h (fun j => (e j).hom ≫ s.inj j.2.1) j).symm

end MainEquivalence
