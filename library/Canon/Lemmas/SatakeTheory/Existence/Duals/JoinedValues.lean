import Canon.Lemmas.SatakeTheory.Existence.Duals.AddedProducts
import Canon.Lemmas.SatakeTheory.Existence.Duals.ValueJoins

/-!
# Joins of values at one label

Values of a functor of one label that are joined at one label, in any order, give the value at the
tensor product.

## Main results

* `SatakeTheory.OneLabelFunctor.IsValueJoin.exists_iso`: joins of values at one label are values.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] {𝒳 : Type u₂} [Category.{v₂} 𝒳] [MonoidalCategory C]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P} (hP : HasTuples P) {m p : ℕ}

include hP

/-- Values joined in order at one label. -/
theorem IsValueTuple.exists_value {V : Fin (m + 1) → C} {T : 𝒳} (hT : F.IsValueTuple V T)
    {f : steps (m + 1) ⟶ single oneLabel} (hf : IsOrdered f fun _ => (0 : Fin 1)) :
    ∃ (W : C) (a : T ⟶ F.toFunctor.obj W), P.IsStronglyCocartesian f a := by
  induction m generalizing T with
  | zero =>
    obtain ⟨π, hπ⟩ := hT.2 0
    have e : f = positionMap (steps 1) (0 : Fin 1) :=
      hf.eq ⟨fun a => ⟨index_positionMap.2 (Subsingleton.elim (α := Fin 1) _ _),
        Subsingleton.elim (α := Fin 1) _ _⟩, followsRank_of_injective
          (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _) _⟩
    exact ⟨V 0, π, e ▸ hπ⟩
  | succ m ih =>
    obtain ⟨π, hπ⟩ := hT.2 (Fin.last (m + 1))
    obtain ⟨T', t', ht'⟩ :=
      hP.hasImages (selectSteps (Fin.castSuccOrderEmb (n := m + 1)).toEmbedding) T hT.1
    obtain ⟨f', hf'⟩ := exists_isOrdered (c := oneLabel.{w}) rfl
      (φ := fun _ : Fin (m + 1) => (0 : Fin 1)) fun b => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
    obtain ⟨W, a, ha⟩ := ih (hT.of_select ht') hf'
    obtain ⟨k, θ, hθ, hk, hk'⟩ := exists_toAdd hP
      (index_select_ne fun b => (Fin.castSucc_lt_last b).ne)
        (isStronglyCocartesian_comp ht' ha rfl) hπ
    have h := F.isStronglyCocartesian_mulAdded hP W (V (Fin.last (m + 1)))
    refine ⟨_, θ ≫ F.mulAdded hP _ _, isStronglyCocartesian_comp hθ h (hf.eq ?_)⟩
    exact IsOrdered.attachStep (hc := rfl) (o := Equiv.swap 0 1) (φ := fun _ => (0 : Fin 1))
      (g := Fin.castSuccOrderEmb) hf'
      (fun a => (Fin.eq_castSucc_or_eq_last a).symm.imp_right fun ⟨b, h⟩ => ⟨b, h.symm⟩)
      (fun b => ⟨fun _ => Fin.castSucc_lt_last b, fun h => absurd h (by decide)⟩) hk hk'

/-- **Joins of values at one label are values.** -/
theorem IsValueJoin.exists_iso {V : Fin p → C} {f : steps p ⟶ single oneLabel} {J : 𝒳}
    (hJ : F.IsValueJoin V f J) :
    ∃ (W : C) (i : J ≅ F.toFunctor.obj W), P.IsHomLift (𝟙 (single oneLabel)) i.hom := by
  obtain ⟨m, g, φ, f, hφ, hf, rfl⟩ := exists_select_isOrdered (c := oneLabel.{w}) rfl f
  obtain ⟨T, a, hT, ha⟩ := hJ.of_select hP
  obtain _ | m := m
  · exact (hφ (0 : Fin 1)).choose.elim0
  obtain rfl : φ = fun _ => (0 : Fin 1) := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨W, b, hb⟩ := hT.exists_value hP hf
  exact ⟨W, Functor.IsCocartesian.codomainUniqueUpToIso P f a b, inferInstanceAs (P.IsHomLift _
    (Functor.IsCocartesian.map P f a b))⟩

end SatakeTheory.OneLabelFunctor
