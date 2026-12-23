import Canon.Lemmas.Supergeometry.Line.ClosedValue
import Canon.Lemmas.Supergeometry.Line.Partition
import Canon.Lemmas.Supergeometry.Line.Untwisted
import Canon.Lemmas.Supergeometry.TensorFrames
import Canon.Supergeometry.EuclideanLine.Twist.Fermionic

/-!
# The lines of circles in the degrees one and minus one

An equivalence from the constant twist to a twist `T` identifies `T(B)`, for a family `B` of
circles, with the functions on the parameter space.  Hence the fermionic twist and the twist of
degree one give dual lines to circles.

## Main results

* `Supermanifold.FermionicPowers.IsEquivalence.exists_isFreeOn`: the first statement.
* `Supermanifold.FermionicPowers.exists_isTensor`: the second one.
-/

open TopologicalSpace Set
open scoped Manifold

noncomputable section

universe u

namespace Supermanifold

namespace ModuleSheaf

variable {S : Supermanifold.{u}} {V V' W W' : ModuleSheaf S}

/-- If a section acts by zero on an even generator, then it acts by zero. -/
theorem IsFreeOn.app_eq_zero {v : V'.sections ⊤} (hv : V'.IsFreeOn v) (hp : V'.parity ⊤ v = v)
    (b : Bilinear V V' W) {U} {x : V.sections U} (h : b.app U x (V'.restrict le_top v) = 0) :
    b.app U x = 0 := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨c, rfl⟩ := (hv.bijective U).surjective y
  have h' : b.app U (V.parity U x) (V'.restrict le_top v) = 0 := by
    have := b.app_parity U x (V'.restrict le_top v)
    rwa [h, map_zero, ← V'.restrict_parity, hp, eq_comm] at this
  refine (b.app_smul_right U c x _).trans ?_
  rw [h, h', smul_zero, smul_zero, add_zero]
  rfl

theorem Bilinear.IsTensor.postcomp {m : Bilinear V V' W} (h : m.IsTensor) {L : Operator W W'}
    {L' : Operator W' W} (h₁ : L'.comp L = .id W) (h₂ : L.comp L' = .id W') :
    (m.postcomp L).IsTensor := by
  intro Z b
  obtain ⟨K, hm, hu⟩ := h Z b
  refine ⟨K.comp L', fun U x y => ?_, fun K' hK' => ?_⟩
  · exact (congrArg (fun L : Operator W W => K.app U (L.app U (m.app U x y))) h₁).trans (hm U x y)
  · rw [← hu (K'.comp L) hK']
    exact (congrArg K'.comp h₂).symm

end ModuleSheaf

open ModuleSheaf

variable {S : Supermanifold.{u}} {T : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}}
  {A₀ A₁ : LineObject.OverPoint S}

/-- An equivalence from the constant twist to `T` identifies the family of a closed bordism with the
functions. -/
theorem FermionicPowers.IsEquivalence.exists_isFreeOn
    {Φ : LineFieldTheory T 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}} (hΦ : IsEquivalence Φ)
    (B : LineBordism.Over A₀ A₁) (h₀ : IsEmpty A₀.1.core.space) (h₁ : IsEmpty A₁.1.core.space) :
    ∃ v : (T.obj B).sections ⊤, (T.obj B).IsFreeOn v ∧ (T.obj B).parity ⊤ v = v := by
  have hu := (Φ.isFreeOn_unit A₀ h₀).real
  have hp := Φ.parity_unit A₀ h₀
  have hu' := (Φ.isFreeOn_unit A₁ h₁).real
  have hp' := Φ.parity_unit A₁ h₁
  let p : Operator (T.obj B) (functionsSheaf S) := Φ.partition B h₀ h₁
  have hs : ∀ U x, (show S.functions U from p.app U x) •
      (Φ.obj A₁).restrict le_top (Φ.unit A₁ h₁) =
        (Φ.act B).app U x ((Φ.obj A₀).restrict le_top (Φ.unit A₀ h₀)) := fun U x =>
    Φ.partition_smul B h₀ h₁ x
  have hi : ∀ U, Function.Injective (p.app U) := fun U => (injective_iff_map_eq_zero _).2
    fun x hx => (hΦ B U).1 ((hu.app_eq_zero hp _ ((hs U x).symm.trans ((congrArg
      (fun a : S.functions U => a • _) hx).trans (zero_smul _ _)))).trans (map_zero _).symm)
  obtain ⟨v, hv⟩ := (hΦ B ⊤).2 ((smulOperator _ _ hp').comp (hu.coordinateOperator hp)).smulBilinear
    (1 : S.functions ⊤)
  have hv₁ : (Φ.act B).app ⊤ v ((Φ.obj A₀).restrict le_top (Φ.unit A₀ h₀)) =
      (1 : S.functions ⊤) • (Φ.obj A₁).restrict le_top (Φ.unit A₁ h₁) :=
    (LinearMap.congr_fun hv _).trans ((one_smul (S.functions ⊤) _).trans
      (congrArg ((smulOperator _ _ hp').app ⊤) (hu.coordinate_self ⊤)))
  have h1 : p.app ⊤ v = (1 : S.functions ⊤) := (hu'.bijective ⊤).1 ((hs ⊤ v).trans hv₁)
  have hr : ∀ U (a : S.functions U), p.app U (a • (T.obj B).restrict le_top v) = a := fun U a =>
    (p.map_smul U a _).trans <| (congrArg (a * ·) ((p.natural le_top v).trans
      ((congrArg _ h1).trans (restrict_one U)))).trans (mul_one a)
  refine ⟨v, fun U => ?_, hi ⊤ ((hu'.bijective ⊤).1 ((hs ⊤ _).trans (Eq.trans ?_ (hs ⊤ v).symm)))⟩
  · let := functionsTopology S U
    exact (Homeomorph.mk ⟨_, p.app U, hr U, fun x => hi U (hr U _)⟩
      (((T.obj B).continuous_smul U).comp (continuous_id.prodMk continuous_const))
        (p.continuous U)).isHomeomorph
  · have e := (Φ.act B).app_parity ⊤ v ((Φ.obj A₀).restrict le_top (Φ.unit A₀ h₀))
    rw [hv₁, one_smul, ← (Φ.obj A₀).restrict_parity, ← (Φ.obj A₁).restrict_parity, hp, hp'] at e
    exact e.symm.trans ((one_smul _ _).symm.trans hv₁.symm)

/-- The twists of degree one and minus one give dual lines to closed bordisms. -/
theorem FermionicPowers.exists_isTensor (P : FermionicPowers.{u}) (B : LineBordism.Over A₀ A₁)
    (h₀ : IsEmpty A₀.1.core.space) (h₁ : IsEmpty A₁.1.core.space) :
    ∃ b : Bilinear ((P.twist 1).obj B) ((P.twist (-1)).obj B) (functionsSheaf S), b.IsTensor := by
  obtain ⟨Q, ⟨m, hm, -⟩, Φ, hΦ⟩ := P.exists_isEquivalence
  obtain ⟨v, hv, hp⟩ := hΦ.exists_isFreeOn B h₀ h₁
  exact ⟨_, (hm B).postcomp (L := hv.coordinateOperator hp) (L' := smulOperator _ v hp)
    (Operator.ext (funext fun U => LinearMap.ext hv.coordinate_smul))
      (Operator.ext (funext fun U => LinearMap.ext fun x =>
        (hv.bijective U).1 (hv.coordinate_smul _)))⟩

end Supermanifold

end
