/-
The class of the ratio of two realised extensions, and the torsor of realised extensions.
-/
import Canon.Lemmas.GroupCohomology.NormalisedThreeCocycle
import Canon.Lemmas.TensorCat.GradedExtension.RatioEquiv
import Canon.Lemmas.TensorCat.GradedExtension.RatioOfEquiv
import Mathlib.Algebra.Torsor.Defs

/-!
# Realised extensions of one lift as a torsor

* `TensorCat.RealisedExtension.ratioClass R R'`: the class in `H³(G, k^×)` of the ratio of `R'`
  to `R`.
* `TensorCat.RealisedExtension.isTwist_iff_ratioClass_eq`: `R'` is the twist of `R` by `x`
  exactly when this class is `x`.
* `TensorCat.exists_addTorsor_realisationClass`: the classes of realised extensions form a
  torsor when one exists.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

universe w v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
variable {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}
variable [IsAlgClosed k] [Simple (𝟙_ C.carrier)]

namespace RealisedExtension

variable (R R' R'' : RealisedExtension S T)

/-- The class of the ratio of `R'` to `R`. -/
def ratioClass : groupCohomology (unitsModule k G) 3 :=
  π (unitsModule k G) 3 (mkCocycle₃ _ (R.exists_hasRatio R').choose_spec.1)

variable {R R' R''}

/-- The class does not depend on the choice of the ratio. -/
theorem HasRatio.ratioClass_eq {ω : G → G → G → kˣ} (h : R.HasRatio R' ω)
    (hω : IsMulCocycle₃B ω) :
    R.ratioClass R' = π (unitsModule k G) 3 (mkCocycle₃ ω hω) :=
  (π_mkCocycle₃_eq_iff _ hω).2
    ((R.exists_hasRatio R').choose_spec.2.exists_eq_mul_coboundary h)

/-- Classes of ratios add. -/
theorem ratioClass_add :
    R.ratioClass R' + R'.ratioClass R'' = R.ratioClass R'' := by
  have h := (R.exists_hasRatio R').choose_spec
  have h' := (R'.exists_hasRatio R'').choose_spec
  exact (π_mkCocycle₃_mul h.1 h'.1).symm.trans
    ((h.2.trans h'.2).ratioClass_eq (h.1.mul h'.1)).symm

@[simp]
theorem ratioClass_self : R.ratioClass R = 0 :=
  add_eq_left.1 (ratioClass_add (R := R) (R' := R) (R'' := R))

variable [Finite G]

/-- A realised extension is the twist of another by `x` exactly when the ratio has class `x`. -/
theorem isTwist_iff_ratioClass_eq {x : groupCohomology (unitsModule k G) 3} :
    IsTwist x R R' ↔ R.ratioClass R' = x := by
  classical
  constructor
  · rintro ⟨z, rfl, hz, ⟨t⟩⟩
    obtain ⟨ω, hω, he, rfl⟩ := exists_mkCocycle₃_eq z
    have hf : (fun g h l => Additive.toMul
        (iCocycles (unitsModule k G) 3 (mkCocycle₃ ω hω) ![g, h, l])) = ω :=
      funext fun g => funext fun h => funext fun l => (he g h l).symm
    have t' : TwistEquiv ω R R' := hf ▸ t
    refine (t'.hasRatio ⟨hω, fun g h => ?_, fun g h => ?_, fun g h => ?_⟩).ratioClass_eq hω
    · rw [he, (hz g h).1]; rfl
    · rw [he, (hz g h).2.1]; rfl
    · rw [he, (hz g h).2.2]; rfl
  · rintro rfl
    obtain ⟨ω, hω, e, hl, hm, hr⟩ := exists_unital_π_eq (R.ratioClass R')
    obtain ⟨ψ, hψ⟩ := (π_mkCocycle₃_eq_iff _ hω).1 e.symm
    have h : R.HasRatio R' ω := by
      rw [show ω = fun g h l => _ from funext fun g => funext fun h => funext fun l => hψ g h l]
      exact (R.exists_hasRatio R').choose_spec.2.mul_coboundary ψ
    obtain ⟨t⟩ := h.nonempty_twistEquiv ⟨hω, hl, hm, hr⟩
    have hi := fun g h l : G => iCocycles_mkCocycle₃ hω ![g, h, l]
    refine ⟨mkCocycle₃ ω hω, e, fun g h => ⟨(hi _ _ _).trans (congrArg Additive.ofMul (hl g h)),
      (hi _ _ _).trans (congrArg Additive.ofMul (hm g h)),
      (hi _ _ _).trans (congrArg Additive.ofMul (hr g h))⟩, ⟨?_⟩⟩
    have hf : ω = fun g h l => Additive.toMul
        (iCocycles (unitsModule k G) 3 (mkCocycle₃ ω hω) ![g, h, l]) :=
      funext fun g => funext fun h => funext fun l => (congrArg Additive.toMul (hi g h l)).symm
    exact cast (congrArg (fun f => TwistEquiv f R R') hf) t

/-- Realised extensions are equivalent exactly when their ratio has class zero. -/
theorem ratioClass_eq_zero_iff : R.ratioClass R' = 0 ↔ R.IsEquivalent R' := by
  classical
  have h₁ : IsUnitalCocycle (fun _ _ _ => (1 : kˣ) : G → G → G → kˣ) :=
    ⟨fun _ _ _ _ => by simp, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have e : π (unitsModule k G) 3 (mkCocycle₃ _ h₁.isCocycle) = 0 :=
    (((TwistEquiv.refl R).hasRatio h₁).ratioClass_eq h₁.isCocycle).symm.trans ratioClass_self
  refine ⟨fun h => HasRatio.nonempty_twistEquiv h₁ ?_,
    fun ⟨t⟩ => ((t.hasRatio h₁).ratioClass_eq h₁.isCocycle).trans e⟩
  obtain ⟨ψ, hψ⟩ := (π_mkCocycle₃_eq_iff _ h₁.isCocycle).1 (h.trans e.symm)
  have hf : (fun _ _ _ => 1 : G → G → G → kˣ) = fun g h l => _ :=
    funext fun g => funext fun h => funext fun l => hψ g h l
  rw [hf]
  exact (R.exists_hasRatio R').choose_spec.2.mul_coboundary ψ

end RealisedExtension

namespace RealisationClass

open RealisedExtension

variable [Finite G]

/-- The class of the ratio, of classes of realised extensions. -/
def ratio : RealisationClass S T → RealisationClass S T → groupCohomology (unitsModule k G) 3 :=
  Quot.lift₂ RealisedExtension.ratioClass
    (fun R R₁ R₂ h => by
      rw [← ratioClass_add (R := R) (R' := R₁) (R'' := R₂), ratioClass_eq_zero_iff.2 h, add_zero])
    fun R₁ R₂ R' h => by
      rw [← ratioClass_add (R := R₁) (R' := R₂) (R'' := R'), ratioClass_eq_zero_iff.2 h, zero_add]

end RealisationClass

open RealisedExtension in
/-- The classes of realised extensions of a lift form a torsor under `H³(G, k^×)`, when there
is one, a class acting by twisting. -/
theorem exists_addTorsor_realisationClass [Finite G] [Nonempty (RealisedExtension S T)] :
    ∃ A : AddTorsor (groupCohomology (unitsModule k G) 3) (RealisationClass S T),
      ∀ x (R R' : RealisedExtension S T),
        A.vadd x (RealisationClass.mk R) = RealisationClass.mk R' ↔
          RealisedExtension.IsTwist x R R' := by
  classical
  have htwist : ∀ (x : groupCohomology (unitsModule k G) 3) (R : RealisedExtension S T),
      ∃ R', R.ratioClass R' = x := fun x R => by
    obtain ⟨ω, hω, rfl, hl, hm, hr⟩ := exists_unital_π_eq x
    exact ⟨R.twist ⟨hω, hl, hm, hr⟩,
      ((R.twistEquiv ⟨hω, hl, hm, hr⟩).hasRatio ⟨hω, hl, hm, hr⟩).ratioClass_eq hω⟩
  choose tw htw using htwist
  have hmk : ∀ R R' : RealisedExtension S T,
      RealisationClass.mk R = RealisationClass.mk R' ↔ R.ratioClass R' = 0 := fun R R' =>
    ⟨fun e => (congrArg (RealisationClass.ratio · (RealisationClass.mk R')) e).trans
        ratioClass_self,
      fun e => Quot.sound (ratioClass_eq_zero_iff.1 e)⟩
  let act (x : groupCohomology (unitsModule k G) 3) :
      RealisationClass S T → RealisationClass S T :=
    Quot.lift (fun R => RealisationClass.mk (tw x R)) fun R R₁ h => (hmk _ _).2 (by
      rw [← ratioClass_add (R' := R₁), ← add_right_inj (R.ratioClass (tw x R)), ← add_assoc,
        ratioClass_add, ratioClass_eq_zero_iff.2 h, htw, htw, zero_add, add_zero])
  have hzero : ∀ p, act 0 p = p := Quot.ind fun R => (hmk _ _).2 <| by
    have := ratioClass_add (R := R) (R' := tw 0 R) (R'' := R)
    rwa [htw, zero_add, ratioClass_self] at this
  have hadd : ∀ x y p, act (x + y) p = act x (act y p) := fun x y => Quot.ind fun R =>
    (hmk _ _).2 <| by
      have := ratioClass_add (R := R) (R' := tw (x + y) R) (R'' := tw x (tw y R))
      rw [htw, ← ratioClass_add (R := R) (R' := tw y R) (R'' := tw x (tw y R)), htw, htw,
        add_comm y x] at this
      exact add_eq_left.1 this
  exact ⟨{
    vadd := act
    zero_vadd := hzero
    add_vadd := hadd
    vsub := fun p q => RealisationClass.ratio q p
    nonempty := Nonempty.map RealisationClass.mk inferInstance
    vsub_vadd' := Quot.ind fun R' => Quot.ind fun R => (hmk _ _).2 <| by
      have := ratioClass_add (R := R) (R' := tw (R.ratioClass R') R) (R'' := R')
      rw [htw] at this
      exact add_eq_left.1 this
    vadd_vsub' := fun x => Quot.ind fun R => htw x R },
    fun x R R' => (hmk _ _).trans (by
      rw [isTwist_iff_ratioClass_eq, ← ratioClass_add (R := R) (R' := tw x R) (R'' := R'), htw,
        add_eq_left])⟩

end TensorCat

end
