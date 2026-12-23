import Canon.Lemmas.MainEquivalence.LeviDatum.RhoLines
import Canon.Lemmas.MainEquivalence.Push.DivisorSteps
import Canon.Lemmas.MainEquivalence.Push.LinesOfDivisors

/-!
# From `ρ(ω)` of a Levi subgroup to the type of deep bundles

Let `l` be the sum of the coroots of the radical of a parabolic subgroup. The lines of the torus
bundle `ρ(ω)` of the whole group are those of `ρ(ω)` of the Levi subgroup times the powers of `θ`
with the exponents `⟨l, χ⟩`. So a bundle whose push along a section with the zero `n x` is `ρ(ω)`
arises from `ρ(ω)` of the Levi subgroup along the points of a divisor. Its line is `O(n x)` divided
by `θ`, so there is such a divisor if `n` is large.

## Main result

* `MainEquivalence.exists_iso_constantType_of_steps`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsTheory.BunPicard SatakeTheory.Parabolic
open AlgebraicGeometry.Autoduality (IsDegreeClass)
open AlgebraicGeometry.Scheme (LineClass)
open SatakeTheory.MainEquivalence (curveGenus)
open SatakeTheory.Tori (mk_characterLine_of_mapOver)

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **From `ρ(ω)` of a Levi subgroup to the type of the deep bundles.** Let `ρ(ω)` of the whole
group be the push of `V` along a section with a zero of large order `n` at one point. A property of
bundles for the torus that holds for `ρ(ω)` of the Levi subgroup, and passes from the push along a
section with one zero to the bundle, holds for `V`. -/
theorem exists_iso_constantType_of_steps (hH : IsReductive k H) {P : Pinning k H Λ} {l : Λ →+ ℤ}
    (hl : P.IsDominant l) (hl' : P.radicalCoroots l = l) {c' : Contraction P.torusGroup}
    (hc' : c'.act = snd _ _)
    (hcl : c'.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k l))
    {θ : X.left.Modules} (hθ : θ.IsInvertible) :
    ∃ N : ℕ, ∀ {F F' : SchemeTorsor P.torusGroup X}, IsRhoTorsor P.toBorelTorus θ F →
      IsRhoTorsor (leviPinning hH P hl).toBorelTorus θ F' → ∀ {V : BunPoint X P.torusGroup},
      Function.Bijective (algebraMap k V.algebra) → ∀ (t : TypePush c' V (constantType F)) {n : ℕ}
      {x : (algSpec (.of k)).obj (op V.algebra) ⟶ X}, N ≤ n →
      t.sec.HasZeros (fun _ : Fin n => x) → ∀ {Q : SchemeTorsor P.torusGroup X → Prop}, Q F' →
      (∀ {F₁ F₂ : SchemeTorsor P.torusGroup X}
        (t' : TypePush c' (constantType F₂) (constantType F₁))
        (y : (algSpec (.of k)).obj (op (.of k k)) ⟶ X),
          t'.sec.HasZeros (fun _ : Fin 1 => y) → Q F₁ → Q F₂) →
      ∃ F₃, Q F₃ ∧ Nonempty (constantType F₃ ≅ V) := by
  let T := (algSpec (.of k)).obj (op (.of k k))
  let e : X ⟶ X ⊗ T :=
    lift (𝟙 X) ((isTerminalAlgSpec (A := .of k k) Function.bijective_id).from X)
  have he : e ≫ fst X T = 𝟙 X := lift_fst _ _
  obtain ⟨d₀, hd₀⟩ := exists_hasFibreDegree (hθ.pullback (fst X T).left)
  have hd₀ : IsDegreeClass (LineClass.along (fst X T) (LineClass.mk θ hθ)) d₀ := ⟨_, _, rfl, hd₀⟩
  refine ⟨(2 * curveGenus X + d₀).toNat, fun {F F'} hF hF' {V} hV t {n x} hn ht {Q} hQ' hQ => ?_⟩
  let f : T ⟶ (algSpec (.of k)).obj (op V.algebra) := (isTerminalAlgSpec hV).from T
  obtain ⟨L, ⟨i⟩⟩ := SchemeTorsor.exists_characterLine_iso (k := k)
    ((hθ.pullback (fst X T).left).dual.tensorObj
      (t.line.pullback (X ◁ f)).isInvertible_characterLine)
  have hi : LineClass.mk _ L.isInvertible_characterLine =
      (LineClass.along (fst X T) (LineClass.mk θ hθ))⁻¹ *
        LineClass.mk _ (t.line.pullback (X ◁ f)).isInvertible_characterLine :=
    (LineClass.mk_eq_mk_iff.2 ⟨i⟩).trans ((LineClass.mk_mul_mk _ _).symm.trans
      (congrArg₂ (· * ·) (LineClass.inv_mk (hθ.pullback (fst X T).left)).symm rfl))
  have hL := (hd₀.inv.mul (ht.pullback f).isDegreeClass).hasFibreDegree hi
  obtain ⟨d, hd⟩ : ∃ d : ℕ, -d₀ + n = (d : ℤ) := Int.eq_ofNat_of_zero_le (by omega)
  rw [hd] at hL
  obtain ⟨s, y, hs⟩ := SectionOfLine.exists_hasZeros_of_hasFibreDegree hL (by omega)
  obtain ⟨F₃, h₃, h⟩ := exists_of_hasZeros hc' hcl hQ he hs hQ'
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have he' : (e ≫ X ◁ f) ≫ fst _ _ = 𝟙 X := by rw [Category.assoc, whiskerLeft_fst, he]
  have e₁ : LineClass.along e (LineClass.mk _ L.isInvertible_characterLine) =
      (LineClass.mk θ hθ)⁻¹ *
        LineClass.along (e ≫ X ◁ f) (LineClass.mk _ t.line.isInvertible_characterLine) := by
    rw [hi, mk_characterLine_of_mapOver (.ofPullback t.line (X ◁ f)), LineClass.along_mul,
      LineClass.along_along]
    refine congrArg₂ (· * ·) ((map_inv _ _).trans (congrArg _ ?_)) rfl
    refine (LineClass.along_along e (fst X T) _).trans ?_
    rw [he]
    exact LineClass.pullback_id _
  refine ⟨F₃, h₃, nonempty_constantType_iso he' hV fun χ => mul_right_cancel
    (Eq.trans ?_ (lineClassAlong_of_typePush he' hc' hcl t χ))⟩
  have h₂ := h χ
  rw [lineClassAlong_of_isRhoTorsor hθ hF', e₁] at h₂
  rw [lineClassAlong_of_isRhoTorsor hθ hF, finsum_positiveCoroots_eq_add hH hl, hl', zpow_add, h₂,
    mul_assoc, ← mul_zpow, mul_right_comm, inv_mul_cancel, one_mul]

end MainEquivalence

end
