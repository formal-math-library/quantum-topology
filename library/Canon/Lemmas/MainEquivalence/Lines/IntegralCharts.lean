import Canon.Lemmas.ClassicalLanglands.LocalFrame.LocallyDomain
import Canon.Lemmas.MainEquivalence.DeepBundles.AffineMap
import Canon.Lemmas.MainEquivalence.Lines.LineDegree
import Canon.Lemmas.MainEquivalence.Push.TypeDegree

/-!
# Integral charts of the stack of lines

A line of degree `d` on a curve lies in an open part of each smooth chart of the stack of lines
where the lines have degree `d`. This part may be taken integral.

## Main result

* `MainEquivalence.exists_integral_chart`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard DerivedGeometry

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Near a line of degree `d`** a smooth chart is integral and its lines have degree `d`. -/
theorem exists_integral_chart {ℓ : BunPoint X (lineUnits k)} [Algebra.Smooth k ℓ.algebra]
    {T : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    (p : ℓ ⟶ ⟨.of k k, T⟩) {d : ℤ}
    (hT : (T.associatedBundle (FDComod.character k (1 : ℤ))).HasLineDegree
      (snd X ((algSpec (.of k)).obj (op (.of k k)))).left d) {f₁ : ℓ.algebra} (hf₁ : p.map f₁ ≠ 0) :
    ∃ f, p.map f ≠ 0 ∧ ∃ (ℓ₁ : BunPoint X (lineUnits k)) (g₁ : ℓ ⟶ ℓ₁), IsDomain ℓ₁.algebra ∧
      g₁.map.hom.toRingHom.Smooth ∧ IsUnit (g₁.map f₁) ∧
      HasFibreDegree (S := (algSpec (.of k)).obj (op ℓ₁.algebra)) ℓ₁.torsor.characterLine d ∧
      ∀ {ℓ' : BunPoint X (lineUnits k)} (g : ℓ ⟶ ℓ'), IsUnit (g.map f) → Nonempty (ℓ₁ ⟶ ℓ') := by
  let R := ℓ.algebra
  let q : R →ₐ[k] k := p.map.hom
  have : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : IsRegularRing R := Algebra.Smooth.isRegularRing k _
  have : IsDomain (Localization.AtPrime (RingHom.ker q)) := IsRegularLocalRing.isDomain _
  obtain ⟨t, ht, hdom⟩ := exists_away_isDomain (RingHom.ker q)
  have : Algebra.FiniteType k ((bunStack X (lineUnits k)).p.obj ℓ) :=
    inferInstanceAs (Algebra.FiniteType k R)
  obtain ⟨J, hJ⟩ : ∃ J : Ideal R, ∀ (y : BunPoint X (lineUnits k)) (f : ℓ ⟶ y),
      HasFibreDegree (S := (algSpec (.of k)).obj (op y.algebra)) y.torsor.characterLine d ↔
        J.map f.map.hom = ⊤ :=
    (isOpenPart_hasFibreDegree (FDComod.character k (1 : ℤ)) (Module.finrank_self k)
      d).exists_ideal ℓ
  obtain ⟨f₂, hf₂, hq⟩ : ∃ f₂ ∈ J, q f₂ ≠ 0 := by
    by_contra! h
    have h₁ : J.map q = ⊤ := (hJ _ p).1 (hasFibreDegree_of_hasLineDegree hT)
    exact bot_ne_top (((Ideal.map_eq_bot_iff_le_ker (f := q)).2 h).symm.trans h₁)
  obtain ⟨S, _, _, _, _, _, _⟩ : ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra R S)
      (_ : IsScalarTower k R S), IsDomain S ∧ IsLocalization.Away (f₁ * f₂ * t) S := by
    let S := Localization.Away t
    have : IsDomain S := hdom S
    have hs : algebraMap R S (f₁ * f₂) ≠ 0 := fun h => by
      obtain ⟨⟨_, n, rfl⟩, h⟩ := (IsLocalization.map_eq_zero_iff (.powers t) S _).1 h
      have h₁ := congrArg q h
      rw [map_mul, map_mul, map_pow, map_zero] at h₁
      exact mul_ne_zero (pow_ne_zero n ht) (mul_ne_zero hf₁ hq) h₁
    exact ⟨Localization.Away (algebraMap R S (f₁ * f₂)), _, _, _, inferInstance,
      IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hs),
      IsLocalization.Away.mul S _ t (f₁ * f₂)⟩
  let a : R ⟶ .of k S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R S)
  let ℓ₁ : BunPoint X (lineUnits k) := ⟨.of k S, ℓ.torsor.pullback (X ◁ (algSpec _).map a.op)⟩
  let g₁ : ℓ ⟶ ℓ₁ := ⟨a, .ofPullback _ _⟩
  have hu : IsUnit (algebraMap R S (f₁ * f₂ * t)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at hu
  refine ⟨f₁ * f₂ * t, ?_, ℓ₁, g₁, ‹IsDomain S›, ?_, hu.1.1, (hJ ℓ₁ g₁).2 ?_, fun {ℓ'} g hg => ?_⟩
  · exact (map_mul q _ t).trans_ne (mul_ne_zero ((map_mul q f₁ f₂).trans_ne
      (mul_ne_zero hf₁ hq)) ht)
  · exact RingHom.smooth_algebraMap.2 (.of_isLocalization_Away (f₁ * f₂ * t))
  · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf₂) hu.1.2
  · obtain ⟨m, -⟩ := BunPoint.existsUnique_factor g₁ g
      (CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom (S := S) (f₁ * f₂ * t) hg))
      (CommAlgCat.hom_ext (AlgHom.ext fun r => (IsLocalization.Away.lift_eq _ hg r).symm))
    exact ⟨m⟩

end MainEquivalence
