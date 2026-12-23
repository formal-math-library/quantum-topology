import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Torsion
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.PadicPowers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.ConstantComplex
import Canon.StatementNotions.WebsterWilliamson.WeilSystemLinear

/-!
# The square root of `ℓ`

With coefficients in the field of fractions of the `ℓ`-adic integers, the number `ℓ` has no square
root on a constant sheaf of rank one.
-/

open CategoryTheory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.Weil

open QuotientStack

/-- The `ℓ`-adic integers are integrally closed. -/
theorem exists_algebraMap_eq {ℓ : ℕ} [Fact ℓ.Prime]
    (x : IntegerRing (⊥ : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))) :
    ∃ z : ℤ_[ℓ], algebraMap ℤ_[ℓ] _ z = x :=
  StatementNotions.WebsterWilliamson.exists_algebraMap_eq x

/-- The number `ℓ` is no square of a fraction, not even modulo large powers of `ℓ`. -/
theorem exists_not_dvd {ℓ : ℕ} [Fact ℓ.Prime] {r b : ℤ_[ℓ]} (hr : r ≠ 0) (hb : b ≠ 0) :
    ∃ N : ℕ, ∀ c : ℤ_[ℓ], ¬ (ℓ : ℤ_[ℓ]) ^ N ∣ r * c ^ 2 - r * (ℓ * b ^ 2) := by
  have hp : Prime (ℓ : ℤ_[ℓ]) := PadicInt.prime_p
  have h₀ {x : ℤ_[ℓ]} (hx : x ≠ 0) := (FiniteMultiplicity.of_prime_left hp hx)
  have hy : r * (ℓ * b ^ 2) ≠ 0 := mul_ne_zero hr (mul_ne_zero hp.ne_zero (pow_ne_zero 2 hb))
  obtain ⟨N, hN⟩ := h₀ hy
  refine ⟨N + 1, fun c h ↦ ?_⟩
  have h₁ := emultiplicity_add_of_gt ((emultiplicity_lt_iff_not_dvd.2 hN).trans_le
    (le_emultiplicity_of_pow_dvd h))
  rw [sub_add_cancel] at h₁
  have hx : r * c ^ 2 ≠ 0 := fun h ↦ by
    rw [h, emultiplicity_zero] at h₁
    exact finiteMultiplicity_iff_emultiplicity_ne_top.1 (h₀ hy) h₁.symm
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hx
  have h₂ := multiplicity_eq_of_emultiplicity_eq h₁
  rw [multiplicity_mul hp (h₀ hx), multiplicity_mul hp (h₀ hy),
    multiplicity_mul hp (h₀ (right_ne_zero_of_mul hy)), multiplicity_self,
    (h₀ hc).multiplicity_pow hp, (h₀ hb).multiplicity_pow hp] at h₂
  lia

/-- An endomorphism of the constant sheaf is a number modulo every power of `ℓ`. -/
theorem exists_dvd_sub {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k]
    {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} {O : Type} [CommRing O]
    {u : Oˣ} {r s : O} {g : constantSystem (braidStack w k) F (scalarAut (adicQuotients ℓ O) u) ⟶
      constantSystem _ F (scalarAut _ u)} (h : r • (g ≫ g) = s • 𝟙 _) (N : ℕ) :
    ∃ c : O, (ℓ : O) ^ N ∣ r * c ^ 2 - s := by
  let e := toSystemConstantIso (S := braidStack w k) (F := F) (scalarAut (adicQuotients ℓ O) u)
  obtain ⟨f, hf⟩ := (toSystem _ F O).map_surjective (e.hom ≫ g ≫ e.inv)
  have : (toSystem (braidStack w k) F O).Linear O := ⟨fun _ _ ↦ rfl⟩
  have h : r • (f ≫ f) = s • 𝟙 _ := (toSystem _ F O).map_injective (by
    simpa [hf] using congr(e.hom ≫ $h ≫ e.inv))
  obtain ⟨p, -, rfl, -, -, hp⟩ := braidStack.exists_chart (k := k) (F := F) (w := w) ∅ N
  have hp := hp ∅ subset_rfl
  rw [Finset.coe_empty, Set.image_empty] at hp
  obtain ⟨P, hP⟩ := hp.nonempty
  have := Subtype.connectedSpace hp
  let X := LocallyConstant (p.locus ∅) ((adicQuotients ℓ O).obj (.op p.level))
  let φ : X →ₗ[O] X := (f.hom.app (.op p)).hom
  let a : X := .const _ (Submodule.Quotient.mk 1 : O ⧸ Ideal.span {(ℓ : O)} ^ p.level)
  obtain ⟨c, hc⟩ : ∃ c : O, φ a = c • a := by
    obtain ⟨y, hy⟩ := (φ a).exists_eq_const
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (Ideal.span {(ℓ : O)} ^ p.level) y
    exact ⟨c, hy.trans (LocallyConstant.ext fun P ↦
      congrArg Submodule.Quotient.mk (mul_one c).symm)⟩
  have h : r • φ (φ a) = s • a := congr(($h).hom.app (.op p) a)
  rw [hc, map_smul, hc] at h
  have h' : (Submodule.Quotient.mk (r * (c * (c * 1))) : O ⧸ Ideal.span {(ℓ : O)} ^ p.level) =
    Submodule.Quotient.mk (s * 1) := LocallyConstant.congr_fun h ⟨P, hP⟩
  rw [Submodule.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h'
  exact ⟨c, by simpa [sq] using h'⟩

/-- A square root of `ℓ` with coefficients in the field of fractions comes from a map whose square
is `ℓ` times the square of a number, up to torsion. -/
theorem exists_comp_self_eq {O C : Type*} [CommRing O] [IsDomain O] [Category* C] [Preadditive C]
    [Linear O C] {X : C} {ℓ : ℕ}
    {f : (ScalarExtension.of O (FractionRing O) C ⋙ Idempotents.toKaroubi _).obj X ⟶
      (ScalarExtension.of O (FractionRing O) C ⋙ Idempotents.toKaroubi _).obj X}
    (hf : f ≫ f = ℓ • 𝟙 _) : ∃ r : O, r ≠ 0 ∧ ∃ b : O, b ≠ 0 ∧ ∃ g : X ⟶ X,
      r • (g ≫ g) = (r * (ℓ * b ^ 2)) • 𝟙 X := by
  let T := ScalarExtension.of O (FractionRing O) C
  have hf : f.f ≫ f.f = ℓ • 𝟙 (T.obj X) :=
    congr(Idempotents.Karoubi.inclusionHom _ _ $hf).trans (map_nsmul _ _ _)
  obtain ⟨⟨g, b⟩, h⟩ := IsLocalizedModule.surj (nonZeroDivisors O)
    (TensorProduct.mk O (FractionRing O) (X ⟶ X) 1) f.f
  have hg : algebraMap O (FractionRing O) b • f.f = T.map g :=
    (algebraMap_smul (M := TensorProduct O (FractionRing O) (X ⟶ X)) _ (b : O) f.f).trans h
  obtain ⟨r, hr, h⟩ := ScalarExtension.of_map_eq_zero_iff.1
    (show T.map (g ≫ g - (ℓ * (b : O) ^ 2) • 𝟙 X) = 0 by
      rw [T.map_sub, T.map_comp, ← hg, ScalarExtension.of_map_smul, T.map_id, Linear.smul_comp,
        Linear.comp_smul, hf, smul_smul, ← Nat.cast_smul_eq_nsmul (FractionRing O), smul_smul,
        sub_eq_zero, map_mul, map_pow, map_natCast, mul_comm, sq])
  exact ⟨r, hr, b, nonZeroDivisors.coe_ne_zero b, g, by
    rwa [smul_sub, sub_eq_zero, smul_smul] at h⟩

/-- A functor preserves the equation. -/
theorem conj_comp_self_eq {O C D : Type*} [CommRing O] [Category* C] [Preadditive C] [Linear O C]
    [Category* D] [Preadditive D] [Linear O D] (G : C ⥤ D) [G.Additive] [G.Linear O] {X : C} {V : D}
    (e : G.obj X ≅ V) {r s : O} {g : X ⟶ X} (h : r • (g ≫ g) = s • 𝟙 X) :
    r • ((e.inv ≫ G.map g ≫ e.hom) ≫ e.inv ≫ G.map g ≫ e.hom) = s • 𝟙 V := by
  have h := congr(e.inv ≫ G.map $h ≫ e.hom)
  rw [G.map_smul, G.map_smul, G.map_comp, CategoryTheory.Functor.map_id] at h
  simpa using h

end WebsterWilliamson.Weil
