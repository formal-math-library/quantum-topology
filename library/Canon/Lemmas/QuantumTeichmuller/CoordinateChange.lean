import Canon.Lemmas.QuantumTeichmuller.FlipEquiv
import Canon.Lemmas.FareySet.HolonomyAlgebra

/-!
# The family of coordinate changes between ideal triangulations

The coordinate changes of the diagonal exchanges and of the re-indexings, between the skew fields
of fractions of the Chekhov–Fock algebras of the ideal triangulations on a Farey set, satisfy the
relations of the extension theorem for diagonal exchanges. They therefore extend in exactly one
way to a family of isomorphisms between the fraction algebras of any two triangulations that is
compatible with composition. The formulas of Bonahon and Liu for diagonal exchanges determine
this family.

## Main definitions

* `FareySet.IdealTriangulation.reindexHomOfEq`: the coordinate change of a re-indexing, for a
  triangulation equal to a re-indexing of another.

## Main results

* `Skein.QuantumTorus.FractionField.algHom_ext_single`,
  `FareySet.IdealTriangulation.algHom_ext_fractionGen`: a homomorphism from the fraction algebra
  to a division ring is determined by its values on the generators.
* `FareySet.IdealTriangulation.algFlipRelations_fractionField`: the relations between the
  coordinate changes.
* `FareySet.IdealTriangulation.existsUnique_algEquiv_fractionAlgebra`: the family of coordinate
  changes exists and is unique.
* `FareySet.IdealTriangulation.eq_flipAlgEquiv_of_sidesFormulas`: a family compatible with
  composition that satisfies the formulas of Bonahon and Liu is the coordinate change on
  every diagonal exchange.
-/

namespace Skein

namespace QuantumTorus

namespace FractionField

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ}
  {ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ} {D : Type*} [DivisionRing D] [Algebra R D]

/-- An algebra homomorphism from the skew field of fractions of a quantum torus on the lattice of
integer weights on a finite set to a division ring is determined by its values on the generators
attached to the basis weights. -/
theorem algHom_ext_single {φ ψ : FractionField R q ω →ₐ[R] D}
    (h : ∀ i, φ (toFractionField q ω (e q ω (Pi.single i 1))) =
      ψ (toFractionField q ω (e q ω (Pi.single i 1)))) : φ = ψ := by
  have hadd : ∀ (χ : FractionField R q ω →ₐ[R] D) (a b : ι → ℤ),
      χ (toFractionField q ω (e q ω (a + b))) = (((q ^ ω a b)⁻¹ : Rˣ) : R) •
        (χ (toFractionField q ω (e q ω a)) * χ (toFractionField q ω (e q ω b))) := by
    intro χ a b
    rw [← map_mul, toFractionField_e_mul, map_smul, smul_smul, Units.inv_mul, one_smul]
  have hneg : ∀ (χ : FractionField R q ω →ₐ[R] D) (a : ι → ℤ),
      χ (toFractionField q ω (e q ω (-a))) = (((q ^ ω a a)⁻¹ : Rˣ) : R) •
        (χ (toFractionField q ω (e q ω a)))⁻¹ := by
    intro χ a
    rw [← map_inv₀, inv_toFractionField_e, map_smul, smul_smul, Units.inv_mul, one_smul]
  let S : AddSubgroup (ι → ℤ) :=
    { carrier := {a | φ (toFractionField q ω (e q ω a)) = ψ (toFractionField q ω (e q ω a))}
      zero_mem' := show φ (toFractionField q ω (e q ω 0)) = ψ (toFractionField q ω (e q ω 0)) by
        rw [e_zero, map_one, map_one, map_one]
      add_mem' := fun {a b}
          (ha : φ (toFractionField q ω (e q ω a)) = ψ (toFractionField q ω (e q ω a)))
          (hb : φ (toFractionField q ω (e q ω b)) = ψ (toFractionField q ω (e q ω b))) =>
        show φ (toFractionField q ω (e q ω (a + b))) = ψ (toFractionField q ω (e q ω (a + b))) by
          rw [hadd φ, hadd ψ, ha, hb]
      neg_mem' := fun {a}
          (ha : φ (toFractionField q ω (e q ω a)) = ψ (toFractionField q ω (e q ω a))) =>
        show φ (toFractionField q ω (e q ω (-a))) = ψ (toFractionField q ω (e q ω (-a))) by
          rw [hneg φ, hneg ψ, ha] }
  refine algHom_ext_e fun a => ?_
  have ha : a ∈ S := by
    rw [← Finset.univ_sum_single a]
    refine S.sum_mem fun i _ => ?_
    have hs : (Pi.single i (a i) : ι → ℤ) = a i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hs]
    exact S.zsmul_mem (h i) _
  exact ha

end FractionField

end QuantumTorus

end Skein

namespace FareySet

namespace IdealTriangulation

open Skein Skein.QuantumTorus

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*}

section Relations

variable [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

/-- The coordinate change of a re-indexing, for a triangulation `T'` equal to the re-indexing of
`T` by the permutation `α`. -/
noncomputable def reindexHomOfEq (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (h : T' = T.reindex α) :
    FractionField R q T'.edgeForm →ₐ[R] FractionField R q T.edgeForm :=
  h ▸ reindexHom q T α

omit [DecidableEq ι] [IsFareyAction G C] in
/-- The coordinate change of a re-indexing is monomial along the lattice map of the
re-indexing. -/
theorem isMonomial_reindexHomOfEq (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (h : T' = T.reindex α) :
    FractionField.IsMonomial (reindexMap α) (reindexHomOfEq (R := R) q T T' α h) := by
  subst h
  exact isMonomial_reindexHom q T α

omit [Fintype ι] [DecidableEq ι] in
/-- The lattice map of the re-indexing by the identity is the identity. -/
theorem reindexMap_one : reindexMap (1 : Equiv.Perm ι) = AddMonoidHom.id (ι → ℤ) := by
  refine AddMonoidHom.ext fun x => funext fun j => ?_
  rw [reindexMap_apply]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The lattice map of a composite of re-indexings. -/
theorem reindexMap_mul (α β : Equiv.Perm ι) :
    reindexMap (α * β) = (reindexMap α).comp (reindexMap β) := by
  refine AddMonoidHom.ext fun x => funext fun j => ?_
  rw [AddMonoidHom.comp_apply, reindexMap_apply, reindexMap_apply, reindexMap_apply]
  rfl

/-- **The relations between the coordinate changes.** The coordinate changes of the diagonal
exchanges and of the re-indexings, between the skew fields of fractions of the Chekhov–Fock
algebras of the ideal triangulations, satisfy the relations of the extension theorem. -/
theorem algFlipRelations_fractionField :
    AlgFlipRelations R (fun T : IdealTriangulation G p cusp ι => FractionField R q T.edgeForm)
      (fun _ _ _ h => flipHom q h) (reindexHomOfEq q) where
  reindex_one T h := by
    have h1 := isMonomial_reindexHomOfEq (R := R) q T T 1 h
    rw [reindexMap_one] at h1
    exact h1.ext FractionField.isMonomial_id
  reindex_comp T T' T'' α β h h' h'' := by
    have h1 := (isMonomial_reindexHomOfEq (R := R) q T T' α h).comp
      (isMonomial_reindexHomOfEq (R := R) q T' T'' β h')
    have h2 := isMonomial_reindexHomOfEq (R := R) q T T'' (α * β) h''
    rw [reindexMap_mul] at h2
    exact h1.ext h2
  flip_symm T T' i h h' := flipHom_comp_flipHom_symm q h
  flip_reindex T T' U U' i α h hU hU' h' := by
    subst hU hU'
    exact reindexHom_comp_flipHom q h α
  flip_distant T T₁ T₂ T₁₂ i k h₁ h₂ h₁₂ h₂₁ hki hd :=
    flipHom_comp_comm q hki h₁ h₂ h₁₂ h₂₁ hd.cornerCount_eq_zero.2 hd.cornerCount_eq_zero.1
  flip_pentagon T T₁ T₂ T₂₁ U U' i k p₁ p₂ p₃ p₄ p₅ h₁ h₂ h₁₂ h₂₁ hU h₃ hki hp := by
    subst hU
    exact flipHom_pentagon_of_isPentagonOf q hki hp h₁ h₂ h₁₂ h₂₁ h₃

end Relations

section Family

variable [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

omit [IsFareyAction G C] in
/-- An algebra homomorphism from the fraction algebra of the Chekhov–Fock algebra of a
triangulation to a division ring is determined by its values on the generators `X i`. -/
theorem algHom_ext_fractionGen {T : IdealTriangulation G p cusp ι} {D : Type*} [DivisionRing D]
    [Algebra R D] {φ ψ : T.FractionAlgebra R q →ₐ[R] D}
    (h : ∀ i, φ (T.fractionGen q i) = ψ (T.fractionGen q i)) : φ = ψ :=
  FractionField.algHom_ext_single (ω := T.edgeForm) h

/-- The coordinate changes of a diagonal exchange and of the exchange back are inverse to each
other. -/
theorem flipAlgEquiv_flipAlgEquiv_symm {T T' : IdealTriangulation G p cusp ι} {i : ι}
    (hf : T.IsFlip T' i) (x : T.FractionAlgebra R q) :
    flipAlgEquiv q hf (flipAlgEquiv q hf.symm x) = x :=
  DFunLike.congr_fun (flipHom_comp_flipHom_symm (R := R) q hf) x

/-- **The family of coordinate changes.** The fraction algebras of the Chekhov–Fock algebras of
the ideal triangulations of a surface are related by exactly one family of isomorphisms of
algebras `Φ T T'`, from the algebra of `T'` to the algebra of `T`, that is compatible with
composition, is the coordinate change of the exchange when `T'` is obtained from `T` by a
diagonal exchange, and sends the generator `X i` to `X (α i)` when `T'` is the re-indexing of `T`
by the permutation `α`. -/
theorem existsUnique_algEquiv_fractionAlgebra :
    ∃! Φ : ∀ T T' : IdealTriangulation G p cusp ι,
        T'.FractionAlgebra R q ≃ₐ[R] T.FractionAlgebra R q,
      (∀ (T T' T'' : IdealTriangulation G p cusp ι) (x : T''.FractionAlgebra R q),
        Φ T T' (Φ T' T'' x) = Φ T T'' x) ∧
      (∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (h : T.IsFlip T' i)
        (x : T'.FractionAlgebra R q), Φ T T' x = flipAlgEquiv q h x) ∧
      ∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (i : ι),
        Φ T (T.reindex α) ((T.reindex α).fractionGen q i) = T.fractionGen q (α i) := by
  have key : ∃! Φ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.FractionAlgebra R q ≃ₐ[R] T.FractionAlgebra R q,
      (∀ (T T' T'' : IdealTriangulation G p cusp ι) (x : T''.FractionAlgebra R q),
        Φ T T' (Φ T' T'' x) = Φ T T'' x) ∧
      (∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (h : T.IsFlip T' i)
        (x : T'.FractionAlgebra R q), Φ T T' x = flipHom q h x) ∧
      ∀ (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (h : T' = T.reindex α)
        (x : T'.FractionAlgebra R q), Φ T T' x = reindexHomOfEq q T T' α h x :=
    (algFlipRelations_fractionField (G := G) (p := p) (cusp := cusp) (ι := ι) (R := R)
      q).existsUnique_family
  obtain ⟨Φ, ⟨hcomp, hflip, hre⟩, huniq⟩ := key
  refine ⟨Φ, ⟨hcomp, hflip, fun T α i => ?_⟩, ?_⟩
  · refine (hre T (T.reindex α) α rfl _).trans ?_
    refine (isMonomial_reindexHomOfEq (R := R) q T _ α rfl (Pi.single i 1)).trans ?_
    rw [reindexMap_single]
    rfl
  · rintro Φ' ⟨hcomp', hflip', hre'⟩
    refine huniq Φ' ⟨hcomp', hflip', fun T T' α h x => ?_⟩
    subst h
    have e : ((Φ' T (T.reindex α) : (T.reindex α).FractionAlgebra R q ≃ₐ[R] T.FractionAlgebra R q) :
        (T.reindex α).FractionAlgebra R q →ₐ[R] T.FractionAlgebra R q) =
          reindexHomOfEq q T (T.reindex α) α rfl := by
      refine algHom_ext_fractionGen q fun i => ?_
      refine (hre' T α i).trans ?_
      refine Eq.symm ((isMonomial_reindexHomOfEq (R := R) q T _ α rfl (Pi.single i 1)).trans ?_)
      rw [reindexMap_single]
      rfl
    exact DFunLike.congr_fun e x

end Family

section Uniqueness

variable [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

omit [IsFareyAction G C] in
/-- Two maps that satisfy the formulas of Bonahon and Liu with respect to the same edges agree on
every generator, in each of the five cases of the formulas. -/
theorem SidesFormulas.apply_fractionGen_eq {T T' : IdealTriangulation G p cusp ι} {i j k l m : ι}
    {Ψ₁ Ψ₂ : T'.FractionAlgebra R q → T.FractionAlgebra R q}
    (h₁ : SidesFormulas q T T' i j k l m Ψ₁) (h₂ : SidesFormulas q T T' i j k l m Ψ₂)
    (hd : (j ≠ k ∧ j ≠ l ∧ j ≠ m ∧ k ≠ l ∧ k ≠ m ∧ l ≠ m) ∨ (j = l ∧ k ≠ m) ∨ (j = k ∧ l ≠ m) ∨
      (j = l ∧ k = m) ∨ (j = k ∧ l = m)) (h : ι) :
    Ψ₁ (T'.fractionGen q h) = Ψ₂ (T'.fractionGen q h) := by
  obtain ⟨a0, ai, a1, a2, a3, a4, a5⟩ := h₁
  obtain ⟨b0, bi, b1, b2, b3, b4, b5⟩ := h₂
  by_cases hi : h = i
  · rw [hi, ai, bi]
  by_cases hj : h = j
  · rw [hj]
    rcases hd with ⟨d1, d2, d3, d4, d5, d6⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
    · rw [(a1 d1 d2 d3 d4 d5 d6).1, (b1 d1 d2 d3 d4 d5 d6).1]
    · rw [(a2 d1 d2).1, (b2 d1 d2).1]
    · rw [(a3 d1 d2).1, (b3 d1 d2).1]
    · rw [(a4 d1 d2).1, (b4 d1 d2).1]
    · rw [(a5 d1 d2).1, (b5 d1 d2).1]
  by_cases hk : h = k
  · rw [hk]
    rcases hd with ⟨d1, d2, d3, d4, d5, d6⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
    · rw [(a1 d1 d2 d3 d4 d5 d6).2.1, (b1 d1 d2 d3 d4 d5 d6).2.1]
    · rw [(a2 d1 d2).2.1, (b2 d1 d2).2.1]
    · exact absurd (hk.trans d1.symm) hj
    · rw [(a4 d1 d2).2, (b4 d1 d2).2]
    · exact absurd (hk.trans d1.symm) hj
  by_cases hl : h = l
  · rw [hl]
    rcases hd with ⟨d1, d2, d3, d4, d5, d6⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
    · rw [(a1 d1 d2 d3 d4 d5 d6).2.2.1, (b1 d1 d2 d3 d4 d5 d6).2.2.1]
    · exact absurd (hl.trans d1.symm) hj
    · rw [(a3 d1 d2).2.1, (b3 d1 d2).2.1]
    · exact absurd (hl.trans d1.symm) hj
    · rw [(a5 d1 d2).2, (b5 d1 d2).2]
  by_cases hm : h = m
  · rw [hm]
    rcases hd with ⟨d1, d2, d3, d4, d5, d6⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
    · rw [(a1 d1 d2 d3 d4 d5 d6).2.2.2, (b1 d1 d2 d3 d4 d5 d6).2.2.2]
    · rw [(a2 d1 d2).2.2, (b2 d1 d2).2.2]
    · rw [(a3 d1 d2).2.2, (b3 d1 d2).2.2]
    · exact absurd (hm.trans d2.symm) hk
    · exact absurd (hm.trans d2.symm) hl
  · rw [a0 h hi hj hk hl hm, b0 h hi hj hk hl hm]

/-- An isomorphism that satisfies the formulas of Bonahon and Liu with respect to the sides of a
square of a diagonal exchange, in one of the five cases of the formulas, is the coordinate change
of the exchange. -/
theorem SidesFormulas.eq_flipAlgEquiv {T T' : IdealTriangulation G p cusp ι} {i j k l m : ι}
    {v₁ v₂ v₃ v₄ : C} {Ψ : T'.FractionAlgebra R q ≃ₐ[R] T.FractionAlgebra R q}
    (hΨ : SidesFormulas q T T' i j k l m Ψ) (hf : T.IsFlip T' i)
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i)
    (hj : T.label s(v₂, v₃) = some j) (hk : T.label s(v₁, v₂) = some k)
    (hl : T.label s(v₄, v₁) = some l) (hm : T.label s(v₃, v₄) = some m)
    (hd : (j ≠ k ∧ j ≠ l ∧ j ≠ m ∧ k ≠ l ∧ k ≠ m ∧ l ≠ m) ∨ (j = l ∧ k ≠ m) ∨ (j = k ∧ l ≠ m) ∨
      (j = l ∧ k = m) ∨ (j = k ∧ l = m)) (x : T'.FractionAlgebra R q) :
    Ψ x = flipAlgEquiv q hf x := by
  have e : (Ψ : T'.FractionAlgebra R q →ₐ[R] T.FractionAlgebra R q) =
      (flipAlgEquiv q hf : T'.FractionAlgebra R q →ₐ[R] T.FractionAlgebra R q) :=
    algHom_ext_fractionGen q fun h =>
      hΨ.apply_fractionGen_eq q (sidesFormulas_flipAlgEquiv q hf hq hi hj hk hl hm) hd h
  exact DFunLike.congr_fun e x

/-- **The formulas of Bonahon and Liu determine the coordinate changes of the diagonal
exchanges.** A family of isomorphisms between the fraction algebras of the Chekhov–Fock algebras
of the ideal triangulations that is compatible with composition and satisfies the formulas of
Bonahon and Liu is the coordinate change of the exchange on every pair of triangulations that
differ by a diagonal exchange. When the sides of the square of the exchange are in none of the
five cases of the formulas, the exchange back is, and the two isomorphisms are inverse to each
other. -/
theorem eq_flipAlgEquiv_of_sidesFormulas
    (Φ : ∀ T T' : IdealTriangulation G p cusp ι, T'.FractionAlgebra R q ≃ₐ[R] T.FractionAlgebra R q)
    (hcomp : ∀ (T T' T'' : IdealTriangulation G p cusp ι) (x : T''.FractionAlgebra R q),
      Φ T T'' x = Φ T T' (Φ T' T'' x))
    (hflip : ∀ (T T' : IdealTriangulation G p cusp ι) (i j k l m : ι) (v₁ v₂ v₃ v₄ : C),
      T.IsFlip T' i → T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some i →
      T.label s(v₂, v₃) = some j → T.label s(v₁, v₂) = some k → T.label s(v₄, v₁) = some l →
      T.label s(v₃, v₄) = some m → SidesFormulas q T T' i j k l m (Φ T T'))
    {T T' : IdealTriangulation G p cusp ι} {i : ι} (hf : T.IsFlip T' i)
    (x : T'.FractionAlgebra R q) : Φ T T' x = flipAlgEquiv q hf x := by
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, hq', hi, hi', ⟨ha, hb, hc, hd⟩, ⟨ha', hb', hc', hd'⟩⟩ :=
    hf.exists_square
  have hid : ∀ (U : IdealTriangulation G p cusp ι) (y : U.FractionAlgebra R q), Φ U U y = y :=
    fun U y => (Φ U U).injective (hcomp U U U y).symm
  have direct : ∀ {j k l m : ι} {w₁ w₂ w₃ w₄ : C}, T.IsLiftedSquare w₁ w₂ w₃ w₄ →
      T.label s(w₂, w₄) = some i → T.label s(w₂, w₃) = some j → T.label s(w₁, w₂) = some k →
      T.label s(w₄, w₁) = some l → T.label s(w₃, w₄) = some m →
      ((j ≠ k ∧ j ≠ l ∧ j ≠ m ∧ k ≠ l ∧ k ≠ m ∧ l ≠ m) ∨ (j = l ∧ k ≠ m) ∨ (j = k ∧ l ≠ m) ∨
        (j = l ∧ k = m) ∨ (j = k ∧ l = m)) → Φ T T' x = flipAlgEquiv q hf x :=
    fun {j k l m w₁ w₂ w₃ w₄} wq wi wj wk wl wm wd =>
      (hflip T T' i j k l m w₁ w₂ w₃ w₄ hf wq wi wj wk wl wm).eq_flipAlgEquiv q hf wq wi wj wk wl
        wm wd x
  have inverse : ∀ {j k l m : ι} {w₁ w₂ w₃ w₄ : C}, T'.IsLiftedSquare w₁ w₂ w₃ w₄ →
      T'.label s(w₂, w₄) = some i → T'.label s(w₂, w₃) = some j → T'.label s(w₁, w₂) = some k →
      T'.label s(w₄, w₁) = some l → T'.label s(w₃, w₄) = some m →
      ((j ≠ k ∧ j ≠ l ∧ j ≠ m ∧ k ≠ l ∧ k ≠ m ∧ l ≠ m) ∨ (j = l ∧ k ≠ m) ∨ (j = k ∧ l ≠ m) ∨
        (j = l ∧ k = m) ∨ (j = k ∧ l = m)) → Φ T T' x = flipAlgEquiv q hf x := by
    intro j k l m w₁ w₂ w₃ w₄ wq wi wj wk wl wm wd
    have h1 : ∀ y : T.FractionAlgebra R q, Φ T' T y = flipAlgEquiv q hf.symm y := fun y =>
      (hflip T' T i j k l m w₁ w₂ w₃ w₄ hf.symm wq wi wj wk wl wm).eq_flipAlgEquiv q hf.symm wq wi
        wj wk wl wm wd y
    apply (Φ T' T).injective
    rw [← hcomp, hid, h1]
    exact (flipAlgEquiv_flipAlgEquiv_symm q hf.symm x).symm
  have hi₂ : T.label s(v₄, v₂) = some i := by rw [Sym2.eq_swap]; exact hi
  have hi₂' : T'.label s(v₁, v₃) = some i := by rw [Sym2.eq_swap]; exact hi'
  by_cases hbd : b = d
  · by_cases hac : a = c
    · exact direct hq hi hb ha hd hc (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbd, hac⟩))))
    · exact direct hq hi hb ha hd hc (Or.inr (Or.inl ⟨hbd, hac⟩))
  by_cases hab : a = b
  · by_cases hcd : c = d
    · exact direct hq hi hb ha hd hc (Or.inr (Or.inr (Or.inr (Or.inr ⟨hab.symm, hcd.symm⟩))))
    · exact direct hq hi hb ha hd hc (Or.inr (Or.inr (Or.inl ⟨hab.symm, Ne.symm hcd⟩)))
  by_cases hcd : c = d
  · exact direct hq.rotate hi₂ hd hc hb ha (Or.inr (Or.inr (Or.inl ⟨hcd.symm, Ne.symm hab⟩)))
  by_cases hbc : b = c
  · by_cases had : a = d
    · exact inverse hq' hi' hc' hb' ha' hd'
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨hbc.symm, had⟩))))
    · exact inverse hq' hi' hc' hb' ha' hd' (Or.inr (Or.inr (Or.inl ⟨hbc.symm, had⟩)))
  by_cases had : a = d
  · exact inverse hq'.rotate hi₂' ha' hd' hc' hb' (Or.inr (Or.inr (Or.inl ⟨had, Ne.symm hbc⟩)))
  by_cases hac : a = c
  · exact inverse hq' hi' hc' hb' ha' hd' (Or.inr (Or.inl ⟨hac.symm, hbd⟩))
  · exact direct hq hi hb ha hd hc (Or.inl ⟨Ne.symm hab, hbd, hbc, had, hac, Ne.symm hcd⟩)

end Uniqueness

end IdealTriangulation

end FareySet
