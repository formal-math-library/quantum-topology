/-
The Weyl factors of a tensor product of tilting modules, through characters.
-/
import Canon.Lemmas.RootSystem.TensorMultiplicityOne
import Canon.Lemmas.Tilting.Character.WeylFiltration
import Canon.Lemmas.RootSystem.WeylMultiplicityCount
import Canon.Lemmas.Tilting.Character.Tensor
import Canon.Lemmas.Tilting.Character.Weyl
import Canon.Lemmas.Tilting.Ribbon.WeylLattice
import Canon.Lemmas.Tilting.Linkage.CentralOperator
import Canon.Lemmas.Tilting.Ribbon.Monoidal

/-!
# The Weyl factors of a tensor product of tilting modules

Let `C` be a Cartan datum of finite type, `k` a field of characteristic zero and `ζ` a unit of
`k`.  The formal character of a tilting module is a sum of Weyl characters of dominant weights,
one for each factor of a Weyl filtration, so the multiplicity of the Weyl character of `κ` in it
counts the factors `Δ(κ)`.  The character being multiplicative, the factors of a tensor product
of two tilting modules are governed by the multiplicities `m_{ab}^κ` of the classical Racah
formula:

* `Tilting.tensorMultiplicity_nonneg`: the multiplicities `m_{xy}^κ` are not negative;
* `Tilting.exists_character_eq_sum_of_isTilting`, `Tilting.weylMultiplicity_character_nonneg`:
  the character of a tilting module and the sign of its multiplicities;
* `Tilting.exists_tensorMultiplicity_ne_zero_of_weylMultiplicity_character_tensorObj_ne_zero`:
  a Weyl factor `Δ(κ)` of `M ⊗ N` comes from factors `Δ(a)` of `M` and `Δ(b)` of `N` with
  `m_{ab}^κ ≠ 0`;
* `Tilting.weylMultiplicity_character_tensorObj_ne_zero`: the converse.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory
open scoped TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k]

/-- The multiplicities of the classical Racah formula are not negative: for dominant `x` and
`y` the multiplicity `m_{xy}^κ` is the number of factors `Δ(κ)` of a Weyl filtration of the
tensor product `Δ(x) ⊗ Δ(y)` of the Weyl modules over the rational numbers at the unit `1`. -/
theorem tensorMultiplicity_nonneg (hC : C.IsFiniteType) (x y κ : I → ℤ) :
    0 ≤ C.tensorMultiplicity x y κ := by
  by_cases hxy : C.IsDominant x ∧ C.IsDominant y
  · obtain ⟨hx, hy⟩ := hxy
    -- the Weyl modules over `ℚ` at `1`, as objects
    have hfil : ∀ {z : I → ℤ} (hz : C.IsDominant z),
        letI : Module (RestrictedUq (RootDatum.rootLattice C) ℚ ((1 : ℚˣ) ^ C.index))
            (weylObj C (1 : ℚˣ) hC hz).V :=
          Module.compHom _ (weylObj C (1 : ℚˣ) hC hz).ρ.toRingHom
        HasWeylFiltration C ℚ ((1 : ℚˣ) ^ C.index) (weylObj C (1 : ℚˣ) hC hz).V := by
      intro z hz
      let _ : Module (RestrictedUq (RootDatum.rootLattice C) ℚ ((1 : ℚˣ) ^ C.index))
          (weylObj C (1 : ℚˣ) hC hz).V :=
        Module.compHom _ (weylObj C (1 : ℚˣ) hC hz).ρ.toRingHom
      exact HasFiltration.of_linearEquiv
        ((isRepHom_weylObjEquiv C (1 : ℚˣ) hC hz).toLinearEquiv
          (weylObjEquiv C (1 : ℚˣ) hC hz))
        (hasWeylFiltration_weylModule C ℚ _ hz)
    have hchar : ∀ {z : I → ℤ} (hz : C.IsDominant z),
        RestrictedUq.character (weylObj C (1 : ℚˣ) hC hz).ρ = C.weylCharacter z := fun hz => by
      have := finite_weylModule C hC ((1 : ℚˣ) ^ C.index) hz
      rw [← RestrictedUq.character_eq_of_isRepHom (weylObjEquiv C (1 : ℚˣ) hC hz)
        (isRepHom_weylObjEquiv C (1 : ℚˣ) hC hz), character_weylModule C _ hC hz]
    have h1x := isTypeOne_weylObj C (1 : ℚˣ) hC hx
    have h1y := isTypeOne_weylObj C (1 : ℚˣ) hC hy
    obtain ⟨n, z, hz, hch⟩ := exists_character_eq_sum_of_hasFiltration C ((1 : ℚˣ) ^ C.index)
      hC C.IsDominant (fun _ h => h) (weylObj C (1 : ℚˣ) hC hx ⊗ weylObj C (1 : ℚˣ) hC hy)
      (RestrictedUq.isTypeOne_tensorRep h1x h1y)
      (hasWeylFiltration_tensorRep_of_isFiniteType C ((1 : ℚˣ) ^ C.index) hC _ _ (hfil hx)
        (hfil hy))
    rw [← C.weylMultiplicity_weylCharacter_mul hC hx hy κ, ← hchar hx, ← hchar hy,
      ← character_tensorObj C _ _ _ h1x h1y, hch, C.weylMultiplicity_sum_weylCharacter hC z hz κ]
    exact Nat.cast_nonneg _
  · rw [CartanDatum.tensorMultiplicity, if_neg fun h => hxy ⟨h.1, h.2.1⟩]

section AnyUnit

variable (ζ : kˣ)

/-- The formal character of a tilting module is the sum of the Weyl characters of a finite
family of dominant weights, the highest weights of the factors of a Weyl filtration. -/
theorem exists_character_eq_sum_of_isTilting (hC : C.IsFiniteType)
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (hM : isTilting C ζ M) :
    ∃ (n : ℕ) (y : Fin n → I → ℤ), (∀ j, C.IsDominant (y j)) ∧
      RestrictedUq.character M.ρ = ∑ j, C.weylCharacter (y j) :=
  exists_character_eq_sum_of_hasFiltration C ζ hC C.IsDominant (fun _ h => h) M hM.1 hM.2.1

/-- The multiplicities of the Weyl characters in the character of a tilting module are not
negative: they count the factors of a Weyl filtration. -/
theorem weylMultiplicity_character_nonneg (hC : C.IsFiniteType)
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (hM : isTilting C ζ M)
    (κ : I → ℤ) : 0 ≤ C.weylMultiplicity (RestrictedUq.character M.ρ) κ := by
  obtain ⟨n, y, hy, hch⟩ := exists_character_eq_sum_of_isTilting C ζ hC hM
  rw [hch, C.weylMultiplicity_sum_weylCharacter hC y hy κ]
  exact Nat.cast_nonneg _

/-- A Weyl factor of a tensor product of tilting modules comes from Weyl factors of the two
modules: if the Weyl character of `κ` occurs in the character of `M ⊗ N`, then those of some
weights `a` and `b` occur in the characters of `M` and `N`, and the multiplicity `m_{ab}^κ` of
the classical Racah formula is not zero. -/
theorem exists_tensorMultiplicity_ne_zero_of_weylMultiplicity_character_tensorObj_ne_zero
    (hC : C.IsFiniteType) {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hM : isTilting C ζ M) (hN : isTilting C ζ N) {κ : I → ℤ}
    (h : C.weylMultiplicity (RestrictedUq.character (M ⊗ N).ρ) κ ≠ 0) :
    ∃ a b : I → ℤ, C.weylMultiplicity (RestrictedUq.character M.ρ) a ≠ 0 ∧
      C.weylMultiplicity (RestrictedUq.character N.ρ) b ≠ 0 ∧
      C.tensorMultiplicity a b κ ≠ 0 := by
  obtain ⟨n, y, hy, hchM⟩ := exists_character_eq_sum_of_isTilting C ζ hC hM
  obtain ⟨m, z, hz, hchN⟩ := exists_character_eq_sum_of_isTilting C ζ hC hN
  rw [character_tensorObj C ζ M N hM.1 hN.1, hchM, hchN,
    C.weylMultiplicity_sum_mul_sum hC y z hy hz κ] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  refine ⟨y j, z l, ?_, ?_, hl⟩
  · rw [hchM, C.weylMultiplicity_sum_weylCharacter hC y hy (y j)]
    exact Nat.cast_ne_zero.2
      (Finset.card_ne_zero.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩⟩)
  · rw [hchN, C.weylMultiplicity_sum_weylCharacter hC z hz (z l)]
    exact Nat.cast_ne_zero.2
      (Finset.card_ne_zero.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, rfl⟩⟩)

/-- Conversely the factors of `Δ(a) ⊗ Δ(b)` are factors of the tensor product of two tilting
modules with the factors `Δ(a)` and `Δ(b)`: the multiplicities of the classical Racah formula
are not negative, so no two of them cancel. -/
theorem weylMultiplicity_character_tensorObj_ne_zero (hC : C.IsFiniteType)
    {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hM : isTilting C ζ M) (hN : isTilting C ζ N) {a b κ : I → ℤ}
    (ha : C.weylMultiplicity (RestrictedUq.character M.ρ) a ≠ 0)
    (hb : C.weylMultiplicity (RestrictedUq.character N.ρ) b ≠ 0)
    (h : C.tensorMultiplicity a b κ ≠ 0) :
    C.weylMultiplicity (RestrictedUq.character (M ⊗ N).ρ) κ ≠ 0 := by
  obtain ⟨n, y, hy, hchM⟩ := exists_character_eq_sum_of_isTilting C ζ hC hM
  obtain ⟨m, z, hz, hchN⟩ := exists_character_eq_sum_of_isTilting C ζ hC hN
  rw [hchM, C.weylMultiplicity_sum_weylCharacter hC y hy a] at ha
  rw [hchN, C.weylMultiplicity_sum_weylCharacter hC z hz b] at hb
  obtain ⟨j, hj⟩ := Finset.card_ne_zero.1 (Nat.cast_ne_zero.1 ha)
  obtain ⟨l, hl⟩ := Finset.card_ne_zero.1 (Nat.cast_ne_zero.1 hb)
  obtain rfl := (Finset.mem_filter.1 hj).2
  obtain rfl := (Finset.mem_filter.1 hl).2
  rw [character_tensorObj C ζ M N hM.1 hN.1, hchM, hchN,
    C.weylMultiplicity_sum_mul_sum hC y z hy hz κ]
  have hnn : ∀ j' ∈ Finset.univ, 0 ≤ ∑ l', C.tensorMultiplicity (y j') (z l') κ :=
    fun j' _ => Finset.sum_nonneg fun l' _ => tensorMultiplicity_nonneg C hC (y j') (z l') κ
  refine fun h0 => h ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 j (Finset.mem_univ j)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun l' _ =>
    tensorMultiplicity_nonneg C hC (y j) (z l') κ).1 h1 l (Finset.mem_univ l)

end AnyUnit

end Tilting
