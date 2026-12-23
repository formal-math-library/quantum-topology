import Canon.ClassicalLanglands.DModule.Dimension
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Criterion
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.OperatorLocalization
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.LocalFrame.ModuleLocalization

/-!
# Coherent D-modules on affine open subsets

On a smooth scheme over a field of characteristic zero the sheaf `D_X` is quasi-coherent as a left
`O_X`-module. So a differential operator on a basic open subset `D(g)` of an affine open `U`
becomes, after multiplication by a power of `g`, the restriction of one on `U`, and for a
quasi-coherent `D_X`-module being finitely generated on affine opens is a local property.

## Main results

* `ClassicalLanglands.isQuasicoherentDModule_unit`: `D_X` is quasi-coherent over `O_X`.
-/

universe u

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands

open AlgebraicGeometry CategoryTheory _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra
attribute [local instance] nonAssocSemiringSectionwiseEnd nonAssocRingSectionwiseEnd

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- On an affine open with coordinates, an operator on a basic open subset times a power of the
function is a restriction, and an operator restricting to zero is killed by a power. -/
theorem isLocalizingOn_unit_of_coordinateSystem {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) :
    ((forgetAction X).obj (SheafOfModules.unit (differentialOperatorSheaf X))).IsLocalizingOn U :=
    by
  classical
  refine ⟨fun g s => ?_, fun g t ht => ?_⟩
  all_goals
    let := restrictionAlgebra X (X.left.basicOpen_le g)
    have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
      hU.isLocalization_basicOpen g
    set Φ := differentialFrameOn X hU c
    set Ψ := differentialFrameBasicOpen X hU g c
    set r := (restrictSections X (X.left.basicOpen_le g)).toRingHom
  · obtain ⟨p, rfl⟩ := Ψ.nf.surjective (show differentialOperatorsOn X (X.left.basicOpen g) from s)
    obtain ⟨⟨_, N, rfl⟩, hN⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers g)
      p.support p.coeff
    choose b hb using hN
    refine ⟨N, Φ.nf (∑ m ∈ p.support.attach, MvPolynomial.monomial m.1 (b m.1 m.2)), ?_⟩
    change restrictOperators X (X.left.basicOpen_le g) _ =
      mulOn X (X.left.basicOpen g) (r g ^ N) * Ψ.nf p
    rw [restrictOperators_nf, ← coe_differentialFrameOn_coeff X (hU.basicOpen g),
      ← DifferentialFrame.nf_C_mul]
    refine congrArg _ (MvPolynomial.ext _ _ fun m => ?_)
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, map_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun j _ hj => by
        rw [if_neg fun e => hj (Subtype.ext e), map_zero]) (by simp), if_pos rfl, ← map_pow]
      exact (hb m hm).trans (Algebra.smul_def _ _)
    · rw [Finset.sum_eq_zero fun j _ => by
        rw [if_neg fun e => hm (by rw [← e]; exact j.2), map_zero],
        MvPolynomial.notMem_support_iff.1 hm, mul_zero]
  · obtain ⟨p, rfl⟩ := Φ.nf.surjective (show differentialOperatorsOn X U from t)
    have h0 : MvPolynomial.map r p = 0 := Ψ.nf.injective (by
      rw [map_zero, ← restrictOperators_nf X hU g c p]
      exact ht)
    have h (m : Fin n →₀ ℕ) : ∃ N, g ^ N * p.coeff m = 0 := by
      have hm := congrArg (MvPolynomial.coeff m) h0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at hm
      obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g)
        Γ(X.left, X.left.basicOpen g) _).1 hm
      exact ⟨N, hN⟩
    choose N hN using h
    refine ⟨p.support.sup N, ?_⟩
    change mulOn X U (g ^ p.support.sup N) * Φ.nf p = 0
    rw [← coe_differentialFrameOn_coeff X hU c, ← DifferentialFrame.nf_C_mul]
    refine (congrArg _ (MvPolynomial.ext _ _ fun m => ?_)).trans (map_zero Φ.nf)
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero]
    by_cases hm : m ∈ p.support
    · rw [← Nat.sub_add_cancel (Finset.le_sup (f := N) hm), pow_add, mul_assoc, hN, mul_zero]
    · rw [MvPolynomial.notMem_support_iff.1 hm, mul_zero]

/-- On a smooth scheme the sheaf of differential operators is quasi-coherent as a left module over
the functions. -/
theorem isQuasicoherentDModule_unit [Smooth X.hom] :
    isQuasicoherentDModule X (SheafOfModules.unit (differentialOperatorSheaf X)) := by
  choose U hxU hU n hc using exists_isAffineOpen_coordinateSystem X
  exact Scheme.Modules.isQuasicoherent_of_isLocalizingOn _ U hU
    (eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩)
    fun x => isLocalizingOn_unit_of_coordinateSystem (hU x) (hc x).some

/-- An operator on a basic open subset of an affine open becomes a restriction after
multiplication by a power of the function. -/
theorem exists_restrictOperators_eq_pow_mul_of_isAffineOpen [Smooth X.hom] {U : X.left.Opens}
    (hU : IsAffineOpen U) (g : Γ(X.left, U))
    (P : differentialOperatorsOn X (X.left.basicOpen g)) :
    ∃ (j : ℕ) (Q : differentialOperatorsOn X U), restrictOperators X (X.left.basicOpen_le g) Q =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ j) * P :=
  haveI : ((forgetAction X).obj
      (SheafOfModules.unit (differentialOperatorSheaf X))).IsQuasicoherent :=
    isQuasicoherentDModule_unit
  (Scheme.Modules.isLocalizingOn_of_isAffineOpen
    (M := (forgetAction X).obj (SheafOfModules.unit (differentialOperatorSheaf X))) hU).exists_lift
    g P

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] in
/-- A section over a basic open subset times a power of the function is a restriction. -/
theorem exists_restrictModule_eq_pow_smul (hM : isQuasicoherentDModule X M) {U : X.left.Opens}
    (hU : IsAffineOpen U) (g : Γ(X.left, U)) (y : sectionsModule X M (X.left.basicOpen g)) :
    ∃ (j : ℕ) (t : sectionsModule X M U), restrictModule X M (X.left.basicOpen_le g) t =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ j) • y :=
  haveI : ((forgetAction X).obj M).IsQuasicoherent := hM
  (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := (forgetAction X).obj M) hU).exists_lift g y

omit [CharZero k] in
/-- A section restricting to zero on a basic open subset is killed by a power of the function. -/
theorem exists_pow_smul_eq_zero (hM : isQuasicoherentDModule X M) {U : X.left.Opens}
    (hU : IsAffineOpen U) (g : Γ(X.left, U)) (t : sectionsModule X M U)
    (ht : restrictModule X M (X.left.basicOpen_le g) t = 0) :
    ∃ j : ℕ, mulOn X U (g ^ j) • t = 0 :=
  haveI : ((forgetAction X).obj M).IsQuasicoherent := hM
  (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := (forgetAction X).obj M) hU).exists_torsion
    g t ht

omit [CharZero k] in
/-- Multiplying a section by two functions is multiplying it by their product. -/
theorem mulOn_smul_smul (U : X.left.Opens) (a b : Γ(X.left, U)) (z : sectionsModule X M U) :
    mulOn X U a • mulOn X U b • z = mulOn X U (a * b) • z := by
  rw [smul_smul]
  exact congrArg (· • z) ((mulOn X U).map_mul a b).symm

omit [CharZero k] in
/-- A power of a function is invertible on its basic open subset. -/
theorem exists_mul_pow_restrictSections_eq_one {U : X.left.Opens} (hU : IsAffineOpen U)
    (g : Γ(X.left, U)) (i : ℕ) :
    ∃ v, v * restrictSections X (X.left.basicOpen_le g) g ^ i = 1 :=
  letI := restrictionAlgebra X (X.left.basicOpen_le g)
  haveI : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hU.isLocalization_basicOpen g
  ((IsLocalization.Away.algebraMap_isUnit (S := Γ(X.left, X.left.basicOpen g)) g).pow
    i).exists_left_inv

omit [CharZero k] in
/-- Restriction of a section times a power of a function. -/
theorem restrictModule_pow_smul {U V : X.left.Opens} (h : V ≤ U) (g : Γ(X.left, U)) (j : ℕ)
    (z : sectionsModule X M U) :
    restrictModule X M h (mulOn X U (g ^ j) • z) =
      mulOn X V (restrictSections X h g ^ j) • restrictModule X M h z := by
  rw [restrictModule_smul, restrictOperators_mulOn, map_pow]

/-- A power of the function moves from the right of an operator on its basic open subset to the
left. -/
theorem exists_restrictOperators_mul_eq [Smooth X.hom] {U : X.left.Opens} (hU : IsAffineOpen U)
    (g : Γ(X.left, U)) (P : differentialOperatorsOn X (X.left.basicOpen g)) (i : ℕ) :
    ∃ (l : ℕ) (Q : differentialOperatorsOn X U),
      restrictOperators X (X.left.basicOpen_le g) Q *
          mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ i) =
        mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ l) * P := by
  obtain ⟨v, hv⟩ := exists_mul_pow_restrictSections_eq_one hU g i
  obtain ⟨l, Q, hQ⟩ := exists_restrictOperators_eq_pow_mul_of_isAffineOpen hU g
    (P * mulOn X (X.left.basicOpen g) v)
  exact ⟨l, Q, by rw [hQ, mul_assoc, mul_assoc, ← map_mul, hv, map_one, mul_one]⟩

omit [CharZero k] in
/-- Sums of sections that are restrictions up to powers of a function are of that kind. -/
theorem restrictModule_add_pow_smul {U : X.left.Opens} (g : Γ(X.left, U)) (i i' : ℕ)
    (z z' : sectionsModule X M U) (a b : sectionsModule X M (X.left.basicOpen g))
    (ha : restrictModule X M (X.left.basicOpen_le g) z =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ i) • a)
    (hb : restrictModule X M (X.left.basicOpen_le g) z' =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ i') • b) :
    restrictModule X M (X.left.basicOpen_le g) (mulOn X U (g ^ i') • z + mulOn X U (g ^ i) • z') =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ (i + i')) •
        (a + b) := by
  rewrite [map_add, restrictModule_pow_smul, restrictModule_pow_smul, ha, hb,
    mulOn_smul_smul, mulOn_smul_smul, (pow_mul_comm _ i' i).trans (pow_add _ i i').symm, ← pow_add]
  exact (smul_add (mulOn X (X.left.basicOpen g) _) a b).symm

end SatakeTheory.RankOne.ClassicalLanglands
