import Canon.Lemmas.SphericalCover.PositiveLift
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.CentralizerModular
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.RibbonDataOfPremodular
import Canon.Lemmas.TensorCat.TwistCentralizeSimple

/-!
# The positive lifts of a braided fusion category with trivial Müger centre

Let `D` be an integral braided fusion category over an algebraically closed field of
characteristic zero whose Müger centre is trivial.

* `TensorCat.SphericalCover.eq_unit_of_forall_S_eq`: the ribbon data of the positive lifts of `D`
  in its spherical cover have trivial Müger centre;
* `TensorCat.exists_natDim_sq_dvd_of_hasTrivialMugerCenter`: the squares of the dimensions of the
  simple objects of `D` divide the dimension of `D`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {D : Type u} [Category.{v} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [IsFusion k D]

/-- If the Müger centre of `D` is trivial, the ribbon data of a system of lifts of the simple
objects of `D` to its spherical cover, with one lift over each class, have trivial Müger
centre: a lift whose row of the `S`-matrix is the product of the dimensions is the unit. -/
theorem SphericalCover.eq_unit_of_forall_S_eq [MonoidalPreadditive D] [MonoidalLinear k D]
    [RightRigidCategory D] [IsFusion k (SphericalCover D)]
    [Fintype (SimpleClass (SphericalCover D))] (hM : HasTrivialMugerCenter D)
    {P : SimpleClass (SphericalCover D) → Prop} [DecidablePred P]
    (hP : ModularData.IsFusionClosed
      (fun x y z : SimpleClass (SphericalCover D) => fusionCoeff k x.out y.out z.out)
      (SimpleClass.dual k) (SimpleClass.unit k (SphericalCover D)) P)
    (F : SimpleClass (SphericalCover D) → ℕ) {ℓ : SimpleClass D → SimpleClass (SphericalCover D)}
    (hℓ : ∀ c, P (ℓ c)) (hsurj : ∀ y, P y → ∃ c, ℓ c = y)
    (hforget : ∀ c, Nonempty ((SphericalCover.forget D).obj (ℓ c).out ≅ c.out))
    (hℓ1 : ℓ (SimpleClass.unit k D) = SimpleClass.unit k (SphericalCover D))
    {φ : algebraicClosure ℚ k →+* ℂ}
    {t : SimpleClass (SphericalCover D) → algebraicClosure ℚ k}
    (ht : ∀ x, (t x : k) =
      twistScalar k (pivotalTwist (SphericalCover D) pivotalIso pivotalIso_naturality) x.out)
    {S : Matrix {x // P x} {x // P x} ℂ}
    (hdata : ModularData.IsRibbonData
      (fun x y z : {x // P x} => fusionCoeff k x.1.out y.1.out z.1.out)
      (fun x => ⟨SimpleClass.dual k x.1, hP.dual_mem _ x.2⟩)
      ⟨SimpleClass.unit k _, hP.one_mem⟩ (fun x => F x.1) (fun x => φ (t x.1)) S)
    (x : {x // P x}) (hx : ∀ y, S x y = (F x.1 : ℂ) * F y.1) :
    x = ⟨SimpleClass.unit k _, hP.one_mem⟩ := by
  have hR : IsRibbon (pivotalTwist (SphericalCover D) pivotalIso pivotalIso_naturality) :=
    (SphericalCover.isPremodular_pivotalTwist (C := D) k).2
  have hunit : Simple (𝟙_ D) := IsFusion.simple_unit k D
  obtain ⟨c, hc⟩ := hsurj x.1 x.2
  obtain ⟨i⟩ := hforget c
  rw [hc] at i
  -- the underlying object of `x` is transparent
  have hcen : ∀ c' : SimpleClass D,
      Centralize ((SphericalCover.forget D).obj x.1.out) c'.out := by
    intro c'
    obtain ⟨i'⟩ := hforget c'
    have h1 : Centralize x.1.out (ℓ c').out := by
      refine hR.1.centralize_of_twistScalar_eq_mul k x.1.out (ℓ c').out fun z hz => ?_
      have h2 := hdata.twist_eq_mul_of_S_eq (x := x) (y := ⟨ℓ c', hℓ c'⟩)
        (z := ⟨z, hP.mul_mem _ _ _ x.2 (hℓ c') hz⟩) (hx _) hz
      rw [← map_mul] at h2
      have h3 := congrArg (fun w : algebraicClosure ℚ k => (w : k)) (φ.injective h2)
      simp only [MulMemClass.coe_mul, ht] at h3
      exact h3
    exact (Centralize.map (SphericalCover.forget D) h1).of_iso_right i'
  have hmu : mugerCenter D ((SphericalCover.forget D).obj x.1.out) :=
    (centralizer_iff_forall_simpleClass k (⊤ : ObjectProperty D) _).mpr fun c' _ => hcen c'
  obtain ⟨j⟩ := ((hasTrivialMugerCenter_iff_forall_simple k).mp hM) c.out inferInstance
    (centralizer_of_iso i hmu)
  obtain ⟨eu⟩ := SimpleClass.nonempty_unit_out_iso k (C := D)
  have hcu : c = SimpleClass.unit k D := SimpleClass.eq_of_nonempty_out_iso ⟨j ≪≫ eu.symm⟩
  apply Subtype.ext
  change x.1 = SimpleClass.unit k (SphericalCover D)
  rw [← hc, hcu, hℓ1]

/-- In an integral braided fusion category with trivial Müger centre whose dimension is a natural
number `N`, the dimension of a simple object is a natural number whose square divides `N`. -/
theorem exists_natDim_sq_dvd_of_hasTrivialMugerCenter (hint : ∀ X : D, ∃ n : ℤ, FPdim X = n)
    (hM : HasTrivialMugerCenter D) {N : ℕ} (hN : FPdimCat k D = N) (c : SimpleClass D) :
    ∃ m : ℕ, FPdim c.out = m ∧ m ^ 2 ∣ N := by
  classical
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := D)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have hE : IsFusion k (SphericalCover D) := SphericalCover.isFusion k two_ne_zero
  have hfinE : Finite (SimpleClass (SphericalCover D)) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass (SphericalCover D)) := Fintype.ofFinite _
  have hfinD : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  have hR : IsRibbon (pivotalTwist (SphericalCover D) pivotalIso pivotalIso_naturality) :=
    (SphericalCover.isPremodular_pivotalTwist (C := D) k).2
  obtain ⟨F, ℓ, hP, hℓ, hsurj, hinj, hforget, hFP, hℓ1⟩ :=
    SphericalCover.exists_positiveLift k (C := D) hint
  obtain ⟨φ, t, S, ht, hdata⟩ := hR.exists_isRibbonData k hP F (fun x hx => hx)
  have hdvd := hdata.sq_dvd_sum_sq
    (SphericalCover.eq_unit_of_forall_S_eq k hM hP F hℓ hsurj hforget hℓ1 ht hdata) ⟨ℓ c, hℓ c⟩
  have hbij : Function.Bijective (fun a : SimpleClass D =>
      (⟨ℓ a, hℓ a⟩ : {y // ribbonScalarDim k (pivotalTwist (SphericalCover D)
        pivotalIso pivotalIso_naturality) y.out = F y})) :=
    ⟨fun a a' h => hinj (congrArg Subtype.val h), fun y => by
      obtain ⟨a, ha⟩ := hsurj y.1 y.2
      exact ⟨a, Subtype.ext ha⟩⟩
  refine ⟨F (ℓ c), (hFP c).symm, ?_⟩
  have hsum : N = ∑ x : {y // ribbonScalarDim k (pivotalTwist (SphericalCover D)
      pivotalIso pivotalIso_naturality) y.out = F y}, F x.1 ^ 2 := by
    rw [← Function.Bijective.sum_comp hbij (fun x => F x.1 ^ 2)]
    have h2 : (N : ℝ) = ((∑ a : SimpleClass D, F (ℓ a) ^ 2 : ℕ) : ℝ) := by
      push_cast
      rw [← hN, FPdimCat, finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun a _ => by rw [hFP]
    exact_mod_cast h2
  rw [hsum]
  exact hdvd

end TensorCat
