/-
The higher cohomology of the units vanishes on affine curves.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Curve.Excision
import Canon.Lemmas.StatementNotions.EtaleCohomology.Curve.Localization
import Canon.Lemmas.StatementNotions.EtaleCohomology.Curve.Neighbourhood
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Integral
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Vanishing of the higher cohomology of the units on affine curves

Let `K` be a separably closed field such that the finite separable extensions of `K(X)` have no
higher cohomology. Then étale algebras over `K[X]` have no cohomology in degrees at least two.

A class vanishes where some polynomial is invertible. By induction on this polynomial it is enough
to treat one point `f = 0`. The class vanishes on an étale neighbourhood of the point, the
difference of the two reasons vanishes on a smaller one, and Mayer–Vietoris ends the proof.

## Main results

* `EtaleCohomology.UnitsResolution.exactAt_of_etale`: over principal ideal domains.
* `EtaleCohomology.UnitsResolution.exactAt_of_etale_polynomial`: over `K[X]`.
-/

universe u

open Polynomial TensorProduct

namespace StatementNotions.EtaleCohomology

/-- The fibres of an étale algebra over a closed point with étale sections have them too. -/
lemma hasEtaleSections_quotient {R : Type u} (E : Type u) [CommRing R] [CommRing E] [Algebra R E]
    [Algebra.Etale R E] (f : R) [(Ideal.span {f}).IsMaximal]
    [HasEtaleSections (R ⧸ Ideal.span {f})] :
    HasEtaleSections (E ⧸ Ideal.span {algebraMap R E f}) := by
  let C := R ⧸ Ideal.span {f}
  let D := E ⧸ Ideal.span {algebraMap R E f}
  let : Field C := Ideal.Quotient.field _
  let : Algebra C D := (Ideal.quotientMap (Ideal.span {algebraMap R E f}) (algebraMap R E) (by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton_self _)).toAlgebra
  have : IsScalarTower R C D := .of_algebraMap_eq' rfl
  have := Algebra.FormallyUnramified.finite_of_free C (C ⊗[R] E)
  let φ : C ⊗[R] E →ₐ[C] D := Algebra.TensorProduct.lift (Algebra.ofId C D)
    (Ideal.Quotient.mkₐ R _) fun _ _ ↦ .all _ _
  have : Module.Finite C D := .of_surjective φ.toLinearMap fun d ↦ by
    obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective d
    exact ⟨1 ⊗ₜ e, by simp [φ]; rfl⟩
  exact .of_finite C D

variable {k : Type u} [CommRing k]

namespace FlasqueComplex

variable (J : FlasqueComplex k) (n : ℕ)

/-- The complex has no cohomology in degree `n + 1` at an algebra. -/
def ExactAt (R : Type u) [CommRing R] [Algebra k R] : Prop :=
  ∀ x : J.obj (n + 1) R, J.d (n + 1) R x = 0 → ∃ y, J.d n R y = x

section Square

variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [Algebra k A]
  [Algebra k B] [Algebra k C] [Algebra k D] [Algebra A B] [IsScalarTower k A B] [Algebra A C]
  [IsScalarTower k A C] [Algebra B D] [IsScalarTower k B D] [Algebra A D] [IsScalarTower k A D]
  [IsScalarTower A B D] {f : A} [IsLocalization.Away f C]
  [IsLocalization.Away (algebraMap A B f) D] [Algebra.Etale A B]

/-- In the Mayer–Vietoris argument functions without common zeros with `f` may be inverted. -/
theorem exists_d_eq_of_away_of_isCoprime {h : A} (hfh : IsCoprime f h) {m : ℕ}
    (hB : ∀ b : B, ∃ a : A, algebraMap A B f ∣ b - algebraMap A B a)
    (s : B →ₐ[A] A ⧸ Ideal.span {f}) (α : C →ₐ[A] D) {x : J.obj (n + 2) A} {b : J.obj (n + 1) B}
    {c : J.obj (n + 1) C} (hb : J.d (n + 1) B b = J.map (n + 2) (IsScalarTower.toAlgHom k A B) x)
    (hc : J.d (n + 1) C c = J.map (n + 2) (IsScalarTower.toAlgHom k A C) x)
    {r : D} (hr : r = algebraMap A D (f ^ m * h)) {u : J.obj n (Localization.Away r)}
    (hu : J.d n _ u = J.map (n + 1) (IsScalarTower.toAlgHom k D _)
      (J.map (n + 1) (α.restrictScalars k) c -
        J.map (n + 1) (IsScalarTower.toAlgHom k B D) b)) : ∃ a, J.d (n + 1) A a = x := by
  subst hr
  let B' := Localization.Away (algebraMap A B h)
  obtain ⟨⟨s'⟩, hB'⟩ := exists_dvd_sub_away hfh hB s B'
  let D' := Localization.Away (algebraMap A B' f)
  have hf : IsUnit (algebraMap A D' f) := by
    rw [IsScalarTower.algebraMap_apply A B' D' f]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hh : IsUnit (algebraMap A D' h) := by
    rw [IsScalarTower.algebraMap_apply A B' D' h, IsScalarTower.algebraMap_apply A B B' h]
    exact (IsLocalization.Away.algebraMap_isUnit (S := B') (algebraMap A B h)).map _
  obtain ⟨φ, hφ⟩ := exists_algHom_away (D := D) (f := f) (IsScalarTower.toAlgHom A B D') hf
  obtain ⟨ψ, hψ⟩ := exists_algHom_away (D := Localization.Away (algebraMap A D (f ^ m * h))) φ
    (f := f ^ m * h) (by
      rw [map_mul, map_pow]
      exact (hf.pow m).mul hh)
  refine J.exists_d_eq_of_away n hB' s' (φ.comp α)
    (b := J.map (n + 1) (IsScalarTower.toAlgHom k B B') b) (c := c)
    (u := J.map n (ψ.restrictScalars k) u) ?_ hc ?_
  · rw [J.d_map, hb]
    exact J.map_map_algebraMap (n + 2) (IsScalarTower.toAlgHom A B B') x
  · have h₁ : (ψ.restrictScalars k).comp (IsScalarTower.toAlgHom k D _) = φ.restrictScalars k :=
      AlgHom.ext hψ
    have h₂ : (φ.restrictScalars k).comp (IsScalarTower.toAlgHom k B D) =
        (IsScalarTower.toAlgHom k B' D').comp (IsScalarTower.toAlgHom k B B') :=
      AlgHom.ext fun b ↦ (hφ b).trans (IsScalarTower.algebraMap_apply B B' D' b)
    rw [J.d_map, hu, ← J.map_comp, h₁, map_sub]
    refine congr_arg₂ (· - ·) (J.map_comp (n + 1) _ _ c).symm ?_
    rw [← J.map_comp, h₂, J.map_comp]

end Square

variable {J n}

lemma ExactAt.of_algEquiv {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (e : R ≃ₐ[k] S) (h : J.ExactAt n R) : J.ExactAt n S := by
  intro x hx
  obtain ⟨x, rfl⟩ := (J.bijective_map_algEquiv (n + 1) e).2 x
  rw [J.d_map, (injective_iff_map_eq_zero' _).1 (J.bijective_map_algEquiv (n + 2) e).1] at hx
  obtain ⟨y, rfl⟩ := h x hx
  exact ⟨J.map n e y, J.d_map n _ y⟩

lemma ExactAt.pi {ι : Type u} [Finite ι] (R : ι → Type u) [∀ i, CommRing (R i)]
    [∀ i, Algebra k (R i)] (h : ∀ i, J.ExactAt n (R i)) : J.ExactAt n (∀ i, R i) := by
  intro x hx
  have hx' (i : ι) : J.d (n + 1) (R i) (J.map (n + 1) (Pi.evalAlgHom k R i) x) = 0 := by
    rw [J.d_map, hx, map_zero]
  choose y hy using fun i ↦ h i _ (hx' i)
  obtain ⟨y, rfl⟩ := (J.bijective_pi n R).2 y
  exact ⟨y, (J.bijective_pi (n + 1) R).1 (funext fun i ↦ (J.d_map n _ y).symm.trans (hy i))⟩

section Generic

variable (F : Type u) [Field F] [Algebra k F]
  (hF : ∀ (L : Type u) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [Module.Finite F L] [Algebra.IsSeparable F L], J.ExactAt n L)

include hF in
lemma ExactAt.of_etale (D : Type u) [CommRing D] [Algebra k D] [Algebra F D] [IsScalarTower k F D]
    [Algebra.Etale F D] : J.ExactAt n D := by
  obtain ⟨I, _, A, _, _, e, h⟩ := (Algebra.Etale.iff_exists_algEquiv_prod F D).1 ‹_›
  let (i : I) : Algebra k (A i) := ((algebraMap F (A i)).comp (algebraMap k F)).toAlgebra
  have (i : I) : IsScalarTower k F (A i) := .of_algebraMap_eq' rfl
  refine .of_algEquiv (e.symm.restrictScalars k) (.pi A fun i ↦ ?_)
  obtain ⟨_, _⟩ := h i
  exact hF (A i)

include hF in
/-- A class on an étale algebra over a domain vanishes where some function of the base is
invertible. -/
lemma exists_d_eq_away_of_etale {R : Type u} [CommRing R] [Algebra k R] [Algebra R F]
    [IsScalarTower k R F] [IsFractionRing R F] {E : Type u} [CommRing E] [Algebra k E] [Algebra R E]
    [IsScalarTower k R E] [Algebra.Etale R E] {x : J.obj (n + 1) E} (hx : J.d (n + 1) E x = 0) :
    ∃ h ∈ nonZeroDivisors R, ∃ y : J.obj n (Localization.Away (algebraMap R E h)),
      J.d n _ y = J.map (n + 1) (IsScalarTower.toAlgHom k E _) x := by
  let := Algebra.TensorProduct.rightAlgebra (R := R) (A := E) (B := F)
  have : IsLocalization (Algebra.algebraMapSubmonoid E (nonZeroDivisors R)) (E ⊗[R] F) :=
    (Algebra.isLocalization_iff_isPushout (nonZeroDivisors R) F).2 inferInstance
  have hS : J.ExactAt n (E ⊗[R] F) :=
    .of_algEquiv ((Algebra.TensorProduct.comm R F E).restrictScalars k) (.of_etale F hF _)
  obtain ⟨y, hy⟩ := hS (J.map (n + 1) (IsScalarTower.toAlgHom k E (E ⊗[R] F)) x) (by
    rw [J.d_map, hx, map_zero])
  obtain ⟨_, ⟨h, hh, rfl⟩, z, hz⟩ :=
    J.exists_d_eq_away (Algebra.algebraMapSubmonoid E (nonZeroDivisors R)) n (E ⊗[R] F) hy
  exact ⟨h, hh, z, hz⟩

end Generic

section Step

variable {R : Type u} [CommRing R] [Algebra k R] {F : Type u} [Field F] [Algebra k F] [Algebra R F]
  [IsScalarTower k R F] [IsFractionRing R F]
  (hF : ∀ (L : Type u) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [Module.Finite F L] [Algebra.IsSeparable F L], J.ExactAt n L)

include hF in
/-- A class that vanishes where a prime element `f` of the base is invertible and on an étale cover
vanishes. -/
lemma exists_d_eq_of_irreducible [IsDomain R] [IsPrincipalIdealRing R] {f : R} (hf : Irreducible f)
    [HasEtaleSections (R ⧸ Ideal.span {f})] {E : Type u} [CommRing E] [Algebra k E] [Algebra R E]
    [IsScalarTower k R E] [Algebra.Etale R E] {x : J.obj (n + 2) E}
    {C : Type u} [CommRing C] [Algebra k C] [Algebra E C] [IsScalarTower k E C]
    [Algebra.Etale E C] [Module.FaithfullyFlat E C] {y : J.obj (n + 1) C}
    (hy : J.d (n + 1) C y = J.map (n + 2) (IsScalarTower.toAlgHom k E C) x)
    {z : J.obj (n + 1) (Localization.Away (algebraMap R E f))}
    (hz : J.d (n + 1) _ z = J.map (n + 2) (IsScalarTower.toAlgHom k E _) x) :
    ∃ y, J.d (n + 1) E y = x := by
  have : (Ideal.span {f}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hf
  have := hasEtaleSections_quotient E f
  obtain ⟨g, ⟨s⟩, hB⟩ := exists_etale_neighbourhood (A := E) (f := algebraMap R E f) C
  let : Algebra R C := ((algebraMap E C).comp (algebraMap R E)).toAlgebra
  have : IsScalarTower R E C := .of_algebraMap_eq' rfl
  have : IsScalarTower k R C := .of_algebraMap_eq' <| by
    rw [IsScalarTower.algebraMap_eq k E C, IsScalarTower.algebraMap_eq k R E,
      IsScalarTower.algebraMap_eq R E C, RingHom.comp_assoc]
  let B := Localization.Away g
  let D := Localization.Away (algebraMap E B (algebraMap R E f))
  have : Algebra.Etale E B := inferInstance
  have : Algebra.Etale E D := inferInstance
  have : IsScalarTower R E D := inferInstance
  have : IsScalarTower k R D := inferInstance
  have : Algebra.Etale R D := .comp R E D
  have hD : IsUnit (algebraMap E D (algebraMap R E f)) := by
    rw [IsScalarTower.algebraMap_apply E B D]
    exact IsLocalization.Away.algebraMap_isUnit _
  let α : Localization.Away (algebraMap R E f) →ₐ[E] D :=
    IsLocalization.liftAlgHom (M := .powers (algebraMap R E f)) (f := Algebra.ofId E D) (by
      rintro ⟨_, m, rfl⟩
      simpa [Algebra.ofId_apply] using hD.pow m)
  let b := J.map (n + 1) (IsScalarTower.toAlgHom k C B) y
  let u := J.map (n + 1) (α.restrictScalars k) z - J.map (n + 1) (IsScalarTower.toAlgHom k B D) b
  have hb : J.d (n + 1) B b = J.map (n + 2) (IsScalarTower.toAlgHom k E B) x := by
    rw [J.d_map, hy]
    exact J.map_map_algebraMap (n + 2) (IsScalarTower.toAlgHom E C B) x
  have hu : J.d (n + 1) D u = 0 := by
    rw [map_sub, J.d_map, J.d_map, hz, hb, map_map_algebraMap, sub_eq_zero]
    exact (J.map_map_algebraMap (n + 2) (IsScalarTower.toAlgHom E B D) x).symm
  obtain ⟨h, hh, v, hv⟩ := exists_d_eq_away_of_etale (R := R) F hF hu
  obtain ⟨m, h', hh', rfl⟩ := WfDvdMonoid.max_power_factor (nonZeroDivisors.ne_zero hh) hf
  exact J.exists_d_eq_of_away_of_isCoprime n
    ((hf.coprime_iff_not_dvd.2 hh').map (algebraMap R E)) hB s α hb hz
    (by rw [IsScalarTower.algebraMap_apply R E D, map_mul, map_pow]) hv

end Step

end FlasqueComplex

namespace UnitsResolution

variable (J : UnitsResolution k) {R : Type u} [CommRing R] [Algebra k R] [IsDomain R]
  [IsPrincipalIdealRing R]

/-- **The higher cohomology of the units vanishes on curves.** Let `R` be a principal ideal domain
with separably closed residue fields such that the finite separable extensions of its fraction field
have no higher cohomology. Then étale algebras over `R` have no cohomology in degrees at least
two. -/
theorem exactAt_of_etale (hR : ∀ f : R, Irreducible f → HasEtaleSections (R ⧸ Ideal.span {f}))
    (F : Type u) [Field F] [Algebra k F] [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F]
    (hF : ∀ (L : Type u) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
      [Module.Finite F L] [Algebra.IsSeparable F L] (n : ℕ), J.ExactAt n L)
    (E : Type u) [CommRing E] [Algebra k E] [Algebra R E] [IsScalarTower k R E] [Algebra.Etale R E]
    (n : ℕ) : J.ExactAt (n + 1) E := by
  intro x hx
  obtain ⟨h, hh, y, hy⟩ := FlasqueComplex.exists_d_eq_away_of_etale (R := R) F
    (fun L ↦ hF L (n + 1)) hx
  replace hh := nonZeroDivisors.ne_zero hh
  induction h using WfDvdMonoid.induction_on_irreducible generalizing E with
  | zero => exact absurd rfl hh
  | unit u hu =>
    let φ : Localization.Away (algebraMap R E u) →ₐ[E] E :=
      IsLocalization.liftAlgHom (M := .powers (algebraMap R E u)) (f := AlgHom.id E E) (by
        rintro ⟨_, m, rfl⟩
        exact (hu.map (algebraMap R E)).pow m)
    refine ⟨J.map (n + 1) (φ.restrictScalars k) y, ?_⟩
    rw [J.d_map, hy, J.map_map_algebraMap]
    exact J.map_id (n + 2) x
  | mul a i ha hi ih =>
    have := hR i hi
    let E' := Localization.Away (algebraMap R E a)
    let C := Localization.Away (algebraMap R E' i)
    have hC : IsUnit (algebraMap E C (algebraMap R E (i * a))) := by
      rw [← IsScalarTower.algebraMap_apply R E C (i * a), map_mul]
      refine .mul ?_ ?_
      · rw [IsScalarTower.algebraMap_apply R E' C i]
        exact IsLocalization.Away.algebraMap_isUnit _
      · rw [IsScalarTower.algebraMap_apply R E' C a, IsScalarTower.algebraMap_apply R E E' a]
        exact (IsLocalization.Away.algebraMap_isUnit (S := E') (algebraMap R E a)).map _
    let φ : Localization.Away (algebraMap R E (i * a)) →ₐ[E] C :=
      IsLocalization.liftAlgHom (M := .powers (algebraMap R E (i * a))) (f := Algebra.ofId E C) (by
        rintro ⟨_, m, rfl⟩
        simpa [Algebra.ofId_apply] using hC.pow m)
    have hx' : J.d (n + 2) E' (J.map (n + 2) (IsScalarTower.toAlgHom k E E') x) = 0 := by
      rw [J.d_map, hx, map_zero]
    obtain ⟨S, _, _, _, _, _, _, b, hb⟩ := J.exists_cover _ hx'
    obtain ⟨y', hy'⟩ := FlasqueComplex.exists_d_eq_of_irreducible (R := R) (F := F)
      (fun L ↦ hF L n) hi hb (z := J.map (n + 1) (φ.restrictScalars k) y) (by
        rw [J.d_map, hy, J.map_map_algebraMap]
        exact (J.map_map_algebraMap (n + 2) (IsScalarTower.toAlgHom E E' C) x).symm)
    exact ih E x hx y' hy' ha

/-- **The higher cohomology of the units vanishes on affine curves** over a separably closed field
if it vanishes on the finite separable extensions of the field of rational functions. -/
theorem exactAt_of_etale_polynomial (K : Type u) [Field K] [IsSepClosed K] [Algebra k K]
    (F : Type u) [Field F] [Algebra k F] [Algebra K[X] F] [IsScalarTower k K[X] F]
    [IsFractionRing K[X] F]
    (hF : ∀ (L : Type u) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
      [Module.Finite F L] [Algebra.IsSeparable F L] (n : ℕ), J.ExactAt n L)
    (E : Type u) [CommRing E] [Algebra k E] [Algebra K[X] E] [IsScalarTower k K[X] E]
    [Algebra.Etale K[X] E] (n : ℕ) : J.ExactAt (n + 1) E :=
  J.exactAt_of_etale (fun f hf ↦
    have : Module.Finite K (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
    .of_finite K (AdjoinRoot f)) F hF E n

end UnitsResolution

end StatementNotions.EtaleCohomology
