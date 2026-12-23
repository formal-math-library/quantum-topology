import Canon.Lemmas.GarsideBaxter.FiniteGeneration.HeightOne.RegularQuotient
import Canon.Lemmas.Links5.Proofs.FriedlanderSuslin.PowerNonzero
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The classes of the central family do not vanish

Along `k[x]/(x ^ p)`, mapped in by an elementary matrix outside the diagonal, the class of that
matrix is the class of degree two of `k[x]/(x ^ p)`, whose powers do not vanish.

## Main statement

* `Published5.FriedlanderSuslin.glMemberClass_pow_ne_zero`: the powers of the classes.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits CentralRegular Polynomial GarsideBaxter.FiniteGeneration
open scoped ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published5.FriedlanderSuslin

section Truncated

variable (k : Type u) [Field k] (p : ℕ)

/-- The truncated polynomial ring. -/
abbrev Truncated : Type u :=
  k[X] ⧸ Ideal.span {(X ^ p : k[X])}

/-- The truncated polynomial ring is a quotient by a regular element. -/
theorem isCentralQuotient_truncated :
    IsCentralQuotient (Ideal.Quotient.mk (Ideal.span {(X ^ p : k[X])})) (X ^ p : k[X]) where
  surjective := Ideal.Quotient.mk_surjective
  commute a := mul_comm _ _
  regular a ha := (mul_eq_zero.1 ha).resolve_left (pow_ne_zero _ X_ne_zero)
  ker_iff a := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rfl

end Truncated

variable {k : Type u} [Field k] {m : Type} [Fintype m] [DecidableEq m] {H : Type u} [Ring H]
  [HopfAlgebra k H] {p : ℕ} [Fact p.Prime] [CharP k p]
  {π : UniversalEnvelopingAlgebra k (Matrix m m k) →ₐ[k] H}
  (hπ : IsQuotientBy (glCentralFamily k m p) π Finset.univ)

/-- The power of an elementary matrix outside the diagonal belongs to the central family. -/
theorem ι_single_pow {v : m × m} (hv : v.1 ≠ v.2) :
    UniversalEnvelopingAlgebra.ι k (Matrix.single v.1 v.2 (1 : k)) ^ p =
      glCentralFamily k m p v := by
  have h : Matrix.single v.1 v.2 (1 : k) ^ p = 0 := by
    have h2 : Matrix.single v.1 v.2 (1 : k) ^ 2 = 0 := by
      rw [sq, Matrix.single_mul_single_of_ne _ _ _ _ hv.symm]
    rw [← Nat.sub_add_cancel (Fact.out : p.Prime).two_le, pow_add, h2, mul_zero]
  show _ = UniversalEnvelopingAlgebra.ι k _ ^ p - UniversalEnvelopingAlgebra.ι k _
  rw [h, map_zero, sub_zero]

/-- The map from the truncated polynomial ring given by an element of nilpotent power. -/
def truncatedMap {R : Type u} [Ring R] [Algebra k R] (x : R) (hx : x ^ p = 0) :
    Truncated k p →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (aeval x) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_pow, aeval_X, hx, zero_mul]

include hπ in
/-- The power of the image of an elementary matrix outside the diagonal. -/
theorem map_ι_single_pow {v : m × m} (hv : v.1 ≠ v.2) :
    π (UniversalEnvelopingAlgebra.ι k (Matrix.single v.1 v.2 (1 : k))) ^ p = 0 := by
  rw [← map_pow, ι_single_pow hv, hπ.ker_iff]
  exact Ideal.subset_span ⟨v, Finset.mem_coe.2 (Finset.mem_univ v), rfl⟩

/-- The map onto the trivial module stays onto. -/
theorem epi_counitHom {B : Type u} [Ring B] [Algebra k B] (ψ : B →ₐ[k] H) :
    Epi (ModuleCat.ringMap ψ.toRingHom ≫
      (ModuleCat.restrictScalars ψ.toRingHom).map (counitHom (k := k) (H := H))) :=
  (ModuleCat.epi_iff_surjective _).2 fun c =>
    ⟨algebraMap k B (Bialgebra.trivialModuleEquiv k H c),
      (congrArg (counitHom (k := k) (H := H)) (ψ.commutes _)).trans
        ((Bialgebra.counitAlgHom k H).commutes (Bialgebra.trivialModuleEquiv k H c))⟩

/-- **The powers of the classes outside the diagonal do not vanish.** -/
theorem glMemberClass_pow_ne_zero {v : m × m} (hv : v.1 ≠ v.2)
    (hι : Coalgebra.counit (R := k)
      (π (UniversalEnvelopingAlgebra.ι k (Matrix.single v.1 v.2 (1 : k)))) = 0) (q : ℕ) :
    (glMemberClass hπ v).element ^ q ≠ 0 := by
  set E := UniversalEnvelopingAlgebra.ι k (Matrix.single v.1 v.2 (1 : k)) with hE
  let ψ : Truncated k p →ₐ[k] H := truncatedMap (π E) (map_ι_single_pow hπ hv)
  let φ : k[X] →ₐ[k] (UniversalEnvelopingAlgebra k (Matrix m m k) ⧸
      centralSpan (glCentralFamily k m p) (Finset.univ.erase v)) :=
    aeval (Ideal.Quotient.mkₐ k _ E)
  have hφ : (lift hπ (Finset.erase_subset v Finset.univ)).comp φ =
      ψ.comp (Ideal.Quotient.mkₐ k _) := by
    apply Polynomial.algHom_ext
    show lift hπ (Finset.erase_subset v Finset.univ) (aeval (Ideal.Quotient.mkₐ k _ E) X) =
      aeval (π E) X
    rw [aeval_X, aeval_X]
    rfl
  have hepi := epi_counitHom ψ
  have e := IsCentralQuotient.map_classTwo (isCentralQuotient_truncated k p)
    (isCentralQuotient_lift (isRegularFamily_glCentralFamily p) hπ (Finset.mem_univ v))
    φ.toRingHom ψ.toRingHom (fun a => DFunLike.congr_fun hφ a) (by
      show aeval (Ideal.Quotient.mkₐ k _ E) (X ^ p) = Ideal.Quotient.mkₐ k _ _
      rw [map_pow, aeval_X, ← map_pow, ι_single_pow hv]) (counitHom (k := k))
  set G := ModuleCat.ringMap ψ.toRingHom ≫
    (ModuleCat.restrictScalars ψ.toRingHom).map (counitHom (k := k) (H := H)) with hG
  have hproj : Projective ((isCentralQuotient_truncated k p).coverKer G) :=
    ModuleCat.projective_of_categoryTheory_projective _
  have hX : ∀ c : (ModuleCat.restrictScalars ψ.toRingHom).obj (Bialgebra.trivialModule k H),
      Ideal.Quotient.mk (Ideal.span {(X ^ p : k[X])}) X • c = 0 := fun c => by
    have hψ : ψ (Ideal.Quotient.mk _ X) = π E := aeval_X (π E)
    refine (Bialgebra.trivialModuleEquiv k H).injective
      ((Bialgebra.trivialModuleEquiv_smul (k := k) (H := H)
        (ψ (Ideal.Quotient.mk _ X)) c).trans ?_)
    rw [hψ, hι, zero_mul]
    exact (map_zero (Bialgebra.trivialModuleEquiv k H)).symm
  have h0 := IsCentralQuotient.of_classTwo_pow_ne_zero (isCentralQuotient_truncated k p)
    G ?_ ?_ q
  · intro h
    apply h0
    replace h : ExtAlgebra.of 2 ((isCentralQuotient_lift (isRegularFamily_glCentralFamily p) hπ
      (Finset.mem_univ v)).classTwo (counitHom (k := k))) ^ q = 0 := h
    have h1 := congrArg (ExtAlgebra.mapTo k (ModuleCat.restrictScalars ψ.toRingHom) (Iso.refl _)) h
    rw [map_pow, map_zero, ExtAlgebra.mapTo_of] at h1
    rw [e]
    simpa using h1
  · intro u
    ext y
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective G).1 inferInstance y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmem : (X : k[X]) ∈ LinearMap.ker ((isCentralQuotient_truncated k p).cover G).hom := by
      have h := map_smul G.hom (Ideal.Quotient.mk (Ideal.span {(X ^ p : k[X])}) X) 1
      rw [hX, smul_eq_mul, mul_one] at h
      exact h
    show u ((isCentralQuotient_truncated k p).inflate G (G _)) = 0
    rw [IsCentralQuotient.inflate_apply, IsCentralQuotient.mulClass_map,
      show a • (⟨X ^ p, (isCentralQuotient_truncated k p).mem_coverKer G⟩ :
        (isCentralQuotient_truncated k p).coverKer G) = (X : k[X]) • (a * X ^ (p - 2)) •
          (⟨X, hmem⟩ : (isCentralQuotient_truncated k p).coverKer G) from Subtype.ext ?_,
      ← IsCentralQuotient.smul_mkClass]
    · exact (map_smul u.hom _ _).trans (hX _)
    · show a * X ^ p = X * (a * X ^ (p - 2) * X)
      rw [← Nat.sub_add_cancel (Fact.out : p.Prime).two_le, Nat.add_sub_cancel]
      ring
  · intro h
    have := ModuleCat.subsingleton_of_isZero h
    exact one_ne_zero (α := k) ((Bialgebra.trivialModuleEquiv k H).symm.injective
      (Subsingleton.elim (α := (ModuleCat.restrictScalars ψ.toRingHom).obj
        (Bialgebra.trivialModule k H)) _ _))

end Published5.FriedlanderSuslin
