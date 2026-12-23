/-
Independence over the image of a Chebyshev-Frobenius homomorphism of the monomials in central
elements that can be added to the diagrams of a surface.
-/
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.Skein.Peripheral.LeadingPower
import Canon.Lemmas.Skein.Peripheral.TriangularIndependent
import Canon.Lemmas.Skein.ThreadedComb

/-!
# Independence of monomials over the image of a Chebyshev-Frobenius homomorphism

Let `F` be an oriented surface whose skein algebras at `ε` and `ζ` have the bases of the monomials
of the primitive diagrams with positive integers on their curves, and let `Ch` be a homomorphism
from the skein algebra at `ε` to the skein algebra at `ζ` which sends the class of every simple
closed curve `C` to `T_N (C)`.  Let `P v` be central elements of the skein algebra at `ζ` such
that

* multiplying the monomial of a diagram by a monomial `∏ v, P v ^ a v` gives the monomial of a
  diagram, whose total integer is the total integer of the first plus `∑ v, a v`;
* the products of the `N`-th power of the monomial of a diagram and a monomial `∏ v, P v ^ a v`
  with all `a v < N` determine the diagram up to isotopy and the exponents `a`.

Then the elements `Ch y * ∏ v, P v ^ a v` with all `a v < N` are independent over the skein
algebra at `ε`: the image under `Ch` of the monomial of a diagram is the `N`-th power of its
monomial at `ζ` plus monomials of smaller total integer, so these elements are triangular with
respect to the basis of monomials at `ζ`.

## Main results

* `Skein.ThreadedDiagram.injective_sum_mul_of_forall_exists_monomial`: the independence.
-/

open scoped Manifold ContDiff
open Set Polynomial

namespace Skein.ThreadedDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **Independence of monomials in central elements over the image of a Chebyshev-Frobenius
homomorphism.**  Let the monomials of the primitive diagrams with positive integers, one for each
isotopy class, form bases `bε`, `bζ` of the skein algebras of `F` at `ε` and `ζ`, let `Ch` send
the class of every simple closed curve `C` to `T_N (C)`, with `N ≠ 0`, and let `P v` be central
elements at `ζ`.  Suppose that the product of the monomial of a diagram and a monomial
`∏ v, P v ^ a v` is the monomial of a diagram whose total integer is the sum of the two total
exponents, and that the products of the monomial of a diagram with its integers multiplied by `N`
and a monomial `∏ v, P v ^ a v` with all `a v < N` determine the diagram up to isotopy and `a`.
Then the map sending a family `x` to the sum of the `Ch (x a) * ∏ v, P v ^ a v` is injective. -/
theorem injective_sum_mul_of_forall_exists_monomial (o : Manifold.Orientation (𝓡∂ 2) F)
    {R : Type*} [CommRing R] [Nontrivial R] {ε ζ : Rˣ} {N : ℕ} (hN : N ≠ 0)
    (bε : Module.Basis
      (Quot fun w w' : {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i} => w.1.IsotopicB w'.1)
      R (SkeinModule (thickenedOrientation o) R ε))
    (hbε : ∀ w, bε (Quot.mk _ w) = w.1.monomial o R ε)
    (bζ : Module.Basis
      (Quot fun w w' : {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i} => w.1.IsotopicB w'.1)
      R (SkeinModule (thickenedOrientation o) R ζ))
    (hbζ : ∀ w, bζ (Quot.mk _ w) = w.1.monomial o R ζ)
    (Ch : SkeinModule (thickenedOrientation o) R ε →ₐ[R] SkeinModule (thickenedOrientation o) R ζ)
    (hCh : ∀ C : Set F, Surface.IsSmoothSimpleClosedCurve C →
      Ch (curveClass o R ε C) = aeval (curveClass o R ζ C) (Chebyshev.C R N))
    {σ : Type*} [Fintype σ]
    (P : σ → Subalgebra.center R (SkeinModule (thickenedOrientation o) R ζ))
    (hadd : ∀ (w : ThreadedDiagram F) (a : σ → ℕ), (∀ i, 1 ≤ w.colour i) →
      ∃ w' : ThreadedDiagram F, (∀ i, 1 ≤ w'.colour i) ∧
        w'.monomial o R ζ = w.monomial o R ζ *
          ((∏ v, P v ^ a v : Subalgebra.center R (SkeinModule (thickenedOrientation o) R ζ)) :
            SkeinModule (thickenedOrientation o) R ζ) ∧
        (List.ofFn w'.colour).sum = (List.ofFn w.colour).sum + ∑ v, a v)
    (huniq : ∀ (w w' : ThreadedDiagram F) (a a' : σ → Fin N), (∀ i, 1 ≤ w.colour i) →
      (∀ i, 1 ≤ w'.colour i) →
      (List.ofFn fun i => curveClass o R ζ (range (w.curves i)) ^ (N * w.colour i)).prod *
          ((∏ v, P v ^ (a v : ℕ) :
            Subalgebra.center R (SkeinModule (thickenedOrientation o) R ζ)) :
            SkeinModule (thickenedOrientation o) R ζ) =
        (List.ofFn fun i => curveClass o R ζ (range (w'.curves i)) ^ (N * w'.colour i)).prod *
          ((∏ v, P v ^ (a' v : ℕ) :
            Subalgebra.center R (SkeinModule (thickenedOrientation o) R ζ)) :
            SkeinModule (thickenedOrientation o) R ζ) →
      w.IsotopicB w' ∧ a = a') :
    Function.Injective
      fun x : (σ → Fin N) →₀ SkeinModule (thickenedOrientation o) R ε =>
        x.sum fun a y => Ch y *
          ((∏ v, P v ^ (a v : ℕ) :
            Subalgebra.center R (SkeinModule (thickenedOrientation o) R ζ)) :
            SkeinModule (thickenedOrientation o) R ζ) := by
  classical
  -- a representative of every isotopy class of diagrams, and the total integer of a class
  have hrep : ∀ q : Quot fun w w' : {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i} =>
      w.1.IsotopicB w'.1, ∃ w, Quot.mk _ w = q := Quot.exists_rep
  choose rep hrep using hrep
  let deg : (Quot fun w w' : {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i} =>
      w.1.IsotopicB w'.1) → ℕ := fun q => (List.ofFn (rep q).1.colour).sum
  have hdeg : ∀ w, deg (Quot.mk _ w) = (List.ofFn w.1.colour).sum := fun w =>
    (quot_mk_subtype_eq_iff.1 (hrep (Quot.mk _ w))).sum_colour_eq
  -- the diagram whose monomial is the leading term of `Ch (bε q) * ∏ v, P v ^ a v`
  have htop : ∀ (q : Quot fun w w' : {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i} =>
      w.1.IsotopicB w'.1) (a : σ → Fin N),
      ∃ w' : {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i},
        w'.1.monomial o R ζ =
          (List.ofFn fun i => curveClass o R ζ (range ((rep q).1.curves i)) ^
            (N * (rep q).1.colour i)).prod *
          ((∏ v, P v ^ (a v : ℕ) :
            Subalgebra.center R (SkeinModule (thickenedOrientation o) R ζ)) :
            SkeinModule (thickenedOrientation o) R ζ) ∧
        (List.ofFn w'.1.colour).sum =
          N * (List.ofFn (rep q).1.colour).sum + ∑ v, (a v : ℕ) := by
    intro q a
    obtain ⟨w', hw', hm, hs⟩ := hadd
      { (rep q).1 with colour := fun i => N * (rep q).1.colour i } (fun v => (a v : ℕ))
      fun i => Nat.one_le_iff_ne_zero.2
        (Nat.mul_ne_zero hN (Nat.one_le_iff_ne_zero.1 ((rep q).2 i)))
    refine ⟨⟨w', hw'⟩, hm, ?_⟩
    rw [hs, List.sum_ofFn, List.sum_ofFn, Finset.mul_sum]
  choose top htopm htops using htop
  have hφ : Function.Injective fun p : (Quot fun w w' :
      {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i} => w.1.IsotopicB w'.1) × (σ → Fin N) =>
      (Quot.mk _ (top p.1 p.2) : Quot fun w w' :
        {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i} => w.1.IsotopicB w'.1) := by
    rintro ⟨q, a⟩ ⟨q', a'⟩ h
    have hm := (quot_mk_subtype_eq_iff.1 h).monomial_eq o R ζ
    rw [htopm, htopm] at hm
    obtain ⟨h1, h2⟩ := huniq (rep q).1 (rep q').1 a a' (rep q).2 (rep q').2 hm
    have hq : q = q' := by
      rw [← hrep q, ← hrep q']
      exact Quot.sound h1
    rw [hq, h2]
  refine Module.Basis.injective_sum_mul_of_linearIndependent bε Ch.toLinearMap
    (fun a : σ → Fin N => ((∏ v, P v ^ (a v : ℕ) :
      Subalgebra.center R (SkeinModule (thickenedOrientation o) R ζ)) :
      SkeinModule (thickenedOrientation o) R ζ))
    (Module.Basis.linearIndependent_of_sub_mem_span_lt bζ deg hφ ?_)
  rintro ⟨q, a⟩
  -- the image of the monomial of a diagram
  have h1 : bε q = (rep q).1.monomial o R ε := by rw [← hbε, hrep]
  have h2 : Ch ((rep q).1.monomial o R ε) =
      (List.ofFn fun i => aeval (curveClass o R ζ (range ((rep q).1.curves i)))
        (Chebyshev.C R N) ^ (rep q).1.colour i).prod := by
    unfold monomial
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    change Ch (curveClass o R ε (range ((rep q).1.curves i)) ^ (rep q).1.colour i) = _
    rw [map_pow, hCh _ ((rep q).1.isSmoothSimpleClosedCurve_range i)]
  have h3 := Polynomial.prod_ofFn_aeval_pow_sub_mem_span (Chebyshev.monic_C_natCast R hN)
    (fun i => curveClass o R ζ (range ((rep q).1.curves i))) (rep q).1.colour
  rw [Chebyshev.natDegree_C_natCast R N] at h3
  change Ch (bε q) * _ - bζ (Quot.mk _ (top q a)) ∈ _
  rw [h1, h2, hbζ, htopm, ← sub_mul]
  refine Submodule.mul_mem_of_mem_span_of_forall_mul_mem ?_ h3
    (Submodule.subset_span (Set.mem_singleton _))
  rintro _ ⟨j, -, hlt, rfl⟩ _ rfl
  -- a lower monomial times the monomial in the `P v` is the monomial of a diagram
  obtain ⟨w₁, hw₁, hm₁, hs₁⟩ := exists_monomial_eq_of_le o R ζ (rep q).1 j
  obtain ⟨w₂, hw₂, hm₂, hs₂⟩ := hadd w₁ (fun v => (a v : ℕ)) hw₁
  refine Submodule.subset_span ⟨Quot.mk _ ⟨w₂, hw₂⟩, ?_, ?_⟩
  · change deg (Quot.mk _ ⟨w₂, hw₂⟩) < deg (Quot.mk _ (top q a))
    rw [hdeg, hdeg, hs₂, hs₁, htops, List.sum_ofFn, List.sum_ofFn]
    exact Nat.add_lt_add_right hlt _
  · rw [hbζ, hm₂, hm₁]

end Skein.ThreadedDiagram
