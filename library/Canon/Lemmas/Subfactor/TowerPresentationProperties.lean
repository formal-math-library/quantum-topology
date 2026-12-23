/-
Properties of the planar algebra structure on the relative commutants of a Jones tower.
-/
import Canon.Lemmas.Subfactor.TowerPresentationUnique
import Canon.Lemmas.PlanarAlgebra.PresentationBasics
import Canon.Lemmas.PlanarAlgebra.ThroughString

/-!
# Properties of the planar algebra structure on the relative commutants of a Jones tower

Let `T`, `e`, `tr` have the algebraic properties of a Jones tower and let `Φ` be a presentation
of the relative commutants `(T 0)' ∩ T k` on themselves that sends the box of `x` to `x`, the
tangle `E i` to `δ • e i`, and the two closures of a box to `δ` times the conditional
expectations onto `(T 1)' ∩ T k` and onto `T k` that preserve the trace.  If the centres of
`T 0` and `T 1` consist of the scalars and `δ ≠ 0`, then `Φ` is a spherical planar algebra whose
partition function on the closure of a tangle with `k` strings is `δ ^ k` times the trace of its
image; if moreover `δ > 0`, the presentation sends the adjoint of a tangle to the adjoint and the
relative commutants are finite-dimensional, it is a C*-planar algebra.  Nothing is assumed about
the way `Φ` is built: these are consequences of the four values.

## Main results

* `Subfactor.IsAlgebraicJonesTower.presentation_isPlanar`: closed networks and tangles on one
  straight string go to scalars, the second because the image of a tangle on the right of a
  straight first string commutes with `T 1`.
* `Subfactor.IsAlgebraicJonesTower.presentation_isSpherical`: the two closures of a tangle on
  one string have the same value; for shaded tangles this is the equality of the two traces on
  `(T 1)' ∩ T 2`, which the value of the left closure carries.
* `Subfactor.IsAlgebraicJonesTower.presentation_partitionFunction_closure`: the partition
  function on the closure of a box with `k` strings is `δ ^ k` times the trace.
* `Subfactor.IsAlgebraicJonesTower.presentation_isCStar`: non-degeneracy and positivity are the
  faithfulness and the positivity of the trace.
-/

open PlanarAlgebraB

universe v

namespace Subfactor

namespace IsAlgebraicJonesTower

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### Conditional expectations and scalars -/

/-- A conditional expectation that preserves the trace preserves the trace of each element. -/
theorem tr_traceExpectation {S R : StarSubalgebra ℂ B} {E : B → B}
    (hE : IsTraceExpectation tr S R E) {x : B} (hx : x ∈ R) : tr (E x) = tr x := by
  have h1 := (hE.2 x hx).2 1 (one_mem _)
  rwa [one_mul, one_mul] at h1

/-- The conditional expectation of `(T 0)' ∩ T k` onto `(T 1)' ∩ T k` that preserves the trace
fixes the unit. -/
theorem leftExpectation_one (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {E' : B → B}
    (hE' : IsTraceExpectation tr (relativeCommutant (T 1) (T k))
      (relativeCommutant (T 0) (T k)) E') : E' 1 = 1 := by
  obtain ⟨hmem, htr⟩ := hE'.2 1 (one_mem _)
  have hd : E' 1 - 1 ∈ relativeCommutant (T 1) (T k) := sub_mem hmem (one_mem _)
  have hdT : E' 1 - 1 ∈ T k := (inf_le_right : relativeCommutant (T 1) (T k) ≤ T k) hd
  have h1 := htr _ (star_mem hd)
  have h2 : tr (star (E' 1 - 1) * (E' 1 - 1)) = 0 := by
    rw [mul_sub, map_sub, h1, sub_self]
  exact sub_eq_zero.mp (h.eq_zero_of_tr_star_mul_self hdT h2)

/-- When the centre of `T j` consists of the scalars, every element of it is its trace times the
unit. -/
theorem eq_tr_smul_one_of_mem_relativeCommutant (h : IsAlgebraicJonesTower T e tr) {j : ℕ}
    (hc : ∀ x ∈ relativeCommutant (T j) (T j), ∃ c : ℂ, x = c • (1 : B)) {x : B}
    (hx : x ∈ relativeCommutant (T j) (T j)) : x = tr x • (1 : B) := by
  obtain ⟨c, rfl⟩ := hc x hx
  rw [map_smul, h.tr_one, smul_eq_mul, mul_one]

/-- The relative commutants of a Jones tower are non-trivial rings. -/
theorem nontrivial_relativeCommutant (h : IsAlgebraicJonesTower T e tr) (j k : ℕ) :
    Nontrivial (relativeCommutant (T j) (T k)) :=
  ⟨⟨0, 1, fun h0 => h.one_ne_zero (congrArg Subtype.val h0).symm⟩⟩

variable {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}

/-! ### Values on tangles -/

section Values

variable (Ψ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
    (fun k => relativeCommutant (T 0) (T k)) incl)

/-- If the boxes with their first string closed around the left behind a new first string go to
`δ • E'`, so does every tangle. -/
theorem toFun_capLeft
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    {δ : ℂ} {E' : ℕ → B → B}
    (hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        δ • E' (k + 1) x)
    {k : ℕ} (S : TangleB (fun k => relativeCommutant (T 0) (T k)) false (k + 1) (k + 1)) :
    (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S.capLeft) : B) =
      δ • E' (k + 1) (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S)) := by
  rw [Ψ.toFun_capLeft_congr (hbox (k + 1) (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S))).symm,
    hcap]

/-- The image of a tangle on the right of a straight first string commutes with `T 1`: closing
the first string of such a tangle around the left only adds a loop, so its image is fixed by the
conditional expectation onto `(T 1)' ∩ T (k + 1)`. -/
theorem toFun_addStrandLeft_mem (h : IsAlgebraicJonesTower T e tr)
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    {δ : ℂ} (hδ : δ ≠ 0) {E' : ℕ → B → B}
    (hE' : ∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
      (relativeCommutant (T 0) (T k)) (E' k))
    (hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        δ • E' (k + 1) x)
    {k : ℕ} (V : TangleB (fun k => relativeCommutant (T 0) (T k)) true k k) :
    (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ V.addStrandLeft) : B) ∈
      relativeCommutant (T 1) (T (k + 1)) := by
  set W : TangleB (fun k => relativeCommutant (T 0) (T k)) false (k + 1) (k + 1) :=
    V.addStrandLeft with hW
  have h1 : W.capLeft = (1 : TangleB (fun k => relativeCommutant (T 0) (T k)) false
      (k + 1) (k + 1)).capLeft * W := TangleB.capLeft_addStrandLeft V
  have h2 := toFun_capLeft Ψ hbox hcap W
  have h3 := toFun_capLeft Ψ hbox hcap
    (1 : TangleB (fun k => relativeCommutant (T 0) (T k)) false (k + 1) (k + 1))
  rw [Ψ.toFun_of_one] at h3
  have h4 : (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ W.capLeft) : B) =
      δ • (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ W) : B) := by
    rw [h1, Ψ.toFun_of_mul]
    show (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (1 : TangleB (fun k =>
      relativeCommutant (T 0) (T k)) false (k + 1) (k + 1)).capLeft) : B) * _ = _
    rw [h3]
    show δ • E' (k + 1) 1 * _ = _
    rw [h.leftExpectation_one (hE' (k + 1)), smul_mul_assoc, one_mul]
  rw [h2] at h4
  have h5 := smul_right_injective B hδ h4
  rw [← h5]
  exact ((hE' (k + 1)).2 _ (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ W)).2).1

/-- The image of a combination of networks on the right of a straight string commutes with
`T 1`. -/
theorem toFun_mapDomain_addStrandLeft_mem (h : IsAlgebraicJonesTower T e tr)
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    {δ : ℂ} (hδ : δ ≠ 0) {E' : ℕ → B → B}
    (hE' : ∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
      (relativeCommutant (T 0) (T k)) (E' k))
    (hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        δ • E' (k + 1) x)
    (x : MonoidAlgebra ℂ (TangleB (fun k => relativeCommutant (T 0) (T k)) true 0 0)) :
    (Ψ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) : B) ∈
      relativeCommutant (T 1) (T 1) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    rw [MonoidAlgebra.mapDomain_zero, map_zero]
    exact zero_mem _
  | add f g hf hg =>
    rw [MonoidAlgebra.mapDomain_add, map_add]
    exact add_mem hf hg
  | single V c =>
    have e : MonoidAlgebra.single (V.addStrandLeft : TangleB (fun k =>
        relativeCommutant (T 0) (T k)) false 1 1) c = c • MonoidAlgebra.of ℂ _ V.addStrandLeft := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [MonoidAlgebra.mapDomain_single, e, map_smul]
    exact (relativeCommutant (T 1) (T 1)).smul_mem
      (toFun_addStrandLeft_mem Ψ h hbox hδ hE' hcap V) c

/-- The image of the closure of a tangle with `k` strings is the `k`-th power of `δ` times the
trace of the image of the tangle. -/
theorem toFun_closure (h : IsAlgebraicJonesTower T e tr)
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    {δ : ℂ} {E : ℕ → B → B} (hE : ∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (E k))
    (hclose : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) = δ • E k x)
    (hc0 : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B))
    (k : ℕ) (U : TangleB (fun k => relativeCommutant (T 0) (T k)) false k k) :
    (Ψ.toFun 0 (MonoidAlgebra.of ℂ _ (TangleB.closure k U)) : B) =
      (δ ^ k * tr (Ψ.toFun k (MonoidAlgebra.of ℂ _ U) : B)) • (1 : B) := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact h.eq_tr_smul_one_of_mem_relativeCommutant hc0 (Ψ.toFun 0 (MonoidAlgebra.of ℂ _ U)).2
  | succ k ih =>
    have e : TangleB.closure (k + 1) U = TangleB.closure k U.closeRight := rfl
    rw [e, ih U.closeRight, toFun_closeRight Ψ hbox hclose, map_smul, smul_eq_mul,
      tr_traceExpectation (hE k)
        ((inf_le_right : relativeCommutant (T 0) (T (k + 1)) ≤ T (k + 1))
          (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ U)).2), pow_succ, mul_assoc]

/-- The Markov constant is forced by the values on `E 1` and on the closing of the last string:
`δ * (δ * tr (e 1)) = 1`. -/
theorem mul_mul_tr_e_one (h : IsAlgebraicJonesTower T e tr)
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    {δ : ℂ} {E : ℕ → B → B} (hE : ∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (E k))
    (hjones : ∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
      (Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = δ • e i)
    (hclose : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) = δ • E k x) :
    δ * (δ * tr (e 1)) = 1 := by
  have h1 := toFun_closeRight Ψ hbox hclose
    (TangleB.jonesE 2 1 : TangleB (fun k => relativeCommutant (T 0) (T k)) false 2 2)
  rw [TangleB.closeRight_jonesE (j := 0), Ψ.toFun_of_one, hjones 2 1 le_rfl le_rfl] at h1
  have h2 := congrArg tr h1
  rw [map_smul, tr_traceExpectation (hE 1) ((T 2).smul_mem (h.e_mem 0) δ), map_smul,
    smul_eq_mul, smul_eq_mul] at h2
  rw [← h2]
  exact h.tr_one

/-- The trace on `(T 1)' ∩ T 2` is determined by the values against `e 1`: this is how the value
of the left closure of boxes, for the conditional expectation that preserves the trace, carries
the equality of the two traces on `(T 1)' ∩ T 2`. -/
theorem tr_eq_mul_mul_tr_mul_e_one
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    {δ : ℂ} {E' : ℕ → B → B}
    (hE' : ∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
      (relativeCommutant (T 0) (T k)) (E' k))
    (hjones : ∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
      (Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = δ • e i)
    (hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        δ • E' (k + 1) x)
    {y : B} (hy : y ∈ relativeCommutant (T 1) (T 2)) : tr y = δ * (δ * tr (y * e 1)) := by
  have h1 := toFun_capLeft Ψ hbox hcap
    (TangleB.jonesE 2 1 : TangleB (fun k => relativeCommutant (T 0) (T k)) false 2 2)
  rw [TangleB.capLeft_jonesE (k := 0), Ψ.toFun_of_one, hjones 2 1 le_rfl le_rfl] at h1
  have hmem : δ • e 1 ∈ relativeCommutant (T 0) (T 2) := by
    rw [← hjones 2 1 le_rfl le_rfl]
    exact (Ψ.toFun 2 _).2
  have h2 := ((hE' 2).2 (δ • e 1) hmem).2 y hy
  have h3 : (1 : B) = δ • E' 2 (δ • e 1) := h1
  calc tr y = tr (y * (δ • E' 2 (δ • e 1))) := by rw [← h3, mul_one]
    _ = δ * tr (y * E' 2 (δ • e 1)) := by rw [mul_smul_comm, map_smul, smul_eq_mul]
    _ = δ * (δ * tr (y * e 1)) := by rw [h2, mul_smul_comm, map_smul, smul_eq_mul]

/-- The partition function on networks with unshaded outer region is the trace of the
image. -/
theorem partitionFunction_false_eq_tr (h : IsAlgebraicJonesTower T e tr)
    (hc0 : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B))
    (x : MonoidAlgebra ℂ (TangleB (fun k => relativeCommutant (T 0) (T k)) false 0 0)) :
    Ψ.partitionFunction false x = tr (Ψ.toFun 0 x : B) := by
  have nt0 := h.nontrivial_relativeCommutant 0 0
  refine Ψ.partitionFunction_false_eq (algebraMap ℂ _).injective _ _ (Subtype.ext ?_)
  rw [Algebra.algebraMap_eq_smul_one]
  exact h.eq_tr_smul_one_of_mem_relativeCommutant hc0 (Ψ.toFun 0 x).2

/-- The partition function on networks with shaded outer region is the trace of the image of
the network on the right of a straight string. -/
theorem partitionFunction_true_eq_tr (h : IsAlgebraicJonesTower T e tr)
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    {δ : ℂ} (hδ : δ ≠ 0) {E' : ℕ → B → B}
    (hE' : ∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
      (relativeCommutant (T 0) (T k)) (E' k))
    (hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        δ • E' (k + 1) x)
    (hc1 : ∀ x ∈ relativeCommutant (T 1) (T 1), ∃ c : ℂ, x = c • (1 : B))
    (x : MonoidAlgebra ℂ (TangleB (fun k => relativeCommutant (T 0) (T k)) true 0 0)) :
    Ψ.partitionFunction true x =
      tr (Ψ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) : B) := by
  have nt1 := h.nontrivial_relativeCommutant 0 1
  refine Ψ.partitionFunction_true_eq (algebraMap ℂ _).injective _ _ (Subtype.ext ?_)
  rw [Algebra.algebraMap_eq_smul_one]
  exact h.eq_tr_smul_one_of_mem_relativeCommutant hc1
    (toFun_mapDomain_addStrandLeft_mem Ψ h hbox hδ hE' hcap x)

/-- The partition function of the closure of a tangle with `k` strings is the `k`-th power of
`δ` times the trace of its image. -/
theorem partitionFunction_closure (h : IsAlgebraicJonesTower T e tr)
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    {δ : ℂ} {E : ℕ → B → B} (hE : ∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (E k))
    (hclose : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) = δ • E k x)
    (hc0 : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B))
    (k : ℕ) (U : TangleB (fun k => relativeCommutant (T 0) (T k)) false k k) :
    Ψ.partitionFunction false (MonoidAlgebra.of ℂ _ (TangleB.closure k U)) =
      δ ^ k * tr (Ψ.toFun k (MonoidAlgebra.of ℂ _ U) : B) := by
  rw [partitionFunction_false_eq_tr Ψ h hc0, toFun_closure Ψ h hbox hE hclose hc0, map_smul,
    h.tr_one, smul_eq_mul, mul_one]

end Values

/-! ### The laws of a planar algebra -/

/-- **Formula (iv) of Jones's theorem.** The partition function on the closure of a box with
`k` strings is `δ ^ k` times the trace. -/
theorem presentation_partitionFunction_closure (h : IsAlgebraicJonesTower T e tr) {δ : ℂ}
    {E : ℕ → B → B} (hE : ∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (E k))
    (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl)
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    (hclose : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) = δ • E k x)
    (hc0 : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B))
    (k : ℕ) (x : relativeCommutant (T 0) (T k)) :
    Φ.partitionFunction false (MonoidAlgebra.of ℂ _ (TangleB.closure k (TangleB.box x))) =
      δ ^ k * tr x := by
  rw [partitionFunction_closure Φ h hbox hE hclose hc0, hbox]

/-- **The presentation of a subfactor is a planar algebra.** A presentation of the relative
commutants `(T 0)' ∩ T k` on themselves that sends boxes to their labels, boxes with the first
string closed around the left to `δ • E'` and boxes with the last string closed around the right
to `δ • E`, with `δ ≠ 0`, is a planar algebra as soon as the centres of `T 0` and `T 1` consist
of the scalars. -/
theorem presentation_isPlanar (h : IsAlgebraicJonesTower T e tr) {δ : ℂ} (hδ : δ ≠ 0)
    {E' E : ℕ → B → B}
    (hE' : ∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
      (relativeCommutant (T 0) (T k)) (E' k))
    (hE : ∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (E k))
    (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl)
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    (hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        δ • E' (k + 1) x)
    (hclose : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) = δ • E k x)
    (hc0 : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B))
    (hc1 : ∀ x ∈ relativeCommutant (T 1) (T 1), ∃ c : ℂ, x = c • (1 : B)) : Φ.IsPlanar := by
  have := h.nontrivial_relativeCommutant 0 0
  have := h.nontrivial_relativeCommutant 0 1
  have hsmul : ∀ c : ℂ, c • (1 : B) = 0 → c = 0 := fun c hc =>
    (smul_eq_zero.mp hc).resolve_right h.one_ne_zero
  refine ⟨?_, ?_, fun h0 => ?_, fun h0 => ?_⟩
  · refine finrank_eq_one (1 : relativeCommutant (T 0) (T 0)) _root_.one_ne_zero fun w => ?_
    obtain ⟨c, hc⟩ := hc0 w w.2
    exact ⟨c, Subtype.ext hc.symm⟩
  · refine Φ.finrank_straight_one_one (fun U => ?_) (fun V => ?_)
    · obtain ⟨c, hc⟩ := hc0 _ (Φ.toFun 0 (MonoidAlgebra.of ℂ _ U)).2
      refine Algebra.mem_bot.mpr ⟨c, Subtype.ext ?_⟩
      rw [hc, Algebra.algebraMap_eq_smul_one]
      rfl
    · obtain ⟨c, hc⟩ := hc1 _ (toFun_addStrandLeft_mem Φ h hbox hδ hE' hcap V)
      refine Algebra.mem_bot.mpr ⟨c, Subtype.ext ?_⟩
      rw [hc, Algebra.algebraMap_eq_smul_one]
      rfl
  · have h1 := toFun_closure Φ h hbox hE hclose hc0 1 1
    have e : TangleB.closure 1 (1 : TangleB (fun k => relativeCommutant (T 0) (T k)) false 1 1) =
        TangleB.closeRight 1 := rfl
    rw [e, h0, Φ.toFun_of_one] at h1
    have h2 : (δ ^ 1 * tr (1 : B)) • (1 : B) = 0 := h1.symm
    rw [h.tr_one, pow_one, mul_one] at h2
    exact hδ (hsmul δ h2)
  · have e : (TangleB.addStrandLeft (TangleB.closeRight
        (1 : TangleB (fun k => relativeCommutant (T 0) (T k)) true 1 1)) :
        TangleB (fun k => relativeCommutant (T 0) (T k)) false 1 1) =
        TangleB.capLeft 1 := rfl
    have h1 := toFun_capLeft Φ hbox hcap
      (1 : TangleB (fun k => relativeCommutant (T 0) (T k)) false 1 1)
    rw [Φ.toFun_of_one, ← e, h0] at h1
    have h2 : δ • E' 1 (1 : B) = 0 := h1.symm
    rw [h.leftExpectation_one (hE' 1)] at h2
    exact hδ (hsmul δ h2)

/-- **The presentation of a subfactor is spherical.** A presentation of the relative commutants
of a Jones tower on themselves with the values of Jones's theorem on boxes, on `E 1` and on the
two closures of boxes is spherical when the centres of `T 0` and `T 1` consist of the scalars:
on an unshaded tangle on one string both closures are `δ` times the trace, and on a shaded one
the value of the left closure of boxes gives the equality of the two traces on
`(T 1)' ∩ T 2`. -/
theorem presentation_isSpherical (h : IsAlgebraicJonesTower T e tr) {δ : ℂ} (hδ : δ ≠ 0)
    {E' E : ℕ → B → B}
    (hE' : ∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
      (relativeCommutant (T 0) (T k)) (E' k))
    (hE : ∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (E k))
    (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl)
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    (hjones : ∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
      (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = δ • e i)
    (hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        δ • E' (k + 1) x)
    (hclose : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) = δ • E k x)
    (hc0 : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B))
    (hc1 : ∀ x ∈ relativeCommutant (T 1) (T 1), ∃ c : ℂ, x = c • (1 : B)) :
    Φ.IsSpherical := by
  have nt0 := h.nontrivial_relativeCommutant 0 0
  have nt1 := h.nontrivial_relativeCommutant 0 1
  have hinj0 : Function.Injective (algebraMap ℂ (relativeCommutant (T 0) (T 0))) :=
    (algebraMap ℂ _).injective
  have hinj1 : Function.Injective (algebraMap ℂ (relativeCommutant (T 0) (T 1))) :=
    (algebraMap ℂ _).injective
  have halg : ∀ {k : ℕ} (p : relativeCommutant (T 0) (T k)) (c : ℂ), (p : B) = c • (1 : B) →
      p = algebraMap ℂ _ c := by
    intro k p c hp
    refine Subtype.ext ?_
    rw [hp, Algebra.algebraMap_eq_smul_one]
    rfl
  intro s U
  cases s
  · set y := Φ.toFun 1 (MonoidAlgebra.of ℂ _ U) with hy
    have hL : Φ.partitionFunction false (MonoidAlgebra.of ℂ _ U.closeRight) = δ * tr (y : B) := by
      refine Φ.partitionFunction_false_eq hinj0 _ _ (halg _ _ ?_)
      have h1 := toFun_closure Φ h hbox hE hclose hc0 1 U
      rw [pow_one] at h1
      exact h1
    have hR : Φ.partitionFunction true (MonoidAlgebra.of ℂ _ U.closeLeft) = δ * tr (y : B) := by
      refine Φ.partitionFunction_true_eq hinj1 _ _ ?_
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, ← MonoidAlgebra.of_apply,
        ← TangleB.capLeft_eq_addStrandLeft_closeLeft]
      refine halg _ _ ?_
      rw [toFun_capLeft Φ hbox hcap U,
        h.eq_tr_smul_one_of_mem_relativeCommutant hc1 ((hE' 1).2 y y.2).1,
        tr_traceExpectation (hE' 1) y.2, smul_smul]
    exact hL.trans hR.symm
  · set Y := Φ.toFun 2 (MonoidAlgebra.of ℂ _ U.addStrandLeft) with hY
    have hYm : (Y : B) ∈ relativeCommutant (T 1) (T 2) :=
      toFun_addStrandLeft_mem Φ h hbox hδ hE' hcap U
    have hYT : (Y : B) ∈ T 2 := (inf_le_right : relativeCommutant (T 1) (T 2) ≤ T 2) hYm
    have hL : Φ.partitionFunction true (MonoidAlgebra.of ℂ _ U.closeRight) = δ * tr (Y : B) := by
      refine Φ.partitionFunction_true_eq hinj1 _ _ ?_
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, ← MonoidAlgebra.of_apply]
      refine halg _ _ ?_
      rw [h.eq_tr_smul_one_of_mem_relativeCommutant hc1
        (toFun_addStrandLeft_mem Φ h hbox hδ hE' hcap U.closeRight)]
      congr 1
      rw [TangleB.addStrandLeft_closeRight U, toFun_closeRight Φ hbox hclose, map_smul, smul_eq_mul,
        tr_traceExpectation (hE 1) hYT]
    have hR : Φ.partitionFunction false (MonoidAlgebra.of ℂ _ U.closeLeft) = δ * tr (Y : B) := by
      obtain ⟨A, hA1, hA⟩ :=
        AnnularTangle.exists_act_cup_cap (L := fun k => relativeCommutant (T 0) (T k))
      have h0 : Φ.toFun 0 (MonoidAlgebra.of ℂ _ U.closeLeft) =
          tr (Φ.toFun 0 (MonoidAlgebra.of ℂ _ U.closeLeft) : B) • 1 :=
        Subtype.ext (h.eq_tr_smul_one_of_mem_relativeCommutant hc0
          (Φ.toFun 0 (MonoidAlgebra.of ℂ _ U.closeLeft)).2)
      have h1 := Φ.toFun_act_of_toFun_eq_smul_one A _ _ h0
      rw [hA U, hA1, Φ.toFun_of_mul, Φ.toFun_of_mul] at h1
      have h2 : (δ • e 1) * ((Y : B) * (δ • e 1)) =
          tr (Φ.toFun 0 (MonoidAlgebra.of ℂ _ U.closeLeft) : B) • (δ • e 1) := by
        rw [← hjones 2 1 le_rfl le_rfl]
        exact congrArg Subtype.val h1
      have h3 := congrArg tr h2
      have he : e 1 ∈ T 2 := h.e_mem 0
      rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, map_smul, map_smul, map_smul, map_smul,
        h.tr_mul_comm 2 _ he _ (mul_mem hYT he), mul_assoc, h.e_mul_self 0, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul] at h3
      have hτ := mul_mul_tr_e_one Φ h hbox hE hjones hclose
      have hext := tr_eq_mul_mul_tr_mul_e_one Φ hbox hE' hjones hcap hYm
      refine Φ.partitionFunction_false_eq hinj0 _ _ (halg _ _ ?_)
      rw [h0]
      show tr (Φ.toFun 0 (MonoidAlgebra.of ℂ _ U.closeLeft) : B) • (1 : B) = _
      congr 1
      calc tr (Φ.toFun 0 (MonoidAlgebra.of ℂ _ U.closeLeft) : B)
          = tr (Φ.toFun 0 (MonoidAlgebra.of ℂ _ U.closeLeft) : B) * (δ * (δ * tr (e 1))) := by
            rw [hτ, mul_one]
        _ = δ * (tr (Φ.toFun 0 (MonoidAlgebra.of ℂ _ U.closeLeft) : B) * (δ * tr (e 1))) := by
            ring
        _ = δ * (δ * (δ * tr ((Y : B) * e 1))) := by rw [← h3]
        _ = δ * tr (Y : B) := by rw [← hext]
    exact hL.trans hR.symm

/-- **The presentation of a subfactor is non-degenerate.** An element whose closures against all
boxes vanish has trace zero against its own adjoint, and the trace is faithful. -/
theorem presentation_isNondegenerate (h : IsAlgebraicJonesTower T e tr) {δ : ℂ} (hδ : δ ≠ 0)
    {E : ℕ → B → B} (hE : ∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (E k))
    (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl)
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    (hclose : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) = δ • E k x)
    (hc0 : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B)) :
    Φ.IsNondegenerate := by
  intro k x hx
  set p := Φ.toFun k x with hp
  have hpT : (p : B) ∈ T k := (inf_le_right : relativeCommutant (T 0) (T k) ≤ T k) p.2
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_closure_mul
    (TangleB.box (L := fun k => relativeCommutant (T 0) (T k)) (star p))
  have h2 := Φ.toFun_mapDomain_act_congr A (x := x)
    (y := MonoidAlgebra.of ℂ _ (TangleB.box p)) (by rw [hbox])
  rw [hx A, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, ← MonoidAlgebra.of_apply,
    hA] at h2
  have h3 := congrArg Subtype.val h2
  rw [toFun_closure Φ h hbox hE hclose hc0, Φ.toFun_of_mul, hbox, hbox] at h3
  have h4 : tr (star (star (p : B)) * star (p : B)) = 0 := by
    have h5 : (δ ^ k * tr ((p : B) * star (p : B))) • (1 : B) = 0 := h3.symm
    have h6 := (smul_eq_zero.mp h5).resolve_right h.one_ne_zero
    rw [star_star]
    exact (mul_eq_zero.mp h6).resolve_left (pow_ne_zero k hδ)
  exact Subtype.ext (star_eq_zero.mp (h.eq_zero_of_tr_star_mul_self (star_mem hpT) h4))

/-- **The presentation of a subfactor is a C*-planar algebra.** A presentation of the relative
commutants of a Jones tower on themselves with the values of Jones's theorem on boxes, on `E 1`
and on the two closures of boxes, for `δ > 0`, that takes adjoints of tangles to adjoints, is a
C*-planar algebra when the relative commutants are finite-dimensional and the centres of `T 0`
and `T 1` consist of the scalars: the partition function of the left closure of `y* y` is, by
sphericality, `δ ^ k` times the trace of the image of `y* y`, which is positive. -/
theorem presentation_isCStar (h : IsAlgebraicJonesTower T e tr) {δ : ℝ} (hδ : 0 < δ)
    {E' E : ℕ → B → B}
    (hE' : ∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
      (relativeCommutant (T 0) (T k)) (E' k))
    (hE : ∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (E k))
    (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl)
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    (hjones : ∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
      (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = (δ : ℂ) • e i)
    (hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        (δ : ℂ) • E' (k + 1) x)
    (hclose : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) =
        (δ : ℂ) • E k x)
    (hstar : ∀ (k : ℕ) (S : TangleB (fun k => relativeCommutant (T 0) (T k)) false k k),
      Φ.toFun k (MonoidAlgebra.of ℂ _ S.star) = star (Φ.toFun k (MonoidAlgebra.of ℂ _ S)))
    (hc0 : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B))
    (hc1 : ∀ x ∈ relativeCommutant (T 1) (T 1), ∃ c : ℂ, x = c • (1 : B))
    (hfin : ∀ k, Module.Finite ℂ (relativeCommutant (T 0) (T k))) : Φ.IsCStar := by
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hS := h.presentation_isSpherical hδ' hE' hE Φ hbox hjones hcap hclose hc0 hc1
  have esingle : ∀ {s : Bool} {a : ℕ}
      (V : TangleB (fun k => relativeCommutant (T 0) (T k)) s a a) (d : ℂ),
      MonoidAlgebra.single V d = d • MonoidAlgebra.of ℂ _ V := by
    intro s a V d
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hstar' : ∀ (k : ℕ)
      (y : MonoidAlgebra ℂ (TangleB (fun k => relativeCommutant (T 0) (T k)) false k k)),
      Φ.toFun k (TangleB.starCombination y) = star (Φ.toFun k y) :=
    fun k y => Φ.toFun_starCombination_of_star k (hstar k) y
  refine ⟨h.presentation_isPlanar hδ' hE' hE Φ hbox hcap hclose hc0 hc1, hfin,
    h.presentation_isNondegenerate hδ' hE Φ hbox hclose hc0, hstar', fun k y => ?_⟩
  have hadd : ∀ (s : Bool)
      (x x' : MonoidAlgebra ℂ (TangleB (fun k => relativeCommutant (T 0) (T k)) s 0 0)),
      Φ.partitionFunction s (x + x') = Φ.partitionFunction s x + Φ.partitionFunction s x' := by
    intro s x x'
    cases s
    · rw [partitionFunction_false_eq_tr Φ h hc0, partitionFunction_false_eq_tr Φ h hc0,
        partitionFunction_false_eq_tr Φ h hc0, map_add]
      exact map_add tr _ _
    · rw [partitionFunction_true_eq_tr Φ h hbox hδ' hE' hcap hc1,
        partitionFunction_true_eq_tr Φ h hbox hδ' hE' hcap hc1,
        partitionFunction_true_eq_tr Φ h hbox hδ' hE' hcap hc1, MonoidAlgebra.mapDomain_add,
        map_add]
      exact map_add tr _ _
  have hsmul : ∀ (s : Bool) (c : ℂ)
      (x : MonoidAlgebra ℂ (TangleB (fun k => relativeCommutant (T 0) (T k)) s 0 0)),
      Φ.partitionFunction s (c • x) = c * Φ.partitionFunction s x := by
    intro s c x
    cases s
    · rw [partitionFunction_false_eq_tr Φ h hc0, partitionFunction_false_eq_tr Φ h hc0,
        map_smul]
      exact map_smul tr c _
    · rw [partitionFunction_true_eq_tr Φ h hbox hδ' hE' hcap hc1,
        partitionFunction_true_eq_tr Φ h hbox hδ' hE' hcap hc1, MonoidAlgebra.mapDomain_smul,
        map_smul]
      exact map_smul tr c _
  have key : ∀ z : MonoidAlgebra ℂ (TangleB (fun k => relativeCommutant (T 0) (T k)) false k k),
      Φ.partitionFunction (shade false k) (MonoidAlgebra.mapDomain (TangleB.closureLeft k) z) =
        (δ : ℂ) ^ k * tr (Φ.toFun k z : B) := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero =>
      have h0 := hsmul (shade false k) 0 0
      rw [zero_smul, zero_mul] at h0
      rw [MonoidAlgebra.mapDomain_zero, h0, map_zero]
      show (0 : ℂ) = (δ : ℂ) ^ k * tr (0 : B)
      rw [map_zero, mul_zero]
    | add f g hf hg =>
      rw [MonoidAlgebra.mapDomain_add, hadd, hf, hg, map_add, ← mul_add]
      exact congrArg _ (map_add tr _ _).symm
    | single U c =>
      rw [MonoidAlgebra.mapDomain_single, esingle, hsmul,
        ← hS.partitionFunction_closure_eq_closureLeft k false U,
        partitionFunction_closure Φ h hbox hE hclose hc0, esingle, map_smul]
      show c * ((δ : ℂ) ^ k * tr (Φ.toFun k (MonoidAlgebra.of ℂ _ U) : B)) =
        (δ : ℂ) ^ k * tr (c • (Φ.toFun k (MonoidAlgebra.of ℂ _ U) : B))
      rw [map_smul, smul_eq_mul]
      ring
  set p := Φ.toFun k y with hp
  have hpT : (p : B) ∈ T k := (inf_le_right : relativeCommutant (T 0) (T k) ≤ T k) p.2
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ tr (star (p : B) * p) = r := by
    by_cases hp0 : (p : B) = 0
    · exact ⟨0, le_rfl, by rw [hp0, mul_zero, map_zero, Complex.ofReal_zero]⟩
    · obtain ⟨r, hr, hr'⟩ := h.tr_star_mul_self_pos k p hpT hp0
      exact ⟨r, hr.le, hr'⟩
  refine ⟨δ ^ k * r, mul_nonneg (pow_nonneg hδ.le k) hr0, ?_⟩
  rw [key, map_mul, hstar']
  show (δ : ℂ) ^ k * tr (star (p : B) * p) = ((δ ^ k * r : ℝ) : ℂ)
  rw [hr, Complex.ofReal_mul, Complex.ofReal_pow]

end IsAlgebraicJonesTower

end Subfactor
