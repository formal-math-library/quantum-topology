/-
The product of states of a marked surface is commutative and associative, with unit the state of
the empty diagram.
-/
import Canon.Lemmas.MarkedSurface.StateSum.Basic
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams

/-!
# The ring laws of the product of states

Let `N` be a state sum on the marked surface `(S, M)` and let `mul` be a bilinear product on the
module of states for which `N (K ∪ L) = mul (N K) (N L)` whenever the curve diagrams `K` and `L`
are transverse and their union is a curve diagram.  If every diagram can be moved by an ambient
isotopy into transverse position to a given one, then `mul` is commutative and associative and
`N ∅` is a unit for it: the laws hold on the states of irreducible diagrams, which span the
module, because the union of sets is commutative and associative with unit `∅`.

The three facts about transverse diagrams that are used (general position, the symmetry of
transversality, the regrouping of three diagrams in transverse position) are hypotheses here.

## Main results

* `MarkedSurface.AmbientIsotopic.isCurveDiagram`, `MarkedSurface.AmbientIsotopic.isIrreducible`:
  a subset ambient isotopic to a curve diagram, or to an irreducible one, is one.
* `MarkedSurface.StateModule.induction_on`: the states of the irreducible diagrams span the
  module of states.
* `MarkedSurface.IsStateSum.mul_comm_of`, `MarkedSurface.IsStateSum.mul_assoc_of`,
  `MarkedSurface.IsStateSum.one_mul_of`: the three laws.
* `MarkedSurface.IsStateSum.exists_mul_comm_assoc_of`: the product with its laws.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- The homeomorphism at the end of an isotopy that fixes the marked points maps the set of
marked points onto itself. -/
theorem image_marked_eq_of_fixed (g : S ≃ₜ S) (hg : ∀ x ∈ M, g x = x) : g '' M = M := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [hg y hy]
  · intro hx
    exact ⟨x, hx, hg x hx⟩

/-- A subset that is ambient isotopic to a curve diagram is a curve diagram. -/
theorem AmbientIsotopic.isCurveDiagram {K K' : Set S} (h : AmbientIsotopic M K K')
    (hK : IsCurveDiagram M K) : IsCurveDiagram M K' := by
  obtain ⟨g, -, -, hM, rfl⟩ := h
  have h1 := hK.image (g 1)
  rwa [image_marked_eq_of_fixed (g 1) (hM 1)] at h1

/-- A subset that is ambient isotopic to an irreducible diagram is an irreducible diagram. -/
theorem AmbientIsotopic.isIrreducible {K K' : Set S} (h : AmbientIsotopic M K K')
    (hK : IsIrreducible M K) : IsIrreducible M K' := by
  obtain ⟨g, -, -, hM, rfl⟩ := h
  have h1 := hK.image (g 1)
  rwa [image_marked_eq_of_fixed (g 1) (hM 1)] at h1

/-- The empty set is transverse to every subset. -/
theorem transverse_empty_left (M K : Set S) : Transverse M ∅ K := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> simp at hp

/-- The states of the irreducible diagrams span the module of states: a property of states
that holds for `0`, is preserved by sums and by integer multiples, and holds for the state of
every irreducible diagram, holds for all states. -/
theorem StateModule.induction_on {P : StateModule M → Prop} (x : StateModule M) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ (n : ℤ) x, P x → P (n • x))
    (of : ∀ (K : Set S) (h : IsIrreducible M K), P (StateModule.of M h)) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | single c n =>
    obtain ⟨K, h, rfl⟩ := IrrClass.exists_eq_mk c
    have e : (Finsupp.single (IrrClass.mk M h) n : StateModule M) = n • StateModule.of M h := by
      rw [StateModule.of, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e]
    exact smul n _ (of K h)

variable {N : Set S → StateModule M}

/-- A product of states that is multiplicative on transverse unions is commutative, if every
diagram can be moved into transverse position to a given one and transversality is symmetric. -/
theorem IsStateSum.mul_comm_of (hN : IsStateSum M N)
    (general : ∀ K L, IsCurveDiagram M K → IsCurveDiagram M L →
      ∃ L', AmbientIsotopic M L L' ∧ Transverse M K L' ∧ IsCurveDiagram M (K ∪ L'))
    (symm : ∀ K L, Transverse M K L → Transverse M L K)
    {mul : StateModule M →ₗ[ℤ] StateModule M →ₗ[ℤ] StateModule M}
    (hmul : ∀ K L, IsCurveDiagram M K → IsCurveDiagram M L → Transverse M K L →
      IsCurveDiagram M (K ∪ L) → N (K ∪ L) = mul (N K) (N L))
    (x y : StateModule M) : mul x y = mul y x := by
  induction x using StateModule.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | smul n x hx => simp [hx]
  | of K hK =>
    induction y using StateModule.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [hy, hy']
    | smul n y hy => simp [hy]
    | of L hL =>
      obtain ⟨L', hiso, htr, hu⟩ := general K L hK.1 hL.1
      have hL' : IsCurveDiagram M L' := hiso.isCurveDiagram hL.1
      have hu' : IsCurveDiagram M (L' ∪ K) := by rwa [Set.union_comm]
      rw [← hN.irreducible K hK, ← hN.irreducible L hL, hN.isotopy L L' hL.1 hL' hiso,
        ← hmul K L' hK.1 hL' htr hu, ← hmul L' K hL' hK.1 (symm K L' htr) hu', Set.union_comm]

/-- A product of states that is multiplicative on transverse unions is associative, if every
diagram can be moved into transverse position to a given one and three diagrams in transverse
position can be regrouped. -/
theorem IsStateSum.mul_assoc_of (hN : IsStateSum M N)
    (general : ∀ K L, IsCurveDiagram M K → IsCurveDiagram M L →
      ∃ L', AmbientIsotopic M L L' ∧ Transverse M K L' ∧ IsCurveDiagram M (K ∪ L'))
    (regroup : ∀ K L J, IsCurveDiagram M K → IsCurveDiagram M L → IsCurveDiagram M J →
      Transverse M K L → IsCurveDiagram M (K ∪ L) → Transverse M (K ∪ L) J →
      IsCurveDiagram M (K ∪ L ∪ J) →
      Transverse M L J ∧ IsCurveDiagram M (L ∪ J) ∧ Transverse M K (L ∪ J))
    {mul : StateModule M →ₗ[ℤ] StateModule M →ₗ[ℤ] StateModule M}
    (hmul : ∀ K L, IsCurveDiagram M K → IsCurveDiagram M L → Transverse M K L →
      IsCurveDiagram M (K ∪ L) → N (K ∪ L) = mul (N K) (N L))
    (x y z : StateModule M) : mul (mul x y) z = mul x (mul y z) := by
  induction x using StateModule.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | smul n x hx => simp [hx]
  | of K hK =>
    induction y using StateModule.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [hy, hy']
    | smul n y hy => simp [hy]
    | of L hL =>
      induction z using StateModule.induction_on with
      | zero => simp
      | add z z' hz hz' => simp [hz, hz']
      | smul n z hz => simp [hz]
      | of J hJ =>
        obtain ⟨L', hisoL, htrL, huL⟩ := general K L hK.1 hL.1
        have hL' : IsCurveDiagram M L' := hisoL.isCurveDiagram hL.1
        obtain ⟨J', hisoJ, htrJ, huJ⟩ := general (K ∪ L') J huL hJ.1
        have hJ' : IsCurveDiagram M J' := hisoJ.isCurveDiagram hJ.1
        obtain ⟨h1, h2, h3⟩ := regroup K L' J' hK.1 hL' hJ' htrL huL htrJ huJ
        have hu : IsCurveDiagram M (K ∪ (L' ∪ J')) := by rwa [← Set.union_assoc]
        rw [← hN.irreducible K hK, ← hN.irreducible L hL, ← hN.irreducible J hJ,
          hN.isotopy L L' hL.1 hL' hisoL, hN.isotopy J J' hJ.1 hJ' hisoJ,
          ← hmul K L' hK.1 hL' htrL huL, ← hmul (K ∪ L') J' huL hJ' htrJ huJ,
          ← hmul L' J' hL' hJ' h1 h2, ← hmul K (L' ∪ J') hK.1 h2 h3 hu, Set.union_assoc]

/-- The state of the empty diagram is a unit for a product of states that is multiplicative on
transverse unions. -/
theorem IsStateSum.one_mul_of (hN : IsStateSum M N)
    {mul : StateModule M →ₗ[ℤ] StateModule M →ₗ[ℤ] StateModule M}
    (hmul : ∀ K L, IsCurveDiagram M K → IsCurveDiagram M L → Transverse M K L →
      IsCurveDiagram M (K ∪ L) → N (K ∪ L) = mul (N K) (N L))
    (x : StateModule M) : mul (N ∅) x = x := by
  induction x using StateModule.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | smul n x hx => simp [hx]
  | of K hK =>
    have hu : IsCurveDiagram M (∅ ∪ K) := by rw [Set.empty_union]; exact hK.1
    rw [← hN.irreducible K hK,
      ← hmul ∅ K (isCurveDiagram_empty M) hK.1 (transverse_empty_left M K) hu, Set.empty_union]

/-- The product of states, with its laws: if every diagram can be moved into transverse position
to a given one, transversality is symmetric, three diagrams in transverse position can be
regrouped, and some bilinear product on the module of states is multiplicative on transverse
unions, then there is such a product which is commutative and associative, with unit the state
of the empty diagram. -/
theorem IsStateSum.exists_mul_comm_assoc_of (hN : IsStateSum M N)
    (general : ∀ K L, IsCurveDiagram M K → IsCurveDiagram M L →
      ∃ L', AmbientIsotopic M L L' ∧ Transverse M K L' ∧ IsCurveDiagram M (K ∪ L'))
    (symm : ∀ K L, Transverse M K L → Transverse M L K)
    (regroup : ∀ K L J, IsCurveDiagram M K → IsCurveDiagram M L → IsCurveDiagram M J →
      Transverse M K L → IsCurveDiagram M (K ∪ L) → Transverse M (K ∪ L) J →
      IsCurveDiagram M (K ∪ L ∪ J) →
      Transverse M L J ∧ IsCurveDiagram M (L ∪ J) ∧ Transverse M K (L ∪ J))
    (exists_mul : ∃ mul : StateModule M →ₗ[ℤ] StateModule M →ₗ[ℤ] StateModule M,
      ∀ K L, IsCurveDiagram M K → IsCurveDiagram M L → Transverse M K L →
        IsCurveDiagram M (K ∪ L) → N (K ∪ L) = mul (N K) (N L)) :
    ∃ mul : StateModule M →ₗ[ℤ] StateModule M →ₗ[ℤ] StateModule M,
      (∀ K L, IsCurveDiagram M K → IsCurveDiagram M L → Transverse M K L →
        IsCurveDiagram M (K ∪ L) → N (K ∪ L) = mul (N K) (N L)) ∧
      (∀ x y, mul x y = mul y x) ∧ (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
      ∀ x, mul (N ∅) x = x := by
  obtain ⟨mul, hmul⟩ := exists_mul
  exact ⟨mul, hmul, hN.mul_comm_of general symm hmul, hN.mul_assoc_of general regroup hmul,
    hN.one_mul_of hmul⟩

end MarkedSurface
