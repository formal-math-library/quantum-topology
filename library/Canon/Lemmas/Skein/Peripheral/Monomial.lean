/-
Monomials of a diagram of curves with arbitrary exponents, and the basis of the skein algebra of
a surface that the monomials of the diagrams form.
-/
import Canon.Lemmas.Skein.ThreadedComb

/-!
# Monomials of diagrams with arbitrary exponents

The classes of the curves of a primitive diagram commute, so the products of their powers behave
like monomials in commuting variables.  This file records the rules of this calculus, the
behaviour of these monomials when curves with exponent `0` are added to a diagram or left out of
it, and the basis of the skein algebra formed by the monomials of the diagrams with positive
integers.

## Main results

* `Skein.ThreadedDiagram.monomialOf`: the product of the powers of the classes of the curves of a
  diagram, with any exponents.
* `Skein.ThreadedDiagram.monomialOf_add`, `Skein.ThreadedDiagram.monomialOf_single`: the monomial
  is multiplicative in the exponents.
* `Skein.ThreadedDiagram.monomialOf_eq_of_embedding`: the monomial of a diagram does not change
  when curves with exponent `0` are added.
* `Skein.ThreadedDiagram.IsotopicB.monomialOf_eq`, `Skein.ThreadedDiagram.IsotopicB.sum_eq`:
  products and sums over the curves of a diagram, formed from the classes and the integers of the
  curves, are invariants of isotopy.
* `Skein.ThreadedDiagram.exists_pos_embedding`: the curves with a positive exponent form a diagram
  with positive integers.
* `Skein.ThreadedDiagram.exists_basis_monomial`: the monomials of the diagrams with positive
  integers, one for each isotopy class, form a basis of the skein algebra.
-/

open scoped Manifold ContDiff
open Set

/-- In a monoid, the ordered product of the powers `x i ^ (j i + j' i)` of pairwise commuting
elements is the product of the two ordered products with the exponents `j` and `j'`. -/
theorem List.prod_ofFn_pow_add {M : Type*} [Monoid M] {n : ℕ} (x : Fin n → M)
    (hx : ∀ i i', Commute (x i) (x i')) (j j' : Fin n → ℕ) :
    (List.ofFn fun i => x i ^ (j i + j' i)).prod =
      (List.ofFn fun i => x i ^ j i).prod * (List.ofFn fun i => x i ^ j' i).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih (fun i => x i.succ) (fun i i' => hx _ _) (fun i => j i.succ) fun i => j' i.succ,
      pow_add]
    have hc : Commute (x 0 ^ j' 0) (List.ofFn fun i : Fin n => x i.succ ^ j i.succ).prod :=
      Commute.list_prod_right _ _ fun y hy => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy
        exact (hx 0 i.succ).pow_pow _ _
    rw [mul_assoc, ← mul_assoc (x 0 ^ j' 0), hc.eq, mul_assoc, mul_assoc]

/-- In a monoid, the ordered product of the powers `x l ^ j l` in which only the exponent of
`x i` is not `0` is the power `x i ^ c`. -/
theorem List.prod_ofFn_pow_single {M : Type*} [Monoid M] {n : ℕ} (x : Fin n → M) (i : Fin n)
    (c : ℕ) : (List.ofFn fun l => x l ^ (Pi.single i c : Fin n → ℕ) l).prod = x i ^ c := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    induction i using Fin.cases with
    | zero =>
      have h1 : (List.ofFn fun l : Fin n => x l.succ ^ (Pi.single (0 : Fin (n + 1)) c :
          Fin (n + 1) → ℕ) l.succ).prod = 1 :=
        List.prod_eq_one fun y hy => by
          obtain ⟨l, rfl⟩ := (List.mem_ofFn' _ _).1 hy
          beta_reduce
          rw [Pi.single_eq_of_ne (Fin.succ_ne_zero l), pow_zero]
      rw [h1, mul_one, Pi.single_eq_same]
    | succ i =>
      have h1 : (fun l : Fin n => x l.succ ^ (Pi.single i.succ c : Fin (n + 1) → ℕ) l.succ) =
          fun l : Fin n => x l.succ ^ (Pi.single i c : Fin n → ℕ) l := by
        funext l
        rcases eq_or_ne l i with rfl | hl
        · rw [Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne fun h => hl (Fin.succ_injective _ h)]
      rw [h1, ih (fun l => x l.succ) i, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm, pow_zero,
        one_mul]

/-- In a monoid, let `x'` be a family of pairwise commuting elements which contains the family
`x` along an injection `emb` of the indices.  An ordered product of powers of the `x'` whose
exponents vanish outside the image of `emb` is the ordered product of the powers of the `x` with
the same exponents. -/
theorem List.prod_ofFn_pow_of_embedding {M : Type*} [Monoid M] {n n' : ℕ} (x : Fin n → M)
    (x' : Fin n' → M) (hx : ∀ i i', Commute (x i) (x i')) (hx' : ∀ l l', Commute (x' l) (x' l'))
    (emb : Fin n ↪ Fin n') (h : ∀ i, x' (emb i) = x i) (J : Fin n' → ℕ)
    (hJ : ∀ l, l ∉ Set.range emb → J l = 0) :
    (List.ofFn fun l => x' l ^ J l).prod = (List.ofFn fun i => x i ^ J (emb i)).prod := by
  classical
  have key : ∀ s : Finset (Fin n),
      (List.ofFn fun l => x' l ^ (∑ i ∈ s, (Pi.single (emb i) (J (emb i)) : Fin n' → ℕ)) l).prod =
        (List.ofFn fun i' => x i' ^ (∑ i ∈ s, (Pi.single i (J (emb i)) : Fin n → ℕ)) i').prod := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      simp only [Pi.add_apply]
      rw [List.prod_ofFn_pow_add x' hx', List.prod_ofFn_pow_add x hx, ih,
        List.prod_ofFn_pow_single, List.prod_ofFn_pow_single, h]
  have h1 : (∑ i, (Pi.single (emb i) (J (emb i)) : Fin n' → ℕ)) = J := by
    funext l
    rw [Finset.sum_apply]
    by_cases hl : l ∈ Set.range emb
    · obtain ⟨i, rfl⟩ := hl
      rw [Finset.sum_eq_single i, Pi.single_eq_same]
      · intro b _ hb
        exact Pi.single_eq_of_ne (fun e => hb (emb.injective e).symm) _
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · rw [hJ l hl]
      exact Finset.sum_eq_zero fun i _ =>
        Pi.single_eq_of_ne (fun e => hl ⟨i, e.symm⟩) _
  have h2 : (∑ i, (Pi.single i (J (emb i)) : Fin n → ℕ)) = fun i => J (emb i) :=
    Finset.univ_sum_single fun i => J (emb i)
  have := key Finset.univ
  rwa [h1, h2] at this

noncomputable section

namespace Skein

open Surface

namespace ThreadedDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

variable (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The class in the skein algebra of the `i`-th curve of a diagram, with its vertical
framing. -/
def componentClass (w : ThreadedDiagram F) (i : Fin w.n) :
    SkeinModule (thickenedOrientation o) R A :=
  curveClass o R A (Set.range (w.curves i))

/-- The monomial of a diagram with the exponents `j`: the product, in the order of the
numbering, of the powers of the classes of the curves, the `i`-th curve with the exponent
`j i`.  For the integers of the diagram as exponents this is `Skein.ThreadedDiagram.monomial`. -/
def monomialOf (w : ThreadedDiagram F) (j : Fin w.n → ℕ) :
    SkeinModule (thickenedOrientation o) R A :=
  (List.ofFn fun i => w.componentClass o R A i ^ j i).prod

/-- The monomial of a diagram is its monomial with the integers of the diagram as exponents. -/
theorem monomial_eq_monomialOf (w : ThreadedDiagram F) :
    w.monomial o R A = w.monomialOf o R A w.colour :=
  rfl

/-- The classes of the curves of a diagram commute. -/
theorem commute_componentClass (w : ThreadedDiagram F) (i i' : Fin w.n) :
    Commute (w.componentClass o R A i) (w.componentClass o R A i') := by
  rcases eq_or_ne i i' with rfl | h
  · exact Commute.refl _
  · exact commute_curveClass o R A w h

/-- The monomial of a diagram is multiplicative in the exponents. -/
theorem monomialOf_add (w : ThreadedDiagram F) (j j' : Fin w.n → ℕ) :
    w.monomialOf o R A (j + j') = w.monomialOf o R A j * w.monomialOf o R A j' :=
  List.prod_ofFn_pow_add _ (w.commute_componentClass o R A) j j'

/-- The monomial of a diagram with a single exponent different from `0` is a power of the class
of a curve. -/
theorem monomialOf_single (w : ThreadedDiagram F) (i : Fin w.n) (c : ℕ) :
    w.monomialOf o R A (Pi.single i c) = w.componentClass o R A i ^ c :=
  List.prod_ofFn_pow_single (w.componentClass o R A) i c

/-- The monomial of a diagram is the monomial of a diagram that contains its curves, with the
exponent `0` on the other curves. -/
theorem monomialOf_eq_of_embedding {w w' : ThreadedDiagram F} (emb : Fin w.n ↪ Fin w'.n)
    (hemb : ∀ i, Set.range (w'.curves (emb i)) = Set.range (w.curves i)) (J : Fin w'.n → ℕ)
    (hJ : ∀ l, l ∉ Set.range emb → J l = 0) :
    w'.monomialOf o R A J = w.monomialOf o R A fun i => J (emb i) :=
  List.prod_ofFn_pow_of_embedding _ _ (w.commute_componentClass o R A)
    (w'.commute_componentClass o R A) emb
    (fun i => congrArg (curveClass o R A) (hemb i)) J hJ

/-- An isotopy of diagrams matches the curves of the two diagrams in such a way that matched
curves have the same class and the same integer. -/
theorem IsotopicB.exists_equiv_componentClass {w w' : ThreadedDiagram F} (h : w.IsotopicB w') :
    ∃ σ : Fin w.n ≃ Fin w'.n, ∀ i,
      w'.componentClass o R A (σ i) = w.componentClass o R A i ∧ w'.colour (σ i) = w.colour i := by
  obtain ⟨Φ, h1, h0, σ, hσ⟩ := h
  refine ⟨σ, fun i => ⟨?_, (hσ i).2⟩⟩
  unfold componentClass
  rw [← (hσ i).1, curveClass_image_range o R A w i Φ h1 h0]

/-- A product over the curves of a diagram, of powers of their classes with exponents formed
from the class and the integer of the curve, is an invariant of isotopy. -/
theorem IsotopicB.monomialOf_eq {w w' : ThreadedDiagram F} (h : w.IsotopicB w')
    (e : SkeinModule (thickenedOrientation o) R A → ℕ → ℕ) :
    (w.monomialOf o R A fun i => e (w.componentClass o R A i) (w.colour i)) =
      w'.monomialOf o R A fun i => e (w'.componentClass o R A i) (w'.colour i) := by
  obtain ⟨σ, hσ⟩ := h.exists_equiv_componentClass o R A
  refine List.prod_ofFn_eq_of_equiv σ _ _ (fun i => ?_) fun i i' _ => ?_
  · beta_reduce
    rw [(hσ i).1, (hσ i).2]
  · exact (w'.commute_componentClass o R A i i').pow_pow _ _

/-- A sum over the curves of a diagram, of numbers formed from the class and the integer of the
curve, is an invariant of isotopy. -/
theorem IsotopicB.sum_eq {w w' : ThreadedDiagram F} (h : w.IsotopicB w')
    (g : SkeinModule (thickenedOrientation o) R A → ℕ → ℕ) :
    ∑ i, g (w.componentClass o R A i) (w.colour i) =
      ∑ i, g (w'.componentClass o R A i) (w'.colour i) := by
  obtain ⟨σ, hσ⟩ := h.exists_equiv_componentClass o R A
  exact Fintype.sum_equiv σ _ _ fun i => by rw [(hσ i).1, (hσ i).2]

/-- The curves of a diagram whose exponent is positive form a diagram with these exponents as
positive integers. -/
theorem exists_pos_embedding (w : ThreadedDiagram F) (j : Fin w.n → ℕ) :
    ∃ (w' : ThreadedDiagram F) (emb : Fin w'.n ↪ Fin w.n), (∀ i, 1 ≤ w'.colour i) ∧
      (∀ i, Set.range (w.curves (emb i)) = Set.range (w'.curves i)) ∧
      (∀ i, j (emb i) = w'.colour i) ∧ ∀ l, l ∉ Set.range emb → j l = 0 := by
  classical
  set l : List (Fin w.n) := (List.finRange w.n).filter fun c => decide (1 ≤ j c) with hl
  have hmem : ∀ a, a ∈ l ↔ 1 ≤ j a := fun a => by
    rw [hl, List.mem_filter]
    simp
  have hinj : Function.Injective l.get :=
    List.nodup_iff_injective_get.1 ((List.nodup_finRange w.n).filter _)
  obtain ⟨w', h, hw'⟩ := exists_of_family
    (c := fun t : Fin l.length => Set.range (w.curves (l.get t)))
    (fun t => ⟨w.isSmoothSimpleClosedCurve_range _, w.not_boundsSmoothDisk_range _⟩)
    (fun t t' htt => w.disjoint_range fun e => htt (hinj e))
    (fun t t' => w.not_coboundSmoothAnnulus_range _ _) fun t => j (l.get t)
  refine ⟨w', ⟨fun i => l.get (Fin.cast h i), fun i i' e => Fin.cast_injective h (hinj e)⟩,
    fun i => ?_, fun i => ?_, fun i => ?_, fun c hc => ?_⟩
  · have := (hw' (Fin.cast h i)).2
    simp only [Fin.cast_cast, Fin.cast_eq_self] at this
    rw [this]
    exact (hmem _).1 (List.get_mem l _)
  · have := (hw' (Fin.cast h i)).1
    simp only [Fin.cast_cast, Fin.cast_eq_self] at this
    exact this.symm
  · have := (hw' (Fin.cast h i)).2
    simp only [Fin.cast_cast, Fin.cast_eq_self] at this
    exact this.symm
  · by_contra hne
    have hc' : c ∈ l := (hmem c).2 (Nat.one_le_iff_ne_zero.2 hne)
    obtain ⟨t, ht⟩ := List.get_of_mem hc'
    exact hc ⟨Fin.cast h.symm t, by simpa using ht⟩

/-- The monomials of the diagrams with positive integers, one for each isotopy class, form a
basis of the skein algebra of an oriented surface. -/
theorem exists_basis_monomial [Nontrivial R] :
    ∃ b : Module.Basis
        (Quot fun w w' : {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i} => w.1.IsotopicB w'.1)
        R (SkeinModule (thickenedOrientation o) R A),
      ∀ w, b (Quot.mk _ w) = w.1.monomial o R A := by
  classical
  obtain ⟨β, hβ⟩ := exists_basis_curveClass_smoothMulticurveClass o R A
  have hrep : ∀ q : Quot fun w w' : {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i} =>
      w.1.IsotopicB w'.1, ∃ w, Quot.mk _ w = q := Quot.exists_rep
  choose rep hrep using hrep
  have hiso : ∀ w, (rep (Quot.mk _ w)).1.IsotopicB w.1 := fun w =>
    quot_mk_subtype_eq_iff.1 (hrep _)
  have hcl : ∀ q, ∃ c, β c = (rep q).1.monomial o R A := fun q => by
    obtain ⟨b, -, -, hmc, h⟩ := exists_pushoff_monomial o R A (rep q).1
    exact ⟨SmoothMulticurveClass.mk _ hmc, (hβ _ _ ⟨hmc, rfl⟩).trans h⟩
  choose e he using hcl
  have einj : Function.Injective e := fun q q' h => by
    have hm : (rep q).1.monomial o R A = (rep q').1.monomial o R A := by rw [← he, ← he, h]
    rw [← hrep q, ← hrep q']
    exact Quot.sound (isotopic_of_monomial_eq o R A (rep q).2 (rep q').2 hm)
  have esurj : Function.Surjective e := fun c => by
    obtain ⟨C, hC, rfl⟩ := SmoothMulticurveClass.exists_mk_eq c
    obtain ⟨w, hw, hm⟩ := exists_monomial_eq_curveClass o R A hC
    refine ⟨Quot.mk _ ⟨w, hw⟩, β.injective ?_⟩
    rw [he, hβ _ C ⟨hC, rfl⟩, ← hm]
    exact (hiso ⟨w, hw⟩).monomial_eq o R A
  refine ⟨β.reindex (Equiv.ofBijective e ⟨einj, esurj⟩).symm, fun w => ?_⟩
  rw [← (hiso w).monomial_eq o R A, ← he]
  simp only [Module.Basis.reindex_apply, Equiv.symm_symm]
  rfl

end ThreadedDiagram

end Skein
