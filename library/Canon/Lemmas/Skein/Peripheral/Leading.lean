/-
Products of a monomial of a diagram with powers of the classes of small loops around the
punctures: they are monomials of diagrams, and determine the diagram and the exponents.
-/
import Canon.Lemmas.Skein.Peripheral.AddLoops

/-!
# Monomials of diagrams times powers of the loops around the punctures

Let `ι` present the oriented surface `F` as a closed surface with finitely many points removed,
not the sphere with at most two points removed, and let `P v` be the class in the skein algebra
of the smooth small loops around the puncture `v`; it is central.

## Main results

* `Skein.ThreadedDiagram.exists_monomial_eq_monomialOf_mul_peripheral`: the product of a monomial
  in the curves of a diagram and of powers of the classes `P v` is the monomial of a diagram
  with positive integers, and the sum of its integers is the sum of all the exponents.
* `Skein.ThreadedDiagram.isotopicB_and_eq_of_monomialOf_mul_peripheral_eq`: for diagrams `w`,
  `w'` with positive integers and exponents `a v`, `a' v` smaller than `N`, the products of the
  `N`-th power of the monomial of `w` with the `P v ^ a v` and of the `N`-th power of the
  monomial of `w'` with the `P v ^ a' v` agree only if `w` and `w'` are isotopic and `a = a'`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

open Surface

namespace ThreadedDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ} {ι : F → Sbar}

variable (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The monomial of a diagram with all exponents `0` is the unit. -/
theorem monomialOf_zero (w : ThreadedDiagram F) : w.monomialOf o R A 0 = 1 :=
  List.prod_eq_one fun y hy => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy
    exact pow_zero _

/-- Let the diagram `w'` consist of the curves of the diagram `w` whose exponent `j` is
positive, with these exponents as integers.  A product over the curves of `w'`, of powers of
their classes with exponents formed from the class and the integer of the curve, is the same
product over the curves of `w` with the exponents `j`, if a curve with exponent `0` gets the
power `0`. -/
theorem monomialOf_eq_of_pos_embedding {w w' : ThreadedDiagram F} (emb : Fin w'.n ↪ Fin w.n)
    (hemb : ∀ i, Set.range (w.curves (emb i)) = Set.range (w'.curves i)) (j : Fin w.n → ℕ)
    (hj : ∀ i, j (emb i) = w'.colour i) (hj0 : ∀ l, l ∉ Set.range emb → j l = 0)
    (e : SkeinModule (thickenedOrientation o) R A → ℕ → ℕ) (he : ∀ x, e x 0 = 0) :
    (w'.monomialOf o R A fun i => e (w'.componentClass o R A i) (w'.colour i)) =
      w.monomialOf o R A fun l => e (w.componentClass o R A l) (j l) := by
  rw [monomialOf_eq_of_embedding o R A emb hemb _ fun l hl => by rw [hj0 l hl, he]]
  congr 1
  funext i
  rw [hj i]
  exact congrArg (fun x => e x (w'.colour i)) (congrArg (curveClass o R A) (hemb i)).symm

/-- In the setting of `Skein.ThreadedDiagram.monomialOf_eq_of_pos_embedding`, a sum over the
curves of `w'`, of numbers formed from the class and the integer of the curve, is the same sum
over the curves of `w` with the exponents `j`, if a curve with exponent `0` contributes `0`. -/
theorem sum_eq_of_pos_embedding {w w' : ThreadedDiagram F} (emb : Fin w'.n ↪ Fin w.n)
    (hemb : ∀ i, Set.range (w.curves (emb i)) = Set.range (w'.curves i)) (j : Fin w.n → ℕ)
    (hj : ∀ i, j (emb i) = w'.colour i) (hj0 : ∀ l, l ∉ Set.range emb → j l = 0)
    (f : SkeinModule (thickenedOrientation o) R A → ℕ → ℕ) (hf : ∀ x, f x 0 = 0) :
    ∑ i, f (w'.componentClass o R A i) (w'.colour i) =
      ∑ l, f (w.componentClass o R A l) (j l) :=
  Fintype.sum_of_injective emb emb.injective _ _ (fun l hl => by rw [hj0 l hl, hf]) fun i => by
    rw [hj i]
    exact congrArg (fun x => f x (w'.colour i)) (congrArg (curveClass o R A) (hemb i)).symm

variable [Nontrivial R] (hS : IsPuncturedSurface ι g s)
  (hgs : (Set.range ι)ᶜ.Nonempty → ¬ (g = 0 ∧ s ≤ 2)) [Fintype ↥(Set.range ι)ᶜ]
  (P : ↥(Set.range ι)ᶜ → Subalgebra.center R (SkeinModule (thickenedOrientation o) R A))
  (hP : ∀ v : ↥(Set.range ι)ᶜ, ∃ C : Set F, IsSmoothSimpleClosedCurve C ∧
    IsPeripheralLoopAround (Set.range ι)ᶜ (v : Sbar) (ι '' C) ∧
    (P v : SkeinModule (thickenedOrientation o) R A) = curveClass o R A C)

include hS hgs hP

open Classical in
/-- The product of a monomial in the curves of a diagram `w`, with exponents `j`, and of the
powers `P v ^ c v` of the classes of the small loops around the punctures is the monomial of a
diagram `W` with positive integers, whose integers add up to the sum of all the exponents.  If
the `j i` are the multiples `N * k i` and the `c v` are smaller than `N`, then `W` determines
the monomial of `w` with the exponents `k` and the numbers `c v`: divide the integers of `W` by
`N`, respectively add up their remainders over the curves of class `P v`. -/
theorem exists_pos_of_mul_peripheral (w : ThreadedDiagram F) (j : Fin w.n → ℕ)
    (c : ↥(Set.range ι)ᶜ → ℕ) :
    ∃ W : ThreadedDiagram F, (∀ i, 1 ≤ W.colour i) ∧
      W.monomial o R A = w.monomialOf o R A j *
        ((∏ v, P v ^ c v : Subalgebra.center R (SkeinModule (thickenedOrientation o) R A)) :
          SkeinModule (thickenedOrientation o) R A) ∧
      ∑ i, W.colour i = ∑ i, j i + ∑ v, c v ∧
      ∀ (N : ℕ) (k : Fin w.n → ℕ), 0 < N → (∀ v, c v < N) → (∀ i, j i = N * k i) →
        (W.monomialOf o R A fun i => W.colour i / N) = w.monomialOf o R A k ∧
        ∀ v, ∑ i, (if W.componentClass o R A i =
          (P v : SkeinModule (thickenedOrientation o) R A) then W.colour i % N else 0) = c v := by
  obtain ⟨ŵ, emb, hemb, hidx⟩ := exists_embedding_of_peripheral o R A hS hgs
    (fun v => (P v : SkeinModule (thickenedOrientation o) R A)) hP w
  choose idx hidx using hidx
  -- the classes of the loops around different punctures are different
  have hPinj : ∀ u v : ↥(Set.range ι)ᶜ,
      (P u : SkeinModule (thickenedOrientation o) R A) = P v → u = v := fun u v h => by
    by_contra huv
    obtain ⟨C, hC, hCu, hPu⟩ := hP u
    obtain ⟨D, hD, hDv, hPv⟩ := hP v
    exact curveClass_ne_of_isPeripheralLoopAround o R A hS (hgs ⟨u.1, u.2⟩)
      (fun h => huv (Subtype.ext h)) hC hD hCu hDv (hPu.symm.trans (h.trans hPv))
  have hidxinj : Function.Injective idx := fun u v h =>
    hPinj u v ((hidx u).symm.trans ((congrArg (ŵ.componentClass o R A) h).trans (hidx v)))
  -- the exponents on the loops around the punctures
  set β : Fin ŵ.n → ℕ := ∑ v, Pi.single (idx v) (c v) with hβ
  have hβ1 : ∀ u, β (idx u) = c u := fun u => by
    rw [hβ, Finset.sum_apply, Finset.sum_eq_single u, Pi.single_eq_same]
    · intro v _ hvu
      exact Pi.single_eq_of_ne (fun e => hvu (hidxinj e).symm) _
    · intro hu
      exact absurd (Finset.mem_univ u) hu
  have hβ2 : ∀ l, l ∉ Set.range idx → β l = 0 := fun l hl => by
    rw [hβ, Finset.sum_apply]
    exact Finset.sum_eq_zero fun v _ => Pi.single_eq_of_ne (fun e => hl ⟨v, e.symm⟩) _
  have hβsum : ∑ l, β l = ∑ v, c v := by
    simp only [hβ, Finset.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => by
      rw [Finset.sum_pi_single', if_pos (Finset.mem_univ _)]
  have hβmon : ŵ.monomialOf o R A β =
      ((∏ v, P v ^ c v : Subalgebra.center R (SkeinModule (thickenedOrientation o) R A)) :
        SkeinModule (thickenedOrientation o) R A) := by
    have key : ∀ t : Finset ↥(Set.range ι)ᶜ,
        ŵ.monomialOf o R A (∑ v ∈ t, Pi.single (idx v) (c v)) =
          ((∏ v ∈ t, P v ^ c v : Subalgebra.center R (SkeinModule (thickenedOrientation o) R A)) :
            SkeinModule (thickenedOrientation o) R A) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.prod_empty, monomialOf_zero]
        rfl
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, monomialOf_add, monomialOf_single, ih,
          hidx, Subalgebra.coe_mul, Subalgebra.coe_pow]
    exact key Finset.univ
  have hext : ∀ k : Fin w.n → ℕ,
      ŵ.monomialOf o R A (Function.extend emb k 0) = w.monomialOf o R A k := fun k => by
    rw [monomialOf_eq_of_embedding o R A emb hemb (Function.extend emb k 0) fun l hl =>
      Function.extend_apply' (f := emb) k (0 : Fin ŵ.n → ℕ) l hl]
    congr 1
    funext i
    exact emb.injective.extend_apply k (0 : Fin ŵ.n → ℕ) i
  -- the diagram
  obtain ⟨W, emb', hpos, hemb', hcol, hoff⟩ :=
    exists_pos_embedding ŵ (Function.extend emb j 0 + β)
  refine ⟨W, hpos, ?_, ?_, fun N k hN hc hj => ⟨?_, fun v => ?_⟩⟩
  · have h1 := monomialOf_eq_of_pos_embedding o R A emb' hemb' _ hcol hoff (fun _ k => k)
      fun _ => rfl
    rw [monomial_eq_monomialOf]
    refine h1.trans ?_
    change ŵ.monomialOf o R A (Function.extend emb j 0 + β) = _
    rw [monomialOf_add, hext, hβmon]
  · have h1 := sum_eq_of_pos_embedding o R A emb' hemb' _ hcol hoff (fun _ k => k) fun _ => rfl
    refine h1.trans ?_
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, hβsum]
    congr 1
    exact (Fintype.sum_of_injective emb emb.injective j (Function.extend emb j 0)
      (fun l hl => Function.extend_apply' (f := emb) j (0 : Fin ŵ.n → ℕ) l hl)
      fun i => (emb.injective.extend_apply j (0 : Fin ŵ.n → ℕ) i).symm).symm
  · -- the exponents are `N * k + β` with `β < N`
    have hβlt : ∀ l, β l < N := fun l => by
      by_cases hl : l ∈ Set.range idx
      · obtain ⟨u, rfl⟩ := hl
        rw [hβ1]
        exact hc u
      · rw [hβ2 l hl]
        exact hN
    have hjext : ∀ l, Function.extend emb j 0 l = N * Function.extend emb k 0 l := fun l => by
      by_cases hl : l ∈ Set.range emb
      · obtain ⟨i, rfl⟩ := hl
        rw [emb.injective.extend_apply, emb.injective.extend_apply, hj]
      · rw [Function.extend_apply' (f := emb) j (0 : Fin ŵ.n → ℕ) l hl, Function.extend_apply' (f := emb) k (0 : Fin ŵ.n → ℕ) l hl]
        rfl
    have h1 := monomialOf_eq_of_pos_embedding o R A emb' hemb' _ hcol hoff (fun _ k => k / N)
      fun _ => Nat.zero_div N
    refine h1.trans ?_
    rw [← hext k]
    congr 1
    funext l
    change (Function.extend emb j 0 l + β l) / N = _
    rw [hjext, Nat.mul_add_div hN, Nat.div_eq_of_lt (hβlt l), add_zero]
  · have hβlt : ∀ l, β l < N := fun l => by
      by_cases hl : l ∈ Set.range idx
      · obtain ⟨u, rfl⟩ := hl
        rw [hβ1]
        exact hc u
      · rw [hβ2 l hl]
        exact hN
    have hjext : ∀ l, Function.extend emb j 0 l = N * Function.extend emb k 0 l := fun l => by
      by_cases hl : l ∈ Set.range emb
      · obtain ⟨i, rfl⟩ := hl
        rw [emb.injective.extend_apply, emb.injective.extend_apply, hj]
      · rw [Function.extend_apply' (f := emb) j (0 : Fin ŵ.n → ℕ) l hl, Function.extend_apply' (f := emb) k (0 : Fin ŵ.n → ℕ) l hl]
        rfl
    have h1 := sum_eq_of_pos_embedding o R A emb' hemb' _ hcol hoff
      (fun x k => if x = (P v : SkeinModule (thickenedOrientation o) R A) then k % N else 0)
      fun x => by simp
    refine h1.trans ?_
    have h2 : ∀ l, (if ŵ.componentClass o R A l = (P v : SkeinModule (thickenedOrientation o) R A)
        then (Function.extend emb j 0 + β) l % N else 0) =
        if ŵ.componentClass o R A l = (P v : SkeinModule (thickenedOrientation o) R A)
          then β l else 0 := fun l => by
      rw [Pi.add_apply, hjext, Nat.mul_add_mod, Nat.mod_eq_of_lt (hβlt l)]
    rw [Finset.sum_congr rfl fun l _ => h2 l]
    rw [← Fintype.sum_of_injective idx hidxinj
      (fun u => if (P u : SkeinModule (thickenedOrientation o) R A) = P v then c u else 0) _
      (fun l hl => by rw [hβ2 l hl, ite_self]) fun u => by rw [hidx, hβ1]]
    rw [Finset.sum_eq_single v, if_pos rfl]
    · intro u _ huv
      exact if_neg fun h => huv (hPinj u v h)
    · intro hv
      exact absurd (Finset.mem_univ v) hv

/-- The product of a monomial in the curves of a diagram and of powers of the classes of the
small loops around the punctures is the monomial of a diagram with positive integers, whose
integers add up to the sum of all the exponents. -/
theorem exists_monomial_eq_monomialOf_mul_peripheral (w : ThreadedDiagram F) (j : Fin w.n → ℕ)
    (c : ↥(Set.range ι)ᶜ → ℕ) :
    ∃ w' : ThreadedDiagram F, (∀ i, 1 ≤ w'.colour i) ∧
      w'.monomial o R A = w.monomialOf o R A j *
        ((∏ v, P v ^ c v : Subalgebra.center R (SkeinModule (thickenedOrientation o) R A)) :
          SkeinModule (thickenedOrientation o) R A) ∧
      ∑ i, w'.colour i = ∑ i, j i + ∑ v, c v := by
  obtain ⟨W, h1, h2, h3, -⟩ := exists_pos_of_mul_peripheral o R A hS hgs P hP w j c
  exact ⟨W, h1, h2, h3⟩

/-- Let `w` and `w'` be diagrams with positive integers and let the numbers `a v`, `a' v` be
smaller than `N`.  If the product of the monomial of `w` with its integers multiplied by `N` and
of the powers `P v ^ a v` of the classes of the small loops around the punctures is the same
product for `w'` and `a'`, then `w` and `w'` are isotopic and `a = a'`. -/
theorem isotopicB_and_eq_of_monomialOf_mul_peripheral_eq {N : ℕ} (hN : 0 < N)
    {w w' : ThreadedDiagram F} (hw : ∀ i, 1 ≤ w.colour i) (hw' : ∀ i, 1 ≤ w'.colour i)
    (a a' : ↥(Set.range ι)ᶜ → Fin N)
    (h : (w.monomialOf o R A fun i => N * w.colour i) *
        ((∏ v, P v ^ (a v : ℕ) : Subalgebra.center R (SkeinModule (thickenedOrientation o) R A)) :
          SkeinModule (thickenedOrientation o) R A) =
      (w'.monomialOf o R A fun i => N * w'.colour i) *
        ((∏ v, P v ^ (a' v : ℕ) : Subalgebra.center R (SkeinModule (thickenedOrientation o) R A)) :
          SkeinModule (thickenedOrientation o) R A)) :
    w.IsotopicB w' ∧ a = a' := by
  classical
  obtain ⟨W, hpos, hmon, -, hinv⟩ := exists_pos_of_mul_peripheral o R A hS hgs P hP w
    (fun i => N * w.colour i) fun v => (a v : ℕ)
  obtain ⟨W', hpos', hmon', -, hinv'⟩ := exists_pos_of_mul_peripheral o R A hS hgs P hP w'
    (fun i => N * w'.colour i) fun v => (a' v : ℕ)
  obtain ⟨h1, h2⟩ := hinv N w.colour hN (fun v => (a v).2) fun _ => rfl
  obtain ⟨h1', h2'⟩ := hinv' N w'.colour hN (fun v => (a' v).2) fun _ => rfl
  have hiso : W.IsotopicB W' :=
    isotopic_of_monomial_eq o R A hpos hpos' (hmon.trans (h.trans hmon'.symm))
  refine ⟨isotopic_of_monomial_eq o R A hw hw' ?_, funext fun v => Fin.ext ?_⟩
  · rw [monomial_eq_monomialOf, monomial_eq_monomialOf, ← h1, ← h1']
    exact hiso.monomialOf_eq o R A fun _ k => k / N
  · rw [← h2 v, ← h2' v]
    exact hiso.sum_eq o R A fun x k =>
      if x = (P v : SkeinModule (thickenedOrientation o) R A) then k % N else 0

end ThreadedDiagram

end Skein
