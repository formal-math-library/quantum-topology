/-
States as convergent series of products.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DenseTensor
import Canon.Lemmas.QuantisationTheory.BVBFV.StateMembers
import Canon.Lemmas.StatementNotions.BVBFV.ProductSeries.FieldSeries
import Canon.Lemmas.StatementNotions.BVBFV.ProductSeries.FixedField
import Canon.Lemmas.StatementNotions.BVBFV.ProductSeries.OneFieldSeries
import Mathlib.Data.Set.Finite.List

/-!
# States as series of products

On a closed manifold divided into two unions of components each state is a convergent series of
products of states of the two parts.

## Main results

* `StatementNotions.BVBFV.exists_hasSum_mul`: **the series of products.**
-/

open Module Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- The product is compatible with maps of coefficients. -/
theorem map_mul_functional {W : GradedSpace} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f g : List W.Point → R) (l : List W.Point) :
    φ (mul f g l) = mul (fun m => φ (f m)) (fun m => φ (g m)) l := by
  induction l generalizing f g with
  | nil => simp only [mul_nil, map_mul]
  | cons x l ih =>
    have h : (fun m => φ (twist (W.degree x.1) f m)) =
        twist (W.degree x.1) fun m => φ (f m) := funext fun m => by
      simp only [twist, map_mul]
      refine congrArg (· * _) ?_
      exact map_intCast φ _
    simp only [mul_cons, map_add, ih, h]
    rfl

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- **A state with several fields fixed is a state.** -/
theorem append_mem_stateSpace (hA : IsClopen aPart)
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN)
    (u : List (boundarySpace n N ι aPart).Point) :
    (fun l => F (u ++ l)) ∈ stateSpace ι aPart Empty Empty.elim oN := by
  induction u generalizing F with
  | nil => exact hF
  | cons x u ih => exact ih (insertion_mem_stateSpace hA hF x)

/-- Products of states of one field are states. -/
theorem entryProduct_mem_stateSpace (hn : 1 ≤ n) (hA : IsClopen aPart) {J : Type}
    {d : J → List (boundarySpace n N ι aPart).Point → ℂ}
    (hd : ∀ j, (fun l => HahnSeries.C (d j l)) ∈ stateSpace ι aPart Empty Empty.elim oN)
    (L : List J) :
    (fun l => HahnSeries.C (entryProduct d L l)) ∈ stateSpace ι aPart Empty Empty.elim oN := by
  induction L with
  | nil =>
    convert one_mem_stateSpace (oN := oN) (aPart := aPart) (ι := ι) using 1
    funext l
    simp only [entryProduct, one]
    split_ifs
    exacts [map_one _, map_zero _]
  | cons j L ih =>
    have h := mul_mem_stateSpace hn hA (hd j) ih
    rwa [← funext (map_mul_functional (HahnSeries.C : ℂ →+* LaurentSeries ℂ) (d j)
      (entryProduct d L))] at h

/-- Lists of one length with entries in a finite set. -/
theorem finite_lists {Q : Type*} (S : Finset Q) (r : ℕ) :
    {k : List Q | k.length = r ∧ ∀ a ∈ k, a ∈ S}.Finite := by
  refine ((List.finite_length_eq S r).image (List.map Subtype.val)).subset fun k hk => ?_
  obtain ⟨h1, h2⟩ := hk
  lift k to List S using h2
  exact ⟨k, by simpa using h1, rfl⟩

/-- **Series in products of states of one field**: a state is in any of its first fields the sum of
a series over such products. -/
theorem exists_entrySeries [Fintype ι] (oN : Manifold.Orientation (𝓡 n) N) (hA : IsClopen aPart) :
    ∃ (J : Type) (_ : Countable J) (v : J → (boundarySpace n N ι aPart).Point)
      (d : J → List (boundarySpace n N ι aPart).Point → ℂ),
      (∀ j, (fun l => HahnSeries.C (d j l)) ∈ stateSpace ι aPart Empty Empty.elim oN) ∧
      ∀ F ∈ stateSpace ι aPart Empty Empty.elim oN, ∀ (e : ℤ) u w,
        HasSum (fun L : List J => (L.length.factorial : ℂ)⁻¹ * entryProduct d L u *
          (F (L.map v ++ w)).coeff e) ((F (u ++ w)).coeff e) := by
  classical
  obtain ⟨Q, hQ, v, v₀, d, hd, hlen, hdeg, hmul, hx⟩ := exists_fieldSeries (ι := ι) oN hA
  refine ⟨_, inferInstance, v, d, hd, fun F hF e u w => ?_⟩
  have hφ : (fun m => (F (m ++ w)).coeff e) ∈ formalFunctionals (boundarySpace n N ι aPart) ℂ :=
    coeff_mem_formalFunctionals (slice_mem hF.1 hF.2.1 [] w).1 e
  set φ : List (boundarySpace n N ι aPart).Point → ℂ := fun m => (F (m ++ w)).coeff e with hφdef
  have hexp : ∀ x ∈ {x | x ∈ u}, ∀ pre post, HasSum (fun j => d j [x] * φ (pre ++ v j :: post))
      (φ (pre ++ x :: post)) := fun x _ pre post => by
    have h := (hx x).2.2 F hF e pre (post ++ w)
    simpa only [hφdef, List.append_assoc, List.cons_append] using h
  choose S hS using fun x => (hx x).1
  set B := fun j => (u.map fun x => ‖d j [x]‖).sum with hB
  have hB0 : ∀ j, 0 ≤ B j := fun j => List.sum_nonneg fun a ha => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    exact norm_nonneg _
  have hBle : ∀ x ∈ {x | x ∈ u}, ∀ j, ‖d j [x]‖ ≤ B j := fun x hxu j =>
    List.single_le_sum (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      exact norm_nonneg _) _ (List.mem_map.2 ⟨x, hxu, rfl⟩)
  have hBsum : Summable B := (hasSum_listSum u fun x _ => ((hx x).2.1).hasSum).summable
  have hBS : ∀ j, B j ≠ 0 → j.1 ∈ u.toFinset.biUnion S := fun j hj => by
    by_contra h
    refine hj (List.sum_eq_zero fun a ha => ?_)
    obtain ⟨x, hxu, rfl⟩ := List.mem_map.1 ha
    rw [hS x j fun h' => h (Finset.mem_biUnion.2 ⟨x, List.mem_toFinset.2 hxu, h'⟩), norm_zero]
  have hsum : ∀ l : List (boundarySpace n N ι aPart).Point, (∀ x ∈ l, x ∈ {x | x ∈ u}) → ∀ pre,
      Summable fun L => φ (pre ++ L.map v) * entryProduct d L l := fun l hl pre => by
    choose C hC using fun k : List Q =>
      exists_norm_coeff_le (isRegularOnFields_of_isRegularState hF.2.2) e (pre ++ k.map v₀ ++ w)
    obtain ⟨M, hM⟩ := ((finite_lists (u.toFinset.biUnion S) l.length).image C).bddAbove
    refine summable_entryProduct hlen hdeg hBle hB0 hBsum pre l hl (M := M) fun L hL hL0 => ?_
    refine (hC (L.map Prod.fst) (pre ++ L.map v ++ w) ?_).trans (hM ⟨_, ⟨by simpa using hL,
      fun a ha => ?_⟩, rfl⟩)
    · refine List.rel_append (List.rel_append (List.forall₂_same.2 fun x _ =>
        isFieldMultiple_refl x) ?_) (List.forall₂_same.2 fun x _ => isFieldMultiple_refl x)
      rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun j _ => hmul j
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
      exact hBS j (hL0 j hj)
  have h := (hasSum_entryProduct hlen hdeg hφ hexp hsum u (fun x h => h) []).mul_left
    (u.length.factorial : ℂ)⁻¹
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))] at h
  refine h.congr_fun fun L => ?_
  by_cases hL : u.length = L.length
  · rw [hL]
    simp only [hφdef, List.nil_append]
    ring
  · rw [entryProduct_of_length_ne hlen L u hL]
    simp

/-- **Each state is a convergent series of products** of states of two complementary unions of
components. -/
theorem exists_hasSum_mul [Fintype ι] (hn : 1 ≤ n) (hA : IsClopen aPart)
    (oN : Manifold.Orientation (𝓡 n) N)
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN) {s : Set N} (hs : IsClopen s) :
    ∃ (f : ℕ → supportedStates ι Empty aPart Empty.elim oN s)
      (g : ℕ → supportedStates ι Empty aPart Empty.elim oN sᶜ), ∀ l e,
        HasSum (fun i => (mul (f i).1 (g i).1 l).coeff e) ((F l).coeff e) := by
  classical
  obtain ⟨s, rfl⟩ : ∃ t : TopologicalSpace.Clopens N, (t : Set N) = s := ⟨⟨s, hs⟩, rfl⟩
  obtain ⟨J, hJ, v, d, hd, hser⟩ := exists_entrySeries (ι := ι) oN hA
  let P : List J → List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ := fun L =>
    (HahnSeries.C (L.length.factorial : ℂ)⁻¹ : LaurentSeries ℂ) •
      fun l => HahnSeries.C (entryProduct d L l)
  have hP : ∀ L, P L ∈ stateSpace ι aPart Empty Empty.elim oN := fun L =>
    Submodule.smul_mem _ _ (entryProduct_mem_stateSpace hn hA hd L)
  let f : List J → supportedStates ι Empty aPart Empty.elim oN (s : Set N) := fun L =>
    ⟨comap (partMap s) (P L), comap_partMap_mem_stateSpace s hA (hP L),
      isSeenOn_comap_partMap s (hP L).1⟩
  let g : List J → supportedStates ι Empty aPart Empty.elim oN (s : Set N)ᶜ := fun L =>
    ⟨comap (partMap sᶜ) fun l => F (L.map v ++ l),
      comap_partMap_mem_stateSpace sᶜ hA (append_mem_stateSpace hA hF _), by
        rw [← TopologicalSpace.Clopens.coe_compl]
        exact isSeenOn_comap_partMap sᶜ (append_mem_stateSpace hA hF _).1⟩
  have key : ∀ l e, HasSum (fun L => (mul (f L).1 (g L).1 l).coeff e) ((F l).coeff e) :=
    fun l e => by
      have hsplit := fun {G : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
          (hG : G ∈ formalFunctionals (boundarySpace n N ι aPart) (LaurentSeries ℂ)) =>
        map_eq_sum_fieldParts s (coeff_mem_formalFunctionals hG e) l
      rw [hsplit hF.1]
      refine (hasSum_listSum (splits ℂ l) fun p _ => (hser F hF e (p.1.map (fieldPart s))
        (p.2.1.map (fieldPart sᶜ))).mul_left p.2.2).congr_fun fun L => ?_
      refine (hsplit (_root_.BVBFV.mul_mem (f L).2.1.1 (g L).2.1.1)).trans
        (congrArg List.sum (List.map_congr_left fun p _ => congrArg (p.2.2 * ·) ?_))
      rw [mul_fieldParts s (f L).2.2 (g L).2.2]
      simp only [f, g, P, comap_partMap, map_fieldPart_idem, Pi.smul_apply, smul_eq_mul,
        HahnSeries.C_apply, mul_assoc, HahnSeries.coeff_single_zero_mul]
  obtain ⟨φ, hφ⟩ := exists_injective_nat (List J)
  refine ⟨fun i => if h : ∃ L, φ L = i then f h.choose else 0,
    fun i => if h : ∃ L, φ L = i then g h.choose else 0, fun l e => ?_⟩
  refine (hφ.hasSum_iff fun i hi => ?_).1 ?_
  · have h0 : ¬∃ L, φ L = i := hi
    simp only [dif_neg h0, Submodule.coe_zero, _root_.BVBFV.zero_mul', Pi.zero_apply,
      HahnSeries.coeff_zero]
  · refine (key l e).congr_fun fun L => ?_
    have hL : ∃ L', φ L' = φ L := ⟨L, rfl⟩
    simp only [comp_apply, dif_pos hL, hφ hL.choose_spec]

end StatementNotions.BVBFV
