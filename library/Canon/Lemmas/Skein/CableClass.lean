/-
Classes of parallel cables in the skein module.
-/
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.ThreadSum

/-!
# Classes of parallel cables in the skein module

Lemmas on the classes of the parallel cables `Skein.cable I b k` in the Kauffman bracket skein
module, and on the combinations of these classes weighted by the coefficients of polynomials,
which is what threading the polynomials along the bands gives.  Nothing here refers to the
definition of threading: the combinations are written with `Skein.threadSum`.

The parallel cable of a family of bands is empty exactly when all multiplicities are zero.  For
`A ^ 4 = -1` the skein module has the linear functional `Skein.SkeinModule.emptyIndicator`, the
coefficient of the empty link, and on such a combination it takes the product of the constant
terms.

The class of a parallel cable depends only on the framed link swept out by the bands, not on
their parametrisation, and so do the combinations.

In a thickened surface the cable of the stack of two families of bands is the stack of the
cables, so its class is the product of their classes in the skein algebra, and a combination
along the stack is the product of the combinations along the two families.

## Main results

* `Skein.cable_eq_empty_iff`: a parallel cable is empty exactly when all multiplicities vanish.
* `Skein.threadSum_ite_eq`: the sum `Skein.threadSum` of a function supported at one
  multi-degree.
* `Skein.threadSum_comp_equiv`: reindexing the components in `Skein.threadSum`.
* `Skein.threadSum_append_mul`: `Skein.threadSum` over two families of components put together.
* `Skein.SkeinModule.emptyIndicator_mk_cable`: the coefficient of the empty link of a parallel
  cable.
* `Skein.SkeinModule.emptyIndicator_threadSum_cable`: the coefficient of the empty link of a
  combination of parallel cables weighted by coefficients of polynomials.
* `Skein.mk_cable_eq_of_placement`: the class of a parallel cable does not depend on where the
  parallel strips are placed inside the bands.
* `Skein.exists_equiv_mk_cable_eq`, `Skein.exists_equiv_threadSum_mk_cable_eq`,
  `Skein.threadSum_const_mk_cable_eq`: the classes of the parallel cables, and their combinations
  weighted by coefficients of polynomials, do not depend on the parametrisation of the bands of
  the framed link.
* `Skein.cable_stack`, `Skein.mk_cable_stack`, `Skein.threadSum_mk_cable_stack`: cables, their
  classes and their combinations along the stack of two families of bands in a thickened surface.
-/

open scoped Manifold ContDiff
open Polynomial Set

namespace Skein

section Cable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [TopologicalSpace M] in
/-- The union of the parallel strips of a family of bands is empty exactly when all
multiplicities are zero. -/
theorem setOf_strip_eq_empty_iff {n : ℕ} (b : Fin n → ℝ × ℝ → M) (k : Fin n → ℕ) :
    {x | ∃ i s t, (∃ j : ℕ, j < k i ∧ |t - stripCentre (k i) j| ≤ stripWidth (k i)) ∧
        b i (s, t) = x} = (∅ : Set M) ↔ ∀ i, k i = 0 := by
  constructor
  · intro h i
    by_contra hi
    have hk : 0 < k i := Nat.pos_of_ne_zero hi
    have hmem : b i (0, stripCentre (k i) 0) ∈ {x | ∃ i s t,
        (∃ j : ℕ, j < k i ∧ |t - stripCentre (k i) j| ≤ stripWidth (k i)) ∧ b i (s, t) = x} :=
      ⟨i, 0, stripCentre (k i) 0,
        ⟨0, hk, by rw [sub_self, abs_zero]; exact (stripWidth_pos hk).le⟩, rfl⟩
    rw [h] at hmem
    exact hmem
  · intro h
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨i, s, t, ⟨j, hj, -⟩, -⟩
    rw [h i] at hj
    exact Nat.not_lt_zero j hj

/-- The parallel cable of a family of bands is the empty link exactly when all multiplicities
are zero. -/
theorem cable_eq_empty_iff [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (k : Fin n → ℕ) : cable I b k = ∅ ↔ k = 0 := by
  rw [← SetLike.coe_injective.eq_iff, coe_cable hb k, FramedLink.coe_empty, funext_iff]
  exact setOf_strip_eq_empty_iff b k

end Cable

section ThreadSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommSemiring R]
  {M : Type*} [AddCommMonoid M] [Module R M]

/-- If `g` vanishes away from one multi-degree `k₀`, the sum `threadSum P g` is its term at
`k₀`. -/
theorem threadSum_ite_eq (P : ι → R[X]) (k₀ : ι → ℕ) (m : M) :
    threadSum P (fun k => if k = k₀ then m else 0) = (∏ i, (P i).coeff (k₀ i)) • m := by
  rw [threadSum_eq_sum_of_subset P _ (fun i => insert (k₀ i) (P i).support)
    fun i => Finset.subset_insert _ _]
  simp only [smul_ite, smul_zero]
  rw [Finset.sum_ite_eq', if_pos (Fintype.mem_piFinset.2 fun i => Finset.mem_insert_self _ _)]

/-- Reindexing the components in `threadSum` by a bijection. -/
theorem threadSum_comp_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (P : ι' → R[X])
    (g : (ι → ℕ) → M) :
    threadSum (fun i => P (e i)) g = threadSum P fun k' => g fun i => k' (e i) := by
  unfold threadSum
  refine Finset.sum_bij' (fun k _ => fun j => k (e.symm j)) (fun k' _ => fun i => k' (e i))
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Fintype.mem_piFinset] at hk ⊢
    intro j
    have := hk (e.symm j)
    simpa using this
  · intro k' hk'
    rw [Fintype.mem_piFinset] at hk' ⊢
    exact fun i => hk' (e i)
  · intro k _
    funext i
    simp
  · intro k' _
    funext j
    simp
  · intro k _
    have h1 : (fun i => k (e.symm (e i))) = k := by
      funext i
      simp
    have h2 : ∏ i, (P (e i)).coeff (k i) = ∏ j, (P j).coeff (k (e.symm j)) := by
      rw [← Equiv.prod_comp e fun j => (P j).coeff (k (e.symm j))]
      simp
    show (∏ i, (P (e i)).coeff (k i)) • g k =
      (∏ j, (P j).coeff (k (e.symm j))) • g fun i => k (e.symm (e i))
    rw [h1, h2]

/-- The sum `threadSum` over two families of components put together, of the product of a
function of the multi-degrees of the first family and a function of those of the second, is the
product of the two sums. -/
theorem threadSum_append_mul {B : Type*} [Semiring B] [Algebra R B] {m n : ℕ}
    (P : Fin m → R[X]) (Q : Fin n → R[X]) (g₁ : (Fin m → ℕ) → B) (g₂ : (Fin n → ℕ) → B) :
    threadSum (Fin.append P Q)
        (fun k => g₁ (fun i => k (Fin.castAdd n i)) * g₂ fun j => k (Fin.natAdd m j)) =
      threadSum P g₁ * threadSum Q g₂ := by
  unfold threadSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun k _ => (fun i => k (Fin.castAdd n i), fun j => k (Fin.natAdd m j)))
    (fun kk _ => Fin.append kk.1 kk.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Fintype.mem_piFinset] at hk
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simpa using hk (Fin.castAdd n i)
    · simpa using hk (Fin.natAdd m j)
  · rintro ⟨k₁, k₂⟩ hk
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hk
    rw [Fintype.mem_piFinset]
    intro i
    induction i using Fin.addCases with
    | left i => simpa using hk.1 i
    | right j => simpa using hk.2 j
  · intro k _
    funext i
    induction i using Fin.addCases with
    | left i => simp
    | right j => simp
  · rintro ⟨k₁, k₂⟩ _
    simp
  · intro k _
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [smul_mul_smul_comm]

end ThreadSum

namespace SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- The coefficient of the empty link, for `A ^ 4 = -1`, of the class of a parallel cable of a
family of bands: it is `1` when all multiplicities are zero and `0` otherwise. -/
theorem emptyIndicator_mk_cable [T2Space M] (hA : (A : R) ^ 4 = -1) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (k : Fin n → ℕ) :
    emptyIndicator o R A hA (mk o R A (cable I b k)) = if k = 0 then 1 else 0 := by
  rw [emptyIndicator_mk]
  refine if_congr ?_ rfl rfl
  rw [← cable_eq_empty_iff hb k, ← FramedLink.coe_empty (I := I) (M := M)]
  exact SetLike.coe_injective.eq_iff

/-- The coefficient of the empty link, for `A ^ 4 = -1`, of the sum over all multi-degrees `k`
of the classes of the parallel cables of a family of bands, weighted by the coefficients of
polynomials `P i`: it is the product of the constant terms of the `P i`. -/
theorem emptyIndicator_threadSum_cable [T2Space M] (hA : (A : R) ^ 4 = -1) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (P : Fin n → R[X]) :
    emptyIndicator o R A hA (threadSum P fun k => mk o R A (cable I b k)) =
      ∏ i, (P i).coeff 0 := by
  rw [map_threadSum]
  simp only [emptyIndicator_mk_cable o R A hA hb]
  rw [threadSum_ite_eq, smul_eq_mul, mul_one]
  rfl

end SkeinModule

/-! ### The classes of cables do not depend on the parametrisation of the bands -/

section Invariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R] (o : Manifold.Orientation I M) (A : Rˣ)

/-- The class of the parallel cable in the skein module does not depend on the placement of the
parallel strips: it is the class of the framed link made, for every `i`, of any `k i` sub-bands
of the `i`-th band over disjoint intervals `[u i j, v i j]`, `j < k i`, inside `[-1, 1]`, listed
in increasing order. -/
theorem mk_cable_eq_of_placement [T2Space M] {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (k : Fin n → ℕ) (u v : Fin n → ℕ → ℝ) (huv : ∀ i, ∀ j < k i, u i j < v i j)
    (hlo : ∀ i, ∀ j < k i, -1 ≤ u i j) (hhi : ∀ i, ∀ j < k i, v i j ≤ 1)
    (hord : ∀ i, ∀ j' < k i, ∀ j < j', v i j < u i j') (L : FramedLink I M)
    (hL : (L : Set M) =
      ⋃ i, b i '' (Set.univ ×ˢ ⋃ j ∈ Finset.range (k i), Set.Icc (u i j) (v i j))) :
    SkeinModule.mk o R A (cable I b k) = SkeinModule.mk o R A L :=
  SkeinModule.mk_eq_of_isotopic o R A
    (FramedLink.cable_bandIsotopic hb k u v huv hlo hhi hord L hL).isotopic

variable [T2Space M]

/-- **The classes of the cables depend only on the framed link.**  If two families of bands in a
Hausdorff manifold sweep out the same set, there is a bijection between their bands, matching
the bands which are the same subsets, such that the parallel cables of the two families have the
same class in the skein module whenever matching bands are taken the same number of times. -/
theorem exists_equiv_mk_cable_eq {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hb' : IsBandFamily I b') (h : bandSet b = bandSet b') :
    ∃ e : Fin n ≃ Fin n', (∀ i, band b i = band b' (e i)) ∧
      ∀ k : Fin n' → ℕ, SkeinModule.mk o R A (cable I b' k) =
        SkeinModule.mk o R A (cable I b fun i => k (e i)) := by
  obtain ⟨e, he, hk⟩ := FramedLink.exists_equiv_isotopic_cable hb hb' h
  exact ⟨e, he, fun k => SkeinModule.mk_eq_of_isotopic o R A (hk k)⟩

/-- **Combinations of classes of cables depend only on the framed link.**  If two families of
bands in a Hausdorff manifold sweep out the same set, there is a bijection between their bands,
matching the bands which are the same subsets, such that the combination of the classes of the
cables of the second family weighted by the coefficients of polynomials is the combination for
the first family with the matching polynomials. -/
theorem exists_equiv_threadSum_mk_cable_eq {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') :
    ∃ e : Fin n ≃ Fin n', (∀ i, band b i = band b' (e i)) ∧
      ∀ P : Fin n' → R[X], (threadSum P fun k => SkeinModule.mk o R A (cable I b' k)) =
        threadSum (fun i => P (e i)) fun k => SkeinModule.mk o R A (cable I b k) := by
  obtain ⟨e, he, hk⟩ := exists_equiv_mk_cable_eq o A hb hb' h
  refine ⟨e, he, fun P => ?_⟩
  rw [threadSum_comp_equiv]
  simp only [hk]

/-- If two families of bands in a Hausdorff manifold sweep out the same set, the combinations of
the classes of their cables weighted by the coefficients of one polynomial, taken for every
band, are the same element of the skein module. -/
theorem threadSum_const_mk_cable_eq {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') (p : R[X]) :
    (threadSum (fun _ => p) fun k => SkeinModule.mk o R A (cable I b' k)) =
      threadSum (fun _ => p) fun k => SkeinModule.mk o R A (cable I b k) := by
  obtain ⟨e, -, he⟩ := exists_equiv_threadSum_mk_cable_eq o A hb hb' h
  exact he fun _ => p

end Invariance

/-! ### Cables of a stack in a thickened surface -/

section Stack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- **The cable of a stack is the stack of the cables.**  For two families of bands in a
thickened surface, the parallel cable of the family made of the first pushed up and the second
pushed down is the first cable stacked above the second, with the multiplicities of the two
families. -/
theorem cable_stack [T2Space F] [IsManifold I ∞ F] {n n' : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    {b' : Fin n' → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b')
    (k : Fin (n + n') → ℕ) :
    cable (I.prod 𝓘(ℝ, ℝ)) (Fin.append (fun i p => ((b i p).1, Height.up (b i p).2))
        fun i p => ((b' i p).1, Height.down (b' i p).2)) k =
      (cable (I.prod 𝓘(ℝ, ℝ)) b fun i => k (Fin.castAdd n' i)).stack
        (cable (I.prod 𝓘(ℝ, ℝ)) b' fun j => k (Fin.natAdd n j)) := by
  refine FramedLink.ext ?_
  rw [coe_cable_eq_bandSet_cableBands (hb.stack hb'), FramedLink.coe_stack,
    coe_cable_eq_bandSet_cableBands hb, coe_cable_eq_bandSet_cableBands hb',
    bandSet_cableBands_append]
  exact congrArg₂ _ (bandSet_cableBands_comp (Prod.map id Height.up) b _)
    (bandSet_cableBands_comp (Prod.map id Height.down) b' _)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] (o : Manifold.Orientation I F)
  {R : Type*} [CommRing R] (A : Rˣ)

/-- The class of the cable of a stack of two families of bands in a thickened surface is the
product, in the skein algebra, of the classes of the cables of the two families. -/
theorem mk_cable_stack [T2Space F] {n n' : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    {b' : Fin n' → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b')
    (k : Fin (n + n') → ℕ) :
    SkeinModule.mk (thickenedOrientation o) R A
        (cable (I.prod 𝓘(ℝ, ℝ)) (Fin.append (fun i p => ((b i p).1, Height.up (b i p).2))
          fun i p => ((b' i p).1, Height.down (b' i p).2)) k) =
      SkeinModule.mk (thickenedOrientation o) R A
          (cable (I.prod 𝓘(ℝ, ℝ)) b fun i => k (Fin.castAdd n' i)) *
        SkeinModule.mk (thickenedOrientation o) R A
          (cable (I.prod 𝓘(ℝ, ℝ)) b' fun j => k (Fin.natAdd n j)) := by
  rw [cable_stack hb hb', SkeinAlgebra.mk_mul_mk]

/-- **Combinations along a stack are products.**  For two families of bands in a thickened
surface, the combination of the classes of the cables of the stacked family, weighted by the
coefficients of polynomials `P i` for the first family and `Q j` for the second, is the product
in the skein algebra of the combinations for the two families. -/
theorem threadSum_mk_cable_stack [T2Space F] {n n' : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    {b' : Fin n' → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b') (P : Fin n → R[X]) (Q : Fin n' → R[X]) :
    (threadSum (Fin.append P Q) fun k => SkeinModule.mk (thickenedOrientation o) R A
        (cable (I.prod 𝓘(ℝ, ℝ)) (Fin.append (fun i p => ((b i p).1, Height.up (b i p).2))
          fun i p => ((b' i p).1, Height.down (b' i p).2)) k)) =
      (threadSum P fun k => SkeinModule.mk (thickenedOrientation o) R A
          (cable (I.prod 𝓘(ℝ, ℝ)) b k)) *
        threadSum Q fun k => SkeinModule.mk (thickenedOrientation o) R A
          (cable (I.prod 𝓘(ℝ, ℝ)) b' k) := by
  rw [← threadSum_append_mul]
  simp only [mk_cable_stack o A hb hb']

end Stack

end Skein
