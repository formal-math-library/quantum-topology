/-
Composites of operators on vertex series act on Laurent series as composites of their images.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.BoundedSymmetric
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.PolynomialFlow
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFunctional
import Canon.Lemmas.QuantisationTheory.BVBFV.FormalImageClosure

/-!
# Operators that raise the order with the vertices

An operator on vertex series that keeps the symmetric functionals, is a combination of values up to
each vertex number and raises the order by the vertices is triangular, so the image of a composite
of two such operators is the composite of their images.

## Main definitions

* `QuantisationTheory.BVBFV.IsVertexRaising`: such operators.

## Main results

* `QuantisationTheory.BVBFV.IsVertexRaising.isFormalImage_comp`: the image of a composite.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {G : GaugeData n M N}

/-- An operator on vertex series that keeps the symmetric functionals, is a combination of values
on them up to each vertex number, moves the powers of `ħ` boundedly at each list and vertex number,
and raises the order by `r` and the vertices. -/
structure IsVertexRaising (r : ℤ)
    (T : (List (G.variables ι).Point → StateRing) → List (G.variables ι).Point → StateRing) :
    Prop where
  mem : ∀ f, IsSymmetricFunctional f → IsSymmetricFunctional (T f)
  combinations : ∀ (K : ℕ) (l : List (G.variables ι).Point),
    ∃ q : List (StateRing × List (G.variables ι).Point), ∀ f, IsSymmetricFunctional f →
      AgreeUpTo K (T f l) (listKernelValue q f)
  range : ∀ (j : ℕ) (l : List (G.variables ι).Point), ∃ R : ℤ,
    ∀ F ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg, ∀ a e : ℤ,
      (PowerSeries.coeff j (T (orderPart F a) l)).coeff e ≠ 0 → |e - a| ≤ R
  raise : ∀ F ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg, ∀ c,
    HasOrderAtLeast listWeight c F → ∀ (a : ℤ) (j : ℕ) l (e : ℤ),
      (PowerSeries.coeff j (T (orderPart F a) l)).coeff e ≠ 0 → c + j + r ≤ 2 * e + listWeight l

/-- The part of vertex number `k` and order `b` of a functional. -/
def monomialPart (k : ℕ) (b : ℤ) (g : List (G.variables ι).Point → StateRing) :
    List (G.variables ι).Point → StateRing :=
  fun m => constantCoefficient ((PowerSeries.coeff k (g m)).coeff b) b

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- Such a part is symmetric. -/
theorem isSymmetricFunctional_monomialPart {g : List (G.variables ι).Point → StateRing}
    (hg : IsSymmetricFunctional g) (k : ℕ) (b : ℤ) :
    IsSymmetricFunctional (monomialPart k b g) := by
  let φ : StateRing →ₗ[ℝ] StateRing :=
    { toFun := fun x => constantCoefficient ((PowerSeries.coeff k x).coeff b) b
      map_add' := fun x y => by simp [constantCoefficient, hbarMonomial, add_mul]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, PowerSeries.coeff_smul, AddMonoidAlgebra.coeff_smul]
        ext1 i
        rcases eq_or_ne i 0 with rfl | hi
        · simp [constantCoefficient, PowerSeries.coeff_C, hbarMonomial, -map_mul,
            ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.smul_single]
        · simp [constantCoefficient, PowerSeries.coeff_C, hbarMonomial, hi] }
  exact hg.comp φ

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- The part is the order `b` of a functional with Laurent series as values. -/
theorem orderPart_monomialPart (k : ℕ) (b : ℤ) (g : List (G.variables ι).Point → StateRing) :
    orderPart (fun m => HahnSeries.single b ((PowerSeries.coeff k (g m)).coeff b)) b =
      monomialPart k b g := by
  funext m
  simp [orderPart, monomialPart]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- The order `b` of the part of vertex number `k` is formal and symmetric in the letters. -/
theorem singleOrder_mem {g : List (G.variables ι).Point → StateRing}
    (hg : IsSymmetricFunctional g) (k : ℕ) (b : ℤ) :
    (fun m => HahnSeries.single b ((PowerSeries.coeff k (g m)).coeff b) :
        List (G.variables ι).Point → LaurentSeries ℂ) ∈
      formalFunctionals (G.variables ι) (LaurentSeries ℂ) ∧
      IsLetterSymmetric (aPart := G.aPart) (deg := G.deg)
        fun m : List (G.variables ι).Point =>
          HahnSeries.single b ((PowerSeries.coeff k (g m)).coeff b) := by
  have hu : ∀ (u : ℤˣ) (x : StateRing),
      HahnSeries.single b ((PowerSeries.coeff k (((u : ℤ) : StateRing) * x)).coeff b) =
        ((u : ℤ) : LaurentSeries ℂ) * HahnSeries.single b ((PowerSeries.coeff k x).coeff b) := by
    intro u x
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [HahnSeries.single_neg]
  refine ⟨⟨fun pre post i v v' => ?_, fun pre post i w v => ?_, fun pre post x y => ?_⟩,
    fun pre post inA u v x y q α => ?_⟩
  · simp [hg.1.1 pre post i v v']
  · ext e
    simp only [hg.1.2.1 pre post i w v]
    rw [coeff_real_smul]
    by_cases he : e = b
    · subst he
      simp [Complex.real_smul]
    · simp [HahnSeries.coeff_single_of_ne he]
  · simp only [hg.1.2.2 pre post x y, koszulSign]
    exact hu _ _
  · simp only [hg.2 pre post inA u v x y q α, koszulSign]
    exact hu _ _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- The order `b` of a part has the bound of that part. -/
theorem hasOrderAtLeast_singleOrder {g : List (G.variables ι).Point → StateRing} {k : ℕ} {b c : ℤ}
    (h : ∀ m e, (PowerSeries.coeff k (g m)).coeff e ≠ 0 → c ≤ 2 * e + listWeight m) :
    HasOrderAtLeast listWeight c fun m : List (G.variables ι).Point =>
      HahnSeries.single b ((PowerSeries.coeff k (g m)).coeff b) := fun m e he => by
  by_cases heb : e = b
  · subst heb
    by_contra hne
    rw [HahnSeries.coeff_single_same] at hne
    have := h m e hne
    omega
  · exact HahnSeries.coeff_single_of_ne heb

namespace IsVertexRaising

variable {r s : ℤ}
  {T S : (List (G.variables ι).Point → StateRing) → List (G.variables ι).Point → StateRing}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- A coefficient of the operator is additive on functionals that agree where it reads them. -/
theorem coeff_eq_sum {j : ℕ} {l : List (G.variables ι).Point}
    {q : List (StateRing × List (G.variables ι).Point)}
    (hq : ∀ f, IsSymmetricFunctional f → AgreeUpTo j (T f l) (listKernelValue q f))
    {β : Type*} (A : Finset β) {f : List (G.variables ι).Point → StateRing}
    {h : β → List (G.variables ι).Point → StateRing} (hf : IsSymmetricFunctional f)
    (hh : ∀ x ∈ A, IsSymmetricFunctional (h x)) (he : ∀ x ∈ q, f x.2 = ∑ y ∈ A, h y x.2) :
    PowerSeries.coeff j (T f l) = ∑ y ∈ A, PowerSeries.coeff j (T (h y) l) := by
  rw [hq f hf j le_rfl, listKernelValue_congr (g := fun m => ∑ y ∈ A, h y m) he,
    Finset.sum_congr rfl fun y hy => hq _ (hh y hy) j le_rfl, ← map_sum]
  refine congrArg _ ?_
  clear hq he
  induction q with
  | nil => simp
  | cons x q ih => simp [listKernelValue, Finset.mul_sum, Finset.sum_add_distrib] at ih ⊢; rw [ih]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- **An operator distributes over the vertex numbers of its argument.** -/
theorem coeff_eq_sum_antidiagonal (hT : IsVertexRaising r T)
    {g : List (G.variables ι).Point → StateRing} (hg : IsSymmetricFunctional g) (K : ℕ)
    (l : List (G.variables ι).Point) :
    ∃ B₀ : Finset ℤ, ∀ B : Finset ℤ, B₀ ⊆ B → PowerSeries.coeff K (T g l) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K, ∑ b ∈ B,
        PowerSeries.coeff p.1 (T (monomialPart p.2 b g) l) := by
  classical
  obtain ⟨q, hq⟩ := hT.combinations K l
  refine ⟨q.toFinset.biUnion fun x => (Finset.range (K + 1)).biUnion fun k =>
    (PowerSeries.coeff k (g x.2)).coeff.support, fun B hB => ?_⟩
  let hC : ∀ k, IsSymmetricFunctional fun m => PowerSeries.C (PowerSeries.coeff k (g m)) :=
    fun k => hg.comp
      { toFun := fun f => PowerSeries.C (PowerSeries.coeff k f)
        map_add' := fun f f' => by simp
        map_smul' := fun c f => by
          ext i
          simp [PowerSeries.coeff_C, apply_ite] }
  have hsplit : PowerSeries.coeff K (listKernelValue q g) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K, PowerSeries.coeff p.1
        (listKernelValue q fun m => PowerSeries.C (PowerSeries.coeff p.2 (g m))) := by
    clear hq hB
    induction q with
    | nil => simp
    | cons x q ih =>
      simp only [listKernelValue, List.map_cons, List.sum_cons, map_add, Finset.sum_add_distrib,
        PowerSeries.coeff_mul_C] at ih ⊢
      rw [ih, PowerSeries.coeff_mul]
  rw [hq g hg K le_rfl, hsplit]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hle : p.1 ≤ K ∧ p.2 ≤ K := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    omega
  rw [← hq _ (hC p.2) p.1 hle.1]
  refine coeff_eq_sum (q := q) (fun f hf i hi => hq f hf i (hi.trans hle.1)) B (hC p.2)
    (fun b _ => isSymmetricFunctional_monomialPart hg p.2 b) fun x hx => ?_
  refine PowerSeries.ext fun i => ?_
  simp only [monomialPart, constantCoefficient, map_sum, PowerSeries.coeff_C]
  split_ifs with hi
  · refine LaurentPolynomial.ext fun e => ?_
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, hbarMonomial,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with he
    · rfl
    · by_contra hne
      exact he (hB (Finset.mem_biUnion.2 ⟨x, List.mem_toFinset.2 hx, Finset.mem_biUnion.2
        ⟨p.2, Finset.mem_range.2 (Nat.lt_succ_of_le hle.2), Finsupp.mem_support_iff.2 hne⟩⟩))
  · simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- **The image of a composite is the composite of the images.** -/
theorem isFormalImage_comp (hT : IsVertexRaising r T) (hS : IsVertexRaising s S)
    {F F₁ F₂ : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg)
    (hF₁ : F₁ ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg)
    (hS₁ : IsFormalImage S F F₁) (hT₂ : IsFormalImage T F₁ F₂) :
    IsFormalImage (fun f => T (S f)) F F₂ := by
  classical
  obtain ⟨⟨hform, c, hc⟩, hlet⟩ := hF
  have hFR : F ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg := ⟨⟨hform, c, hc⟩, hlet⟩
  have hg : ∀ a, IsSymmetricFunctional (S (orderPart F a)) := fun a =>
    hS.mem _ (isSymmetricFunctional_orderPart hform hlet a)
  -- the part of one vertex number and order of the first image
  have hbound : ∀ (a b : ℤ) (k j : ℕ) (l : List (G.variables ι).Point) (e : ℤ),
      (PowerSeries.coeff j (T (monomialPart k b (S (orderPart F a))) l)).coeff e ≠ 0 →
        c + k + s + j + r ≤ 2 * e + listWeight l := by
    intro a b k j l e hne
    rw [← orderPart_monomialPart] at hne
    refine hT.raise _ ⟨⟨?_, c + k + s, ?_⟩, ?_⟩ (c + k + s) ?_ b j l e hne
    all_goals first
      | exact (singleOrder_mem (hg a) k b).1
      | exact (singleOrder_mem (hg a) k b).2
      | exact hasOrderAtLeast_singleOrder fun m e hm => by
          by_contra hlt
          have := hS.raise F hFR c hc a k m e hm
          omega
  have hrange : ∀ (j : ℕ) (l : List (G.variables ι).Point), ∃ R : ℤ, ∀ (a b : ℤ) (k : ℕ) (e : ℤ),
      (PowerSeries.coeff j (T (monomialPart k b (S (orderPart F a))) l)).coeff e ≠ 0 →
        |e - b| ≤ R := by
    intro j l
    obtain ⟨R, hR⟩ := hT.range j l
    refine ⟨R, fun a b k e hne => hR _ ⟨⟨?_, c + k + s, ?_⟩, ?_⟩ b e
      (by rwa [orderPart_monomialPart])⟩
    all_goals first
      | exact (singleOrder_mem (hg a) k b).1
      | exact (singleOrder_mem (hg a) k b).2
      | exact hasOrderAtLeast_singleOrder fun m e hm => by
          by_contra hlt
          have := hS.raise F hFR c hc a k m e hm
          omega
  intro l e
  set X : ℤ → ℕ → ℤ → ℕ → ℂ := fun a k b j =>
    (PowerSeries.coeff j (T (monomialPart k b (S (orderPart F a))) l)).coeff e with hX
  set J := (2 * e + listWeight l - c - r - s).toNat
  choose R hR using hrange
  set B : Finset ℤ := (Finset.range (J + 1)).biUnion fun j => Finset.Icc (e - R j l) (e + R j l)
  choose q hq using fun j => hT.combinations j l
  choose RS hRS using hS.range
  have hwit : ∀ a k b j, X a k b j ≠ 0 → ∃ x ∈ q j,
      (PowerSeries.coeff k (S (orderPart F a) x.2)).coeff b ≠ 0 := by
    intro a k b j hne
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    refine hne ?_
    have h0 := coeff_eq_sum (hq j) (∅ : Finset ℕ)
      (isSymmetricFunctional_monomialPart (hg a) k b) (h := fun _ => 0) (by simp)
      fun x hx => by simp [monomialPart, h x hx, constantCoefficient, hbarMonomial]
    simp only [hX, h0, Finset.sum_empty]
    rfl
  set A : Finset ℤ := (Finset.range (J + 1)).biUnion fun j => (q j).toFinset.biUnion fun x =>
    (Finset.range (J + 1)).biUnion fun k => B.biUnion fun b =>
      Finset.Icc (b - RS k x.2) (b + RS k x.2)
  have hsupp : ∀ a k b j, X a k b j ≠ 0 →
      k + j ≤ J ∧ b ∈ B ∧ a ∈ A := by
    intro a k b j hne
    have h := hbound a b k j l e hne
    have hJ : k + j ≤ J := by omega
    have hb : b ∈ B := Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega), Finset.mem_Icc.2
      (by have := abs_le.1 (hR j l a b k e hne); constructor <;> omega)⟩
    obtain ⟨x, hx, hx'⟩ := hwit a k b j hne
    have hab := abs_le.1 (hRS k x.2 F hFR a b hx')
    exact ⟨hJ, hb, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega), Finset.mem_biUnion.2
      ⟨x, List.mem_toFinset.2 hx, Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 (by omega),
        Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩⟩⟩⟩⟩
  -- the composite
  have hcomp : ∀ a K, (PowerSeries.coeff K (T (S (orderPart F a)) l)).coeff e =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K, ∑ b ∈ B, X a p.2 b p.1 := by
    intro a K
    obtain ⟨B₀, hB₀⟩ := hT.coeff_eq_sum_antidiagonal (hg a) K l
    rw [hB₀ (B₀ ∪ B) Finset.subset_union_left]
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun p _ => (Finset.sum_subset Finset.subset_union_right
      fun b _ hb => ?_).symm
    by_contra hne
    exact hb (hsupp a p.2 b p.1 hne).2.1
  -- the composite of the images
  have himage : ∀ b j, (PowerSeries.coeff j (T (orderPart F₁ b) l)).coeff e =
      ∑ a ∈ A, ∑ k ∈ Finset.range (J + 1), X a k b j := by
    intro b j
    set Q : Finset (ℤ × ℕ) := (A ×ˢ Finset.range (J + 1)) ∪
      (q j).toFinset.biUnion fun x => (hS₁ x.2 b).1.toFinset
    have hsum := coeff_eq_sum (hq j) Q
      (isSymmetricFunctional_orderPart hF₁.1.1 hF₁.2 b)
      (h := fun x : ℤ × ℕ => monomialPart x.2 b (S (orderPart F x.1)))
      (fun x _ => isSymmetricFunctional_monomialPart (hg x.1) x.2 b) fun x hx => by
        simp only [orderPart, monomialPart]
        rw [(hS₁ x.2 b).2, finsum_eq_finsetSum_of_support_subset (s := Q) _ fun p hp =>
          Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2
            ⟨x, List.mem_toFinset.2 hx, (hS₁ x.2 b).1.mem_toFinset.2 hp⟩))]
        simp [constantCoefficient, hbarMonomial, Finset.sum_mul, map_sum]
    rw [hsum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, ← Finset.sum_product']
    refine (Finset.sum_subset Finset.subset_union_left fun x _ hx => ?_).symm
    by_contra hne
    obtain ⟨h1, -, h3⟩ := hsupp x.1 x.2 b j hne
    exact hx (Finset.mem_product.2 ⟨h3, Finset.mem_range.2 (by omega)⟩)
  refine ⟨(A ×ˢ Finset.range (J + 1)).finite_toSet.subset fun p hp => ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, hcomp] at hp
    obtain ⟨y, hy, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    obtain ⟨b, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    obtain ⟨h1, -, h3⟩ := hsupp p.1 y.2 b y.1 hp
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨h3, Finset.mem_range.2 (by omega)⟩)
  rw [(hT₂ l e).2, finsum_eq_finsetSum_of_support_subset (s := B ×ˢ Finset.range (J + 1)) _
      fun x hx => ?_,
    finsum_eq_finsetSum_of_support_subset (s := A ×ˢ Finset.range (J + 1)) _ fun p hp => ?_,
    Finset.sum_congr rfl fun (x : ℤ × ℕ) _ => himage x.1 x.2,
    Finset.sum_congr rfl fun (p : ℤ × ℕ) _ => hcomp p.1 p.2, Finset.sum_product,
    Finset.sum_product]
  · -- reordering
    have hre : ∀ a b, ∑ K ∈ Finset.range (J + 1),
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K, X a p.2 b p.1 =
          ∑ j ∈ Finset.range (J + 1), ∑ k ∈ Finset.range (J + 1), X a k b j := by
      intro a b
      rw [Finset.sum_sigma', ← Finset.sum_product']
      refine Finset.sum_bij_ne_zero (fun x _ _ => x.2) (fun x hx hne => ?_)
        (fun x hx _ y hy _ e' => ?_)
        (fun y hy hne => ⟨⟨y.1 + y.2, y⟩, ?_, hne, rfl⟩) fun x _ _ => rfl
      · have := (hsupp _ _ _ _ hne).1
        exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
      · have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_sigma.1 hx).2
        have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_sigma.1 hy).2
        obtain ⟨K, p⟩ := x
        obtain ⟨K', p'⟩ := y
        subst e'
        obtain rfl : K = K' := h1.symm.trans h2
        rfl
      · have := (hsupp _ _ _ _ hne).1
        exact Finset.mem_sigma.2 ⟨Finset.mem_range.2 (show y.1 + y.2 < J + 1 by omega),
          Finset.HasAntidiagonal.mem_antidiagonal.2 rfl⟩
    calc ∑ b ∈ B, ∑ j ∈ Finset.range (J + 1), ∑ a ∈ A, ∑ k ∈ Finset.range (J + 1), X a k b j
        = ∑ b ∈ B, ∑ a ∈ A, ∑ K ∈ Finset.range (J + 1),
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K, X a p.2 b p.1 :=
          Finset.sum_congr rfl fun b _ => (Finset.sum_comm).trans
            (Finset.sum_congr rfl fun a _ => (hre a b).symm)
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
            (Finset.sum_congr rfl fun K _ => Finset.sum_comm)
  · simp only [Function.mem_support, hcomp] at hp
    obtain ⟨y, hy, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    obtain ⟨b, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    obtain ⟨h1, -, h3⟩ := hsupp p.1 y.2 b y.1 hp
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨h3, Finset.mem_range.2 (by omega)⟩)
  · simp only [Function.mem_support, himage] at hx
    obtain ⟨a, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨k, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨h1, h2, -⟩ := hsupp a k x.1 x.2 hx
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨h2, Finset.mem_range.2 (by omega)⟩)

end IsVertexRaising

end QuantisationTheory.BVBFV
