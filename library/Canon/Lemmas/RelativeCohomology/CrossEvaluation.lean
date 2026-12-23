/-
Values of relative cocycles of a product on the cross product of a cycle and a relative cycle.
-/
import Canon.Lemmas.RelativeCohomology.CrossChain
import Canon.Lemmas.RelativeCohomology.CupCommMixed
import Canon.Lemmas.RelativeCohomology.EvalChain

/-!
# The cross product of a cycle and a relative cycle

Let `c` be a chain of `X` which is a cycle with coefficients in `R`, and let `z` be a chain of `Y`
whose boundary is carried by `B`.  The value on the cross product of `c` and `z` is a linear
function of the classes of the pair `(X × Y, X × B)`.  On the product of a class of `X` and a class
of `(Y, B)` it is the product of the values on `c` and on `z` if the degrees agree, and zero
otherwise.

## Main results

* `AlgebraicTopology.linearCombination_crossChain_eq_zero`: relative coboundaries have value zero.
* `AlgebraicTopology.linearCombination_cochainCup_crossChain`: the value of a product.
* `AlgebraicTopology.linearCombination_cochainCup_crossChain_of_ne`: it vanishes in other degrees.
* `AlgebraicTopology.linearCombination_cochainCup_crossChain_of_sum`: the value of the product of a
  class `w` of `X` and a class with value one on every copy of `z` is the value of `w` on `c`.
-/

open CategoryTheory Simplicial
open StableMappingClass.Moduli.VertexList
open StableMappingClass.Moduli (crossChain readList readList_single pairSimplex listVertices
  singularChainPush_swap_crossChain)

universe u v

namespace AlgebraicTopology

open CrossProduct

variable {R : Type v} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {B : Set Y}

/-- A simplex of a product read in a simplex of the second factor in `B` lies over `B`. -/
theorem readList_mem_singularChainsIn {r m n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
    {τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌} (hτ : ∀ t, SingularSimplex.toMap τ t ∈ B)
    (x : List (Fin (m + 1) × Fin (n + 1)) →₀ ℤ) :
    readList r σ τ x ∈ singularChainsIn (X × Y) (Prod.snd ⁻¹' B) r := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single l a =>
    by_cases h : l.length = r + 1
    · rw [readList_single σ τ l a h]
      refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) a
      rw [pairSimplex, SingularSimplex.toMap_ofMap]
      change SingularSimplex.toMap (SingularSimplex.reindex _ τ) t ∈ B
      rw [SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
      exact hτ _
    · simp [readList, h]

/-- The cross product with a chain carried by `B` is carried by the part over `B`. -/
theorem crossChain_mem_singularChainsIn {r m n : ℕ} (c : singularChain X m)
    {z : singularChain Y n} (hz : z ∈ singularChainsIn Y B n) :
    crossChain r c z ∈ singularChainsIn (X × Y) (Prod.snd ⁻¹' B) r := by
  rw [mem_singularChainsIn_iff] at hz
  rw [crossChain, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ?_
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun τ hτ => Submodule.smul_mem _ _
    (readList_mem_singularChainsIn σ (hz τ hτ) _)

/-- The value on a cross product as a value on the first factor. -/
theorem linearCombination_crossChain_left {r m n : ℕ} (φ : singularCochain (X × Y) R r)
    (c : singularChain X m) (z : singularChain Y n) :
    Finsupp.linearCombination ℤ φ (crossChain r c z) =
      Finsupp.linearCombination ℤ (fun σ =>
        Finsupp.linearCombination ℤ φ (crossChain r (Finsupp.single σ 1) z)) c := by
  simp only [crossChain, Finsupp.linearCombination_single, one_smul]
  rw [Finsupp.apply_linearCombination]
  rfl

/-- The cross product of a point and a chain is the copy of the chain over the point. -/
theorem crossChain_single_zero {n : ℕ} (x : X) (z : singularChain Y n) :
    crossChain n (Finsupp.single (SingularSimplex.const x 0) 1 : singularChain X 0) z =
      singularChainPush n (⟨fun y => (x, y), by fun_prop⟩ : C(Y, X × Y)) z := by
  rw [crossChain, Finsupp.linearCombination_single, one_smul]
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' hz hz' => rw [map_add, hz, hz', map_add]
  | single τ a =>
    rw [Finsupp.linearCombination_single, singularChainPush_single]
    have hl : (List.map (fun y => ((0 : Fin 1), y)) (List.finRange (n + 1))).length = n + 1 := by
      simp
    have hsh : ∀ (i : Fin (n + 1)) l, shuffle [(0 : Fin 1)] (i :: l) =
        Finsupp.single ((i :: l).map (fun y => ((0 : Fin 1), y))) 1 := fun i l => by
      induction l generalizing i with
      | nil => simp [shuffle, pointTerm, consChain_single]
      | cons y l ih => simp [shuffle, pointTerm, ih y, consChain_single]
    rw [show List.finRange (0 + 1) = [(0 : Fin 1)] from rfl, List.finRange_succ (n := n), hsh,
      ← List.finRange_succ, readList_single _ _ _ _ hl, Finsupp.smul_single_one]
    congr 1
    refine SingularSimplex.ext_toMap fun t => ?_
    rw [toMap_singularSimplexMap, pairSimplex, SingularSimplex.toMap_ofMap]
    have e : Prod.snd ∘ listVertices _ hl = id := funext fun i => by simp [listVertices]
    rw [e, SingularSimplex.reindex_id]
    refine Prod.ext ?_ rfl
    change SingularSimplex.toMap (SingularSimplex.reindex _ _) t = x
    rw [SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
    rfl

variable {m n : ℕ} {c : singularChain X m}
  (hc : ∀ θ : singularCochain X R (m - 1),
    Finsupp.linearCombination ℤ θ (singularChainBoundary X m c) = 0)
  {z : singularChain Y n} (hz : singularChainBoundary Y n z ∈ singularChainsIn Y B (n - 1))

include hc hz

/-- **A relative coboundary vanishes on the cross product of a cycle and a relative cycle.** -/
theorem linearCombination_crossChain_eq_zero {r : ℕ} (hr : m + n = r)
    {φ : singularCochain (X × Y) R r}
    (hφ : φ ∈ relativeCoboundaries R (X × Y) R (Prod.snd ⁻¹' B) r) :
    Finsupp.linearCombination ℤ φ (crossChain r c z) = 0 := by
  cases r with
  | zero =>
    obtain rfl : φ = 0 := hφ
    simp
  | succ r =>
    obtain ⟨η, hη, rfl⟩ := hφ
    rw [linearCombination_singularCoboundary_eq (R := R), singularChainBoundary_crossChain hr]
    refine (map_add (Finsupp.linearCombination ℤ η) _ _).trans ?_
    rw [map_zsmul, linearCombination_crossChain_left η (singularChainBoundary X m c) z, hc,
      linearCombination_eq_zero_of_mem_relativeCochains hη
        (crossChain_mem_singularChainsIn c hz), smul_zero, add_zero]

omit hz in
/-- The values of a cocycle on a cycle form a list cocycle. -/
theorem isListCocycle_listTotal_of_forall {p : ℕ} {φ : singularCochain X R p}
    (hφ : φ ∈ singularCocyclesB R X R p) : IsListCocycle R p m (listTotal p c φ) :=
  isListCocycle_listTotal_of_boundary hφ fun t => hc fun σ => listValue p σ φ t

omit hc in
/-- The values of a relative cocycle on a relative cycle form a list cocycle. -/
theorem isListCocycle_listTotal_of_mem_relativeCocycles {q : ℕ} {ψ : singularCochain Y R q}
    (hψ : ψ ∈ relativeCocycles R Y R B q) : IsListCocycle R q n (listTotal q z ψ) := by
  refine isListCocycle_listTotal_of_boundary hψ.2 fun t => ?_
  refine linearCombination_eq_zero_of_mem_relativeCochains (R := R) (S := B)
    (mem_relativeCochains_iff_forall.2 fun τ hτ => ?_) hz
  rw [listValue]
  split_ifs with h
  · refine mem_relativeCochains_iff_forall.1 hψ.1 _ fun t => ?_
    rw [SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
    exact hτ _
  · rfl

/-- **The value of a product on the cross product of a cycle and a relative cycle**, if the degrees
agree. -/
theorem linearCombination_cochainCup_crossChain {r : ℕ} (hr : m + n = r) {φ : singularCochain X R m}
    (hφ : φ ∈ singularCocyclesB R X R m) {ψ : singularCochain Y R n}
    (hψ : ψ ∈ relativeCocycles R Y R B n) :
    Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul R R) m n r
        (singularCochainMap R R m (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) φ)
        (singularCochainMap R R n (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) ψ))
      (crossChain r c z) =
    Finsupp.linearCombination ℤ φ c * Finsupp.linearCombination ℤ ψ z := by
  refine (linearCombination_cochainCupAux_crossChain hr hr c z φ ψ).trans ?_
  rw [linearCombination_cap_shuffle le_rfl (isListCocycle_listTotal_of_forall hc hφ)
    (isListCocycle_listTotal_of_mem_relativeCocycles hz hψ), if_pos rfl, listTotal_finRange,
    listTotal_finRange]

/-- **The value of a product on the cross product of a cycle and a relative cycle vanishes** if the
degrees do not agree. -/
theorem linearCombination_cochainCup_crossChain_of_ne {p q r : ℕ} (hr : m + n = r)
    (hpq : p + q = r) (hp : p ≠ m) {φ : singularCochain X R p}
    (hφ : φ ∈ singularCocyclesB R X R p) {ψ : singularCochain Y R q}
    (hψ : ψ ∈ relativeCocycles R Y R B q) :
    Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul R R) p q r
        (singularCochainMap R R p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) φ)
        (singularCochainMap R R q (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) ψ))
      (crossChain r c z) = 0 := by
  subst hpq
  have hα := isListCocycle_listTotal_of_forall hc hφ
  have hβ := isListCocycle_listTotal_of_mem_relativeCocycles hz hψ
  rcases Nat.lt_or_ge m p with hlt | hge
  · -- exchange the factors
    have hflip : (LinearMap.mul R R).flip = LinearMap.mul R R :=
      LinearMap.ext fun x => LinearMap.ext fun y => mul_comm y x
    have hcomm := linearCombination_crossChain_eq_zero hc hz hr
      (cochainCupAux_sub_mem_relativeCoboundaries_right (LinearMap.mul R R)
        (singularCocycleMap R R p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) ⟨φ, hφ⟩).2
        (relativeCocycleMap R R q (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y))
          (Set.mapsTo_preimage _ B) ⟨ψ, hψ⟩).2)
    rw [hflip, linearCombination_sub_cochain, sub_eq_zero] at hcomm
    refine hcomm.trans ?_
    have h := linearCombination_cochainCupAux_crossChain ((add_comm n m).trans hr) (add_comm q p)
      z c ψ φ
    rw [linearCombination_cap_shuffle (by omega) hβ hα, if_neg (by omega)] at h
    have h' := linearCombination_singularChainPush (p + q)
      (⟨Prod.swap, continuous_swap⟩ : C(X × Y, Y × X))
      (cochainCupAux (LinearMap.mul R R) q p (p + q)
        (singularCochainMap R R q (⟨Prod.fst, continuous_fst⟩ : C(Y × X, Y)) ψ)
        (singularCochainMap R R p (⟨Prod.snd, continuous_snd⟩ : C(Y × X, X)) φ))
      (crossChain (p + q) c z)
    rw [singularChainPush_swap_crossChain, map_zsmul, h, smul_zero] at h'
    rw [linearCombination_smul_cochain]
    exact (congrArg _ h'.symm).trans (smul_zero _)
  · refine (linearCombination_cochainCupAux_crossChain hr rfl c z φ ψ).trans ?_
    rw [linearCombination_cap_shuffle hge hα hβ, if_neg hp]

omit hc hz in
/-- Associativity of the cup product of cochains, with the degrees of the products given. -/
theorem cochainCupAux_mul_assoc {p q k l r N : ℕ} (hk : p + q = k) (hl : q + r = l)
    (hN : p + l = N) (φ : singularCochain X R p) (ψ : singularCochain X R q)
    (χ : singularCochain X R r) :
    cochainCupAux (LinearMap.mul R R) k r N (cochainCupAux (LinearMap.mul R R) p q k φ ψ) χ =
      cochainCupAux (LinearMap.mul R R) p l N φ
        (cochainCupAux (LinearMap.mul R R) q r l ψ χ) := by
  subst hk hl
  funext s
  have e1 : frontFace p (p + q) ≫ frontFace (p + q) N = frontFace p N := by
    refine simplexHom_ext_val _ _ fun i => ?_
    show min (min i.val (p + q)) N = min i.val N
    have : i.val < p + 1 := i.isLt
    omega
  have e2 : backFace q (p + q) ≫ frontFace (p + q) N =
      frontFace q (q + r) ≫ backFace (q + r) N := by
    refine simplexHom_ext_val _ _ fun i => ?_
    show min (p + q - (q - i.val)) N = N - (q + r - min i.val (q + r))
    have : i.val < q + 1 := i.isLt
    omega
  have e3 : backFace r (q + r) ≫ backFace (q + r) N = backFace r N := by
    refine simplexHom_ext_val _ _ fun i => ?_
    show N - (q + r - (q + r - (r - i.val))) = N - (r - i.val)
    have : i.val < r + 1 := i.isLt
    omega
  simp only [cochainCupAux_apply, LinearMap.mul_apply', mul_assoc]
  rw [sset_map_map, sset_map_map, sset_map_map, sset_map_map, e1, e2, e3]

/-- **The value of `w · u` on the cross product** of a cycle and a relative cycle is the value of
`w` on the cycle if `u` has value `1` on every copy of the relative cycle; here `u` is given as a
sum of products of classes, up to a relative coboundary. -/
theorem linearCombination_cochainCup_crossChain_of_sum {d : ℕ → ℕ}
    {a : ∀ p, Fin (d p) → singularCochain X R p}
    {b : ∀ p, Fin (d p) → singularCochain Y R (n - p)}
    (ha : ∀ p i, a p i ∈ singularCocyclesB R X R p)
    (hb : ∀ p ≤ n, ∀ i, b p i ∈ relativeCocycles R Y R B (n - p))
    {u : singularCochain (X × Y) R n}
    (hu : u - ∑ p ∈ Finset.range (n + 1), ∑ i, cochainCupAux (LinearMap.mul R R) p (n - p) n
        (singularCochainMap R R p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) (a p i))
        (singularCochainMap R R (n - p) (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) (b p i)) ∈
      relativeCoboundaries R (X × Y) R (Prod.snd ⁻¹' B) n)
    (h1 : ∀ x : X, Finsupp.linearCombination ℤ
      (singularCochainMap R R n (⟨fun y => (x, y), by fun_prop⟩ : C(Y, X × Y)) u) z = 1)
    {w : singularCochain X R m} (hw : w ∈ singularCocyclesB R X R m) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) m n
        (singularCochainMap R R m (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) w) u)
      (crossChain (m + n) c z) = Finsupp.linearCombination ℤ w c := by
  have h1' : ∀ s, Finsupp.linearCombination ℤ u
      (crossChain n (Finsupp.single s 1 : singularChain X 0) z) = 1 := by
    intro s
    obtain ⟨x, rfl⟩ : ∃ x, SingularSimplex.const x 0 = s :=
      ⟨SingularSimplex.toMap s (Classical.arbitrary _), SingularSimplex.ext_toMap fun t => by
        rw [SingularSimplex.const, SingularSimplex.toMap_ofMap,
          Subsingleton.elim t (Classical.arbitrary _)]
        rfl⟩
    rw [crossChain_single_zero, linearCombination_singularChainPush]
    exact h1 x
  have hc0 : ∀ (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) (θ : singularCochain X R (0 - 1)),
      Finsupp.linearCombination ℤ θ (singularChainBoundary X 0 (Finsupp.single s 1)) = 0 :=
    fun s θ => map_zero _
  -- the values on the copies of the relative cycle
  have hs : ∀ s, ∑ i, a 0 i s * Finsupp.linearCombination ℤ (b 0 i) z = 1 := by
    intro s
    have h := linearCombination_crossChain_eq_zero (hc0 s) hz (zero_add n) hu
    rw [linearCombination_sub_cochain, sub_eq_zero, h1', ← cochainEval_apply (R := R), map_sum,
      Finset.sum_eq_single 0] at h
    · rw [h, map_sum]
      refine Finset.sum_congr rfl fun i _ => Eq.symm ?_
      refine (linearCombination_cochainCup_crossChain (hc0 s) hz (zero_add n) (ha 0 i)
        (hb 0 n.zero_le i)).trans ?_
      rw [Finsupp.linearCombination_single, one_smul]
    · intro p hp hp0
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => linearCombination_cochainCup_crossChain_of_ne (hc0 s) hz
        (zero_add n) (by have := Finset.mem_range.1 hp; omega) hp0 (ha p i)
        (hb p (by have := Finset.mem_range.1 hp; omega) i)
    · simp
  have hw' := (singularCocycleMap R R m (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) ⟨w, hw⟩).2
  have hprod : cochainCupAux (LinearMap.mul R R) m n (m + n)
      (singularCochainMap R R m (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) w)
      (u - ∑ p ∈ Finset.range (n + 1), ∑ i, cochainCupAux (LinearMap.mul R R) p (n - p) n
        (singularCochainMap R R p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) (a p i))
        (singularCochainMap R R (n - p) (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) (b p i))) ∈
      relativeCoboundaries R (X × Y) R (Prod.snd ⁻¹' B) (m + n) := by
    obtain ⟨θ, hθ, e⟩ := exists_coboundaryTo_eq_cochainCup_right (LinearMap.mul R R)
      (S := (∅ : Set (X × Y))) ⟨mem_relativeCochains_iff_forall.2 fun _ hσ =>
        (hσ (Classical.arbitrary _)).elim, hw'⟩ hu
    exact mem_relativeCoboundaries_iff.2 ⟨θ, hθ.2, e⟩
  have h := linearCombination_crossChain_eq_zero hc hz rfl hprod
  rw [map_sub, linearCombination_sub_cochain, sub_eq_zero] at h
  refine h.trans ?_
  have hassoc : ∀ p ≤ n, ∀ i, cochainCupAux (LinearMap.mul R R) m n (m + n)
      (singularCochainMap R R m (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) w)
      (cochainCupAux (LinearMap.mul R R) p (n - p) n
        (singularCochainMap R R p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) (a p i))
        (singularCochainMap R R (n - p) (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) (b p i))) =
      cochainCupAux (LinearMap.mul R R) (m + p) (n - p) (m + n)
        (singularCochainMap R R (m + p) (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X))
          (cochainCup (LinearMap.mul R R) m p w (a p i)))
        (singularCochainMap R R (n - p) (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) (b p i)) :=
    fun p hp i => by
      rw [← cochainCupAux_mul_assoc rfl (by omega) rfl, singularCochainMap_cochainCup]
      rfl
  rw [← cochainEval_apply (R := R), map_sum, map_sum, Finset.sum_eq_single 0]
  · rw [map_sum, map_sum]
    have e : ∑ i, Finsupp.linearCombination ℤ (b 0 i) z •
        (cochainCup (LinearMap.mul R R) m 0 w (a 0 i) : singularCochain X R m) = w := by
      funext σ
      have hid : frontFace m m = 𝟙 ⦋m⦌ := simplexHom_ext_val _ _ fun i =>
        min_eq_left (Nat.lt_succ_iff.1 i.isLt)
      have hσ : (TopCat.toSSet.obj (TopCat.of X)).map (frontFace m m).op σ = σ := by
        rw [hid, op_id, CategoryTheory.Functor.map_id]
        rfl
      refine Eq.trans ?_ (mul_one (w σ))
      rw [← hs ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 0 m).op σ), Finset.mul_sum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ * (w ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace m m).op σ) *
        a 0 i ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 0 m).op σ)) = _
      rw [hσ]
      ring
    conv_rhs => rw [← e, ← cochainEval_apply (R := R), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hassoc 0 n.zero_le i, map_smul, smul_eq_mul, mul_comm]
    exact linearCombination_cochainCup_crossChain hc hz rfl
      (cochainCup_mem_singularCocycles _ hw (ha 0 i)) (hb 0 n.zero_le i)
  · intro p hp hp0
    have hpn : p ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hassoc p hpn i]
    exact linearCombination_cochainCup_crossChain_of_ne hc hz rfl (by omega) (by omega)
      (cochainCup_mem_singularCocycles _ hw (ha p i)) (hb p hpn i)
  · simp

end AlgebraicTopology
