import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.PureSeries
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitRing

/-!
# Insertions that lift to more strands

An element of the group algebra of the braids lifts with weight `d` when, as a function of the
braid multiplied by it, its classes are those of combinations of products with `d` Borromean
factors on at least as many strands, after pure braids. These elements absorb such products on
both sides and are stable under conjugation.

## Main definitions

* `Canon.BraidGroup.pureInsertionSpan`: the combinations of insertion products after pure braids.
* `Canon.BraidGroup.liftable`: the elements that lift with a given weight.
-/

noncomputable section

namespace Canon.BraidGroup

open MonoidAlgebra
open scoped commutatorElement

variable {n N : ℕ} {a b d : ℕ}

/-- The span of the insertion products with `d` factors after pure braids. -/
def pureInsertionSpan (n d : ℕ) : Submodule ℚ (MonoidAlgebra ℚ (BraidGroup n)) :=
  Submodule.span ℚ {x | ∃ p g, toPerm p = 1 ∧ insertionProduct (d := d) p g = x}

/-- The Borromean braid is pure. -/
theorem toPerm_borromeanBraid (n : ℕ) : toPerm (borromeanBraid n) = 1 := by
  have h : ∀ i, toPerm (natGen n i ^ 2) = 1 := fun i => by
    unfold natGen
    split_ifs
    · rw [map_pow, toPerm_σ, pow_two, Equiv.swap_mul_self]
    · simp
  rw [borromeanBraid, map_commutatorElement, h, commutatorElement_one_left]

/-- A braid moves to the left through a product of insertion factors. -/
theorem prod_insertion_mul_of (h : BraidGroup n) : ∀ {k : ℕ} (g : Fin k → BraidGroup n),
    (List.ofFn fun i => of ℚ _ (g i * borromeanBraid n * (g i)⁻¹) - 1).prod * of ℚ _ h =
      of ℚ _ h *
        (List.ofFn fun i => of ℚ _ (h⁻¹ * g i * borromeanBraid n * (h⁻¹ * g i)⁻¹) - 1).prod
  | 0, _ => by simp
  | k + 1, g => by
    simp only [List.ofFn_succ, List.prod_cons]
    rw [mul_assoc, prod_insertion_mul_of h fun i => g i.succ, ← mul_assoc, ← mul_assoc, sub_mul,
      mul_sub, one_mul, mul_one, ← map_mul, ← map_mul]
    congr 3
    group

/-- A homomorphism of groups carries the basis along. -/
theorem mapDomainAlgHom_of {G H : Type*} [Group G] [Group H] (f : G →* H) (x : G) :
    mapDomainAlgHom ℚ ℚ f (of ℚ G x) = of ℚ H (f x) := by
  simp [of_apply]

/-- Products add the numbers of factors. -/
theorem mul_mem_pureInsertionSpan {x y : MonoidAlgebra ℚ (BraidGroup n)}
    (hx : x ∈ pureInsertionSpan n a) (hy : y ∈ pureInsertionSpan n b) :
    x * y ∈ pureInsertionSpan n (a + b) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, g, hp, rfl⟩ := hx
      obtain ⟨q, g', hq, rfl⟩ := hy
      refine Submodule.subset_span ⟨p * q, Fin.append (fun i => q⁻¹ * g i) g', by simp [hp, hq], ?_⟩
      simp only [insertionProduct]
      rw [map_mul (of ℚ _) p q, mul_assoc (of ℚ _ p), mul_assoc (of ℚ _ p),
        ← mul_assoc (List.prod _) (of ℚ _ q), prod_insertion_mul_of q g, mul_assoc (of ℚ _ q),
        ← List.prod_append, ← List.ofFn_fin_append]
      refine congrArg _ (congrArg _ (congrArg _ (List.ofFn_inj.2 (funext fun i => ?_))))
      induction i using Fin.addCases <;> simp
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- Pure braids have weight zero. -/
theorem of_mem_pureInsertionSpan {p : BraidGroup n} (hp : toPerm p = 1) :
    of ℚ _ p ∈ pureInsertionSpan n 0 :=
  Submodule.subset_span ⟨p, Fin.elim0, hp, by
    rw [insertionProduct, List.ofFn_zero, List.prod_nil, mul_one]⟩

/-- Conjugates of the Borromean braid have weight one. -/
theorem of_conj_borromeanBraid_sub_one_mem (g : BraidGroup n) :
    of ℚ _ (g * borromeanBraid n * g⁻¹) - 1 ∈ pureInsertionSpan n 1 :=
  Submodule.subset_span ⟨1, fun _ => g, map_one _, by
    rw [insertionProduct, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      map_one, one_mul]⟩

/-- Commutators of pure braids have weight one. -/
theorem of_sub_one_mem_pureInsertionSpan {k : BraidGroup n}
    (hk : k ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆) :
    of ℚ _ k - 1 ∈ pureInsertionSpan n 1 := by
  have h : k ∈ Subgroup.normalClosure {borromeanBraid n} := by
    refine commutator_pureBraidGroup_le_normalClosure n ?_
    rw [Subgroup.top_lowerCentralSeries_one, Subgroup.map_subtype_commutator]
    exact hk
  suffices toPerm k = 1 ∧ of ℚ _ k - 1 ∈ pureInsertionSpan n 1 from this.2
  clear hk
  induction h using Subgroup.closure_induction with
  | mem k hk =>
    obtain ⟨_, rfl, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hk
    obtain ⟨g, rfl⟩ := isConj_iff.1 hc
    exact ⟨by simp [toPerm_borromeanBraid], of_conj_borromeanBraid_sub_one_mem g⟩
  | one => simp [← MonoidAlgebra.one_def]
  | mul x y _ _ hx hy =>
    refine ⟨by simp [hx.1, hy.1], ?_⟩
    rw [map_mul, show of ℚ _ x * of ℚ _ y - 1 =
      (of ℚ _ x - 1) + of ℚ _ x * (of ℚ _ y - 1) by noncomm_ring]
    exact add_mem hx.2
        (by simpa using mul_mem_pureInsertionSpan (of_mem_pureInsertionSpan hx.1) hy.2)
  | inv x _ hx =>
    refine ⟨by simp [hx.1], ?_⟩
    have h := neg_mem (mul_mem_pureInsertionSpan
      (of_mem_pureInsertionSpan (p := x⁻¹) (by simp [hx.1])) hx.2)
    rw [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, neg_sub] at h
    exact h

/-- Straight strands added keep the Borromean braid. -/
theorem inclusion_borromeanBraid (h : n ≤ N) (hn : 3 ≤ n) :
    inclusion h (borromeanBraid n) = borromeanBraid N := by
  rw [borromeanBraid, borromeanBraid, map_commutatorElement, map_pow, map_pow,
    inclusion_natGen h (by omega), inclusion_natGen h (by omega)]

/-- Straight strands added keep the weight. -/
theorem mapDomain_inclusion_mem_pureInsertionSpan (h : n ≤ N) {x : MonoidAlgebra ℚ (BraidGroup n)}
    (hx : x ∈ pureInsertionSpan n d) :
    mapDomainAlgHom ℚ ℚ (inclusion h) x ∈ pureInsertionSpan N d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, g, hp, rfl⟩ := hx
    rcases lt_or_ge n 3 with hn | hn
    · have hb : borromeanBraid n = 1 := by simp [borromeanBraid, natGen, show ¬ 1 < n - 1 by omega]
      obtain _ | d := d
      · simpa [insertionProduct] using of_mem_pureInsertionSpan (toPerm_inclusion h p hp)
      · simp [insertionProduct, hb, List.ofFn_succ, MonoidAlgebra.one_def]
    · refine Submodule.subset_span ⟨inclusion h p, fun i => inclusion h (g i),
        toPerm_inclusion h p hp, ?_⟩
      have hb := inclusion_borromeanBraid h hn
      simp only [insertionProduct]
      rw [map_mul, map_list_prod, List.map_ofFn, mapDomainAlgHom_of]
      refine congrArg _ (congrArg _ (List.ofFn_inj.2 (funext fun i => ?_)))
      rw [Function.comp_apply, map_sub, map_one, mapDomainAlgHom_of, ← hb]
      simp only [map_mul, map_inv]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- Conjugation keeps the weight. -/
theorem conj_mem_pureInsertionSpan (u : BraidGroup n) {x : MonoidAlgebra ℚ (BraidGroup n)}
    (hx : x ∈ pureInsertionSpan n d) :
    of ℚ _ u * x * of ℚ _ u⁻¹ ∈ pureInsertionSpan n d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, g, hp, rfl⟩ := hx
    refine Submodule.subset_span ⟨u * p * u⁻¹, fun i => u * g i, by simp [hp], ?_⟩
    simp only [insertionProduct]
    rw [map_mul, map_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc, prod_insertion_mul_of u⁻¹ g]
    refine congrArg _ (congrArg _ (congrArg _ (congrArg _ (List.ofFn_inj.2 (funext fun i => ?_)))))
    rw [inv_inv]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- Conjugation carries the classes along, the numbers following the strands. -/
theorem classMap_conj (φ : Fin n → ℤ) (g : BraidGroup n) (z : MonoidAlgebra ℚ (BraidGroup n)) :
    classMap n (φ ∘ toPerm g) (of ℚ _ g⁻¹ * z * of ℚ _ g) = classMap n φ z := by
  induction z using MonoidAlgebra.induction_on with
  | of y => rw [← map_mul, ← map_mul, classMap_of, classMap_of, closureClass_conj]
  | add x y hx hy => rw [mul_add, add_mul, map_add, hx, hy, map_add]
  | smul r x hx => rw [mul_smul_comm, smul_mul_assoc, map_smul, hx, map_smul]

/-- A combination of pure braids moves around the closure. -/
theorem classMap_mul_comm (φ : Fin n → ℤ) (z : MonoidAlgebra ℚ (BraidGroup n))
    {x : MonoidAlgebra ℚ (BraidGroup n)} (hx : x ∈ pureInsertionSpan n a) :
    classMap n φ (z * x) = classMap n φ (x * z) := by
  have hof : ∀ p, toPerm p = 1 → ∀ z, classMap n φ (z * of ℚ _ p) = classMap n φ (of ℚ _ p * z) :=
    fun p hp z => by
      conv_rhs => rw [← classMap_conj φ p]
      rw [hp, Equiv.Perm.coe_one, Function.comp_id, ← mul_assoc, ← map_mul, inv_mul_cancel,
        map_one, one_mul]
  induction hx using Submodule.span_induction generalizing z with
  | mem x hx =>
    obtain ⟨p, g, hp, rfl⟩ := hx
    have key : ∀ (l : List (BraidGroup n)) (z : MonoidAlgebra ℚ (BraidGroup n)),
        classMap n φ (z * (of ℚ _ p *
          (l.map fun c => of ℚ _ (c * borromeanBraid n * c⁻¹) - 1).prod)) =
        classMap n φ (of ℚ _ p *
          (l.map fun c => of ℚ _ (c * borromeanBraid n * c⁻¹) - 1).prod * z) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => simpa using hof p hp
      | append_singleton l c ih =>
        intro z
        simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
        set P := (l.map fun c => of ℚ _ (c * borromeanBraid n * c⁻¹) - 1).prod
        set f := of ℚ _ (c * borromeanBraid n * c⁻¹) with hf
        have hc := hof _ (show toPerm (c * borromeanBraid n * c⁻¹) = 1 by
          simp [toPerm_borromeanBraid])
        rw [show z * (of ℚ _ p * (P * (f - 1))) = z * (of ℚ _ p * P) * f - z * (of ℚ _ p * P) by
            noncomm_ring, map_sub, hc, ← mul_assoc f, ih, ih,
          show of ℚ _ p * (P * (f - 1)) * z = of ℚ _ p * P * (f * z) - of ℚ _ p * P * z by
            noncomm_ring, map_sub]
    simpa [insertionProduct, List.map_ofFn, Function.comp_def] using key (List.ofFn g) z
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, add_mul, map_add, map_add, hx, hy]
  | smul r x _ hx => rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hx]

variable (n d) in
/-- The functions of a braid on `n` strands given by insertion products with `d` factors on at
least as many strands. -/
def liftSpace : Submodule ℚ (BraidGroup n → HomologySphereClass →₀ ℚ) :=
  Submodule.span ℚ {F | ∃ (N : ℕ) (h : n ≤ N) (φ : Fin N → ℤ) (y : MonoidAlgebra ℚ (BraidGroup N)),
    y ∈ pureInsertionSpan N d ∧ F = fun β => classMap N φ (of ℚ _ (inclusion h β) * y)}

/-- The classes of a braid times an element, as a function of the braid. -/
def classFun (φ : Fin n → ℤ) :
    MonoidAlgebra ℚ (BraidGroup n) →ₗ[ℚ] BraidGroup n → HomologySphereClass →₀ ℚ :=
  LinearMap.pi fun β => classMap n φ ∘ₗ LinearMap.mulLeft ℚ (of ℚ _ β)

variable (n d) in
/-- The elements that lift with weight `d`. -/
def liftable : Submodule ℚ (MonoidAlgebra ℚ (BraidGroup n)) :=
  ⨅ φ : Fin n → ℤ, (liftSpace n d).comap (classFun φ)

theorem mem_liftable {x : MonoidAlgebra ℚ (BraidGroup n)} : x ∈ liftable n d ↔
    ∀ φ, (fun β => classMap n φ (of ℚ _ β * x)) ∈ liftSpace n d := by
  simp only [liftable, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

theorem pureInsertionSpan_le_liftable : pureInsertionSpan n d ≤ liftable n d := fun x hx =>
  mem_liftable.2 fun φ => Submodule.subset_span
    ⟨n, le_rfl, φ, x, hx, funext fun β => by rw [inclusion_le_refl]⟩

/-- To show a function lifts it is enough to show it for the functions it is made of. -/
theorem comp_inclusion_mem_liftSpace (h : n ≤ N)
    {F : BraidGroup N → HomologySphereClass →₀ ℚ} (hF : F ∈ liftSpace N d) :
    (fun β => F (inclusion h β)) ∈ liftSpace n d := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨M, h', φ, y, hy, rfl⟩ := hF
    exact Submodule.subset_span ⟨M, h.trans h', φ, y, hy, funext fun β => by
      simp only [inclusion_inclusion]⟩
  | zero => exact zero_mem _
  | add F G _ _ hF hG => exact add_mem hF hG
  | smul r F _ hF => exact Submodule.smul_mem _ r hF

/-- The classes of a braid times a lifting element, extended linearly in the braid, are those of
combinations of liftings. -/
theorem linear_mem_liftSpace {x : MonoidAlgebra ℚ (BraidGroup n)} (hx : x ∈ liftable n a)
    (φ : Fin n → ℤ) (T : BraidGroup n → MonoidAlgebra ℚ (BraidGroup n))
    (h : ∀ (N : ℕ) (hN : n ≤ N) (ψ : Fin N → ℤ) (y : MonoidAlgebra ℚ (BraidGroup N)),
      y ∈ pureInsertionSpan N a →
        (fun β => classMap N ψ (mapDomainAlgHom ℚ ℚ (inclusion hN) (T β) * y)) ∈ liftSpace n d) :
    (fun β => classMap n φ (T β * x)) ∈ liftSpace n d := by
  let E : (BraidGroup n → HomologySphereClass →₀ ℚ) →ₗ[ℚ]
      (BraidGroup n → HomologySphereClass →₀ ℚ) :=
    { toFun := fun G β => Finsupp.linearCombination ℚ G (MonoidAlgebra.coeffLinearEquiv ℚ (T β))
      map_add' := fun G G' => funext fun β => by
        simp [Finsupp.linearCombination_apply, Finsupp.sum_add, smul_add]
      map_smul' := fun r G => funext fun β => by
        simp [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_comm r] }
  have hE : ∀ {M : Type 1} [AddCommGroup M] [Module ℚ M]
      (L : MonoidAlgebra ℚ (BraidGroup n) →ₗ[ℚ] M)
      (w : MonoidAlgebra ℚ (BraidGroup n)), L w =
        Finsupp.linearCombination ℚ (fun γ => L (of ℚ _ γ))
            (MonoidAlgebra.coeffLinearEquiv ℚ w) := by
    intro M _ _ L w
    induction w using MonoidAlgebra.induction_on with
    | of y => simp [MonoidAlgebra.of_apply]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | smul r u hu => rw [map_smul, map_smul, map_smul, hu]
  have key : ∀ G ∈ liftSpace n a, E G ∈ liftSpace n d := fun G hG => by
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨N, hN, ψ, y, hy, rfl⟩ := hG
      convert h N hN ψ y hy using 1
      funext β
      exact ((hE (classMap N ψ ∘ₗ LinearMap.mulRight ℚ y ∘ₗ
        (mapDomainAlgHom ℚ ℚ (inclusion hN)).toLinearMap) (T β)).trans
          (by simp [of_apply]; rfl)).symm
    | zero => rw [map_zero]; exact zero_mem _
    | add G G' _ _ hG hG' => rw [map_add]; exact add_mem hG hG'
    | smul r G _ hG => rw [map_smul]; exact Submodule.smul_mem _ r hG
  convert key _ (mem_liftable.1 hx φ) using 1
  funext β
  exact hE (classMap n φ ∘ₗ LinearMap.mulRight ℚ x) (T β)

/-- An insertion product on the left adds its weight. -/
theorem mul_mem_liftable {x y : MonoidAlgebra ℚ (BraidGroup n)}
    (hx : x ∈ pureInsertionSpan n a) (hy : y ∈ liftable n b) : x * y ∈ liftable n (a + b) := by
  refine mem_liftable.2 fun φ => ?_
  simp only [← mul_assoc]
  refine linear_mem_liftSpace hy φ _ fun N hN ψ z hz => Submodule.subset_span
    ⟨N, hN, ψ, _, mul_mem_pureInsertionSpan (mapDomain_inclusion_mem_pureInsertionSpan hN hx) hz,
      funext fun β => ?_⟩
  simp only [map_mul, mapDomainAlgHom_of, mul_assoc]

/-- An insertion product on the right adds its weight. -/
theorem mul_mem_liftable_right {x y : MonoidAlgebra ℚ (BraidGroup n)}
    (hy : y ∈ liftable n b) (hx : x ∈ pureInsertionSpan n a) : y * x ∈ liftable n (b + a) := by
  refine mem_liftable.2 fun φ => ?_
  simp only [← mul_assoc, classMap_mul_comm φ _ hx]
  refine linear_mem_liftSpace hy φ _ fun N hN ψ z hz => Submodule.subset_span
    ⟨N, hN, ψ, _, mul_mem_pureInsertionSpan hz (mapDomain_inclusion_mem_pureInsertionSpan hN hx),
      funext fun β => ?_⟩
  rw [map_mul (mapDomainAlgHom ℚ ℚ (inclusion hN)), mul_assoc,
    ← classMap_mul_comm ψ _ (mapDomain_inclusion_mem_pureInsertionSpan hN hx)]
  simp only [mapDomainAlgHom_of, mul_assoc]

/-- Products of two lifting elements add the weights, when the second lifts on all larger numbers
of strands. -/
theorem mul_mem_liftable_of_forall {x y : MonoidAlgebra ℚ (BraidGroup n)}
    (hx : x ∈ liftable n a) (hy0 : y ∈ pureInsertionSpan n 0)
    (hy : ∀ N (h : n ≤ N), mapDomainAlgHom ℚ ℚ (inclusion h) y ∈ liftable N b) :
    x * y ∈ liftable n (a + b) := by
  refine mem_liftable.2 fun φ => ?_
  simp only [← mul_assoc, classMap_mul_comm φ _ hy0]
  refine linear_mem_liftSpace hx φ _ fun N hN ψ z hz => ?_
  have h := comp_inclusion_mem_liftSpace hN (mem_liftable.1 (mul_mem_liftable hz (hy N hN)) ψ)
  convert h using 1
  funext β
  rw [map_mul (mapDomainAlgHom ℚ ℚ (inclusion hN)), mul_assoc,
    ← classMap_mul_comm ψ _ (mapDomain_inclusion_mem_pureInsertionSpan hN hy0)]
  simp only [mapDomainAlgHom_of, mul_assoc]

/-- Conjugation keeps the lifting elements. -/
theorem conj_mem_liftable (g : BraidGroup n) {x : MonoidAlgebra ℚ (BraidGroup n)}
    (hx : x ∈ liftable n d) : of ℚ _ g * x * of ℚ _ g⁻¹ ∈ liftable n d := by
  refine mem_liftable.2 fun φ => ?_
  have key : ∀ β, classMap n φ (of ℚ _ β * (of ℚ _ g * x * of ℚ _ g⁻¹)) =
      classMap n (φ ∘ toPerm g) (of ℚ _ (g⁻¹ * β * g) * x) := fun β => by
    have h1 : of ℚ _ g⁻¹ * of ℚ _ g = (1 : MonoidAlgebra ℚ (BraidGroup n)) := by
      rw [← map_mul, inv_mul_cancel, map_one]
    rw [← classMap_conj φ g]
    simp only [map_mul, mul_assoc, h1, mul_one]
  simp only [key]
  refine linear_mem_liftSpace hx _ _ fun N hN ψ y hy => ?_
  set G := inclusion hN g
  refine Submodule.subset_span ⟨N, hN, ψ ∘ toPerm G⁻¹, _, conj_mem_pureInsertionSpan G hy,
    funext fun β => ?_⟩
  have h1 : of ℚ _ G⁻¹ * of ℚ _ G = (1 : MonoidAlgebra ℚ (BraidGroup N)) := by
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [← classMap_conj (ψ ∘ toPerm G⁻¹) G, Function.comp_assoc, ← Equiv.Perm.coe_mul, ← map_mul,
    inv_mul_cancel, map_one, Equiv.Perm.coe_one, Function.comp_id]
  simp only [G, map_mul, map_inv, mapDomainAlgHom_of, mul_assoc, h1, mul_one]

end Canon.BraidGroup
