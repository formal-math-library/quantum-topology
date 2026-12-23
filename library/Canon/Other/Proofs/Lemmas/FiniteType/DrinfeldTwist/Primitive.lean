import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.LegCalculus
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Elements primitive in both legs

Over a commutative `ℚ`-algebra an element of `U(g)^{⊗2}` that is primitive in each leg and killed
by both counits is a tensor in `g ⊗ g`. No basis of `U(g)` is used: multiplying the two halves of
the coproduct of a product of `n` elements of `g` gives `2ⁿ` times it up to shorter products, and
gives twice a primitive element.

## Main statements

* `Canon.FiniteType.EnvelopingPower.exists_eq_placeTwo`: the theorem.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.EnvelopingPower

open UniversalEnvelopingAlgebra (ι)

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

variable (k g) in
/-- The span of the products of fewer than `n` elements of `g`. -/
def wordsLT (n : ℕ) : Submodule k (UniversalEnvelopingAlgebra k g) :=
  Submodule.span k {u | ∃ L : List g, L.length < n ∧ (L.map (ι k)).prod = u}

theorem prod_mem_wordsLT {n : ℕ} {L : List g} (h : L.length < n) :
    (L.map (ι k)).prod ∈ wordsLT k g n :=
  Submodule.subset_span ⟨L, h, rfl⟩

theorem wordsLT_mono : Monotone (wordsLT k g) := fun _ _ h ↦
  Submodule.span_mono fun _ ⟨L, hL, hu⟩ ↦ ⟨L, hL.trans_le h, hu⟩

/-- A product of elements of `g` times shorter products stays within the total length. -/
theorem prod_mul_mem_wordsLT {n : ℕ} (L : List g) {u : UniversalEnvelopingAlgebra k g}
    (hu : u ∈ wordsLT k g n) : (L.map (ι k)).prod * u ∈ wordsLT k g (L.length + n) := by
  refine (Submodule.span_le (p := (wordsLT k g (L.length + n)).comap
    (LinearMap.mulLeft k (L.map (ι k)).prod))).2 ?_ hu
  rintro _ ⟨M, hM, rfl⟩
  change (L.map (ι k)).prod * (M.map (ι k)).prod ∈ wordsLT k g _
  rw [← List.prod_append, ← List.map_append]
  exact prod_mem_wordsLT (by rw [List.length_append]; omega)

/-- Shorter products times a product of elements of `g` stay within the total length. -/
theorem mul_prod_mem_wordsLT {n : ℕ} (L : List g) {u : UniversalEnvelopingAlgebra k g}
    (hu : u ∈ wordsLT k g n) : u * (L.map (ι k)).prod ∈ wordsLT k g (n + L.length) := by
  refine (Submodule.span_le (p := (wordsLT k g (n + L.length)).comap
    (LinearMap.mulRight k (L.map (ι k)).prod))).2 ?_ hu
  rintro _ ⟨M, hM, rfl⟩
  change (M.map (ι k)).prod * (L.map (ι k)).prod ∈ wordsLT k g _
  rw [← List.prod_append, ← List.map_append]
  exact prod_mem_wordsLT (by rw [List.length_append]; omega)

/-- Bracketing with an element of `g` does not lengthen products. -/
theorem prod_mul_sub_mem_wordsLT (L : List g) (x : g) :
    (L.map (ι k)).prod * ι k x - ι k x * (L.map (ι k)).prod ∈ wordsLT k g (L.length + 1) := by
  induction L with
  | nil => simp
  | cons y L ih =>
    have e : ((y :: L).map (ι k)).prod * ι k x - ι k x * ((y :: L).map (ι k)).prod =
        ([y].map (ι k)).prod * ((L.map (ι k)).prod * ι k x - ι k x * (L.map (ι k)).prod) +
          ((⁅y, x⁆ :: L).map (ι k)).prod := by
      simp only [List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one,
        LieHom.map_lie,
        LieRing.of_associative_ring_bracket]
      noncomm_ring
    rw [e]
    refine add_mem (wordsLT_mono ?_ (prod_mul_mem_wordsLT [y] ih)) (prod_mem_wordsLT (by simp))
    simp only [List.length_cons, List.length_nil]
    omega

/-- Every element is a combination of products of elements of `g`. -/
theorem exists_mem_wordsLT (u : UniversalEnvelopingAlgebra k g) : ∃ n, u ∈ wordsLT k g n := by
  obtain ⟨a, rfl⟩ : ∃ a, UniversalEnvelopingAlgebra.mkAlgHom k g a = u :=
    RingCon.mkₐ_surjective _ u
  induction a using TensorAlgebra.induction with
  | algebraMap r =>
    refine ⟨1, ?_⟩
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (prod_mem_wordsLT (L := []) Nat.one_pos)
  | ι x =>
    refine ⟨2, ?_⟩
    have := prod_mem_wordsLT (k := k) (n := 2) (L := [x]) (by simp)
    simpa using this
  | add a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    rw [map_add]
    exact ⟨max m n, add_mem (wordsLT_mono (le_max_left _ _) hm)
      (wordsLT_mono (le_max_right _ _) hn)⟩
  | mul a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    rw [map_mul]
    refine ⟨m + n, ?_⟩
    refine (Submodule.span_le (p := (wordsLT k g (m + n)).comap
      (LinearMap.mulRight k (UniversalEnvelopingAlgebra.mkAlgHom k g b)))).2 ?_ hm
    rintro _ ⟨L, hL, rfl⟩
    change (L.map (ι k)).prod * UniversalEnvelopingAlgebra.mkAlgHom k g b ∈ wordsLT k g _
    exact wordsLT_mono (by omega) (prod_mul_mem_wordsLT L hn)

/-- The copy of `U(g)` in a leg. -/
def atLeg {n : ℕ} (j : Fin n) : UniversalEnvelopingAlgebra k g →ₐ[k] EnvelopingPower k g n :=
  PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ UniversalEnvelopingAlgebra k g) j

theorem atLeg_ι {n : ℕ} (j : Fin n) (x : g) : atLeg j (ι k x) = leg (k := k) j x :=
  rfl

/-- The product of the two factors. -/
def mulPair : EnvelopingPower k g 2 →ₗ[k] UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin k 2 (UniversalEnvelopingAlgebra k g))

theorem atLeg_mul_atLeg (a b : UniversalEnvelopingAlgebra k g) :
    atLeg 0 a * atLeg 1 b = PiTensorProduct.tprod k (![a, b] : Fin 2 → _) := by
  simp only [atLeg, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  refine congrArg _ (funext fun i ↦ ?_)
  fin_cases i <;> simp

theorem atLeg_mul_atLeg_mul_atLeg (a b c : UniversalEnvelopingAlgebra k g) :
    atLeg 0 a * atLeg 1 b * atLeg 2 c = PiTensorProduct.tprod k (![a, b, c] : Fin 3 → _) := by
  simp only [atLeg, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  refine congrArg _ (funext fun i ↦ ?_)
  fin_cases i <;> simp

theorem mulPair_atLeg (a b : UniversalEnvelopingAlgebra k g) :
    mulPair (atLeg 0 a * atLeg 1 b) = a * b := by
  simp [atLeg_mul_atLeg, mulPair]

/-- The coproduct of one leg with values in two. -/
def comulOne : UniversalEnvelopingAlgebra k g →ₐ[k] EnvelopingPower k g 2 :=
  UniversalEnvelopingAlgebra.lift k (legFibre ![some (0 : Fin 1), some 0] 0)

theorem comulOne_ι (x : g) : comulOne (ι k x) = leg 0 x + leg 1 x := by
  simp [comulOne, legFibre_apply, Finset.sum_filter, Fin.sum_univ_two]

/-- The span of the pairs of products with fewer than `n` factors in all. -/
def pairsLT (n : ℕ) : Submodule k (EnvelopingPower k g 2) :=
  Submodule.span k {u | ∃ L M : List g, L.length + M.length < n ∧
    atLeg 0 (L.map (ι k)).prod * atLeg 1 (M.map (ι k)).prod = u}

theorem comulOne_prod_mem (L : List g) :
    comulOne (L.map (ι k)).prod ∈ pairsLT (k := k) (g := g) (L.length + 1) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one, List.length_nil]
    exact Submodule.subset_span ⟨[], [], Nat.one_pos, by
      rw [List.map_nil, List.prod_nil, map_one, map_one, mul_one]⟩
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons, map_mul, comulOne_ι]
    refine (Submodule.span_le
      (p := (pairsLT (L.length + 1 + 1)).comap
        (LinearMap.mulLeft k (leg (k := k) (0 : Fin 2) x + leg 1 x)))).2 ?_ ih
    rintro _ ⟨A, B, hAB, rfl⟩
    change (leg (k := k) 0 x + leg 1 x) *
      (atLeg 0 (A.map (ι k)).prod * atLeg 1 (B.map (ι k)).prod) ∈ pairsLT _
    have hc : Commute (leg (k := k) (1 : Fin 2) x) (atLeg 0 (A.map (ι k)).prod) :=
      Commute.tprod (Pi.mulSingle_commute (by decide) _ _)
    rw [add_mul, ← mul_assoc, ← mul_assoc, hc.eq, mul_assoc (atLeg 0 _), ← atLeg_ι, ← map_mul,
      ← atLeg_ι, ← map_mul, ← List.prod_cons, ← List.map_cons, ← List.prod_cons, ← List.map_cons]
    exact add_mem (Submodule.subset_span ⟨x :: A, B, by simp; omega, rfl⟩)
      (Submodule.subset_span ⟨A, x :: B, by simp; omega, rfl⟩)

/-- The multiplication of the two halves of the coproduct: it doubles primitive elements. -/
def doubling : UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g :=
  mulPair ∘ₗ comulOne.toLinearMap

/-- Doubling multiplies a product of `n` elements of `g` by `2ⁿ`, up to shorter products. -/
theorem doubling_prod_sub_mem (L : List g) :
    doubling (L.map (ι k)).prod - (2 : k) ^ L.length • (L.map (ι k)).prod ∈
      wordsLT k g L.length := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_smul, doubling,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]
    have h1 : (1 : EnvelopingPower k g 2) = atLeg 0 1 * atLeg 1 1 := by
      rw [map_one, map_one, one_mul]
    rw [h1, mulPair_atLeg, mul_one, sub_self]
    exact zero_mem _
  | cons x L ih =>
    let δ : EnvelopingPower k g 2 →ₗ[k] UniversalEnvelopingAlgebra k g :=
      mulPair ∘ₗ (LinearMap.mulLeft k (leg (k := k) (1 : Fin 2) x) - LinearMap.mulLeft k (leg 0 x))
    have hleft : ∀ T, mulPair (leg (k := k) (0 : Fin 2) x * T) = ι k x * mulPair T := fun T ↦ by
      induction T using PiTensorProduct.induction_on with
      | smul_tprod r u =>
        have hu : PiTensorProduct.tprod k u = atLeg 0 (u 0) * atLeg 1 (u 1) := by
          rw [atLeg_mul_atLeg]
          exact congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
        rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hu, ← atLeg_ι, ← mul_assoc,
          ← map_mul, mulPair_atLeg, mulPair_atLeg, mul_assoc]
      | add a b ha hb => simp [mul_add, ha, hb]
    have hδ : δ (comulOne (L.map (ι k)).prod) ∈ wordsLT k g (L.length + 1) := by
      refine (Submodule.span_le (p := (wordsLT k g (L.length + 1)).comap δ)).2 ?_
        (comulOne_prod_mem L)
      rintro _ ⟨A, B, hAB, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, δ, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.mulLeft_apply, map_sub, hleft, mulPair_atLeg]
      have hc : Commute (leg (k := k) (1 : Fin 2) x) (atLeg 0 (A.map (ι k)).prod) :=
        Commute.tprod (Pi.mulSingle_commute (by decide) _ _)
      rw [← mul_assoc, hc.eq, mul_assoc, ← atLeg_ι, ← map_mul, mulPair_atLeg,
        ← mul_assoc (ι k x), ← mul_assoc, ← sub_mul]
      exact wordsLT_mono (by omega) (mul_prod_mem_wordsLT B (prod_mul_sub_mem_wordsLT A x))
    have e : doubling ((x :: L).map (ι k)).prod =
        (2 : k) • (ι k x * doubling (L.map (ι k)).prod) + δ (comulOne (L.map (ι k)).prod) := by
      simp only [List.map_cons, List.prod_cons, doubling, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, map_mul, comulOne_ι, δ, LinearMap.sub_apply,
        LinearMap.mulLeft_apply, map_sub, add_mul, map_add, hleft, two_smul]
      abel
    have e' : doubling ((x :: L).map (ι k)).prod -
          (2 : k) ^ (L.length + 1) • ((x :: L).map (ι k)).prod =
        (2 : k) • (([x].map (ι k)).prod *
          (doubling (L.map (ι k)).prod - (2 : k) ^ L.length • (L.map (ι k)).prod)) +
          δ (comulOne (L.map (ι k)).prod) := by
      rw [e]
      simp only [List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one, mul_sub,
        smul_sub, mul_smul_comm, smul_smul, pow_succ']
      abel
    rw [List.length_cons, e']
    refine add_mem (Submodule.smul_mem _ _ (wordsLT_mono ?_ (prod_mul_mem_wordsLT [x] ih))) hδ
    simp only [List.length_cons, List.length_nil]
    omega

/-- An element of a module made of copies of `U(g)` that doubling sends to twice itself and that a
projection killing the copies of `1` keeps is a combination of copies of elements of `g`. -/
theorem mem_span_ι_of_doubling [Algebra ℚ k] {M P : Type*} [AddCommGroup M] [Module k M]
    (j : P → UniversalEnvelopingAlgebra k g →ₗ[k] M) (Ψ π : M →ₗ[k] M)
    (hΨ : ∀ v u, Ψ (j v u) = j v (doubling u)) (hπ₁ : ∀ v, π (j v 1) = 0)
    (hπ : ∀ v x, π (j v (ι k x)) = j v (ι k x)) {D : M}
    (hD : D ∈ Submodule.span k (Set.range fun p : P × _ ↦ j p.1 p.2))
    (h2 : Ψ D = (2 : k) • D) (hfix : π D = D) :
    D ∈ Submodule.span k (Set.range fun p : P × g ↦ j p.1 (ι k p.2)) := by
  let T : ℕ → Submodule k M := fun n ↦ ⨆ v, (wordsLT k g n).map (j v)
  have hT : Monotone T := fun _ _ h ↦ iSup_mono fun v ↦ Submodule.map_mono (wordsLT_mono h)
  obtain ⟨n, hn⟩ : ∃ n, D ∈ T n := by
    have hD' : D ∈ ⨆ n, T n := by
      refine Submodule.span_le.2 ?_ hD
      rintro _ ⟨⟨v, u⟩, rfl⟩
      obtain ⟨n, hn⟩ := exists_mem_wordsLT u
      exact Submodule.mem_iSup_of_mem n
        (Submodule.mem_iSup_of_mem v (Submodule.mem_map_of_mem hn))
    exact (Submodule.mem_iSup_of_directed T hT.directed_le).1 hD'
  have hstep : ∀ n, 2 ≤ n → D ∈ T (n + 1) → D ∈ T n := by
    intro n hn hDn
    have key : T (n + 1) ≤ (T n).comap (Ψ - (2 : k) ^ n • LinearMap.id) := by
      refine iSup_le fun v ↦ Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
      rintro _ ⟨L, hL, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, hΨ, ← map_smul, ← map_sub]
      refine Submodule.mem_iSup_of_mem v (Submodule.mem_map_of_mem ?_)
      rcases (Nat.lt_succ_iff.1 hL).lt_or_eq with hlt | heq
      · have := add_mem (wordsLT_mono hlt.le (doubling_prod_sub_mem (k := k) L))
          (Submodule.smul_mem _ ((2 : k) ^ L.length - 2 ^ n) (prod_mem_wordsLT (k := k) hlt))
        rwa [sub_smul, sub_add_sub_cancel] at this
      · subst heq
        exact doubling_prod_sub_mem L
    have h := key hDn
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, h2,
      ← sub_smul] at h
    have hu : IsUnit ((2 : k) - 2 ^ n) := by
      have : ((2 : ℚ) - 2 ^ n) ≠ 0 := by
        have : (2 : ℚ) ^ 1 < 2 ^ n := pow_lt_pow_right₀ one_lt_two (by omega)
        linarith
      have h := (IsUnit.mk0 _ this).map (algebraMap ℚ k)
      simpa only [map_sub, map_pow, map_ofNat] using h
    obtain ⟨u, hu⟩ := hu
    rw [← hu] at h
    simpa [smul_smul] using Submodule.smul_mem _ (u⁻¹ : kˣ).val h
  have h2' : ∀ m, D ∈ T (m + 2) → D ∈ T 2 := by
    intro m
    induction m with
    | zero => exact id
    | succ m ih => exact fun h ↦ ih (hstep (m + 2) (by omega) h)
  have hD2 : D ∈ T 2 := h2' n (hT (by omega) hn)
  rw [← hfix]
  refine (iSup_le fun v ↦ Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_) :
    T 2 ≤ (Submodule.span k (Set.range fun p : P × g ↦ j p.1 (ι k p.2))).comap π) hD2
  rintro _ ⟨L, hL, rfl⟩
  match L, hL with
  | [], _ =>
    simp only [SetLike.mem_coe, Submodule.mem_comap, List.map_nil, List.prod_nil, hπ₁]
    exact zero_mem _
  | [x], _ =>
    simp only [SetLike.mem_coe, Submodule.mem_comap, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, hπ]
    exact Submodule.subset_span ⟨(v, x), rfl⟩
  | _ :: _ :: _, h => simp at h

/-- The products in two legs span. -/
theorem span_atLeg_mul_atLeg :
    Submodule.span k (Set.range fun p : UniversalEnvelopingAlgebra k g ×
      UniversalEnvelopingAlgebra k g ↦ atLeg (0 : Fin 2) p.1 * atLeg 1 p.2) = ⊤ :=
  top_unique fun T _ ↦ by
    induction T using PiTensorProduct.induction_on with
    | smul_tprod r u =>
      refine Submodule.smul_mem _ r (Submodule.subset_span ⟨(u 0, u 1), ?_⟩)
      dsimp only
      rw [atLeg_mul_atLeg]
      exact congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
    | add a b ha hb => exact add_mem (ha Submodule.mem_top) (hb Submodule.mem_top)

/-- A map of legs that places each leg once takes the copy in a leg to the copy over it. -/
theorem legMap_atLeg {a b : ℕ} {f : Fin b → Option (Fin a)} {i : Fin a} {l : Fin b}
    (hl : ∀ j, f j = some i ↔ j = l) (u : UniversalEnvelopingAlgebra k g) :
    legMap f (atLeg i u) = atLeg l u := by
  refine AlgHom.congr_fun (φ₁ := (legMap f).comp (atLeg i)) (φ₂ := atLeg l)
    (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x ↦ ?_)) u
  change legMap f (leg i x) = leg l x
  rw [legMap_apply_leg, show Finset.univ.filter (fun j ↦ f j = some i) = {l} by ext j; simp [hl],
    Finset.sum_singleton]

/-- A map of legs that doubles a leg applies the coproduct there. -/
theorem legMap_atLeg_double {a b : ℕ} {f : Fin b → Option (Fin a)}
    {h : Fin b → Option (Fin 2)} {i : Fin a} (hh : ∀ j, f j = some i ↔ h j ≠ none)
    (u : UniversalEnvelopingAlgebra k g) :
    legMap f (atLeg i u) = legMap h (comulOne u) := by
  refine AlgHom.congr_fun (φ₁ := (legMap f).comp (atLeg i)) (φ₂ := (legMap h).comp comulOne)
    (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x ↦ ?_)) u
  change legMap f (leg i x) = legMap h (comulOne (ι k x))
  rw [comulOne_ι, map_add, legMap_apply_leg, legMap_apply_leg, legMap_apply_leg,
    ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hh]
    rcases h j with _ | l
    · simp
    · fin_cases l <;> simp
  · simp only [Finset.disjoint_filter]
    exact fun j _ e₀ e₁ ↦ by simp [e₀] at e₁

/-- A map of legs that omits a leg applies the counit there. -/
theorem legMap_atLeg_omit {a b : ℕ} {f : Fin b → Option (Fin a)} {i : Fin a}
    (hf : ∀ j, f j ≠ some i) (x : g) : legMap f (atLeg i (ι k x)) = 0 := by
  rw [atLeg_ι, legMap_apply_leg, Finset.filter_false_of_mem fun j _ ↦ hf j, Finset.sum_empty]

/-- An element of `U(g)^{⊗2}` killed by both counits and primitive in each leg is a tensor in
`g ⊗ g` in those legs. -/
theorem exists_eq_placeTwo [Algebra ℚ k] {D : EnvelopingPower k g 2}
    (hl : legMap ![some (1 : Fin 2)] D = 0) (hr : legMap ![some (0 : Fin 2)] D = 0)
    (h₁ : legMap ![some 0, some 0, some 1] D =
      legMap ![some 0, none, some 1] D + legMap ![none, some 0, some 1] D)
    (h₂ : legMap ![some 0, some 1, some 1] D =
      legMap ![some 0, none, some 1] D + legMap ![some 0, some 1, none] D) :
    ∃ s, placeTwo 0 1 s = D := by
  -- the multiplication of the first two legs, and of the last two
  let M : EnvelopingPower k g 3 →ₗ[k] EnvelopingPower k g 2 := PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebraFin k 3 (EnvelopingPower k g 2)).compLinearMap
      ![(atLeg (0 : Fin 2)).toLinearMap, (atLeg 0).toLinearMap, (atLeg 1).toLinearMap])
  let N : EnvelopingPower k g 3 →ₗ[k] EnvelopingPower k g 2 := PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebraFin k 3 (EnvelopingPower k g 2)).compLinearMap
      ![(atLeg (0 : Fin 2)).toLinearMap, (atLeg 1).toLinearMap, (atLeg 1).toLinearMap])
  have hM : ∀ a b c, M (atLeg 0 a * atLeg 1 b * atLeg 2 c) =
      atLeg 0 (a * b) * atLeg 1 c := fun a b c ↦ by
    rw [atLeg_mul_atLeg_mul_atLeg]
    simp [M, List.ofFn_succ, mul_assoc]
  have hN : ∀ a b c, N (atLeg 0 a * atLeg 1 b * atLeg 2 c) =
      atLeg 0 a * atLeg 1 (b * c) := fun a b c ↦ by
    rw [atLeg_mul_atLeg_mul_atLeg]
    simp [N, List.ofFn_succ]
  have pl : ∀ (f : Fin 3 → Option (Fin 2)) (l m : Fin 3) (_ : ∀ j, f j = some 0 ↔ j = l)
      (_ : ∀ j, f j = some 1 ↔ j = m) (a b : UniversalEnvelopingAlgebra k g),
      legMap f (atLeg 0 a * atLeg 1 b) = atLeg l a * atLeg m b := fun f l m hfl hfm a b ↦ by
    rw [map_mul, legMap_atLeg hfl, legMap_atLeg hfm]
  have MD : M (legMap ![some 0, some 0, some 1] D) = (2 : k) • D := by
    have hid : ∀ (f : Fin 3 → Option (Fin 2)) (l : Fin 3) (_ : l ≠ 2)
        (_ : ∀ j, f j = some 0 ↔ j = l) (_ : ∀ j, f j = some 1 ↔ j = 2) T,
        M (legMap f T) = T := fun f l hl2 hfl hfm T ↦ by
      refine LinearMap.congr_fun (f := M ∘ₗ (legMap f).toLinearMap) (g := LinearMap.id)
        (LinearMap.ext_on_range span_atLeg_mul_atLeg fun p ↦ ?_) T
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply,
        pl f l 2 hfl hfm]
      obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
      · simpa using hM p.1 1 p.2
      · simpa using hM 1 p.1 p.2
    rw [h₁, map_add, hid _ 0 (by decide) (by decide) (by decide),
      hid _ 1 (by decide) (by decide) (by decide), two_smul]
  have ND : N (legMap ![some 0, some 1, some 1] D) = (2 : k) • D := by
    have hid : ∀ (f : Fin 3 → Option (Fin 2)) (l : Fin 3) (_ : l ≠ 0)
        (_ : ∀ j, f j = some 0 ↔ j = 0) (_ : ∀ j, f j = some 1 ↔ j = l) T,
        N (legMap f T) = T := fun f l hl0 hfm hfl T ↦ by
      refine LinearMap.congr_fun (f := N ∘ₗ (legMap f).toLinearMap) (g := LinearMap.id)
        (LinearMap.ext_on_range span_atLeg_mul_atLeg fun p ↦ ?_) T
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply,
        pl f 0 l hfm hfl]
      obtain rfl | rfl : l = 1 ∨ l = 2 := by omega
      · simpa using hN p.1 p.2 1
      · simpa using hN p.1 1 p.2
    rw [h₂, map_add, hid _ 2 (by decide) (by decide) (by decide),
      hid _ 1 (by decide) (by decide) (by decide), two_smul]
  have hl' : legMap ![none, some (1 : Fin 2)] D = 0 := by
    rw [show (![none, some (1 : Fin 2)] : Fin 2 → _) =
      fun j ↦ ((![none, some (0 : Fin 1)] : Fin 2 → _) j).bind ![some (1 : Fin 2)] by decide,
      ← legMap_legMap, hl, map_zero]
  have hr' : legMap ![some (0 : Fin 2), none] D = 0 := by
    rw [show (![some (0 : Fin 2), none] : Fin 2 → _) =
      fun j ↦ ((![some (0 : Fin 1), none] : Fin 2 → _) j).bind ![some (0 : Fin 2)] by decide,
      ← legMap_legMap, hr, map_zero]
  -- the first leg
  let j₀ : UniversalEnvelopingAlgebra k g → UniversalEnvelopingAlgebra k g →ₗ[k]
      EnvelopingPower k g 2 := fun v ↦
    (LinearMap.mulRight k (atLeg 1 v)) ∘ₗ (atLeg 0).toLinearMap
  have first : D ∈ Submodule.span k (Set.range fun p : UniversalEnvelopingAlgebra k g × g ↦
      j₀ p.1 (ι k p.2)) := by
    refine mem_span_ι_of_doubling j₀ (M ∘ₗ (legMap ![some 0, some 0, some 1]).toLinearMap)
      (LinearMap.id - (legMap ![none, some (1 : Fin 2)]).toLinearMap) ?_ ?_ ?_ ?_ MD (by simp [hl'])
    · intro v u
      have key : ∀ T, M (legMap ![some 0, some 1, none] T * atLeg 2 v) =
          atLeg 0 (mulPair T) * atLeg 1 v := fun T ↦ by
        refine LinearMap.congr_fun (f := M ∘ₗ LinearMap.mulRight k (atLeg 2 v) ∘ₗ
            (legMap ![some (0 : Fin 2), some 1, none]).toLinearMap)
          (g := LinearMap.mulRight k (atLeg (1 : Fin 2) v) ∘ₗ (atLeg 0).toLinearMap ∘ₗ mulPair)
          (LinearMap.ext_on_range span_atLeg_mul_atLeg fun p ↦ ?_) T
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
          pl ![some 0, some 1, none] 0 1 (by decide) (by decide), hM, mulPair_atLeg]
      simp only [j₀, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
        map_mul, legMap_atLeg_double (f := ![some (0 : Fin 2), some 0, some 1])
          (h := ![some 0, some 1, none]) (i := 0) (by decide),
        legMap_atLeg (f := ![some (0 : Fin 2), some 0, some 1]) (i := 1) (l := 2) (by decide), key]
      rfl
    · intro v
      simp [j₀, legMap_atLeg (f := ![none, some (1 : Fin 2)]) (i := 1) (l := 1) (by decide)]
    · intro v x
      simp only [j₀, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, map_mul,
        legMap_atLeg_omit (f := ![none, some (1 : Fin 2)]) (i := 0) (by decide), zero_mul,
        sub_zero]
    · rw [show (Set.range fun p : UniversalEnvelopingAlgebra k g × _ ↦ j₀ p.1 p.2) =
          Set.range fun p : UniversalEnvelopingAlgebra k g × UniversalEnvelopingAlgebra k g ↦
            atLeg (0 : Fin 2) p.1 * atLeg 1 p.2 by
        ext T
        simp only [Set.mem_range, Prod.exists, j₀, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          LinearMap.mulRight_apply]
        exact exists_comm, span_atLeg_mul_atLeg]
      exact Submodule.mem_top
  -- the second leg
  let j₁ : g → UniversalEnvelopingAlgebra k g →ₗ[k] EnvelopingPower k g 2 := fun x ↦
    (LinearMap.mulLeft k (atLeg 0 (ι k x))) ∘ₗ (atLeg 1).toLinearMap
  have second : D ∈ Submodule.span k (Set.range fun p : g × g ↦ j₁ p.1 (ι k p.2)) := by
    refine mem_span_ι_of_doubling j₁ (N ∘ₗ (legMap ![some 0, some 1, some 1]).toLinearMap)
      (LinearMap.id - (legMap ![some (0 : Fin 2), none]).toLinearMap) ?_ ?_ ?_ ?_ ND (by simp [hr'])
    · intro x u
      have key : ∀ T, N (atLeg 0 (ι k x) * legMap ![none, some 0, some 1] T) =
          atLeg 0 (ι k x) * atLeg 1 (mulPair T) := fun T ↦ by
        refine LinearMap.congr_fun (f := N ∘ₗ LinearMap.mulLeft k (atLeg 0 (ι k x)) ∘ₗ
            (legMap ![none, some (0 : Fin 2), some 1]).toLinearMap)
          (g := LinearMap.mulLeft k (atLeg (0 : Fin 2) (ι k x)) ∘ₗ (atLeg 1).toLinearMap ∘ₗ mulPair)
          (LinearMap.ext_on_range span_atLeg_mul_atLeg fun p ↦ ?_) T
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
          pl ![none, some 0, some 1] 1 2 (by decide) (by decide), ← mul_assoc, hN, mulPair_atLeg]
      simp only [j₁, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
        map_mul, legMap_atLeg_double (f := ![some (0 : Fin 2), some 1, some 1])
          (h := ![none, some 0, some 1]) (i := 1) (by decide),
        legMap_atLeg (f := ![some (0 : Fin 2), some 1, some 1]) (i := 0) (l := 0) (by decide), key]
      rfl
    · intro v
      simp [j₁, legMap_atLeg (f := ![some (0 : Fin 2), none]) (i := 0) (l := 0) (by decide)]
    · intro x y
      simp only [j₁, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply, map_mul,
        legMap_atLeg_omit (f := ![some (0 : Fin 2), none]) (i := 1) (by decide), mul_zero,
        sub_zero]
    · refine Submodule.span_mono ?_ first
      rintro _ ⟨⟨v, x⟩, rfl⟩
      exact ⟨(x, v), rfl⟩
  refine (Submodule.span_le (p := LinearMap.range (placeTwo (k := k) (g := g) (0 : Fin 2) 1))).2
    ?_ second
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact ⟨x ⊗ₜ y, rfl⟩

end Canon.FiniteType.EnvelopingPower

end
