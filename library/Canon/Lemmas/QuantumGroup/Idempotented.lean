/-
Basic properties of the idempotented quantum group: classes of homogeneous elements, the
category laws, the defining relations, weight representations.
-/
import Canon.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.LadderModel
import Canon.Lemmas.QuantumGroup.RankOne
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.LaurentSubalgebra

/-!
# Lemmas on the idempotented quantum group `U̇`

* `QuantumGroup.UdotOver.mk`: the class in `1_mu U̇ 1_lam` of a combination of words of weight `ν`
  with `lam + ν = mu`; it is surjective (`mk_surjective`), its kernel is the relation ideal
  (`mk_eq_zero_iff`) and it turns products into products (`comp_mk`).
* `QuantumGroup.UdotOver.one_comp`, `comp_one`, `comp_assoc`: `U̇` is a category.
* `QuantumGroup.UdotOver.rep_apply_eq_zero_of_mem_relIdeal`, `evalFrom`, `mkFrom_ne_zero_of_rep`:
  weight representations of `U̇`; a class that acts non-trivially in one is non-zero.
* `QuantumGroup.UdotOver.divWord_EF_sub_FE`: the relation `(E_i F_i - F_i E_i) 1_λ = [⟨h_i, λ⟩] 1_λ`.
* `QuantumGroup.UdotOver.rankOne_ladder_apply_eq_zero`: ladder modules are weight representations of
  `U̇` in rank one.
-/

namespace QuantumGroup

open Udot (wtDiv)

namespace UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ) (k : Type*) [Field k] (q : kˣ)

/-- Every element of `U̇ 1_lam` is the class of an element of the free algebra. -/
theorem mkFrom_surjective (lam : X) : Function.Surjective (mkFrom C α h k q lam) :=
  Submodule.mkQ_surjective _

theorem mkFrom_eq_zero_iff (lam : X) (a : FreeAlgebra k (ℤˣ × I)) :
    mkFrom C α h k q lam a = 0 ↔ a ∈ relIdeal C α h k q lam :=
  Submodule.Quotient.mk_eq_zero _

theorem mkFrom_smul (lam : X) (c : k) (a : FreeAlgebra k (ℤˣ × I)) :
    mkFrom C α h k q lam (c • a) = c • mkFrom C α h k q lam a := by
  rw [← algebraMap_smul (FreeAlgebra k (ℤˣ × I)) c a, map_smul, algebraMap_smul]

/-- The class in `1_mu U̇ 1_lam` of an element of the free algebra that is a combination of words
of weight `ν`, where `lam + ν = mu`. -/
noncomputable def mk (lam mu ν : X) (hν : lam + ν = mu) : wtSpan α k ν →ₗ[k] Hom C α h k q lam mu where
  toFun a := ⟨mkFrom C α h k q lam a.1, mkFrom_mem_of_mem_wtSpan C α h k q lam mu a.2 hν⟩
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)
  map_smul' c a := Subtype.ext (mkFrom_smul C α h k q lam c a.1)

theorem coe_mk (lam mu ν : X) (hν : lam + ν = mu) (a : wtSpan α k ν) :
    (mk C α h k q lam mu ν hν a).1 = mkFrom C α h k q lam a.1 :=
  rfl

theorem mk_surjective (lam mu ν : X) (hν : lam + ν = mu) :
    Function.Surjective (mk C α h k q lam mu ν hν) := by
  rintro ⟨y, hy⟩
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨⟨word k v, Submodule.subset_span ⟨v, add_left_cancel (hv.trans hν.symm), rfl⟩⟩, rfl⟩
  | zero => exact ⟨0, Subtype.ext (map_zero _)⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    refine ⟨a' + b', ?_⟩
    rw [map_add, ha', hb']; rfl
  | smul c a _ ha =>
    obtain ⟨a', ha'⟩ := ha
    refine ⟨c • a', ?_⟩
    rw [map_smul, ha']; rfl

theorem mk_eq_zero_iff (lam mu ν : X) (hν : lam + ν = mu) (a : wtSpan α k ν) :
    mk C α h k q lam mu ν hν a = 0 ↔ a.1 ∈ relIdeal C α h k q lam := by
  rw [← mkFrom_eq_zero_iff, ← coe_mk C α h k q lam mu ν hν a]
  exact ⟨fun h0 => by rw [h0]; rfl, fun h0 => Subtype.ext h0⟩

/-- The product of classes is the class of the product. -/
theorem comp_mk (lam mu nu ν ν' : X) (hν : mu + ν = nu) (hν' : lam + ν' = mu)
    (a : wtSpan α k ν) (b : wtSpan α k ν') :
    comp C α h k q lam mu nu (mk C α h k q mu nu ν hν a) (mk C α h k q lam mu ν' hν' b) =
      mk C α h k q lam nu (ν + ν') (by rw [← hν, ← hν', add_assoc, add_comm ν])
        ⟨a.1 * b.1, mul_mem_wtSpan α k a.2 b.2⟩ := by
  apply Subtype.ext
  exact (mulFrom_mkFrom C α h k q lam mu _ _ a.1).trans (smul_mkFrom C α h k q lam a.1 b.1)

theorem one_eq_mk (lam : X) :
    one C α h k q lam = mk C α h k q lam lam 0 (add_zero lam) ⟨1, one_mem_wtSpan α k⟩ :=
  rfl

theorem one_comp (lam mu : X) (x : Hom C α h k q lam mu) :
    comp C α h k q lam mu mu (one C α h k q mu) x = x := by
  obtain ⟨a, rfl⟩ := mk_surjective C α h k q lam mu (mu - lam) (by abel) x
  rw [one_eq_mk, comp_mk]
  apply Subtype.ext
  simp [coe_mk]

theorem comp_one (lam mu : X) (x : Hom C α h k q lam mu) :
    comp C α h k q lam lam mu x (one C α h k q lam) = x := by
  obtain ⟨a, rfl⟩ := mk_surjective C α h k q lam mu (mu - lam) (by abel) x
  rw [one_eq_mk, comp_mk]
  apply Subtype.ext
  simp [coe_mk]

theorem comp_assoc (lam mu nu ξ : X) (x : Hom C α h k q nu ξ) (y : Hom C α h k q mu nu)
    (z : Hom C α h k q lam mu) :
    comp C α h k q lam mu ξ (comp C α h k q mu nu ξ x y) z =
      comp C α h k q lam nu ξ x (comp C α h k q lam mu nu y z) := by
  obtain ⟨a, rfl⟩ := mk_surjective C α h k q nu ξ (ξ - nu) (by abel) x
  obtain ⟨b, rfl⟩ := mk_surjective C α h k q mu nu (nu - mu) (by abel) y
  obtain ⟨c, rfl⟩ := mk_surjective C α h k q lam mu (mu - lam) (by abel) z
  rw [comp_mk, comp_mk, comp_mk, comp_mk]
  apply Subtype.ext
  simp [coe_mk, mul_assoc]


section Representation

variable {C α h k q} {M : Type*} [AddCommGroup M] [Module k M]
  (φ : FreeAlgebra k (ℤˣ × I) →ₐ[k] Module.End k M) (V : X → Submodule k M)

/-- The image of a word under a representation in which the letters shift a family of subspaces
by their weights maps `V μ` to `V (μ + wt w)`. -/
theorem rep_word_apply_mem
    (hstep : ∀ (s : ℤˣ × I) (μ : X) (v : M), v ∈ V μ →
      φ (FreeAlgebra.ι k s) v ∈ V (μ + ((s.1 : ℤˣ) : ℤ) • α s.2))
    (w : List (ℤˣ × I)) (μ : X) (v : M) (hv : v ∈ V μ) :
    φ (word k w) v ∈ V (μ + wt α w) := by
  have := prod_map_apply_mem (fun s => φ (FreeAlgebra.ι k s)) V
    (fun s : ℤˣ × I => ((s.1 : ℤˣ) : ℤ) • α s.2) hstep w μ v hv
  rwa [word, map_list_prod, List.map_map]

/-- **Weight representations of `U̇`.**  Let the free algebra on the letters `E_i`, `F_i` act on
a vector space with a family of subspaces `V μ` such that the letters shift the subspaces by
their weights and, on `V μ`, `E_i F_i - F_i E_i` acts as `[⟨h_i, μ⟩]_(q_i)`, `E_i F_j - F_j E_i`
acts as zero for `i ≠ j`, and the quantum Serre elements act as zero.  Then, for a root datum,
every element of the left ideal defining `U̇ 1_lam` kills every vector of `V lam`. -/
theorem rep_apply_eq_zero_of_mem_relIdeal (hroot : ∀ i j, h i (α j) = C.cartan i j)
    (hstep : ∀ (s : ℤˣ × I) (μ : X) (v : M), v ∈ V μ →
      φ (FreeAlgebra.ι k s) v ∈ V (μ + ((s.1 : ℤˣ) : ℤ) • α s.2))
    (hEF : ∀ (i : I) (μ : X) (v : M), v ∈ V μ →
      φ (FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, i) -
        FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, i)) v = qInt (q ^ C.d i) (h i μ) • v)
    (hEF' : ∀ (i j : I), i ≠ j → ∀ (μ : X) (v : M), v ∈ V μ →
      φ (FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, j) -
        FreeAlgebra.ι k (-1, j) * FreeAlgebra.ι k (1, i)) v = 0)
    (hS : ∀ (e : ℤˣ) (i j : I), i ≠ j → ∀ (μ : X) (v : M), v ∈ V μ →
      φ (qSerre k (q ^ C.d i) (C.serreExp i j) (FreeAlgebra.ι k (e, i))
        (FreeAlgebra.ι k (e, j))) v = 0)
    {lam : X} {v : M} (hv : v ∈ V lam) {a : FreeAlgebra k (ℤˣ × I)}
    (ha : a ∈ relIdeal C α h k q lam) : φ a v = 0 := by
  refine apply_eq_zero_of_mem_span φ _ v ?_ ha
  rintro s (((⟨i, w, rfl⟩ | ⟨i, j, w, hij, rfl⟩) | ⟨e, i, j, w, hij, rfl⟩) | hs)
  · have hw := rep_word_apply_mem φ V hstep w lam v hv
    rw [map_mul, Module.End.mul_apply, map_sub, LinearMap.sub_apply, hEF i _ _ hw,
      AlgHom.commutes, Module.algebraMap_end_apply, sub_self]
  · have hw := rep_word_apply_mem φ V hstep w lam v hv
    rw [map_mul, Module.End.mul_apply, hEF' i j hij _ _ hw]
  · have hw := rep_word_apply_mem φ V hstep w lam v hv
    rw [map_mul, Module.End.mul_apply, hS e i j hij _ _ hw]
  · exact absurd hroot hs

/-- Evaluation of `U̇ 1_lam` on a vector killed by the relations: the class of `a` is sent to
`φ a v`. -/
noncomputable def evalFrom (lam : X) (v : M)
    (hv : ∀ a ∈ relIdeal C α h k q lam, φ a v = 0) : From C α h k q lam →ₗ[k] M :=
  ((relIdeal C α h k q lam).restrictScalars k).liftQ
    ((LinearMap.applyₗ v : Module.End k M →ₗ[k] M).comp φ.toLinearMap) fun a ha => hv a ha

theorem evalFrom_mkFrom (lam : X) (v : M) (hv : ∀ a ∈ relIdeal C α h k q lam, φ a v = 0)
    (a : FreeAlgebra k (ℤˣ × I)) :
    evalFrom φ lam v hv (mkFrom C α h k q lam a) = φ a v :=
  rfl

/-- An element of the free algebra that does not kill a vector killed by the relations has a
non-zero class in `U̇ 1_lam`. -/
theorem mkFrom_ne_zero_of_rep (lam : X) (v : M) (hv : ∀ a ∈ relIdeal C α h k q lam, φ a v = 0)
    {a : FreeAlgebra k (ℤˣ × I)} (ha : φ a v ≠ 0) : mkFrom C α h k q lam a ≠ 0 := by
  intro h0
  apply ha
  rw [← evalFrom_mkFrom φ lam v hv a, h0, map_zero]

end Representation


section Relations

/-- The inclusion of `1_mu U̇ 1_lam` into `U̇ 1_lam`. -/
noncomputable def valₗ (lam mu : X) : Hom C α h k q lam mu →ₗ[k] From C α h k q lam :=
  (homSubmodule C α h k q lam mu).subtype

theorem valₗ_injective (lam mu : X) : Function.Injective (valₗ C α h k q lam mu) :=
  Subtype.val_injective

theorem valₗ_mk (lam mu ν : X) (hν : lam + ν = mu) (a : wtSpan α k ν) :
    valₗ C α h k q lam mu (mk C α h k q lam mu ν hν a) = mkFrom C α h k q lam a.1 :=
  rfl

theorem valₗ_divWord (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + wtDiv α w = mu) :
    valₗ C α h k q lam mu (divWord C α h k q w lam mu hw) =
      mkFrom C α h k q lam (divWordFree C k q w) :=
  rfl

theorem valₗ_one (lam : X) :
    valₗ C α h k q lam lam (one C α h k q lam) = mkFrom C α h k q lam 1 :=
  rfl

theorem divWord_eq_mk (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + wtDiv α w = mu) :
    divWord C α h k q w lam mu hw =
      mk C α h k q lam mu (wtDiv α w) hw
        ⟨divWordFree C k q w, divWordFree_mem_wtSpan C α k q w⟩ :=
  rfl

/-- The empty product of divided powers is the idempotent `1_lam`. -/
theorem divWord_nil (lam : X) (hw : lam + wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam) :
    divWord C α h k q [] lam lam hw = one C α h k q lam := by
  apply valₗ_injective
  rw [valₗ_divWord, valₗ_one]
  simp [divWordFree]

theorem wtDiv_cons (s : ℤˣ × I × ℕ) (w : List (ℤˣ × I × ℕ)) :
    wtDiv α (s :: w) = ((s.2.2 : ℤ) * ((s.1 : ℤˣ) : ℤ)) • α s.2.1 + wtDiv α w := by
  simp [wtDiv]

theorem wtDiv_append (u v : List (ℤˣ × I × ℕ)) :
    wtDiv α (u ++ v) = wtDiv α u + wtDiv α v := by
  simp [wtDiv]

theorem divWordFree_append (u v : List (ℤˣ × I × ℕ)) :
    divWordFree C k q (u ++ v) = divWordFree C k q u * divWordFree C k q v := by
  simp [divWordFree]

/-- The product of two products of divided powers is the product of divided powers of the
concatenated sequence. -/
theorem comp_divWord (lam mu nu : X) (u v : List (ℤˣ × I × ℕ))
    (hu : mu + wtDiv α u = nu) (hv : lam + wtDiv α v = mu) (huv : lam + wtDiv α (u ++ v) = nu) :
    comp C α h k q lam mu nu (divWord C α h k q u mu nu hu) (divWord C α h k q v lam mu hv) =
      divWord C α h k q (u ++ v) lam nu huv := by
  rw [divWord_eq_mk, divWord_eq_mk, comp_mk]
  apply valₗ_injective
  rw [valₗ_mk, valₗ_divWord, divWordFree_append]

/-- A linear relation between products of divided powers that holds modulo the relation ideal
holds in `1_mu U̇ 1_lam`. -/
theorem sum_smul_divWord_eq_zero {ι : Type*} (s : Finset ι) (c : ι → k)
    (w : ι → List (ℤˣ × I × ℕ)) (lam mu : X) (hw : ∀ t, lam + wtDiv α (w t) = mu)
    (hmem : ∑ t ∈ s, c t • divWordFree C k q (w t) ∈ relIdeal C α h k q lam) :
    ∑ t ∈ s, c t • divWord C α h k q (w t) lam mu (hw t) = 0 := by
  apply valₗ_injective
  rw [map_sum, map_zero]
  simp_rw [map_smul, valₗ_divWord, ← mkFrom_smul]
  rw [← map_sum]
  exact (mkFrom_eq_zero_iff C α h k q lam _).2 hmem

theorem wt_nil : wt α ([] : List (ℤˣ × I)) = 0 := by
  simp [wt]

theorem word_nil : word k ([] : List (ℤˣ × I)) = 1 := by
  simp [word]

/-- The commutator relation `(E_i F_i - F_i E_i) 1_lam = [⟨h_i, lam⟩]_(q_i) 1_lam` of `U̇`. -/
theorem divWord_EF_sub_FE (i : I) (lam : X)
    (hw : lam + wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] = lam)
    (hw' : lam + wtDiv α [((-1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1)] = lam) :
    divWord C α h k q [(1, i, 1), (-1, i, 1)] lam lam hw -
        divWord C α h k q [(-1, i, 1), (1, i, 1)] lam lam hw' =
      qInt (q ^ C.d i) (h i lam) • one C α h k q lam := by
  apply valₗ_injective
  rw [map_sub, map_smul, valₗ_divWord, valₗ_divWord, valₗ_one, ← map_sub, ← mkFrom_smul,
    ← sub_eq_zero, ← map_sub, mkFrom_eq_zero_iff]
  apply Submodule.subset_span
  refine Or.inl (Or.inl (Or.inl ⟨i, [], ?_⟩))
  simp only [divWordFree, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    dividedPower_one, wt_nil, word_nil, add_zero, Algebra.smul_def]

/-- The relation `E_i F_j 1_lam = F_j E_i 1_lam` of `U̇` for `i ≠ j`. -/
theorem divWord_EF_eq_FE {i j : I} (hij : i ≠ j) (lam mu : X)
    (hw : lam + wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), j, 1)] = mu)
    (hw' : lam + wtDiv α [((-1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = mu) :
    divWord C α h k q [(1, i, 1), (-1, j, 1)] lam mu hw =
      divWord C α h k q [(-1, j, 1), (1, i, 1)] lam mu hw' := by
  apply valₗ_injective
  rw [valₗ_divWord, valₗ_divWord, ← sub_eq_zero, ← map_sub, mkFrom_eq_zero_iff]
  apply Submodule.subset_span
  refine Or.inl (Or.inl (Or.inr ⟨i, j, [], hij, ?_⟩))
  simp only [divWordFree, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    dividedPower_one, word_nil]

/-- The quantum Serre elements lie in the relation ideal. -/
theorem qSerre_mem_relIdeal (e : ℤˣ) {i j : I} (hij : i ≠ j) (lam : X) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (FreeAlgebra.ι k (e, i)) (FreeAlgebra.ι k (e, j)) ∈
      relIdeal C α h k q lam := by
  apply Submodule.subset_span
  exact Or.inl (Or.inr ⟨e, i, j, [], hij, by rw [word_nil, mul_one]⟩)

end Relations


section DividedPower

theorem laurentEval_T (n : ℤ) :
    laurentEval k q (LaurentPolynomial.T n) = ((q ^ n : kˣ) : k) :=
  LaurentPolynomial.eval₂_T _ _ n

theorem laurentEval_C (n : ℤ) : laurentEval k q (LaurentPolynomial.C n) = (n : k) := by
  rw [laurentEval, LaurentPolynomial.eval₂_C]
  rfl

/-- The variable `T` of `ℤ[T, T⁻¹]` acts on `U̇` as `q`. -/
theorem T_smul (lam mu : X) (n : ℤ) (x : Hom C α h k q lam mu) :
    (LaurentPolynomial.T n : LaurentPolynomial ℤ) • x = ((q ^ n : kˣ) : k) • x := by
  change laurentEval k q (LaurentPolynomial.T n) • x = _
  rw [laurentEval_T]

theorem laurent_smul_def (lam mu : X) (c : LaurentPolynomial ℤ) (x : Hom C α h k q lam mu) :
    c • x = laurentEval k q c • x :=
  rfl

theorem divWordFree_singleton (e : ℤˣ) (i : I) (a : ℕ) :
    divWordFree C k q [(e, i, a)] = dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (e, i)) a := by
  simp [divWordFree]

theorem divWordFree_replicate (e : ℤˣ) (i : I) (a : ℕ) :
    divWordFree C k q (List.replicate a (e, i, 1)) = FreeAlgebra.ι k (e, i) ^ a := by
  simp [divWordFree, dividedPower_one]

theorem wtDiv_replicate (e : ℤˣ) (i : I) (a : ℕ) :
    wtDiv α (List.replicate a (e, i, 1)) = wtDiv α [(e, i, a)] := by
  induction a with
  | zero => simp [wtDiv]
  | succ a ih =>
    rw [List.replicate_succ, wtDiv_cons, ih]
    simp [wtDiv, add_smul, add_mul, add_comm]

/-- `[a]! E_i^(a) 1_lam = E_i^a 1_lam`: the divided power times the quantum factorial is the
power, when the quantum factorial is non-zero in `k`. -/
theorem qFactorial_smul_divWord (e : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
    (hw : lam + wtDiv α [(e, i, a)] = mu)
    (hw' : lam + wtDiv α (List.replicate a (e, i, 1)) = mu)
    (ha : qFactorial (q ^ C.d i) a ≠ 0) :
    qFactorial (q ^ C.d i) a • divWord C α h k q [(e, i, a)] lam mu hw =
      divWord C α h k q (List.replicate a (e, i, 1)) lam mu hw' := by
  apply valₗ_injective
  rw [map_smul, valₗ_divWord, valₗ_divWord, ← mkFrom_smul, divWordFree_singleton,
    divWordFree_replicate, qFactorial_smul_dividedPower _ _ ha]

/-- The ring homomorphism `T ↦ q` sends the unit `T` to the unit `q`. -/
theorem map_unit_T :
    Units.map (laurentEval k q : LaurentPolynomial ℤ →* k) (LaurentPolynomial.isUnit_T 1).unit =
      q := by
  apply Units.ext
  rw [Units.coe_map, IsUnit.unit_spec, MonoidHom.coe_coe, laurentEval_T, zpow_one]

/-- The ring homomorphism `T ↦ q` sends the quantum integer `[n]` at `T ^ d` to the quantum
integer `[n]` at `q ^ d`. -/
theorem laurentEval_qInt (d : ℕ) (n : ℤ) :
    laurentEval k q (qInt ((LaurentPolynomial.isUnit_T 1).unit ^ d) n) = qInt (q ^ d) n := by
  rw [map_qInt, map_pow, map_unit_T]

/-- The ring homomorphism `T ↦ q` sends the quantum factorial at `T ^ d` to the quantum
factorial at `q ^ d`. -/
theorem laurentEval_qFactorial (d : ℕ) (n : ℕ) :
    laurentEval k q (qFactorial ((LaurentPolynomial.isUnit_T 1).unit ^ d) n) =
      qFactorial (q ^ d) n := by
  rw [map_qFactorial, map_pow, map_unit_T]

/-- The ring homomorphism `T ↦ q` sends the Gaussian binomial at `T ^ d` to the Gaussian
binomial at `q ^ d`. -/
theorem laurentEval_qBinomial (d : ℕ) (n l : ℕ) :
    laurentEval k q (qBinomial ((LaurentPolynomial.isUnit_T 1).unit ^ d) n l) =
      qBinomial (q ^ d) n l := by
  rw [map_qBinomial, map_pow, map_unit_T]

/-- The unit `T ^ d` of `ℤ[T, T⁻¹]`, written out. -/
theorem val_unit_T_pow (d : ℕ) :
    (((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ d : (LaurentPolynomial ℤ)ˣ) :
      LaurentPolynomial ℤ) = LaurentPolynomial.T d := by
  rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, LaurentPolynomial.T_pow, mul_one]

/-- The inverse of the unit `T ^ d` of `ℤ[T, T⁻¹]`, written out. -/
theorem val_unit_T_pow_inv (d : ℕ) :
    ((((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ d)⁻¹ : (LaurentPolynomial ℤ)ˣ) :
      LaurentPolynomial ℤ) = LaurentPolynomial.T (-(d : ℤ)) := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [val_unit_T_pow, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

/-- The quantum integer `[2]` at `T ^ d` is `T ^ d + T ^ (-d)`. -/
theorem qInt_unit_T_pow_two (d : ℕ) :
    qInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ d) 2 =
      LaurentPolynomial.T (d : ℤ) + LaurentPolynomial.T (-(d : ℤ)) := by
  rw [qInt_two, val_unit_T_pow, val_unit_T_pow_inv]

/-- The quantum factorial `[2]!` at `T ^ d` is `T ^ d + T ^ (-d)`. -/
theorem qFactorial_unit_T_pow_two (d : ℕ) :
    qFactorial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ d) 2 =
      LaurentPolynomial.T (d : ℤ) + LaurentPolynomial.T (-(d : ℤ)) := by
  rw [qFactorial_two, val_unit_T_pow, val_unit_T_pow_inv]

end DividedPower

section RankOne

variable {k : Type*} [Field k] (q : kˣ)

/-- For a Cartan datum with one simple root, the weights `ℤ` with simple root `2` and simple
coroot the identity are a root datum: `⟨h, α⟩ = 2`. -/
theorem rankOne_rootDatum (C : CartanDatum (Fin 1)) (i j : Fin 1) :
    (fun _ : Fin 1 => AddMonoidHom.id ℤ) i ((fun _ : Fin 1 => (2 : ℤ)) j) = C.cartan i j := by
  rw [Subsingleton.elim j i, C.cartan_diag]
  rfl

/-- **Ladder modules of `U̇` in rank one.**  For a Cartan datum with one simple root, weights
`ℤ`, simple root `2` and simple coroot the identity, a ladder module whose coefficients satisfy
`c (m + 1) * d m - d (m - 1) * c m = [Λ - 2 m]_(q_i)` for all `m` is a weight representation of
`U̇` in which the delta function at `m` has weight `Λ - 2 m`: the relations at the right weight
`Λ - 2 m₀` kill the delta functions at `m₀`. -/
theorem rankOne_ladder_apply_eq_zero (C : CartanDatum (Fin 1)) (c d : ℤ → k) (Λ : ℤ)
    (hcd : ∀ m, c (m + 1) * d m - d (m - 1) * c m = qInt (q ^ C.d 0) (Λ - 2 * m)) (m₀ : ℤ)
    (x : k) {a : FreeAlgebra k (ℤˣ × Fin 1)}
    (ha : a ∈ relIdeal C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q (Λ - 2 * m₀)) :
    Ladder.rep c d a (Pi.single m₀ x) = 0 := by
  refine Ladder.apply_eq_zero_of_mem_span_rankOne c d Λ (fun n => qInt (q ^ C.d 0) n) hcd m₀ x
    _ ?_ ha
  rintro s (((⟨i, w, rfl⟩ | ⟨i, j, w, hij, rfl⟩) | ⟨e, i, j, w, hij, rfl⟩) | hs)
  · rw [Subsingleton.elim i 0]
    exact ⟨0, 0, w, rfl⟩
  · exact absurd (Subsingleton.elim i j) hij
  · exact absurd (Subsingleton.elim i j) hij
  · exact absurd (rankOne_rootDatum C) hs

/-- An element of the free algebra that does not kill a delta function of a ladder module of
`U̇` in rank one has a non-zero class in `U̇ 1_lam`, where `lam = Λ - 2 m₀` is the weight of the
delta function. -/
theorem rankOne_mkFrom_ne_zero (C : CartanDatum (Fin 1)) (c d : ℤ → k) (Λ : ℤ)
    (hcd : ∀ m, c (m + 1) * d m - d (m - 1) * c m = qInt (q ^ C.d 0) (Λ - 2 * m)) (m₀ lam : ℤ)
    (hlam : Λ - 2 * m₀ = lam) {a : FreeAlgebra k (ℤˣ × Fin 1)}
    (ha : Ladder.rep c d a (Pi.single m₀ 1) ≠ 0) :
    mkFrom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q lam a ≠ 0 := by
  subst hlam
  exact mkFrom_ne_zero_of_rep (Ladder.rep c d) _ (Pi.single m₀ 1)
    (fun a ha => rankOne_ladder_apply_eq_zero q C c d Λ hcd m₀ 1 ha) ha

/-- In rank one all powers `F^n 1_lam` are non-zero in `U̇`, over every field and for every unit
`q`: they act non-trivially on the Verma ladder of highest weight `lam`. -/
theorem rankOne_divWord_F_ne_zero (C : CartanDatum (Fin 1)) (n : ℕ) (lam mu : ℤ)
    (hw : lam + wtDiv (fun _ : Fin 1 => (2 : ℤ)) (List.replicate n ((-1 : ℤˣ), (0 : Fin 1), 1)) =
      mu) :
    divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
      (List.replicate n (-1, 0, 1)) lam mu hw ≠ 0 := by
  intro h0
  have h1 := congrArg (valₗ C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q lam mu) h0
  rw [valₗ_divWord, map_zero, divWordFree_replicate] at h1
  refine rankOne_mkFrom_ne_zero q C (fun m => qInt (q ^ C.d 0) m * qInt (q ^ C.d 0) (lam - m + 1))
    (fun _ => 1) lam (verma_ladder (q ^ C.d 0) lam) 0 lam (by ring) ?_ h1
  rw [Ladder.rep_ι_neg_one_pow_single]
  simp

/-- In rank one all powers `E^n 1_lam` are non-zero in `U̇`, over every field and for every unit
`q`: they act non-trivially on the dual Verma ladder of lowest weight `lam`. -/
theorem rankOne_divWord_E_ne_zero (C : CartanDatum (Fin 1)) (n : ℕ) (lam mu : ℤ)
    (hw : lam + wtDiv (fun _ : Fin 1 => (2 : ℤ)) (List.replicate n ((1 : ℤˣ), (0 : Fin 1), 1)) =
      mu) :
    divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
      (List.replicate n (1, 0, 1)) lam mu hw ≠ 0 := by
  intro h0
  have h1 := congrArg (valₗ C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q lam mu) h0
  rw [valₗ_divWord, map_zero, divWordFree_replicate] at h1
  refine rankOne_mkFrom_ne_zero q C (fun _ => 1)
    (fun m => qInt (q ^ C.d 0) (m + 1) * qInt (q ^ C.d 0) (lam - m)) lam
    (dual_verma_ladder (q ^ C.d 0) lam) 0 lam (by ring) ?_ h1
  rw [Ladder.rep_ι_one_pow_single]
  simp

/-- In rank one the idempotents `1_lam` are non-zero in `U̇`. -/
theorem rankOne_one_ne_zero (C : CartanDatum (Fin 1)) (lam : ℤ) :
    one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q lam ≠ 0 := by
  have h := rankOne_divWord_E_ne_zero q C 0 lam lam (by simp [wtDiv])
  exact fun h1 => h ((divWord_nil C _ _ k q lam _).trans h1)

/-- In rank one the weight of every word is even: there are no non-zero elements of `U̇` between
two weights whose difference is odd. -/
theorem rankOne_hom_eq_zero_of_odd (C : CartanDatum (Fin 1)) (lam mu : ℤ) (hodd : ¬ 2 ∣ mu - lam)
    (x : Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q lam mu) : x = 0 := by
  have hbot : homSubmodule C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q lam mu = ⊥ := by
    rw [homSubmodule, Submodule.span_eq_bot]
    rintro _ ⟨v, hv, rfl⟩
    exfalso
    apply hodd
    have hev : ∀ w : List (ℤˣ × Fin 1), (2 : ℤ) ∣ wt (fun _ : Fin 1 => (2 : ℤ)) w := by
      intro w
      induction w with
      | nil => simp [wt]
      | cons s w ih =>
        have : wt (fun _ : Fin 1 => (2 : ℤ)) (s :: w) =
            ((s.1 : ℤˣ) : ℤ) * 2 + wt (fun _ : Fin 1 => (2 : ℤ)) w := by simp [wt]
        rw [this]
        exact dvd_add (Dvd.intro_left _ rfl) ih
    have : mu - lam = wt (fun _ : Fin 1 => (2 : ℤ)) v := by rw [← hv]; ring
    rw [this]
    exact hev v
  obtain ⟨y, hy⟩ := x
  apply Subtype.ext
  have : y ∈ (⊥ : Submodule k (From C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q lam)) :=
    hbot ▸ hy
  exact (Submodule.mem_bot k).1 this

end RankOne

section TwoDim

variable {k : Type*} [Field k] (q : kˣ)

/-- The weights of the two-dimensional ladder module: the delta function at `0` has weight `1`,
the delta function at `1` has weight `-1`, and no other delta function has a weight. -/
def twoDimWt (m : ℤ) : Option ℤ :=
  if m = 0 then some 1 else if m = 1 then some (-1) else none

/-- **The two-dimensional module of `U̇` in rank one.**  In the ladder module in which the
raising letter sends `δ_1` to `δ_0`, the lowering letter sends `δ_0` to `δ_1`, and both kill all
other delta functions, the relations of `U̇` at the right weight `1` kill `δ_0`. -/
theorem twoDim_apply_eq_zero (C : CartanDatum (Fin 1)) {a : FreeAlgebra k (ℤˣ × Fin 1)}
    (ha : a ∈ relIdeal C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q 1) :
    Ladder.rep (Pi.single 1 1) (Pi.single 0 1) a (Pi.single 0 1 : ℤ → k) = 0 := by
  refine rep_apply_eq_zero_of_mem_relIdeal (C := C) (q := q)
    (Ladder.rep (Pi.single (1 : ℤ) (1 : k)) (Pi.single (0 : ℤ) (1 : k)))
    (fun μ : ℤ => Ladder.wtSub twoDimWt (some μ)) (rankOne_rootDatum C) ?_ ?_ ?_ ?_ (lam := 1)
    ?_ ha
  · rintro ⟨e, i⟩ μ f hf
    rcases Int.units_eq_one_or e with rfl | rfl
    · rw [Ladder.rep_ι_one]
      intro m hm
      rw [Ladder.eOp_apply]
      by_cases h1 : m + 1 = 1
      · have hm0 : m = 0 := by omega
        subst hm0
        have hμ : μ ≠ -1 := by
          intro h
          apply hm
          simp [twoDimWt, h]
        rw [zero_add, hf 1 (by simp [twoDimWt]; omega), mul_zero]
      · rw [Pi.single_eq_of_ne h1, zero_mul]
    · rw [Ladder.rep_ι_neg_one]
      intro m hm
      rw [Ladder.fOp_apply]
      by_cases h1 : m - 1 = 0
      · have hm1 : m = 1 := by omega
        subst hm1
        have hμ : μ ≠ 1 := by
          intro h
          apply hm
          simp [twoDimWt, h]
        rw [sub_self, hf 0 (by simp [twoDimWt]; omega), mul_zero]
      · rw [Pi.single_eq_of_ne h1, zero_mul]
  · intro i μ f hf
    funext m
    rw [map_sub, map_mul, map_mul, Ladder.rep_ι_one, Ladder.rep_ι_neg_one,
      Ladder.commutator_apply, Pi.smul_apply, smul_eq_mul, AddMonoidHom.id_apply]
    by_cases h0 : m = 0
    · subst h0
      by_cases hμ : μ = 1
      · subst hμ
        simp [qInt_one]
      · rw [hf 0 (by simp [twoDimWt]; omega), mul_zero, mul_zero]
    · by_cases h1 : m = 1
      · subst h1
        by_cases hμ : μ = -1
        · subst hμ
          simp [qInt_neg_one]
        · rw [hf 1 (by simp [twoDimWt]; omega), mul_zero, mul_zero]
      · rw [hf m (by simp [twoDimWt, h0, h1]), mul_zero, mul_zero]
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro e i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro m hm
    exact Pi.single_eq_of_ne (fun h' => hm (by simp [twoDimWt, h'])) _

/-- In the two-dimensional ladder module the square of the raising operator vanishes. -/
theorem eOp_single_sq : Ladder.eOp (Pi.single (1 : ℤ) (1 : k)) ^ 2 = 0 := by
  ext f m
  rw [pow_two, Module.End.mul_apply, Ladder.eOp_apply, Ladder.eOp_apply]
  by_cases h1 : m + 1 = 1
  · rw [Pi.single_eq_of_ne (by omega : m + 1 + 1 ≠ 1), zero_mul, mul_zero]
    rfl
  · rw [Pi.single_eq_of_ne h1, zero_mul]
    rfl

/-- In the two-dimensional ladder module the square of the lowering operator vanishes. -/
theorem fOp_single_sq : Ladder.fOp (Pi.single (0 : ℤ) (1 : k)) ^ 2 = 0 := by
  ext f m
  rw [pow_two, Module.End.mul_apply, Ladder.fOp_apply, Ladder.fOp_apply]
  by_cases h1 : m - 1 = 0
  · rw [Pi.single_eq_of_ne (by omega : m - 1 - 1 ≠ 0), zero_mul, mul_zero]
    rfl
  · rw [Pi.single_eq_of_ne h1, zero_mul]
    rfl

/-- In the two-dimensional ladder module every divided power of a letter, and hence every
product of divided powers, preserves the functions with values in a subring `A` of `k`: the
divided powers with exponent at least `2` act as zero. -/
theorem twoDim_divWordFree_apply_mem (C : CartanDatum (Fin 1)) (A : Subring k)
    (w : List (ℤˣ × Fin 1 × ℕ)) (f : ℤ → k) (hf : ∀ m, f m ∈ A) (m : ℤ) :
    Ladder.rep (Pi.single 1 1) (Pi.single 0 1) (divWordFree C k q w) f m ∈ A := by
  induction w generalizing f m with
  | nil =>
    rw [divWordFree, List.map_nil, List.prod_nil, map_one]
    exact hf m
  | cons s w ih =>
    obtain ⟨e, i, a⟩ := s
    have hcons : divWordFree C k q ((e, i, a) :: w) =
        dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (e, i)) a * divWordFree C k q w := by
      simp [divWordFree]
    rw [hcons, map_mul, Module.End.mul_apply, map_dividedPower]
    set g := Ladder.rep (Pi.single 1 1) (Pi.single 0 1) (divWordFree C k q w) f with hg
    have hgA : ∀ m, g m ∈ A := fun m => ih f hf m
    have hsingle : ∀ (j n : ℤ), (Pi.single j (1 : k) : ℤ → k) n ∈ A := by
      intro j n
      by_cases hjn : n = j
      · subst hjn
        rw [Pi.single_eq_same]
        exact A.one_mem
      · rw [Pi.single_eq_of_ne hjn]
        exact A.zero_mem
    rcases Nat.lt_or_ge a 2 with ha | ha
    · interval_cases a
      · rw [dividedPower_zero]
        exact hgA m
      · rw [dividedPower_one]
        rcases Int.units_eq_one_or e with rfl | rfl
        · rw [Ladder.rep_ι_one, Ladder.eOp_apply]
          exact A.mul_mem (hsingle _ _) (hgA _)
        · rw [Ladder.rep_ι_neg_one, Ladder.fOp_apply]
          exact A.mul_mem (hsingle _ _) (hgA _)
    · have hzero : dividedPowerB (q ^ C.d i)
          (Ladder.rep (Pi.single (1 : ℤ) (1 : k)) (Pi.single (0 : ℤ) (1 : k))
            (FreeAlgebra.ι k (e, i))) a = 0 := by
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
        rw [dividedPowerB, pow_add]
        rcases Int.units_eq_one_or e with rfl | rfl
        · rw [Ladder.rep_ι_one, eOp_single_sq, zero_mul, smul_zero]
        · rw [Ladder.rep_ι_neg_one, fOp_single_sq, zero_mul, smul_zero]
      rw [hzero]
      exact A.zero_mem

end TwoDim

/-- The ring homomorphism `ℤ[T, T⁻¹] → ℚ(X)`, `T ↦ X`, is injective. -/
theorem ratFunc_laurentEval_injective :
    Function.Injective (laurentEval (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) := by
  have h := laurentAEval_injective (R₀ := ℤ)
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) transcendental_int_ratFunc_X
  have e : (laurentEval (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) :
      LaurentPolynomial ℤ → RatFunc ℚ) =
      laurentAEval (R₀ := ℤ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) := by
    funext f
    change LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) _ f =
      LaurentPolynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) _ f
    rw [RingHom.ext_int (algebraMap ℤ (RatFunc ℚ)) (Int.castRingHom (RatFunc ℚ))]
  rw [e]
  exact h

/-- No Laurent polynomial with integer coefficients takes the value `1/2` at the indeterminate
of `ℚ(X)`. -/
theorem ratFunc_laurentEval_ne_half (f : LaurentPolynomial ℤ) :
    laurentEval (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) f ≠ 2⁻¹ := by
  intro hf
  have h0 : laurentEval (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (2 * f - 1) = 0 := by
    rw [map_sub, map_mul, hf, map_one, map_ofNat, mul_inv_cancel₀ two_ne_zero, sub_self]
  have h1 : 2 * f - 1 = 0 := ratFunc_laurentEval_injective (h0.trans (map_zero _).symm)
  have h2 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h1
  rw [map_sub, map_mul, map_one, map_zero, map_ofNat] at h2
  omega

end UdotOver

namespace AUdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ) (k : Type*) [Field k] (q : kˣ)

/-- The inclusion of the integral form `1_mu (AU̇) 1_lam` into `1_mu U̇ 1_lam`. -/
noncomputable def val (lam mu : X) :
    Hom C α h k q lam mu →ₗ[LaurentPolynomial ℤ] UdotOver.Hom C α h k q lam mu :=
  (homSubmodule C α h k q lam mu).subtype

theorem val_injective (lam mu : X) : Function.Injective (val C α h k q lam mu) :=
  Subtype.val_injective

@[simp]
theorem val_divWord (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + Udot.wtDiv α w = mu) :
    val C α h k q lam mu (divWord C α h k q w lam mu hw) = UdotOver.divWord C α h k q w lam mu hw :=
  rfl

@[simp]
theorem val_one (lam : X) : val C α h k q lam lam (one C α h k q lam) = UdotOver.one C α h k q lam :=
  rfl

@[simp]
theorem val_comp (lam mu nu : X) (x : Hom C α h k q mu nu) (y : Hom C α h k q lam mu) :
    val C α h k q lam nu (comp C α h k q lam mu nu x y) =
      UdotOver.comp C α h k q lam mu nu (val C α h k q mu nu x) (val C α h k q lam mu y) :=
  rfl

theorem val_mem (lam mu : X) (x : Hom C α h k q lam mu) :
    val C α h k q lam mu x ∈ homSubmodule C α h k q lam mu :=
  x.2

/-- The image of the integral form in `1_mu U̇ 1_lam` is the span of the products of divided
powers. -/
theorem range_val (lam mu : X) :
    LinearMap.range (val C α h k q lam mu) = homSubmodule C α h k q lam mu :=
  Submodule.range_subtype _

theorem one_comp (lam mu : X) (x : Hom C α h k q lam mu) :
    comp C α h k q lam mu mu (one C α h k q mu) x = x := by
  apply val_injective
  rw [val_comp, val_one, UdotOver.one_comp]

theorem comp_one (lam mu : X) (x : Hom C α h k q lam mu) :
    comp C α h k q lam lam mu x (one C α h k q lam) = x := by
  apply val_injective
  rw [val_comp, val_one, UdotOver.comp_one]

theorem comp_assoc (lam mu nu ξ : X) (x : Hom C α h k q nu ξ) (y : Hom C α h k q mu nu)
    (z : Hom C α h k q lam mu) :
    comp C α h k q lam mu ξ (comp C α h k q mu nu ξ x y) z =
      comp C α h k q lam nu ξ x (comp C α h k q lam mu nu y z) := by
  apply val_injective
  rw [val_comp, val_comp, val_comp, val_comp, UdotOver.comp_assoc]

theorem divWord_nil (lam : X) (hw : lam + Udot.wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam) :
    divWord C α h k q [] lam lam hw = one C α h k q lam := by
  apply val_injective
  rw [val_divWord, val_one, UdotOver.divWord_nil]

theorem comp_divWord' (lam mu nu : X) (u v : List (ℤˣ × I × ℕ))
    (hu : mu + Udot.wtDiv α u = nu) (hv : lam + Udot.wtDiv α v = mu)
    (huv : lam + Udot.wtDiv α (u ++ v) = nu) :
    comp C α h k q lam mu nu (divWord C α h k q u mu nu hu) (divWord C α h k q v lam mu hv) =
      divWord C α h k q (u ++ v) lam nu huv := by
  apply val_injective
  rw [val_comp, val_divWord, val_divWord, val_divWord, UdotOver.comp_divWord]

section TwoDim

variable {k : Type*} [Field k] (q : kˣ)

/-- In rank one, a scalar multiple `c 1_1` of the idempotent of the weight `1` lies in the
integral form only if `c` is the value at `q` of a Laurent polynomial with integer coefficients:
the integral form acts on the two-dimensional module by matrices with such entries. -/
theorem rankOne_smul_one_mem (C : CartanDatum (Fin 1)) (c : k)
    (x : Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q 1 1)
    (hx : val C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q 1 1 x =
      c • UdotOver.one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q 1) :
    ∃ f : LaurentPolynomial ℤ, UdotOver.laurentEval k q f = c := by
  have key : ∀ y ∈ homSubmodule C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q 1 1,
      ∀ m, UdotOver.evalFrom (Ladder.rep (Pi.single 1 1) (Pi.single 0 1)) 1 (Pi.single 0 1 : ℤ → k)
        (fun a ha => UdotOver.twoDim_apply_eq_zero q C ha)
        (UdotOver.valₗ C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q 1 1 y) m ∈
          (UdotOver.laurentEval k q).range := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      intro m
      rw [UdotOver.valₗ_divWord, UdotOver.evalFrom_mkFrom]
      refine UdotOver.twoDim_divWordFree_apply_mem q C _ w _ (fun n => ?_) m
      by_cases hn : n = 0
      · subst hn
        rw [Pi.single_eq_same]
        exact Subring.one_mem _
      · rw [Pi.single_eq_of_ne hn]
        exact Subring.zero_mem _
    | zero =>
      intro m
      rw [map_zero, map_zero]
      exact Subring.zero_mem _
    | add a b _ _ ha hb =>
      intro m
      rw [map_add, map_add]
      exact Subring.add_mem _ (ha m) (hb m)
    | smul r a _ ha =>
      intro m
      rw [UdotOver.laurent_smul_def, map_smul, map_smul]
      exact Subring.mul_mem _ ⟨r, rfl⟩ (ha m)
  have h1 := key _ (val_mem C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q 1 1 x) 0
  rw [hx, map_smul, UdotOver.valₗ_one, map_smul, UdotOver.evalFrom_mkFrom, map_one] at h1
  simpa using h1

end TwoDim

section General

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ) (k : Type*) [Field k] (q : kˣ)

/-- The product of `AU̇` is associative. -/
theorem comp_assoc_eq (lam mu nu ξ : X) (x : Hom C α h k q nu ξ) (y : Hom C α h k q mu nu)
    (z : Hom C α h k q lam mu) :
    comp C α h k q lam mu ξ (comp C α h k q mu nu ξ x y) z =
      comp C α h k q lam nu ξ x (comp C α h k q lam mu nu y z) :=
  comp_assoc C α h k q lam mu nu ξ x y z

/-- `1_mu x = x` for `x` in `1_mu (AU̇) 1_lam`. -/
theorem one_comp_eq (lam mu : X) (x : Hom C α h k q lam mu) :
    comp C α h k q lam mu mu (one C α h k q mu) x = x :=
  one_comp C α h k q lam mu x

/-- `x 1_lam = x` for `x` in `1_mu (AU̇) 1_lam`. -/
theorem comp_one_eq (lam mu : X) (x : Hom C α h k q lam mu) :
    comp C α h k q lam lam mu x (one C α h k q lam) = x :=
  comp_one C α h k q lam mu x

/-- The empty product of divided powers is the idempotent `1_lam`. -/
theorem divWord_nil_eq_one (lam : X) (hw : lam + Udot.wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam) :
    divWord C α h k q [] lam lam hw = one C α h k q lam :=
  divWord_nil C α h k q lam hw

/-- Products of divided powers multiply by concatenation of the sequences. -/
theorem comp_divWord_eq (lam mu nu : X) (u v : List (ℤˣ × I × ℕ))
    (hu : mu + Udot.wtDiv α u = nu) (hv : lam + Udot.wtDiv α v = mu)
    (huv : lam + Udot.wtDiv α (u ++ v) = nu) :
    comp C α h k q lam mu nu (divWord C α h k q u mu nu hu) (divWord C α h k q v lam mu hv) =
      divWord C α h k q (u ++ v) lam nu huv :=
  comp_divWord' C α h k q lam mu nu u v hu hv huv

/-- A divided power with exponent `0` is the factor `1`: such letters can be dropped from a
sequence. -/
theorem divWord_cons_zero (e : ℤˣ) (i : I) (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + Udot.wtDiv α ((e, i, 0) :: w) = mu) (hw' : lam + Udot.wtDiv α w = mu) :
    divWord C α h k q ((e, i, 0) :: w) lam mu hw = divWord C α h k q w lam mu hw' := by
  apply val_injective
  apply UdotOver.valₗ_injective
  rw [val_divWord, val_divWord, UdotOver.valₗ_divWord, UdotOver.valₗ_divWord]
  congr 1
  simp [UdotOver.divWordFree, dividedPower_zero]

/-- The relation `(E_i F_i - F_i E_i) 1_lam = [⟨h_i, lam⟩]_(q_i) 1_lam` in `AU̇`, the quantum
integer being taken in `ℤ[T, T⁻¹]` at `T ^ d i`. -/
theorem commutator_relation (i : I) (lam : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] = lam)
    (hw' : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1)] = lam) :
    divWord C α h k q [(1, i, 1), (-1, i, 1)] lam lam hw -
        divWord C α h k q [(-1, i, 1), (1, i, 1)] lam lam hw' =
      qInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (h i lam) •
        one C α h k q lam := by
  apply val_injective
  rw [map_sub, map_smul, val_divWord, val_divWord, val_one, UdotOver.divWord_EF_sub_FE,
    UdotOver.laurent_smul_def, UdotOver.laurentEval_qInt]

/-- The relation `E_i F_j 1_lam = F_j E_i 1_lam` for `i ≠ j` in `AU̇`. -/
theorem commutator_relation_of_ne {i j : I} (hij : i ≠ j) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), j, 1)] = mu)
    (hw' : lam + Udot.wtDiv α [((-1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = mu) :
    divWord C α h k q [(1, i, 1), (-1, j, 1)] lam mu hw =
      divWord C α h k q [(-1, j, 1), (1, i, 1)] lam mu hw' := by
  apply val_injective
  rw [val_divWord, val_divWord, UdotOver.divWord_EF_eq_FE C α h k q hij]

/-- The quantum Serre relations in `AU̇`: for `i ≠ j` and `n = 1 - a i j`,
`∑_l (-1)^l [n choose l]_(q_i) E_i^(n-l) E_j E_i^l 1_lam = 0` and the same for the `F`s, with the
Gaussian binomial coefficients taken in `ℤ[T, T⁻¹]` at `T ^ d i`. -/
theorem serre_relation (e : ℤˣ) {i j : I} (hij : i ≠ j) (lam mu : X)
    (hw : ∀ l : Fin (C.serreExp i j + 1), lam + Udot.wtDiv α
      (List.replicate (C.serreExp i j - l) (e, i, 1) ++ (e, j, 1) :: List.replicate l (e, i, 1)) =
        mu) :
    ∑ l : Fin (C.serreExp i j + 1),
      ((-1) ^ (l : ℕ) * qBinomial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i)
          (C.serreExp i j) l) •
        divWord C α h k q
          (List.replicate (C.serreExp i j - l) (e, i, 1) ++ (e, j, 1) :: List.replicate l (e, i, 1))
          lam mu (hw l) = 0 := by
  apply val_injective
  rw [map_sum, map_zero]
  simp_rw [map_smul, val_divWord, UdotOver.laurent_smul_def, map_mul, map_pow, map_neg, map_one,
    UdotOver.laurentEval_qBinomial]
  refine UdotOver.sum_smul_divWord_eq_zero C α h k q Finset.univ
    (fun l : Fin (C.serreExp i j + 1) => (-1) ^ (l : ℕ) * qBinomial (q ^ C.d i) (C.serreExp i j) l)
    _ lam mu hw ?_
  have hS := UdotOver.qSerre_mem_relIdeal C α h k q e hij lam
  rw [qSerre, ← Fin.sum_univ_eq_sum_range
    (fun l => ((-1 : k) ^ l * qBinomial (q ^ C.d i) (C.serreExp i j) l) •
      (FreeAlgebra.ι k (e, i) ^ (C.serreExp i j - l) * FreeAlgebra.ι k (e, j) *
        FreeAlgebra.ι k (e, i) ^ l))] at hS
  convert hS using 3 with l
  rw [UdotOver.divWordFree_append, UdotOver.divWordFree_replicate, ← List.singleton_append,
    UdotOver.divWordFree_append, UdotOver.divWordFree_replicate, UdotOver.divWordFree_singleton,
    dividedPower_one, mul_assoc]

/-- `[a]! E_i^(a) 1_lam = E_i^a 1_lam` in `AU̇` (and the same for `F_i`), with the quantum
factorial taken in `ℤ[T, T⁻¹]` at `T ^ d i`, provided it does not vanish in `k`. -/
theorem qFactorial_smul_divWord (e : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [(e, i, a)] = mu)
    (hw' : lam + Udot.wtDiv α (List.replicate a (e, i, 1)) = mu)
    (ha : qFactorial (q ^ C.d i) a ≠ 0) :
    qFactorial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) a •
        divWord C α h k q [(e, i, a)] lam mu hw =
      divWord C α h k q (List.replicate a (e, i, 1)) lam mu hw' := by
  apply val_injective
  rw [map_smul, val_divWord, val_divWord, UdotOver.laurent_smul_def, UdotOver.laurentEval_qFactorial,
    UdotOver.qFactorial_smul_divWord C α h k q e i a lam mu hw hw' ha]

/-- The integral form spans `1_mu U̇ 1_lam` over the field `k`: every element of `1_mu U̇ 1_lam`
is a `k`-linear combination of elements of `1_mu (AU̇) 1_lam`. -/
theorem span_eq_top (lam mu : X) :
    Submodule.span k {y : UdotOver.Hom C α h k q lam mu | ∃ x : Hom C α h k q lam mu, x.1 = y} =
      ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨a, rfl⟩ := UdotOver.mk_surjective C α h k q lam mu (mu - lam) (by abel) y
  obtain ⟨a, ha⟩ := a
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    apply Submodule.subset_span
    have hw : lam + Udot.wtDiv α (v.map fun s => (s.1, s.2, 1)) = mu := by
      have : Udot.wtDiv α (v.map fun s => (s.1, s.2, 1)) = UdotOver.wt α v := by
        simp [Udot.wtDiv, UdotOver.wt, Function.comp_def]
      rw [this, hv]; abel
    refine ⟨divWord C α h k q (v.map fun s => (s.1, s.2, 1)) lam mu hw, ?_⟩
    apply UdotOver.valₗ_injective
    change UdotOver.mkFrom C α h k q lam (UdotOver.divWordFree C k q (v.map fun s => (s.1, s.2, 1))) =
      UdotOver.mkFrom C α h k q lam (UdotOver.word k v)
    congr 1
    simp [UdotOver.divWordFree, UdotOver.word, Function.comp_def]
  | zero =>
    have : UdotOver.mk C α h k q lam mu (mu - lam) (by abel)
        (⟨0, Submodule.zero_mem _⟩ : UdotOver.wtSpan α k (mu - lam)) = 0 :=
      map_zero _
    rw [this]
    exact Submodule.zero_mem _
  | add a b ha hb iha ihb =>
    have : UdotOver.mk C α h k q lam mu (mu - lam) (by abel)
        (⟨a + b, Submodule.add_mem _ ha hb⟩ : UdotOver.wtSpan α k (mu - lam)) =
        UdotOver.mk C α h k q lam mu (mu - lam) (by abel) ⟨a, ha⟩ +
          UdotOver.mk C α h k q lam mu (mu - lam) (by abel) ⟨b, hb⟩ :=
      map_add _ (⟨a, ha⟩ : UdotOver.wtSpan α k (mu - lam)) ⟨b, hb⟩
    rw [this]
    exact Submodule.add_mem _ iha ihb
  | smul c a ha iha =>
    have : UdotOver.mk C α h k q lam mu (mu - lam) (by abel)
        (⟨c • a, Submodule.smul_mem _ c ha⟩ : UdotOver.wtSpan α k (mu - lam)) =
        c • UdotOver.mk C α h k q lam mu (mu - lam) (by abel) ⟨a, ha⟩ :=
      map_smul _ c (⟨a, ha⟩ : UdotOver.wtSpan α k (mu - lam))
    rw [this]
    exact Submodule.smul_mem _ c iha

end General

section RankOneTests

variable (k : Type*) [Field k] (q : kˣ) (C : CartanDatum (Fin 1))

/-- In `U̇(sl₂)`, over every field and for every unit `q`, the idempotents `1_lam` are not
zero. -/
theorem sl2_one_ne_zero (lam : ℤ) :
    one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q lam ≠ 0 := by
  intro h0
  apply UdotOver.rankOne_one_ne_zero q C lam
  rw [← val_one, h0, map_zero]

/-- In `U̇(sl₂)` all powers `E^n 1_lam` are non-zero. -/
theorem sl2_E_pow_ne_zero (n : ℕ) (lam mu : ℤ)
    (hw : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      (List.replicate n ((1 : ℤˣ), (0 : Fin 1), 1)) = mu) :
    divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
      (List.replicate n (1, 0, 1)) lam mu hw ≠ 0 := by
  intro h0
  apply UdotOver.rankOne_divWord_E_ne_zero q C n lam mu hw
  rw [← val_divWord, h0, map_zero]

/-- In `U̇(sl₂)` all powers `F^n 1_lam` are non-zero. -/
theorem sl2_F_pow_ne_zero (n : ℕ) (lam mu : ℤ)
    (hw : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      (List.replicate n ((-1 : ℤˣ), (0 : Fin 1), 1)) = mu) :
    divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
      (List.replicate n (-1, 0, 1)) lam mu hw ≠ 0 := by
  intro h0
  apply UdotOver.rankOne_divWord_F_ne_zero q C n lam mu hw
  rw [← val_divWord, h0, map_zero]

/-- In `U̇(sl₂)` the elements `E F 1_lam` and `F E 1_lam` differ when `[lam] ≠ 0` in `k`. -/
theorem sl2_EF_ne_FE (hd : C.d 0 = 1) (lam : ℤ) (hq : qInt q lam ≠ 0)
    (hw : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((1 : ℤˣ), (0 : Fin 1), 1), ((-1 : ℤˣ), (0 : Fin 1), 1)] = lam)
    (hw' : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((-1 : ℤˣ), (0 : Fin 1), 1), ((1 : ℤˣ), (0 : Fin 1), 1)] = lam) :
    divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
        [(1, 0, 1), (-1, 0, 1)] lam lam hw ≠
      divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
        [(-1, 0, 1), (1, 0, 1)] lam lam hw' := by
  intro heq
  have hrel := commutator_relation C (fun _ => (2 : ℤ))
    (fun _ => AddMonoidHom.id ℤ) k q 0 lam hw hw'
  rw [heq, sub_self] at hrel
  have h1 := congrArg (val C (fun _ => (2 : ℤ))
    (fun _ => AddMonoidHom.id ℤ) k q lam lam) hrel
  rw [map_zero, map_smul, val_one, UdotOver.laurent_smul_def, UdotOver.laurentEval_qInt] at h1
  have hd' : q ^ C.d 0 = q := by rw [hd, pow_one]
  rw [hd'] at h1
  rcases smul_eq_zero.1 h1.symm with h2 | h2
  · exact hq h2
  · exact UdotOver.rankOne_one_ne_zero q C lam h2

/-- In `U̇(sl₂)` there are no non-zero elements between weights whose difference is odd. -/
theorem sl2_eq_zero_of_odd (lam mu : ℤ) (hodd : ¬ 2 ∣ mu - lam)
    (x : Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q lam mu) :
    x = 0 := by
  apply val_injective
  rw [map_zero]
  exact UdotOver.rankOne_hom_eq_zero_of_odd q C lam mu hodd _

/-- In `AU̇(sl₂)` at the weight `2`: `(E F - F E) 1_2 = (T + T⁻¹) 1_2`. -/
theorem sl2_commutator_two (hd : C.d 0 = 1)
    (hw : (2 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((1 : ℤˣ), (0 : Fin 1), 1), ((-1 : ℤˣ), (0 : Fin 1), 1)] = 2)
    (hw' : (2 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((-1 : ℤˣ), (0 : Fin 1), 1), ((1 : ℤˣ), (0 : Fin 1), 1)] = 2) :
    divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
        [(1, 0, 1), (-1, 0, 1)] 2 2 hw -
      divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
        [(-1, 0, 1), (1, 0, 1)] 2 2 hw' =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
        one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q 2 := by
  rw [commutator_relation, hd]
  congr 1
  exact UdotOver.qInt_unit_T_pow_two 1

/-- In `AU̇(sl₂)` at the weight `-1`: `(E F - F E) 1_(-1) = - 1_(-1)`. -/
theorem sl2_commutator_neg_one
    (hw : (-1 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((1 : ℤˣ), (0 : Fin 1), 1), ((-1 : ℤˣ), (0 : Fin 1), 1)] = -1)
    (hw' : (-1 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((-1 : ℤˣ), (0 : Fin 1), 1), ((1 : ℤˣ), (0 : Fin 1), 1)] = -1) :
    divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
        [(1, 0, 1), (-1, 0, 1)] (-1) (-1) hw -
      divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
        [(-1, 0, 1), (1, 0, 1)] (-1) (-1) hw' =
      -one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q (-1) := by
  rw [commutator_relation]
  have : (AddMonoidHom.id ℤ) (-1 : ℤ) = -1 := rfl
  rw [this, qInt_neg_one, neg_one_smul]

/-- In `AU̇(sl₂)`: `(T + T⁻¹) E^(2) 1_lam = E E 1_lam` when `[2] = q + q⁻¹ ≠ 0` in `k`. -/
theorem sl2_two_smul_divided_square (hd : C.d 0 = 1) (lam mu : ℤ)
    (hq : (q : k) + ((q⁻¹ : kˣ) : k) ≠ 0)
    (hw : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), 2)] = mu)
    (hw' : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((1 : ℤˣ), (0 : Fin 1), 1), ((1 : ℤˣ), (0 : Fin 1), 1)] = mu) :
    (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
        divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
          [(1, 0, 2)] lam mu hw =
      divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
        [(1, 0, 1), (1, 0, 1)] lam mu hw' := by
  have hd' : q ^ C.d 0 = q := by rw [hd, pow_one]
  have h2 := qFactorial_smul_divWord C (fun _ => (2 : ℤ))
    (fun _ => AddMonoidHom.id ℤ) k q 1 0 2 lam mu hw hw' (by rw [hd', qFactorial_two]; exact hq)
  rw [hd] at h2
  refine Eq.trans ?_ h2
  congr 1
  exact (UdotOver.qFactorial_unit_T_pow_two 1).symm

/-- In `AU̇(sl₂)` the product of `E 1_mu` and `E 1_lam` is `(T + T⁻¹) E^(2) 1_lam`, when
`[2] = q + q⁻¹ ≠ 0` in `k`. -/
theorem sl2_comp_E_E (hd : C.d 0 = 1) (lam mu nu : ℤ)
    (hq : (q : k) + ((q⁻¹ : kˣ) : k) ≠ 0)
    (h1 : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), 1)] = mu)
    (h2 : mu + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), 1)] = nu)
    (h3 : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1), 2)] = nu) :
    comp C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q lam mu nu
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
          [(1, 0, 1)] mu nu h2)
        (divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
          [(1, 0, 1)] lam mu h1) =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
        divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
          [(1, 0, 2)] lam nu h3 := by
  have h4 : lam + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      ([((1 : ℤˣ), (0 : Fin 1), 1)] ++ [((1 : ℤˣ), (0 : Fin 1), 1)]) = nu := by
    rw [UdotOver.wtDiv_append, ← add_assoc, h1, h2]
  rw [comp_divWord' _ _ _ k q lam mu nu _ _ h2 h1 h4]
  exact (sl2_two_smul_divided_square k q C hd lam nu hq h3 h4).symm

/-- In rank one with symmetrizer `d = 2` the commutator relation is taken at `q²`: at the weight
`2`, `(E F - F E) 1_2 = (T² + T⁻²) 1_2`. -/
theorem rankOne_commutator_two (hd : C.d 0 = 2)
    (hw : (2 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((1 : ℤˣ), (0 : Fin 1), 1), ((-1 : ℤˣ), (0 : Fin 1), 1)] = 2)
    (hw' : (2 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((-1 : ℤˣ), (0 : Fin 1), 1), ((1 : ℤˣ), (0 : Fin 1), 1)] = 2) :
    divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
        [(1, 0, 1), (-1, 0, 1)] 2 2 hw -
      divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q
        [(-1, 0, 1), (1, 0, 1)] 2 2 hw' =
      (LaurentPolynomial.T 2 + LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) •
        one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q 2 := by
  rw [commutator_relation, hd]
  congr 1
  exact UdotOver.qInt_unit_T_pow_two 2

end RankOneTests

section Integrality

variable (k : Type*) [Field k] (q : kˣ) (C : CartanDatum (Fin 1))

/-- The integral form is smaller than `U̇`: in `sl₂` a multiple `c 1_1` of the idempotent of the
weight `1` lies in `AU̇` exactly when `c` is the value at `q` of a Laurent polynomial with
integer coefficients. -/
theorem sl2_smul_one_mem_iff (c : k) :
    (∃ x : Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q 1 1,
        x.1 = c • UdotOver.one C (fun _ => (2 : ℤ))
          (fun _ => AddMonoidHom.id ℤ) k q 1) ↔
      ∃ f : LaurentPolynomial ℤ, UdotOver.laurentEval k q f = c := by
  constructor
  · rintro ⟨x, hx⟩
    exact rankOne_smul_one_mem q C c x hx
  · rintro ⟨f, rfl⟩
    exact ⟨f • one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) k q 1,
      rfl⟩

end Integrality

end AUdotOver

end QuantumGroup
