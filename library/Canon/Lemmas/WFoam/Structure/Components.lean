import Canon.Lemmas.WFoam.Structure.WheelClass

/-!
# The primitive elements as trees and wheels

In every degree the connected classes are the sums of trees of Lie polynomials and of wheels.
So a series of connected classes is `u(D, α) + ι(b)` for a tangential derivation `D`, scalars
`α` and cyclic words `b`, and the group-like series are the exponentials of these series.

## Main results

* `WFoamB.StrandWords.component_upper`, `component_wheelSum`: the terms of `u` and of `ι`.
* `WFoamB.StrandWords.exists_upper_add_wheelSum`: every series of connected classes is
  `u(D, α) + ι(b)`.
* `WFoamB.StrandWords.isGroupLike_iff_exists_upper_wheelSum`: the group-like series.
-/

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

open GradedCompletion (component)

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K]

/-- The Lie polynomials in `n` letters. -/
abbrev liePolynomials (K : Type*) [Field K] (n : ℕ) : LieSubalgebra K (FreeAlgebra K (Fin n)) :=
  LieSubalgebra.lieSpan K (FreeAlgebra K (Fin n)) (Set.range (FreeAlgebra.ι K))

/-- A linear map on a homogeneous polynomial is the sum over the words of its degree. -/
theorem map_eq_sum_repr {M : Type*} [AddCommGroup M] [Module K M]
    (φ : FreeAlgebra K (Fin n) →ₗ[K] M) {d : ℕ} {p : FreeAlgebra K (Fin n)}
    (hp : p ∈ FreeAlgebra.gradedPart K (Fin n) d) :
    φ p = ∑ v : Fin d → Fin n,
      (FreeAlgebra.basisFreeMonoid K (Fin n)).repr p (FreeMonoid.ofList (List.ofFn v)) •
        φ (FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList (List.ofFn v))) := by
  classical
  rw [FreeAlgebra.gradedPart_eq_span_basis] at hp
  induction hp using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib,
      hp, hq]
  | smul r p _ hp => simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum, hp]
  | mem p hp =>
    obtain ⟨w, hw, rfl⟩ := hp
    obtain ⟨l, rfl⟩ := FreeMonoid.ofList.surjective w
    obtain rfl : l.length = d := hw
    rw [Finset.sum_eq_single (fun i : Fin l.length => l[(i : ℕ)])]
    · rw [List.ofFn_getElem, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
    · intro v _ hv
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne, zero_smul]
      intro e
      refine hv (List.ofFn_injective ?_)
      rw [List.ofFn_getElem]
      exact FreeMonoid.ofList.injective e
    · exact fun h => absurd (Finset.mem_univ _) h

theorem coe_homogeneous {d : ℕ} {D : StrandDiagram n} (h : D.degree = d) :
    (ArrowAlgebra.homogeneous (K := K) d D : ArrowAlgebra K n) = ArrowAlgebra.of K D := by
  unfold ArrowAlgebra.homogeneous
  rw [dif_pos h]

theorem component_upper (D : KV.tder K n) (α : Fin n → K) (d : ℕ) :
    component (ArrowAlgebra.degreePart K n) d (ArrowAlgebra.upper D α) =
      ∑ j, treeMap K j (component (FreeAlgebra.gradedPart K (Fin n)) d
        ((D : Fin n → KV.Ass K (Fin n)) j + α j • KV.Ass.gen j)) := by
  rw [ArrowAlgebra.upper, GradedCompletion.component_mk, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_eq_sum_repr _ (KV.Ass.component_mem d _), AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Submodule.coe_smul, coe_homogeneous, treeMap_basis, KV.Ass.coeff_eq_repr_component,
    List.length_ofFn]
  rw [(StrandDiagram.tree_val j (List.ofFn v)).2, List.length_ofFn]

variable (K) in
/-- A word goes to its wheel. -/
noncomputable def wheelMap : FreeAlgebra K (Fin n) →ₗ[K] ArrowAlgebra K n :=
  (FreeAlgebra.basisFreeMonoid K (Fin n)).constr K fun v => wheelClass K (FreeMonoid.toList v)

theorem wheelMap_basis (v : List (Fin n)) :
    wheelMap K (FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList v)) = wheelClass K v := by
  rw [wheelMap, Module.Basis.constr_basis, FreeMonoid.toList_ofList]

theorem degree_wheelTerms (v : List (Fin n)) :
    ∀ t ∈ StrandDiagram.wheelTerms v, t.2.degree = v.length := by
  rcases List.eq_nil_or_concat v with rfl | ⟨u, l, rfl⟩
  · simp [StrandDiagram.wheelTerms]
  rw [List.concat_eq_append, StrandDiagram.wheelTerms_append]
  intro t ht
  obtain ⟨so, hso, ht⟩ := List.mem_flatMap.1 ht
  have hp := StrandDiagram.wheel_letters_perm u hso
  have hp' := (List.Perm.append_left ((List.range u.length).map Sum.inl)
    (List.perm_append_singleton (Sum.inl u.length) (so.2.map Sum.inr)).symm).trans hp
  obtain ⟨⟨h1, hv1⟩, -⟩ := StrandDiagram.isValid_tailWords_append (u ++ [l]) l (L := u.length)
    (by simp) hp
  obtain ⟨⟨h2, hv2⟩, -⟩ := StrandDiagram.isValid_tailWords_append (u ++ [l]) l (L := u.length)
    (by simp) hp'
  rw [List.length_append, List.length_singleton]
  rcases List.mem_cons.1 ht with rfl | ht
  · unfold StrandDiagram.degree
    rw [StrandDiagram.ofWord_val hv1, h1]
  · obtain rfl := List.mem_singleton.1 ht
    unfold StrandDiagram.degree
    rw [StrandDiagram.ofWord_val hv2, h2]

/-- The rotation of the functions that list the words of a length. -/
def rotateWord {d : ℕ} (r : ℕ) (v : Fin d → Fin n) : Fin d → Fin n :=
  fun i => v ⟨(i + r) % d, Nat.mod_lt _ i.pos⟩

theorem ofFn_rotateWord {d : ℕ} (r : ℕ) (v : Fin d → Fin n) :
    List.ofFn (rotateWord r v) = (List.ofFn v).rotate r := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_ofFn, List.getElem_rotate, rotateWord, List.length_ofFn]

theorem bijective_rotateWord {d : ℕ} (r : ℕ) :
    Function.Bijective (rotateWord (n := n) (d := d) r) :=
  Finite.injective_iff_bijective.1 fun v w h => List.ofFn_injective (List.rotate_injective r (by
    simp only [← ofFn_rotateWord, h]))

variable [CharZero K]

theorem component_wheelSum (f : KV.Ass K (Fin n)) (d : ℕ) :
    component (ArrowAlgebra.degreePart K n) d (ArrowAlgebra.wheelsOfTr (KV.tr.mk f)) =
      wheelMap K (component (FreeAlgebra.gradedPart K (Fin n)) d f) := by
  obtain rfl | hd := Nat.eq_zero_or_pos d
  · rw [map_eq_sum_repr _ (KV.Ass.component_mem 0 f)]
    refine ((GradedCompletion.component_mk _ 0).trans ?_).trans
      (Finset.sum_eq_zero fun v _ => ?_).symm
    · simp [StrandDiagram.wheelTerms]
    · rw [wheelMap_basis]
      simp [wheelClass, StrandDiagram.wheelTerms]
  have hcoe : ∀ v : Fin d → Fin n,
      (((StrandDiagram.wheelTerms (List.ofFn v)).map fun t =>
          (t.1 : K) • ArrowAlgebra.homogeneous (K := K) d t.2).sum :
            ArrowAlgebra.degreePart K n d).1 = wheelClass K (List.ofFn v) := fun v => by
    rw [← Submodule.coe_subtype, map_list_sum, List.map_map, wheelClass]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [Function.comp_apply, map_smul, Submodule.coe_subtype,
      coe_homogeneous (by rw [degree_wheelTerms _ t ht, List.length_ofFn])]
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  rw [map_eq_sum_repr _ (KV.Ass.component_mem d f)]
  refine (GradedCompletion.component_mk _ d).trans ?_
  rw [LinearMap.pi_apply, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
  calc ∑ v : Fin d → Fin n, _
      = ∑ v : Fin d → Fin n, (d : K)⁻¹ • ∑ r ∈ Finset.range d,
          KV.Ass.coeff ((List.ofFn v).rotate r) f • wheelClass K (List.ofFn v) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [LinearMap.smulRight_apply, Submodule.coe_smul, hcoe, LinearMap.smul_apply,
          LinearMap.sum_apply, smul_eq_mul, mul_smul, Finset.sum_smul]
    _ = (d : K)⁻¹ • ∑ r ∈ Finset.range d, ∑ v : Fin d → Fin n,
          KV.Ass.coeff (List.ofFn v) f • wheelClass K (List.ofFn v) := by
        rw [← Finset.smul_sum, Finset.sum_comm]
        refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
        refine Fintype.sum_bijective (rotateWord r) (bijective_rotateWord r) _ _ fun v => ?_
        rw [ofFn_rotateWord, wheelClass_rotate]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ hd']
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [wheelMap_basis, KV.Ass.coeff_eq_repr_component, List.length_ofFn]

omit [CharZero K] in
/-- The wheels are connected. -/
theorem wheelMap_mem_connected {d : ℕ} {p : FreeAlgebra K (Fin n)}
    (hp : p ∈ FreeAlgebra.gradedPart K (Fin n) d) : wheelMap K p ∈ connected K ∅ 0 d := by
  rw [map_eq_sum_repr _ hp]
  refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
  rw [wheelMap_basis]
  rcases List.eq_nil_or_concat (List.ofFn v) with h | ⟨u, x, h⟩
  · rw [h]
    simp [wheelClass, StrandDiagram.wheelTerms]
  set c : ℕ → Fin n := fun p => (List.ofFn v).getD p x with hc
  have hlen : u.length + 1 = d := by
    have e := congrArg List.length h
    rw [List.length_ofFn, List.length_concat] at e
    omega
  have hmap : (List.range u.length ++ [u.length]).map c = List.ofFn v := by
    rw [← List.range_succ]
    refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
    have hi : i < d := by simpa using h₂
    simp [hc, List.getD_eq_getElem?_getD, hi]
  have hn : (List.range u.length ++ [u.length]).Nodup := by
    rw [← List.range_succ]
    exact List.nodup_range
  rw [← hmap, ← wheelWord_eq hn c]
  have h1 := cls_wheel_mem_connected (R := (∅ : Finset (Fin n))) (μ := 0) c
    (S := insert u.length (List.range u.length).toFinset) (Finset.mem_insert_self _ _)
    (lieOn_comb (K := K) hn) (fun r hr => absurd hr (Finset.notMem_empty r))
    (l := List.range u.length) (by
      refine (List.perm_ext_iff_of_nodup List.nodup_range (Finset.nodup_toList _)).2 fun y => ?_
      simp only [Finset.mem_toList, Finset.mem_erase, Finset.mem_insert, List.mem_toFinset,
        List.mem_range]
      omega)
  have hcard : (insert u.length (List.range u.length).toFinset).card = d := by
    rw [Finset.card_insert_of_notMem (by simp), List.toFinset_card_of_nodup List.nodup_range,
      List.length_range, hlen]
  rwa [hcard] at h1

omit [CharZero K] in
/-- A cut wheel is a wheel of a polynomial. -/
theorem exists_wheelMap_eq (c : ℕ → Fin n) {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) {X : HeadAlg K}
    (hX : LieOn S X) : ∃ q ∈ FreeAlgebra.gradedPart K (Fin n) S.card,
      cls K (wheelRep c S a X) = wheelMap K q := by
  suffices h : ∀ Y ∈ combSpan K (S.erase a).val a,
      ∃ q ∈ FreeAlgebra.gradedPart K (Fin n) S.card, cls K (wheelRep c S a Y) = wheelMap K q from
    h X (hX.mem_span_comb ha)
  intro Y hY
  induction hY using Submodule.span_induction with
  | zero => exact ⟨0, Submodule.zero_mem _, by simp [wheelRep, br]⟩
  | add Y Y' _ _ h h' =>
    obtain ⟨q, hq, e⟩ := h
    obtain ⟨q', hq', e'⟩ := h'
    exact ⟨q + q', Submodule.add_mem _ hq hq', by
      simp only [wheelRep, br, map_add, add_mul, mul_add, add_sub_add_comm] at e e' ⊢
      rw [e, e']⟩
  | smul r Y _ h =>
    obtain ⟨q, hq, e⟩ := h
    exact ⟨r • q, Submodule.smul_mem _ r hq, by
      simp only [wheelRep, br, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub] at e ⊢
      rw [e]⟩
  | mem Y hY =>
    obtain ⟨u, hu, rfl⟩ := hY
    have hn : (u ++ [a]).Nodup := by
      rw [← Multiset.coe_nodup, ← Multiset.coe_add, hu]
      refine Multiset.nodup_add.2 ⟨(S.erase a).nodup, by simp, ?_⟩
      simp [Multiset.Nodup.notMem_erase S.nodup]
    have hp : u.Perm (S.erase a).toList := by
      rw [← Multiset.coe_eq_coe, hu, Finset.coe_toList]
    have hlen : ((u ++ [a]).map c).length = S.card := by
      rw [List.length_map, List.length_append, List.length_singleton, hp.length_eq,
        Finset.length_toList, Finset.card_erase_add_one ha]
    refine ⟨FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList ((u ++ [a]).map c)),
      hlen ▸ FreeAlgebra.basisFreeMonoid_mem_gradedPart _, ?_⟩
    have e := cls_tailProd_perm hp c (K := K) 1
      (br (heads K (c a) (comb K u a)) (tail K (c a) a))
    rw [one_mul, one_mul] at e
    rw [wheelMap_basis, ← wheelWord_eq hn c, wheelRep, ← e]
    rfl

omit [CharZero K] in
/-- A connected class is a sum of trees and of wheels. -/
theorem exists_treeMap_add_wheelMap {R : Finset (Fin n)} {μ : Fin n → ℕ} {d : ℕ}
    {y : ArrowAlgebra K n} (hy : y ∈ connected K R μ d) :
    ∃ (p : Fin n → FreeAlgebra K (Fin n)) (q : FreeAlgebra K (Fin n)),
      (∀ j, p j ∈ liePolynomials K n ∧ p j ∈ FreeAlgebra.gradedPart K (Fin n) d) ∧
      q ∈ FreeAlgebra.gradedPart K (Fin n) d ∧
      y = (∑ j, treeMap K j (p j)) + wheelMap K q := by
  induction hy using Submodule.span_induction with
  | zero => exact ⟨0, 0, fun j => ⟨LieSubalgebra.zero_mem _, Submodule.zero_mem _⟩,
      Submodule.zero_mem _, by simp⟩
  | add y y' _ _ h h' =>
    obtain ⟨p, q, hp, hq, rfl⟩ := h
    obtain ⟨p', q', hp', hq', rfl⟩ := h'
    refine ⟨p + p', q + q', fun j => ⟨LieSubalgebra.add_mem _ (hp j).1 (hp' j).1,
      Submodule.add_mem _ (hp j).2 (hp' j).2⟩, Submodule.add_mem _ hq hq', ?_⟩
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
    abel
  | smul r y _ h =>
    obtain ⟨p, q, hp, hq, rfl⟩ := h
    exact ⟨r • p, r • q, fun j => ⟨LieSubalgebra.smul_mem _ r (hp j).1,
      Submodule.smul_mem _ r (hp j).2⟩, Submodule.smul_mem _ r hq, by
      simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum, smul_add]⟩
  | mem y hy =>
    obtain ⟨S, x, rfl, hx, rfl⟩ := hy
    rcases hx with ⟨c, j, X, ⟨hX, -⟩, rfl⟩ | ⟨c, a, X, ha, ⟨hX, -⟩, rfl⟩
    · refine ⟨Pi.single j (colour c X), 0, fun i => ?_, Submodule.zero_mem _, ?_⟩
      · by_cases hi : i = j
        · subst hi
          rw [Pi.single_eq_same]
          exact ⟨hX.colour_mem_lieSpan c, hX.colour_mem_gradedPart c⟩
        · rw [Pi.single_eq_of_ne hi]
          exact ⟨LieSubalgebra.zero_mem _, Submodule.zero_mem _⟩
      · rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, map_zero])
          (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, map_zero, add_zero,
          cls_treeRep c j hX]
    · obtain ⟨q, hq, e⟩ := exists_wheelMap_eq c ha hX
      exact ⟨0, q, fun i => ⟨LieSubalgebra.zero_mem _, Submodule.zero_mem _⟩, hq, by simpa using e⟩

omit [CharZero K] in
theorem mem_tder_iff {a : Fin n → KV.Ass K (Fin n)} :
    a ∈ KV.tder K n ↔ ∀ k, a k ∈ KV.lie K (Fin n) ∧ KV.Ass.coeff [k] (a k) = 0 := by
  simp only [KV.tder, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.proj_apply,
    Submodule.mem_inf, LinearMap.mem_ker]
  rfl

omit [CharZero K] in
theorem upper_series_mem_lie (D : KV.tder K n) (α : Fin n → K) (j : Fin n) :
    (D : Fin n → KV.Ass K (Fin n)) j + α j • KV.Ass.gen j ∈ KV.lie K (Fin n) :=
  LieSubalgebra.add_mem _ (mem_tder_iff.1 D.2 j).1
    (LieSubalgebra.smul_mem _ _ (KV.gen_mem_lie j))

/-- The terms of `u(D, α) + ι(b)` are connected. -/
theorem component_upper_add_wheelSum_mem_connected (D : KV.tder K n) (α : Fin n → K)
    (b : KV.tr K (Fin n)) (d : ℕ) :
    component (ArrowAlgebra.degreePart K n) d
      (ArrowAlgebra.upper D α + ArrowAlgebra.wheelsOfTr b) ∈ connected K ∅ 0 d := by
  obtain ⟨f, rfl⟩ := KV.tr.mk_surjective b
  rw [map_add, component_upper, component_wheelSum]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun j _ =>
      treeMap_mem_connected (KV.mem_lie_iff.1 (upper_series_mem_lie D α j) d)
        (KV.Ass.component_mem d _) j)
    (wheelMap_mem_connected (KV.Ass.component_mem d f))

/-- Every series of connected classes is `u(D, α) + ι(b)`. -/
theorem exists_upper_add_wheelSum {ℓ : GradedCompletion (ArrowAlgebra.degreePart K n)}
    (h : ∀ d, component (ArrowAlgebra.degreePart K n) d ℓ ∈ connected K ∅ 0 d) :
    ∃ (D : KV.tder K n) (α : Fin n → K) (b : KV.tr K (Fin n)),
      ℓ = ArrowAlgebra.upper D α + ArrowAlgebra.wheelsOfTr b := by
  choose p q hp hq e using fun d => exists_treeMap_add_wheelMap (h d)
  set f : Fin n → KV.Ass K (Fin n) :=
    fun j => GradedCompletion.mk _ fun d => ⟨p d j, (hp d j).2⟩ with hf
  set α : Fin n → K := fun j => KV.Ass.coeff [j] (f j)
  have hD : (fun j => f j - α j • KV.Ass.gen j) ∈ KV.tder K n := mem_tder_iff.2 fun j => by
    refine ⟨LieSubalgebra.sub_mem _ (KV.mem_lie_iff.2 fun d => ?_)
      (LieSubalgebra.smul_mem _ _ (KV.gen_mem_lie j)), ?_⟩
    · rw [hf, GradedCompletion.component_mk]
      exact (hp d j).1
    · rw [map_sub, map_smul, KV.Ass.coeff_gen, if_pos rfl, smul_eq_mul, mul_one, sub_self]
  refine ⟨⟨_, hD⟩, α, KV.tr.mk (GradedCompletion.mk _ fun d => ⟨q d, hq d⟩),
    GradedCompletion.ext fun d => ?_⟩
  rw [map_add, component_upper, component_wheelSum, GradedCompletion.component_mk, e d]
  refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
  rw [sub_add_cancel, hf, GradedCompletion.component_mk]

/-- The group-like series with constant term `1` are the exponentials `exp (u(D, α) + ι(b))`. -/
theorem isGroupLike_iff_exists_upper_wheelSum
    {X : GradedCompletion (ArrowAlgebra.degreePart K n)}
    (h1 : component (ArrowAlgebra.degreePart K n) 0 X = 1) :
    IsGroupLike X ↔ ∃ (D : KV.tder K n) (α : Fin n → K) (b : KV.tr K (Fin n)),
      X = GradedCompletion.exp (ArrowAlgebra.upper D α + ArrowAlgebra.wheelsOfTr b) := by
  rw [isGroupLike_iff_exists_exp h1]
  refine ⟨fun ⟨ℓ, hℓ, e⟩ => ?_, fun ⟨D, α, b, e⟩ =>
    ⟨_, component_upper_add_wheelSum_mem_connected D α b, e⟩⟩
  obtain ⟨D, α, b, rfl⟩ := exists_upper_add_wheelSum hℓ
  exact ⟨D, α, b, e⟩

end StrandWords

end WFoamB
