/-
Marked points on the stable maps to the resolved conifold.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.StringEquation
import Canon.Lemmas.StatementNotions.GromovWitten.VirtualClass

/-!
# Marked points on the stable maps to the resolved conifold

The string and the dilaton equation hold at every vertex of a localisation graph.  The flags of an
edge have opposite weights at its two ends, so over a graph the terms of the string equation add up
to the integral of the class at the new marked point over the curve.

## Main results

* `StatementNotions.GromovWitten.fixedIntegral_one_cons`: the dilaton equation.
* `StatementNotions.GromovWitten.fixedIntegral_zero_cons`: the string and the divisor equation.
-/

noncomputable section

open Finset GromovWitten FurtherNotions

namespace StatementNotions.GromovWitten

/-! ### Exponents at the marked points -/

section Exponents

variable {n V : ℕ} (p : Fin n → Fin V) (k : Fin n → ℕ)

/-- The exponents at the marked points on a vertex. -/
abbrev exponents (v : Fin V) : List ℕ :=
  ((List.finRange n).filter fun j => p j = v).map k

theorem exponents_eq (v : Fin V) :
    (exponents p k v : Multiset ℕ) = (univ.filter fun j => p j = v).val.map k := by
  rw [exponents, ← Multiset.map_coe, ← Multiset.filter_coe]
  rfl

/-- One marked point more on a vertex. -/
theorem exponents_cons (v₀ : Fin V) (k₀ : ℕ) (v : Fin V) :
    exponents (Fin.cons v₀ p : Fin (n + 1) → Fin V) (Fin.cons k₀ k : Fin (n + 1) → ℕ) v =
      if v₀ = v then k₀ :: exponents p k v else exponents p k v := by
  simp only [exponents, List.finRange_succ, List.filter_cons, Fin.cons_zero, decide_eq_true_eq,
    List.filter_map, Function.comp_def, Fin.cons_succ]
  split_ifs <;> simp

/-- Another exponent at a marked point. -/
theorem exponents_update (i : Fin n) (x : ℕ) :
    (exponents p (Function.update k i x) (p i) : Multiset ℕ) =
      x ::ₘ (exponents p k (p i) : Multiset ℕ).erase (k i) := by
  have h : (univ.filter fun j => p j = p i).val =
      i ::ₘ ((univ.filter fun j => p j = p i).erase i).val := by
    rw [erase_val, Multiset.cons_erase (by simp)]
  rw [exponents_eq, exponents_eq, h, Multiset.map_cons, Multiset.map_cons, Function.update_self,
    Multiset.erase_cons_head]
  exact congrArg _ (Multiset.map_congr rfl fun j hj =>
    Function.update_of_ne (ne_of_mem_erase (mem_def.2 hj)) _ _)

theorem exponents_update_of_ne {i : Fin n} {v : Fin V} (h : v ≠ p i) (x : ℕ) :
    exponents p (Function.update k i x) v = exponents p k v :=
  List.map_congr_left fun j hj => Function.update_of_ne (fun hi => h <| by
    rw [← hi, of_decide_eq_true (List.mem_filter.1 hj).2]) _ _

/-- Every marked point lies on one vertex. -/
theorem sum_length_exponents : ∑ v, (exponents p k v).length = n := by
  simp only [← Multiset.coe_card, exponents_eq, Multiset.card_map, card_val]
  simpa using (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := p) fun _ _ => by simp).symm

end Exponents

/-! ### One graph -/

section Graph

variable {X : ToricTriangulation} (Γ : X.LocalizationGraph) (w : Fin X.numTriangles → Fin 3 → ℂ)

/-- The weights of the tangent lines of the covers at a vertex. -/
abbrev branchWeights (v : Fin Γ.numVertices) : List ℂ :=
  (Γ.flags v).map fun h => w (Γ.place v) (Γ.endAxis h.1 h.2) / Γ.degree h.1

/-- The contribution of a vertex. -/
abbrev vertexTerm (v : Fin Γ.numVertices) (a : Multiset ℕ) : ℂ :=
  markedVertexContribution (Γ.genus v) (w (Γ.place v))
    (fun j : Fin (branchWeights Γ w v).length => (branchWeights Γ w v)[j]) a

/-- The dilaton equation at a vertex of a graph. -/
theorem vertexTerm_one_cons (v : Fin Γ.numVertices) (c : Multiset ℕ) :
    vertexTerm Γ w v (1 ::ₘ c) =
      (2 * Γ.genus v - 2 + ((Γ.flags v).length + c.card)) * vertexTerm Γ w v c := by
  have h := length_flags_pos Γ v
  refine (FurtherTheory.TorusKnotBrane.markedVertexContribution_one_cons fun h' => ?_).trans
    (congrArg (· * _) (by rw [List.length_map]))
  rw [List.length_map] at h'
  omega

variable {w} (hw : ∀ e b, w (Γ.place (Γ.endVertex e b)) (Γ.endAxis e b) ≠ 0)
include hw

theorem branchWeights_ne_zero (v : Fin Γ.numVertices) : ∀ x ∈ branchWeights Γ w v, x ≠ 0 :=
  fun x hx => by
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
    have he : Γ.endVertex h.1 h.2 = v := by
      simpa [ToricTriangulation.LocalizationGraph.flags] using (List.mem_filter.1 hh).2
    exact div_ne_zero (he ▸ hw h.1 h.2) (Nat.cast_ne_zero.2 (Γ.degree_pos _).ne')

/-- The integral over the locus of a graph is a product over its vertices, times a factor that does
not see the marked points. -/
theorem exists_fixedIntegral_eq_prod :
    ∃ c : ℂ, ∀ a, Γ.fixedIntegral w a = c * ∏ v, vertexTerm Γ w v (a v) :=
  ⟨(∏ e, coverClass (w (Γ.place (Γ.endVertex e false)) (Γ.endAxis e false))
    (w (Γ.place (Γ.endVertex e false))) (fun i =>
      ![2, (Γ.side e).normalDegree.1, (Γ.side e).normalDegree.2] (i - Γ.endAxis e false))
        (Γ.degree e)) / (∏ e, (Γ.degree e : ℂ)) /
    (Γ.numVertices.factorial * Γ.numEdges.factorial * 2 ^ Γ.numEdges : ℕ), fun a => by
    rw [ToricTriangulation.LocalizationGraph.fixedIntegral,
      FixedLocus.integral_eq_prod _ _ _ (z := branchWeights Γ w) (fun _ => rfl)
        (branchWeights_ne_zero Γ hw)]
    ring⟩

/-- The string equation at a vertex of a graph. -/
theorem vertexTerm_zero_cons {v : Fin Γ.numVertices}
    (h2 : (Γ.flags v).length = 2 → (branchWeights Γ w v).sum ≠ 0) (c : Multiset ℕ) :
    vertexTerm Γ w v (0 ::ₘ c) = ((branchWeights Γ w v).map (·⁻¹)).sum * vertexTerm Γ w v c +
      (c.map fun a => if a = 0 then 0 else vertexTerm Γ w v ((a - 1) ::ₘ c.erase a)).sum := by
  rw [← Fin.sum_univ_fun_getElem]
  exact markedVertexContribution_zero_cons (by simpa using length_flags_pos Γ v)
    (fun j => branchWeights_ne_zero Γ hw v _ (List.getElem_mem _)) fun _ h e =>
      h2 (by simpa using h) ((Fin.sum_univ_getElem _).symm.trans e)

/-- **The string equation at a graph.** -/
theorem sum_fixedIntegral_zero_cons
    (h2 : ∀ v, (Γ.flags v).length = 2 → (branchWeights Γ w v).sum ≠ 0)
    (D : Fin Γ.numVertices → ℂ) {n : ℕ} (p : Fin n → Fin Γ.numVertices) (k : Fin n → ℕ) :
    ∑ v₀, D v₀ * Γ.fixedIntegral w (exponents (Fin.cons v₀ p : Fin (n + 1) → _)
        (Fin.cons 0 k : Fin (n + 1) → ℕ)) =
      (∑ v, D v * ((branchWeights Γ w v).map (·⁻¹)).sum) * Γ.fixedIntegral w (exponents p k) +
        ∑ i, if k i = 0 then 0 else
          D (p i) * Γ.fixedIntegral w (exponents p (Function.update k i (k i - 1))) := by
  obtain ⟨c, hc⟩ := exists_fixedIntegral_eq_prod Γ hw
  have key v₀ : ∏ v, vertexTerm Γ w v (exponents (Fin.cons v₀ p : Fin (n + 1) → _)
        (Fin.cons 0 k : Fin (n + 1) → ℕ) v) =
      ((branchWeights Γ w v₀).map (·⁻¹)).sum * ∏ v, vertexTerm Γ w v (exponents p k v) +
        ∑ i with p i = v₀, if k i = 0 then 0 else
          ∏ v, vertexTerm Γ w v (exponents p (Function.update k i (k i - 1)) v) := by
    have hr (f : Fin Γ.numVertices → ℂ) : ∏ v, f v = f v₀ * ∏ v ∈ univ.erase v₀, f v :=
      (mul_prod_erase _ _ (mem_univ v₀)).symm
    have h0 : ((exponents p k v₀ : Multiset ℕ).map fun a => if a = 0 then 0 else
        vertexTerm Γ w v₀ ((a - 1) ::ₘ (exponents p k v₀ : Multiset ℕ).erase a)).sum =
          ∑ i with p i = v₀, if k i = 0 then 0 else
            vertexTerm Γ w v₀ ((k i - 1) ::ₘ (exponents p k v₀ : Multiset ℕ).erase (k i)) := by
      rw [sum_eq_multiset_sum]
      nth_rw 2 [exponents_eq]
      rw [Multiset.map_map]
      rfl
    rw [hr, exponents_cons, if_pos rfl, ← Multiset.cons_coe, vertexTerm_zero_cons Γ hw (h2 v₀), h0,
      add_mul, mul_assoc, hr fun v => vertexTerm Γ w v (exponents p k v), sum_mul,
      prod_congr rfl fun v hv => by rw [exponents_cons, if_neg (ne_of_mem_erase hv).symm]]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    obtain rfl := (mem_filter.1 hi).2
    rw [ite_mul, zero_mul, hr, exponents_update]
    exact congrArg _ (congrArg _ (prod_congr rfl fun v hv => by
      rw [exponents_update_of_ne p k (ne_of_mem_erase hv)]))
  simp only [hc, key, mul_add, sum_add_distrib, sum_mul]
  refine congrArg₂ _ (sum_congr rfl fun v _ => by ring) ?_
  rw [← sum_fiberwise univ p]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.1 hi).2]
  split_ifs <;> simp

/-- **The dilaton equation at a graph.** -/
theorem sum_fixedIntegral_one_cons {n : ℕ} (p : Fin n → Fin Γ.numVertices) (k : Fin n → ℕ) :
    ∑ v₀, Γ.fixedIntegral w (exponents (Fin.cons v₀ p : Fin (n + 1) → _)
        (Fin.cons 1 k : Fin (n + 1) → ℕ)) =
      (2 * Γ.totalGenus - 2 + n) * Γ.fixedIntegral w (exponents p k) := by
  obtain ⟨c, hc⟩ := exists_fixedIntegral_eq_prod Γ hw
  have key v₀ : ∏ v, vertexTerm Γ w v (exponents (Fin.cons v₀ p : Fin (n + 1) → _)
        (Fin.cons 1 k : Fin (n + 1) → ℕ) v) =
      (2 * Γ.genus v₀ - 2 + ((Γ.flags v₀).length + (exponents p k v₀).length)) *
        ∏ v, vertexTerm Γ w v (exponents p k v) := by
    have hr (f : Fin Γ.numVertices → ℂ) : ∏ v, f v = f v₀ * ∏ v ∈ univ.erase v₀, f v :=
      (mul_prod_erase _ _ (mem_univ v₀)).symm
    rw [hr, exponents_cons, if_pos rfl, ← Multiset.cons_coe, vertexTerm_one_cons, Multiset.coe_card,
      hr fun v => vertexTerm Γ w v (exponents p k v), ← mul_assoc, prod_congr rfl fun v hv => by
        rw [exponents_cons, if_neg (ne_of_mem_erase hv).symm]]
  have h1 : ∑ v, ((Γ.flags v).length : ℂ) = 2 * Γ.numEdges := mod_cast sum_length_flags Γ
  have h2 : ∑ v, ((exponents p k v).length : ℂ) = n := mod_cast sum_length_exponents p k
  have h3 : (Γ.totalGenus : ℂ) = ∑ v, (Γ.genus v : ℂ) + Γ.numEdges + 1 - Γ.numVertices := by
    have := numVertices_le_numEdges_add_one Γ
    rw [ToricTriangulation.LocalizationGraph.totalGenus, Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [hc, key]
  rw [← mul_sum, ← sum_mul, mul_left_comm]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2, h3, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end Graph

/-! ### The invariants -/

section Conifold

variable {t : ℂ} (a b : ℂ)

/-- The weights of the torus on the tangent line of the zero section at an end of an edge. -/
theorem torusWeight_end (Γ : resolvedConifold.LocalizationGraph) (e : Fin Γ.numEdges) (c : Bool) :
    resolvedConifold.torusWeight ![a, b, a + b + t] (Γ.place (Γ.endVertex e c)) (Γ.endAxis e c) =
      if (Γ.place (Γ.endVertex e c)).val = 0 then t else -t := by
  rw [endAxis_resolvedConifold, torusWeight_resolvedConifold]
  beta_reduce
  split_ifs <;> rfl

/-- **The dilaton equation**: a marked point with its cotangent line class and the class `1` counts
the marked points, up to `2g - 2`. -/
theorem fixedIntegral_one_cons (ht : t ≠ 0) (g : ℕ) {d : ℕ} (hd : 0 < d) {n : ℕ} (k : Fin n → ℕ)
    (γ : Fin n → Fin resolvedConifold.numTriangles → ℂ) :
    resolvedConifold.fixedIntegral ![a, b, a + b + t] g (conifoldClass d)
        (Fin.cons 1 k : Fin (n + 1) → ℕ) (Fin.cons 1 γ) =
      (2 * g - 2 + n) *
        resolvedConifold.fixedIntegral ![a, b, a + b + t] g (conifoldClass d) k γ := by
  have hβ := GopakumarVafa.conifoldClass_ne_zero hd.ne'
  rw [ToricTriangulation.fixedIntegral, if_neg hβ, ToricTriangulation.fixedIntegral, if_neg hβ,
    mul_finsum]
  refine finsum_congr fun Γ => ?_
  rw [← (Fin.consEquiv fun _ => Fin Γ.1.numVertices).sum_comp, Fintype.sum_prod_type, sum_comm,
    mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.one_apply,
    one_mul]
  rw [← mul_sum, sum_fixedIntegral_one_cons Γ.1 (fun e c => ?_) p k, Γ.2.1]
  · ring
  · rw [torusWeight_end]
    split_ifs
    exacts [ht, neg_ne_zero.2 ht]

/-- The ends of an edge lie over the two fixed points. -/
theorem sum_ends {M : Type*} [AddCommMonoid M] (Γ : resolvedConifold.LocalizationGraph)
    (e : Fin Γ.numEdges) (f : Fin resolvedConifold.numTriangles → M) :
    ∑ c, f (Γ.place (Γ.endVertex e c)) = f ⟨0, Nat.two_pos⟩ + f ⟨1, Nat.one_lt_two⟩ := by
  rw [Fintype.sum_bool]
  obtain h | h := GopakumarVafa.interiorSide_eq_or (Γ.side e)
  · have h1 := congrArg (fun e => e.source.1) h
    have h2 := congrArg (fun e => e.target.1) h
    exact (congrArg₂ (f · + f ·) h2 h1).trans (add_comm _ _)
  · have h1 := congrArg (fun e => e.source.1) h
    have h2 := congrArg (fun e => e.target.1) h
    exact congrArg₂ (f · + f ·) h2 h1

/-- The integral of a class over the curve of a graph, by localisation. -/
theorem sum_inv_branchWeights {Γ : resolvedConifold.LocalizationGraph} {d : ℕ}
    (h : Γ.curveClass = conifoldClass d) (D : Fin resolvedConifold.numTriangles → ℂ) :
    ∑ v, D (Γ.place v) *
        ((branchWeights Γ (resolvedConifold.torusWeight ![a, b, a + b + t]) v).map (·⁻¹)).sum =
      d * ((D ⟨0, Nat.two_pos⟩ - D ⟨1, Nat.one_lt_two⟩) / t) := by
  obtain ⟨f, hf⟩ : ∃ f : Fin resolvedConifold.numTriangles → ℂ,
      ∀ σ, f σ = D σ * (if σ.val = 0 then t else -t)⁻¹ := ⟨_, fun _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin Γ.numEdges × Bool → ℂ,
      ∀ h, F h = Γ.degree h.1 * f (Γ.place (Γ.endVertex h.1 h.2)) := ⟨_, fun _ => rfl⟩
  have hv v : D (Γ.place v) *
      ((branchWeights Γ (resolvedConifold.torusWeight ![a, b, a + b + t]) v).map (·⁻¹)).sum =
        ∑ j : Fin (Γ.flags v).length, F ((Γ.flags v).get j) := by
    refine Eq.trans ?_ (Fin.sum_univ_fun_getElem (Γ.flags v) F).symm
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg _ (List.map_congr_left fun h hh => ?_)
    obtain rfl : Γ.endVertex h.1 h.2 = v := of_decide_eq_true (List.mem_filter.1 hh).2
    rw [Function.comp_apply, torusWeight_end, hF, hf, inv_div]
    ring
  rw [sum_congr rfl fun v _ => hv v, sum_flags, Fintype.sum_prod_type]
  simp only [hF, ← mul_sum, sum_ends]
  rw [← sum_mul, ← Nat.cast_sum, sum_degree_eq h, hf, hf, if_pos rfl, if_neg one_ne_zero]
  ring

/-- The tangent lines of two covers at one vertex do not have opposite weights. -/
theorem sum_branchWeights_ne_zero (ht : t ≠ 0) (Γ : resolvedConifold.LocalizationGraph)
    {v : Fin Γ.numVertices} (h : (Γ.flags v).length = 2) :
    (branchWeights Γ (resolvedConifold.torusWeight ![a, b, a + b + t]) v).sum ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := List.length_eq_two.1 h
  have hw (h : Fin Γ.numEdges × Bool) (hh : h ∈ Γ.flags v) :
      resolvedConifold.torusWeight ![a, b, a + b + t] (Γ.place v) (Γ.endAxis h.1 h.2) =
        if (Γ.place v).val = 0 then t else -t := by
    obtain rfl : Γ.endVertex h.1 h.2 = v := of_decide_eq_true (List.mem_filter.1 hh).2
    exact torusWeight_end a b Γ _ _
  have hs : (if (Γ.place v).val = 0 then t else -t) ≠ 0 := by
    split_ifs
    exacts [ht, neg_ne_zero.2 ht]
  have hx : (Γ.degree x.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos _).ne'
  have hy : (Γ.degree y.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos _).ne'
  have hd : (Γ.degree x.1 + Γ.degree y.1 : ℂ) ≠ 0 :=
    mod_cast (Nat.add_pos_left (Γ.degree_pos _) _).ne'
  rw [branchWeights, List.map_congr_left fun h hh => by rw [hw h hh], hxy]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [div_add_div _ _ hx hy, mul_comm (Γ.degree x.1 : ℂ), ← mul_add, add_comm]
  exact div_ne_zero (mul_ne_zero hs hd) (mul_ne_zero hx hy)

/-- **The string and the divisor equation**: a marked point with a class `D` and without its
cotangent line class gives the integral of `D` over the curve, and the terms in which it lies on
another marked point. -/
theorem fixedIntegral_zero_cons (ht : t ≠ 0) (g : ℕ) {d : ℕ} (hd : 0 < d)
    (D : Fin resolvedConifold.numTriangles → ℂ) {n : ℕ} (k : Fin n → ℕ)
    (γ : Fin n → Fin resolvedConifold.numTriangles → ℂ) :
    resolvedConifold.fixedIntegral ![a, b, a + b + t] g (conifoldClass d)
        (Fin.cons 0 k : Fin (n + 1) → ℕ) (Fin.cons D γ) =
      d * ((D ⟨0, Nat.two_pos⟩ - D ⟨1, Nat.one_lt_two⟩) / t) *
          resolvedConifold.fixedIntegral ![a, b, a + b + t] g (conifoldClass d) k γ +
        ∑ i, if k i = 0 then 0 else
          resolvedConifold.fixedIntegral ![a, b, a + b + t] g (conifoldClass d)
            (Function.update k i (k i - 1)) (Function.update γ i (D * γ i)) := by
  have hβ := GopakumarVafa.conifoldClass_ne_zero hd.ne'
  have := finite_conifoldGraphs g d
  let _ := Fintype.ofFinite {Γ : resolvedConifold.LocalizationGraph //
    Γ.totalGenus = g ∧ Γ.curveClass = conifoldClass d}
  simp only [ToricTriangulation.fixedIntegral, if_neg hβ,
    finsum_eq_sum_of_fintype]
  have hi i (x : ℂ) : (if k i = 0 then 0 else x) = (if k i = 0 then 0 else 1) * x := by
    split_ifs <;> simp
  rw [sum_congr rfl fun i _ => hi i _]
  simp only [mul_sum]
  rw [sum_comm (s := univ (α := Fin n)), ← sum_add_distrib]
  refine sum_congr rfl fun Γ _ => ?_
  rw [← (Fin.consEquiv fun _ => Fin Γ.1.numVertices).sum_comp, Fintype.sum_prod_type, sum_comm,
    sum_comm (s := univ (α := Fin n)), ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have hw e c : resolvedConifold.torusWeight ![a, b, a + b + t] (Γ.1.place (Γ.1.endVertex e c))
      (Γ.1.endAxis e c) ≠ 0 := by
    rw [torusWeight_end]
    split_ifs
    exacts [ht, neg_ne_zero.2 ht]
  have hγ i : ∏ j, Function.update γ i (D * γ i) j (Γ.1.place (p j)) =
      D (Γ.1.place (p i)) * ∏ j, γ j (Γ.1.place (p j)) := by
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => γ j (Γ.1.place (p j)))
      (mem_univ i), Function.update_self, Pi.mul_apply, mul_assoc]
    exact congrArg _ (congrArg _ (prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (ne_of_mem_erase hj)]))
  have key := congrArg (fun x => (∏ j, γ j (Γ.1.place (p j))) * x)
    (sum_fixedIntegral_zero_cons Γ.1 hw (fun _ => sum_branchWeights_ne_zero a b ht Γ.1)
      (fun v => D (Γ.1.place v)) p k)
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hγ]
  rw [sum_inv_branchWeights a b Γ.2.2] at key
  simp only [mul_add, mul_sum] at key
  refine Eq.trans (sum_congr rfl fun v _ => by ring) (key.trans ?_)
  refine congrArg₂ _ (by ring) (sum_congr rfl fun i _ => ?_)
  rw [hi]
  ring

end Conifold

end StatementNotions.GromovWitten
