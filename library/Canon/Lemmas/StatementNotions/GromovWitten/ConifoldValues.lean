/-
Values of the graph sum of the resolved conifold.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldSum
import Canon.Lemmas.StatementNotions.GromovWitten.CoverGraph
import Canon.Lemmas.StatementNotions.GromovWitten.EllipticIntegral

/-!
# Values of the graph sum of the resolved conifold

For small genus and degree the sum over the graphs is computed for all weights of the torus.

## Main results

* `StatementNotions.GromovWitten.conifoldSum_exchange`: the two fixed points may be exchanged.
* `StatementNotions.GromovWitten.conifoldSum_degree_one`: the sum in degree one.
* `StatementNotions.GromovWitten.conifoldSum_elliptic`: genus one and degree one.
* `StatementNotions.GromovWitten.conifoldTerm_chain`: two lines with a node.
-/

noncomputable section

open Finset GromovWitten

namespace StatementNotions.GromovWitten

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- **The term of a cover with a curve at each end**: the line and its two ends. -/
theorem conifoldTerm_coverGraph (t a b : K) {d : ℕ} (hd : 0 < d) (h : Fin 2 → ℕ) (v : Fin 2)
    (c : Bool) :
    conifoldTerm t a b (coverGraph d hd h v c) = edgeContribution t a b (-1) (-1) d *
      (markedVertexContribution (h 0) ![t, a, b] (fun _ : Fin 1 => t / d) 0 *
        markedVertexContribution (h 1) ![-t, a + t, b + t] (fun _ : Fin 1 => -t / d) 0) / 4 := by
  have hone (g : ℕ) (w : Fin 3 → K) (z : K) : ∀ n, n = 1 →
      markedVertexContribution g w (fun _ : Fin n => z) 0 =
        markedVertexContribution g w (fun _ : Fin 1 => z) 0 := by
    rintro _ rfl
    rfl
  have hv (i : Fin 2) : markedVertexContribution (h (i - v))
      (conifoldWeight t a b ((coverGraph d hd h v c).place i))
      (fun _ : Fin ((coverGraph d hd h v c).flags i).length =>
        conifoldWeight t a b ((coverGraph d hd h v c).place i) 0 / d) 0 =
      if i = v then markedVertexContribution (h 0) ![t, a, b] (fun _ : Fin 1 => t / d) 0
      else markedVertexContribution (h 1) ![-t, a + t, b + t] (fun _ : Fin 1 => -t / d) 0 := by
    rw [hone _ _ _ _ (by rw [flags_coverGraph hd h v c i, List.length_singleton])]
    have hp := (show ∀ i v : Fin 2, ((i - v : Fin 2) : ℕ) = 0 ↔ i = v by decide) i v
    have hw : conifoldWeight t a b ((coverGraph d hd h v c).place i) =
        if i = v then ![t, a, b] else ![-t, a + t, b + t] := if_congr hp rfl rfl
    rw [hw]
    by_cases hi : i = v
    · simp [hi]
    · simp [hi, (show ∀ i v : Fin 2, i ≠ v → i - v = 1 by decide) i v hi]
  have hprod (x y : K) : ∏ i : Fin 2, (if i = v then x else y) = x * y := by
    fin_cases v <;> simp [mul_comm]
  rw [conifoldTerm]
  refine (congrArg₂ (fun x y => x * y / _) (Fin.prod_univ_one _)
    ((prod_congr rfl fun i _ => hv i).trans (hprod _ _))).trans ?_
  change _ / ((Nat.factorial 2 * Nat.factorial 1 * 2 ^ 1 : ℕ) : K) = _
  norm_num [Nat.factorial]

/-- **The sum in degree one** is over the genera of the curves at the two fixed points. -/
theorem conifoldSum_degree_one (t : K) (g : ℕ) (a b : K) :
    conifoldSum t g 1 a b = -(t ^ 2)⁻¹ * ∑ q ∈ antidiagonal g,
      markedVertexContribution q.1 ![t, a, b] (fun _ : Fin 1 => t) 0 *
        markedVertexContribution q.2 ![-t, a + t, b + t] (fun _ : Fin 1 => -t) 0 := by
  have := algebraRat.charZero K
  rw [conifoldSum, finsum_coverGraph Nat.one_pos g (conifoldTerm t a b) fun _ _ h h' =>
    (h' (numEdges_eq_one h)).elim, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_congr rfl fun x _ => conifoldTerm_coverGraph t a b Nat.one_pos ![q.1, q.2] x.1 x.2]
  simp [edgeContribution, lineBundleFactor_neg_one]
  field_simp

/-- The maps of degree one from a line are its isomorphisms: up to isomorphism there is one. -/
theorem conifoldSum_isomorphism {t : K} (ht : t ≠ 0) (a b : K) : conifoldSum t 0 1 a b = 1 := by
  rw [conifoldSum_degree_one, Finset.Nat.antidiagonal_zero, sum_singleton, vertex_zero_one,
    vertex_zero_one]
  field_simp

/-- The factor of an elliptic curve at the end of a line. -/
theorem vertex_elliptic {w : Fin 3 → K} (i : Fin 3) {t : K} (ht : t ≠ 0) (hw : w i = t) :
    markedVertexContribution 1 w (fun _ : Fin 1 => t) 0 = -(w (i + 1) + w (i + 2)) / 24 := by
  subst hw
  have h : ∀ k : Fin 1 → Fin (3 * 1 + 1 + 1), hodgeIntegral 1 (univ.val.map fun j => (k j : ℕ))
      (∏ i, dualHodgePolynomial 1 (w i)) =
        if (k 0 : ℕ) = 0 then -(w 0 * w 1 + w 0 * w 2 + w 1 * w 2) / 24
        else if (k 0 : ℕ) = 1 then w 0 * w 1 * w 2 / 24 else 0 := fun k =>
    hodgeIntegral_one_prod_dualHodgePolynomial w (k 0)
  rw [vertex_eq_sum _ _ _ fun h => absurd h one_ne_zero, Nat.cast_one, sub_self, zpow_zero,
    one_mul, sum_congr rfl fun k _ => congrArg _ (h k),
    ← (Equiv.funUnique (Fin 1) (Fin 5)).symm.sum_comp, Fin.sum_univ_five]
  fin_cases i <;>
  · simp at ht
    simp
    field_simp
    ring

/-- **In genus one the lines count `1 / 12`**, for any weights. -/
theorem conifoldSum_elliptic {t : K} (ht : t ≠ 0) (a b : K) : conifoldSum t 1 1 a b = 1 / 12 := by
  have := algebraRat.charZero K
  rw [conifoldSum_degree_one, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    sum_singleton, vertex_elliptic 0 ht rfl, vertex_elliptic 0 (neg_ne_zero.2 ht) rfl,
    vertex_zero_one, vertex_zero_one]
  simp
  field_simp
  ring

/-! ### Exchange of the two fixed points -/

/-- The graph with the two fixed points exchanged. -/
def exchange (Γ : resolvedConifold.LocalizationGraph) : resolvedConifold.LocalizationGraph :=
  { Γ with
    place := fun v => (Γ.place v).rev
    adjacent := fun e => by
      have key : ∀ σ τ : Fin 2, ∀ i j : Fin 3, resolvedConifold.Adjacent (σ, i) (τ, j) →
          resolvedConifold.Adjacent (σ.rev, i) (τ.rev, j) := by
        unfold ToricTriangulation.Adjacent
        decide
      exact key _ _ _ _ (Γ.adjacent e) }

theorem exchange_exchange (Γ : resolvedConifold.LocalizationGraph) : exchange (exchange Γ) = Γ := by
  simp [exchange]

theorem curveClass_eq (Γ : resolvedConifold.LocalizationGraph) :
    Γ.curveClass = conifoldClass (∑ e, Γ.degree e) := by
  simp only [ToricTriangulation.LocalizationGraph.curveClass, GopakumarVafa.curveClass_conifold,
    conifoldClass, sum_smul]

/-- **The two fixed points may be exchanged.** -/
theorem conifoldSum_exchange (t : K) (g d : ℕ) (a b : K) :
    conifoldSum (-t) g d (a + t) (b + t) = conifoldSum t g d a b := by
  have := algebraRat.charZero K
  let f (Γ : {Γ : resolvedConifold.LocalizationGraph //
        Γ.totalGenus = g ∧ Γ.curveClass = conifoldClass d}) :
      {Γ : resolvedConifold.LocalizationGraph //
        Γ.totalGenus = g ∧ Γ.curveClass = conifoldClass d} :=
    ⟨exchange Γ.1, Γ.2.1, (curveClass_eq _).trans ((curveClass_eq Γ.1).symm.trans Γ.2.2)⟩
  have hf : Function.Involutive f := fun Γ => Subtype.ext (exchange_exchange Γ.1)
  refine finsum_eq_of_bijective f hf.bijective fun Γ => ?_
  change _ = conifoldTerm t a b (exchange Γ.1)
  have hw : ∀ v, conifoldWeight t a b ((exchange Γ.1).place v) =
      conifoldWeight (-t) (a + t) (b + t) (Γ.1.place v) := fun v => by
    have hp := (show ∀ σ : Fin 2, (σ.rev : ℕ) = 0 ↔ ¬(σ : ℕ) = 0 by decide) (Γ.1.place v)
    refine (if_congr hp rfl rfl).trans ?_
    rw [ite_not, conifoldWeight, neg_neg, add_neg_cancel_right, add_neg_cancel_right]
  have he : ∀ e, edgeContribution (-t) (a + t) (b + t) (-1) (-1) (Γ.1.degree e) =
      edgeContribution t a b (-1) (-1) (Γ.1.degree e) := fun e => by
    rw [edgeContribution, edgeContribution, lineBundleFactor_neg_one_neg _ _ (Γ.1.degree_pos e),
      lineBundleFactor_neg_one_neg _ _ (Γ.1.degree_pos e), Even.neg_pow (even_two_mul _)]
  rw [conifoldTerm, conifoldTerm]
  simp only [hw, he]
  rfl

/-! ### Double covers -/

/-- **A chain of two lines** contributes the product of the weights of the two fibres at its node,
shared by the numberings. -/
theorem conifoldTerm_chain {Γ : resolvedConifold.LocalizationGraph} (hg : Γ.totalGenus = 0)
    (hd : Γ.curveClass = conifoldClass 2) (hE : Γ.numEdges ≠ 1) :
    (∀ {t : K}, t ≠ 0 → ∀ a b : K, conifoldTerm t a b Γ = a * b / (96 * t ^ 2)) ∨
    ∀ {t : K}, t ≠ 0 → ∀ a b : K, conifoldTerm t a b Γ = (a + t) * (b + t) / (96 * t ^ 2) := by
  have := algebraRat.charZero K
  obtain ⟨hdeg, hgen, v, hv, hw⟩ := exists_chain hg hd hE
  have hE2 : Γ.numEdges = 2 := by
    simpa [hdeg] using sum_degree_eq hd
  have key : ∀ {t : K}, t ≠ 0 → ∀ a b : K, conifoldTerm t a b Γ =
      conifoldWeight t a b (Γ.place v) 1 * conifoldWeight t a b (Γ.place v) 2 / (96 * t ^ 2) := by
    intro t ht a b
    let W (w : Fin Γ.numVertices) : K := conifoldWeight t a b (Γ.place w) 0
    have hV : Γ.numVertices = 3 := by
      have h1 := numVertices_le_numEdges_add_one Γ
      have h2 : (∑ v, Γ.genus v) + Γ.numEdges + 1 - Γ.numVertices = 0 := hg
      simp only [hgen, sum_const_zero] at h2
      omega
    have h1 : ∀ (g n : ℕ) (w : Fin 3 → K) (z : Fin n → K) (x : K), g = 0 → n = 1 →
        (∀ j, z j = x) → markedVertexContribution g w z 0 = x := by
      rintro _ _ w z x rfl rfl hz
      rw [vertex_zero_one, hz]
    have h2 : ∀ (g n : ℕ) (w : Fin 3 → K) (z : Fin n → K), g = 0 → n = 2 → w 0 ≠ 0 →
        (∀ j, z j = w 0) → markedVertexContribution g w z 0 = w 1 * w 2 / 2 := by
      rintro _ _ w z rfl rfl hw hz
      rw [vertex_zero_two w fun j => (hz j).symm ▸ hw, hz, hz]
      field_simp
      ring
    have hW (w) : W w = if (Γ.place w : ℕ) = 0 then t else -t := by
      simp only [W, conifoldWeight]
      split_ifs <;> rfl
    have hl : ∀ w, W w ^ 2 = t ^ 2 := fun w => by
      rw [hW]
      split_ifs <;> ring
    have hends : ∀ e, W (Γ.endVertex e false) * W (Γ.endVertex e true) = -t ^ 2 := fun e => by
      have key : ∀ σ τ : Fin 2, ∀ i j : Fin 3, resolvedConifold.Adjacent (σ, i) (τ, j) →
          ((σ : ℕ) = 0 ↔ (τ : ℕ) ≠ 0) := by
        unfold ToricTriangulation.Adjacent
        decide
      have h := key _ _ _ _ (Γ.adjacent e)
      rw [hW, hW]
      by_cases h0 : (Γ.place (Γ.endVertex e false) : ℕ) = 0
      · rw [if_pos h0, if_neg (h.1 h0)]
        ring
      · rw [if_neg h0, if_pos (not_not.1 fun h' => h0 (h.2 h'))]
        ring
    have hflags : ∏ w, W w ^ (Γ.flags w).length = t ^ 4 := by
      have h := congrArg Additive.toMul (sum_flags Γ fun x =>
        Additive.ofMul (W (Γ.endVertex x.1 x.2)))
      rw [toMul_sum, toMul_sum, Fintype.prod_prod_type] at h
      simp only [toMul_sum, toMul_ofMul, Fintype.prod_bool] at h
      have hend : ∀ (w : Fin Γ.numVertices) (x : Fin (Γ.flags w).length),
          Γ.endVertex ((Γ.flags w).get x).1 ((Γ.flags w).get x).2 = w := fun w x =>
        of_decide_eq_true (List.mem_filter.1 ((Γ.flags w).get_mem x)).2
      simp only [hend, prod_const, card_univ, Fintype.card_fin] at h
      rw [h, prod_congr rfl fun e _ => (mul_comm _ _).trans (hends e), prod_const, card_univ,
        Fintype.card_fin, hE2]
      ring
    have hleaves : ∏ w ∈ univ.erase v, W w = t ^ 2 := by
      rw [← mul_prod_erase univ _ (mem_univ v), hv, hl] at hflags
      have h3 : ∏ w ∈ univ.erase v, W w ^ (Γ.flags w).length = ∏ w ∈ univ.erase v, W w :=
        prod_congr rfl fun w hw' => by rw [hw w (ne_of_mem_erase hw'), pow_one]
      rw [h3] at hflags
      exact mul_left_cancel₀ (pow_ne_zero 2 ht) (hflags.trans (by ring))
    rw [conifoldTerm, ← mul_prod_erase univ _ (mem_univ v),
      h2 _ _ _ _ (hgen v) hv (conifoldWeight_zero_ne_zero ht a b _) fun j => by
        rw [hdeg, Nat.cast_one, div_one],
      prod_congr rfl fun w hw' => h1 _ _ _ _ (W w) (hgen w)
        (hw w (ne_of_mem_erase hw')) fun j => by rw [hdeg, Nat.cast_one, div_one], hleaves,
      hV]
    simp only [hdeg, prod_const, card_univ, Fintype.card_fin, hE2]
    simp [edgeContribution, lineBundleFactor_neg_one, Nat.factorial]
    field_simp
    ring
  by_cases hp : (Γ.place v : ℕ) = 0
  · exact .inl fun ht a b => (key ht a b).trans (by simp [conifoldWeight, hp])
  · exact .inr fun ht a b => (key ht a b).trans (by simp [conifoldWeight, hp])

end StatementNotions.GromovWitten
