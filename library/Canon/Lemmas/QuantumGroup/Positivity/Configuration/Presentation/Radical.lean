/-
The radical of a configuration without groups is the ideal of its relations.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Presentation.Relations
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Presentation.Triangular

/-!
# The presentation of the ring of a configuration without groups

The relation of a node is monic of degree the rank in the class of the node over the classes of
the nodes before it, and the relation of the line layer is monic over the classes of the nodes.
So the standard monomials span the quotient by the relations.  There are as many of them as fixed
points, so the relations generate the radical.

* `HodgeRiemann.Configuration.relationIdeal`: the ideal of the relations.
* `HodgeRiemann.Configuration.genBound`, `HodgeRiemann.Configuration.genOrder`: the bounds and
  the ranks of the generators.
* `HodgeRiemann.Configuration.IsValidWith.radical_eq_relationIdeal`.
-/

open Finset MvPolynomial

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V) {k : ℕ}
  (arr : Fin k → c.Arrow)

/-- The ideal of the relations of the nodes and of the line layer. -/
noncomputable def relationIdeal : Ideal (MvPolynomial c.Gen ℝ) :=
  Ideal.span (insert (c.layerRelation arr) (Set.range c.nodeRelation))

/-- The bound of the exponent of a generator. -/
def genBound : c.Gen → ℕ :=
  Sum.elim c.nodeRank (Sum.elim (fun _ => 1) fun _ => Fintype.card (c.Entry arr) + 1)

/-- The rank of a generator: the nodes in their order, then the line layer. -/
def genOrder : c.Gen → ℕ :=
  Sum.elim (fun r => (r : ℕ)) fun _ => c.numNodes

variable {c} {arr}

theorem eval_single_eq_coeff {σ : Type*} [DecidableEq σ] {i : σ} {m : ℕ} {f : MvPolynomial σ ℝ}
    (hf : f.IsHomogeneous m) :
    MvPolynomial.eval (Pi.single i 1) f = coeff (Finsupp.single i m) f := by
  rw [MvPolynomial.eval_eq, Finset.sum_eq_single (Finsupp.single i m)]
  · rw [Finset.prod_eq_one fun j hj => ?_, mul_one]
    obtain rfl : j = i := by
      simpa using Finsupp.support_single_subset hj
    rw [Pi.single_eq_same, one_pow]
  · intro d hd hne
    obtain ⟨j, hj, hji⟩ : ∃ j ∈ d.support, j ≠ i := by
      by_contra hc
      push Not at hc
      refine hne ?_
      have hsub : d.support ⊆ {i} := fun j hj => by simpa using hc j hj
      have hdeg : d.degree = m := hf.degree_eq_sum_deg_support hd ▸ rfl
      rw [Finsupp.support_subset_singleton.1 hsub] at hdeg ⊢
      rw [Finsupp.degree_single] at hdeg
      rw [hdeg]
    rw [Finset.prod_eq_zero hj, mul_zero]
    rw [Pi.single_eq_of_ne hji, zero_pow (Finsupp.mem_support_iff.1 hj)]
  · intro h
    simp [notMem_support_iff.1 h]

/-- A homogeneous relation with coefficient `u` at the power of a variable reduces that power. -/
theorem pow_mem_lower_sup {σ : Type*} [Fintype σ] [DecidableEq σ] (ρ : σ → ℕ) {i : σ} {m : ℕ}
    {I : Ideal (MvPolynomial σ ℝ)} {f : MvPolynomial σ ℝ} (hf : f.IsHomogeneous m) (hfI : f ∈ I)
    (hsupp : f ∈ supported ℝ {j | j = i ∨ ρ j < ρ i})
    (hne : MvPolynomial.eval (Pi.single i 1) f ≠ 0) :
    MvPolynomial.X i ^ m ∈ Submodule.span ℝ
      ((fun e => monomial e (1 : ℝ)) '' {e | Triangular.IsLower ρ i m e}) ⊔
        I.restrictScalars ℝ := by
  rw [eval_single_eq_coeff hf] at hne
  set u := coeff (Finsupp.single i m) f
  have hg : u • MvPolynomial.X i ^ m - f ∈ Submodule.span ℝ
      ((fun e => monomial e (1 : ℝ)) '' {e | Triangular.IsLower ρ i m e}) := by
    rw [MvPolynomial.as_sum (u • MvPolynomial.X i ^ m - f)]
    refine Submodule.sum_mem _ fun d hd => ?_
    rw [← mul_one (coeff d _), ← smul_eq_mul, ← smul_monomial]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, ?_, rfl⟩)
    rw [mem_support_iff, coeff_sub, coeff_smul, X_pow_eq_monomial, coeff_monomial] at hd
    have hdm : d ≠ Finsupp.single i m := fun e => hd (by subst e; simp [u])
    rw [if_neg (Ne.symm hdm), smul_zero, zero_sub, neg_ne_zero] at hd
    have hdeg : d.degree = m := hf.degree_eq_sum_deg_support (mem_support_iff.2 hd) ▸ rfl
    have hvars : ∀ j, d j ≠ 0 → j = i ∨ ρ j < ρ i := fun j hj =>
      mem_supported.1 hsupp (mem_coe.2 ((mem_vars_iff_mem_support j).2
        ⟨d, mem_support_iff.2 hd, Finsupp.mem_support_iff.2 hj⟩))
    refine ⟨hdeg, lt_of_le_of_ne (hdeg ▸ Finsupp.le_degree i d) fun hdi => hdm ?_, hvars⟩
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp [hdi]
    · rw [Finsupp.single_eq_of_ne hj]
      by_contra h0
      have h2 := Finset.add_le_sum (fun x _ => Nat.zero_le (d x)) (mem_univ i) (mem_univ j) hj.symm
      rw [← Finsupp.degree_eq_sum, hdeg, hdi] at h2
      omega
  have hu : u • MvPolynomial.X i ^ m ∈ Submodule.span ℝ
      ((fun e => monomial e (1 : ℝ)) '' {e | Triangular.IsLower ρ i m e}) ⊔
        I.restrictScalars ℝ :=
    Submodule.mem_sup.2 ⟨_, hg, f, hfI, sub_add_cancel _ _⟩
  have h := Submodule.smul_mem _ u⁻¹ hu
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h

/-- The series whose coefficient at `n` is homogeneous of degree `n` over the variables in `S`. -/
noncomputable def gradedSeries {σ : Type*} (S : Set σ) :
    Submonoid (PowerSeries (MvPolynomial σ ℝ)) where
  carrier := {F | ∀ n, (PowerSeries.coeff n F).IsHomogeneous n ∧
    PowerSeries.coeff n F ∈ supported ℝ S}
  one_mem' n := by
    rw [PowerSeries.coeff_one]
    split_ifs with h
    · exact ⟨h ▸ isHomogeneous_one _ _, one_mem _⟩
    · exact ⟨isHomogeneous_zero _ _ _, zero_mem _⟩
  mul_mem' {F G} hF hG n := by
    rw [PowerSeries.coeff_mul]
    refine ⟨IsHomogeneous.sum _ _ _ fun p hp => ?_,
      sum_mem fun p _ => mul_mem (hF p.1).2 (hG p.2).2⟩
    rw [← mem_antidiagonal.1 hp]
    exact (hF p.1).1.mul (hG p.2).1

theorem one_add_C_mul_X_mem_gradedSeries {σ : Type*} {S : Set σ} {a : MvPolynomial σ ℝ}
    (ha : a.IsHomogeneous 1) (haS : a ∈ supported ℝ S) :
    1 + PowerSeries.C a * PowerSeries.X ∈ gradedSeries S := fun n => by
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, PowerSeries.coeff_X]
  rcases n with _ | _ | n
  · simp [isHomogeneous_one, one_mem]
  · simp [ha, haS]
  · simp [isHomogeneous_zero, zero_mem]

theorem geometric_mem_gradedSeries {σ : Type*} {S : Set σ} {a : MvPolynomial σ ℝ}
    (ha : a.IsHomogeneous 1) (haS : a ∈ supported ℝ S) :
    (PowerSeries.mk fun n => (-a) ^ n) ∈ gradedSeries S := fun n => by
  rw [PowerSeries.coeff_mk]
  exact ⟨by simpa using ha.neg.pow n, pow_mem (neg_mem haS) n⟩

theorem nodeRoot_isHomogeneous (r : Fin c.numNodes) : (c.nodeRoot r).IsHomogeneous 1 := by
  refine (isHomogeneous_X _ _).sub ?_
  rcases c.up r with _ | s
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_X _ _

theorem nodeRoot_mem_supported {r s : Fin c.numNodes} (hs : s ≤ r) :
    c.nodeRoot s ∈ supported ℝ (Sum.inl '' {t | t ≤ r} : Set c.Gen) := by
  refine sub_mem (X_mem_supported.2 ⟨s, hs, rfl⟩) ?_
  rcases hu : c.up s with _ | t
  · exact zero_mem _
  · exact X_mem_supported.2 ⟨t, (c.up_lt s t hu).le.trans hs, rfl⟩

/-- The Chern and Segre series of the nodes up to one are graded over their classes. -/
theorem series_mem_gradedSeries (r : Fin c.numNodes) : ∀ s ≤ r,
    c.chernSeries s ∈ gradedSeries (Sum.inl '' {t | t ≤ r} : Set c.Gen) ∧
      c.segreSeries s ∈ gradedSeries (Sum.inl '' {t | t ≤ r} : Set c.Gen) := by
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
    intro hs
    rw [chernSeries_eq, segreSeries_eq]
    have h := nodeRoot_mem_supported hs
    have h1 := one_add_C_mul_X_mem_gradedSeries (nodeRoot_isHomogeneous s) h
    have h2 := geometric_mem_gradedSeries (nodeRoot_isHomogeneous s) h
    rcases hu : c.up s with _ | t
    · exact ⟨mul_mem (one_mem _) h1, mul_mem (one_mem _) h2⟩
    · have ht := ih t (c.up_lt s t hu) ((c.up_lt s t hu).le.trans hs)
      exact ⟨mul_mem ht.1 h1, mul_mem ht.2 h2⟩

/-- A ring map killing the classes of the nodes before `r` sends their series to `1`. -/
theorem map_series_eq_one {Q : Type*} [CommRing Q] (φ : MvPolynomial c.Gen ℝ →+* Q)
    {r : Fin c.numNodes} (hφ : ∀ s < r, φ (MvPolynomial.X (Sum.inl s)) = 0) : ∀ s < r,
    PowerSeries.map φ (c.chernSeries s) = 1 ∧ PowerSeries.map φ (c.segreSeries s) = 1 := by
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
    intro hs
    have hroot : φ (c.nodeRoot s) = 0 := by
      rw [nodeRoot, map_sub, hφ s hs, zero_sub, neg_eq_zero]
      rcases hu : c.up s with _ | t
      · simp [nodeClass]
      · exact hφ t ((c.up_lt s t hu).trans hs)
    have hg : PowerSeries.map φ (PowerSeries.mk fun n => (-c.nodeRoot s) ^ n) = 1 := by
      ext n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_pow, map_neg, hroot, neg_zero,
        zero_pow_eq, PowerSeries.coeff_one]
    rw [chernSeries_eq, segreSeries_eq, map_mul, map_mul, hg]
    rcases hu : c.up s with _ | t
    · simp [optChernSeries, hroot]
    · have ht := ih t (c.up_lt s t hu) ((c.up_lt s t hu).trans hs)
      simp [optChernSeries, hroot, ht.1, ht.2]

/-- The reduction of the power of the class of a node. -/
theorem pow_node_mem (r : Fin c.numNodes) :
    MvPolynomial.X (Sum.inl r) ^ c.nodeRank r ∈ Submodule.span ℝ
      ((fun e => monomial e (1 : ℝ)) ''
        {e | Triangular.IsLower c.genOrder (Sum.inl r) (c.nodeRank r) e}) ⊔
      (c.relationIdeal arr).restrictScalars ℝ := by
  classical
  have hlow : c.optChernSeries (c.low r) ∈
      gradedSeries (Sum.inl '' {t | t ≤ r} : Set c.Gen) := by
    rcases hl : c.low r with _ | t
    · exact one_mem _
    · exact (series_mem_gradedSeries r t (c.low_lt r t hl).le).1
  have hR := mul_mem hlow (series_mem_gradedSeries r r le_rfl).2
  refine pow_mem_lower_sup c.genOrder (f := c.nodeRelation r) (hR _).1
    (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨r, rfl⟩))
    (supported_mono ?_ (hR _).2) ?_
  · rintro _ ⟨t, ht, rfl⟩
    rcases (show t ≤ r from ht).lt_or_eq with h | rfl
    · exact Or.inr h
    · exact Or.inl rfl
  · set φ := MvPolynomial.eval (Pi.single (Sum.inl r : c.Gen) (1 : ℝ))
    have hφ : ∀ s < r, φ (MvPolynomial.X (Sum.inl s)) = 0 := fun s hs => by
      simp [φ, Pi.single_eq_of_ne (show (Sum.inl s : c.Gen) ≠ Sum.inl r by simpa using hs.ne)]
    have hopt : ∀ o : Option (Fin c.numNodes), (∀ s, o = some s → s < r) →
        PowerSeries.map φ (c.optChernSeries o) = 1 ∧
          PowerSeries.map φ (o.elim 1 c.segreSeries) = 1 := fun o ho => by
      rcases o with _ | s
      · simp [optChernSeries]
      · exact map_series_eq_one φ hφ s (ho s rfl)
    have hroot : φ (c.nodeRoot r) = 1 := by
      rw [nodeRoot, map_sub]
      rcases hu : c.up r with _ | s
      · simp [φ, nodeClass]
      · simp [φ, nodeClass, hφ s (c.up_lt r s hu)]
    rw [nodeRelation, ← PowerSeries.coeff_map, map_mul (PowerSeries.map φ),
      (hopt _ (c.low_lt r)).1, segreSeries_eq,
      map_mul (PowerSeries.map φ), (hopt _ (c.up_lt r)).2, one_mul, one_mul, PowerSeries.coeff_map,
      PowerSeries.coeff_mk, map_pow, map_neg, hroot]
    exact pow_ne_zero _ (by norm_num)

theorem rootClass_isHomogeneous (e : c.Entry arr) : (c.rootClass arr e).IsHomogeneous 1 := by
  have h : ∀ o, (c.nodeClass o).IsHomogeneous 1 := fun o => by
    rcases o with _ | s
    · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_X _ _
  exact ((h _).sub (h _)).sub ((h _).sub (h _))

theorem rootClass_mem_supported (e : c.Entry arr) :
    c.rootClass arr e ∈ supported ℝ (Set.range Sum.inl : Set c.Gen) := by
  have h : ∀ o, c.nodeClass o ∈ supported ℝ (Set.range Sum.inl : Set c.Gen) := fun o => by
    rcases o with _ | s
    · exact zero_mem _
    · exact X_mem_supported.2 ⟨s, rfl⟩
  exact sub_mem (sub_mem (h _) (h _)) (sub_mem (h _) (h _))

/-- The reduction of the power of the class of the line layer. -/
theorem pow_layer_mem :
    MvPolynomial.X (Sum.inr (Sum.inr ())) ^ (Fintype.card (c.Entry arr) + 1) ∈ Submodule.span ℝ
      ((fun e => monomial e (1 : ℝ)) '' {e | Triangular.IsLower c.genOrder
        (Sum.inr (Sum.inr ())) (Fintype.card (c.Entry arr) + 1) e}) ⊔
      (c.relationIdeal arr).restrictScalars ℝ := by
  classical
  set S : Set c.Gen := {j | j = Sum.inr (Sum.inr ()) ∨
    c.genOrder j < c.genOrder (Sum.inr (Sum.inr ()))}
  have hS : Set.range Sum.inl ⊆ S := by
    rintro _ ⟨r, rfl⟩
    exact Or.inr r.isLt
  refine pow_mem_lower_sup c.genOrder (f := c.layerRelation arr) ?_
    (Ideal.subset_span (Set.mem_insert _ _)) ?_ ?_
  · rw [layerRelation, Nat.add_comm]
    exact (isHomogeneous_X _ _).mul (by
      simpa using IsHomogeneous.prod univ _ (fun _ : c.Entry arr => 1) fun e _ =>
        (isHomogeneous_X _ _).sub (rootClass_isHomogeneous e))
  · exact mul_mem (X_mem_supported.2 (Or.inl rfl)) (prod_mem fun e _ =>
      sub_mem (X_mem_supported.2 (Or.inl rfl)) (supported_mono hS (rootClass_mem_supported e)))
  · have h : ∀ o, MvPolynomial.eval (Pi.single (Sum.inr (Sum.inr ()) : c.Gen) (1 : ℝ))
        (c.nodeClass o) = 0 := fun o => by
      rcases o with _ | s
      · simp [nodeClass]
      · simp [nodeClass]
    simp [layerRelation, rootClass, h]

/-- The powers of the generators reduce modulo the relations. -/
theorem pow_genBound_mem [IsEmpty (Fin c.numGroups)] (i : c.Gen) :
    MvPolynomial.X i ^ c.genBound arr i ∈ Submodule.span ℝ
      ((fun e => monomial e (1 : ℝ)) ''
        {e | Triangular.IsLower c.genOrder i (c.genBound arr i) e}) ⊔
      (c.relationIdeal arr).restrictScalars ℝ := by
  rcases i with r | g | u
  · exact pow_node_mem r
  · exact isEmptyElim g
  · exact pow_layer_mem

theorem IsValidWith.relationIdeal_le (h : c.IsValidWith arr) :
    c.relationIdeal arr ≤ c.radical arr := by
  refine Ideal.span_le.2 (Set.insert_subset h.layerRelation_mem_radical ?_)
  rintro _ ⟨r, rfl⟩
  exact h.nodeRelation_mem_radical r

/-- There are as many flag points as choices of a place at every node. -/
theorem IsValid.prod_nodeRank_le_card (hc : c.IsValid) [IsEmpty (Fin c.numGroups)]
    [Nonempty c.FlagPoint] : ∏ r, c.nodeRank r ≤ Fintype.card c.FlagPoint := by
  classical
  obtain ⟨q₀⟩ := ‹Nonempty c.FlagPoint›
  set p₀ := q₀.1.2
  have hp₀ : c.IsPick p₀ := q₀.2.2.1
  have key : ∀ n, ∃ f : (∀ r, Fin (c.nodeRank r)) → Fin c.numNodes → X,
      (∀ e, c.IsPickBelow n (f e)) ∧
      ∀ e e', (∀ t : Fin c.numNodes, (t : ℕ) < n → f e t = f e' t) →
        ∀ r : Fin c.numNodes, (r : ℕ) < n → e r = e' r := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => p₀, fun _ r hr => absurd hr (Nat.not_lt_zero _),
        fun _ _ _ r hr => absurd hr (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨f, hf, hinj⟩ := ih
      by_cases hn : n < c.numNodes
      · set r : Fin c.numNodes := ⟨n, hn⟩
        let room : (Fin c.numNodes → X) → Finset X := fun q =>
          c.upSet q (c.nodeBlock r) (c.up r) \ c.lowSet q (c.low r)
        have hupd : ∀ (q : Fin c.numNodes → X) (x : X), ∀ s : Fin c.numNodes, (s : ℕ) < n →
            Function.update q r x s = q s :=
          fun q x s hs => Function.update_of_ne (fun e => by simp [e, r] at hs) _ _
        have hroom : ∀ q x, room (Function.update q r x) = room q := fun q x => by
          simp only [room]
          rw [c.upSet_congr _ fun u hu t ht => hupd q x t (lt_of_le_of_lt ht (c.up_lt r u hu)),
            c.lowSet_congr fun u hu t ht => hupd q x t (lt_of_le_of_lt ht (c.low_lt r u hu))]
        have hcard : ∀ e, #(room (f e)) = c.nodeRank r := fun e => by
          obtain ⟨q, hq, hqv⟩ := hc.exists_extension hp₀ (hf e)
          have h1 : room (f e) = room q := by
            simp only [room]
            rw [c.upSet_congr _ fun u hu t ht => (hq t (lt_of_le_of_lt ht (c.up_lt r u hu))).symm,
              c.lowSet_congr fun u hu t ht => (hq t (lt_of_le_of_lt ht (c.low_lt r u hu))).symm]
          have h2 := hc.card_kernel_sdiff_lowSet hqv r
          rw [kernel_eq, erase_sdiff_comm, card_erase_add_one (hqv r)] at h2
          rw [h1]
          exact h2
        let x : (∀ r, Fin (c.nodeRank r)) → X := fun e =>
          ((room (f e)).equivFinOfCardEq (hcard e)).symm (e r)
        refine ⟨fun e => Function.update (f e) r (x e), fun e s hs => ?_, fun e e' he s hs => ?_⟩
        · rcases (Nat.lt_succ_iff.1 hs).lt_or_eq with hsn | hsn
          · exact (hf e).congr (fun t ht => (hupd (f e) (x e) t ht).symm) s hsn
          · obtain rfl : s = r := Fin.ext hsn
            show Function.update (f e) r (x e) r ∈ room (Function.update (f e) r (x e))
            rw [Function.update_self, hroom]
            exact Finset.coe_mem _
        · have hx : x e = x e' := by
            simpa using he r (Nat.lt_succ_self n)
          have hprev : ∀ t : Fin c.numNodes, (t : ℕ) < n → f e t = f e' t := fun t ht => by
            simpa [hupd (f e) (x e) t ht, hupd (f e') (x e') t ht] using
              he t (ht.trans n.lt_succ_self)
          rcases (Nat.lt_succ_iff.1 hs).lt_or_eq with hsn | hsn
          · exact hinj e e' hprev s hsn
          · obtain rfl : s = r := Fin.ext hsn
            have hrr : room (f e) = room (f e') := by
              simp only [room]
              rw [c.upSet_congr _ fun u hu t ht => hprev t (lt_of_le_of_lt ht (c.up_lt _ u hu)),
                c.lowSet_congr fun u hu t ht => hprev t (lt_of_le_of_lt ht (c.low_lt _ u hu))]
            have hgen : ∀ {S T : Finset X} (hS : #(S) = c.nodeRank r) (hT : #(T) = c.nodeRank r)
                (i j : Fin (c.nodeRank r)), S = T →
                ((S.equivFinOfCardEq hS).symm i : X) = (T.equivFinOfCardEq hT).symm j → i = j := by
              rintro S T hS hT i j rfl hij
              exact (S.equivFinOfCardEq hS).symm.injective (Subtype.ext hij)
            exact hgen (hcard e) (hcard e') _ _ hrr hx
      · exact ⟨f, fun e s hs => hf e s (by omega), fun e e' h s hs =>
          hinj e e' (fun t ht => h t (by omega)) s (by omega)⟩
  obtain ⟨f, hf, hinj⟩ := key c.numNodes
  let P : (∀ r, Fin (c.nodeRank r)) → c.FlagPoint := fun e =>
    ⟨(fun g => isEmptyElim g, f e), fun g => isEmptyElim g, fun r => hf e r r.isLt,
      fun g => isEmptyElim g, fun g => isEmptyElim g⟩
  have hP : Function.Injective P := fun e e' he =>
    funext fun r => hinj e e' (fun t _ => congrFun (congrArg (fun p => p.1.2) he) t) r r.isLt
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective P hP

/-- **The presentation.** The relations of the nodes and of the line layer generate the radical
of a valid configuration without groups that has a fixed point. -/
theorem IsValidWith.radical_eq_relationIdeal (h : c.IsValidWith arr) [IsEmpty (Fin c.numGroups)]
    [Nonempty c.FlagPoint] : c.radical arr = c.relationIdeal arr := by
  classical
  refine le_antisymm (fun f hf => ?_) h.relationIdeal_le
  obtain ⟨hfin, hle⟩ := Triangular.finite_and_finrank_quotient_le c.genOrder (c.genBound arr)
    (I := c.relationIdeal arr) pow_genBound_mem
  set g : MvPolynomial c.Gen ℝ ⧸ (c.relationIdeal arr).restrictScalars ℝ →ₗ[ℝ]
      c.CohomologyRing arr :=
    Submodule.liftQ _ (Ideal.Quotient.mkₐ ℝ (c.radical arr)).toLinearMap fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.2 (h.relationIdeal_le hx)
  have hsurj : Function.Surjective g := fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have := h.finite_and_finrank_cohomologyRing.1
  have hcard : ∏ i, c.genBound arr i ≤ Fintype.card (c.Point arr) := by
    simp only [Fintype.prod_sum_type, genBound, Sum.elim_inl, Sum.elim_inr, Fintype.card_prod,
      Fintype.card_option, prod_const_one, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_unit, pow_one]
    exact Nat.mul_le_mul_right _ h.valid.prod_nodeRank_le_card
  have heq : Module.finrank ℝ (MvPolynomial c.Gen ℝ ⧸ (c.relationIdeal arr).restrictScalars ℝ) =
      Module.finrank ℝ (c.CohomologyRing arr) :=
    le_antisymm (h.finrank_cohomologyRing ▸ hle.trans hcard)
      (g.finrank_le_finrank_of_surjective hsurj)
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).2 hsurj
  refine (Submodule.Quotient.mk_eq_zero ((c.relationIdeal arr).restrictScalars ℝ)).1 (hinj ?_)
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.2 hf

end HodgeRiemann.Configuration
