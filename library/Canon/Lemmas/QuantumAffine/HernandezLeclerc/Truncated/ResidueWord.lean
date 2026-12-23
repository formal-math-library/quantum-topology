/-
The value of a word of raising currents as one residue over the jets.
-/
import Canon.Lemmas.Cluster.ResidueRank.ExchangeSum
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.ResidueStep
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.VariableList
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# Words at the points

Iterating the removal of variables, in an order with the targets first, gives the pairing value as
the residue of the weights of all removals times the sum over the orders of removal of the
exchange factors. For a word ordered in blocks that sum is a product over the nodes.

## Main definitions

* `QuantumAffine.ResidueData.orderSum`: the sum over the orders of removal.
* `QuantumAffine.ResidueData.IsAdmissible`: words with the targets first.

## Main results

* `QuantumAffine.ResidueData.pairingValue_eq_jetResidue`: the value of a word.
* `QuantumAffine.ResidueData.pairingValue_variableList`: the value of a word in blocks.
-/

noncomputable section

open Cluster.ResidueRank MvPolynomial

namespace QuantumAffine

section Support

variable {K I σ : Type*} [Field K] [DecidableEq σ]

/-- Removing a variable leaves a polynomial in the others. -/
theorem removeVariable_mem_supported (node : σ → I) (t : I → I → K) (ψ : I → PowerSeries K)
    (ψ' : I → K) (j : I) {after : List σ} {a : σ} {s : Set σ} (hafter : ∀ b ∈ after, b ∈ s)
    (P : Polynomial K) {G : MvPolynomial σ K} (hG : G ∈ supported K (insert a s)) :
    removeVariable node t ψ ψ' j after a P G ∈ supported K s := by
  classical
  set ρ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
    aeval fun v => if v ∈ s then X v else 0
  have hρ : ∀ z, ρ z ∈ supported K s := fun z => by
    induction z using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul, aeval_X]
      refine mul_mem hp ?_
      split_ifs with hv
      · exact Algebra.subset_adjoin ⟨v, hv, rfl⟩
      · exact zero_mem _
  suffices h : ρ (removeVariable node t ψ ψ' j after a P G) =
      removeVariable node t ψ ψ' j after a P G from h ▸ hρ _
  have hsplit : (splitVariable a G).map (ρ : MvPolynomial σ K →+* MvPolynomial σ K) =
      splitVariable a G := by
    refine (AlgHom.eqOn_adjoin_iff (φ := (Polynomial.mapAlgHom ρ).comp (splitVariable a))
      (ψ := splitVariable a)).2 ?_ hG
    rintro _ ⟨v, hv, rfl⟩
    rcases eq_or_ne v a with rfl | hva
    · simp [splitVariable]
    · simp [splitVariable, ρ, hva, (Set.mem_insert_iff.1 hv).resolve_left hva]
  refine (map_modeFunctional (ρ : MvPolynomial σ K →+* MvPolynomial σ K) _ _ _).trans ?_
  have hC : (ρ : MvPolynomial σ K →+* MvPolynomial σ K).comp MvPolynomial.C = MvPolynomial.C :=
    RingHom.ext fun c => ρ.commutes c
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, Polynomial.map_mul,
    hsplit, Polynomial.map_map, hC]
  have h1 : PowerSeries.map (ρ : MvPolynomial σ K →+* MvPolynomial σ K)
      (wordSeries node t ψ j after) = wordSeries node t ψ j after := by
    rw [wordSeries, map_mul, map_list_prod, List.map_map]
    congr 1
    · refine PowerSeries.ext fun n => ?_
      simp only [PowerSeries.coeff_map]
      exact ρ.commutes _
    · congr 1
      refine List.map_congr_left fun b hb => ?_
      simp [map_currentFactor, ρ, hafter b hb]
  have h2 : (ρ : MvPolynomial σ K →+* MvPolynomial σ K) (wordZeroMode node t ψ' j after) =
      wordZeroMode node t ψ' j after := ρ.commutes _
  rw [h1, h2]
  rfl

end Support

namespace ResidueData

variable {K ι : Type*} [Field K] (S : ResidueData K ι) [Fintype ι] [DecidableEq ι] {β : ι → ℕ}

/-- The sum over the variable of the node `j` removed first of its polynomial, its exchange
factors and `f` of the others. -/
def orderStep (j : ι) (p : Polynomial K) (f : List (Var β) → Jet K (S.exponent β)) :
    List (Var β) → List (Var β) → Jet K (S.exponent β)
  | _, [] => 0
  | before, a :: after =>
    (if a.1 = j then Polynomial.aeval (S.localVar β a) p *
        (after.map fun b => if b.1 = a.1 then S.exchange β a b else 1).prod * f (before ++ after)
      else 0) + orderStep j p f (before ++ [a]) after

/-- The sum over the orders of removal. -/
def orderSum : List (ι × Polynomial K) → List (Var β) → Jet K (S.exponent β)
  | [], _ => 1
  | y :: ys, l => S.orderStep y.1 y.2 (orderSum ys) [] l

omit [Fintype ι] in
/-- Dropping a variable fixes the exchange factors of the others. -/
theorem dropVar_exchange {a u v : Var β} (hu : u ≠ a) (hv : v ≠ a) (h : v.1 = u.1) :
    dropVar (S.exponent β) a (S.exchange β u v) = S.exchange β u v := by
  obtain ⟨w, hw⟩ := S.isUnit_localVar_sub β h
  have hρ : dropVar (S.exponent β) a (w : Jet K (S.exponent β)) = w := by
    rw [hw, map_sub, map_mul, AlgHom.commutes, S.dropVar_localVar β hu, S.dropVar_localVar β hv]
  rw [exchange, exchangeTop, map_mul, map_sub, map_mul, AlgHom.commutes,
    S.dropVar_localVar β hu, S.dropVar_localVar β hv, ← hw, Ring.inverse_unit]
  congr 1
  rw [← w.isUnit.mul_right_inj, Units.mul_inv]
  conv_lhs => rw [← hρ, ← map_mul, Units.mul_inv, map_one]

omit [Fintype ι] in
/-- Dropping a variable outside of the list fixes the sum over the orders. -/
theorem dropVar_orderSum {a : Var β} : ∀ (ys : List (ι × Polynomial K)) (l : List (Var β)),
    a ∉ l → dropVar (S.exponent β) a (S.orderSum ys l) = S.orderSum ys l
  | [], _, _ => map_one _
  | y :: ys, l, hl => by
    suffices h : ∀ after before, a ∉ before ++ after →
        dropVar (S.exponent β) a (S.orderStep y.1 y.2 (S.orderSum ys) before after) =
          S.orderStep y.1 y.2 (S.orderSum ys) before after from h l [] hl
    intro after
    induction after with
    | nil => exact fun _ _ => map_zero _
    | cons b after ih =>
      intro before h
      simp only [List.mem_append, List.mem_cons, not_or] at h
      rw [orderStep, map_add, ih (before ++ [b]) (by simp [h.1, h.2.1, h.2.2])]
      congr 1
      split_ifs
      · rw [map_mul, map_mul, dropVar_orderSum ys _ (by simp [h.1, h.2.2]),
          ← Polynomial.aeval_algHom_apply, S.dropVar_localVar β (Ne.symm h.2.1), map_list_prod,
          List.map_map]
        congr 3
        refine List.map_congr_left fun c hc => ?_
        have hca : c ≠ a := fun e => h.2.2 (e ▸ hc)
        simp only [Function.comp_apply]
        split_ifs with hcb
        · exact S.dropVar_exchange (Ne.symm h.2.1) hca hcb
        · exact map_one _
      · exact map_zero _

/-- Dropping a variable that is not an incoming source fixes the weight of another. -/
theorem dropVar_poleWeight {a v : Var β} (hv : v ≠ a) (ha : a ∉ S.incoming β v.1) :
    dropVar (S.exponent β) a (S.poleWeight β v) = S.poleWeight β v := by
  have hi : ∀ u ∈ S.incoming β v.1, u ≠ a := fun u hu e => ha (e ▸ hu)
  obtain ⟨w, hw⟩ := (S.isUnit_localVar β v).mul
    (S.isUnit_aeval_localVar β (v := v) (S.den_eval v.1))
  have hρ : dropVar (S.exponent β) a (w : Jet K (S.exponent β)) = w := by
    rw [hw, map_mul, ← Polynomial.aeval_algHom_apply, S.dropVar_localVar β hv]
  have hinv : dropVar (S.exponent β) a (↑w⁻¹ : Jet K (S.exponent β)) = ↑w⁻¹ := by
    rw [← w.isUnit.mul_right_inj, Units.mul_inv]
    conv_lhs => rw [← hρ, ← map_mul, Units.mul_inv, map_one]
  have hA : ∀ u ∈ S.incoming β v.1, dropVar (S.exponent β) a
      (algebraMap K _ (S.degree v.1 u.1) * S.localVar β v - S.localVar β u) =
        algebraMap K _ (S.degree v.1 u.1) * S.localVar β v - S.localVar β u := fun u hu => by
    rw [map_sub, map_mul, AlgHom.commutes, S.dropVar_localVar β hv,
      S.dropVar_localVar β (hi u hu)]
  have hB : ∀ u ∈ S.incoming β v.1, dropVar (S.exponent β) a
      (∑ n ∈ Finset.range (S.poleOrder u.1),
        jetVar (K := K) _ u ^ n * jetVar _ v ^ (S.poleOrder u.1 - 1 - n)) =
      ∑ n ∈ Finset.range (S.poleOrder u.1),
        jetVar (K := K) _ u ^ n * jetVar _ v ^ (S.poleOrder u.1 - 1 - n) := fun u hu => by
    simp [dropVar_jetVar, hi u hu, hv]
  rw [poleWeight, removalUnit, edgeSums, ← hw, Ring.inverse_unit, map_mul, map_mul, map_mul,
    map_mul, map_mul, map_pow, dropVar_jetVar, if_neg hv, AlgHom.commutes,
    ← Polynomial.aeval_algHom_apply, S.dropVar_localVar β hv, hinv, map_prod, map_prod,
    Finset.prod_congr rfl hA, Finset.prod_congr rfl hB]

/-- A word with the targets first, with all sources as long as a target is left. -/
structure IsAdmissible (ys : List (ι × Polynomial K)) (l : List (Var β)) : Prop where
  nodup : l.Nodup
  perm : (ys.map Prod.fst).Perm (l.map Sigma.fst)
  word : ys.Pairwise fun x y => y.1 ∈ S.targets → x.1 ∈ S.targets
  order : l.Pairwise fun u v => v.1 ∈ S.targets → u.1 ∈ S.targets
  sources : (∃ v ∈ l, v.1 ∈ S.targets) → ∀ v : Var β, v.1 ∉ S.targets → v ∈ l

omit [Fintype ι] [DecidableEq ι] in
/-- After a removal the word stays admissible. -/
theorem IsAdmissible.tail {j : ι} {p : Polynomial K} {ys : List (ι × Polynomial K)}
    {before after : List (Var β)} {a : Var β}
    (h : S.IsAdmissible ((j, p) :: ys) (before ++ a :: after)) (ha : a.1 = j) :
    S.IsAdmissible ys (before ++ after) := by
  have hperm : (ys.map Prod.fst).Perm ((before ++ after).map Sigma.fst) := by
    have h1 := h.perm.trans (List.perm_middle.map _)
    simpa only [List.map_cons, ha, List.perm_cons] using h1
  have hsub : List.Sublist (before ++ after) (before ++ a :: after) :=
    (List.Sublist.refl _).append (List.sublist_cons_self _ _)
  refine ⟨h.nodup.sublist hsub, hperm, h.word.of_cons, h.order.sublist hsub, ?_⟩
  rintro ⟨v, hv, hvT⟩ u hu
  have haT : a.1 ∈ S.targets := by
    obtain ⟨y, hy, hyv⟩ := List.mem_map.1 (hperm.symm.subset (List.mem_map_of_mem hv))
    exact ha ▸ (List.pairwise_cons.1 h.word).1 y hy (hyv ▸ hvT)
  have hmem := h.sources ⟨v, hsub.subset hv, hvT⟩ u hu
  simp only [List.mem_append, List.mem_cons] at hmem ⊢
  rcases hmem with h1 | rfl | h1
  · exact Or.inl h1
  · exact absurd haT hu
  · exact Or.inr h1

/-- The weight of the removed variables and of the remaining ones. -/
def wordWeight (l : List (Var β)) : Jet K (S.exponent β) :=
  (∏ v ∈ l.toFinsetᶜ, jetVar _ v ^ (S.exponent β v - 1)) * ∏ v ∈ l.toFinset, S.poleWeight β v

/-- The scalar of the remaining variables. -/
def wordScalar (l : List (Var β)) : K :=
  ∏ v ∈ l.toFinset, S.scalar v.1 * S.removalScalar β v.1

variable {eP : ι → Polynomial K}
  (hP : ∀ k, S.den k * (Polynomial.X - Polynomial.C (S.ratio * S.point k)) ^ S.bound β ∣ eP k)
  (hP1 : ∀ k, (Polynomial.X - Polynomial.C (S.point k)) ^ S.bound β ∣ eP k - 1)
include hP hP1

/-- The first letter of a word, the value of the rest being given. -/
theorem removeSum_eq_jetResidue (j : ι) (p : Polynomial K) (ys : List (ι × Polynomial K))
    (ih : ∀ l, S.IsAdmissible ys l → ∀ G ∈ supported K (↑l.toFinset : Set (Var β)),
      pairingValue Sigma.fst S.degree S.series S.zeroMode S.scalar
          (ys.map fun y => (y.1, eP y.1 * y.2)) l G =
        S.wordScalar l *
          jetResidue (S.exponent_pos β) (S.wordWeight l * S.orderSum ys l * S.localize β G)) :
    ∀ before after : List (Var β), S.IsAdmissible ((j, p) :: ys) (before ++ after) →
      ∀ G ∈ supported K (↑(before ++ after).toFinset : Set (Var β)),
      removeSum Sigma.fst S.degree S.series S.zeroMode j (eP j * p) (S.scalar j)
          (pairingValue Sigma.fst S.degree S.series S.zeroMode S.scalar
            (ys.map fun y => (y.1, eP y.1 * y.2))) before after G =
        S.wordScalar (before ++ after) * jetResidue (S.exponent_pos β)
          (S.wordWeight (before ++ after) *
            S.orderStep j p (S.orderSum ys) before after * S.localize β G) := by
  intro before after
  induction after generalizing before with
  | nil => intro _ G _; simp [removeSum, orderStep]
  | cons a after hrest =>
    intro h G hG
    have h' : before ++ a :: after = (before ++ [a]) ++ after := by simp
    have hr := hrest (before ++ [a]) (h' ▸ h) G (h' ▸ hG)
    rw [← h'] at hr
    rw [removeSum, orderStep, LinearMap.add_apply, hr, mul_add, add_mul, map_add, mul_add]
    congr 1
    split_ifs with ha
    swap
    · simp
    have hnd := List.nodup_middle.1 h.nodup
    rw [List.nodup_cons] at hnd
    have hadm := IsAdmissible.tail S h ha
    have hafter : ∀ b ∈ after, a.1 ∈ S.targets ∨ b.1 ∉ S.targets := fun b hb => by
      have h1 := (List.pairwise_cons.1 (List.pairwise_append.1 h.order).2.1).1 b hb
      tauto
    have hsrc : ∀ v ∈ S.incoming β a.1, v ∈ after := fun v hv => by
      have hE := (Finset.mem_filter.1 hv).2
      have hmem := h.sources ⟨a, by simp, S.edge_target _ hE⟩ v (S.edge_source _ hE)
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with h1 | h1 | h1
      · exact absurd ((List.pairwise_append.1 h.order).2.2 v h1 a List.mem_cons_self
          (S.edge_target _ hE)) (S.edge_source _ hE)
      · exact absurd h1 (S.ne_of_mem_incoming β hv)
      · exact h1
    have hset : (before ++ a :: after).toFinset = insert a (before ++ after).toFinset := by
      ext v
      simp only [List.mem_toFinset, Finset.mem_insert, List.mem_append, List.mem_cons]
      tauto
    have hnot : a ∉ (before ++ after).toFinset := by simpa using hnd.1
    set M₀ := (∏ v ∈ (before ++ a :: after).toFinsetᶜ, jetVar _ v ^ (S.exponent β v - 1)) *
      (∏ v ∈ (before ++ after).toFinset, S.poleWeight β v) * S.orderSum ys (before ++ after)
    have hM₀ : dropVar (S.exponent β) a M₀ = M₀ := by
      rw [map_mul, map_mul, map_prod, map_prod, S.dropVar_orderSum ys _ hnd.1]
      congr 2
      · refine Finset.prod_congr rfl fun v hv => ?_
        have hva : v ≠ a := fun e => by simp [e] at hv
        rw [map_pow, dropVar_jetVar, if_neg hva]
      · refine Finset.prod_congr rfl fun v hv => ?_
        refine S.dropVar_poleWeight (fun e => hnot (e ▸ hv)) fun hin => ?_
        have hE := (Finset.mem_filter.1 hin).2
        obtain ⟨y, hy, hyv⟩ := List.mem_map.1
          (hadm.perm.symm.subset (List.mem_map_of_mem (List.mem_toFinset.1 hv)))
        exact S.edge_source _ hE
          (ha ▸ (List.pairwise_cons.1 h.word).1 y hy (hyv ▸ S.edge_target _ hE))
    have hweight : S.wordWeight (before ++ after) * S.orderSum ys (before ++ after) =
        M₀ * jetVar _ a ^ (S.exponent β a - 1) := by
      have hcompl : (before ++ after).toFinsetᶜ =
          insert a (before ++ a :: after).toFinsetᶜ := by
        rw [hset, Finset.compl_insert, Finset.insert_erase (Finset.mem_compl.2 hnot)]
      rw [wordWeight, hcompl, Finset.prod_insert (by simp)]
      ring
    have hG' : removeVariable Sigma.fst S.degree S.series S.zeroMode j after a (eP j * p) G ∈
        supported K (↑(before ++ after).toFinset : Set (Var β)) :=
      removeVariable_mem_supported _ _ _ _ _ (fun b hb => by simp [hb]) _
        (by rwa [← Finset.coe_insert, ← hset])
    rw [LinearMap.smul_apply, LinearMap.comp_apply, ih _ hadm _ hG', smul_eq_mul, hweight]
    subst ha
    rw [S.jetResidue_localize_removeVariable (List.pairwise_append.1 (List.nodup_iff_pairwise_ne.1
      h.nodup)).2.1.of_cons (fun hin => hnd.1 (List.mem_append_right _ hin)) hsrc hafter (hP _)
      (hP1 _) p G hM₀]
    rw [wordWeight, wordScalar, wordScalar, hset, Finset.prod_insert hnot, Finset.prod_insert hnot,
      ← hset]
    have hcomb : ∀ (s' u P' : K) (z z' : Jet K (S.exponent β)), z = z' →
        s' * (P' * (u * jetResidue (S.exponent_pos β) z)) =
          s' * u * P' * jetResidue (S.exponent_pos β) z' := fun s' u P' z z' e => by
      rw [e]; ring
    refine hcomb _ _ _ _ _ ?_
    simp only [M₀]
    ring

/-- **The value of a word** as one residue. -/
theorem pairingValue_eq_jetResidue : ∀ (ys : List (ι × Polynomial K)) (l : List (Var β)),
    S.IsAdmissible ys l → ∀ G ∈ supported K (↑l.toFinset : Set (Var β)),
    pairingValue Sigma.fst S.degree S.series S.zeroMode S.scalar
        (ys.map fun y => (y.1, eP y.1 * y.2)) l G =
      S.wordScalar l *
        jetResidue (S.exponent_pos β) (S.wordWeight l * S.orderSum ys l * S.localize β G)
  | [], l, h, G, hG => by
    obtain rfl : l = [] := by simpa using h.perm.symm.eq_nil
    rw [List.toFinset_nil, Finset.coe_empty, supported_empty, Algebra.mem_bot] at hG
    obtain ⟨g, rfl⟩ := hG
    have h1 : jetResidue (S.exponent_pos β)
        (∏ v : Var β, jetVar (K := K) (S.exponent β) v ^ (S.exponent β v - 1)) = 1 := by
      rw [show (∏ v : Var β, jetVar (K := K) (S.exponent β) v ^ (S.exponent β v - 1)) =
          jetMk _ (monomial (topExponent (S.exponent β)) 1) by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_prod]
        simp [jetVar, topExponent],
        jetResidue_apply, coeff_monomial, if_pos rfl]
    simp only [List.map_nil, pairingValue, AlgHom.toLinearMap_apply, AlgHom.commutes, orderSum,
      mul_one, wordScalar, wordWeight, List.toFinset_nil, Finset.compl_empty, Finset.prod_empty,
      one_mul]
    rw [mul_comm, ← Algebra.smul_def, map_smul, h1, smul_eq_mul, mul_one]
    rfl
  | (j, p) :: ys, l, h, G, hG => by
    have := removeSum_eq_jetResidue (S := S) hP hP1 j p ys
      (pairingValue_eq_jetResidue ys) [] l h G hG
    rw [List.nil_append] at this
    exact this

omit [Fintype ι] hP hP1 in
/-- The first step on a block of variables of one node. -/
theorem orderStep_block {k : ι} (p : Polynomial K) (F : List (Var β) → Jet K (S.exponent β))
    {rest : List (Var β)} (hrest : ∀ v ∈ rest, v.1 ≠ k) :
    ∀ (n : ℕ) (f : Fin (n + 1) → Var β), (∀ i, (f i).1 = k) → ∀ before,
      S.orderStep k p F before (List.ofFn f ++ rest) =
        ∑ a, Polynomial.aeval (S.localVar β (f a)) p *
          (∏ b ∈ Finset.Ioi a, S.exchange β (f a) (f b)) *
            F (before ++ (List.ofFn (fun i => f (a.succAbove i)) ++ rest)) := by
  have hzero : ∀ before, S.orderStep k p F before rest = 0 := by
    induction rest with
    | nil => exact fun _ => rfl
    | cons b rest ih =>
      intro before
      rw [List.forall_mem_cons] at hrest
      rw [orderStep, if_neg hrest.1, ih hrest.2, add_zero]
  have hprod : ∀ (m : ℕ) (f : Fin m → Var β) (a : Var β), a.1 = k → (∀ i, (f i).1 = k) →
      ((List.ofFn f ++ rest).map fun b => if b.1 = a.1 then S.exchange β a b else 1).prod =
        ∏ i, S.exchange β a (f i) := fun m f a ha hf => by
    rw [List.map_append, List.prod_append, List.prod_eq_one (l := rest.map _) (fun x hx => ?_),
      mul_one, List.map_ofFn, List.prod_ofFn]
    · exact Finset.prod_congr rfl fun i _ => if_pos ((hf i).trans ha.symm)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      exact if_neg (ha ▸ hrest b hb)
  intro n
  induction n with
  | zero =>
    intro f hf before
    rw [List.ofFn_succ, List.cons_append, orderStep, if_pos (hf 0), hprod 0 _ _ (hf 0)
      (fun i => hf i.succ), Fin.sum_univ_one]
    simp [hzero]
  | succ n ih =>
    intro f hf before
    rw [List.ofFn_succ, List.cons_append, orderStep, if_pos (hf 0),
      hprod (n + 1) _ _ (hf 0) (fun i => hf i.succ), ih _ (fun i => hf i.succ),
      Fin.sum_univ_succ (n := n + 1), Fin.prod_Ioi_zero]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.prod_Ioi_succ, List.ofFn_succ (f := fun i => f (a.succ.succAbove i))]
    simp [Fin.succ_succAbove_succ]

/-- The sum over the orders of removal within a node. -/
def blockOrderSum {n : ℕ} (f : Fin n → Var β) (Q : Fin n → Polynomial K) :
    Jet K (S.exponent β) :=
  ∑ σ : Equiv.Perm (Fin n), (∏ i, Polynomial.aeval (S.localVar β (f (σ i))) (Q i)) *
    exchangeFactor (fun i j => S.exchange β (f i) (f j)) σ

omit [Fintype ι] hP hP1 in
/-- A block of letters on a block of variables. -/
theorem orderSum_block {k : ι} {rest : List (Var β)} (hrest : ∀ v ∈ rest, v.1 ≠ k)
    (ys : List (ι × Polynomial K)) : ∀ (n : ℕ) (f : Fin n → Var β) (Q : Fin n → Polynomial K),
      (∀ i, (f i).1 = k) →
      S.orderSum ((List.ofFn fun i => (k, Q i)) ++ ys) (List.ofFn f ++ rest) =
        S.blockOrderSum f Q * S.orderSum ys rest := by
  intro n
  induction n with
  | zero =>
    intro f Q _
    simp [blockOrderSum, exchangeFactor]
  | succ n ih =>
    intro f Q hf
    rw [List.ofFn_succ, List.cons_append, orderSum, orderStep_block S _ _ hrest n f hf]
    simp only [List.nil_append, ih _ _ fun i => hf _]
    rw [blockOrderSum, sum_exchangeFactor_succ (fun i j => S.exchange β (f i) (f j))
      (fun σ z => (∏ i, Polynomial.aeval (S.localVar β (f (σ i))) (Q i)) * z), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [blockOrderSum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Fin.prod_univ_succ, removeFirst_zero]
    simp only [removeFirst_succ]
    ring

omit [Fintype ι] hP hP1 in
/-- The sum over the orders of a word in blocks. -/
theorem orderSum_sigma (P : Var β → Polynomial K) : ∀ {ks : List ι}, ks.Nodup →
    S.orderSum ((ks.sigma fun k => List.finRange (β k)).map fun v => (v.1, P v))
        (ks.sigma fun k => List.finRange (β k)) =
      (ks.map fun k =>
        S.blockOrderSum (fun i : Fin (β k) => (⟨k, i⟩ : Var β)) fun i => P ⟨k, i⟩).prod
  | [], _ => rfl
  | k :: ks, h => by
    rw [List.nodup_cons] at h
    rw [List.sigma_cons, List.map_append, List.map_map, ← List.ofFn_eq_map, ← List.ofFn_eq_map,
      List.map_cons, List.prod_cons, ← orderSum_sigma P h.2]
    refine S.orderSum_block (fun v hv e => h.1 ?_) _ _ _ _ fun _ => rfl
    have h1 := (List.mem_sigma.1 hv).1
    rwa [e] at h1

/-- **The value of a word in blocks.** -/
theorem pairingValue_variableList (P : Var β → Polynomial K) (G : MvPolynomial (Var β) K) :
    pairingValue Sigma.fst S.degree S.series S.zeroMode S.scalar
        ((variableList β S.targets).map fun v => (v.1, eP v.1 * P v))
        (variableList β S.targets) G =
      (∏ v : Var β, S.scalar v.1 * S.removalScalar β v.1) *
        jetResidue (S.exponent_pos β) ((∏ v : Var β, S.poleWeight β v) *
          (∏ k, S.blockOrderSum (fun i : Fin (β k) => (⟨k, i⟩ : Var β)) fun i => P ⟨k, i⟩) *
            S.localize β G) := by
  set ks := S.targets.toList ++ S.targetsᶜ.toList
  have hks : ks.Nodup := List.nodup_append.2 ⟨S.targets.nodup_toList, S.targetsᶜ.nodup_toList,
    fun a ha b hb he => Finset.mem_compl.1 (Finset.mem_toList.1 hb)
      (he ▸ Finset.mem_toList.1 ha)⟩
  have hall : ks.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun k => by
    simp [ks]
  have htop : (variableList β S.targets).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun v => List.mem_toFinset.2 (mem_variableList β S.targets v)
  have hpw := List.pairwise_map.1 (pairwise_variableList β S.targets)
  have h := S.pairingValue_eq_jetResidue hP hP1
    ((variableList β S.targets).map fun v => (v.1, P v)) (variableList β S.targets)
    ⟨nodup_variableList β S.targets, by rw [List.map_map]; exact List.Perm.refl _,
      hpw.map _ fun _ _ h => h, hpw, fun _ v _ => mem_variableList β S.targets v⟩ G
    (by rw [htop, Finset.coe_univ, supported_univ]; exact Algebra.mem_top)
  rw [List.map_map] at h
  refine h.trans ?_
  rw [wordScalar, wordWeight, htop, Finset.compl_univ, Finset.prod_empty, one_mul, variableList,
    orderSum_sigma S P hks, ← List.prod_toFinset _ hks, hall]

end ResidueData

end QuantumAffine

end
