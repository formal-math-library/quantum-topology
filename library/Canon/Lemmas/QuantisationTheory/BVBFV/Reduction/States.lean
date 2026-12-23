/-
Pushforwards of states along reductions are states of bounded order.
-/
import Canon.Lemmas.FieldTheory.BVBFV.StateRing
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Closed
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Equivalence
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleStateSpace
import Canon.FieldTheoryResults.BVBFV.Conjugation

/-!
# Pushforwards as states

With the vertex variable set to one a fibre integral of the Feynman series is, on lists of
bounded weight and at each power of `ħ`, one finite combination of residual derivatives of total
degree zero followed by a substitution.  These keep the space of states, so pushforwards of
states are states, of bounded order.

## Main results

* `QuantisationTheory.BVBFV.comap_prefix_mem_stateSpace`: the atoms keep the space of states.
* `QuantisationTheory.BVBFV.mem_boundedOrderStates_pushforwardState`: the membership.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The value at one of a list sum. -/
theorem coeff_finsum_list_sum {α : Type*} (xs : List α) {s : α → StateRing}
    {x : α → LaurentSeries ℂ}
    (h : ∀ a ∈ xs, ∀ e, {K : ℕ | (PowerSeries.coeff K (s a)).coeff e ≠ 0}.Finite ∧
      (x a).coeff e = ∑ᶠ K : ℕ, (PowerSeries.coeff K (s a)).coeff e) (e : ℤ) :
    {K : ℕ | (PowerSeries.coeff K (xs.map s).sum).coeff e ≠ 0}.Finite ∧
      (xs.map x).sum.coeff e = ∑ᶠ K : ℕ, (PowerSeries.coeff K (xs.map s).sum).coeff e := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨h1, h2⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨g1, g2⟩ := h a List.mem_cons_self e
    simp only [List.map_cons, List.sum_cons, map_add, HahnSeries.coeff_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, g2, h2]
    refine ⟨(g1.union h1).subset fun K hK => ?_, (finsum_add_distrib g1 h1).symm⟩
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    exact hK (by rw [hc.1, hc.2, add_zero])

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type}

/-- The derivation of the fields is that of the field of their differential. -/
theorem fieldDerivation_eq_derivation_boundaryMap (W : ResidualSpace P) {R : Type} [CommRing R]
    (F : List (W.gaugeData.variables ι).Point → R) :
    fieldDerivation F =
      derivation (boundaryMap (ι := ι) W.gaugeData P.isClopen_aPart) F := by
  suffices h : ∀ pre l, fieldDerivationAux F pre l =
      derivationAux (boundaryMap (ι := ι) W.gaugeData P.isClopen_aPart) F pre l from
    funext fun l => h [] l
  intro pre l
  induction l generalizing pre with
  | nil => rfl
  | cons x l ih =>
    have hd : (boundaryMap (ι := ι) W.gaugeData P.isClopen_aPart).apply x = fieldDifferential x := by
      rcases x with ⟨_ | ⟨inA, I, q⟩, v⟩ <;> rfl
    refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg (fun ys => _ * (List.map _ ys).sum) hd.symm)
      (ih _))
    rfl

variable [Fintype ι] {W W' : ResidualSpace P}
  (M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ)

/-- The derivation of the fields commutes with substitutions of residual coordinates. -/
theorem fieldDerivation_comap_substitutionMap {R : Type} [CommRing R]
    (F : List (W.gaugeData.variables ι).Point → R) :
    fieldDerivation (comap (substitutionMap M) F) =
      comap (substitutionMap M) (fieldDerivation F) := by
  rw [fieldDerivation_eq_derivation_boundaryMap, fieldDerivation_eq_derivation_boundaryMap]
  refine (comap_derivation (substitutionMap M) _ _ ?_ F).symm
  rintro ⟨x | ⟨inA, I, q⟩, v⟩
  · exact List.flatMap_eq_nil_iff.2 fun y hy => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc
      rfl
  · rfl

omit [Fintype ι] in
/-- The derivation of the fields commutes with derivatives along residual coordinates by the sign
of their degree. -/
theorem fieldDerivation_prefix {R : Type} [CommRing R] (r₀ : List ((Bool × ι × W.Res) × ℝ))
    (F : List (W.gaugeData.variables ι).Point → R) (l : List (W.gaugeData.variables ι).Point) :
    fieldDerivation (fun k => F (r₀.map residualVariable ++ k)) l =
      koszulSign R (-1) ((W.gaugeData.variables ι).listDegree (r₀.map residualVariable)) *
        fieldDerivation F (r₀.map residualVariable ++ l) := by
  have hpre : ∀ (r : List ((Bool × ι × W.Res) × ℝ)) pre k,
      fieldDerivationAux F pre (r.map residualVariable ++ k) =
        fieldDerivationAux F (pre ++ r.map residualVariable) k := by
    intro r
    induction r with
    | nil => simp
    | cons y r ih =>
      intro pre k
      rw [List.map_cons, List.cons_append, fieldDerivationAux, ih, List.append_assoc]
      simp [residualVariable, fieldDifferential]
  have haux : ∀ pre k,
      fieldDerivationAux (fun k => F (r₀.map residualVariable ++ k)) pre k =
        koszulSign R (-1) ((W.gaugeData.variables ι).listDegree (r₀.map residualVariable)) *
          fieldDerivationAux F (r₀.map residualVariable ++ pre) k := by
    intro pre k
    induction k generalizing pre with
    | nil => exact (mul_zero _).symm
    | cons x k ih =>
      have hd : (W.gaugeData.variables ι).listDegree (r₀.map residualVariable ++ pre) =
          (W.gaugeData.variables ι).listDegree (r₀.map residualVariable) +
            (W.gaugeData.variables ι).listDegree pre := by
        simp only [GradedSpace.listDegree, List.map_append, List.sum_append]
      rw [fieldDerivationAux, fieldDerivationAux, ih, hd, koszulSign_add_right, mul_add,
        List.append_assoc]
      simp only [List.append_assoc]
      rw [← mul_assoc (koszulSign R (-1) _), ← mul_assoc, koszulSign_mul_self, one_mul]
  refine (haux [] l).trans (congrArg (_ * ·) ?_)
  rw [List.append_nil]
  exact (hpre r₀ [] l).symm

/-- Substitutions leave composite fields alone. -/
theorem comap_variableList {R : Type} [CommRing R] (F : List (W.gaugeData.variables ι).Point → R)
    {k : ℕ} (r : List ((Bool × ι × W'.Res) × ℝ)) (c : Fin k → FieldKind ι)
    (β : ∀ a, KindForms n P.N P.aPart (c a)) :
    comap (substitutionMap M) F
        (variableList r c β : List (W'.gaugeData.variables ι).Point) =
      (((substitutionMap M).choices (r.map residualVariable :
          List (W'.gaugeData.variables ι).Point)).map fun k' =>
        F (k' ++ List.ofFn fun a => ⟨Sum.inr (c a), β a⟩)).sum := by
  let i : Fin k → (W'.gaugeData.variables ι).Point := fun a => ⟨Sum.inr (c a), β a⟩
  let j : Fin k → (W.gaugeData.variables ι).Point := fun a => ⟨Sum.inr (c a), β a⟩
  show comap (substitutionMap M) F ((r.map residualVariable :
    List (W'.gaugeData.variables ι).Point) ++ List.ofFn i) = _
  rw [comap_append]
  refine congrArg List.sum (List.map_congr_left fun k' _ => ?_)
  have h := comap_map_append (substitutionMap M) i j (fun a => rfl)
    (fun x => F (k' ++ x)) (List.finRange k) []
  rw [List.append_nil, comap_nil, List.append_nil] at h
  rw [List.ofFn_eq_map]
  exact h.trans (congrArg (fun t => F (k' ++ t)) List.ofFn_eq_map.symm)

omit [Fintype ι] in
/-- A finite sum of regular functions, as a list. -/
theorem isLogSum_list_sum {α : Type*} {k : ℕ} {c : Fin k → WordKind ι}
    {oN : Manifold.Orientation (𝓡 n) P.N} (xs : List α)
    {Φ : α → FieldFunction n P.N P.aPart c} (h : ∀ x ∈ xs, IsLogSum oN c (Φ x)) :
    IsLogSum oN c fun q β => (xs.map fun x => Φ x q β).sum := by
  induction xs with
  | nil => exact isLogSum_zero oN c
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **Residual derivatives followed by a substitution keep the space of states.** -/
theorem comap_prefix_mem_stateSpace {oN : Manifold.Orientation (𝓡 n) P.N}
    {F : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι P.aPart W.Res W.deg oN) {res : List (W.gaugeData.variables ι).Point}
    (hres : ∀ x ∈ res, CompositeIndex.block? x.1 = none) :
    comap (substitutionMap M) (fun k => F (res ++ k)) ∈ stateSpace ι P.aPart W'.Res W'.deg oN := by
  obtain ⟨r₀, -, hr₀⟩ := exists_eq_map_inl hres
  obtain rfl : res = r₀.map residualVariable := hr₀
  have hmem : (fun k => F (r₀.map residualVariable ++ k)) ∈
      formalFunctionals (W.gaugeData.variables ι) (LaurentSeries ℂ) :=
    ⟨fun pre post i v v' => by
      have h := hF.1.1 (r₀.map residualVariable ++ pre) post i v v'
      rw [List.append_assoc, List.append_assoc, List.append_assoc] at h
      exact h,
    fun pre post i t v => by
      have h := hF.1.2.1 (r₀.map residualVariable ++ pre) post i t v
      rw [List.append_assoc, List.append_assoc] at h
      exact h,
    fun pre post x y => by
      have h := hF.1.2.2 (r₀.map residualVariable ++ pre) post x y
      rw [List.append_assoc, List.append_assoc] at h
      exact h⟩
  refine ⟨comap_mem _ hmem, fun pre post inA u v a b q α => ?_, (isRegularState_iff P.isClopen_aPart).2 fun r k c => ?_⟩
  · rw [comap_append, comap_append, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun k' _ => ?_)
    rw [comap_cons, comap_cons]
    show List.sum [comap (substitutionMap M) _ post] =
      _ * List.sum [comap (substitutionMap M) _ post]
    rw [List.sum_singleton, List.sum_singleton, ← smul_eq_mul, ← Pi.smul_apply, ← comap_smul]
    refine congrFun (congrArg _ (funext fun t => ?_)) post
    simp only [insertion, Pi.smul_apply, smul_eq_mul, ← List.append_assoc]
    exact hF.2.1 (r₀.map residualVariable ++ k') t inA u v a b q α
  set σ := koszulSign (LaurentSeries ℂ) (-1)
    ((W.gaugeData.variables ι).listDegree (r₀.map residualVariable))
  have hσ : σ • F ∈ stateSpace ι P.aPart W.Res W.deg oN := Submodule.smul_mem _ σ hF
  obtain ⟨e₀, he⟩ : ∃ e₀ : ℤ, ∀ r' ∈ (substitutionMap M).choices (r.map residualVariable :
      List (W'.gaugeData.variables ι).Point), ∀ r₁,
        r₁.map residualVariable = r' → ∀ e, (e < e₀ → ∀ q β,
          orderCoefficient F (r₀ ++ r₁) c e q β = 0 ∧
            orderCoefficient (fieldDerivation (σ • F)) (r₀ ++ r₁) c e q β = 0) := by
    generalize (substitutionMap M).choices (r.map residualVariable :
      List (W'.gaugeData.variables ι).Point) = L
    induction L with
    | nil => exact ⟨0, fun r' h => absurd h List.not_mem_nil⟩
    | cons r' L ih =>
      obtain ⟨e₁, he₁⟩ := ih
      by_cases hr : ∃ r₁ : List ((Bool × ι × W.Res) × ℝ), r₁.map residualVariable = r'
      · obtain ⟨r₁, hr₁⟩ := hr
        obtain ⟨e₂, he₂⟩ := (isRegularState_iff P.isClopen_aPart).1 hF.2.2 (r₀ ++ r₁) k c
        obtain ⟨e₃, he₃⟩ := (isRegularState_iff P.isClopen_aPart).1 hσ.2.2 (r₀ ++ r₁) k c
        refine ⟨min e₁ (min e₂ e₃), fun x hx r₂ hr₂ e he q β => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · obtain rfl : r₂ = r₁ := List.map_injective_iff.2 (fun y z h => by
            obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
            exact Prod.ext (Sum.inl.inj h1) (eq_of_heq h2)) (hr₂.trans hr₁.symm)
          have h := he.trans_le (min_le_right _ _)
          exact ⟨((he₂ e).1 (h.trans_le (min_le_left _ _)) q β).1,
            ((he₃ e).1 (h.trans_le (min_le_right _ _)) q β).2⟩
        · exact he₁ x hx r₂ hr₂ e (he.trans_le (min_le_left _ _)) q β
      · exact ⟨e₁, fun x hx r₂ hr₂ e he q β => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact absurd ⟨r₂, hr₂⟩ hr
          · exact he₁ x hx r₂ hr₂ e he q β⟩
  choose g hg using fun r' (h : r' ∈ (substitutionMap M).choices (r.map residualVariable :
      List (W'.gaugeData.variables ι).Point)) =>
    exists_eq_map_inl (marked_of_mem_choices (p := fun y : (W.gaugeData.variables ι).Point =>
        CompositeIndex.block? y.1 = none) (substitutionMap M)
      (p' := fun x => CompositeIndex.block? x.1 = none)
      (fun x hx y hy => block_of_mem_substitutionMap M hx hy)
      (fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        rfl) h).2
  have hkey : ∀ (G : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ) (e : ℤ),
      orderCoefficient (comap (substitutionMap M) fun t => G (r₀.map residualVariable ++ t)) r c e =
        fun q β => (((substitutionMap M).choices (r.map residualVariable :
          List (W'.gaugeData.variables ι).Point)).attach.map fun r' =>
            orderCoefficient G (r₀ ++ g r'.1 r'.2) c e q β).sum := by
    intro G e
    funext q β
    rw [orderCoefficient, comap_variableList]
    refine (map_list_sum (HahnSeries.coeff.addMonoidHom e) _).trans ?_
    rw [List.map_map]
    conv_lhs => rw [← List.attach_map_subtype_val ((substitutionMap M).choices
      (r.map residualVariable : List (W'.gaugeData.variables ι).Point)), List.map_map]
    refine congrArg List.sum (List.map_congr_left fun r' _ => ?_)
    simp only [Function.comp_apply, orderCoefficient, variableList, List.map_append,
      List.append_assoc]
    refine congrArg (fun t => (G (r₀.map residualVariable ++ (t ++ _))).coeff e) ?_
    exact (hg r'.1 r'.2).2
  have hder : fieldDerivation (comap (substitutionMap M) fun t => F (r₀.map residualVariable ++ t)) =
      comap (substitutionMap M) fun t =>
        fieldDerivation (σ • F) (r₀.map residualVariable ++ t) := by
    rw [fieldDerivation_comap_substitutionMap, fieldDerivation_smul]
    exact congrArg _ (funext fun t => fieldDerivation_prefix r₀ F t)
  refine ⟨e₀, fun e => ⟨fun hlt q β => ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · rw [hkey]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨r', -, rfl⟩ := List.mem_map.1 hx
      exact (he r'.1 r'.2 _ (hg r'.1 r'.2).2.symm e hlt q β).1
  · rw [hder, hkey]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨r', -, rfl⟩ := List.mem_map.1 hx
      exact (he r'.1 r'.2 _ (hg r'.1 r'.2).2.symm e hlt q β).2
  · rw [hkey]
    exact isLogSum_list_sum _ fun r' _ => (((isRegularState_iff P.isClopen_aPart).1 hF.2.2 _ k c).choose_spec e).2.1
  · rw [hder, hkey]
    exact isLogSum_list_sum _ fun r' _ => (((isRegularState_iff P.isClopen_aPart).1 hσ.2.2 _ k c).choose_spec e).2.2

variable [hd : DecidableEq ι] {V : Interaction n P.M ι}

omit hd [Fintype ι] in
/-- The weight of a list of a given shape. -/
theorem sum_variableWeight_variableList {k : ℕ} (r : List ((Bool × ι × W'.Res) × ℝ))
    (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n P.N P.aPart ((c a).inDegree (q a))) :
    ((variableList r (fun a => (c a).inDegree (q a)) β :
        List (W'.gaugeData.variables ι).Point).map variableWeight).sum =
      r.length + ∑ a, (c a).2.1.length := by
  rw [variableList, List.map_append, List.sum_append, List.map_map, List.map_ofFn, List.sum_ofFn]
  refine congrArg₂ (· + ·) ?_ rfl
  rw [show variableWeight ∘ residualVariable = fun _ : (Bool × ι × W'.Res) × ℝ => 1 from rfl,
    List.map_const', List.sum_replicate, smul_eq_mul, mul_one]

/-- **On lists of bounded weight and at each power of `ħ` the value at one of a fibre integral of
the Feynman series is one combination of the atoms.** -/
theorem exists_combination_pushforward (hV : ∀ t, 3 ≤ V.arity t)
    {M : Bool → W'.Res → W.Res → ℝ}
    {Ψ₀ : List (W'.gaugeData.variables ι).Point → StateRing} {κ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L (W.state V) Ψ₀ κ)
    {f : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hf : IsValueAtOne (W.state V) f)
    {f' : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ} (hf' : IsValueAtOne Ψ₀ f')
    (C : ℕ) (e : ℤ) :
    ∃ as : List (LaurentPolynomial ℂ × List (W.gaugeData.variables ι).Point),
      (∀ a ∈ as, (∀ x ∈ a.2, CompositeIndex.block? x.1 = none) ∧
        (W.gaugeData.variables ι).listDegree a.2 = 0) ∧
      ∀ l : List (W'.gaugeData.variables ι).Point, (l.map variableWeight).sum ≤ C →
        (f' l).coeff e = ((as.map fun a => laurentHom a.1 •
          comap (substitutionMap (componentMatrix ι M)) fun k => f (a.2 ++ k)).sum l).coeff e := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hb := hasWeightBound_of_isFibreIntegral (hasWeightBound_state V hV W) h
  obtain ⟨_, m, de, e', f'', σ, q, g, -, hdeg, -, -, -, -, -, hqq, hdet, -, hg₂, hFg, hΨ, -⟩ := h
  have hq := fun r s => (hqq r s).2
  set E := exp (-seriesQuadratic de q (W'.gaugeData.variables ι))
  have hgE : g = mul E (comap (fibreMap n P.aPart W.deg W'.deg de e' (componentMatrix ι M))
      (W.state V)) := by
    rw [hFg, mul_exp_neg_mul_exp hq]
  have hgw : HasWeightBound lineWeight 1 g := by
    rw [hgE, ← zero_add (1 : ℤ)]
    exact (hasWeightBound_neg_seriesQuadratic q).exp.mul
      ((hasWeightBound_state V hV W).comap _ variableWeight_le_of_mem_apply)
  have hgl : HasLeafBound lineWeight (fun x : ((W'.gaugeData.variables ι).prod (lineSpace de)).Point =>
      ∃ r, x = unitLine de _ r) g := by
    rw [hgE]
    exact hasLeafBound_weighted V (fun r y => (hdeg r y).1) hq hg₂ hFg
      (hasLeafBound_feynmanState V W).1
  obtain ⟨Kmax, hKmax⟩ : ∃ Kmax : ℕ, ∀ K : ℕ, (K : ℤ) ≤ 2 * e + (C + 1) → K ≤ Kmax :=
    ⟨(2 * e + (C + 1)).toNat, fun K hK => by omega⟩
  choose B hB using fun K => hgl K C
  set N := (∑ K ∈ Finset.range (Kmax + 1), B K) + 1
  obtain ⟨as, has, hrep⟩ := isResidualCombination_weightedAverage de e' (componentMatrix ι M) q E
    exp_neg_seriesQuadratic_eq_zero (hasDegree_exp_neg_seriesQuadratic hq)
    exp_neg_seriesQuadratic_mem_range hdet hq N
  refine ⟨as, has, fun l hl => ?_⟩
  have hTb : ∀ K, (PowerSeries.coeff K (truncatedExpectation de q _ N g l)).coeff e ≠ 0 →
      (K : ℤ) ≤ 2 * e + (C + 1) := fun K hK => by
    have h2 : HasOrderBound (((l.map variableWeight).sum : ℕ) + 1)
        (truncatedExpectation de q _ N g l) := HasOrderBound.sum fun j _ =>
      HasWeightBound.contraction_term (fun r => le_rfl) hgw _ j l
    have := h2 K e hK
    omega
  have heq : ∀ K, (PowerSeries.coeff K (Ψ₀ l)).coeff e =
      (PowerSeries.coeff K (truncatedExpectation de q _ N g l)).coeff e := by
    intro K
    by_cases hK : (K : ℤ) ≤ 2 * e + (C + 1)
    · refine congrArg (fun p : LaurentPolynomial ℂ => p.coeff e) ?_
      obtain ⟨hfin, hval⟩ := hΨ l K
      rw [hval, truncatedExpectation, map_sum, finsum_eq_finsetSum_of_support_subset _
        (s := Finset.range N) fun j hj => ?_]
      · exact Finset.sum_congr rfl fun j _ => (PowerSeries.coeff_C_mul _ _ _).symm
      · by_contra hjN
        simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hjN
        refine hj (mul_eq_zero_of_right _ (coeff_iterate_seriesContraction_eq_zero de q _ g K j
          fun rs hrs => hB K (rs.map fun r => unitLine de _ r) _ (fun x hx => ?_) ?_ ?_))
        · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
          exact ⟨r, rfl⟩
        · rw [List.map_map]
          exact le_of_eq_of_le (congrArg List.sum (List.map_congr_left fun x _ => by
            obtain ⟨i, v⟩ := x
            rcases i with x | c <;> rfl)) hl
        · have hBK : B K ≤ ∑ K ∈ Finset.range (Kmax + 1), B K :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.2 (Nat.lt_succ_of_le (hKmax K hK)))
          rw [List.length_map, hrs]
          omega
    · rw [not_imp_comm.1 (hTb K) hK]
      by_contra hne
      have := hb l K e hne
      omega
  rw [(hf' l e).2, finsum_congr heq, list_sum_map_apply, hgE,
    show truncatedExpectation de q _ N (mul E (comap (fibreMap n P.aPart W.deg W'.deg de e'
      (componentMatrix ι M)) (W.state V))) l = _ from hrep (W.state V) l]
  have hc : ∀ a ∈ as, ∀ e₂, {K : ℕ | (PowerSeries.coeff K (comap
      (substitutionMap (componentMatrix ι M)) (fun k => W.state V (a.2 ++ k)) l)).coeff e₂ ≠
        0}.Finite ∧
      (comap (substitutionMap (componentMatrix ι M)) (fun k => f (a.2 ++ k)) l).coeff e₂ =
        ∑ᶠ K : ℕ, (PowerSeries.coeff K (comap (substitutionMap (componentMatrix ι M))
          (fun k => W.state V (a.2 ++ k)) l)).coeff e₂ :=
    fun a _ e₂ => coeff_finsum_list_sum _ (fun k _ e₃ => hf (a.2 ++ k) e₃) e₂
  exact ((coeff_finsum_list_sum as fun a ha e₁ => coeff_finsum_C_mul a.1 (fun e₂ => (hc a ha e₂).1)
    (fun e₂ => (hc a ha e₂).2) e₁) e).2.symm

/-- **Pushforwards of states are states of bounded order**, once the values at one of the state of
the larger space are states. -/
theorem mem_boundedOrderStates_pushforwardState (hV : ∀ t, 3 ≤ V.arity t)
    (hW : ∀ f, IsValueAtOne (W.state V) f →
      f ∈ stateSpace ι P.aPart W.Res W.deg P.boundaryOrientation)
    {M : Bool → W'.Res → W.Res → ℝ}
    {φ : List (compositeSpace n P.N ι W'.Res P.aPart W'.deg).Point → LaurentSeries ℂ}
    (hφ : IsPushforwardState V W W' M φ) :
    φ ∈ boundedOrderStates ι W'.Res P.aPart W'.deg P.boundaryOrientation := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨κ, κ₀, Ψ₀, f', -, -, hΨ, hf', rfl⟩ := hφ
  obtain ⟨f, hf⟩ := exists_isValueAtOne (hasWeightBound_state V hV W)
  have hb := hasWeightBound_of_isFibreIntegral (hasWeightBound_state V hV W) hΨ
  have hmem : ∀ (C : ℕ) (e : ℤ), ∃ G ∈ stateSpace ι P.aPart W'.Res W'.deg P.boundaryOrientation,
      ∀ l : List (W'.gaugeData.variables ι).Point, (l.map variableWeight).sum ≤ C →
        (f' l).coeff e = (G l).coeff e := by
    intro C e
    obtain ⟨as, has, heq⟩ := exists_combination_pushforward hV hΨ hf hf' C e
    exact ⟨_, list_sum_mem fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact Submodule.smul_mem _ _ (comap_prefix_mem_stateSpace _ (hW f hf) (has a ha).1),
        heq⟩
  refine Submodule.smul_mem _ _ ⟨⟨valueAtOne_mem (G := W'.gaugeData)
    (mem_of_isFibreIntegral hΨ) hf', fun pre post inA u v a b q α => ?_, fun r k c => ?_⟩,
    -1, fun l e hle => ?_⟩
  · ext e
    obtain ⟨G, hG, heq⟩ := hmem (((pre ++ ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ ::
      post : List (W'.gaugeData.variables ι).Point)).map variableWeight).sum e
    rw [koszulSign, ← zsmul_eq_mul, HahnSeries.coeff_smul, heq _ le_rfl, heq _ (le_of_eq (by
      simp [variableWeight, List.length_append])), hG.2.1 pre post inA u v a b q α, koszulSign,
      ← zsmul_eq_mul, HahnSeries.coeff_smul]
  · obtain ⟨B, -, -, hlow⟩ := exists_lower_of_hasWeightBound (G := W'.gaugeData) hb hf'
      (Set.finite_singleton (List.replicate r.length none ++
        List.ofFn fun a => some ((c a).1, (c a).2.1)))
    have hshape : ∀ (q : Fin k → ℕ) β, wordShape (G := W'.gaugeData)
        (variableList r (fun a => (c a).inDegree (q a)) β) =
          List.replicate r.length none ++ List.ofFn fun a => some ((c a).1, (c a).2.1) := by
      intro q β
      simp [wordShape, variableList, Function.comp_def, residualVariable, CompositeIndex.block?,
        List.map_const']
    refine ⟨⟨-B, fun e he q β => hlow _ (hshape q β) e he⟩, fun e => ?_⟩
    obtain ⟨G, hG, heq⟩ := hmem (r.length + ∑ a, (c a).2.1.length) e
    rw [show orderCoefficient f' r c e = orderCoefficient G r c e from funext fun q => funext
      fun β => heq _ (sum_variableWeight_variableList r c q β).le]
    exact (hG.2.2 r k c).2 e
  · rw [(hf' l e).2]
    refine finsum_eq_zero_of_forall_eq_zero fun K => ?_
    by_contra hne
    have h1 := hb l K e hne
    have h2 : listWeight l = ((l.map variableWeight).sum : ℕ) := by
      simp only [listWeight, Nat.cast_list_sum, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun x _ => by
        obtain ⟨_ | c, v⟩ := x <;> rfl)
    omega

end QuantisationTheory.BVBFV
