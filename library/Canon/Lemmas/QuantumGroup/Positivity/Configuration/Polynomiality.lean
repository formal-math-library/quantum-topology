import Canon.Lemmas.QuantumGroup.Positivity.Configuration.NodeSum
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Pins
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Ring
import Canon.Lemmas.QuantumGroup.Positivity.Members.Integral

/-!
# Integrality of the localisation sum

The localisation sum of a polynomial in the generators of a valid configuration is a polynomial
in the parameters.  For a homogeneous polynomial it is homogeneous of the degree lowered by the
dimension, so the degree functional is linear and sees the top degree only.

## Main results

* `HodgeRiemann.Configuration.IsValidWith.exists_localSum_eq`
* `HodgeRiemann.Configuration.IsValidWith.degree_eq_zero`
* `HodgeRiemann.Configuration.IsValidWith.degree_add`
-/

open Finset MvPolynomial

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V} {k : ℕ}
  {arr : Fin k → c.Arrow}

/-- The root of the line layer at an entry, as an expression. -/
theorem exists_rootExpr (h : c.IsValidWith arr) (e : Option (c.Entry arr)) :
    ∃ F : c.exprs k c.numNodes, ∀ p : c.FlagPoint,
      (F : c.Choice → MvPolynomial (c.Param k) ℝ) p.1 = c.root arr p e := by
  cases e with
  | none => exact ⟨0, fun p => rfl⟩
  | some e =>
    obtain ⟨a, ⟨r, s⟩, hrs⟩ := e
    exact ⟨⟨_, sub_mem (sub_mem
        (sub_mem (chern_mem_exprs (o := (arr a).src r.castSucc) (arr a).srcBlock fun u hu =>
            ⟨u.isLt, (h.arrow a).src_block _ u hu⟩)
          (chern_mem_exprs (o := (arr a).src r.succ) (arr a).srcBlock fun u hu =>
            ⟨u.isLt, (h.arrow a).src_block _ u hu⟩))
        (sub_mem (chern_mem_exprs (o := (arr a).tgt s.castSucc) (arr a).tgtBlock fun u hu =>
            ⟨u.isLt, (h.arrow a).tgt_block _ u hu⟩)
          (chern_mem_exprs (o := (arr a).tgt s.succ) (arr a).tgtBlock fun u hu =>
            ⟨u.isLt, (h.arrow a).tgt_block _ u hu⟩)))
        ((c.exprs k c.numNodes).algebraMap_mem (MvPolynomial.X (Sum.inr a)))⟩, fun p => rfl⟩

/-- The values of a polynomial in the generators are a polynomial in the root with expressions
as coefficients. -/
theorem exists_valuePoly (f : MvPolynomial c.Gen ℝ) :
    ∃ Q : Polynomial (c.exprs k c.numNodes), ∀ p : c.Point arr,
      (Q.map (c.evalAt k _ p.1.1).toRingHom).eval (c.root arr p.1 p.2) = c.value arr p f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Polynomial.C (algebraMap (MvPolynomial (c.Param k) ℝ) _ (MvPolynomial.C a)),
      fun p => ?_⟩
    simp [value]
  | add f g hf hg =>
    obtain ⟨P, hP⟩ := hf
    obtain ⟨Q, hQ⟩ := hg
    exact ⟨P + Q, fun p => by
      rw [Polynomial.map_add, Polynomial.eval_add, map_add, hP p, hQ p]⟩
  | mul_X f i hf =>
    obtain ⟨P, hP⟩ := hf
    obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial (c.exprs k c.numNodes), ∀ p : c.Point arr,
        (Q.map (c.evalAt k _ p.1.1).toRingHom).eval (c.root arr p.1 p.2) =
          c.value arr p (MvPolynomial.X i) := by
      rcases i with r | g | u
      · exact ⟨Polynomial.C ⟨_, chern_mem_exprs (o := some r) (c.nodeBlock r)
          (by rintro _ ⟨⟩; exact ⟨r.isLt, rfl⟩)⟩, fun p => by simp [value, evalAt_apply]⟩
      · cases hd : c.isDual g
        · exact ⟨Polynomial.C ⟨_, neg_mem (group_mem_exprs _ g)⟩,
            fun p => by simp [value, evalAt_apply, hd]⟩
        · exact ⟨Polynomial.C ⟨_, group_mem_exprs _ g⟩,
            fun p => by simp [value, evalAt_apply, hd]⟩
      · exact ⟨Polynomial.X, fun p => by simp [value]⟩
    exact ⟨P * Q, fun p => by
      rw [Polynomial.map_mul, Polynomial.eval_mul, map_mul, hP p, hQ p]⟩

/-- **Integrality.** The localisation sum of a valid configuration is a polynomial. -/
theorem IsValidWith.exists_localSum_eq (h : c.IsValidWith arr) (f : MvPolynomial c.Gen ℝ) :
    ∃ P : MvPolynomial (c.Param k) ℝ, c.localSum arr f = algebraMap _ _ P := by
  classical
  rcases isEmpty_or_nonempty c.FlagPoint with hp | ⟨⟨q₀⟩⟩
  · exact ⟨0, by simp [localSum]⟩
  set p₀ := q₀.1.2
  have hp₀ : c.IsPick p₀ := q₀.2.2.1
  set ι := algebraMap (MvPolynomial (c.Param k) ℝ) (FractionRing (MvPolynomial (c.Param k) ℝ))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨Q, hQ⟩ := exists_valuePoly (arr := arr) f
  choose R hR using fun e => exists_rootExpr h e
  set T := Lagrange.nodal univ R
  obtain ⟨W, hW⟩ := h.valid.exists_pinWeight_eq (k := k)
  set G := (Q %ₘ T).coeff (#(univ : Finset (Option (c.Entry arr))) - 1) * W
  obtain ⟨G₀, hG₀, hG₀d⟩ := h.valid.exists_sum_pick_eq hι hp₀ G.2
  obtain ⟨φ, hφ⟩ := exists_sum_group_eq hι hG₀ p₀
  refine ⟨φ, ?_⟩
  -- the sum over the roots
  have hlayer : ∀ p : c.FlagPoint,
      ∑ e, ι (c.value arr (p, e) f * c.pinned arr (p, e)) / ι (c.tangent arr (p, e)) =
        ι ((G : c.Choice → MvPolynomial (c.Param k) ℝ) p.1) /
          ι ((∏ g, groupWeight g (p.1.1 g)) * ∏ r, nodeWeight r p.1.2) := fun p => by
    have hG : (G : c.Choice → MvPolynomial (c.Param k) ℝ) p.1 =
        (c.evalAt k _ p.1 ((Q %ₘ T).coeff (#(univ : Finset (Option (c.Entry arr))) - 1))) *
          c.pinWeight k p.1 := by
      rw [← hW p.1 p.2.1 p.2.2.1]
      rfl
    have hT : T.map (ι.comp (c.evalAt k _ p.1).toRingHom) =
        Lagrange.nodal univ fun e => ι (c.root arr p e) := by
      simp [T, Lagrange.nodal, Polynomial.map_prod, evalAt_apply, hR]
    have key := QuantumGroup.Positivity.sum_eval_map_div_prod_sub
      (ι.comp (c.evalAt k _ p.1).toRingHom)
      ((hι.comp (root_injective arr h.valid h.arrow p)).injOn) Lagrange.nodal_monic hT Q
    have key' : ∑ e, ι (c.value arr (p, e) f) /
        ∏ e' ∈ univ.erase e, (ι (c.root arr p e) - ι (c.root arr p e')) =
        ι (c.evalAt k _ p.1
          ((Q %ₘ T).coeff (#(univ : Finset (Option (c.Entry arr))) - 1))) := by
      refine Eq.trans (sum_congr rfl fun e _ => ?_) key
      rw [← hQ (p, e), ← Polynomial.map_map, Function.comp_apply, Polynomial.eval_map_apply]
      rfl
    rw [hG, map_mul, ← key', sum_mul, Finset.sum_div]
    refine sum_congr rfl fun e _ => ?_
    rw [show c.tangent arr (p, e) = ((∏ g, groupWeight g (p.1.1 g)) * ∏ r, nodeWeight r p.1.2) *
        ∏ e' ∈ univ.erase e, (c.root arr p e - c.root arr p e') from rfl,
      show c.pinned arr (p, e) = c.pinWeight k p.1 from rfl]
    simp only [map_mul, map_prod, map_sub]
    ring
  rw [localSum, Fintype.sum_prod_type, sum_congr rfl fun p _ => hlayer p]
  -- from the flag points to all choices
  let S : Finset c.Choice := Fintype.piFinset c.span ×ˢ univ.filter fun q : Fin c.numNodes → X =>
    ∀ r, q r ∈ c.upSet q (c.nodeBlock r) (c.up r) \ c.lowSet q (c.low r)
  let H : c.Choice → FractionRing (MvPolynomial (c.Param k) ℝ) := fun d =>
    ι ((G : c.Choice → MvPolynomial (c.Param k) ℝ) d) /
      ι ((∏ g, groupWeight g (d.1 g)) * ∏ r, nodeWeight r d.2)
  show ∑ p : c.FlagPoint, H p.1 = _
  rw [← Finset.sum_subtype (S.filter fun d =>
      (∀ g r, c.pin g = some r → d.1 g ∈ c.kernel d.2 r) ∧
        ∀ g r, c.pinRest g = some r → (c.span g).erase (d.1 g) ⊆ c.kernel d.2 r)
    (fun d => by simp [S, and_assoc, Fintype.mem_piFinset]) H,
    sum_subset (filter_subset _ _) fun d hd hnd => by
      obtain ⟨hd₁, hd₂⟩ := mem_product.1 hd
      have hg : ∀ g, d.1 g ∈ c.span g := Fintype.mem_piFinset.1 hd₁
      have hG : (G : c.Choice → MvPolynomial (c.Param k) ℝ) d = 0 := by
        show _ * (W : c.Choice → MvPolynomial (c.Param k) ℝ) d = 0
        rw [hW d hg (mem_filter.1 hd₂).2, h.valid.pinWeight_eq_zero hg fun hh =>
          hnd (mem_filter.2 ⟨hd, hh⟩), mul_zero]
      simp [H, hG],
    sum_product]
  refine Eq.trans (sum_congr rfl fun g _ => ?_) hφ
  rw [← hG₀d g, Finset.sum_div]
  refine sum_congr rfl fun q _ => ?_
  show ι _ / ι _ = _
  rw [map_mul, div_div, mul_comm]

/-- A factor of a homogeneous product with a nonzero homogeneous polynomial is homogeneous. -/
theorem eq_of_homogeneousComponent_ne_zero {σ : Type*} {P H : MvPolynomial σ ℝ} {j h m : ℕ}
    (hPH : (P * H).IsHomogeneous j) (hH : H.IsHomogeneous h) (hH0 : H ≠ 0)
    (hm : homogeneousComponent m P ≠ 0) : m + h = j := by
  by_contra hne
  have hzero : homogeneousComponent (m + h) (P * H) = 0 := by
    rw [homogeneousComponent_of_mem hPH, if_neg hne]
  conv_lhs at hzero => rw [← sum_homogeneousComponent P, sum_mul, map_sum]
  rw [sum_eq_single m (fun i _ hi => by
      rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i P).mul hH),
        if_neg fun h' => hi (Nat.add_right_cancel h').symm])
    (fun hm' => absurd (homogeneousComponent_eq_zero m P (by simpa using hm')) hm),
    homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous m P).mul hH),
    if_pos rfl] at hzero
  exact (mul_ne_zero hm hH0) hzero

/-- A root of the line layer is homogeneous of degree `1`. -/
theorem root_isHomogeneous (p : c.FlagPoint) (e : Option (c.Entry arr)) :
    (c.root arr p e).IsHomogeneous 1 := by
  have hch : ∀ v o, (c.chern (k := k) p.1.2 v o).IsHomogeneous 1 := fun v o =>
    IsHomogeneous.sum _ _ 1 fun x _ => isHomogeneous_X _ _
  rcases e with _ | ⟨a, ⟨r, s⟩, hrs⟩
  · exact isHomogeneous_zero _ _ _
  · exact (((hch _ _).sub (hch _ _)).sub ((hch _ _).sub (hch _ _))).sub (isHomogeneous_X _ _)

/-- The weights of the tower at a point are nonzero. -/
theorem tangent_ne_zero (h : c.IsValidWith arr) (p : c.Point arr) : c.tangent arr p ≠ 0 := by
  have hflag := flagTangent_ne_zero (k := k) p.1
  exact mul_ne_zero hflag (prod_ne_zero_iff.2 fun e he => sub_ne_zero.2 fun heq =>
    (mem_erase.1 he).1 (root_injective arr h.valid h.arrow p.1 heq).symm)

/-- The number of weights of a node. -/
theorem card_node_weights (hc : c.IsValid) {pick : Fin c.numNodes → X} (hp : c.IsPick pick)
    (r : Fin c.numNodes) :
    ((c.kernel pick r \ c.lowSet pick (c.low r)).card : ℤ) =
      ((c.low r).map c.codim).getD (c.blockSet (c.nodeBlock r)).card -
        ((c.up r).map c.codim).getD 0 - 1 := by
  have hsub : c.lowSet pick (c.low r) ⊆ c.kernel pick r := by
    rw [kernel_eq]
    exact subset_erase.2 ⟨hc.low_subset_up pick r hp, (mem_sdiff.1 (hp r)).2⟩
  have hK := hc.card_kernel pick r hp
  have hU := hc.codim_up r
  rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  rcases hl : c.low r with _ | s
  · simp [lowSet]
    omega
  · have hL := hc.card_kernel pick s hp
    rw [hc.low_block r s hl] at hL
    simp [lowSet]
    omega

/-- The degree of a homogeneous localisation sum is lowered by the dimension. -/
theorem IsValidWith.eq_of_homogeneousComponent_ne_zero (h : c.IsValidWith arr)
    {f : MvPolynomial c.Gen ℝ} {n : ℕ} (hf : f.IsHomogeneous n)
    {P : MvPolynomial (c.Param k) ℝ} (hP : c.localSum arr f = algebraMap _ _ P) {m : ℕ}
    (hm : homogeneousComponent m P ≠ 0) : (m : ℤ) = n - c.dimension arr := by
  classical
  rcases isEmpty_or_nonempty c.FlagPoint with hp | ⟨⟨q⟩⟩
  · rw [localSum, sum_of_isEmpty] at hP
    have := IsFractionRing.injective _ _ (hP.symm.trans (map_zero _).symm)
    simp [this] at hm
  let DT : ℕ := (∑ g, (#(c.span g) - 1)) +
    (∑ r, #(c.kernel q.1.2 r \ c.lowSet q.1.2 (c.low r))) + Fintype.card (c.Entry arr)
  let DP : ℕ := ∑ g, (((c.pin g).map c.codim).getD 0 +
    (#(c.span g) - 1) * ((c.pinRest g).map c.codim).getD 0)
  have hT : ∀ p : c.Point arr, (c.tangent arr p).IsHomogeneous DT := fun p => by
    refine ((IsHomogeneous.prod _ _ (fun g => #(c.span g) - 1) fun g _ => ?_).mul
      (IsHomogeneous.prod _ _ (fun r => #(c.kernel q.1.2 r \ c.lowSet q.1.2 (c.low r)))
        fun r _ => ?_)).mul ?_
    · have := IsHomogeneous.prod ((c.span g).erase (p.1.1.1 g))
        (fun s => if c.isDual g then c.coord k (p.1.1.1 g) - c.coord k s
          else c.coord k s - c.coord k (p.1.1.1 g)) (fun _ => 1) fun s _ => by
        split <;> exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
      simpa [card_erase_of_mem (p.1.2.1 g)] using this
    · have hcard : #(c.kernel p.1.1.2 r \ c.lowSet p.1.1.2 (c.low r)) =
          #(c.kernel q.1.2 r \ c.lowSet q.1.2 (c.low r)) := by
        exact_mod_cast (card_node_weights h.valid p.1.2.2.1 r).trans
          (card_node_weights h.valid q.2.2.1 r).symm
      have := IsHomogeneous.prod (c.kernel p.1.1.2 r \ c.lowSet p.1.1.2 (c.low r))
        (fun a => c.coord k (p.1.1.2 r) - c.coord k a) (fun _ => 1) fun s _ =>
        (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
      rw [← hcard]
      simpa using this
    · have := IsHomogeneous.prod (univ.erase p.2)
        (fun e => c.root arr p.1 p.2 - c.root arr p.1 e) (fun _ => 1) fun e _ =>
        (root_isHomogeneous p.1 p.2).sub (root_isHomogeneous p.1 e)
      simpa [card_erase_of_mem (mem_univ p.2)] using this
  have hDP : ∀ p : c.Point arr, (c.pinned arr p).IsHomogeneous DP := fun p => by
    have hcard : ∀ r, #(c.blockSet (c.nodeBlock r) \ c.kernel p.1.1.2 r) = c.codim r := fun r => by
      have := h.valid.card_kernel p.1.1.2 r p.1.2.2.1
      rw [card_sdiff_of_subset (kernel_subset_blockSet h.valid p.1.1.2 r)]
      omega
    refine IsHomogeneous.prod _ _ _ fun g _ => IsHomogeneous.mul ?_ ?_
    · rcases c.pin g with _ | r
      · exact isHomogeneous_one _ _
      · have := IsHomogeneous.prod (c.blockSet (c.nodeBlock r) \ c.kernel p.1.1.2 r)
          (fun b => c.coord k b - c.coord k (p.1.1.1 g)) (fun _ => 1) fun b _ =>
          (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
        simpa [hcard] using this
    · rcases c.pinRest g with _ | r
      · simpa using isHomogeneous_one (c.Param k) ℝ
      · have := IsHomogeneous.prod (c.blockSet (c.nodeBlock r) \ c.kernel p.1.1.2 r)
          (fun b => ∏ s ∈ (c.span g).erase (p.1.1.1 g), (c.coord k b - c.coord k s))
          (fun _ => #((c.span g).erase (p.1.1.1 g))) fun b _ => by
          have := IsHomogeneous.prod ((c.span g).erase (p.1.1.1 g))
            (fun s => c.coord k b - c.coord k s) (fun _ => 1) fun s _ =>
            (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
          simpa using this
        simpa [hcard, card_erase_of_mem (p.1.2.1 g), mul_comm] using this
  have hval : ∀ p : c.Point arr, (c.value arr p f).IsHomogeneous n := fun p => by
    rw [aeval_unique (c.value arr p), ← one_mul n]
    refine hf.aeval _ fun i => ?_
    show (c.value arr p (MvPolynomial.X i)).IsHomogeneous 1
    rw [value, aeval_X]
    rcases i with r | g | u
    · exact IsHomogeneous.sum _ _ 1 fun x _ => isHomogeneous_X _ _
    · show (if c.isDual g then _ else _ : MvPolynomial (c.Param k) ℝ).IsHomogeneous 1
      split
      · exact isHomogeneous_X _ _
      · exact (isHomogeneous_X _ _).neg
    · exact root_isHomogeneous p.1 p.2
  set ι := algebraMap (MvPolynomial (c.Param k) ℝ) (FractionRing (MvPolynomial (c.Param k) ℝ))
  set N := Fintype.card (c.Point arr)
  have hprod : ∀ s : Finset (c.Point arr), (∏ p ∈ s, c.tangent arr p).IsHomogeneous (s.card * DT) :=
    fun s => by simpa using IsHomogeneous.prod s (c.tangent arr) (fun _ => DT) fun p _ => hT p
  have hPH : P * ∏ p, c.tangent arr p =
      ∑ p, c.value arr p f * c.pinned arr p * ∏ q ∈ univ.erase p, c.tangent arr q := by
    refine IsFractionRing.injective _ (FractionRing (MvPolynomial (c.Param k) ℝ)) ?_
    rw [map_mul, ← hP, map_sum, localSum, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_prod_erase univ _ (mem_univ p)]
    simp only [map_mul]
    rw [← mul_assoc, div_mul_cancel₀ _ fun h' => tangent_ne_zero h p
      (IsFractionRing.injective _ _ (h'.trans (map_zero _).symm))]
  have hhom : (P * ∏ p, c.tangent arr p).IsHomogeneous (n + DP + (N - 1) * DT) := by
    rw [hPH]
    refine IsHomogeneous.sum _ _ _ fun p _ => ((hval p).mul (hDP p)).mul ?_
    simpa [N, card_erase_of_mem (mem_univ p)] using hprod (univ.erase p)
  have hmN := Configuration.eq_of_homogeneousComponent_ne_zero hhom (hprod univ)
    (prod_ne_zero_iff.2 fun p _ => tangent_ne_zero h p) hm
  have hN : 1 ≤ N := Fintype.card_pos_iff.2 ⟨(q, none)⟩
  have hdim : c.dimension arr = DT - DP := by
    simp only [dimension, DT, DP, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
    rw [sum_congr rfl fun r _ => card_node_weights h.valid q.2.2.1 r,
      sum_congr rfl fun g _ => show ((#(c.span g) - 1 : ℕ) : ℤ) = #(c.span g) - 1 from
        Nat.cast_sub (card_pos.2 (h.valid.span_nonempty g))]
    simp only [Nat.cast_sub (card_pos.2 (h.valid.span_nonempty _)), Nat.cast_one]
    ring
  obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  simp only [card_univ, hN', Nat.add_sub_cancel, show Fintype.card (c.Point arr) = N from rfl,
    add_mul, one_mul] at hmN
  omega

/-- The degree functional is the constant term of the localisation sum. -/
theorem degree_eq {f : MvPolynomial c.Gen ℝ} {P : MvPolynomial (c.Param k) ℝ}
    (hP : c.localSum arr f = algebraMap _ _ P) : c.degree arr f = constantCoeff P := by
  have hex : ∃ P : MvPolynomial (c.Param k) ℝ, c.localSum arr f = algebraMap _ _ P := ⟨P, hP⟩
  rw [degree, dif_pos hex, IsFractionRing.injective _ _ (hex.choose_spec.symm.trans hP)]

/-- The degree functional vanishes outside the dimension. -/
theorem IsValidWith.degree_eq_zero (h : c.IsValidWith arr) {f : MvPolynomial c.Gen ℝ} {n : ℕ}
    (hf : f.IsHomogeneous n) (hn : (n : ℤ) ≠ c.dimension arr) : c.degree arr f = 0 := by
  obtain ⟨P, hP⟩ := h.exists_localSum_eq f
  rw [degree_eq hP]
  by_contra hne
  refine hn ?_
  have := h.eq_of_homogeneousComponent_ne_zero hf hP (m := 0) (by
    rw [homogeneousComponent_zero]
    simpa [constantCoeff_eq] using hne)
  omega

/-- The degree functional is additive. -/
theorem IsValidWith.degree_add (h : c.IsValidWith arr) (f g : MvPolynomial c.Gen ℝ) :
    c.degree arr (f + g) = c.degree arr f + c.degree arr g := by
  obtain ⟨P, hP⟩ := h.exists_localSum_eq f
  obtain ⟨Q, hQ⟩ := h.exists_localSum_eq g
  have hPQ : c.localSum arr (f + g) = algebraMap _ _ (P + Q) := by
    rw [map_add (algebraMap _ _), ← hP, ← hQ]
    simp only [localSum, map_add, add_mul, add_div, sum_add_distrib]
  rw [degree_eq hP, degree_eq hQ, degree_eq hPQ, map_add]

/-- The degree functional is homogeneous for scalars. -/
theorem IsValidWith.degree_smul (h : c.IsValidWith arr) (a : ℝ) (f : MvPolynomial c.Gen ℝ) :
    c.degree arr (a • f) = a * c.degree arr f := by
  obtain ⟨P, hP⟩ := h.exists_localSum_eq f
  have haP : c.localSum arr (a • f) = algebraMap _ _ (a • P) := by
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul (algebraMap _ _), ← hP]
    simp only [localSum, mul_sum, map_mul, value, aeval_C, MvPolynomial.algebraMap_eq]
    exact sum_congr rfl fun p _ => by ring
  rw [degree_eq hP, degree_eq haP, MvPolynomial.smul_eq_C_mul, map_mul, constantCoeff_C]

end HodgeRiemann.Configuration
