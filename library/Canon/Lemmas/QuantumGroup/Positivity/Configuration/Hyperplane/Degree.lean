/-
Localisation sums of a configuration with a hyperplane appended.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Hyperplane.Defs
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Dimension
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.LocalDegree

/-!
# The degrees of a configuration with a hyperplane appended

The fixed points of the new configuration are those of the old one with a coordinate in the
kernel of the end of the chain.  The powers of the new class push forward to expressions in the
classes of the old nodes, and the top one to `1`; so the radical maps to the radical and the
degree is that of the top power.

## Main results

* `HodgeRiemann.Configuration.IsValidWith.degree_hyperGen_mul`: the top power.
* `HodgeRiemann.Configuration.IsValidWith.radical_le_comap_hyperGen`: radicals.
* `HodgeRiemann.Configuration.dimension_addHyperplane`: the dimension.
-/

open Finset
open scoped Polynomial

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V)
  {k : ℕ} (arr : Fin k → c.Arrow) (v : V) (o : Option (Fin c.numNodes))

/-- The arrows of the configuration with a hyperplane appended. -/
abbrev hyperArrows : Fin k → (c.addHyperplane v o).Arrow := fun a => c.hyperArrow v o (arr a)

/-- The generators as generators of the configuration with a hyperplane appended. -/
noncomputable def hyperGen :
    MvPolynomial c.Gen ℝ →ₐ[ℝ] MvPolynomial (c.addHyperplane v o).Gen ℝ :=
  MvPolynomial.rename (Sum.map Fin.castSucc id)

/-- The class of the appended node. -/
noncomputable abbrev hyperClass : MvPolynomial (c.addHyperplane v o).Gen ℝ :=
  MvPolynomial.X (Sum.inl (Fin.last c.numNodes))

/-- The fixed points of the configuration with a hyperplane appended. -/
def hyperPointEquiv : (c.addHyperplane v o).Point (c.hyperArrows arr v o) ≃
    Σ p : c.Point arr, {b : X // b ∈ c.upSet p.1.1.2 v o} where
  toFun p :=
    ⟨(⟨(p.1.1.1, Fin.init p.1.1.2), p.1.2.1,
        ((c.isPick_addHyperplane_iff v o _).1 p.1.2.2.1).1,
        fun g r hr => by
          have := p.1.2.2.2.1 g r.castSucc (by simp [hr])
          erw [kernel_addHyperplane] at this
          exact this,
        fun g r hr => by
          have := p.1.2.2.2.2 g r.castSucc (by simp [hr])
          erw [kernel_addHyperplane] at this
          exact this⟩, p.2),
      ⟨p.1.1.2 (Fin.last _), ((c.isPick_addHyperplane_iff v o _).1 p.1.2.2.1).2⟩⟩
  invFun q :=
    (⟨(q.1.1.1.1, Fin.snoc q.1.1.1.2 q.2.1), q.1.1.2.1,
      (c.isPick_addHyperplane_iff v o _).2 (by
        simp only [Fin.init_snoc, Fin.snoc_last]
        exact ⟨q.1.1.2.2.1, q.2.2⟩),
      fun g r hr => by
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
        erw [kernel_addHyperplane]
        rw [Fin.init_snoc]
        exact q.1.1.2.2.2.1 g t ht,
      fun g r hr => by
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hr
        erw [kernel_addHyperplane]
        rw [Fin.init_snoc]
        exact q.1.1.2.2.2.2 g t ht⟩, q.1.2)
  left_inv p := Prod.ext (Subtype.ext (Prod.ext rfl (Fin.snoc_init_self _))) rfl
  right_inv q := by
    obtain ⟨⟨⟨⟨l, pick⟩, h⟩, e⟩, ⟨b, hb⟩⟩ := q
    refine Sigma.subtype_ext (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl) ?_
    · exact funext fun r => Fin.snoc_castSucc (α := fun _ => X) b pick r
    · exact Fin.snoc_last (α := fun _ => X) b pick

variable (p : (c.addHyperplane v o).Point (c.hyperArrows arr v o))

theorem root_addHyperplane (e : Option (c.Entry arr)) :
    (c.addHyperplane v o).root (c.hyperArrows arr v o) p.1 e =
      c.root arr (c.hyperPointEquiv arr v o p).1.1 e := by
  rcases e with _ | ⟨a, ⟨r, s⟩, h⟩
  · rfl
  · simp only [root, hyperPointEquiv, Equiv.coe_fn_mk]
    erw [chern_addHyperplane, chern_addHyperplane, chern_addHyperplane, chern_addHyperplane]

theorem value_hyperGen (f : MvPolynomial c.Gen ℝ) :
    (c.addHyperplane v o).value (c.hyperArrows arr v o) p (c.hyperGen v o f) =
      c.value arr (c.hyperPointEquiv arr v o p).1 f := by
  rw [hyperGen, value, MvPolynomial.aeval_rename, value]
  congr 2
  funext x
  rcases x with r | g | u
  · simp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl]
    show (c.addHyperplane v o).chern p.1.1.2 _ ((some r).map Fin.castSucc) = _
    erw [chern_addHyperplane]
    simp only [Fin.snoc_castSucc]
    rfl
  · rfl
  · exact c.root_addHyperplane arr v o p p.2

theorem pinned_addHyperplane : (c.addHyperplane v o).pinned (c.hyperArrows arr v o) p =
    c.pinned arr (c.hyperPointEquiv arr v o p).1 := by
  simp only [pinned]
  refine prod_congr rfl fun g _ => ?_
  congr 1
  · rcases c.pin g with _ | r
    · rfl
    · simp only [Option.map_some]
      erw [kernel_addHyperplane]
      simp only [Fin.snoc_castSucc]
      rfl
  · rcases c.pinRest g with _ | r
    · rfl
    · simp only [Option.map_some]
      erw [kernel_addHyperplane]
      simp only [Fin.snoc_castSucc]
      rfl

theorem tangent_addHyperplane : (c.addHyperplane v o).tangent (c.hyperArrows arr v o) p =
    (∏ a ∈ (c.upSet (c.hyperPointEquiv arr v o p).1.1.1.2 v o).erase (p.1.1.2 (Fin.last _)),
        (c.coord k (p.1.1.2 (Fin.last _)) - c.coord k a)) *
      c.tangent arr (c.hyperPointEquiv arr v o p).1 := by
  simp only [tangent, Fin.prod_univ_castSucc]
  erw [kernel_addHyperplane_last]
  simp only [Fin.snoc_last, lowSet, sdiff_empty]
  have h : ∀ r : Fin c.numNodes, (c.addHyperplane v o).kernel p.1.1.2 r.castSucc \
      (c.addHyperplane v o).lowSet p.1.1.2 ((c.addHyperplane v o).low r.castSucc) =
        c.kernel (Fin.init p.1.1.2) r \ c.lowSet (Fin.init p.1.1.2) (c.low r) := fun r => by
    simp only [Fin.snoc_castSucc]
    erw [kernel_addHyperplane, lowSet_addHyperplane]
  simp only [Fin.snoc_castSucc, root_addHyperplane] at h ⊢
  simp only [hyperPointEquiv, Equiv.coe_fn_mk, Fin.init] at h ⊢
  simp only [lowSet] at h
  simp only [h, coord]
  ring_nf

theorem value_hyperClass (hc : c.IsValid) (ho : c.IsChainEnd v o) :
    (c.addHyperplane v o).value (c.hyperArrows arr v o) p (c.hyperClass v o) =
      c.coord k (p.1.1.2 (Fin.last _)) +
        c.chern (c.hyperPointEquiv arr v o p).1.1.1.2 v o := by
  have hp : p.1.1.2 (Fin.last _) ∈ c.upSet (Fin.init p.1.1.2) v o :=
    (c.hyperPointEquiv arr v o p).2.2
  have hsub : c.upSet (Fin.init p.1.1.2) v o ⊆ c.blockSet v :=
    upSet_subset_blockSet hc _ ho.block_eq
  rw [value, MvPolynomial.aeval_X]
  simp only [Sum.elim_inl, Fin.snoc_last, chern, upSet]
  erw [kernel_addHyperplane_last]
  show ∑ x ∈ c.blockSet v \ (c.upSet (Fin.init p.1.1.2) v o).erase (p.1.1.2 (Fin.last _)),
      MvPolynomial.X (Sum.inl x) = _
  rw [sdiff_erase (show p.1.1.2 (Fin.last _) ∈ c.blockSet v from hsub hp),
    sum_insert (fun hm => (mem_sdiff.1 hm).2 hp)]
  rfl

variable {c arr v o} (h : c.IsValidWith arr) (ho : c.IsChainEnd v o)

include h ho

/-- The localisation sum of a power of the new class times an old class. -/
theorem IsValidWith.localSum_hyperGen_mul (f : MvPolynomial c.Gen ℝ) (l : ℕ) :
    (c.addHyperplane v o).localSum (c.hyperArrows arr v o)
        (c.hyperGen v o f * c.hyperClass v o ^ l) =
      ∑ q : c.Point arr, c.toScalar k (c.value arr q f * c.pinned arr q) /
          c.toScalar k (c.tangent arr q) *
        ∑ b ∈ c.upSet q.1.1.2 v o,
          (c.toScalar k (c.coord k b) + c.toScalar k (c.chern q.1.1.2 v o)) ^ l /
            c.toScalar k (∏ a ∈ (c.upSet q.1.1.2 v o).erase b, (c.coord k b - c.coord k a)) := by
  rw [localSum, ← (c.hyperPointEquiv arr v o).symm.sum_comp, Fintype.sum_sigma]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum, ← sum_coe_sort (c.upSet q.1.1.2 v o)]
  refine sum_congr rfl fun b _ => ?_
  rw [map_mul, map_mul ((c.addHyperplane v o).value _ _), map_pow, value_hyperGen,
    value_hyperClass c arr v o _ h.valid ho, pinned_addHyperplane, tangent_addHyperplane]
  simp only [Equiv.apply_symm_apply]
  rw [show ((c.hyperPointEquiv arr v o).symm ⟨q, b⟩).1.1.2 (Fin.last _) = (b : X) from
    Fin.snoc_last (α := fun _ => X) _ _]
  simp only [map_mul, map_pow, map_add, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The top power of the new class pushes forward to one. -/
theorem IsValidWith.degree_hyperGen_mul (f : MvPolynomial c.Gen ℝ) {l : ℕ}
    (hl : l + (o.map c.codim).getD 0 + 1 = #(c.blockSet v)) :
    (c.addHyperplane v o).degree (c.hyperArrows arr v o) (c.hyperGen v o f * c.hyperClass v o ^ l) =
      c.degree arr f := by
  refine degree_eq_of_localSum_eq (c := c.addHyperplane v o) (c' := c) ?_
  rw [h.localSum_hyperGen_mul ho]
  refine sum_congr rfl fun q _ => ?_
  have hcard : #(c.upSet q.1.1.2 v o) = l + 1 := by
    have := ho.card_upSet h.valid q.1.2.2.1
    omega
  set P : Polynomial (c.Scalar k) :=
    (Polynomial.X + Polynomial.C (c.toScalar k (c.chern q.1.1.2 v o))) ^ l with hPdef
  have hdeg : P.natDegree = l := by
    rw [hPdef, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  have hsum := sum_eval_monic_div_prod_sub (k := k) (c := c) (s := c.upSet q.1.1.2 v o) (P := P)
    ((Polynomial.monic_X_add_C _).pow l) (by omega)
  rw [if_pos (by omega)] at hsum
  simp only [P, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    at hsum
  erw [hsum]
  exact mul_one _

omit ho in
/-- Classes orthogonal to everything stay so after a weight by an expression. -/
theorem IsValidWith.exists_weighted_sum_eq {F : c.Choice → MvPolynomial (c.Param k) ℝ}
    (hF : F ∈ c.exprs k c.numNodes) {f : MvPolynomial c.Gen ℝ} (hf : f ∈ c.radical arr) :
    ∃ P : MvPolynomial (c.Param k) ℝ, c.toScalar k P =
        ∑ q : c.Point arr, c.toScalar k (c.value arr q f * F q.1.1 * c.pinned arr q) /
          c.toScalar k (c.tangent arr q) ∧
      MvPolynomial.constantCoeff P = 0 := by
  let Good : (c.Choice → MvPolynomial (c.Param k) ℝ) → Prop := fun G =>
    ∀ f ∈ c.radical arr, ∃ P : MvPolynomial (c.Param k) ℝ, c.toScalar k P =
        ∑ q : c.Point arr, c.toScalar k (c.value arr q f * G q.1.1 * c.pinned arr q) /
          c.toScalar k (c.tangent arr q) ∧
      MvPolynomial.constantCoeff P = 0
  have hone : Good 1 := fun f hf => by
    obtain ⟨P, hP⟩ := h.exists_localSum_eq f
    refine ⟨P, by simp only [Pi.one_apply, mul_one]; exact hP.symm, ?_⟩
    rw [← degree_eq hP, ← mul_one f, h.mem_radical_iff.1 hf]
  have hgen : ∀ (x : c.Gen) (G : c.Choice → MvPolynomial (c.Param k) ℝ)
      (T : c.Choice → MvPolynomial (c.Param k) ℝ),
      (∀ q : c.Point arr, T q.1.1 = c.value arr q (MvPolynomial.X x)) → Good G → Good (T * G) :=
    fun x G T hT hG f hf => by
      obtain ⟨P, hP, hP0⟩ := hG (f * MvPolynomial.X x) (Ideal.mul_mem_right _ _ hf)
      refine ⟨P, hP.trans (sum_congr rfl fun q _ => ?_), hP0⟩
      rw [map_mul (c.value arr q), Pi.mul_apply, hT, mul_assoc (c.value arr q f)]
  suffices hmain : ∀ G, Good G → Good (F * G) by simpa using hmain 1 hone f hf
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    intro G hG
    rcases hF with ⟨s, -, rfl⟩ | ⟨g, rfl⟩
    · exact hgen (Sum.inl s) G _ (fun q => by simp [value]) hG
    · intro f hf
      cases hd : c.isDual g with
      | true =>
        exact hgen (Sum.inr (Sum.inl g)) G _ (fun q => by simp [value, hd]) hG f hf
      | false =>
        obtain ⟨P, hP, hP0⟩ := hgen (Sum.inr (Sum.inl g)) G (fun d => -c.coord k (d.1 g))
          (fun q => by simp [value, hd]) hG f hf
        refine ⟨-P, ?_, by rw [map_neg, hP0, neg_zero]⟩
        rw [map_neg, hP, ← sum_neg_distrib]
        refine sum_congr rfl fun q _ => ?_
        simp only [Pi.mul_apply, map_mul, map_neg]
        ring
  | algebraMap a =>
    intro G hG f hf
    obtain ⟨P, hP, hP0⟩ := hG f hf
    refine ⟨a * P, ?_, by rw [map_mul, hP0, mul_zero]⟩
    rw [map_mul, hP, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    simp only [Pi.mul_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      map_mul]
    ring
  | add F F' _ _ hF hF' =>
    intro G hG f hf
    obtain ⟨P, hP, hP0⟩ := hF G hG f hf
    obtain ⟨P', hP', hP0'⟩ := hF' G hG f hf
    refine ⟨P + P', ?_, by rw [map_add, hP0, hP0', add_zero]⟩
    rw [map_add, hP, hP', ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp only [Pi.add_apply, Pi.mul_apply, map_mul, map_add]
    ring
  | mul F F' _ _ hF hF' =>
    intro G hG
    rw [mul_assoc]
    exact hF _ (hF' G hG)

/-- The monic polynomial with the kernel of the end of the chain as roots. -/
theorem IsValidWith.exists_endPoly {p₀ : Fin c.numNodes → X} (hp₀ : c.IsPick p₀) :
    ∃ T : (c.exprs k c.numNodes)[X], T.Monic ∧ ∀ d : c.Choice, c.IsPick d.2 →
      T.map (c.evalAt k _ d).toRingHom = Lagrange.nodal (c.upSet d.2 v o) (c.coord k) := by
  cases o with
  | none =>
    exact ⟨Lagrange.nodal (c.blockSet v) fun x => algebraMap _ _ (c.coord k x),
      Lagrange.nodal_monic, fun d _ => by simp [Lagrange.nodal, Polynomial.map_prod, upSet]⟩
  | some s =>
    obtain ⟨N, hN, hNd⟩ := h.valid.exists_kernelPoly hp₀ (k := k) s
    refine ⟨N.map (Subalgebra.inclusion (exprs_mono (Nat.succ_le_of_lt s.isLt))).toRingHom,
      hN.map _, fun d hd => ?_⟩
    rw [Polynomial.map_map]
    exact hNd d fun r _ => hd r

/-- Classes orthogonal to everything map to such classes. -/
theorem IsValidWith.radical_le_comap_hyperGen :
    c.radical arr ≤ ((c.addHyperplane v o).radical (c.hyperArrows arr v o)).comap
      (c.hyperGen v o) := by
  intro f hf
  rw [Ideal.mem_comap, (h.addHyperplane ho).mem_radical_iff]
  intro G
  induction G using MvPolynomial.induction_on' with
  | add G G' hG hG' => rw [mul_add, (h.addHyperplane ho).degree_add, hG, hG', add_zero]
  | monomial s a =>
    have hsplit : ∀ s' : (c.addHyperplane v o).Gen →₀ ℕ, ∃ (g : MvPolynomial c.Gen ℝ) (l : ℕ),
        MvPolynomial.monomial s' a = c.hyperGen v o g * c.hyperClass v o ^ l := by
      intro s'
      induction s' using Finsupp.induction with
      | zero => exact ⟨MvPolynomial.C a, 0, by simp [hyperGen]⟩
      | single_add x n s' _ _ ih =>
        obtain ⟨g, l, hg⟩ := ih
        rw [MvPolynomial.monomial_single_add, hg]
        rcases x with r | y
        · induction r using Fin.lastCases with
          | last => exact ⟨g, n + l, by rw [pow_add]; ring⟩
          | cast r =>
            refine ⟨MvPolynomial.X (Sum.inl r) ^ n * g, l, ?_⟩
            simp only [hyperGen, map_mul, map_pow, MvPolynomial.rename_X, Sum.map_inl]
            ring
        · refine ⟨MvPolynomial.X (Sum.inr y) ^ n * g, l, ?_⟩
          simp only [hyperGen, map_mul, map_pow, MvPolynomial.rename_X, Sum.map_inr, id_eq]
          ring
    obtain ⟨g, l, hg⟩ := hsplit s
    rw [hg, ← mul_assoc, ← map_mul]
    rcases isEmpty_or_nonempty (c.Point arr) with hp | ⟨⟨q₀⟩⟩
    · refine degree_eq_zero_of_localSum_eq_zero ?_
      rw [h.localSum_hyperGen_mul ho]
      simp
    have hp₀ : c.IsPick q₀.1.1.2 := q₀.1.2.2.1
    obtain ⟨T, hT, hTd⟩ := h.exists_endPoly ho hp₀
    let a₀ : c.exprs k c.numNodes :=
      ⟨_, chern_mem_exprs (o := o) v fun s hs => ⟨s.isLt, ho.block_eq s hs⟩⟩
    let P : (c.exprs k c.numNodes)[X] := (Polynomial.X + Polynomial.C a₀) ^ l
    obtain ⟨Q, hQ, hQ0⟩ := h.exists_weighted_sum_eq
      ((P %ₘ T).coeff (T.natDegree - 1)).2 (f := f * g) (Ideal.mul_mem_right _ _ hf)
    refine (degree_eq_constantCoeff (c := c.addHyperplane v o) (P := Q) ?_).trans hQ0
    rw [h.localSum_hyperGen_mul ho]
    refine Eq.trans (sum_congr rfl fun q _ => ?_) hQ.symm
    have hd := hTd q.1.1 q.1.2.2.1
    have hdeg : T.natDegree = #(c.upSet q.1.1.2 v o) := by
      rw [← hT.natDegree_map (c.evalAt k _ q.1.1).toRingHom, hd, Lagrange.natDegree_nodal]
    have hv : Set.InjOn (fun x => c.toScalar k (c.coord k x)) (c.upSet q.1.1.2 v o) :=
      (injective_coord (IsFractionRing.injective _ _)).injOn
    have hN : T.map ((c.toScalar k).comp (c.evalAt k _ q.1.1).toRingHom) =
        Lagrange.nodal (c.upSet q.1.1.2 v o) fun x => c.toScalar k (c.coord k x) := by
      rw [← Polynomial.map_map, hd]
      simp [Lagrange.nodal, Polynomial.map_prod]
    have key := QuantumGroup.Positivity.sum_eval_map_div_prod_sub
      ((c.toScalar k).comp (c.evalAt k _ q.1.1).toRingHom) hv hT hN P
    rw [hdeg]
    have key' : ∑ b ∈ c.upSet q.1.1.2 v o,
        (c.toScalar k (c.coord k b) + c.toScalar k (c.chern q.1.1.2 v o)) ^ l /
          c.toScalar k (∏ a ∈ (c.upSet q.1.1.2 v o).erase b, (c.coord k b - c.coord k a)) =
        c.toScalar k (c.evalAt k _ q.1.1 ((P %ₘ T).coeff (#(c.upSet q.1.1.2 v o) - 1))) := by
      refine Eq.trans (sum_congr rfl fun b _ => ?_) key
      simp [P, a₀, evalAt_apply, map_prod]
    erw [key']
    simp only [map_mul, evalAt_apply]
    ring

omit h ho in
/-- The dimension of the configuration with a hyperplane appended. -/
theorem dimension_addHyperplane {l : ℕ}
    (hl : l + (o.map c.codim).getD 0 + 1 = #(c.blockSet v)) :
    (c.addHyperplane v o).dimension (c.hyperArrows arr v o) = c.dimension arr + l := by
  have hcd : ∀ p : Option (Fin c.numNodes),
      (p.map Fin.castSucc).map (c.addHyperplane v o).codim = p.map c.codim := fun p => by
    cases p <;> simp
  simp only [dimension, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, hcd, Option.map_none, Option.getD_none]
  have hb : (c.addHyperplane v o).blockSet = c.blockSet := rfl
  simp only [hb]
  have : (#(c.blockSet v) : ℤ) = l + ((o.map c.codim).getD 0 : ℕ) + 1 := by omega
  rw [this]
  have he : Fintype.card ((c.addHyperplane v o).Entry (c.hyperArrows arr v o)) =
      Fintype.card (c.Entry arr) := rfl
  rw [he]
  ring

end HodgeRiemann.Configuration
