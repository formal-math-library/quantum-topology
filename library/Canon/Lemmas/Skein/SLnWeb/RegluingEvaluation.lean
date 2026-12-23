import Canon.Lemmas.Skein.SLnWeb.Evaluation
import Canon.Lemmas.Skein.GraphRegluing

/-!
# The value of a reglued graph

When a graph is obtained from another one by removing vertices and joining edges, its value at a
representation is computed on the old graph: the tensors at the removed vertices are replaced by
the condition that the indices at the ends that are joined agree. The proof factors the element of
every old edge through the potential of the new edge or loop on which it lies; at a joint the two
factors cancel, except at the one joint at the base point of a new loop, where they give the
element of the loop and so a trace.

## Main results

* `Skein.SLnWeb.regluingSuccEquiv`: the ends at removed vertices are paired by the joining.
* `Skein.SLnWeb.evalMap_regluing`: the value of a reglued graph.
-/

universe u v w

open unitInterval
open scoped MatrixGroups

noncomputable section

namespace Skein.SLnWeb

open SikoraGraph Matrix

variable {B D : SikoraGraph} {del : Set B.V} {J : B.E → B.E → Prop} (R : Regluing B D del J)

include R in
/-- An edge that is continued by another ends at a removed vertex. -/
theorem regluing_tgt_mem {e e' : B.E} (h : J e e') : B.tgt e ∈ del := by
  by_contra hd
  obtain ⟨a, ha, h1, -⟩ := R.tgt e hd
  obtain ⟨-, h' | ⟨hr, -⟩⟩ := R.join e e' h
  · exact R.param_zero_ne_one e' (h'.symm.trans h1)
  · rw [ha] at hr
    exact Bool.false_ne_true hr

include R in
/-- An edge that continues another begins at a removed vertex. -/
theorem regluing_src_mem {e e' : B.E} (h : J e e') : B.src e' ∈ del := by
  by_contra hd
  obtain ⟨a, ha, h0, -⟩ := R.src e' hd
  obtain ⟨hs, h' | ⟨hr, -⟩⟩ := R.join e e' h
  · exact R.param_one_ne_zero e (h'.trans h0)
  · rw [hs, ha] at hr
    exact Bool.false_ne_true hr

include R in
/-- An edge is continued by at most one edge. -/
theorem regluing_succ_unique {e e' e'' : B.E} (h : J e e') (h' : J e e'') : e' = e'' := by
  obtain ⟨hs, hp⟩ := R.join e e' h
  obtain ⟨hs', hp'⟩ := R.join e e'' h'
  refine R.eq_of_param_zero_eq (hs.symm.trans hs') ?_
  rcases hp with hp | ⟨-, h1, h0⟩ <;> rcases hp' with hp' | ⟨-, h1', h0'⟩
  · exact hp.symm.trans hp'
  · exact absurd (hp.symm.trans h1') (R.param_zero_ne_one e')
  · exact absurd (hp'.symm.trans h1) (R.param_zero_ne_one e'')
  · exact h0.trans h0'.symm

include R in
/-- An edge continues at most one edge. -/
theorem regluing_pred_unique {e e' e'' : B.E} (h : J e' e) (h' : J e'' e) : e' = e'' := by
  obtain ⟨hs, hp⟩ := R.join e' e h
  obtain ⟨hs', hp'⟩ := R.join e'' e h'
  refine R.eq_of_param_one_eq (hs.trans hs'.symm) ?_
  rcases hp with hp | ⟨-, h1, h0⟩ <;> rcases hp' with hp' | ⟨-, h1', h0'⟩
  · exact hp.trans hp'.symm
  · exact absurd (hp.trans h0') (R.param_one_ne_zero e')
  · exact absurd (hp'.trans h0) (R.param_one_ne_zero e'')
  · exact h1.trans h1'.symm

/-- The edges that end at removed vertices correspond to those that begin there, an edge to the
one that continues it. -/
def regluingSuccEquiv : {e // B.tgt e ∈ del} ≃ {e // B.src e ∈ del} :=
  Equiv.ofBijective (fun e => ⟨(R.succ e.1 e.2).choose,
      regluing_src_mem R (R.succ e.1 e.2).choose_spec⟩)
    ⟨fun e e' he => Subtype.ext <| regluing_pred_unique R
        (R.succ e.1 e.2).choose_spec (by
          have h : (R.succ e.1 e.2).choose = (R.succ e'.1 e'.2).choose := congrArg Subtype.val he
          rw [h]
          exact (R.succ e'.1 e'.2).choose_spec),
      fun e => ⟨⟨(R.pred e.1 e.2).choose, regluing_tgt_mem R (R.pred e.1 e.2).choose_spec⟩,
        Subtype.ext <| regluing_succ_unique R (R.succ (R.pred e.1 e.2).choose
          (regluing_tgt_mem R (R.pred e.1 e.2).choose_spec)).choose_spec
          (R.pred e.1 e.2).choose_spec⟩⟩

/-- The successor of an edge continues it. -/
theorem regluingSuccEquiv_spec (e : {e // B.tgt e ∈ del}) :
    J e.1 (regluingSuccEquiv R e).1 := by
  simp only [regluingSuccEquiv]
  exact (R.succ e.1 e.2).choose_spec

/-- The condition that joined ends have equal indices, as a product of deltas. -/
theorem ite_joins_eq_prod {K : Type v} [CommRing K] {n : ℕ} [Fintype {e // B.tgt e ∈ del}]
    (f : B.E × Bool → Fin n) [Decidable (∀ e e', J e e' → f (e, true) = f (e', false))] :
    (if ∀ e e', J e e' → f (e, true) = f (e', false) then (1 : K) else 0) =
      ∏ p : {e // B.tgt e ∈ del},
        if f (p.1, true) = f ((regluingSuccEquiv R p).1, false) then (1 : K) else 0 := by
  split_ifs with h
  · exact (Finset.prod_eq_one fun p _ => if_pos (h _ _ (regluingSuccEquiv_spec R p))).symm
  · push Not at h
    obtain ⟨e, e', hJ, hne⟩ := h
    refine (Finset.prod_eq_zero (Finset.mem_univ ⟨e, regluing_tgt_mem R hJ⟩) (if_neg ?_)).symm
    rw [regluing_succ_unique R (regluingSuccEquiv_spec R ⟨e, _⟩) hJ]
    exact hne

section Kept

variable {n : ℕ} (hB : B.IsGn n) (hD : D.IsGn n)

/-- The ends of the edges of the reglued graph correspond to the ends of the old edges at the
vertices that are not removed, with the same vertex and the same number. -/
def keptEnds : D.E × Bool ≃ {h : B.E × Bool // B.vertexOf h ∉ del} :=
  ((endEquiv D hD).symm.trans (Equiv.prodCongr R.vert (Equiv.refl (Fin n)))).trans
    { toFun := fun x => ⟨endEquiv B hB (x.1.1, x.2), by
        rw [vertexOf_endEquiv]; exact x.1.2⟩
      invFun := fun h => (⟨((endEquiv B hB).symm h.1).1, by
          have := vertexOf_endEquiv B hB ((endEquiv B hB).symm h.1).1
            ((endEquiv B hB).symm h.1).2
          rw [Prod.mk.eta, Equiv.apply_symm_apply] at this
          rw [← this]
          exact h.2⟩, ((endEquiv B hB).symm h.1).2)
      left_inv := fun x => by simp
      right_inv := fun h => by simp }

/-- The correspondence of ends respects vertices and numbers. -/
theorem keptEnds_endEquiv (w : D.V) (k : Fin n) :
    (keptEnds R hB hD (endEquiv D hD (w, k))).1 = endEquiv B hB ((R.vert w).1, k) := by
  simp [keptEnds]

/-- The old end that corresponds to an end of a new edge lies on that edge, at the same side. -/
theorem strand_keptEnds (a : D.E) (b : Bool) :
    R.strand (keptEnds R hB hD (a, b)).1.1 = .inl a ∧ (keptEnds R hB hD (a, b)).1.2 = b ∧
      R.param (keptEnds R hB hD (a, b)).1.1 (if b then 1 else 0) = if b then 1 else 0 := by
  obtain ⟨⟨w, k⟩, hwk⟩ := (endEquiv D hD).surjective (a, b)
  have hh : (keptEnds R hB hD (a, b)).1 = endEquiv B hB ((R.vert w).1, k) := by
    rw [← hwk, keptEnds_endEquiv]
  rw [hh]
  have hv := vertexOf_endEquiv B hB (R.vert w).1 k
  have hi := incidenceIndex_endEquiv B hB (R.vert w).1 k
  rcases he : endEquiv B hB ((R.vert w).1, k) with ⟨e, b'⟩
  rw [he] at hv hi
  have hdel : B.vertexOf (e, b') ∉ del := hv ▸ (R.vert w).2
  cases b'
  · obtain ⟨a', ha', h0, hva, hia⟩ := R.src e hdel
    have : (a, b) = (a', false) := by
      rw [← hwk]
      exact endEquiv_eq D hD (R.vert.injective (Subtype.ext (hva.trans hv))) (hia.trans hi)
    obtain ⟨rfl, rfl⟩ : a = a' ∧ b = false := ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    exact ⟨ha', rfl, h0⟩
  · obtain ⟨a', ha', h1, hva, hia⟩ := R.tgt e hdel
    have : (a, b) = (a', true) := by
      rw [← hwk]
      exact endEquiv_eq D hD (R.vert.injective (Subtype.ext (hva.trans hv))) (hia.trans hi)
    obtain ⟨rfl, rfl⟩ : a = a' ∧ b = true := ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    exact ⟨ha', rfl, h1⟩

end Kept

/-- Two colourings of the old edges by the colours of the new edge or loop: if the colour is the
same across every joint away from the base points of the new loops, it is that of the first edge
of each new edge or loop. -/
theorem eq_of_joins {α : Type w} (k : B.E → α)
    (hk : ∀ e e', J e e' → R.param e' 0 ≠ 0 → k e = k e') {e e' : B.E}
    (h : R.strand e = R.strand e') : k e = k e' := by
  have hfirst : ∀ e : B.E, ∃ e₀, R.strand e₀ = R.strand e ∧ R.param e₀ 0 = 0 ∧ k e = k e₀ := by
    intro e
    have hwf : WellFounded fun e' e : B.E => R.param e' 0 < R.param e 0 :=
      @Finite.wellFounded_of_trans_of_irrefl _ _ _ ⟨fun _ _ _ => lt_trans⟩
        ⟨fun _ => lt_irrefl _⟩
    induction e using hwf.induction with
    | _ e ih =>
      by_cases h0 : R.param e 0 = 0
      · exact ⟨e, rfl, h0, rfl⟩
      have hdel : B.src e ∈ del := by
        by_contra hd
        obtain ⟨_, -, h', -⟩ := R.src e hd
        exact h0 h'
      obtain ⟨p, hp⟩ := R.pred e hdel
      obtain ⟨hs, h' | ⟨-, -, h'⟩⟩ := R.join p e hp
      · obtain ⟨e₀, hs₀, h₀, hk₀⟩ := ih p (h' ▸ R.param_zero_lt_one p)
        exact ⟨e₀, hs₀.trans hs, h₀, (hk p e hp h0).symm.trans hk₀⟩
      · exact absurd h' h0
  obtain ⟨e₁, hs₁, h₁, hk₁⟩ := hfirst e
  obtain ⟨e₂, hs₂, h₂, hk₂⟩ := hfirst e'
  rw [hk₁, hk₂, R.eq_of_param_zero_eq (hs₁.trans (h.trans hs₂.symm)) (h₁.trans h₂.symm)]

section Value

variable {K : Type v} [CommRing K] {n : ℕ} {X : Type u} [TopologicalSpace X] {x₀ : X}
  (c : ∀ x : X, Path.Homotopic.Quotient x₀ x)

/-- The curve in the reglued graph of an old edge. -/
def oldCurve (m : C(D.Realization, X)) (e : B.E) : C(I, X) :=
  (cell m (R.strand e)).comp ⟨R.param e, R.cont e⟩

open scoped Classical in
/-- **The value of a reglued graph** is the product of the traces of the old loops times the sum,
over the index assignments to the ends of the old edges whose values agree at the joined ends, of
the entries of the matrices of the old edges and of the tensors at the vertices that are not
removed. -/
theorem evalMap_regluing [Fintype B.E] [Fintype B.V] [Fintype B.L] (hB : B.IsGn n)
    (hD : D.IsGn n) (m : C(D.Realization, X))
    (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) :
    evalMap c D m ρ =
      (∏ l : B.L, (ρ (curveClass c (cell m (.inr (R.loop l)))) :
          Matrix (Fin n) (Fin n) K).trace) *
        ∑ f : B.E × Bool → Fin n,
          (∏ e, (ρ (curveClass c (oldCurve R m e)) : Matrix (Fin n) (Fin n) K)
            (f (e, false)) (f (e, true))) *
            ((∏ u : {u // u ∉ del}, B.vertexTensor K n u.1 f) *
              if ∀ e e', J e e' → f (e, true) = f (e', false) then 1 else 0) := by
  have := Fintype.ofFinite D.E
  have := Fintype.ofFinite D.V
  have := Fintype.ofFinite D.L
  let P := {e // B.tgt e ∈ del}
  let nx := regluingSuccEquiv R
  -- potentials along the new edges and loops
  let pot : D.E ⊕ D.L → I → SL(n, K) := fun a s => ρ (potential c (cell m a) s)
  let A : B.E → Matrix (Fin n) (Fin n) K := fun e => ((pot (R.strand e) (R.param e 0))⁻¹ : SL(n, K))
  let Bm : B.E → Matrix (Fin n) (Fin n) K := fun e => (pot (R.strand e) (R.param e 1) : SL(n, K))
  have hM : ∀ e, (ρ (curveClass c (oldCurve R m e)) : Matrix (Fin n) (Fin n) K) = A e * Bm e := by
    intro e
    rw [oldCurve, curveClass_comp, map_mul, map_inv, SpecialLinearGroup.coe_mul]
    rfl
  -- the factor of an end for a colouring `k` of the old edges
  let F : (B.E → Fin n) → B.E × Bool → Fin n → K := fun k h x =>
    bif h.2 then Bm h.1 (k h.1) x else A h.1 x (k h.1)
  let Cj : P → Matrix (Fin n) (Fin n) K := fun p => Bm p.1 * A (nx p).1
  let kept : B.E × Bool → Prop := fun h => B.vertexOf h ∉ del
  let ι := keptEnds R hB hD
  let Φ : (B.E → Fin n) → K := fun k => ∑ g : D.E × Bool → Fin n,
    (∏ h : D.E × Bool, F k (ι h).1 (g h)) * ∏ w, D.vertexTensor K n w g
  have step : ∀ k : B.E → Fin n,
      (∑ f : B.E × Bool → Fin n, (∏ h, F k h (f h)) *
        ((∏ u : {u // u ∉ del}, B.vertexTensor K n u.1 f) *
          if ∀ e e', J e e' → f (e, true) = f (e', false) then 1 else 0)) =
      Φ k * ∏ p, Cj p (k p.1) (k (nx p).1) := by
    intro k
    -- the ends at removed vertices
    let δ : P ⊕ P ≃ {h : B.E × Bool // ¬ kept h} :=
      { toFun := Sum.elim (fun p => ⟨(p.1, true), not_not.2 p.2⟩)
          fun p => ⟨((nx p).1, false), not_not.2 (nx p).2⟩
        invFun := fun h => if hb : h.1.2 = true
          then .inl ⟨h.1.1, by
            have := not_not.1 h.2
            rwa [show h.1 = (h.1.1, true) from Prod.ext rfl hb] at this⟩
          else .inr (nx.symm ⟨h.1.1, by
            have := not_not.1 h.2
            rwa [show h.1 = (h.1.1, false) from Prod.ext rfl (by simpa using hb)] at this⟩)
        left_inv := fun x => by rcases x with p | p <;> simp
        right_inv := fun h => by
          rcases h with ⟨⟨e, b⟩, he⟩
          cases b <;> simp }
    let Ω : (B.E × Bool → Fin n) ≃ (D.E × Bool → Fin n) × (P ⊕ P → Fin n) :=
      (Equiv.piEquivPiSubtypeProd kept fun _ => Fin n).trans
        (Equiv.prodCongr (Equiv.arrowCongr ι.symm (Equiv.refl _))
          (Equiv.arrowCongr δ.symm (Equiv.refl _)))
    have hΩk : ∀ (f : B.E × Bool → Fin n) h, (Ω f).1 h = f (ι h).1 := fun f h => rfl
    have hΩd : ∀ (f : B.E × Bool → Fin n) h, (Ω f).2 h = f (δ h).1 := fun f h => rfl
    rw [show Φ k * ∏ p, Cj p (k p.1) (k (nx p).1) = ∑ x : (D.E × Bool → Fin n) × (P ⊕ P → Fin n),
      ((∏ h : D.E × Bool, F k (ι h).1 (x.1 h)) * ∏ w, D.vertexTensor K n w x.1) *
        ∏ p : P, (Bm p.1 (k p.1) (x.2 (.inl p)) * A (nx p).1 (x.2 (.inr p)) (k (nx p).1) *
          if x.2 (.inl p) = x.2 (.inr p) then 1 else 0) from ?_]
    · rw [← Ω.sum_comp]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hsplit : (∏ h, F k h (f h)) = (∏ h : D.E × Bool, F k (ι h).1 ((Ω f).1 h)) *
          ∏ p : P, (Bm p.1 (k p.1) ((Ω f).2 (.inl p)) *
            A (nx p).1 ((Ω f).2 (.inr p)) (k (nx p).1)) := by
        rw [← Fintype.prod_subtype_mul_prod_subtype kept fun h => F k h (f h), ← ι.prod_comp,
          ← δ.prod_comp, Fintype.prod_sum_type, Finset.prod_mul_distrib]
        rfl
      have hT : (∏ u : {u // u ∉ del}, B.vertexTensor K n u.1 f) =
          ∏ w, D.vertexTensor K n w (Ω f).1 := by
        rw [← R.vert.prod_comp]
        refine Finset.prod_congr rfl fun w _ => ?_
        rw [vertexTensor_eq B hB, vertexTensor_eq D hD]
        exact congrArg sgnTensor (funext fun i => by rw [hΩk, keptEnds_endEquiv])
      have hδ : (if ∀ e e', J e e' → f (e, true) = f (e', false) then (1 : K) else 0) =
          ∏ p : P, if (Ω f).2 (.inl p) = (Ω f).2 (.inr p) then 1 else 0 := ite_joins_eq_prod R f
      rw [hsplit, hT, hδ, Finset.prod_mul_distrib (f := fun p : P =>
        Bm p.1 (k p.1) ((Ω f).2 (.inl p)) * A (nx p).1 ((Ω f).2 (.inr p)) (k (nx p).1))]
      ring
    · rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      refine Eq.trans (congrArg _ ?_) (Finset.mul_sum _ _ _)
      rw [← (Equiv.sumArrowEquivProdArrow P P (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl,
        Equiv.sumArrowEquivProdArrow_symm_apply_inr, Cj, Matrix.mul_apply, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        obtain ⟨p, hp⟩ := Function.ne_iff.1 hy
        exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [Ne.symm hp])
      · simp
  -- colourings of the old edges come from colourings of the new edges and new loops
  let NL := {l : D.L // l ∉ Set.range R.loop}
  let str : B.E → D.E ⊕ NL := fun e =>
    match h : R.strand e with
    | .inl a => .inl a
    | .inr l => .inr ⟨l, fun ⟨l₀, hl⟩ => R.strand_ne e l₀ (h.trans (congrArg Sum.inr hl.symm))⟩
  have hstr : ∀ e, Sum.map id Subtype.val (str e) = R.strand e := by
    intro e
    simp only [str]
    split <;> simp_all
  have hinjmap : Function.Injective (Sum.map id Subtype.val : D.E ⊕ NL → D.E ⊕ D.L) :=
    Function.injective_id.sumMap Subtype.val_injective
  have hsurj : Function.Surjective str := by
    intro a
    rcases R.cover (Sum.map id Subtype.val a) 0 with ⟨e, t, he, -⟩ | ⟨l₀, hl⟩
    · exact ⟨e, hinjmap ((hstr e).trans he)⟩
    · rcases a with a | l
      · exact absurd hl Sum.inl_ne_inr
      · exact absurd ⟨l₀, (Sum.inr_injective hl).symm⟩ l.2
  let M' : D.E ⊕ D.L → Matrix (Fin n) (Fin n) K := fun a =>
    (ρ (curveClass c (cell m a)) : Matrix (Fin n) (Fin n) K)
  have hA0 : ∀ e, R.param e 0 = 0 → A e = 1 := fun e he => by
    simp only [A, pot, he, potential_zero, map_one, inv_one, SpecialLinearGroup.coe_one]
  have hB1 : ∀ e, R.param e 1 = 1 → Bm e = M' (R.strand e) := fun e he => by
    simp only [Bm, pot, M', he, potential_one]
  have hC : ∀ p : P, R.param (nx p).1 0 ≠ 0 → Cj p = 1 := fun p hp => by
    obtain ⟨hs, h | ⟨-, -, h⟩⟩ := R.join _ _ (regluingSuccEquiv_spec R p)
    · simp only [Cj, A, Bm, nx, ← hs, ← h]
      rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
    · exact absurd h hp
  have hC0 : ∀ p : P, R.param (nx p).1 0 = 0 →
      (R.strand p.1).isRight ∧ R.param p.1 1 = 1 ∧ Cj p = M' (R.strand p.1) := fun p hp => by
    obtain ⟨hs, h | ⟨hr, h1, -⟩⟩ := R.join _ _ (regluingSuccEquiv_spec R p)
    · exact absurd (h.trans hp) (R.param_one_ne_zero p.1)
    · exact ⟨hr, h1, by simp only [Cj, hA0 _ hp, hB1 _ h1, mul_one]⟩
  have hval : ∀ d : D.E ⊕ NL → Fin n,
      Φ (d ∘ str) * ∏ p, Cj p (d (str p.1)) (d (str (nx p).1)) =
        (∑ g : D.E × Bool → Fin n,
          (∏ a, (1 : Matrix _ _ K) (g (a, false)) (d (.inl a)) *
            M' (.inl a) (d (.inl a)) (g (a, true))) * ∏ w, D.vertexTensor K n w g) *
          ∏ l : NL, M' (.inr l.1) (d (.inr l)) (d (.inr l)) := by
    intro d
    congr 1
    · refine Finset.sum_congr rfl fun g _ => congrArg₂ (· * ·) ?_ rfl
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [Fintype.prod_bool, mul_comm]
      obtain ⟨hs0, hb0, hp0⟩ := strand_keptEnds R hB hD a false
      obtain ⟨hs1, hb1, hp1⟩ := strand_keptEnds R hB hD a true
      simp only [Bool.false_eq_true, ↓reduceIte] at hp0 hp1
      have e0 : str (ι (a, false)).1.1 = .inl a := hinjmap ((hstr _).trans hs0)
      have e1 : str (ι (a, true)).1.1 = .inl a := hinjmap ((hstr _).trans hs1)
      simp only [F, ι, hb0, hb1, cond_false, cond_true, Function.comp_apply, hA0 _ hp0,
        hB1 _ hp1, hs1]
      exact congrArg₂ (· * ·) (by rw [show str (keptEnds R hB hD (a, false)).1.1 = _ from e0])
        (by rw [show str (keptEnds R hB hD (a, true)).1.1 = _ from e1])
    · have hsn : ∀ p : P, str (nx p).1 = str p.1 := fun p => hinjmap (by
        rw [hstr, hstr]
        exact ((R.join _ _ (regluingSuccEquiv_spec R p)).1).symm)
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun p : P => R.param (nx p).1 0 = 0)
        fun p => Cj p (d (str p.1)) (d (str (nx p).1))]
      rw [Finset.prod_eq_one (s := (Finset.univ : Finset {p : P // ¬ R.param (nx p).1 0 = 0}))
        fun p _ => by rw [hC _ p.2, hsn, Matrix.one_apply_eq], mul_one]
      let toLoop : {p : P // R.param (nx p).1 0 = 0} → NL := fun p =>
        match h : str p.1.1 with
        | .inr l => l
        | .inl a => absurd (hC0 p.1 p.2).1 (by rw [← hstr, h]; simp)
      have htoLoop : ∀ p, str p.1.1 = .inr (toLoop p) := by
        intro p
        simp only [toLoop]
        split
        · assumption
        · rename_i a h
          exact absurd (hC0 p.1 p.2).1 (by rw [← hstr, h]; simp)
      refine Fintype.prod_bijective toLoop ⟨fun p q hpq => ?_, fun l => ?_⟩ _ _ fun p => ?_
      · refine Subtype.ext (Subtype.ext (R.eq_of_param_one_eq ?_
          ((hC0 p.1 p.2).2.1.trans (hC0 q.1 q.2).2.1.symm)))
        rw [← hstr, ← hstr, htoLoop, htoLoop, hpq]
      · rcases R.cover (.inr l.1) 0 with ⟨e, t, he, ht⟩ | ⟨l₀, hl⟩
        · obtain rfl := eq_zero_of_strictMono (R.mono e) ht
          have hdel : B.src e ∈ del := by
            by_contra hd
            obtain ⟨a, ha, -⟩ := R.src e hd
            exact Sum.inl_ne_inr (ha.symm.trans he)
          obtain ⟨p, hp⟩ := nx.surjective ⟨e, hdel⟩
          have hpe : (nx p).1 = e := congrArg Subtype.val hp
          refine ⟨⟨p, by rw [hpe]; exact ht⟩, Sum.inr_injective (α := D.E) ?_⟩
          rw [← htoLoop, ← hsn, hpe]
          exact hinjmap ((hstr e).trans he)
        · exact absurd ⟨l₀, (Sum.inr_injective hl).symm⟩ l.2
      · rw [hsn, (hC0 p.1 p.2).2.2, htoLoop, ← hstr, htoLoop]
        rfl
  -- assembly
  have hsum : (∑ f : B.E × Bool → Fin n,
      (∏ e, (ρ (curveClass c (oldCurve R m e)) : Matrix (Fin n) (Fin n) K)
        (f (e, false)) (f (e, true))) *
        ((∏ u : {u // u ∉ del}, B.vertexTensor K n u.1 f) *
          if ∀ e e', J e e' → f (e, true) = f (e', false) then 1 else 0)) =
      (∏ l : NL, (M' (.inr l.1)).trace) * networkSum D fun a => M' (.inl a) := by
    have hexp : ∀ f : B.E × Bool → Fin n,
        (∏ e, (A e * Bm e) (f (e, false)) (f (e, true))) =
          ∑ k : B.E → Fin n, ∏ h, F k h (f h) := by
      intro f
      simp only [Matrix.mul_apply]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [Fintype.prod_bool, mul_comm]
      rfl
    simp only [hM, hexp, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [step]
    rw [← Fintype.sum_of_injective (fun d : D.E ⊕ NL → Fin n => d ∘ str)
      hsurj.injective_comp_right
      (fun d => Φ (d ∘ str) * ∏ p, Cj p (d (str p.1)) (d (str (nx p).1)))
      (fun k => Φ k * ∏ p, Cj p (k p.1) (k (nx p).1)) ?_ fun _ => rfl]
    · simp only [hval]
      let Pf : (D.E → Fin n) → K := fun x => ∑ g : D.E × Bool → Fin n,
        (∏ a, (1 : Matrix _ _ K) (g (a, false)) (x a) * M' (.inl a) (x a) (g (a, true))) *
          ∏ w, D.vertexTensor K n w g
      let Qf : (NL → Fin n) → K := fun y => ∏ l : NL, M' (.inr l.1) (y l) (y l)
      rw [← (Equiv.sumArrowEquivProdArrow D.E NL (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
      change ∑ x, ∑ y, Pf x * Qf y = _
      rw [← Fintype.sum_mul_sum, mul_comm]
      refine congrArg₂ (· * ·) ?_ ?_
      · exact (Fintype.prod_sum fun l : NL => fun i => M' (.inr l.1) i i).symm
      · rw [networkSum_eq, Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.sum_mul]
        refine congrArg (· * _) ?_
        rw [← Fintype.prod_sum fun (a : D.E) (i : Fin n) =>
          (1 : Matrix _ _ K) (g (a, false)) i * M' (.inl a) i (g (a, true))]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [← Matrix.mul_apply, one_mul]
    · intro k hk
      have : ∃ p : P, R.param (nx p).1 0 ≠ 0 ∧ k p.1 ≠ k (nx p).1 := by
        by_contra hne
        push Not at hne
        have hconst : ∀ e e', str e = str e' → k e = k e' := fun e e' he =>
          eq_of_joins R k (fun e₁ e₂ hJ h0 => by
            have hp := regluing_succ_unique R
              (regluingSuccEquiv_spec R ⟨e₁, regluing_tgt_mem R hJ⟩) hJ
            have := hne ⟨e₁, regluing_tgt_mem R hJ⟩ (by rw [hp]; exact h0)
            rwa [hp] at this) (by rw [← hstr, ← hstr, he])
        exact hk ⟨k ∘ Function.surjInv hsurj,
          funext fun e => hconst _ _ (Function.surjInv_eq hsurj (str e))⟩
      obtain ⟨p, hp, hne⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ p) (by rw [hC p hp, Matrix.one_apply_ne hne]),
        mul_zero]
  have hsplit : (∏ l : D.L, (M' (.inr l)).trace) =
      (∏ l : B.L, (M' (.inr (R.loop l))).trace) * ∏ l : NL, (M' (.inr l.1)).trace := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun l => l ∈ Set.range R.loop)
      fun l => (M' (.inr l)).trace]
    refine congrArg₂ (· * ·) ?_ rfl
    convert (Fintype.prod_equiv (Equiv.ofInjective _ R.loop_injective)
      (fun l => (M' (.inr (R.loop l))).trace)
      (fun l : {l // l ∈ Set.range R.loop} => (M' (.inr l.1)).trace) fun l => rfl).symm
  rw [hsum, evalMap, evalClasses, finprod_eq_prod_of_fintype, ← mul_assoc]
  exact congrArg (· * _) hsplit

end Value

end Skein.SLnWeb
