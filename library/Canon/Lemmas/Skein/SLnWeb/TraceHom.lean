import Canon.Lemmas.Skein.SLnWeb.RegluingEvaluation
import Canon.Lemmas.Skein.GraphSum
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The trace homomorphism of the skein algebra of graphs

The value of a graph in a space at a representation depends only on the class of the graph, is
multiplicative for disjoint sums, satisfies the skein relation at a source and a sink with the
same image and gives `n` on a constant loop. So it induces a homomorphism of algebras from the
skein algebra of graphs to the functions of the representation, with the trace functions as the
values at the loops; its values are regular and invariant under conjugation.

## Main results

* `Skein.SLnWeb.evalMap_union`, `Skein.SLnWeb.evalMap_skeinFamily`: the two relations.
* `Skein.SLnWeb.graphHom`: the homomorphism.
* `Skein.SLnWeb.graphHom_mem`, `Skein.SLnWeb.graphHom_conj`: the values are regular and invariant.
-/

universe u v

open unitInterval
open scoped MatrixGroups

noncomputable section

namespace Skein.SLnWeb

open SikoraGraph CellMap Matrix

variable {K : Type v} [CommRing K] {n : ℕ} {X : Type u} [TopologicalSpace X] {x₀ : X}
  (c : ∀ x : X, Path.Homotopic.Quotient x₀ x)

/-- The tensor at a vertex of the first summand of a disjoint sum reads only its own ends. -/
theorem vertexTensor_sum_inl {D D' : SikoraGraph} (hD : D.IsGn n) (hD' : D'.IsGn n) (u : D.V)
    (f : (D.sum D').E × Bool → Fin n) :
    (D.sum D').vertexTensor K n (Sum.inl u) f =
      D.vertexTensor K n u fun h => f (Sum.inl h.1, h.2) := by
  refine (vertexTensor_eq _ (hD.sum hD') _ f).trans ?_
  rw [vertexTensor_eq D hD]
  refine congrArg sgnTensor (funext fun k => congrArg f (endEquiv_eq _ (hD.sum hD') ?_ ?_))
  · have hu := vertexOf_endEquiv D hD u k
    rcases he : endEquiv D hD (u, k) with ⟨e, b⟩
    rw [he] at hu
    cases b <;> exact congrArg Sum.inl hu
  · exact incidenceIndex_endEquiv D hD u k

/-- The tensor at a vertex of the second summand of a disjoint sum reads only its own ends. -/
theorem vertexTensor_sum_inr {D D' : SikoraGraph} (hD : D.IsGn n) (hD' : D'.IsGn n) (u : D'.V)
    (f : (D.sum D').E × Bool → Fin n) :
    (D.sum D').vertexTensor K n (Sum.inr u) f =
      D'.vertexTensor K n u fun h => f (Sum.inr h.1, h.2) := by
  refine (vertexTensor_eq _ (hD.sum hD') _ f).trans ?_
  rw [vertexTensor_eq D' hD']
  refine congrArg sgnTensor (funext fun k => congrArg f (endEquiv_eq _ (hD.sum hD') ?_ ?_))
  · have hu := vertexOf_endEquiv D' hD' u k
    rcases he : endEquiv D' hD' (u, k) with ⟨e, b⟩
    rw [he] at hu
    cases b <;> exact congrArg Sum.inr hu
  · exact incidenceIndex_endEquiv D' hD' u k

/-- **The value is multiplicative for disjoint sums.** -/
theorem evalMap_union {f g h : GraphRep X n}
    (H : ((ofMap f.graph f.map).union (ofMap g.graph g.map)).IsRegluing ∅
      (fun _ _ => False) h.graph h.map) (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) :
    evalMap c h.graph h.map ρ = evalMap c f.graph f.map ρ * evalMap c g.graph g.map ρ := by
  classical
  obtain ⟨vert, strand, param, loop, hp, hl, hne, hcov, hinj, heqv, hjoin, hsrc, htgt, -,
    hme, hml⟩ := H
  let R : Regluing (f.graph.sum g.graph) h.graph ∅ (fun _ _ => False) :=
    ⟨vert, strand, param, loop, fun e => (hp e).1, fun e => (hp e).2, hl, hne, hcov, hinj, heqv,
      hjoin, hsrc, htgt, fun _ h => h.elim, fun _ h => h.elim⟩
  have := Fintype.ofFinite f.graph.E
  have := Fintype.ofFinite f.graph.V
  have := Fintype.ofFinite f.graph.L
  have := Fintype.ofFinite g.graph.E
  have := Fintype.ofFinite g.graph.V
  have := Fintype.ofFinite g.graph.L
  let : Fintype (f.graph.sum g.graph).E := inferInstanceAs (Fintype (f.graph.E ⊕ g.graph.E))
  let : Fintype (f.graph.sum g.graph).V := inferInstanceAs (Fintype (f.graph.V ⊕ g.graph.V))
  let : Fintype (f.graph.sum g.graph).L := inferInstanceAs (Fintype (f.graph.L ⊕ g.graph.L))
  rw [evalMap_regluing R c (f.isGn.sum g.isGn) h.isGn]
  have hcE : ∀ e, oldCurve R h.map e =
      Sum.elim (fun e => cell f.map (.inl e)) (fun e => cell g.map (.inl e)) e := by
    rintro (e | e) <;> exact ContinuousMap.ext fun t => hme _ t
  have hcL : ∀ l, cell h.map (.inr (R.loop l)) =
      Sum.elim (fun l => cell f.map (.inr l)) (fun l => cell g.map (.inr l)) l := by
    rintro (l | l) <;> exact ContinuousMap.ext fun t => hml _ t
  simp only [hcE, hcL, evalMap, evalClasses, networkSum_eq, finprod_eq_prod_of_fintype]
  rw [mul_mul_mul_comm]
  refine congrArg₂ (· * ·) (Fintype.prod_sum_type _) ?_
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_equiv ((Equiv.arrowCongr (Equiv.sumProdDistrib _ _ _) (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)) (fun _ => by simp) fun φ _ => ?_
  have hT : (∏ u : {u // u ∉ (∅ : Set (f.graph.sum g.graph).V)},
      (f.graph.sum g.graph).vertexTensor K n u.1 φ) =
      (∏ u, f.graph.vertexTensor K n u fun h => φ (Sum.inl h.1, h.2)) *
        ∏ u, g.graph.vertexTensor K n u fun h => φ (Sum.inr h.1, h.2) := by
    refine (Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun u => Set.notMem_empty u) _
      (fun u => (f.graph.sum g.graph).vertexTensor K n u φ) fun u => rfl).trans ?_
    exact (Fintype.prod_sum_type _).trans (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun u _ => vertexTensor_sum_inl f.isGn g.isGn u φ)
      (Finset.prod_congr rfl fun u _ => vertexTensor_sum_inr f.isGn g.isGn u φ))
  refine (congrArg₂ (· * ·) (Fintype.prod_sum_type _) ((congrArg₂ (· * ·)
    ((Finset.prod_congr (Finset.ext fun _ => by simp) fun _ _ => rfl).trans hT)
    (if_pos fun _ _ h => False.elim h)).trans (mul_one _))).trans ?_
  exact mul_mul_mul_comm _ _ _ _

/-- **The skein relation**: at a source and a sink with the same image the value of a graph is
the signed sum of the values of the graphs in which they are replaced by a coupon. -/
theorem evalMap_skeinFamily (F : SkeinFamily X n)
    (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) :
    evalMap c F.base.graph F.base.map ρ =
      ∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℤ) •
        evalMap c (F.term τ).graph (F.term τ).map ρ := by
  classical
  let B := F.base.graph
  have hB := F.base.isGn
  have := Fintype.ofFinite B.E
  have := Fintype.ofFinite B.V
  have := Fintype.ofFinite B.L
  let η := endEquiv B hB
  let M : B.E → Matrix (Fin n) (Fin n) K := fun e => ρ (curveClass c (cell F.base.map (.inl e)))
  -- the joining of the ends by a coupon
  have hJ : ∀ (τ : Equiv.Perm (Fin n)) (f : B.E × Bool → Fin n),
      (∀ e e', (ofMap B F.base.map).couponJoins n τ F.w F.v e e' →
        f (e, true) = f (e', false)) ↔ ∀ l, f (η (F.w, τ l)) = f (η (F.v, l)) := by
    intro τ f
    constructor
    · intro h l
      have h1 : η (F.v, l) = ((η (F.v, l)).1, true) :=
        Prod.ext rfl (snd_endEquiv_of_isSink B hB F.isSink l)
      have h2 : η (F.w, τ l) = ((η (F.w, τ l)).1, false) :=
        Prod.ext rfl (snd_endEquiv_of_isSource B hB F.isSource (τ l))
      rw [h1, h2]
      refine (h _ _ ⟨?_, ?_, l, ?_, ?_⟩).symm
      · exact (congrArg B.vertexOf h1).symm.trans (vertexOf_endEquiv B hB F.v l)
      · exact (congrArg B.vertexOf h2).symm.trans (vertexOf_endEquiv B hB F.w (τ l))
      · exact (congrArg B.incidenceIndex h1).symm.trans (incidenceIndex_endEquiv B hB F.v l)
      · exact (congrArg B.incidenceIndex h2).symm.trans (incidenceIndex_endEquiv B hB F.w (τ l))
    · rintro h e e' ⟨ht, hs, l, hi, hi'⟩
      have h1 : η (F.v, l) = (e, true) := endEquiv_eq B hB ht hi
      have h2 : η (F.w, τ l) = (e', false) := endEquiv_eq B hB hs hi'
      exact ((congrArg f h1).symm.trans (h l).symm).trans (congrArg f h2)
  have hterm : ∀ τ, evalMap c (F.term τ).graph (F.term τ).map ρ =
      (∏ l : B.L, (ρ (curveClass c (cell F.base.map (.inr l))) :
          Matrix (Fin n) (Fin n) K).trace) *
        ∑ f : B.E × Bool → Fin n, (∏ e, M e (f (e, false)) (f (e, true))) *
          ((∏ u : {u // u ∉ ({F.w, F.v} : Set B.V)}, B.vertexTensor K n u.1 f) *
            ∏ l, if f (η (F.w, τ l)) = f (η (F.v, l)) then 1 else 0) := by
    intro τ
    obtain ⟨vert, strand, param, loop, hp, hl, hne, hcov, hinj, heqv, hjoin, hsrc, htgt, -,
      hme, hml⟩ := F.isRegluing τ
    have hpred : ∀ e : B.E, B.src e ∈ ({F.w, F.v} : Set B.V) →
        ∃ e', (ofMap B F.base.map).couponJoins n τ F.w F.v e' e := by
      intro e he
      have hew : B.src e = F.w := he.resolve_right (F.isSink.2 e)
      obtain ⟨⟨u, k⟩, hk⟩ := η.surjective (e, false)
      have hu : u = F.w := by
        rw [← vertexOf_endEquiv B hB u k]
        exact (congrArg B.vertexOf hk).trans hew
      subst hu
      refine ⟨(η (F.v, τ.symm k)).1, ?_, hew, τ.symm k, ?_, ?_⟩
      · have h1 := vertexOf_endEquiv B hB F.v (τ.symm k)
        rwa [show endEquiv B hB (F.v, τ.symm k) = ((η (F.v, τ.symm k)).1, true) from
          Prod.ext rfl (snd_endEquiv_of_isSink B hB F.isSink _)] at h1
      · have h1 := incidenceIndex_endEquiv B hB F.v (τ.symm k)
        rwa [show endEquiv B hB (F.v, τ.symm k) = ((η (F.v, τ.symm k)).1, true) from
          Prod.ext rfl (snd_endEquiv_of_isSink B hB F.isSink _)] at h1
      · rw [Equiv.apply_symm_apply]
        exact (congrArg B.incidenceIndex hk).symm.trans (incidenceIndex_endEquiv B hB F.w k)
    have hsucc : ∀ e : B.E, B.tgt e ∈ ({F.w, F.v} : Set B.V) →
        ∃ e', (ofMap B F.base.map).couponJoins n τ F.w F.v e e' := by
      intro e he
      have hev : B.tgt e = F.v := he.resolve_left (F.isSource.2 e)
      obtain ⟨⟨u, k⟩, hk⟩ := η.surjective (e, true)
      have hu : u = F.v := by
        rw [← vertexOf_endEquiv B hB u k]
        exact (congrArg B.vertexOf hk).trans hev
      subst hu
      refine ⟨(η (F.w, τ k)).1, hev, ?_, k,
        (congrArg B.incidenceIndex hk).symm.trans (incidenceIndex_endEquiv B hB F.v k), ?_⟩
      · have h1 := vertexOf_endEquiv B hB F.w (τ k)
        rwa [show endEquiv B hB (F.w, τ k) = ((η (F.w, τ k)).1, false) from
          Prod.ext rfl (snd_endEquiv_of_isSource B hB F.isSource _)] at h1
      · have h1 := incidenceIndex_endEquiv B hB F.w (τ k)
        rwa [show endEquiv B hB (F.w, τ k) = ((η (F.w, τ k)).1, false) from
          Prod.ext rfl (snd_endEquiv_of_isSource B hB F.isSource _)] at h1
    let R : Regluing B (F.term τ).graph {F.w, F.v}
        ((ofMap B F.base.map).couponJoins n τ F.w F.v) :=
      ⟨vert, strand, param, loop, fun e => (hp e).1, fun e => (hp e).2, hl, hne, hcov, hinj,
        heqv, hjoin, hsrc, htgt, hpred, hsucc⟩
    rw [evalMap_regluing R c hB (F.term τ).isGn]
    have hcE : ∀ e, oldCurve R (F.term τ).map e = cell F.base.map (.inl e) := fun e =>
      ContinuousMap.ext fun t => hme e t
    have hcL : ∀ l, cell (F.term τ).map (.inr (R.loop l)) = cell F.base.map (.inr l) := fun l =>
      ContinuousMap.ext fun t => hml l t
    simp only [hcE, hcL]
    refine congrArg _ (Finset.sum_congr rfl fun f _ => congrArg (HMul.hMul _)
      (congrArg₂ (· * ·) (Finset.prod_congr (Finset.ext fun _ => by simp) fun _ _ => rfl) ?_))
    by_cases h : ∀ l, f (η (F.w, τ l)) = f (η (F.v, l))
    · exact (if_pos ((hJ τ f).2 h)).trans (Finset.prod_eq_one fun l _ => if_pos (h l)).symm
    · obtain ⟨l, hl⟩ := not_forall.1 h
      exact (if_neg (h ∘ (hJ τ f).1)).trans
        (Finset.prod_eq_zero (Finset.mem_univ l) (if_neg hl)).symm
  have hsplit : ∀ f : B.E × Bool → Fin n, (∏ u, B.vertexTensor K n u f) =
      (∏ u : {u // u ∉ ({F.w, F.v} : Set B.V)}, B.vertexTensor K n u.1 f) *
        (B.vertexTensor K n F.w f * B.vertexTensor K n F.v f) := by
    intro f
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun u => u ∉ ({F.w, F.v} : Set B.V))
      fun u => B.vertexTensor K n u f]
    congr 1
    rw [← Finset.prod_pair (f := fun u => B.vertexTensor K n u f) F.ne]
    exact (Finset.prod_subtype (s := ({F.w, F.v} : Finset B.V))
      (p := fun u => ¬ u ∉ ({F.w, F.v} : Set B.V))
      (fun u => by simp [Classical.or_iff_not_imp_left])
      fun u => B.vertexTensor K n u f).symm
  simp only [hterm, zsmul_eq_mul, Finset.mul_sum]
  rw [evalMap, evalClasses, networkSum_eq, finprod_eq_prod_of_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hsplit f, vertexTensor_eq B hB F.w, vertexTensor_eq B hB F.v, sgnTensor_mul_sgnTensor]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ => by ring

/-- The value of a graph without vertices and without edges is the product of the traces of its
loops. -/
theorem evalMap_of_isEmpty (D : SikoraGraph) [Fintype D.L] (hV : IsEmpty D.V) (hE : IsEmpty D.E)
    (m : C(D.Realization, X)) (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) :
    evalMap c D m ρ =
      ∏ l, (ρ (curveClass c (cell m (.inr l))) : Matrix (Fin n) (Fin n) K).trace := by
  classical
  have := Fintype.ofFinite D.E
  have := Fintype.ofFinite D.V
  rw [evalMap, evalClasses, finprod_eq_prod_of_fintype, networkSum_eq]
  simp

/-- The element of the based loop of a group element is a conjugate of it. -/
theorem curveClass_loop (γ : FundamentalGroup.Concat X x₀) :
    curveClass c (Quotient.out (s := Path.Homotopic.setoid x₀ x₀)
        (FundamentalGroup.toPath γ.unop)).toContinuousMap =
      MulOpposite.op (FundamentalGroup.fromPath (c x₀)) * γ *
        (MulOpposite.op (FundamentalGroup.fromPath (c x₀)))⁻¹ := by
  rw [curveClass_of_path, pathClass_mk]
  congr 2
  exact congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath (Quotient.out_eq _))

/-- The value at a representation of a graph in `X`. -/
def graphValue (a : GraphIn X n) (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) : K :=
  Quot.lift (fun f : GraphRep X n => evalMap c f.graph f.map ρ) (fun f g h => by
    obtain ⟨φ, hφ⟩ := h
    exact ((evalMap_eq_of_homotopic c f.isGn hφ ρ).symm).trans
      (evalMap_comp_realize c φ f.isGn g.isGn g.map ρ)) a

/-- The value of the class of a graph is the value of the graph. -/
theorem graphValue_mk (f : GraphRep X n) (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) :
    graphValue c (Quot.mk _ f) ρ = evalMap c f.graph f.map ρ :=
  rfl

/-- The value at the loop of a group element is its trace. -/
theorem graphValue_loopGraph (γ : FundamentalGroup.Concat X x₀)
    (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) :
    graphValue c (loopGraph n γ) ρ = (ρ γ : Matrix (Fin n) (Fin n) K).trace := by
  let : Fintype circle.L := inferInstanceAs (Fintype Unit)
  rw [loopGraph, graphValue_mk,
    evalMap_of_isEmpty c _ (inferInstanceAs (IsEmpty Empty)) (inferInstanceAs (IsEmpty Empty))]
  refine (Fintype.prod_unique (ι := Unit) _).trans ?_
  have hcell : curveClass c (cell (circleLoopMap (Quotient.out (s := Path.Homotopic.setoid x₀ x₀)
      (FundamentalGroup.toPath γ.unop))) (.inr (default : Unit))) = _ :=
    (congrArg (curveClass c) (ContinuousMap.ext fun _ => rfl)).trans (curveClass_loop c γ)
  refine (congrArg (fun g => (ρ g : Matrix (Fin n) (Fin n) K).trace) hcell).trans ?_
  rw [map_mul, map_mul, map_inv, SpecialLinearGroup.coe_mul, trace_mul_comm,
    ← SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul]

/-- The value at a constant loop at any point is `n`. -/
theorem graphValue_loopGraph_one (x : X) (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) :
    graphValue c (loopGraph n (1 : FundamentalGroup.Concat X x)) ρ = (n : K) := by
  let : Fintype circle.L := inferInstanceAs (Fintype Unit)
  rw [loopGraph, graphValue_mk,
    evalMap_of_isEmpty c _ (inferInstanceAs (IsEmpty Empty)) (inferInstanceAs (IsEmpty Empty))]
  refine (Fintype.prod_unique (ι := Unit) _).trans ?_
  rw [show cell (circleLoopMap (Quotient.out (s := Path.Homotopic.setoid x x)
      (FundamentalGroup.toPath (1 : FundamentalGroup.Concat X x).unop))) (.inr (default : Unit)) =
      (Quotient.out (s := Path.Homotopic.setoid x x) (FundamentalGroup.toPath
        (1 : FundamentalGroup.Concat X x).unop)).toContinuousMap from
    ContinuousMap.ext fun _ => rfl, curveClass_of_path]
  rw [show Path.Homotopic.Quotient.mk (Quotient.out (s := Path.Homotopic.setoid x x)
      (FundamentalGroup.toPath (1 : FundamentalGroup.Concat X x).unop)) =
      Path.Homotopic.Quotient.refl x from Quotient.out_eq _, pathClass_refl, map_one,
    SpecialLinearGroup.coe_one, trace_one, Fintype.card_fin]

/-- The values of graphs, as an algebra map on the polynomials in the graphs in `X`. -/
def valueHom : MvPolynomial (GraphIn X n) K →ₐ[K]
    ((FundamentalGroup.Concat X x₀ →* SL(n, K)) → K) :=
  MvPolynomial.aeval (graphValue c)

/-- The values respect the relations of the algebra of graphs. -/
theorem valueHom_rel ⦃p q : MvPolynomial (GraphIn X n) K⦄ (h : unionRel X K n p q) :
    valueHom c p = valueHom c q := by
  rcases h with ⟨f, g, h, H, rfl, rfl⟩ | ⟨h, hV, hE, hL, rfl, rfl⟩
  · refine (MvPolynomial.aeval_X _ _).trans (Eq.trans ?_ (map_mul _ _ _).symm)
    refine Eq.trans (b := graphValue c (Quot.mk _ f) * graphValue c (Quot.mk _ g))
      (funext fun ρ => ?_) ?_
    · exact (evalMap_union c H ρ)
    exact congrArg₂ (· * ·) (MvPolynomial.aeval_X (graphValue c) _).symm
      (MvPolynomial.aeval_X (graphValue c) _).symm
  · refine (MvPolynomial.aeval_X _ _).trans (Eq.trans ?_ (map_one _).symm)
    have := Fintype.ofFinite h.graph.L
    funext ρ
    refine (evalMap_of_isEmpty c _ hV hE _ ρ).trans ?_
    simp

/-- The values, as an algebra map on the algebra of graphs. -/
def graphAlgebraHom : GraphAlgebra X K n →ₐ[K]
    ((FundamentalGroup.Concat X x₀ →* SL(n, K)) → K) :=
  RingQuot.liftAlgHom K ⟨valueHom c, valueHom_rel c⟩

/-- The value of the class of a graph in the algebra of graphs. -/
theorem graphAlgebraHom_of (a : GraphIn X n) :
    graphAlgebraHom (K := K) c (GraphAlgebra.of X K n a) = graphValue c a := by
  rw [GraphAlgebra.of, graphAlgebraHom, RingQuot.liftAlgHom_mkAlgHom_apply, valueHom,
    MvPolynomial.aeval_X]

/-- **The trace homomorphism** from the skein algebra of graphs to the functions of the
representation. -/
def graphHom : GraphSkeinAlgebra X K n →ₐ[K]
    ((FundamentalGroup.Concat X x₀ →* SL(n, K)) → K) :=
  RingQuot.liftAlgHom K ⟨graphAlgebraHom c, fun p q h => by
    rcases h with ⟨F, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    · simp only [map_sum, map_zsmul]
      funext ρ
      refine (congrFun (graphAlgebraHom_of c _) ρ).trans ((evalMap_skeinFamily c F ρ).trans ?_)
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun τ _ =>
        congrArg (_ • ·) (congrFun (graphAlgebraHom_of c (Quot.mk _ (F.term τ))) ρ).symm
    · simp only [map_natCast, graphAlgebraHom_of]
      funext ρ
      rw [graphValue_loopGraph_one]
      simp⟩

/-- The trace homomorphism at the class of a graph. -/
theorem graphHom_of (a : GraphIn X n) :
    graphHom (K := K) c (GraphSkeinAlgebra.of X K n a) = graphValue c a := by
  refine Eq.trans ?_ (graphAlgebraHom_of c a)
  exact RingQuot.liftAlgHom_mkAlgHom_apply K (graphAlgebraHom c) _ (GraphAlgebra.of X K n a)

/-- The skein algebra of graphs is generated by the classes of graphs. -/
theorem adjoin_range_graphSkeinAlgebra_of :
    Algebra.adjoin K (Set.range (GraphSkeinAlgebra.of X K n)) = ⊤ := by
  let π : MvPolynomial (GraphIn X n) K →ₐ[K] GraphSkeinAlgebra X K n :=
    (RingQuot.mkAlgHom K (skeinRel X K n)).comp (RingQuot.mkAlgHom K (unionRel X K n))
  have h : Set.range (GraphSkeinAlgebra.of X K n) = π '' Set.range MvPolynomial.X := by
    rw [← Set.range_comp]
    rfl
  rw [h, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top,
    AlgHom.range_eq_top]
  exact (RingQuot.mkAlgHom_surjective K (skeinRel X K n)).comp
    (RingQuot.mkAlgHom_surjective K (unionRel X K n))

/-- The values of the trace homomorphism lie in every subalgebra of functions that contains the
matrix entries. -/
theorem graphHom_mem (S : Subalgebra K ((FundamentalGroup.Concat X x₀ →* SL(n, K)) → K))
    (hS : ∀ g i j, (fun ρ : FundamentalGroup.Concat X x₀ →* SL(n, K) =>
      (ρ g : Matrix (Fin n) (Fin n) K) i j) ∈ S) (a : GraphSkeinAlgebra X K n) :
    graphHom c a ∈ S := by
  have ha : a ∈ S.comap (graphHom c) := by
    refine (adjoin_range_graphSkeinAlgebra_of (K := K) (n := n) (X := X)).ge.trans
      (Algebra.adjoin_le ?_) Algebra.mem_top
    rintro _ ⟨b, rfl⟩
    induction b using Quot.ind with
    | mk f =>
      change graphHom c (GraphSkeinAlgebra.of X K n _) ∈ S
      refine (graphHom_of (K := K) c _).symm ▸ ?_
      exact evalClasses_mem f.graph S hS _ _
  exact ha

/-- The values of the trace homomorphism are invariant under conjugation. -/
theorem graphHom_conj (a : GraphSkeinAlgebra X K n) (A : SL(n, K))
    (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) :
    graphHom c a ((MulAut.conj A).toMonoidHom.comp ρ) = graphHom c a ρ := by
  let T := AlgHom.equalizer
    ((Pi.evalAlgHom K (fun _ => K) ((MulAut.conj A).toMonoidHom.comp ρ)).comp (graphHom c))
    ((Pi.evalAlgHom K (fun _ => K) ρ).comp (graphHom c))
  have ha : a ∈ T := by
    refine (adjoin_range_graphSkeinAlgebra_of (K := K) (n := n) (X := X)).ge.trans
      (Algebra.adjoin_le ?_) Algebra.mem_top
    rintro _ ⟨b, rfl⟩
    induction b using Quot.ind with
    | mk f =>
      change graphHom c (GraphSkeinAlgebra.of X K n _) _ =
        graphHom c (GraphSkeinAlgebra.of X K n _) _
      refine (congrFun (graphHom_of c _) _).trans (Eq.trans ?_ (congrFun (graphHom_of c _) _).symm)
      exact evalClasses_conj f.graph f.isGn _ _ A ρ
  exact ha

end Skein.SLnWeb
