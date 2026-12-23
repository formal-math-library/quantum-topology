import Canon.Other.Proofs.Lemmas.FiniteType.Legged.PairingUnion
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ForestPairing
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaRename
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.UnionSeries

/-!
# The maps `ι_n` of a union

Replacing the solid circles of diagrams on disjoint sets of circles gives the disjoint union of
the results, so the class of `ι_n` of a union of series is the product of the classes.

## Main results

* `Canon.FiniteType.LeggedGraph.familyCls_union`: a family cut into two.
* `Canon.FiniteType.LMO.iotaSeries_unionSeries`: `ι_n` of a union is a product.
-/

noncomputable section

namespace Canon.FiniteType

namespace LeggedGraph

variable {R : Type} [CommRing R]

/-- A number more on the left, in the first place. -/
private def consLeft {a b c : ℕ} (S : Fin c ≃ Fin a ⊕ Fin b) :
    Fin (c + 1) ≃ Fin (a + 1) ⊕ Fin b where
  toFun := Fin.cases (.inl 0) fun i => Sum.map Fin.succ id (S i)
  invFun := Sum.elim (Fin.cases 0 fun s => (S.symm (.inl s)).succ) fun t => (S.symm (.inr t)).succ
  left_inv i := by
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      rcases h : S i with s | t <;>
        simp [← h ▸ S.symm_apply_apply i]
  right_inv := by
    rintro (s | t)
    · induction s using Fin.cases <;> simp
    · simp

/-- The legs of a numbered family, sorted into two sets. -/
private def sortLegs {a b c : ℕ} (B : Fin a ⊕ Fin b → Type) (S : Fin c ≃ Fin a ⊕ Fin b) :
    (Σ i, B (S i)) ≃ (Σ s, B (.inl s)) ⊕ Σ t, B (.inr t) :=
  (Equiv.sigmaCongrLeft S).trans (Equiv.sumSigmaDistrib B)

/-- One more member joins the first of two parts. -/
private theorem unionCls_insert {X L T C G : Type} [Fintype X] [Fintype L] [Fintype T] [Fintype C]
    [Fintype G] (x : LeggedSpace R X) (l : LeggedSpace R L) (t : LeggedSpace R T)
    (F : LeggedSpace R C) (σ : C ≃ L ⊕ T) (h : mapLegsCls R σ F = unionCls R l t)
    (Q : X ⊕ C ≃ G) (P : (X ⊕ L) ⊕ T ≃ G)
    (hPQ : ∀ y, Q y = P ((Equiv.sumAssoc X L T).symm ((Equiv.refl X).sumCongr σ y))) :
    mapLegsCls R Q (unionCls R x F) = mapLegsCls R P (unionCls R (unionCls R x l) t) := by
  have hA : unionCls R (unionCls R x l) t =
      mapLegsCls R (Equiv.sumAssoc X L T).symm (unionCls R x (unionCls R l t)) := by
    rw [unionCls_assoc, mapLegsCls_trans, Equiv.self_trans_symm, mapLegsCls_refl]
  have hB : unionCls R x (unionCls R l t) =
      mapLegsCls R ((Equiv.refl X).sumCongr σ) (unionCls R x F) := by
    rw [← h, ← unionCls_mapLegsCls, mapLegsCls_refl]
  rw [hA, hB, mapLegsCls_trans, mapLegsCls_trans]
  exact congrArg (fun π => mapLegsCls R π _) (Equiv.ext fun y => hPQ y)

/-- Some numbering of two sets cuts the union of a family into those of the sets. -/
private theorem exists_familyCls_sort : ∀ (a : ℕ) {b : ℕ} (B : Fin a ⊕ Fin b → Type)
    [∀ x, Fintype (B x)] (f : ∀ x, LeggedSpace R (B x)),
    ∃ (c : ℕ) (S : Fin c ≃ Fin a ⊕ Fin b),
      mapLegsCls R (sortLegs B S) (familyCls R (fun i => B (S i)) fun i => f (S i)) =
        unionCls R (familyCls R (fun s => B (.inl s)) fun s => f (.inl s))
          (familyCls R (fun t => B (.inr t)) fun t => f (.inr t))
  | 0, b, B, _, f => by
    refine ⟨b, (Equiv.emptySum (Fin 0) (Fin b)).symm, ?_⟩
    change mapLegsCls R (sortLegs B (Equiv.emptySum (Fin 0) (Fin b)).symm)
      (familyCls R (fun t => B (.inr t)) fun t => f (.inr t)) = _
    generalize familyCls R (fun t => B (.inr t)) (fun t => f (.inr t)) = F
    rw [familyCls, unionCls_mapLegsCls_left, unionCls_comm F (cls R emptyLegged),
      unionCls_emptyLegged, mapLegsCls_trans, mapLegsCls_trans]
    exact congrArg (fun π => mapLegsCls R π _) (Equiv.ext fun x => rfl)
  | a + 1, b, B, _, f => by
    obtain ⟨c, S, hS⟩ := exists_familyCls_sort a (fun x => B (Sum.map Fin.succ id x))
      fun x => f (Sum.map Fin.succ id x)
    refine ⟨c + 1, consLeft S, ?_⟩
    rw [familyCls_succ, familyCls_succ (fun s => B (.inl s)), unionCls_mapLegsCls_left,
      mapLegsCls_trans]
    refine unionCls_insert (f (.inl 0)) _ _ _ _ hS _ _ ?_
    rintro (x | ⟨i, x⟩)
    · rfl
    · have key : ∀ (z : Fin a ⊕ Fin b) (x : B (Sum.map Fin.succ id z)),
          Equiv.sumSigmaDistrib B ⟨Sum.map Fin.succ id z, x⟩ =
            (sigmaFinSucc fun s => B (.inl s)).sumCongr (Equiv.refl _)
              ((Equiv.sumAssoc _ _ _).symm (.inr
                (Equiv.sumSigmaDistrib (fun x => B (Sum.map Fin.succ id x)) ⟨z, x⟩))) := by
        rintro (s | t) x <;> rfl
      exact key (S i) x

/-- The union of a family is the union of those of two parts. -/
theorem familyCls_union {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c) (A : Fin c → Type)
    [∀ i, Fintype (A i)] (f : ∀ i, LeggedSpace R (A i)) :
    familyCls R A f =
      mapLegsCls R ((Equiv.sumSigmaDistrib fun x => A (e x)).symm.trans (Equiv.sigmaCongrLeft e))
        (unionCls R (familyCls R (fun s => A (e (.inl s))) fun s => f (e (.inl s)))
          (familyCls R (fun t => A (e (.inr t))) fun t => f (e (.inr t)))) := by
  obtain ⟨d, S, hS⟩ := exists_familyCls_sort a (fun x => A (e x)) fun x => f (e x)
  rw [← hS, familyCls_equiv (S.trans e) A f, mapLegsCls_trans]
  refine congrArg (fun π => mapLegsCls R π _) (Equiv.ext fun x => ?_)
  exact (congrArg (Equiv.sigmaCongrLeft e)
    ((Equiv.sumSigmaDistrib fun y => A (e y)).symm_apply_apply ⟨S x.1, x.2⟩)).symm

end LeggedGraph

namespace LMO

open LeggedGraph JacobiDiagram

variable {R : Type} [CommRing R] [Algebra ℚ R] {n a b c i j m : ℕ}

/-- The names of the legs of two sets of circles among those of all. -/
private def unionLegs (e : Fin a ⊕ Fin b ≃ Fin c) {M : Fin c → ℕ} {ma : Fin a → ℕ}
    {mb : Fin b → ℕ} (hl : ∀ s, ma s = M (e (.inl s))) (hr : ∀ t, mb t = M (e (.inr t))) :
    (Σ s, Fin (ma s)) ⊕ (Σ t, Fin (mb t)) ≃ Σ k, Fin (M k) :=
  ((Equiv.sigmaCongrRight fun s => finCongr (hl s)).sumCongr
      (Equiv.sigmaCongrRight fun t => finCongr (hr t))).trans
    ((Equiv.sumSigmaDistrib fun x => Fin (M (e x))).symm.trans
      (Equiv.sigmaCongrLeft (β := fun k => Fin (M k)) e))

/-- The forest does not see how its legs are counted. -/
private theorem mapLegsCls_finCongr_forest {p q : ℕ} (h : p = q) :
    mapLegsCls R (finCongr h) (forest R n p) = forest R n q := by
  subst h
  exact mapLegsCls_refl _

/-- The forests of a union of two sets of circles. -/
private theorem circleForests_union (e : Fin a ⊕ Fin b ≃ Fin c) {M : Fin c → ℕ} {ma : Fin a → ℕ}
    {mb : Fin b → ℕ} (hl : ∀ s, ma s = M (e (.inl s))) (hr : ∀ t, mb t = M (e (.inr t))) :
    circleForests R n M = mapLegsCls R (unionLegs e hl hr)
      (unionCls R (circleForests R n ma) (circleForests R n mb)) := by
  rw [circleForests, familyCls_union e]
  conv_lhs => simp only [← mapLegsCls_finCongr_forest (R := R) (n := n) (hl _),
    ← mapLegsCls_finCongr_forest (R := R) (n := n) (hr _)]
  rw [familyCls_mapLegsCls, familyCls_mapLegsCls, unionCls_mapLegsCls, mapLegsCls_trans]
  rfl

/-- The value of `ι_n` on a diagram made of two words is the product of their values. -/
theorem iotaDiagram_union (e : Fin a ⊕ Fin b ≃ Fin c) (w : ChordWord (Skeleton.circles a) (Fin i))
    (v : ChordWord (Skeleton.circles b) (Fin j)) (u : ChordWord (Skeleton.circles c) (Fin m))
    (f : Fin i ⊕ Fin j ≃ Fin m)
    (hu : ∀ d, u.word d = (ChordWord.unionWord e w.word v.word d).map f) :
    iotaDiagram R n u.toJacobiDiagram =
      iotaDiagram R n w.toJacobiDiagram * iotaDiagram R n v.toJacobiDiagram := by
  set D := u.toJacobiDiagram
  set D₁ := w.toJacobiDiagram
  set D₂ := v.toJacobiDiagram
  have hwl : ∀ s : Fin a, u.word (.inl (e (.inl s))) = (w.word (.inl s)).map (f ∘ Sum.inl) :=
    fun s => by simp [hu, ChordWord.unionWord, List.map_map]
  have hwr : ∀ t : Fin b, u.word (.inl (e (.inr t))) = (v.word (.inl t)).map (f ∘ Sum.inr) :=
    fun t => by simp [hu, ChordWord.unionWord, List.map_map]
  have hl : ∀ s : Fin a, D₁.numPoints (.inl s) = D.numPoints (.inl (e (.inl s))) := fun s => by
    show (w.word (.inl s)).length = (u.word (.inl (e (.inl s)))).length
    rw [hwl, List.length_map]
  have hr : ∀ t : Fin b, D₂.numPoints (.inl t) = D.numPoints (.inl (e (.inr t))) := fun t => by
    show (v.word (.inl t)).length = (u.word (.inl (e (.inr t)))).length
    rw [hwr, List.length_map]
  let σ : Fin D₁.numVertices ⊕ Fin D₂.numVertices ≃ Fin D.numVertices :=
    Equiv.equivOfIsEmpty (Fin 0 ⊕ Fin 0) (Fin 0)
  let π := unionLegs (M := fun x => D.numPoints (.inl x)) (ma := fun x => D₁.numPoints (.inl x))
    (mb := fun x => D₂.numPoints (.inl x)) e hl hr
  let E : LeggedPort (Fin D₁.numVertices ⊕ Fin D₂.numVertices) _ ≃
      LeggedPort (Fin D.numVertices) _ :=
    (σ.prodCongr (Equiv.refl (Fin 3))).sumCongr π
  let g₁ : D₁.Ends → D.Ends := fun q =>
    D.skeletonPorts.symm (E (unionPorts (.inl (D₁.skeletonPorts q))))
  let g₂ : D₂.Ends → D.Ends := fun q =>
    D.skeletonPorts.symm (E (unionPorts (.inr (D₂.skeletonPorts q))))
  have hg₁ : Function.Injective g₁ := D.skeletonPorts.symm.injective.comp (E.injective.comp
    (unionPorts.injective.comp (Sum.inl_injective.comp D₁.skeletonPorts.injective)))
  have hg₂ : Function.Injective g₂ := D.skeletonPorts.symm.injective.comp (E.injective.comp
    (unionPorts.injective.comp (Sum.inr_injective.comp D₂.skeletonPorts.injective)))
  have hlab₁ : ∀ q, ChordWord.wordLabel u.word (g₁ q) =
      (ChordWord.wordLabel w.word q).map (f ∘ Sum.inl) := by
    intro q
    induction q using D₁.ends_cases with
    | vertex q => exact q.1.elim0
    | point s p =>
      show (u.word (.inl (e (.inl s))))[(p : ℕ)]? = ((w.word (.inl s))[(p : ℕ)]?).map _
      rw [hwl, List.getElem?_map]
  have hlab₂ : ∀ q, ChordWord.wordLabel u.word (g₂ q) =
      (ChordWord.wordLabel v.word q).map (f ∘ Sum.inr) := by
    intro q
    induction q using D₂.ends_cases with
    | vertex q => exact q.1.elim0
    | point s p =>
      show (u.word (.inl (e (.inr s))))[(p : ℕ)]? = ((v.word (.inl s))[(p : ℕ)]?).map _
      rw [hwr, List.getElem?_map]
  have hm₁ : ∀ q, D.mate (g₁ q) = g₁ (D₁.mate q) := fun q =>
    u.isEdgeLabelling_toJacobiDiagram.2 _ _ (hg₁.ne (D₁.mate_ne q))
      (by rw [hlab₁, hlab₁, w.isEdgeLabelling_toJacobiDiagram.1 q])
  have hm₂ : ∀ q, D.mate (g₂ q) = g₂ (D₂.mate q) := fun q =>
    u.isEdgeLabelling_toJacobiDiagram.2 _ _ (hg₂.ne (D₂.mate_ne q))
      (by rw [hlab₂, hlab₂, v.isEdgeLabelling_toJacobiDiagram.1 q])
  have key : D.skeletonGraph = (D₁.skeletonGraph.union D₂.skeletonGraph).map E := by
    refine eq_of_mate fun x => ?_
    obtain ⟨y, rfl⟩ := E.surjective x
    obtain ⟨z | z, rfl⟩ := unionPorts.surjective y
    · obtain ⟨q, rfl⟩ := D₁.skeletonPorts.surjective z
      refine Eq.trans ?_ ((map_mate E _ _).trans (congrArg E (union_mate_inl _ _ _))).symm
      refine ((congrArg _ (D.skeletonPorts.apply_symm_apply _).symm).trans
        (D.skeletonGraph_mate (g₁ q))).trans ?_
      refine (congrArg _ (hm₁ q)).trans ((D.skeletonPorts.apply_symm_apply _).trans ?_)
      exact congrArg (fun z => E (unionPorts (.inl z))) (D₁.skeletonGraph_mate q).symm
    · obtain ⟨q, rfl⟩ := D₂.skeletonPorts.surjective z
      refine Eq.trans ?_ ((map_mate E _ _).trans (congrArg E (union_mate_inr _ _ _))).symm
      refine ((congrArg _ (D.skeletonPorts.apply_symm_apply _).symm).trans
        (D.skeletonGraph_mate (g₂ q))).trans ?_
      refine (congrArg _ (hm₂ q)).trans ((D.skeletonPorts.apply_symm_apply _).trans ?_)
      exact congrArg (fun z => E (unionPorts (.inr z))) (D₂.skeletonGraph_mate q).symm
  simp only [iotaDiagram]
  rw [key, circleForests_union e hl hr, cls_map, pairCls_mapLegsCls, ← unionCls_cls,
    pairCls_unionCls_unionCls, TrivalentSpace.mul_def]
  conv_rhs => rw [← TrivalentSpace.ofLegged_ofTrivalent (TrivalentSpace.disjointUnion _ _),
    TrivalentSpace.ofTrivalent_disjointUnion, TrivalentSpace.ofTrivalent_ofLegged,
    TrivalentSpace.ofTrivalent_ofLegged]

/-- `ι_n` of a union of chord diagrams is the product of its values on the parts. -/
theorem iotaChord_union (e : Fin a ⊕ Fin b ≃ Fin c) (h : i + j = m)
    (x : FramedChordSpace R (Skeleton.circles a) i)
    (y : FramedChordSpace R (Skeleton.circles b) j) :
    iotaChord R n c m (FramedChordSpace.union e h x y) =
      iotaChord R n a i x * iotaChord R n b j y := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    induction y using FramedChordSpace.induction_on with
    | diagram E =>
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
      let U : ChordWord (Skeleton.circles c) (Fin i ⊕ Fin j) :=
        ⟨ChordWord.unionWord e w.word v.word,
          ChordWord.count_unionWord w.count_eq_two v.count_eq_two⟩
      rw [FramedChordSpace.union_ofDiagram, ChordDiagram.unionClass_mk,
        show ChordWord.unionWord e w.word v.word = U.word from rfl,
        ChordWord.classOf_word U (by simpa using h), ChordWord.diagram, iotaChord_ofDiagram,
        iotaChord_ofDiagram, iotaChord_ofDiagram]
      exact iotaDiagram_union e w v _ _ fun d => rfl
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz, mul_add]
    | smul r y hy => simp only [map_smul, hy, mul_smul_comm]
  | zero => simp
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, add_mul]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_mul_assoc]

/-- The class of `ι_n` of a union of series is the product of the classes. -/
theorem iotaSeries_unionSeries (e : Fin a ⊕ Fin b ≃ Fin c)
    (X : ∀ d, FramedChordSpace R (Skeleton.circles a) d)
    (Y : ∀ d, FramedChordSpace R (Skeleton.circles b) d) :
    iotaSeries n (FramedChordSpace.unionSeries e X Y) = iotaSeries n X * iotaSeries n Y := by
  classical
  set F : ℕ × ℕ → TruncatedTrivalentAlgebra R n := fun p =>
    Ideal.Quotient.mk (degreeGTIdeal R n)
      (iotaChord R n a p.1 (X p.1) * iotaChord R n b p.2 (Y p.2))
  have hF : ∀ p : ℕ × ℕ, n + n * a < p.1 ∨ n + n * b < p.2 ∨ n + n * c < p.1 + p.2 → F p = 0 := by
    rintro ⟨i, j⟩ (h | h | h) <;> refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    · exact Ideal.mul_mem_right _ _ (iotaChord_mem_degreeGTIdeal h _)
    · exact Ideal.mul_mem_left _ _ (iotaChord_mem_degreeGTIdeal h _)
    · rw [← iotaChord_union e (rfl : i + j = i + j)]
      exact iotaChord_mem_degreeGTIdeal h _
  have hl : iotaSeries n (FramedChordSpace.unionSeries e X Y) =
      ∑ x ∈ Finset.range (n + n * c + 1), ∑ p ∈ Finset.antidiagonal x, F p := by
    simp only [iotaSeries, FramedChordSpace.unionSeries, map_sum, iotaChord_union]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_attach _ F
  have hr : iotaSeries n X * iotaSeries n Y =
      ∑ p ∈ Finset.range (n + n * a + 1) ×ˢ Finset.range (n + n * b + 1), F p := by
    simp only [iotaSeries, ← map_mul, Finset.sum_mul_sum, map_sum, Finset.sum_product]
    rfl
  rw [hl, hr, ← Finset.sum_disjiUnion _ _ fun x _ y _ hxy =>
    Finset.disjoint_left.2 fun p hp hp' =>
      hxy ((Finset.mem_antidiagonal.1 hp).symm.trans (Finset.mem_antidiagonal.1 hp'))]
  refine (Finset.sum_subset (Finset.subset_union_left
    (s₂ := Finset.range (n + n * a + 1) ×ˢ Finset.range (n + n * b + 1)))
      fun p _ hp => hF p ?_).trans
      (Finset.sum_subset Finset.subset_union_right fun p _ hp => hF p ?_).symm
  · refine .inr (.inr (by_contra fun h => hp ?_))
    exact Finset.mem_disjiUnion.2
      ⟨p.1 + p.2, Finset.mem_range.2 (by omega), Finset.mem_antidiagonal.2 rfl⟩
  · by_contra h
    exact hp (Finset.mem_product.2
      ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)

end LMO

end Canon.FiniteType
