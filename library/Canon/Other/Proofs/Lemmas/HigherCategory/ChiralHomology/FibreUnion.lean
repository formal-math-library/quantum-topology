import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyTuple
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscExtend
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Tangle.AffineImage

/-!
# The fibres of a tuple over one parameter as one framed manifold

The members of a tuple lie in a common `ℝ^N × ℝ^n` over its simplex, so their fibres over a
parameter, the `j`-th one moved to height `j` in one more coordinate, form one framed manifold.
The framed embeddings of discs into it are the finite sets of discs in the tuple over the
parameter none of which is forgotten, compatibly with restriction and with rectilinear embeddings.

## Main definitions

* `Canon.FamilyTuple.fibreUnion`: the framed manifold.
* `Canon.FamilyTuple.discsOfEmbedding`: its framed embeddings of discs as discs in the tuple.

## Main results

* `Canon.FamilyTuple.discsOfEmbedding_injective`, `Canon.FamilyTuple.exists_discsOfEmbedding`
-/

open CategoryTheory Set
open scoped unitInterval

namespace Canon.FamilyTuple

open Bordism

variable {n : ℕ} (T : FamilyTuple n)

/-- A number of height coordinates containing all the members of a tuple. -/
noncomputable def fibreDim : ℕ :=
  Finset.univ.sup fun j ↦ (T.member j).exists_chart.choose

theorem chartDim_le (j : Fin T.index.card) : (T.member j).exists_chart.choose ≤ T.fibreDim :=
  Finset.le_sup (f := fun j ↦ (T.member j).exists_chart.choose) (Finset.mem_univ j)

theorem eq_zero_of_mem_member {j : Fin T.index.card} {q : Point n T.simplex.len}
    (hq : q ∈ (T.member j).carrier) {i : ℕ} (hi : T.fibreDim ≤ i) : q.1.1 i = 0 :=
  (T.member j).exists_chart.choose_spec.1 q hq i ((T.chartDim_le j).trans hi)

theorem inclLinear_projLinear_of_mem {j : Fin T.index.card} {q : Point n T.simplex.len}
    (hq : q ∈ (T.member j).carrier) :
    inclLinear n T.fibreDim (projLinear n T.fibreDim q.1) = q.1 := by
  have h := inclPoint_projLinear (N := T.fibreDim) fun i hi ↦ T.eq_zero_of_mem_member hq hi
  rw [inclPoint_eq] at h
  exact congrArg Prod.fst h

theorem inclLinear_projLinear_vec {j : Fin T.index.card} (q : (T.member j).carrier) (i : Fin n) :
    inclLinear n T.fibreDim (projLinear n T.fibreDim ((T.member j).framing.vec q i)) =
      (T.member j).framing.vec q i := by
  have h : (T.member j).framing.vec q i ∈ verticalTangent (T.member j).carrier q.1 :=
    (T.member j).framing.span_eq q ▸ Submodule.subset_span (mem_range_self i)
  rw [← inclPoint_projLinear (N := T.fibreDim) fun i hi ↦ T.eq_zero_of_mem_member q.2 hi,
    verticalTangent_inclPoint fun _ hq' _ hi ↦ T.eq_zero_of_mem_member hq' hi] at h
  obtain ⟨v, -, hv⟩ := h
  rw [← hv]
  exact congrArg _ (projLinear_inclLinear v)

variable (p : TopologicalSimplex T.simplex.len)

/-- The points of a member over a parameter, in the common coordinates. -/
def fibrePoints (j : Fin T.index.card) : Set ((Fin T.fibreDim → ℝ) × (Fin n → ℝ)) :=
  {v | (inclLinear n T.fibreDim v, p) ∈ (T.member j).carrier}

/-- The fibres over a parameter, the `j`-th one at height `j`. -/
def unionPoints : Set (((Fin T.fibreDim → ℝ) × (Fin n → ℝ)) × ℝ) :=
  {v | ∃ j : Fin T.index.card, v.2 = (j : ℝ) ∧ v.1 ∈ T.fibrePoints p j}

/-- The index of the member of a point of the fibres. -/
noncomputable def unionIndex (v : T.unionPoints p) : Fin T.index.card :=
  v.2.choose

theorem coe_unionIndex (v : T.unionPoints p) : (T.unionIndex p v : ℝ) = v.1.2 :=
  v.2.choose_spec.1.symm

theorem unionIndex_mem (v : T.unionPoints p) :
    (inclLinear n T.fibreDim v.1.1, p) ∈ (T.member (T.unionIndex p v)).carrier :=
  v.2.choose_spec.2

theorem continuous_unionIndex : Continuous (T.unionIndex p) :=
  ((continuous_of_discreteTopology (f := fun j : Fin T.index.card ↦ (j : ℝ))).isClosedEmbedding
    (Nat.cast_injective.comp Fin.val_injective)).isInducing.continuous_iff.2
    ((continuous_snd.comp continuous_subtype_val).congr fun v ↦ (T.coe_unionIndex p v).symm)

theorem unionIndex_eq {v : T.unionPoints p} {j : Fin T.index.card} (h : v.1.2 = (j : ℝ)) :
    T.unionIndex p v = j :=
  Fin.ext (Nat.cast_injective ((T.coe_unionIndex p v).trans h))

/-- Near height `j` the union of the fibres is the `j`-th one. -/
theorem mem_unionPoints_iff {j : Fin T.index.card}
    {v : ((Fin T.fibreDim → ℝ) × (Fin n → ℝ)) × ℝ} (hv : dist v.2 (j : ℝ) < 1) :
    v ∈ T.unionPoints p ↔ v ∈ (fun w ↦ (w, (j : ℝ))) '' T.fibrePoints p j := by
  refine ⟨fun ⟨i, hi, h⟩ ↦ ?_, fun ⟨w, hw, e⟩ ↦ e ▸ ⟨j, rfl, hw⟩⟩
  obtain rfl : i = j := by
    rw [hi, Nat.dist_cast_real] at hv
    exact Fin.ext (by
      by_contra hne
      exact absurd (Nat.pairwise_one_le_dist hne) (not_le.2 hv))
  exact ⟨v.1, h, Prod.ext rfl hi.symm⟩

theorem isFibrewiseSubmanifold_unionPoints :
    IsFibrewiseSubmanifold n (T.unionPoints p ×ˢ (univ : Set PUnit.{1})) := by
  refine IsFibrewiseSubmanifold.of_local fun q hq ↦ ?_
  obtain ⟨j, hj, hqj⟩ := hq.1
  let N := (T.member j).exists_chart.choose
  have hS := (T.member j).exists_chart.choose_spec.2.preimage
    (continuous_const (X := PUnit.{1}) (y := p))
  let ι := ((projLinear n T.fibreDim).comp (inclLinear n N)).prod
    (0 : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ)
  let r := ((projLinear n N).comp (inclLinear n T.fibreDim)).comp
    (ContinuousLinearMap.fst ℝ ((Fin T.fibreDim → ℝ) × (Fin n → ℝ)) ℝ)
  have hincl : ∀ v : (Fin N → ℝ) × (Fin n → ℝ),
      inclLinear n T.fibreDim (projLinear n T.fibreDim (inclLinear n N v)) = inclLinear n N v :=
    fun v ↦ by
      have h := inclPoint_projLinear (N := T.fibreDim) (p := (inclLinear n N v, p)) fun i hi ↦ by
        have : ¬ i < N := ((T.chartDim_le j).trans hi).not_gt
        simp [inclLinear, this]
      rw [inclPoint_eq] at h
      exact congrArg Prod.fst h
  have hr : ∀ v, r (ι v) = v := fun v ↦ by
    show projLinear n N (inclLinear n T.fibreDim (projLinear n T.fibreDim (inclLinear n N v))) = v
    rw [hincl, projLinear_inclLinear]
  have hback : ∀ w ∈ T.fibrePoints p j,
      inclLinear n N (projLinear n N (inclLinear n T.fibreDim w)) = inclLinear n T.fibreDim w :=
    fun w hw ↦ by
      have h := inclPoint_projLinear (N := N) ((T.member j).exists_chart.choose_spec.1 _ hw)
      rw [inclPoint_eq] at h
      exact congrArg Prod.fst h
  refine ⟨_, {q' | dist q'.1.2 (j : ℝ) < 1}, hS.image_affine ι r hr ((0, (j : ℝ))), ?_,
    isOpen_lt ((continuous_snd.comp continuous_fst).dist continuous_const) continuous_const,
    by simp [hj], fun q' hq' ↦ ?_⟩
  · refine ⟨(projLinear n N (inclLinear n T.fibreDim q.1.1), q.2), ?_, ?_⟩
    · show inclPoint N (projLinear n N (inclLinear n T.fibreDim q.1.1), p) ∈ (T.member j).carrier
      rw [inclPoint_projLinear ((T.member j).exists_chart.choose_spec.1 _ hqj)]
      exact hqj
    · refine Prod.ext (Prod.ext ?_ (by simp [ι, hj])) rfl
      simp [ι, hback _ hqj, projLinear_inclLinear]
  · rw [mem_prod, and_iff_left (mem_univ _), T.mem_unionPoints_iff p hq']
    constructor
    · rintro ⟨w, hw, e⟩
      refine ⟨(projLinear n N (inclLinear n T.fibreDim w), q'.2), ?_, ?_⟩
      · show inclPoint N (projLinear n N (inclLinear n T.fibreDim w), p) ∈ (T.member j).carrier
        rw [inclPoint_eq, hback _ hw]
        exact hw
      · refine Prod.ext ?_ rfl
        rw [← e]
        simp [ι, hback _ hw, projLinear_inclLinear]
    · rintro ⟨⟨v, u⟩, hv, rfl⟩
      refine ⟨projLinear n T.fibreDim (inclLinear n N v), ?_, by simp [ι]⟩
      show (inclLinear n T.fibreDim (projLinear n T.fibreDim (inclLinear n N v)), p) ∈
        (T.member j).carrier
      have hv' : inclPoint N (v, p) ∈ (T.member j).carrier := hv
      rwa [hincl, ← inclPoint_eq (q := (v, p))]

theorem tangentConeAt_unionPoints {j : Fin T.index.card} {v : T.unionPoints p}
    (h : v.1.2 = (j : ℝ)) :
    tangentConeAt ℝ (T.unionPoints p) v.1 =
      ContinuousLinearMap.inl ℝ _ ℝ '' tangentConeAt ℝ (T.fibrePoints p j) v.1.1 := by
  have hloc : tangentConeAt ℝ (T.unionPoints p) v.1 =
      tangentConeAt ℝ ((fun w ↦ (w, (j : ℝ))) '' T.fibrePoints p j) v.1 :=
    tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (Filter.eventuallyEq_set.2
      (Filter.eventually_of_mem
        ((Metric.isOpen_ball.preimage continuous_snd).mem_nhds
          (show v.1.2 ∈ Metric.ball (j : ℝ) 1 by simp [h]))
        fun w hw ↦ T.mem_unionPoints_iff p hw)))
  rw [hloc]
  have := tangentConeAt_image_affine (ContinuousLinearMap.inl ℝ _ ℝ)
    (ContinuousLinearMap.fst ℝ _ ℝ) (fun _ ↦ rfl) (0, (j : ℝ)) (T.fibrePoints p j) v.1.1
  simpa [h.symm] using this

/-- The framing vectors of the fibres in the common coordinates. -/
noncomputable def unionVec (v : T.unionPoints p) (i : Fin n) :
    ((Fin T.fibreDim → ℝ) × (Fin n → ℝ)) × ℝ :=
  (projLinear n T.fibreDim
    ((T.member (T.unionIndex p v)).framing.vec ⟨_, T.unionIndex_mem p v⟩ i), 0)

theorem unionVec_eq {v : T.unionPoints p} {j : Fin T.index.card} (hj : T.unionIndex p v = j)
    (h : (inclLinear n T.fibreDim v.1.1, p) ∈ (T.member j).carrier) (i : Fin n) :
    T.unionVec p v i = (projLinear n T.fibreDim ((T.member j).framing.vec ⟨_, h⟩ i), 0) := by
  subst hj
  rfl

theorem continuous_unionVec : Continuous (T.unionVec p) := by
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  set j := T.unionIndex p v
  let s := T.unionIndex p ⁻¹' {j}
  have hs : IsOpen s := (isOpen_discrete _).preimage (T.continuous_unionIndex p)
  refine ContinuousOn.continuousAt ?_ (hs.mem_nhds rfl)
  rw [continuousOn_iff_continuous_domRestrict]
  have hmem : ∀ w : s, (inclLinear n T.fibreDim w.1.1.1, p) ∈ (T.member j).carrier := fun w ↦
    (w.2 : T.unionIndex p w.1 = j) ▸ T.unionIndex_mem p w.1
  refine (continuous_pi fun i ↦ ((projLinear n T.fibreDim).continuous.comp
    ((continuous_apply i).comp ((T.member j).framing.continuous_vec.comp
      ((((inclLinear n T.fibreDim).continuous.comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val))).prodMk
          continuous_const).subtype_mk hmem)))).prodMk continuous_const).congr
    fun w ↦ funext fun i ↦ (T.unionVec_eq p w.2 (hmem w) i).symm

/-- The fibres of a tuple over a parameter, the `j`-th one at height `j`, as a framed manifold. -/
noncomputable def fibreUnion :
    FramedSubmanifold n (((Fin T.fibreDim → ℝ) × (Fin n → ℝ)) × ℝ) where
  carrier := T.unionPoints p
  isSubmanifold := T.isFibrewiseSubmanifold_unionPoints p
  vec := T.unionVec p
  continuous_vec := T.continuous_unionVec p
  linearIndependent v := LinearIndependent.of_comp
    ((inclLinear n T.fibreDim).comp (ContinuousLinearMap.fst ℝ _ ℝ)).toLinearMap (by
      simpa [Function.comp_def, unionVec, inclLinear_projLinear_vec] using
        (T.member _).framing.linearIndependent ⟨_, T.unionIndex_mem p v⟩)
  span_eq v := by
    set j := T.unionIndex p v
    rw [T.tangentConeAt_unionPoints p (T.coe_unionIndex p v).symm]
    let q : (T.member j).carrier := ⟨_, T.unionIndex_mem p v⟩
    have hq : inclPoint T.fibreDim (v.1.1, p) = q.1 := inclPoint_eq _
    have hspan := (T.member j).framing.span_eq q
    have hN : ∀ q' ∈ (T.member j).carrier, ∀ i, T.fibreDim ≤ i → q'.1.1 i = 0 :=
      fun _ hq' _ hi ↦ T.eq_zero_of_mem_member hq' hi
    rw [← hq, verticalTangent_inclPoint hN] at hspan
    have hfib : {w | (w, p) ∈ inclPoint T.fibreDim ⁻¹' (T.member j).carrier} =
        T.fibrePoints p j := by
      ext w
      show inclPoint T.fibreDim (w, p) ∈ (T.member j).carrier ↔ _
      rw [inclPoint_eq]
      rfl
    simp only [hfib] at hspan
    have h := congrArg (Submodule.map ((ContinuousLinearMap.inl ℝ _ ℝ).comp
      (projLinear n T.fibreDim)).toLinearMap) hspan
    rw [Submodule.map_span, ← range_comp, Submodule.map_span, Submodule.map_span] at h
    refine h.trans (congrArg _ ?_)
    rw [← image_comp]
    exact image_congr fun w _ ↦ by simp [projLinear_inclLinear]

variable {T p} {X X' : SegalGamma} {l l' : ℕ}

/-- A family of embeddings keeps each disc in one fibre. -/
theorem unionIndex_toFun_eq (j : FramedEmbeddingFamily (T.fibreUnion p) X.card l)
    (i : Fin X.card) (x y : Disc n) (s t : TopologicalSimplex l) :
    T.unionIndex p (j.toFun i x s) = T.unionIndex p (j.toFun i y t) := by
  have : PreconnectedSpace (Disc n) :=
    Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  have : PreconnectedSpace (TopologicalSimplex l) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  exact PreconnectedSpace.constant inferInstance
    ((T.continuous_unionIndex p).comp (j.continuous_toFun i)) (x := (x, s)) (y := (y, t))

/-- The member in which a disc of a family of embeddings lies. -/
noncomputable def discIndex (j : FramedEmbeddingFamily (T.fibreUnion p) X.card l)
    (i : Fin X.card) : Fin T.index.card :=
  T.unionIndex p (j.toFun i ⟨0, Metric.mem_ball_self one_pos⟩ (stdSimplex.vertex 0))

theorem unionIndex_toFun (j : FramedEmbeddingFamily (T.fibreUnion p) X.card l) (i : Fin X.card)
    (x : Disc n) (s : TopologicalSimplex l) :
    T.unionIndex p (j.toFun i x s) = discIndex j i :=
  unionIndex_toFun_eq j i _ _ _ _

/-- One disc of a family of embeddings in the ambient space. -/
noncomputable def discAt (j : FramedEmbeddingFamily (T.fibreUnion p) X.card l) (i : Fin X.card) :
    DiscMap n l where
  toFun x s := inclLinear n T.fibreDim (j.toFun i x s).1.1
  homotopy := j.homotopy.comp ⟨fun q ↦ (((i, q.1.1), q.1.2), q.2), by fun_prop⟩
  smooth N := j.smooth_linear ((projLinear n N).comp ((inclLinear n T.fibreDim).comp
    (ContinuousLinearMap.fst ℝ _ ℝ))) i
  injective s x y h := by
    have hi := (T.coe_unionIndex p (j.toFun i x s)).symm.trans
      ((congrArg (fun c : Fin T.index.card ↦ (c : ℝ)) (unionIndex_toFun_eq j i x y s s)).trans
        (T.coe_unionIndex p (j.toFun i y s)))
    have h' : j.toFun i x s = j.toFun i y s := Subtype.ext (Prod.ext
      (Function.LeftInverse.injective projLinear_inclLinear h) hi)
    exact congrArg Prod.snd (j.injective s (a₁ := (i, x)) (a₂ := (i, y)) h' :)
  det_ne_zero q := j.det_ne_zero _
  homotopy_zero q := j.homotopy_zero _

theorem liesIn_discAt (j : FramedEmbeddingFamily (T.fibreUnion p) X.card l) (i : Fin X.card) :
    (discAt j i).LiesIn (T.member (discIndex j i)) (ContinuousMap.const _ p) := by
  have hm : ∀ x s, (inclLinear n T.fibreDim (j.toFun i x s).1.1, p) ∈
      (T.member (discIndex j i)).carrier := fun x s ↦
    unionIndex_toFun j i x s ▸ T.unionIndex_mem p (j.toFun i x s)
  refine ⟨hm, fun N x s e ↦ (j.fibreDeriv_linear ((projLinear n N).comp ((inclLinear n
    T.fibreDim).comp (ContinuousLinearMap.fst ℝ _ ℝ))) i x s e).trans
      (Finset.sum_congr rfl fun v _ ↦ congrArg (_ • ·) ?_)⟩
  show projLinear n N (inclLinear n T.fibreDim (T.unionVec p (j.toFun i x s) v).1) = _
  rw [T.unionVec_eq p (unionIndex_toFun j i x s) (hm x s), inclLinear_projLinear_vec]
  rfl

/-- A family of embeddings into the fibres as discs in the tuple over the parameter. -/
noncomputable def discsOfEmbedding (j : FramedEmbeddingFamily (T.fibreUnion p) X.card l) :
    DiscsInMembers T.member X l where
  map := ⟨fun i ↦ some (discIndex j i)⟩
  base := ContinuousMap.const _ p
  disc i _ := discAt j i
  inside i _ c hc := Option.some.inj hc ▸ liesIn_discAt j i
  disjoint i i' _ _ hne he x y s h := by
    have hi := (T.coe_unionIndex p (j.toFun i x s)).symm.trans
      ((congrArg (fun c : Fin T.index.card ↦ (c : ℝ)) ((unionIndex_toFun j i x s).trans
        ((Option.some.inj he).trans (unionIndex_toFun j i' y s).symm))).trans
        (T.coe_unionIndex p (j.toFun i' y s)))
    have h' : j.toFun i x s = j.toFun i' y s := Subtype.ext (Prod.ext
      (Function.LeftInverse.injective projLinear_inclLinear h) hi)
    exact hne (congrArg Prod.fst (j.injective s (a₁ := (i, x)) (a₂ := (i', y)) h') :)

theorem discsOfEmbedding_ne_none (j : FramedEmbeddingFamily (T.fibreUnion p) X.card l)
    (i : Fin X.card) : (discsOfEmbedding j).map.toFun i ≠ none :=
  Option.some_ne_none _

theorem discsOfEmbedding_base (j : FramedEmbeddingFamily (T.fibreUnion p) X.card l) :
    (discsOfEmbedding j).base = ContinuousMap.const _ p :=
  rfl

theorem discsOfEmbedding_comap (j : FramedEmbeddingFamily (T.fibreUnion p) X.card l)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    discsOfEmbedding (j.comap u) = (discsOfEmbedding j).comap u :=
  DiscsInMembers.ext (SegalGamma.Hom.ext (funext fun i ↦ congrArg some
    (unionIndex_toFun j i _ (u (stdSimplex.vertex 0))))) rfl fun _ _ _ ↦ rfl

theorem discsOfEmbedding_precomp (j : FramedEmbeddingFamily (T.fibreUnion p) X.card l)
    (f : RectilinearFamily n X' X l) (hf : f.IsActive) :
    discsOfEmbedding (j.precomp f hf) = (discsOfEmbedding j).precomp f := by
  refine DiscsInMembers.ext (SegalGamma.Hom.ext (funext fun i ↦ ?_)) rfl fun i h₁ h₂ ↦ ?_
  · show some (discIndex (j.precomp f hf) i) = (f.map.toFun i).bind fun c ↦ some (discIndex j c)
    rw [f.map_eq_target hf i]
    exact congrArg some (unionIndex_toFun j (f.target hf i) _ _)
  · refine DiscMap.ext (funext fun x ↦ funext fun s ↦ ?_) (ContinuousMap.ext fun q ↦ ?_)
    · rfl
    · rfl

theorem discsOfEmbedding_injective : Function.Injective
    (discsOfEmbedding : FramedEmbeddingFamily (T.fibreUnion p) X.card l → _) := fun j j' h ↦ by
  have key : ∀ {D D' : DiscsInMembers T.member X l}, D = D' → ∀ i h₁ h₂,
      D.map = D'.map ∧ D.disc i h₁ = D'.disc i h₂ := by
    rintro D _ rfl i h₁ h₂
    exact ⟨rfl, rfl⟩
  have hd : ∀ i, discIndex j i = discIndex j' i ∧ discAt j i = discAt j' i := fun i ↦ by
    obtain ⟨hm, hdisc⟩ := key h i (Option.some_ne_none _) (Option.some_ne_none _)
    exact ⟨Option.some.inj (congrArg (fun m : X ⟶ T.index ↦ m.toFun i) hm), hdisc⟩
  refine FramedEmbeddingFamily.ext (funext fun i ↦ funext fun x ↦ funext fun s ↦
    Subtype.ext (Prod.ext ?_ ?_)) (ContinuousMap.ext fun q ↦ ?_)
  · exact Function.LeftInverse.injective projLinear_inclLinear
      (congrFun (congrFun (congrArg DiscMap.toFun (hd i).2) x) s)
  · exact (T.coe_unionIndex p (j.toFun i x s)).symm.trans ((congrArg (fun c : Fin T.index.card ↦
      (c : ℝ)) ((unionIndex_toFun j i x s).trans ((hd i).1.trans
        (unionIndex_toFun j' i x s).symm))).trans (T.coe_unionIndex p (j'.toFun i x s)))
  · exact DFunLike.congr_fun (congrArg DiscMap.homotopy (hd q.1.1.1).2) ((q.1.1.2, q.1.2), q.2)

/-- Discs in the tuple over the parameter, none forgotten, come from embeddings into the
fibres. -/
theorem exists_discsOfEmbedding {d : DiscsInMembers T.member X l}
    (hd : ∀ i, d.map.toFun i ≠ none) (hb : d.base = ContinuousMap.const _ p) :
    ∃ j : FramedEmbeddingFamily (T.fibreUnion p) X.card l, discsOfEmbedding j = d := by
  choose c hc using fun i ↦ Option.ne_none_iff_exists'.1 (hd i)
  have hlies : ∀ i, (d.disc i (hd i)).LiesIn (T.member (c i)) d.base :=
    fun i ↦ d.inside i (hd i) _ (hc i)
  let v : Fin X.card → Disc n → TopologicalSimplex l → T.unionPoints p := fun i x s ↦
    ⟨(projLinear n T.fibreDim ((d.disc i (hd i)).toFun x s), (c i : ℝ)), c i, rfl, by
      have h := (hlies i).mem x s
      show (inclLinear n T.fibreDim (projLinear n T.fibreDim _), p) ∈ (T.member (c i)).carrier
      rw [T.inclLinear_projLinear_of_mem h]
      simpa [hb] using h⟩
  have hv : ∀ i x s, inclLinear n T.fibreDim (v i x s).1.1 = (d.disc i (hd i)).toFun x s :=
    fun i x s ↦ T.inclLinear_projLinear_of_mem ((hlies i).mem x s)
  have hidx : ∀ i x s, T.unionIndex p (v i x s) = c i := fun i x s ↦ T.unionIndex_eq p rfl
  let E := (Fin T.fibreDim → ℝ) × (Fin n → ℝ)
  let L := ContinuousLinearMap.inl ℝ E ℝ
  have hvL : ∀ i, (fun x s ↦ ((v i x s : T.unionPoints p) : E × ℝ)) = fun x s ↦
      L (projLinear n T.fibreDim ((d.disc i (hd i)).toFun x s)) + (0, (c i : ℝ)) :=
    fun i ↦ funext fun x ↦ funext fun s ↦ by simp [v, L]
  refine ⟨{
    toFun := v
    homotopy := ⟨fun q ↦ (d.disc q.1.1.1 (hd _)).homotopy ((q.1.1.2, q.1.2), q.2), ?_⟩
    smooth := fun i ↦ (hvL i).symm ▸
      discExtend_affine_smooth ((d.disc i (hd i)).smooth T.fibreDim) L _
    injective := ?_
    det_ne_zero := fun q ↦ (d.disc q.1.1.1 (hd _)).det_ne_zero _
    homotopy_zero := fun q ↦ (d.disc q.1.1 (hd _)).homotopy_zero _
    homotopy_one := ?_ }, ?_⟩
  · have h : Continuous fun r : Fin X.card × ((Disc n × TopologicalSimplex l) × I) ↦
        (d.disc r.1 (hd _)).homotopy r.2 :=
      continuous_prod_of_discrete_left.2 fun i ↦ (d.disc i (hd i)).homotopy.continuous
    exact h.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
      (((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
  · rintro s ⟨i, x⟩ ⟨i', y⟩ h
    have h' : (d.disc i (hd i)).toFun x s = (d.disc i' (hd i')).toFun y s :=
      (hv i x s).symm.trans ((congrArg (fun w : T.unionPoints p ↦
        inclLinear n T.fibreDim w.1.1) h).trans (hv i' y s))
    by_cases hii : i = i'
    · subst hii
      exact Prod.ext rfl ((d.disc i (hd i)).injective s h')
    · refine absurd h' (d.disjoint i i' _ _ hii ?_ x y s)
      rw [hc, hc, ← hidx i x s, ← hidx i' y s]
      exact congrArg (fun w ↦ some (T.unionIndex p w)) h
  · intro i x s e
    rw [hvL i, fibreDeriv_discExtend_affine ((d.disc i (hd i)).smooth T.fibreDim) L _ x s,
      (hlies i).2 T.fibreDim x s e]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul]
    refine congrArg (_ • ·) ?_
    have hmem : (inclLinear n T.fibreDim (v i x s).1.1, p) ∈ (T.member (c i)).carrier :=
      hidx i x s ▸ T.unionIndex_mem p (v i x s)
    show _ = T.unionVec p (v i x s) b
    rw [T.unionVec_eq p (hidx i x s) hmem]
    have hq : ∀ q q' : (T.member (c i)).carrier, q.1 = q'.1 →
        L (projLinear n T.fibreDim ((T.member (c i)).framing.vec q b)) =
          (projLinear n T.fibreDim ((T.member (c i)).framing.vec q' b), 0) := fun q q' h ↦ by
      rw [Subtype.ext h]
      rfl
    exact hq _ _ (Prod.ext (hv i x s).symm (by simp [hb]))
  · refine DiscsInMembers.ext (SegalGamma.Hom.ext (funext fun i ↦ ?_)) hb.symm fun i _ _ ↦ ?_
    · exact (congrArg some (hidx i _ _)).trans (hc i).symm
    · exact DiscMap.ext (funext fun x ↦ funext fun s ↦ hv i x s) (ContinuousMap.ext fun _ ↦ rfl)

end Canon.FamilyTuple
