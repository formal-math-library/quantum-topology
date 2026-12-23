import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial

/-!
# A prism inside a simplex

Numbering the vertices `(i, e)` of `[l] × [1]` by `i + e (l + 1)` embeds the prism `Δ[l] ⊗ Δ[1]`
into `Δ[2l + 1]`. A map of the prism into a Kan complex extends along this embedding, and on
realisations the embedding is given by cumulative sums: the sums of the coordinates up to the
`k`-th vertex are the minima, then the maxima, of those of the two factors.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Finset
open scoped unitInterval

universe u

namespace Canon

/-- The vertices of a simplex of a prism, numbered in the simplex which contains the prism. -/
def prismJoin {a : SimplexCategory} {l : ℕ} (θ : a ⟶ ⦋l⦌) (e : a ⟶ ⦋1⦌) : a ⟶ ⦋2 * l + 1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun m ↦ ⟨(θ.toOrderHom m : ℕ) + (e.toOrderHom m : ℕ) * (l + 1), by
      have h₁ := (θ.toOrderHom m).2
      have h₂ := (e.toOrderHom m).2
      simp only [SimplexCategory.len_mk] at h₁ h₂ ⊢
      have h₃ : (e.toOrderHom m : ℕ) = 0 ∨ (e.toOrderHom m : ℕ) = 1 := by omega
      rcases h₃ with h₃ | h₃ <;> simp [h₃] <;> omega⟩,
    fun m m' h ↦ Fin.mk_le_mk.2 (add_le_add (θ.toOrderHom.monotone h)
      (Nat.mul_le_mul_right _ (e.toOrderHom.monotone h)))⟩

/-- The embedding of a prism into a simplex. -/
def prismInclusion (l : ℕ) : (Δ[l] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2 * l + 1] where
  app _ := ↾fun x ↦ SSet.stdSimplex.objEquiv.symm
    (prismJoin (SSet.stdSimplex.objEquiv x.1) (SSet.stdSimplex.objEquiv x.2))
  naturality _ _ _ := rfl

instance mono_prismInclusion (l : ℕ) : Mono (prismInclusion l) :=
  have : ∀ a, Mono ((prismInclusion l).app a) := fun a ↦ (mono_iff_injective _).2 fun x y h ↦ by
    have h' : ∀ m, (SSet.stdSimplex.asOrderHom x.1 m : ℕ) +
        (SSet.stdSimplex.asOrderHom x.2 m : ℕ) * (l + 1) = (SSet.stdSimplex.asOrderHom y.1 m : ℕ) +
          (SSet.stdSimplex.asOrderHom y.2 m : ℕ) * (l + 1) := fun m ↦
      congrArg (fun z ↦ (SSet.stdSimplex.asOrderHom z m : ℕ)) h
    have key : ∀ m, SSet.stdSimplex.asOrderHom x.1 m = SSet.stdSimplex.asOrderHom y.1 m ∧
        SSet.stdSimplex.asOrderHom x.2 m = SSet.stdSimplex.asOrderHom y.2 m := fun m ↦ by
      have h₁ := (SSet.stdSimplex.asOrderHom x.1 m).2
      have h₂ := (SSet.stdSimplex.asOrderHom y.1 m).2
      have hd := congrArg (· / (l + 1)) (h' m)
      have hr := congrArg (· % (l + 1)) (h' m)
      simp only [Nat.add_mul_div_right _ _ (Nat.succ_pos l), Nat.add_mul_mod_self_right,
        Nat.div_eq_of_lt h₁, Nat.div_eq_of_lt h₂, zero_add, Nat.mod_eq_of_lt h₁,
        Nat.mod_eq_of_lt h₂] at hd hr
      exact ⟨Fin.ext hr, Fin.ext hd⟩
    refine Prod.ext ?_ ?_ <;> refine SSet.stdSimplex.objEquiv.injective ?_ <;> ext m
    exacts [congrArg Fin.val (key m).1, congrArg Fin.val (key m).2]
  NatTrans.mono_of_mono_app _

/-- A standard simplex is weakly equivalent to a point. -/
theorem isWeakEquivalence_from_stdSimplex (m : ℕ) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.{u}.from Δ[m]) := by
  let x₀ : (Δ[0] : SSet.{u}) ⟶ Δ[m] :=
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1)))
  have H₀ : SSet.ι₀ ≫ simplexContraction m = SSet.stdSimplex.isTerminalObj₀.from Δ[m] ≫ x₀ := by
    apply SSet.hom_ext; intro l; ext x; apply SSet.stdSimplex.objEquiv.injective; ext k; rfl
  have H₁ : SSet.ι₁ ≫ simplexContraction m = 𝟙 Δ[m] := by
    apply SSet.hom_ext; intro l; ext x; apply SSet.stdSimplex.objEquiv.injective; ext k; rfl
  exact .of_isHomotopic (g := x₀) (.of_homotopy (simplexContraction m) H₀ H₁)
    (.of_eq (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The embedding of a prism into a simplex is a weak equivalence. -/
theorem isWeakEquivalence_prismInclusion (l : ℕ) :
    IsWeakEquivalence (prismInclusion.{u} l) := by
  let e : (Δ[l] : SSet.{u}) ⊗ Δ[0] ≅ Δ[l] :=
    { hom := CartesianMonoidalCategory.fst _ _
      inv := CartesianMonoidalCategory.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
      hom_inv_id := CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) }
  have : IsIso e.hom := e.isIso_hom
  refine (IsWeakEquivalence.comp_iff_left (isWeakEquivalence_from_stdSimplex _)).1 ?_
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (prismInclusion l ≫ _)
    ((Δ[l] : SSet.{u}) ◁ SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
      e.hom ≫ SSet.stdSimplex.isTerminalObj₀.from _)]
  exact (IsWeakEquivalence.stdSimplex_one.whiskerLeft _).comp
    ((IsWeakEquivalence.of_isIso _).comp (isWeakEquivalence_from_stdSimplex _))

/-- A map of a prism into a Kan complex extends to the simplex containing the prism. -/
theorem exists_prism_extension {X : SSet.{u}} [SSet.KanComplex X] {l : ℕ}
    (γ : (Δ[l] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    ∃ x : X _⦋2 * l + 1⦌, ∀ {a : SimplexCategory} (θ : a ⟶ ⦋l⦌) (e : a ⟶ ⦋1⦌),
      γ.app (op a) (SSet.stdSimplex.objEquiv.symm θ, SSet.stdSimplex.objEquiv.symm e) =
        X.map (prismJoin θ e).op x := by
  obtain ⟨v, hv⟩ := exists_extension_of_isWeakEquivalence (prismInclusion l)
    (isWeakEquivalence_prismInclusion l) γ
  refine ⟨SSet.yonedaEquiv v, fun {a} θ e ↦ ?_⟩
  rw [← hv]
  exact (SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv v) (prismJoin θ e)).symm.trans
    (by rw [Equiv.symm_apply_apply]; rfl) |>.symm

namespace TopologicalSimplex

/-- The sum of the coordinates of the vertices below a bound. -/
noncomputable def prefixSum {l : ℕ} (t : TopologicalSimplex l) (i : ℕ) : ℝ :=
  ∑ j : Fin (l + 1), if (j : ℕ) < i then t.1 j else 0

/-- The sums of coordinates increase with the bound. -/
theorem monotone_prefixSum {l : ℕ} (t : TopologicalSimplex l) : Monotone (prefixSum t) :=
  fun a b h ↦ sum_le_sum fun j _ ↦ by
    by_cases ha : (j : ℕ) < a
    · rw [if_pos ha, if_pos (ha.trans_le h)]
    · rw [if_neg ha]
      split_ifs
      exacts [t.2.1 j, le_rfl]

/-- The sum of all coordinates is one. -/
theorem prefixSum_last {l : ℕ} (t : TopologicalSimplex l) {i : ℕ} (h : l < i) :
    prefixSum t i = 1 :=
  (sum_congr rfl fun j _ ↦ if_pos (by omega)).trans t.2.2

/-- The empty sum of coordinates. -/
theorem prefixSum_zero {l : ℕ} (t : TopologicalSimplex l) : prefixSum t 0 = 0 := by
  simp [prefixSum]

/-- The sum of the coordinates up to a vertex. -/
theorem prefixSum_succ {l : ℕ} (t : TopologicalSimplex l) (j : Fin (l + 1)) :
    prefixSum t (j + 1) = prefixSum t j + t.1 j := by
  rw [prefixSum, prefixSum, ← sum_ite_eq' univ j t.1 |>.trans (if_pos (mem_univ j)),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
  · rw [if_pos (Nat.lt_succ_of_lt hij), if_pos hij,
      if_neg (fun e : i = j ↦ hij.ne (congrArg Fin.val e)), add_zero]
  · simp [Fin.ext hij]
  · rw [if_neg (by omega), if_neg (by omega),
      if_neg (fun e : i = j ↦ hij.ne' (congrArg Fin.val e)), add_zero]

/-- A point of a simplex is determined by its sums of coordinates. -/
theorem ext_prefixSum {l : ℕ} {t t' : TopologicalSimplex l}
    (h : ∀ i ≤ l + 1, prefixSum t i = prefixSum t' i) : t = t' := by
  refine Subtype.ext (funext fun j ↦ ?_)
  have h₁ := h (j + 1) (by omega)
  rw [prefixSum_succ, prefixSum_succ, h j (by omega)] at h₁
  exact add_left_cancel h₁

/-- The sums of coordinates of an image are sums over preimages. -/
theorem prefixSum_map {a b : SimplexCategory} (f : a ⟶ b) (s : TopologicalSimplex a.len) (i : ℕ) :
    prefixSum (map f s) i = ∑ m, if (f.toOrderHom m : ℕ) < i then s.1 m else 0 := by
  have : ∀ j, (map f s).1 j = ∑ m, if f.toOrderHom m = j then s.1 m else 0 := fun j ↦ by
    change FunOnFinite.linearMap ℝ ℝ f.toOrderHom s.1 j = _
    rw [FunOnFinite.linearMap_apply_apply, sum_filter]
  simp only [prefixSum, this]
  calc ∑ j : Fin (b.len + 1),
      (if (j : ℕ) < i then ∑ m, if f.toOrderHom m = j then s.1 m else 0 else 0)
    _ = ∑ j, ∑ m, if f.toOrderHom m = j then (if (j : ℕ) < i then s.1 m else 0) else 0 :=
      sum_congr rfl fun j _ ↦ by
        by_cases hj : (j : ℕ) < i <;> simp [hj]
    _ = _ := by rw [sum_comm]; simp

/-- The coordinates of a point of the prism in the simplex containing it. -/
noncomputable def prismSum {l : ℕ} (p : TopologicalSimplex l × I) (k : ℕ) : ℝ :=
  if k ≤ l + 1 then min (prefixSum p.1 k) (1 - p.2)
  else max (prefixSum p.1 (k - (l + 1))) (1 - p.2)

/-- The cumulative sums along the simplex containing a prism increase. -/
theorem monotone_prismSum {l : ℕ} (p : TopologicalSimplex l × I) : Monotone (prismSum p) := by
  intro a b h
  rw [prismSum, prismSum]
  split_ifs with ha hb hb
  · exact min_le_min_right _ (monotone_prefixSum p.1 h)
  · exact (min_le_right _ _).trans (le_max_right _ _)
  · omega
  · exact max_le_max_right _ (monotone_prefixSum p.1 (by omega))

/-- The embedding of a prism into a simplex, on realisations. -/
noncomputable def prismMap (l : ℕ) :
    C(TopologicalSimplex l × I, TopologicalSimplex (2 * l + 1)) where
  toFun p := ⟨fun k ↦ prismSum p (k + 1) - prismSum p k,
    fun k ↦ sub_nonneg.2 (monotone_prismSum p (Nat.le_succ _)), by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ prismSum p (k + 1) - prismSum p k),
        sum_range_sub (prismSum p)]
      have hu := p.2.2
      simp only [prismSum, Nat.zero_le, if_true, prefixSum_zero, if_neg
        (show ¬ 2 * l + 1 + 1 ≤ l + 1 by omega), prefixSum_last p.1
        (show l < 2 * l + 1 + 1 - (l + 1) by omega)]
      rw [min_eq_left (by linarith [hu.2]), max_eq_left (by linarith [hu.1])]
      ring⟩
  continuous_toFun := by
    have h : ∀ k, Continuous fun p : TopologicalSimplex l × I ↦ prismSum p k := fun k ↦ by
      have hP : ∀ i, Continuous fun p : TopologicalSimplex l × I ↦ prefixSum p.1 i := fun i ↦
        continuous_finsetSum _ fun j _ ↦ by
          split_ifs
          · exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
          · exact continuous_const
      have hu : Continuous fun p : TopologicalSimplex l × I ↦ (1 - p.2 : ℝ) := by fun_prop
      by_cases hk : k ≤ l + 1
      · simpa only [prismSum, if_pos hk] using (hP k).min hu
      · simpa only [prismSum, if_neg hk] using (hP _).max hu
    exact Continuous.subtype_mk (continuous_pi fun k ↦ (h _).sub (h _)) _

/-- The sums of coordinates along the simplex containing a prism. -/
theorem prefixSum_prismMap {l : ℕ} (p : TopologicalSimplex l × I) {i : ℕ}
    (hi : i ≤ 2 * l + 1 + 1) : prefixSum (prismMap l p) i = prismSum p i := by
  change (∑ j : Fin (2 * l + 1 + 1), if (j : ℕ) < i then
    prismSum p ((j : ℕ) + 1) - prismSum p j else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < i then prismSum p (k + 1) - prismSum p k else 0),
    ← sum_filter, show (range (2 * l + 1 + 1)).filter (· < i) = range i by
      ext k; simp only [mem_filter, mem_range]; omega, sum_range_sub, sub_eq_self]
  simp [prismSum, prefixSum_zero]
  linarith [p.2.2.2]

/-- On a simplex of the prism the embedding is the map of its numbered vertices. -/
theorem prismMap_map {a : SimplexCategory} {l : ℕ} (θ : a ⟶ ⦋l⦌) (e : a ⟶ ⦋1⦌)
    (s : TopologicalSimplex a.len) :
    prismMap l (map θ s, Bordism.edgeParam (L := op a) (SSet.stdSimplex.objEquiv.symm e) s) =
      map (prismJoin θ e) s := by
  let u : I := Bordism.edgeParam (L := op a) (SSet.stdSimplex.objEquiv.symm e) s
  have hu : (u : ℝ) = (map e s).1 1 := by
    change (map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm e)) s).1 1 = _
    rw [Equiv.apply_symm_apply]
  change prismMap l (map θ s, u) = _
  -- the two initial segments of vertices are nested
  have he : 1 - (u : ℝ) = ∑ m, if (e.toOrderHom m : ℕ) < 1 then s.1 m else 0 := by
    rw [← prefixSum_map, prefixSum, Fin.sum_univ_two]
    have h₁ : (map e s).1 0 + (map e s).1 1 = 1 :=
      (Fin.sum_univ_two (map e s).1).symm.trans (map e s).2.2
    rw [hu]
    norm_num
    linarith
  let A := fun k m ↦ (θ.toOrderHom m : ℕ) < k
  let B := fun m ↦ (e.toOrderHom m : ℕ) < 1
  have nest : ∀ k, (∀ m, A k m → B m) ∨ ∀ m, B m → A k m := fun k ↦ by
    by_contra hc
    simp only [not_or, not_forall] at hc
    obtain ⟨⟨m, hA, hB⟩, m', hB', hA'⟩ := hc
    rcases le_total m m' with h | h
    · exact hB
        ((Fin.val_le_of_le (e.toOrderHom.monotone h) : _ ≤ (e.toOrderHom m' : ℕ)).trans_lt hB')
    · exact hA'
        ((Fin.val_le_of_le (θ.toOrderHom.monotone h) : _ ≤ (θ.toOrderHom m : ℕ)).trans_lt hA)
  have mono : ∀ P Q : Fin (a.len + 1) → Prop, [DecidablePred P] → [DecidablePred Q] →
      (∀ m, P m → Q m) → (∑ m, if P m then s.1 m else 0) ≤ ∑ m, if Q m then s.1 m else 0 :=
    fun P Q _ _ h ↦ sum_le_sum fun m _ ↦ by
      by_cases hP : P m
      · rw [if_pos hP, if_pos (h m hP)]
      · rw [if_neg hP]
        split_ifs
        exacts [s.2.1 m, le_rfl]
  refine ext_prefixSum fun i hi ↦ ?_
  rw [prefixSum_map]
  rw [prefixSum_prismMap _ hi, prismSum, prefixSum_map, prefixSum_map, he]
  have hθ : ∀ m, (θ.toOrderHom m : ℕ) < l + 1 := fun m ↦ (θ.toOrderHom m).2
  have he₁ : ∀ m, (e.toOrderHom m : ℕ) < 2 := fun m ↦ (e.toOrderHom m).2
  have hJ : ∀ m, ((prismJoin θ e).toOrderHom m : ℕ) =
      (θ.toOrderHom m : ℕ) + (e.toOrderHom m : ℕ) * (l + 1) := fun _ ↦ rfl
  simp only [hJ]
  split_ifs with hik
  · rcases nest i with h | h
    · rw [min_eq_left (mono _ _ h)]
      refine sum_congr rfl fun m _ ↦ if_congr ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩ rfl rfl
      · rw [Nat.lt_one_iff.1 (h m hm), zero_mul, add_zero]; exact hm
      · exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hm
    · rw [min_eq_right (mono _ _ h)]
      refine sum_congr rfl fun m _ ↦ if_congr ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩ rfl rfl
      · rw [Nat.lt_one_iff.1 hm, zero_mul, add_zero]; exact h m hm
      · rcases Nat.lt_succ_iff.1 (he₁ m) |>.lt_or_eq with hz | hz
        · exact hz
        · rw [hz] at hm; omega
  · have key : ∀ m, (θ.toOrderHom m : ℕ) + (e.toOrderHom m : ℕ) * (l + 1) < i ↔
        A (i - (l + 1)) m ∨ B m := fun m ↦ by
      have h₁ := hθ m
      have h₂ := he₁ m
      simp only [A, B]
      rcases (show (e.toOrderHom m : ℕ) = 0 ∨ (e.toOrderHom m : ℕ) = 1 by omega) with h₃ | h₃ <;>
        rw [h₃] <;> omega
    rcases nest (i - (l + 1)) with h | h
    · rw [max_eq_right (mono _ _ h)]
      refine sum_congr rfl fun m _ ↦ if_congr ?_ rfl rfl
      rw [key]
      exact ⟨Or.inr, fun h' ↦ h'.elim (h m) id⟩
    · rw [max_eq_left (mono _ _ h)]
      refine sum_congr rfl fun m _ ↦ if_congr ?_ rfl rfl
      rw [key]
      exact ⟨Or.inl, fun h' ↦ h'.elim id (h m)⟩

/-- The ends of a prism are the faces of the first and of the last vertices. -/
theorem prismMap_end {l : ℕ} (t : TopologicalSimplex l) (v : Fin 2) (u : I)
    (hu : (u : ℝ) = (v : ℕ)) :
    prismMap l (t, u) = map (prismJoin (𝟙 ⦋l⦌) (SimplexCategory.const ⦋l⦌ ⦋1⦌ v)) t := by
  rw [← prismMap_map, map_id, ContinuousMap.id_apply]
  exact congrArg (fun w ↦ prismMap l (t, w))
    (Subtype.ext (hu.trans (Bordism.edgeParam_const (L := op ⦋l⦌) v t).symm))

/-- Adding the coordinates of the two vertices over each vertex projects the simplex containing a
prism to the first factor. -/
noncomputable def prismFst (l : ℕ) : C(TopologicalSimplex (2 * l + 1), TopologicalSimplex l) where
  toFun w := ⟨fun i ↦ w.1 ⟨i, by omega⟩ + w.1 ⟨i + (l + 1), by omega⟩,
    fun i ↦ add_nonneg (w.2.1 _) (w.2.1 _), by
      rw [sum_add_distrib]
      refine Eq.trans ?_ w.2.2
      rw [← (finCongr (show l + 1 + (l + 1) = 2 * l + 1 + 1 by omega)).sum_comp w.1,
        Fin.sum_univ_add (a := l + 1) (b := l + 1)]
      refine congrArg₂ (· + ·) (sum_congr rfl fun i _ ↦ congrArg w.1 (Fin.ext rfl))
        (sum_congr rfl fun i _ ↦ congrArg w.1 (Fin.ext ?_))
      simp⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun (i : Fin (l + 1)) ↦
    ((continuous_apply (⟨i, by omega⟩ : Fin (2 * l + 1 + 1))).comp continuous_subtype_val).add
      ((continuous_apply (⟨i + (l + 1), by omega⟩ : Fin (2 * l + 1 + 1))).comp
        continuous_subtype_val)) _

/-- The sum of the coordinates of the last half of the vertices projects the simplex containing a
prism to the second factor. -/
noncomputable def prismSnd (l : ℕ) : C(TopologicalSimplex (2 * l + 1), I) where
  toFun w := ⟨1 - prefixSum w (l + 1), by
    have h₁ := monotone_prefixSum w (show l + 1 ≤ 2 * l + 1 + 1 by omega)
    have h₂ := monotone_prefixSum w (Nat.zero_le (l + 1))
    rw [prefixSum_last w (Nat.lt_succ_self _)] at h₁
    rw [prefixSum_zero] at h₂
    exact ⟨sub_nonneg.2 h₁, sub_le_self _ h₂⟩⟩
  continuous_toFun := Continuous.subtype_mk (continuous_const.sub
    (continuous_finsetSum _ fun j _ ↦ by
      split_ifs
      · exact (continuous_apply j).comp continuous_subtype_val
      · exact continuous_const)) _

/-- The projection to the first factor inverts the embedding of the prism. -/
theorem prismFst_prismMap {l : ℕ} (p : TopologicalSimplex l × I) :
    prismFst l (prismMap l p) = p.1 := by
  refine Subtype.ext (funext fun i ↦ ?_)
  change (prismSum p (i + 1) - prismSum p i) +
    (prismSum p (i + (l + 1) + 1) - prismSum p (i + (l + 1))) = _
  have hfst : ∀ k ≤ l + 1, prismSum p k = min (prefixSum p.1 k) (1 - p.2) := fun k hk ↦ if_pos hk
  have hsnd : ∀ k, prismSum p (k + (l + 1)) = max (prefixSum p.1 k) (1 - p.2) := fun k ↦ by
    rcases k with - | k
    · rw [prismSum, if_pos (by omega), prefixSum_zero, Nat.zero_add,
        prefixSum_last _ (Nat.lt_succ_self _), min_eq_right (sub_le_self _ p.2.2.1),
        max_eq_right (sub_nonneg.2 p.2.2.2)]
    · rw [prismSum, if_neg (by omega), show k + 1 + (l + 1) - (l + 1) = k + 1 by omega]
  rw [hfst _ (by omega), hfst _ (by omega), hsnd, show (i : ℕ) + (l + 1) + 1 = i + 1 + (l + 1) by
    omega, hsnd, sub_add_sub_comm, min_add_max, min_add_max, add_sub_add_right_eq_sub,
    prefixSum_succ, add_sub_cancel_left]

/-- The projection to the second factor inverts the embedding of the prism. -/
theorem prismSnd_prismMap {l : ℕ} (p : TopologicalSimplex l × I) :
    prismSnd l (prismMap l p) = p.2 := by
  refine Subtype.ext ?_
  change 1 - prefixSum (prismMap l p) (l + 1) = _
  rw [prefixSum_prismMap _ (by omega), prismSum, if_pos le_rfl,
    prefixSum_last _ (Nat.lt_succ_self _), min_eq_right (sub_le_self _ p.2.2.1), sub_sub_cancel]

end TopologicalSimplex

end Canon
