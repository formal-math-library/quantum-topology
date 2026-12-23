import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.TopTest
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.Fullness
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.SortedSpanning

/-!
# The part of the top layer of a 2-arrow

A 2-arrow of degree `d` between the sorted sequences is an element of degree `d` of
`R(ν) ⊗ R(ν')` plus 2-arrows through lower sequences and ones with closed diagrams of positive
degree. When the layer has tests the element is unique, and it is multiplicative in the 2-arrow.

## Main statements

* `Canon.CategorifiedQuantumGroup.exists_layerPart`: the element exists.
* `Canon.CategorifiedQuantumGroup.eq_zero_of_mem_negligible`: it is unique.
-/

noncomputable section

open TensorProduct

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [Field k] {D : CartanDatum I}
  (R : RootDatum D X) (P : KLRParameters D k)

namespace CategorifiedQuantumGroup

open TwoPresentation KLR SignedIndex
open GradedTwoQuiver hiding degree source target

open scoped Classical

/-- The homogeneous parts of `R(ν) ⊗ R(ν')` are independent. -/
lemma iSupIndep_layerPiece (ν ν' : I →₀ ℕ) : iSupIndep (layerPiece P ν ν') := by
  let B := AddMonoidAlgebra (LayerAlgebra P ν ν') ℤ
  let F : LayerAlgebra P ν ν' →ₗ[k] B := TensorProduct.lift ((LinearMap.mul k B).compl₁₂
    ((AddMonoidAlgebra.mapAlgHom ℤ Algebra.TensorProduct.includeLeft).comp
      (degreeMap P ν)).toLinearMap
    ((AddMonoidAlgebra.mapAlgHom ℤ Algebra.TensorProduct.includeRight).comp
      (degreeMap P ν')).toLinearMap)
  have hF : ∀ n, ∀ x ∈ layerPiece P ν ν' n, F x = AddMonoidAlgebra.single n x := fun n x hx => by
    suffices h : layerPiece P ν ν' n ≤ LinearMap.eqLocus F (AddMonoidAlgebra.lsingle n) from h hx
    refine tensorPiece_le fun i a b ha hb => ?_
    show F (a ⊗ₜ b) = AddMonoidAlgebra.single n (a ⊗ₜ b)
    simp [F, (mem_degreePiece P ν).1 ha, (mem_degreePiece P ν').1 hb,
      -LaurentPolynomial.single_eq_C_mul_T]
    rw [AddMonoidAlgebra.single_mul_single, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      add_sub_cancel]
  intro n
  rw [Submodule.disjoint_def]
  intro x hx hx'
  let c : LayerAlgebra P ν ν' →ₗ[k] LayerAlgebra P ν ν' :=
    { toFun := fun y => (F y).coeff n
      map_add' := fun y z => by rw [map_add]; rfl
      map_smul' := fun a y => by rw [map_smul]; rfl }
  have h0 : (⨆ (e) (_ : e ≠ n), layerPiece P ν ν' e) ≤ LinearMap.ker c :=
    iSup₂_le fun e he y hy => by
      show (F y).coeff n = 0
      simp [hF e y hy, Ne.symm he, -LaurentPolynomial.single_eq_C_mul_T]
  have hc : (F x).coeff n = x := by simp [hF n x hx, -LaurentPolynomial.single_eq_C_mul_T]
  rw [← hc]
  exact LinearMap.mem_ker.1 (h0 hx')

/-- The combinations of products of elements of `R(ν)`, `R(ν')` and closed diagrams of degree at
least `m`, of degree `d` in all. -/
def boundedPiece (lam : X) (ν ν' : I →₀ ℕ) (m d : ℤ) :
    Submodule k (SortedAlgebra R P lam ν ν') :=
  Submodule.span k {r | ∃ i j l, m ≤ l ∧ i + j + l = d ∧ ∃ a ∈ degreePiece P ν i,
    ∃ b ∈ degreePiece P ν' j, ∃ π ∈ circlePiece R P lam l, a ⊗ₜ (b ⊗ₜ π) = r}

/-- The 2-arrows that count for nothing in degree `d` of the top layer. -/
def negligible (lam : X) (ν ν' : I →₀ ℕ) (d : ℤ) :
    Submodule k ((presentation R P).PathRing lam (sortedPaths (I := I) ν ν')) :=
  lowerSpan R P lam ν ν' ⊔
    (boundedPiece R P lam ν ν' 1 d).map (sortedMap R P lam ν ν').toLinearMap

variable {R P} {lam : X} {ν ν' : I →₀ ℕ}

lemma lowerSpan_le_negligible (d : ℤ) : lowerSpan R P lam ν ν' ≤ negligible R P lam ν ν' d :=
  le_sup_left

variable [P.IsCyclic]

/-- No closed diagram has negative degree. -/
lemma circlePiece_eq_bot {n : ℤ} (hn : n < 0) : circlePiece R P lam n = ⊥ := by
  rw [← range_circleClass, LinearMap.range_eq_bot]
  refine LinearMap.ext fun a => circleClass_eq_zero R P ?_
  refine (homogeneousDiagrams_nil_le R P lam n).trans (sup_le (Submodule.span_le.2 ?_) le_rfl) a.2
  rintro _ ⟨l, ⟨h₁, h₂⟩, rfl⟩
  have := (length_le_circleProdDegree R lam h₁).1
  omega

lemma sortedPiece_le_boundedPiece (d : ℤ) :
    sortedPiece R P lam ν ν' d ≤ boundedPiece R P lam ν ν' 0 d := by
  refine tensorPiece_le fun i a r ha hr => ?_
  suffices h : tensorPiece (degreePiece P ν') (circlePiece R P lam) (d - i) ≤
      (boundedPiece R P lam ν ν' 0 d).comap (TensorProduct.mk k _ _ a) from h hr
  refine tensorPiece_le fun j b π hb hπ => ?_
  show a ⊗ₜ (b ⊗ₜ π) ∈ boundedPiece R P lam ν ν' 0 d
  by_cases hl : 0 ≤ d - i - j
  · exact Submodule.subset_span ⟨i, j, _, hl, by ring, a, ha, b, hb, π, hπ, rfl⟩
  · rw [circlePiece_eq_bot (not_le.1 hl), Submodule.mem_bot] at hπ
    simp [hπ]

lemma boundedPiece_zero_le (d : ℤ) :
    (boundedPiece R P lam ν ν' 0 d).map (sortedMap R P lam ν ν').toLinearMap ≤
      (layerPiece P ν ν' d).map (layerMap R P lam ν ν').toLinearMap ⊔
        negligible R P lam ν ν' d := by
  rw [boundedPiece, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, j, l, hl, rfl, a, ha, b, hb, π, hπ, rfl⟩, rfl⟩
  rcases hl.eq_or_lt with rfl | hl
  · obtain ⟨c, rfl⟩ := exists_smul_one_of_mem_circlePiece R P lam hπ
    refine Submodule.mem_sup_left ⟨c • (a ⊗ₜ b),
      Submodule.smul_mem _ c (by simpa using tmul_mem_tensorPiece ha hb), ?_⟩
    simp [layerMap_tmul, tmul_smul]
  · exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_map_of_mem
      (Submodule.subset_span ⟨i, j, l, by omega, rfl, a, ha, b, hb, π, hπ, rfl⟩)))

omit [P.IsCyclic] in
lemma mul_mem_boundedPiece {m m' d d' : ℤ} {r r' : SortedAlgebra R P lam ν ν'}
    (hr : r ∈ boundedPiece R P lam ν ν' m d) (hr' : r' ∈ boundedPiece R P lam ν ν' m' d') :
    r * r' ∈ boundedPiece R P lam ν ν' (m + m') (d + d') := by
  refine (Submodule.mul_le.2 fun x hx y hy => ?_) (Submodule.mul_mem_mul hr hr')
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i, j, l, hl, rfl, a, ha, b, hb, π, hπ, rfl⟩ := hx
    obtain ⟨i', j', l', hl', rfl, a', ha', b', hb', π', hπ', rfl⟩ := hy
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    exact Submodule.subset_span ⟨i + i', j + j', l + l', by omega, by ring, _,
      SetLike.GradedMul.mul_mem ha ha', _, SetLike.GradedMul.mul_mem hb hb', _,
      SetLike.GradedMul.mul_mem hπ hπ', rfl⟩
  | zero_left y _ => simp
  | zero_right x _ => simp
  | add_left x y z _ _ _ h h' => rw [add_mul]; exact add_mem h h'
  | add_right x y z _ _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul_left c x y _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | smul_right c x y _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

omit [P.IsCyclic] in
lemma mul_mem_lowerSpan_right {q : (presentation R P).PathRing lam (sortedPaths (I := I) ν ν')}
    (hq : q ∈ lowerSpan R P lam ν ν')
    (p : (presentation R P).PathRing lam (sortedPaths (I := I) ν ν')) :
    q * p ∈ lowerSpan R P lam ν ν' := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨s, t, z, hz, a, b, ha, hb, rfl⟩ := hq
    obtain ⟨M, rfl⟩ := PathRing.mk_surjective p
    rw [← map_mul]
    have e : PathRing.single (S := presentation R P) s t (a * b) (mul_mem_diagrams ha hb) * M =
        ∑ u, PathRing.single (S := presentation R P) s u (a * (b * M.1 t u))
          (mul_mem_diagrams ha (mul_mem_diagrams hb (M.2 t u))) := Subtype.ext (by
      rw [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum]
      ext x y
      simp only [PathRing.single, Matrix.sum_apply]
      by_cases hx : x = s
      · subst hx
        simp [Matrix.single_apply, Finset.sum_ite_eq', mul_assoc]
      · simp [Ne.symm hx, Matrix.single_mul_apply_of_ne _ _ _ _ _ hx])
    rw [e, map_sum]
    exact sum_mem fun u _ => Submodule.subset_span
      ⟨s, u, z, hz, a, _, ha, mul_mem_diagrams hb (M.2 t u), rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

omit [P.IsCyclic] in
lemma mul_mem_lowerSpan_left {q : (presentation R P).PathRing lam (sortedPaths (I := I) ν ν')}
    (hq : q ∈ lowerSpan R P lam ν ν')
    (p : (presentation R P).PathRing lam (sortedPaths (I := I) ν ν')) :
    p * q ∈ lowerSpan R P lam ν ν' := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨s, t, z, hz, a, b, ha, hb, rfl⟩ := hq
    obtain ⟨M, rfl⟩ := PathRing.mk_surjective p
    rw [← map_mul]
    have e : M * PathRing.single (S := presentation R P) s t (a * b) (mul_mem_diagrams ha hb) =
        ∑ u, PathRing.single (S := presentation R P) u t (M.1 u s * a * b)
          (mul_mem_diagrams (mul_mem_diagrams (M.2 u s) ha) hb) := Subtype.ext (by
      rw [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum]
      ext x y
      simp only [PathRing.single, Matrix.sum_apply]
      by_cases hy : y = t
      · subst hy
        simp [Matrix.single_apply, Finset.sum_ite_eq', mul_assoc]
      · simp [Ne.symm hy, Matrix.mul_single_apply_of_ne _ _ _ _ _ hy])
    rw [e, map_sum]
    exact sum_mem fun u _ => Submodule.subset_span
      ⟨u, t, z, hz, _, b, mul_mem_diagrams (M.2 u s) ha, hb, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

omit [P.IsCyclic] in
lemma layerMap_eq_sortedMap_mem {d : ℤ} {x : LayerAlgebra P ν ν'}
    (hx : x ∈ layerPiece P ν ν' d) : ∃ r ∈ boundedPiece R P lam ν ν' 0 d,
      sortedMap R P lam ν ν' r = layerMap R P lam ν ν' x := by
  refine ⟨Algebra.TensorProduct.map (AlgHom.id k _) Algebra.TensorProduct.includeLeft x, ?_, rfl⟩
  suffices h : layerPiece P ν ν' d ≤ (boundedPiece R P lam ν ν' 0 d).comap
      (Algebra.TensorProduct.map (AlgHom.id k (KLRAlgebra P ν))
        Algebra.TensorProduct.includeLeft).toLinearMap from h hx
  refine tensorPiece_le fun i a b ha hb => ?_
  exact Submodule.subset_span
    ⟨i, d - i, 0, le_rfl, by ring, a, ha, b, hb, 1, SetLike.GradedOne.one_mem, rfl⟩

omit [P.IsCyclic] in
/-- The negligible 2-arrows absorb the elements of the layer. -/
lemma mul_layerMap_mem_negligible {d d' : ℤ}
    {q : (presentation R P).PathRing lam (sortedPaths (I := I) ν ν')}
    (hq : q ∈ negligible R P lam ν ν' d) {x : LayerAlgebra P ν ν'}
    (hx : x ∈ layerPiece P ν ν' d') :
    q * layerMap R P lam ν ν' x ∈ negligible R P lam ν ν' (d + d') ∧
      layerMap R P lam ν ν' x * q ∈ negligible R P lam ν ν' (d' + d) := by
  obtain ⟨u, hu, _, ⟨r, hr, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hq
  obtain ⟨r', hr', e⟩ := layerMap_eq_sortedMap_mem (R := R) (lam := lam) hx
  rw [add_mul, mul_add]
  refine ⟨add_mem (Submodule.mem_sup_left (mul_mem_lowerSpan_right hu _))
      (Submodule.mem_sup_right ?_), add_mem (Submodule.mem_sup_left (mul_mem_lowerSpan_left hu _))
      (Submodule.mem_sup_right ?_)⟩
  · exact ⟨r * r', by simpa using mul_mem_boundedPiece hr hr', by simp [e]⟩
  · exact ⟨r' * r, by simpa using mul_mem_boundedPiece hr' hr, by simp [e]⟩

omit [P.IsCyclic] in
/-- The negligible 2-arrows are closed under products. -/
lemma mul_mem_negligible {d d' : ℤ}
    {q q' : (presentation R P).PathRing lam (sortedPaths (I := I) ν ν')}
    (hq : q ∈ negligible R P lam ν ν' d) (hq' : q' ∈ negligible R P lam ν ν' d') :
    q * q' ∈ negligible R P lam ν ν' (d + d') := by
  obtain ⟨u, hu, _, ⟨r, hr, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hq
  obtain ⟨u', hu', _, ⟨r', hr', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hq'
  rw [add_mul, mul_add, mul_add]
  refine add_mem (add_mem ?_ ?_) (add_mem ?_ (Submodule.mem_sup_right ?_))
  · exact Submodule.mem_sup_left (mul_mem_lowerSpan_right hu _)
  · exact Submodule.mem_sup_left (mul_mem_lowerSpan_right hu _)
  · exact Submodule.mem_sup_left (mul_mem_lowerSpan_left hu' _)
  · refine ⟨r * r', ?_, by simp⟩
    have h := mul_mem_boundedPiece hr hr'
    refine Submodule.span_mono ?_ h
    rintro _ ⟨i, j, l, hl, h⟩
    exact ⟨i, j, l, by omega, h⟩

/-- Every 2-arrow of degree `d` has a part in the top layer. -/
theorem exists_layerPart {d : ℤ}
    {q : (presentation R P).PathRing lam (sortedPaths (I := I) ν ν')}
    (hq : q ∈ PathRing.homogeneous d) :
    ∃ x ∈ layerPiece P ν ν' d, q - layerMap R P lam ν ν' x ∈ negligible R P lam ν ν' d := by
  set T := (layerPiece P ν ν' d).map (layerMap R P lam ν ν').toLinearMap ⊔
    negligible R P lam ν ν' d with hT
  suffices h : q ∈ T by
    obtain ⟨_, ⟨x, hx, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 h
    exact ⟨x, hx, by simpa using hu⟩
  rw [← mul_one q, ← one_mul q, ← PathRing.sum_unit, Finset.sum_mul, Finset.sum_mul]
  refine sum_mem fun s _ => ?_
  rw [Finset.mul_sum]
  refine sum_mem fun t _ => ?_
  obtain ⟨a, ha, e⟩ := PathRing.exists_single_of_mem_homogeneous hq s t
  rw [e]
  obtain ⟨c, b, hb, hc, hcb, hab⟩ := exists_sub_mem_shortSpan (sortedSpanning R P lam) s t ha
  have hb' : PathRing.mk (PathRing.single (S := presentation R P) s t b
      (homogeneousDiagrams_le _ _ _ _ hb)) ∈ T :=
    hcb ▸ boundedPiece_zero_le _ (Submodule.mem_map_of_mem (sortedPiece_le_boundedPiece _ hc))
  refine (T.sub_mem_iff_left hb').1 (Submodule.mem_sup_right (lowerSpan_le_negligible d ?_))
  rw [← map_sub]
  let ι : (quiver R).diagrams k (sortedPaths ν ν' s) (sortedPaths ν ν' t) →ₗ[k]
      (presentation R P).PathRing lam (sortedPaths (I := I) ν ν') :=
    { toFun := fun e => PathRing.mk (PathRing.single (S := presentation R P) s t e.1 e.2)
      map_add' := fun e e' => by
        rw [← map_add]
        exact congrArg _ (Subtype.ext (Matrix.single_add s t _ _))
      map_smul' := fun r e => by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg _ (Subtype.ext (Matrix.smul_single r s t _).symm) }
  have h : shortSpan R P lam (size ν + size ν') (sortedPaths ν ν' s) (sortedPaths ν ν' t) ≤
      ((lowerSpan R P lam ν ν').comap ι).map (Submodule.subtype _) := by
    refine shortSpan_le (fun z e e' hz he he' => ?_) fun r hr => ?_
    · refine ⟨⟨e * e', mul_mem_diagrams he he'⟩,
        Submodule.subset_span ⟨s, t, z, ⟨hz.le, fun h => ?_⟩, e, e', he, he', rfl⟩, rfl⟩
      have h' := congrArg Multiset.card h
      simp only [Multiset.coe_card, Multiset.card_add, Multiset.card_map] at h'
      exact hz.ne h'
    · refine ⟨⟨r, relations_le_diagrams lam _ _ hr⟩, ?_, rfl⟩
      show PathRing.mk _ ∈ lowerSpan R P lam ν ν'
      rw [show PathRing.mk (PathRing.single (S := presentation R P) (π := sortedPaths (I := I) ν ν')
          s t r _) = (0 : (presentation R P).PathRing lam _) from ?_]
      · exact zero_mem _
      · refine (PathRing.mk_eq_iff (N := 0)).2 (fun u v => ?_) |>.trans (map_zero _)
        show Matrix.single s t r u v - 0 ∈ _
        rw [sub_zero, Matrix.single_apply]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; exact hr
        · exact zero_mem _
  obtain ⟨⟨e', he'⟩, hmem, hee⟩ := h hab
  have hmem' : ι ⟨e', he'⟩ ∈ lowerSpan R P lam ν ν' := hmem
  convert hmem' using 1
  refine congrArg _ (Subtype.ext ?_)
  show Matrix.single s t a - Matrix.single s t b = Matrix.single s t e'
  rw [show e' = a - b from hee]
  exact (map_sub (Matrix.singleAddMonoidHom s t) a b).symm

omit [P.IsCyclic] in
/-- With tests only zero is negligible in the layer. -/
theorem eq_zero_of_mem_negligible (h : HasTopTests R P lam) {d : ℤ} {x : LayerAlgebra P ν ν'}
    (hx : x ∈ layerPiece P ν ν' d)
    (hxd : layerMap R P lam ν ν' x ∈ negligible R P lam ν ν' d) : x = 0 := by
  obtain ⟨K, hK⟩ := h ν ν' d
  obtain ⟨c, hc⟩ := hK.exists_scalar
  have key : (boundedPiece R P lam ν ν' 1 d).map (sortedMap R P lam ν ν').toLinearMap ≤
      (⨆ e < d, layerPiece P ν ν' e).map (layerMap R P lam ν ν').toLinearMap ⊔ K := by
    rw [boundedPiece, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, j, l, hl, rfl, a, ha, b, hb, π, hπ, rfl⟩, rfl⟩
    refine Submodule.mem_sup.2 ⟨_, Submodule.mem_map_of_mem (Submodule.smul_mem _ (c π)
      (Submodule.mem_iSup_of_mem (i + j) (Submodule.mem_iSup_of_mem (by omega)
        (tmul_mem_tensorPiece ha hb)))), _, hc a b π, ?_⟩
    simp
  have hle : (⨆ e < d, layerPiece P ν ν' e) ≤ ⨆ e ≤ d, layerPiece P ν ν' e :=
    iSup₂_le fun e he => le_iSup₂_of_le e he.le le_rfl
  obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1
    ((sup_le (hK.lowerSpan_le.trans le_sup_right) key) hxd)
  obtain ⟨y, hy, rfl⟩ := hu
  have h0 : x - y = 0 := hK.eq_zero_of_mem _
    (sub_mem (Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem le_rfl hx)) (hle hy)) (by
      rw [map_sub, ← e]
      simpa using hv)
  rw [sub_eq_zero] at h0
  refine Submodule.disjoint_def.1 (iSupIndep_layerPiece P ν ν' d) x hx ?_
  exact (iSup₂_le fun e he => le_iSup₂_of_le e he.ne le_rfl :
    (⨆ e < d, layerPiece P ν ν' e) ≤ _) (h0 ▸ hy)

end CategorifiedQuantumGroup

end Canon

end
