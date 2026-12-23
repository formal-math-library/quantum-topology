import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CylinderDegree

/-!
# Degrees of two fields on a chain in pieces

Let a chain be a combination of pieces, each with a homotopy without zeros between two fields that
is the straight segment on the boundary of the piece, and of a part in a set where that segment has
no zero. If the fields agree on the boundary of the chain they have equal degrees there, for every
chain off zero with their boundary values.

## Main results

* `Canon.FieldDegree.sphereDegree_fieldPush_eq_of_pieces`
-/

noncomputable section

open Set

namespace Canon.FieldDegree

/-- Fields joined piece by piece, along segments at the boundaries of the pieces, and equal on the
boundary of the chain have the same degree on it. -/
theorem sphereDegree_fieldPush_eq_of_pieces {E B K : Set (EuclideanSpace ℝ (Fin 3))}
    {x x' : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))}
    (hx : ContinuousOn x E) (hx' : ContinuousOn x' E) (hBE : B ⊆ E)
    (hseg : ∀ p ∈ B, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • x p + s • x' p ≠ 0) (hKB : K ⊆ B)
    (hK : EqOn x x' K) {ι : Type*} (I : Finset ι) (n : ι → ℤ) {X : ι → Type}
    [∀ i, TopologicalSpace (X i)] (π : ∀ i, C(X i, (EuclideanSpace ℝ (Fin 3))))
        (hπ : ∀ i a, π i a ∈ E)
    (G : ∀ i, C(X i × ℝ, (EuclideanSpace ℝ (Fin 3)))) (hG : ∀ i q, G i q ≠ 0)
        (h0 : ∀ i a, G i (a, 0) = x (π i a))
    (h1 : ∀ i a, G i (a, 1) = x' (π i a)) (A : ∀ i, Set (X i))
    (hA : ∀ i, ∀ a ∈ A i, π i a ∈ B)
    (hGA : ∀ i, ∀ a ∈ A i, ∀ s, G i (a, s) = (1 - (projIcc 0 1 zero_le_one s : ℝ)) • x (π i a) +
      (projIcc 0 1 zero_le_one s : ℝ) • x' (π i a))
    (y : ∀ i, singularChains (X i) 2)
    (hy : ∀ i, singularBoundary (X i) 1 (y i) ∈ chainsWithin (A i) 1)
    {S₀ : singularChains (EuclideanSpace ℝ (Fin 3)) 2} (hS₀ : S₀ ∈ chainsWithin B 2)
        {S : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS : S = ∑ i ∈ I, n i • pushChain (π i) 2 (y i) + S₀)
    (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin K 1)
        {cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush x 1
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S)) :
    sphereDegree (fieldPush x 2 S - cb) = sphereDegree (fieldPush x' 2 S - cb) := by
  classical
  let g : C(B × ℝ, (EuclideanSpace ℝ (Fin 3))) :=
    ⟨fun q => (1 - (projIcc 0 1 zero_le_one q.2 : ℝ)) • x q.1 +
        (projIcc 0 1 zero_le_one q.2 : ℝ) • x' q.1,
      ((continuous_const.sub (continuous_subtype_val.comp (continuous_projIcc.comp
          continuous_snd))).smul (hx.comp_continuous (continuous_subtype_val.comp continuous_fst)
            fun q => hBE q.1.2)).add ((continuous_subtype_val.comp (continuous_projIcc.comp
          continuous_snd)).smul (hx'.comp_continuous (continuous_subtype_val.comp continuous_fst)
            fun q => hBE q.1.2))⟩
  obtain ⟨y₀, rfl⟩ := exists_pushChain_eq hS₀
  choose y' hy' using fun i => exists_pushChain_eq (hy i)
  let j : ∀ i, C(A i, B) := fun i =>
    ⟨fun a => ⟨π i a, hA i a a.2⟩, ((π i).continuous.comp continuous_subtype_val).subtype_mk _⟩
  -- the prism of a homotopy over the boundary of its piece is that of the segment
  have hprism : ∀ i, pushChain (G i) 2 (prismChain (X i) 1 1 (singularBoundary (X i) 1 (y i))) =
      pushChain g 2 (prismChain B 1 1 (pushChain (j i) 1 (y' i))) := fun i => by
    rw [← hy' i, ← pushChain_prismChain, ← pushChain_prismChain, ← pushChain_comp,
      ← pushChain_comp]
    exact congrArg (fun F => pushChain F 2 (prismChain (A i) 1 1 (y' i)))
      (ContinuousMap.ext fun q => hGA i q.1 q.1.2 q.2)
  set β : singularChains B 1 :=
    ∑ i ∈ I, n i • pushChain (j i) 1 (y' i) + singularBoundary B 1 y₀
  have hβ : pushChain (subtypeInclusion B) 1 β = singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S :=
      by
    rw [hS, map_add, map_add, map_sum, map_sum, pushChain_singularBoundary]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_zsmul, map_zsmul, ← pushChain_singularBoundary, ← hy' i, ← pushChain_comp,
      ← pushChain_comp]
    rfl
  -- on the boundary of the chain the segment is constant
  obtain ⟨β', hβ'⟩ := exists_pushChain_eq hSK
  obtain ⟨c', rfl⟩ := exists_pushChain_eq hcb
  let P : Set (EuclideanSpace ℝ (Fin 3)) := {0}ᶜ
  let k : C(K, P) :=
    ⟨fun a => ⟨x a, fun e => hseg a (hKB a.2) 0 ⟨le_rfl, zero_le_one⟩
      (by simp [mem_singleton_iff.1 e])⟩,
      (hx.comp_continuous continuous_subtype_val fun a => hBE (hKB a.2)).subtype_mk _⟩
  let G₀ : C(P × ℝ, (EuclideanSpace ℝ (Fin 3))) := ⟨fun q => q.1, continuous_subtype_val.comp
      continuous_fst⟩
  have hG₀ : ∀ q, G₀ q ≠ 0 := fun q => q.1.2
  have hKeq : ∀ a ∈ (univ : Set P), G₀ (a, 1) = G₀ (a, 0) := fun _ _ => rfl
  have hkc : pushChain k 1 β' = singularBoundary P 1 c' :=
    pushChain_subtypeInclusion_injective P (by
      rw [pushChain_singularBoundary, hb, ← pushChain_comp, ← hβ',
        fieldPush_eq_pushChain ((hx.mono hBE).mono hKB)]
      exact congrArg (fun F => pushChain F 1 β') (ContinuousMap.ext fun a => rfl))
  have hcyl : pushChain g 2 (prismChain B 1 1 β) =
      pushChain G₀ 2 (prismChain P 1 1 (singularBoundary P 1 c')) := by
    have hKBβ : pushChain ⟨inclusion hKB, continuous_inclusion hKB⟩ 1 β' = β :=
      pushChain_subtypeInclusion_injective B (by
        rw [hβ, ← hβ', ← pushChain_comp]
        rfl)
    rw [← hKBβ, ← hkc, ← pushChain_prismChain, ← pushChain_prismChain, ← pushChain_comp,
      ← pushChain_comp]
    refine congrArg (fun F => pushChain F 2 (prismChain K 1 1 β')) (ContinuousMap.ext fun q => ?_)
    show (1 - (projIcc 0 1 zero_le_one q.2 : ℝ)) • x q.1 +
      (projIcc 0 1 zero_le_one q.2 : ℝ) • x' q.1 = x q.1
    rw [← hK q.1.2]
    module
  set W : singularChains (EuclideanSpace ℝ (Fin 3)) 3 := ∑ i ∈ I, n i • pushChain (G i) 3
      (prismChain (X i) 1 2 (y i)) +
    pushChain g 3 (prismChain B 1 2 y₀)
  have hπp : ∀ (u : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
      (hu : ContinuousOn u E) (i : ι),
      fieldPush u 2 (pushChain (π i) 2 (y i)) =
        pushChain ⟨fun a => u (π i a), hu.comp_continuous (π i).continuous (hπ i)⟩ 2 (y i) :=
    fun u hu i => by
      let πE : C(X i, E) := ⟨fun a => ⟨π i a, hπ i a⟩, (π i).continuous.subtype_mk _⟩
      have e : pushChain (π i) 2 (y i) =
          pushChain (subtypeInclusion E) 2 (pushChain πE 2 (y i)) := by
        rw [← pushChain_comp]
        rfl
      rw [e, fieldPush_eq_pushChain hu, ← pushChain_comp]
      rfl
  have hslice : ∀ i, fieldPush x 2 (pushChain (π i) 2 (y i)) = pushChain (timeSlice (G i) 0) 2 (y i)
      ∧ fieldPush x' 2 (pushChain (π i) 2 (y i)) = pushChain (timeSlice (G i) 1) 2 (y i) := fun i =>
    ⟨(hπp x hx i).trans (congrArg (fun F => pushChain F 2 (y i))
      (ContinuousMap.ext fun a => (h0 i a).symm)),
    (hπp x' hx' i).trans (congrArg (fun F => pushChain F 2 (y i))
      (ContinuousMap.ext fun a => (h1 i a).symm))⟩
  have hdiff : fieldPush x' 2 S - fieldPush x 2 S =
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 W + pushChain g 2 (prismChain B 1 1 β) := by
    simp only [W, β, hS, map_add, map_sum, map_zsmul]
    rw [add_sub_add_comm, add_add_add_comm, singularBoundary_pushChain_prismChain g y₀,
      sub_add_cancel]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· - ·) ?_ ?_)
    rotate_left
    · rw [fieldPush_eq_pushChain (hx'.mono hBE)]
      exact congrArg (fun F => pushChain F 2 y₀) (ContinuousMap.ext fun a => by simp [g, timeSlice])
    · rw [fieldPush_eq_pushChain (hx.mono hBE)]
      exact congrArg (fun F => pushChain F 2 y₀) (ContinuousMap.ext fun a => by simp [g, timeSlice])
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← zsmul_sub, ← zsmul_add]
    refine Finset.sum_congr rfl fun i _ => congrArg (n i • ·) ?_
    rw [(hslice i).1, (hslice i).2, singularBoundary_pushChain_prismChain (G i) (y i), hprism i]
    abel
  have hxS : fieldPush x 2 S ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 := by
    simp only [hS, map_add, map_sum, map_zsmul, fun i => (hslice i).1]
    refine add_mem (sum_mem fun i _ => zsmul_mem (pushChain_mem _ (fun a => hG i _) _) _) ?_
    rw [fieldPush_eq_pushChain (hx.mono hBE)]
    exact pushChain_mem _ (fun a => by simpa using hseg a a.2 0 ⟨le_rfl, zero_le_one⟩) _
  have hSE : S ∈ chainsWithin E 2 := by
    rw [hS]
    exact add_mem (sum_mem fun i _ => zsmul_mem (pushChain_mem _ (hπ i) _) _)
      (chainsWithin_mono hBE hS₀)
  have h0S : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1
      (fieldPush x 2 S - pushChain (subtypeInclusion P) 2 c') = 0 := by
    rw [map_sub, singularBoundary_fieldPush hx hSE, ← hb, sub_self]
  have hW : W ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 3 :=
    add_mem (sum_mem fun i _ => zsmul_mem (pushChain_mem _ (hG i) _) _)
      (pushChain_mem g (fun q => hseg q.1 q.1.2 _ (projIcc 0 1 zero_le_one q.2).2) _)
  have hWm : singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 W ∈ chainsWithin
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 :=
    singularBoundary_mem_chainsWithin hW
  have hgne : ∀ q, g q ≠ 0 := fun q => hseg q.1 q.1.2 _ (projIcc 0 1 zero_le_one q.2).2
  have hC0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (pushChain g 2 (prismChain B 1 1 β)) = 0
      := by
    rw [hcyl]
    exact singularBoundary_cylinder hKeq (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top _)
      (singularBoundary_boundary c')
  have hCm : pushChain g 2 (prismChain B 1 1 β) ∈ chainsWithin
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 :=
    pushChain_mem g hgne _
  have hzero : sphereDegree (pushChain g 2 (prismChain B 1 1 β)) = 0 := by
    rw [hcyl]
    exact cylinderDegree_boundary hG₀ hKeq (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top _)
  have hW0 : sphereDegree (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 W) = 0 :=
    sphereDegree_boundary hW
  rw [show fieldPush x' 2 S - pushChain (subtypeInclusion P) 2 c' =
      (fieldPush x 2 S - pushChain (subtypeInclusion P) 2 c') +
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 W + pushChain g 2 (prismChain B 1 1 β)) by rw [← hdiff]; abel,
    sphereDegree_add (sub_mem hxS (pushChain_mem _ (fun p => p.2) _)) h0S (add_mem hWm hCm)
      (by rw [map_add, singularBoundary_boundary, hC0, add_zero]),
    sphereDegree_add hWm (singularBoundary_boundary W) hCm hC0, hzero, hW0, add_zero, add_zero]

end Canon.FieldDegree

end
