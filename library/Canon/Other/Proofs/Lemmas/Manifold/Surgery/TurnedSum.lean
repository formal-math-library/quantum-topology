import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TurnedField

/-!
# The sum of the invariants of a field and its turned opposite

Turning further, through the angle `π ((1 - t) ρ + t)`, joins the turned field to the opposite
field without zeros. The opposite field reverses degrees, so the invariants of a field and of its
turned opposite add up to a number that only depends on the values of the data on the boundary of
the spanning chain: neither on the field elsewhere, nor on the spanning chain, nor on the chains
of indices.

## Main results

* `Canon.FieldDegree.IsTurn.fieldInvariant_add_turned_eq`
-/

noncomputable section

open Set Filter Topology
open scoped Real

namespace Canon.FieldDegree

namespace IsTurn

variable {E E' C C' : Set (EuclideanSpace ℝ (Fin 3))}
    {v v' w w' : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} {ρ ρ' : (EuclideanSpace ℝ (Fin 3)) → ℝ}

/-- The homotopy from the turned field to the opposite field. -/
def finish (h : IsTurn E C v w ρ) : C(↥E × ℝ, (EuclideanSpace ℝ (Fin 3))) where
  toFun q := Real.cos (π * ((1 - q.2) * ρ q.1 + q.2)) • v q.1 +
    Real.sin (π * ((1 - q.2) * ρ q.1 + q.2)) • w q.1
  continuous_toFun := by
    have hv : Continuous fun q : ↥E × ℝ => v q.1 :=
      h.continuousOn_left.comp_continuous (continuous_subtype_val.comp continuous_fst) fun q =>
          q.1.2
    have hw : Continuous fun q : ↥E × ℝ => w q.1 :=
      h.continuousOn_right.comp_continuous (continuous_subtype_val.comp continuous_fst) fun q =>
          q.1.2
    have hρ : Continuous fun q : ↥E × ℝ => ρ q.1 :=
      h.continuousOn_weight.comp_continuous (continuous_subtype_val.comp continuous_fst) fun q =>
          q.1.2
    have ha : Continuous fun q : ↥E × ℝ => π * ((1 - q.2) * ρ q.1 + q.2) :=
      continuous_const.mul (((continuous_const.sub continuous_snd).mul hρ).add continuous_snd)
    exact ((Real.continuous_cos.comp ha).smul hv).add ((Real.continuous_sin.comp ha).smul hw)

variable (h : IsTurn E C v w ρ) (h' : IsTurn E' C' v' w' ρ')

theorem finish_zero_right (x : E) : h.finish (x, 0) = turnedField v w ρ x := by
  simp [finish, turnedField]

theorem finish_one_right (x : E) : h.finish (x, 1) = -v x := by
  simp [finish]

theorem finish_ne_zero (q : ↥E × ℝ) : h.finish q ≠ 0 := fun h0 => by
  by_cases hC : (q.1 : (EuclideanSpace ℝ (Fin 3))) ∈ C
  · have h1 : ρ q.1 = 1 := (h.weight_eq_one _ hC).self_of_nhds
    simp [finish, h1, h.ne_zero _ q.1.2] at h0
  · obtain ⟨hc, hs⟩ := LinearIndependent.pair_iff.1 (h.independent _ q.1.2 hC) _ _ h0
    have := Real.sin_sq_add_cos_sq (π * ((1 - q.2) * ρ q.1 + q.2))
    rw [hs, hc] at this
    norm_num at this

include h in
/-- The opposite field and the turned field differ on a chain by a boundary off the origin and by
the prism of the boundary of the chain. -/
theorem exists_boundary_eq_finish {S : singularChains E 2} :
    ∃ P ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 3, singularBoundary
        (EuclideanSpace ℝ (Fin 3)) 2 P =
      pushChain antipode 2 (fieldPush v 2 (pushChain (subtypeInclusion E) 2 S)) -
        fieldPush (turnedField v w ρ) 2 (pushChain (subtypeInclusion E) 2 S) -
        pushChain h.finish 2 (prismChain E 1 1 (singularBoundary E 1 S)) := by
  refine ⟨pushChain h.finish 3 (prismChain E 1 2 S), pushChain_mem _ h.finish_ne_zero _, ?_⟩
  rw [← pushChain_singularBoundary, singularBoundary_prismChain, map_sub, map_sub, ← pushChain_comp,
    ← pushChain_comp, fieldPush_eq_pushChain h.continuousOn_left,
    fieldPush_eq_pushChain h.continuousOn_turnedField, ← pushChain_comp]
  refine congrArg (· - _) (congrArg₂ (· - ·)
    (congrArg (fun f => pushChain f 2 S) (ContinuousMap.ext fun x => ?_))
    (congrArg (fun f => pushChain f 2 S) (ContinuousMap.ext fun x => ?_)))
  · exact h.finish_one_right x
  · exact h.finish_zero_right x

include h h' in
/-- The sum of the invariants of a field and of its turned opposite only depends on the values of
the data on the boundary of the spanning chain. -/
theorem fieldInvariant_add_turned_eq {K : Set (EuclideanSpace ℝ (Fin 3))} (hKE : K ⊆ E)
    (hKE' : K ⊆ E') (hv : EqOn v v' K)
    (hw : EqOn w w' K) (hρ : EqOn ρ ρ' K) {S S' cb cbt : singularChains (EuclideanSpace ℝ (Fin 3))
        2}
    (hS : S ∈ chainsWithin E 2) (hS' : S' ∈ chainsWithin E' 2)
    (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin K 1)
    (hSS' : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S' = singularBoundary
        (EuclideanSpace ℝ (Fin 3)) 1 S)
    (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush v 1
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S))
    (hcbt : cbt ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hbt : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cbt =
      fieldPush (turnedField v w ρ) 1 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S))
    (η η' : singularChains (EuclideanSpace ℝ (Fin 3)) 1) :
    fieldInvariant (turnedField v w ρ) S cbt (-η) + fieldInvariant v S cb η =
      fieldInvariant (turnedField v' w' ρ') S' cbt (-η') + fieldInvariant v' S' cb η' := by
  set t := turnedField v w ρ
  set t' := turnedField v' w' ρ'
  have ht : EqOn t t' K := fun x hx => by simp [t, t', turnedField, hv hx, hw hx, hρ hx]
  have hb' : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush v' 1
      (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S') :=
    hSS'.symm ▸ hb.trans (fieldPush_congr hv hSK)
  have hbt' : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cbt = fieldPush t' 1
      (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S') :=
    hSS'.symm ▸ hbt.trans (fieldPush_congr ht hSK)
  -- the four closed chains
  obtain ⟨hm, hm0⟩ := fieldPush_sub_mem h.continuousOn_left (fun x hx => h.ne_zero x hx) hS hcb hb
  obtain ⟨hm', hm'0⟩ :=
    fieldPush_sub_mem h'.continuousOn_left (fun x hx => h'.ne_zero x hx) hS' hcb hb'
  obtain ⟨hn, hn0⟩ := fieldPush_sub_mem h.continuousOn_turnedField
    (fun x hx => h.turnedField_ne_zero hx) hS hcbt hbt
  obtain ⟨hn', hn'0⟩ := fieldPush_sub_mem h'.continuousOn_turnedField
    (fun x hx => h'.turnedField_ne_zero hx) hS' hcbt hbt'
  -- the chains in the two sets and their common boundary
  obtain ⟨T, rfl⟩ := exists_pushChain_eq hS
  obtain ⟨T', rfl⟩ := exists_pushChain_eq hS'
  obtain ⟨y, hy⟩ := exists_pushChain_eq hSK
  let j : C(K, E) := ⟨inclusion hKE, continuous_inclusion hKE⟩
  let j' : C(K, E') := ⟨inclusion hKE', continuous_inclusion hKE'⟩
  have hT : singularBoundary E 1 T = pushChain j 1 y :=
    pushChain_subtypeInclusion_injective E (by
      rw [pushChain_singularBoundary, ← hy, ← pushChain_comp]; rfl)
  have hT' : singularBoundary E' 1 T' = pushChain j' 1 y :=
    pushChain_subtypeInclusion_injective E' (by
      rw [pushChain_singularBoundary, hSS', ← hy, ← pushChain_comp]; rfl)
  have hp : pushChain h.finish 2 (prismChain E 1 1 (singularBoundary E 1 T)) =
      pushChain h'.finish 2 (prismChain E' 1 1 (singularBoundary E' 1 T')) := by
    rw [hT, hT', ← pushChain_prismChain, ← pushChain_prismChain, ← pushChain_comp,
      ← pushChain_comp]
    refine congrArg (fun f => pushChain f 2 (prismChain K 1 1 y)) (ContinuousMap.ext fun q => ?_)
    simp [finish, j, j', hv q.1.2, hw q.1.2, hρ q.1.2]
  obtain ⟨P, hP, hPe⟩ := h.exists_boundary_eq_finish (S := T)
  obtain ⟨P', hP', hP'e⟩ := h'.exists_boundary_eq_finish (S := T')
  set a := fieldPush v 2 (pushChain (subtypeInclusion E) 2 T)
  set a' := fieldPush v' 2 (pushChain (subtypeInclusion E') 2 T')
  set b := fieldPush t 2 (pushChain (subtypeInclusion E) 2 T)
  set b' := fieldPush t' 2 (pushChain (subtypeInclusion E') 2 T')
  have hd := sphereDegree_sub hm hm0 hm' hm'0
  have he := sphereDegree_sub hn hn0 hn' hn'0
  rw [sub_sub_sub_cancel_right] at hd he
  have hda : a - a' ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 ∧ singularBoundary
      (EuclideanSpace ℝ (Fin 3)) 1 (a - a') = 0 :=
    sub_sub_sub_cancel_right a a' cb ▸ ⟨sub_mem hm hm', by rw [map_sub, hm0, hm'0, sub_zero]⟩
  have hdb : b - b' ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 ∧ singularBoundary
      (EuclideanSpace ℝ (Fin 3)) 1 (b - b') = 0 :=
    sub_sub_sub_cancel_right b b' cbt ▸ ⟨sub_mem hn hn', by rw [map_sub, hn0, hn'0, sub_zero]⟩
  have hkey : pushChain antipode 2 (a - a') - (b - b') = singularBoundary
      (EuclideanSpace ℝ (Fin 3)) 2 (P - P') := by
    rw [map_sub, map_sub, hPe, hP'e, hp]
    abel
  have hzero : sphereDegree (pushChain antipode 2 (a - a') - (b - b')) = 0 := by
    rw [hkey]
    exact sphereDegree_boundary (sub_mem hP hP')
  rw [sphereDegree_sub (pushChain_mem_chainsWithin _ mapsTo_antipode hda.1)
    (by rw [← pushChain_singularBoundary, hda.2, map_zero]) hdb.1 hdb.2,
    sphereDegree_antipode hda.1 hda.2] at hzero
  simp only [fieldInvariant, map_neg]
  linarith

end IsTurn

end Canon.FieldDegree

end
