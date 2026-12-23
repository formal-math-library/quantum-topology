import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.PuncturedRegion

/-!
# The invariant of a field under changes missed by the spanning chain

Changing a field by a homotopy without zeros on the spanning chain, fixed on its boundary, keeps
its invariant, and so does changing the chain of the indices by edges that miss the spanning chain.

## Main results

* `Canon.FieldDegree.fieldInvariant_eq_of_homotopy_rel`;
* `Canon.FieldDegree.exists_spanning_fieldInvariant_eq`.
-/

noncomputable section

open Set

namespace Canon.FieldDegree

variable {B K : Set (EuclideanSpace ℝ (Fin 3))} {S cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2}

/-- Fields joined by a homotopy without zeros on a chain, fixed on its boundary, give images of
the chain that differ by the boundary of a chain missing the origin. -/
theorem exists_boundary_eq_fieldPush_sub (hS : S ∈ chainsWithin B 2)
    (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin K 1)
        (H : ℝ → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
    (hH : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) => H q.1 q.2) (Icc 0 1 ×ˢ B))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, H t x ≠ 0)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K ∩ B, H t x = H 0 x) :
    ∃ w ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 3,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 w = fieldPush (H 1) 2 S - fieldPush (H 0) 2 S
          := by
  obtain ⟨S', rfl⟩ := exists_pushChain_eq hS
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (H t) B := fun t ht =>
    hH.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨ht, hx⟩
  let F : C(↥B × ℝ, (EuclideanSpace ℝ (Fin 3))) := ⟨fun p => H (projIcc 0 1 zero_le_one p.2) p.1,
    hH.comp_continuous ((continuous_subtype_val.comp
      ((continuous_projIcc (h := zero_le_one (α := ℝ))).comp continuous_snd)).prodMk
        (continuous_subtype_val.comp continuous_fst))
      fun p => ⟨(projIcc 0 1 zero_le_one p.2).2, p.1.2⟩⟩
  let g : ℝ → C(↥B, (EuclideanSpace ℝ (Fin 3))) := fun t => F.comp
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ t))
  let G : C(↥B × ℝ, (EuclideanSpace ℝ (Fin 3))) := (g 0).comp ContinuousMap.fst
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : singularChains ↥B 2,
      fieldPush (H t) 2 (pushChain (subtypeInclusion B) 2 c) = pushChain (g t) 2 c := fun t ht c =>
    (fieldPush_eq_pushChain (hc t ht) c).trans (congrArg (fun f => pushChain f 2 c)
      (ContinuousMap.ext fun x => by simp [g, F, projIcc_of_mem zero_le_one ht]))
  set P := prismChain ↥B 1 2 S'
  have hne' : MapsTo F univ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun p _ =>
    hne _ (projIcc 0 1 zero_le_one p.2).2 _ p.1.2
  have hPmem : P ∈ chainsWithin (univ : Set (↥B × ℝ)) 3 := by
    rw [chainsWithin_univ]; exact AddSubgroup.mem_top _
  have hS'K : singularBoundary ↥B 1 S' ∈ chainsWithin (Subtype.val ⁻¹' K) 1 := by
    rw [← pushChain_singularBoundary] at hSK
    have := chainRestriction_mem_preimage (U := B) hSK
    rwa [chainRestriction_pushChain] at this
  have heq : EqOn F G ((Subtype.val ⁻¹' K) ×ˢ univ : Set (↥B × ℝ)) := fun p hp => by
    show H _ _ = H _ _
    rw [hK _ (projIcc 0 1 zero_le_one p.2).2 _ ⟨hp.1, p.1.2⟩]
    simp [projIcc_left]
  refine ⟨pushChain F 3 P - pushChain G 3 P, sub_mem (pushChain_mem_chainsWithin F hne' hPmem)
    (pushChain_mem_chainsWithin G (fun p _ => hne' (mem_univ (p.1, (0 : ℝ)))) hPmem), ?_⟩
  rw [map_sub, ← pushChain_singularBoundary, ← pushChain_singularBoundary,
    singularBoundary_prismChain, map_sub, map_sub, map_sub, map_sub, ← pushChain_comp,
    ← pushChain_comp, ← pushChain_comp, ← pushChain_comp,
    pushChain_congr heq (prismChain_mem_chainsWithin 1 hS'K),
    hg 1 (right_mem_Icc.2 zero_le_one), hg 0 (left_mem_Icc.2 zero_le_one)]
  have e : ∀ h : ℝ, G.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ h)) = g 0 :=
    fun h => rfl
  rw [e 1, e 0]
  abel

/-- A homotopy without zeros on the spanning chain, fixed on its boundary, and a change of the
chain of the indices by edges that miss the spanning chain keep the invariant. -/
theorem fieldInvariant_eq_of_homotopy_rel (hS : S ∈ chainsWithin B 2)
    (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin K 1)
        (H : ℝ → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
    (hH : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) => H q.1 q.2) (Icc 0 1 ×ˢ B))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, H t x ≠ 0)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K ∩ B, H t x = H 0 x)
    (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush (H 0) 1
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S))
    {η η' : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    (hη : η' - η ∈ chainsOf fun e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 => ∀ t, e t ∉ B) :
    fieldInvariant (H 1) S cb η' = fieldInvariant (H 0) S cb η := by
  obtain ⟨w, hw, hwb⟩ := exists_boundary_eq_fieldPush_sub hS hSK H hH hne hK
  have h0 : ContinuousOn (H 0) B := hH.comp (continuousOn_const.prodMk continuousOn_id)
    fun x hx => ⟨left_mem_Icc.2 zero_le_one, hx⟩
  have hpush : fieldPush (H 0) 2 S ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 :=
    fieldPush_mem h0 (fun x hx => hne 0 (left_mem_Icc.2 zero_le_one) x hx) hS
  have hz0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (fieldPush (H 0) 2 S - cb) = 0 := by
    rw [map_sub, singularBoundary_fieldPush h0 hS, hb, sub_self]
  have hsweep : sweepDegree S η' = sweepDegree S η := by
    have hη' : η' - η ∈ chainsOf (IsSweepEdge B B) :=
      chainsOf_le (H := chainsOf (IsSweepEdge B B))
        (fun e he => toChain_mem_chainsOf ⟨he _, he _, he⟩) hη
    have := sweepDegree_eq_zero_of_avoid (A := B) (K := B) hS hη'
    rwa [map_sub, sub_eq_zero] at this
  have hdeg : sphereDegree (fieldPush (H 1) 2 S - cb) =
      sphereDegree (fieldPush (H 0) 2 S - cb) := by
    rw [show fieldPush (H 1) 2 S - cb = (fieldPush (H 0) 2 S - cb) + singularBoundary
        (EuclideanSpace ℝ (Fin 3)) 2 w by
        rw [hwb]; abel,
      sphereDegree_add (sub_mem hpush hcb) hz0 (singularBoundary_mem_chainsWithin hw)
        (singularBoundary_boundary w), sphereDegree_boundary hw, add_zero]
  rw [fieldInvariant, fieldInvariant, hdeg, hsweep]

/-- The local rule: fields homotopic, relative to the collar that holds the boundary of the
spanning chains, off compact parts of finitely many disjoint contractible regions have, for some
spanning chain off those parts, equal invariants for chains of the indices that differ within
them. -/
theorem exists_spanning_fieldInvariant_eq {ι : Type*} (I : Finset ι)
    {W T : Set (EuclideanSpace ℝ (Fin 3))}
    (hW : IsOpen W) {R K : ι → Set (EuclideanSpace ℝ (Fin 3))}
        (hR : ∀ s ∈ I, IsOpen (R s) ∧ ContractibleSpace (R s) ∧
      R s ⊆ W ∧ IsCompact (K s) ∧ K s ⊆ R s ∧
      ∃ p ∈ R s, Nonempty (↥(R s \ K s) ≃ₜ ↥(R s \ {p})))
    (hdis : (I : Set ι).PairwiseDisjoint R) (hT : ∀ s ∈ I, Disjoint T (K s))
    (hS : S ∈ chainsWithin W 2) (hST : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈
        chainsWithin (W ∩ T) 1)
    (H : ℝ → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
    (hH : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) => H q.1 q.2)
        (Icc 0 1 ×ˢ (W \ ⋃ s ∈ I, K s)))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ W \ ⋃ s ∈ I, K s, H t x ≠ 0)
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ W ∩ T, H t x = H 0 x) :
    ∃ S' ∈ chainsWithin (W \ ⋃ s ∈ I, K s) 2,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S' = singularBoundary
          (EuclideanSpace ℝ (Fin 3)) 1 S ∧
      ∀ cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2,
        singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush (H 0) 1
            (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S) →
        ∀ η η' : singularChains (EuclideanSpace ℝ (Fin 3)) 1,
          η' - η ∈ chainsOf (fun e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 => ∀ t, e t ∈ ⋃ s
              ∈ I, K s) →
          fieldInvariant (H 1) S' cb η' = fieldInvariant (H 0) S' cb η := by
  have hsub : W ∩ T ⊆ W \ ⋃ s ∈ I, K s := fun x hx => ⟨hx.1, fun h => by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (hT s hs) hx.2 hxs⟩
  obtain ⟨S', hS', hS'b⟩ := exists_boundary_eq_off_regions (n := 0) I hW hR hdis
    (by rw [finrank_euclideanSpace_fin]; omega) (chainsWithin_mono hsub hST) hS rfl
  refine ⟨S', hS', hS'b, fun cb hcb hb η η' hη => ?_⟩
  exact fieldInvariant_eq_of_homotopy_rel hS' (hS'b ▸ hST) H hH hne
    (fun t ht x hx => hfix t ht x hx.1) hcb (hS'b.symm ▸ hb)
    (chainsOf_le (fun e he => toChain_mem_chainsOf fun t (h : e t ∈ W \ _) => h.2 (he t)) hη)

end Canon.FieldDegree

end
