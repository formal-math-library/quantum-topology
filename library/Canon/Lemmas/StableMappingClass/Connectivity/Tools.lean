/-
The acyclicity predicate in degrees, with the lemmas used by the connectivity arguments.
-/
import Canon.Lemmas.StableMappingClass.Acyclic.BadSimplex
import Canon.Lemmas.StableMappingClass.Connectivity.Nonseparating

/-!
# Acyclicity up to a degree

`AcyclicUpTo K d` says that the reduced homology of `K` vanishes up to the degree `d`; it has the
properties collected in `AcyclicityTools`.
-/

namespace StableMappingClass.Connectivity

open scoped Classical

universe u

variable {V : Type u}

/-- The reduced homology of `K` vanishes in all degrees up to `d`. -/
def AcyclicUpTo (K : Set (Finset V)) (d : ℤ) : Prop :=
  Acyclic K (d + 2).toNat

/-- A complex in the sense of `IsComplex` is a lower set. -/
theorem IsComplex.isLowerSet {K : Set (Finset V)} (hK : IsComplex K) : IsLowerSet K :=
  fun _ _ h hs => hK.down_closed _ hs _ h

/-- The toolkit holds for acyclicity up to a degree. -/
theorem acyclicityTools : AcyclicityTools (AcyclicUpTo (V := V)) where
  mono _ _ _ h hb := hb.mono (by omega)
  vac _ _ a ha := by
    intro k hk
    omega
  bad K badPart d hK hsub hidem hmono hd hlink := by
    have hgood : {τ | τ ∈ K ∧ badPart τ = ∅} =
        Acyclic.goodFaces K {σ | σ.Nonempty ∧ badPart σ = σ} := by
      ext τ
      refine and_congr_right fun hτ => ⟨fun h b hb hbτ => ?_, fun h => ?_⟩
      · have := hmono τ hτ b hbτ
        rw [hb.2, h, Finset.subset_empty] at this
        exact hb.1.ne_empty this
      · by_contra hne
        exact h _ ⟨Finset.nonempty_iff_ne_empty.2 hne, hidem τ hτ⟩ (hsub τ hτ)
    rw [AcyclicUpTo, hgood]
    refine Acyclic.good hK.isLowerSet (fun b hb => hb.1) (fun a ha b hb hab => ?_) hd
      fun σ hσ hσK => ?_
    · refine ⟨ha.1.mono Finset.subset_union_left, Finset.Subset.antisymm (hsub _ hab) ?_⟩
      refine Finset.union_subset ?_ ?_
      · conv_lhs => rw [← ha.2]
        exact hmono _ hab _ Finset.subset_union_left
      · conv_lhs => rw [← hb.2]
        exact hmono _ hab _ Finset.subset_union_right
    · have h := hlink σ hσK hσ.1 hσ.2
      have heq : {τ | Disjoint τ σ ∧ τ ∪ σ ∈ K ∧ badPart (τ ∪ σ) = σ} =
          Acyclic.goodLink K {σ | σ.Nonempty ∧ badPart σ = σ} σ := by
        ext τ
        simp only [Acyclic.goodLink, Acyclic.link, Set.mem_ofPred_eq, disjoint_comm (a := σ),
          Finset.union_comm σ, and_assoc]
        refine and_congr_right fun _ => and_congr_right fun hK' => ⟨fun he b hb hsubb => ?_,
          fun hb => ?_⟩
        · have := hmono _ hK' b hsubb
          rwa [hb.2, he] at this
        · have hle : σ ⊆ badPart (τ ∪ σ) := by
            conv_lhs => rw [← hσ.2]
            exact hmono _ hK' _ Finset.subset_union_right
          exact Finset.Subset.antisymm
            (hb _ ⟨hσ.1.mono hle, hidem _ hK'⟩ (hsub _ hK')) hle
      rw [heq] at h
      have := hσ.1.card_pos
      exact Acyclic.mono h (by omega)
  add K U d hK hbase hlink := by
    have hgood : Acyclic.goodFaces K {σ | σ.Nonempty ∧ ∀ v ∈ σ, U v} =
        {τ | τ ∈ K ∧ ∀ v ∈ τ, ¬U v} := by
      ext τ
      refine and_congr_right fun _ => ⟨fun h v hv hU => ?_, fun h b hb hbτ => ?_⟩
      · exact h {v} ⟨Finset.singleton_nonempty v, by simpa using hU⟩ (by simpa using hv)
      · obtain ⟨v, hv⟩ := hb.1
        exact h v (hbτ hv) (hb.2 v hv)
    refine Acyclic.of_good (Bad := {σ | σ.Nonempty ∧ ∀ v ∈ σ, U v}) hK.isLowerSet (fun b hb => hb.1)
      (fun a ha b hb _ => ⟨ha.1.mono Finset.subset_union_left,
        fun v hv => (Finset.mem_union.1 hv).elim (ha.2 v) (hb.2 v)⟩) (by rw [hgood]; exact hbase)
      fun σ hσ hσK => ?_
    have h := hlink σ hσK hσ.1 hσ.2
    have heq : {τ | (∀ v ∈ τ, ¬U v) ∧ τ ∪ σ ∈ K} =
        Acyclic.goodLink K {σ | σ.Nonempty ∧ ∀ v ∈ σ, U v} σ := by
      ext τ
      simp only [Acyclic.goodLink, Acyclic.link, Set.mem_ofPred_eq, Finset.union_comm σ]
      constructor
      · rintro ⟨hn, hK'⟩
        refine ⟨⟨Finset.disjoint_left.2 fun v hv hv' => hn v hv' (hσ.2 v hv), hK'⟩,
          fun b hb hsub v hv => ?_⟩
        exact (Finset.mem_union.1 (hsub hv)).resolve_left fun hvτ => hn v hvτ (hb.2 v hv)
      · rintro ⟨⟨hd', hK'⟩, hb⟩
        refine ⟨fun v hv hU => ?_, hK'⟩
        exact Finset.disjoint_left.1 hd' (Finset.singleton_subset_iff.1
          (hb {v} ⟨Finset.singleton_nonempty v, by simpa using hU⟩
            (Finset.singleton_subset_iff.2 (Finset.mem_union_left _ hv)))) hv
    rw [heq] at h
    have := hσ.1.card_pos
    exact Acyclic.mono h (by omega)
  join K₁ K₂ A a b h₁ h₂ hA₁ hA₂ ha hb := by
    have h := Acyclic.join (p := A) h₁.isLowerSet h₂.isLowerSet hA₁ hA₂ ha hb
    exact Acyclic.mono h (by omega)

end StableMappingClass.Connectivity
