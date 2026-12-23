import Canon.Lemmas.StatementNotions.PLSkeinModule.Relations

/-!
# Boundaries in degree zero

## Main results

* `PLBlob.LocalRelations.d_chain`: the boundary of a diagram with one blob.
* `PLBlob.LocalRelations.map_relations_le`: local relations are boundaries.
-/

open Set Function PLTopology PLBlob CategoryTheory

universe w

namespace PLBlob.LocalRelations

open SystemOfFields SignedTuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  {U : LocalRelations S K} {c : S.Field X.boundary}

/-- The quotient map on combinations of fields. -/
theorem toSkeinModule_fieldChains (u : {x : S.Field X // S.bd x = c} →₀ K) :
    U.toSkeinModule c (U.fieldChains c u) = (U.relations c).mkQ u :=
  congrArg (U.relations c).mkQ
    ((LinearEquiv.ofBijective _ (U.fieldChains_bijective c)).symm_apply_apply u)

/-- The boundary of a blob diagram with one blob. -/
theorem d_chain {B : Fin 1 ↪ Blob X} {x : {x : S.Field X // S.bd x = c}} {v}
    (hx : U.IsDiagram {c} (entries B) x.1 v) : (U.blobComplex {c}).d 1 0 (U.chain {c} B x.1 v) =
      U.fieldChains c ((v (B 0)).mapDomain (replaceOn (B 0) x)) := by
  have h : (U.blobComplex {c}).d 1 0 = ModuleCat.ofHom (boundary (U.labels {c}) 0) :=
    complex_d (U.labels {c}) 0
  rw [h]
  refine (boundary_gen_diagram hx).trans ?_
  have h0 (b) : b ∉ entries (SignedTuples.forget B 0) := by simp
  have h1 : Minimal (· ∈ entries B) (B 0) := ⟨by simp, fun b hb _ => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hb
    rw [Subsingleton.elim i 0]⟩
  let g : U.Labels {c} (entries (SignedTuples.forget B 0)) →ₗ[K] (U.blobComplex {c}).X 0 :=
    gen (U.labels {c}) (SignedTuples.forget B 0) subset_rfl
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, forgetDiagram,
    if_pos ⟨h1, fun b hb => absurd hb.1 (h0 b)⟩, fieldChains, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply]
  refine (map_finsuppSum g _ _).trans (Finsupp.sum_congr fun e _ => (map_smul g _ _).trans
    (congrArg _ ?_))
  obtain h : SignedTuples.forget B 0 = .ofIsEmpty := Subsingleton.elim _ _
  simp only [g, h]
  exact chain_congr (B := .ofIsEmpty) fun i => i.elim0

/-- Local relations are boundaries. -/
theorem map_relations_le : (U.relations c).map (U.fieldChains c) ≤
    LinearMap.range ((U.blobComplex {c}).d 1 0).hom := by
  classical
  rw [Submodule.map_le_iff_le_comap, relations, Submodule.span_le]
  rintro _ ⟨B, R, M, i, j, g, hB, b, u, r, glued, hij, -, -, hu, hg, rfl⟩
  obtain rfl | hu0 := eq_or_ne u 0
  · simp
  obtain ⟨y₀, hy₀⟩ := Finsupp.support_nonempty_iff.2 hu0
  let s : GluingSequence M X := .glue g (.homeo (.refl _))
  -- the blob
  obtain ⟨q, e, he⟩ := Blob.exists_of_isPart hB ⟨M, s, .first hij rfl⟩
  have hs (y) (hy : y ∈ u.support) : ∃ m, S.Splits s (glued y).1 m ∧ S.Restricts i m y ∧
      S.Restricts j m r := by
    obtain ⟨m, hmi, hmj⟩ := S.exists_sum hij y r
    exact ⟨m, ⟨_, S.restricts_id _, S.restricts_sum hij hmi hmj (hg y hy).1 (hg y hy).2⟩, hmi, hmj⟩
  have hr (y) (hy : y ∈ u.support) : S.Restricts q.map (glued y).1 (S.map e.symm y) :=
    he ▸ S.restricts_comp (hg y hy).1 (S.restricts_map_symm e.symm y)
  obtain ⟨m₀, hm₀, hi₀, hj₀⟩ := hs y₀ hy₀
  have hcut : S.IsCut {q} (glued y₀).1 := ⟨M, s, m₀, hm₀, fun b hb =>
    Finset.mem_singleton.1 hb ▸ he ▸ hasPart_comp_homeo (.first hij rfl) e⟩
  have hv : u.mapDomain (S.map e.symm) ∈ U.relOn q (glued y₀).1 := by
    rw [relOn, restrict_eq (hr y₀ hy₀), S.bd_map, U.bd_eq_of_mem hu y₀ hy₀, ← U.map_rel hB]
    exact Submodule.mem_map_of_mem hu
  let A : Fin 1 ↪ Blob X := ⟨fun _ => q, injective_of_subsingleton _⟩
  have hA : entries A = {q} := Finset.map_singleton A 0
  refine ⟨U.chain {c} A (glued y₀).1 (update 0 q (u.mapDomain (S.map e.symm))),
    (d_chain ⟨⟨hA ▸ hcut, (glued y₀).2⟩, fun t ht => ?_⟩).trans (congrArg _ ?_)⟩
  · obtain rfl := Finset.mem_singleton.1 (hA ▸ ht.1)
    rwa [update_self]
  · rw [show A 0 = q from rfl, update_self, ← Finsupp.mapDomain_comp]
    refine Finsupp.mapDomain_congr fun y hy => Subtype.ext (replace_eq ?_ (hr y hy))
    obtain ⟨m, hm, hi, hj⟩ := hs y hy
    exact he ▸ SameOutside.comp_homeo ⟨R, M, i, j, s, m₀, m, hij, rfl, hm₀, hm,
      S.bd_eq_of_summands hij hi₀ hi hj₀ hj ((U.bd_eq_of_mem hu y₀ hy₀).trans
        (U.bd_eq_of_mem hu y hy).symm) rfl, r, hj₀, hj⟩ e

end PLBlob.LocalRelations
