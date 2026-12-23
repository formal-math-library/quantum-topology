import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.VertexPaths

/-!
# Framings read at moved times

A set that near a point agrees with its translate has there the tangent space of the translated
point. When a homotopy of the times keeps a framed vertex inside itself and its tangent spaces,
reading the framing at the moved times is a path, so the vertex is in the component of the one
framed by reading at the final times.

## Main results

* `Canon.Bordism.verticalTangent_eq_of_eventually_translate`.
* `Canon.Bordism.StructuredFamily.exists_vec_eq_vec_comp`.
-/

open CategoryTheory Opposite Set Filter Simplicial
open scoped Topology
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

namespace Canon.Bordism

variable {n l : ℕ}

/-- A set which near a point translates into another set near a second point has its tangent cone
there inside that of the other. -/
theorem tangentConeAt_subset_of_eventually {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {S T : Set E} {x y : E}
    (h : ∀ᶠ w in 𝓝 (0 : E), x + w ∈ S → y + w ∈ T) :
    tangentConeAt ℝ S x ⊆ tangentConeAt ℝ T y := by
  intro v hv
  obtain ⟨α, F, hF, c, w, hw, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
  exact mem_tangentConeAt_of_seq F c w hw ((hw.eventually h).mp (hmem.mono fun a h₁ h₂ ↦ h₂ h₁))
    hlim

/-- A family which near a point agrees with its translate has at the two points the same vertical
tangent space. -/
theorem verticalTangent_eq_of_eventually_translate {M : Set (Point n l)} {p : Point n l}
    (d : Ambient n) (h : ∀ᶠ w in 𝓝 (0 : Ambient n),
      (p.1 + w, p.2) ∈ M ↔ (p.1 + d + w, p.2) ∈ M) :
    verticalTangent M p = verticalTangent M (p.1 + d, p.2) :=
  congrArg (Submodule.span ℝ) (subset_antisymm
    (tangentConeAt_subset_of_eventually (h.mono fun _ hw ↦ hw.1))
    (tangentConeAt_subset_of_eventually (h.mono fun _ hw ↦ hw.2)))

namespace StructuredFamily

/-- When a homotopy of the times from the identity keeps a framed vertex and its tangent spaces,
the vertex is in the component of the same family framed by reading at the final times. -/
theorem exists_vec_eq_vec_comp {v : MultiSimplex n}
    (σ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌)
    (g : C(unitInterval × (Fin n → ℝ), Fin n → ℝ)) (hg : ∀ t, g (0, t) = t)
    (hmem : ∀ u, ∀ p ∈ σ.family.total, ((p.1.1, g (u, p.1.2)), p.2) ∈ σ.family.total)
    (htan : ∀ u, ∀ p ∈ σ.family.total,
      verticalTangent σ.family.total ((p.1.1, g (u, p.1.2)), p.2) =
        verticalTangent σ.family.total p) :
    ∃ τ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌,
      SSet.π₀.mk (X := ((PBordFr n).level 1).obj (op v)) τ = SSet.π₀.mk σ ∧
        τ.family = σ.family ∧
        ∀ (p : τ.family.total) (hp : ((p.1.1.1, g (1, p.1.1.2)), p.1.2) ∈ σ.family.total),
          (τ.str : Framing τ.family.total).vec p =
            (σ.str : Framing σ.family.total).vec ⟨_, hp⟩ := by
  let φ : Framing σ.family.total := σ.str
  let T := σ.constPath.family.total
  have hT : ∀ {q : Point n (⦋1⦌ : SimplexCategory).len}, q ∈ T →
      (q.1, default) ∈ σ.family.total := fun h ↦ mem_total_constPath.1 h
  let base : T → σ.family.total := fun q ↦
    ⟨((q.1.1.1, g (edgeTime q.1.2, q.1.1.2)), default), hmem _ _ (hT q.2)⟩
  have hbase : Continuous base :=
    (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (g.continuous.comp
        ((edgeTime.continuous.comp (continuous_snd.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))))).prodMk
      continuous_const).subtype_mk _
  have htanT : ∀ q : T, verticalTangent σ.family.total (q.1.1, default) = verticalTangent T q.1 :=
    fun q ↦ by
      rw [Subsingleton.elim (α := TopologicalSimplex 0) default
        (TopologicalSimplex.map (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌) q.1.2)]
      exact ((sameMember_reindex σ _ q.1.2).1.verticalTangent_total q.1.1).symm
  let ψ : Framing T :=
    { vec := fun q ↦ φ.vec (base q)
      continuous_vec := φ.continuous_vec.comp hbase
      linearIndependent := fun q ↦ φ.linearIndependent _
      span_eq := fun q ↦ (φ.span_eq _).trans ((htan _ _ (hT q.2)).trans (htanT q)) }
  let η : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋1⦌ :=
    ⟨σ.constPath.family, ψ⟩
  have h₁ : η.endAt 1 = σ := endAt_one_eq fun s hs ↦
    ⟨(sameMember_reindex σ _ s).1.trans (sameMember_reindex σ _ s).1.symm, fun e he he' ↦ by
      show φ.vec (base ⟨(e, s), he⟩) = φ.vec _
      refine congrArg φ.vec (Subtype.ext (Prod.ext (Prod.ext rfl ?_)
        (Subsingleton.elim (α := TopologicalSimplex 0) _ _)))
      show g (edgeTime s, e.2) = e.2
      rw [show edgeTime s = 0 from Subtype.ext hs, hg]⟩
  refine ⟨η.endAt 0, ((π₀_mk_endAt η).symm.trans (congrArg SSet.π₀.mk h₁)), ?_, fun p hp ↦ ?_⟩
  · show (σ.family.reindex some _ (SimplexCategory.σ 0)).reindex some _ (SimplexCategory.δ 0) = _
    rw [BordismFamily.reindex_reindex,
      show SimplexCategory.δ 0 ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ from
        SimplexCategory.δ_comp_σ_self]
    exact σ.family.reindex_id
  · refine congrArg φ.vec (Subtype.ext (Prod.ext (Prod.ext rfl ?_)
      (Subsingleton.elim (α := TopologicalSimplex 0) _ _)))
    exact congrArg (fun u ↦ g (u, p.1.1.2)) (edgeTime_δ_zero p.1.2)

end StructuredFamily

end Canon.Bordism
