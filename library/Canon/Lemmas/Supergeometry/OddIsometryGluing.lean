import Canon.Lemmas.Supergeometry.OddIsometries

/-!
# Gluing isometries from odd lines

## Main results

* `Supermanifold.OddFamily.Isometry.existsUnique_of_cover`: isometries from odd lines over the
  members of an open cover of the parameters, equal on the overlaps, come from exactly one isometry.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (OddIsometry)

variable {S T : Supermanifold.{u}}

theorem inclusion_oddLine {U V : Opens T.space} (h : U ≤ V) :
    (oddLine T).inclusion h = oddLineMap (T.inclusion h) 1 := by
  have e : (oddLineMap (T.incl V) 1).comp (oddLineMap (T.inclusion h) 1) =
      oddLineMap (T.incl U) 1 := by
    rw [oddLineMap_comp, OddIsometry.map_identity, one_mul, incl_comp_inclusion]
  refine incl_comp_injective (M := oddLine T) ((incl_comp_inclusion (M := oddLine T) h).trans ?_)
  exact (incl_oddLine U).trans (e.symm.trans (congrArg (Hom.comp · _) (incl_oddLine V).symm))

namespace OddFamily

variable {Y : OddFamily S}

/-- Isometries from odd lines over the members of an open cover of the parameters, equal on the
overlaps, come from exactly one isometry. -/
theorem Isometry.existsUnique_of_cover {ι : Type u} {O : ι → Opens T.space}
    (hO : ∀ t, ∃ i, t ∈ O i) (f : Hom T S)
    (e : ∀ i, Isometry (f.comp (T.incl (O i))) (line (T.sub (O i))) Y)
    (h : ∀ i j, (e i).map.comp (oddLineMap (T.inclusion (inf_le_left : O i ⊓ O j ≤ O i)) 1) =
      (e j).map.comp (oddLineMap (T.inclusion inf_le_right) 1)) :
    ∃! k : Isometry f (line T) Y, ∀ i, k.map.comp (oddLineMap (T.incl (O i)) 1) = (e i).map := by
  obtain ⟨ψ, hψ, hu⟩ := existsUnique_hom_of_cover (M := oddLine T) hO (fun i => (e i).map)
    fun i j => (congrArg (e i).map.comp (inclusion_oddLine (inf_le_left : O i ⊓ O j ≤ O i))).trans
      ((h i j).trans
        (congrArg (e j).map.comp (inclusion_oddLine (inf_le_right : O i ⊓ O j ≤ O j)).symm))
  have hψ' (i) : ψ.comp (oddLineMap (T.incl (O i)) 1) = (e i).map := incl_oddLine (O i) ▸ hψ i
  refine ⟨⟨ψ, oddLine_hom_ext_of_cover fun t => ?_, ?_⟩, hψ', fun k hk => Isometry.ext
    (hu k.map fun i => ?_)⟩
  · obtain ⟨i, hi⟩ := hO t
    refine ⟨O i, hi, (congrArg Y.proj.comp (hψ' i)).trans ((e i).proj_comp.trans ?_)⟩
    exact (congrArg f.comp (oddLineProj_comp_map (T.incl (O i)) 1)).symm
  · rintro _ rfl c hc t - ht
    obtain ⟨i, hi⟩ := hO t
    have h₁ := (e i).isometricAt _ rfl c hc ⟨t, hi⟩ trivial
      ((congrArg (fun k : Hom ((oddLine T).sub (O i)) Y.total => k ⟨t, hi⟩ ∈ c.domain) (hψ i)).mp
        ht)
    rw [← hψ i] at h₁
    obtain ⟨W, h, g, ht, eq⟩ := isometricAt_line_iff.1 h₁
    refine isometricAt_line_iff.2 ⟨subImage W, ?_, g, ⟨_, ht, rfl⟩, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact h hx
    · exact ((oddLine T).restrict_restrict _ _ _).symm.trans eq
  · rw [incl_oddLine]
    exact hk i

end OddFamily

end Supermanifold

end
