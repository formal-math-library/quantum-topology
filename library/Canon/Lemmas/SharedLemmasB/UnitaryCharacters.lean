import Canon.CharacterVariety.Character
import Canon.Lemmas.CharacterVariety.UnitaryDensity
import Canon.Lemmas.SU2Rep.Character
import Canon.Lemmas.SU2Rep.Liouville
import Canon.SU2Rep.TraceCharts

/-!
# Characters of representations in `SU(2)` among those of representations in `SL₂(ℂ)`

A representation in `SU(2)` is one in `SL₂(ℂ)`, so its class has a character in the character set
of the group. The trace functions of the representation space in `SU(2)` are the restrictions of
the trace functions of the character set, and the representation space is a closed subset of it.
-/

open Matrix Topology CharacterVariety SU2Rep

namespace SharedLemmasB

variable {Γ : Type*} [Group Γ]

/-- The character of a class of representations in `SU(2)`, as the character of a representation
in `SL₂(ℂ)`. -/
noncomputable def unitaryCharacter : RepSpace Γ → characterSet Γ :=
  Quotient.lift (fun ρ => characterMapB (specialUnitaryGroup.toSpecialLinearGroup.comp ρ)) <| by
    rintro ρ σ ⟨g, rfl⟩
    exact Subtype.ext (funext fun γ => (trace_conj g (ρ γ)).symm)

/-- **The trace functions agree**: the trace function of an element of the group on the
representation space in `SU(2)` is the restriction of its trace function on the character set. -/
theorem traceFunction_unitaryCharacter (γ : Γ) (x : RepSpace Γ) :
    traceFunction γ (unitaryCharacter x) = RepSpace.trace γ x := by
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  change (ρ γ).1.trace = (((ρ γ).1.trace).re : ℂ)
  rw [trace_su2, Complex.ofReal_re]

/-- **The representation space in `SU(2)` is closed in the character set**, with the topology of
pointwise convergence of characters. -/
theorem isClosedEmbedding_unitaryCharacter :
    IsClosedEmbedding (unitaryCharacter : RepSpace Γ → characterSet Γ) := by
  let _ := homTopology Γ
  have : CompactSpace (RepSpace Γ) := compactSpace_quotient isInducing_homTopology (conjSetoid Γ)
  refine Continuous.isClosedEmbedding ?_ fun x y hxy => ?_
  · refine Continuous.subtype_mk (continuous_pi fun γ => ?_) _
    exact (Complex.continuous_ofReal.comp (continuous_repSpaceTrace γ)).congr
      fun x => (traceFunction_unitaryCharacter γ x).symm
  · obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨σ, rfl⟩ := Quotient.mk_surjective y
    obtain ⟨g, hg⟩ := exists_conj_eq_of_forall_re_eq ρ σ fun γ => by
      have h : (ρ γ).1.trace = (σ γ).1.trace := congrFun (congrArg Subtype.val hxy) γ
      rw [trace_su2, trace_su2, Complex.ofReal_inj] at h
      linarith
    exact Quotient.sound ⟨g, MonoidHom.ext hg⟩

end SharedLemmasB
