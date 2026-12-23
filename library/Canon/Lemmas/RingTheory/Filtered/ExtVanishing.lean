import Canon.Lemmas.RingTheory.Filtered.DualResolution
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Extensions by the ring of a module with small support

Along the free resolution by stages the extensions of a presented module by the ring move down to
the syzygies. If the symbols form a regular ring and the support of those of the module has height
at least `n`, the transposed differentials are exact away from place `n`, so the extensions by the
ring vanish away from degree `n`.

## Main results

* `FilteredAlgebra.SymbolRing.ext_stage_eq_zero`
-/

open CategoryTheory Limits Abelian Matrix

universe w v u

noncomputable section

namespace FilteredAlgebra.SymbolRing

variable {D : Type v} {S : Type u} [Ring D] [CommRing S] [IsNoetherianRing S]
  (F : SymbolRing D S) (t : Stage D)

/-- The module presented by a stage. -/
abbrev stageModule (m : ℕ) : ModuleCat.{v} D :=
  ModuleCat.of D ((Fin (F.stage t m).rank → D) ⧸ (F.stage t m).sub)

/-- A stage presents the image of its differential. -/
def stageInclusion (m : ℕ) :
    F.stageModule t (m + 1) ⟶ ModuleCat.of D (Fin (F.stage t m).rank → D) :=
  ModuleCat.ofHom ((F.stage t (m + 1)).sub.liftQ (F.differential t m).vecMulLinear
    ((F.isSymbolBasis_differential t (m + 1)).range_vecMulLinear.ge.trans
      (F.range_differential_succ t m).le))

/-- The projection of a free module onto the module presented. -/
def stageProjection (m : ℕ) :
    ModuleCat.of D (Fin (F.stage t m).rank → D) ⟶ F.stageModule t m :=
  ModuleCat.ofHom (F.stage t m).sub.mkQ

theorem stageInclusion_projection (m : ℕ) :
    F.stageInclusion t m ≫ F.stageProjection t m = 0 :=
  ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun x =>
    (Submodule.Quotient.mk_eq_zero _).2
      ((F.isSymbolBasis_differential t m).range_vecMulLinear.le ⟨x, rfl⟩)

/-- The presentations of the stages as short exact sequences. -/
abbrev stageSequence (m : ℕ) : ShortComplex (ModuleCat.{v} D) :=
  ShortComplex.mk _ _ (F.stageInclusion_projection t m)

theorem shortExact_stageSequence (m : ℕ) : (F.stageSequence t m).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).2 <| LinearMap.ker_eq_bot.1 <|
    Submodule.ker_liftQ_eq_bot _ _ _ <| (F.range_differential_succ t m).ge.trans
      (F.isSymbolBasis_differential t (m + 1)).range_vecMulLinear.le
  epi_g := (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx => by
    obtain ⟨y, hy⟩ := (F.isSymbolBasis_differential t m).range_vecMulLinear.ge
      ((Submodule.Quotient.mk_eq_zero _).1 hx)
    exact ⟨Submodule.Quotient.mk y, hy⟩

variable [HasExt.{w} (ModuleCat.{v} D)]

/-- Extensions in positive degree of the free modules vanish. -/
theorem ext_free_eq_zero (r i : ℕ)
    (x : Ext.{w} (ModuleCat.of D (Fin r → D)) (ModuleCat.of D D) (i + 1)) : x = 0 :=
  haveI : Projective (ModuleCat.of D (Fin r → D)) :=
    (IsProjective.iff_projective _).1 inferInstance
  x.eq_zero_of_projective

/-- One step down the resolution. -/
theorem ext_stage_succ_eq_zero {m i : ℕ}
    (h : ∀ x : Ext.{w} (F.stageModule t (m + 1)) (ModuleCat.of D D) (i + 1), x = 0)
    (x : Ext.{w} (F.stageModule t m) (ModuleCat.of D D) (i + 1 + 1)) : x = 0 := by
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ (F.shortExact_stageSequence t m) _ x
    (ext_free_eq_zero _ _ _) (add_comm 1 (i + 1))
  rw [h y, Ext.comp_zero]

/-- The first extensions of a stage vanish if the transposed differentials are exact one place
further. -/
theorem ext_one_stage_eq_zero {m : ℕ}
    (h : LinearMap.ker (F.dualDifferential t (m + 1)).vecMulLinear ≤
      LinearMap.range (F.dualDifferential t m).vecMulLinear)
    (x : Ext.{w} (F.stageModule t m) (ModuleCat.of D D) (0 + 1)) : x = 0 := by
  classical
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ (F.shortExact_stageSequence t m) _ x
    (ext_free_eq_zero _ _ _) (add_comm 1 0)
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  -- the map of the syzygy extends to the free module
  let φ' : (Fin (F.stage t (m + 1)).rank → D) →ₗ[D] D :=
    φ.hom.comp (F.stage t (m + 1)).sub.mkQ
  have hcomp : φ'.comp (F.differential t (m + 1)).vecMulLinear = 0 := LinearMap.ext fun z => by
    show φ.hom (Submodule.Quotient.mk _) = 0
    rw [(Submodule.Quotient.mk_eq_zero _).2
      ((F.isSymbolBasis_differential t (m + 1)).range_vecMulLinear.le ⟨z, rfl⟩), map_zero]
  have hker : ProjectiveDual.dualVectorEquiv D _ φ' ∈
      LinearMap.ker (F.dualDifferential t (m + 1)).vecMulLinear := by
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, dualDifferential, FilteredAlgebra.dualMatrix,
      ← ProjectiveDual.dualVectorEquiv_comp, hcomp, map_zero]
  obtain ⟨u, hu⟩ := h hker
  let ψ := (ProjectiveDual.dualVectorEquiv D _).symm u
  have hψ : ψ.comp (F.differential t m).vecMulLinear = φ' := by
    refine (ProjectiveDual.dualVectorEquiv D _).injective ?_
    rw [ProjectiveDual.dualVectorEquiv_comp, LinearEquiv.apply_symm_apply]
    exact hu
  have : φ = F.stageInclusion t m ≫ ModuleCat.ofHom ψ :=
    ModuleCat.hom_ext (Submodule.linearMap_qext _ hψ.symm)
  rw [this, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (by omega),
    (F.shortExact_stageSequence t m).extClass_comp, Ext.zero_comp]

/-- Extensions of positive degree of a presented module by the ring: zero where the transposed
differentials are exact. -/
theorem ext_stage_eq_zero_of_exact : ∀ {i : ℕ} (m : ℕ),
    LinearMap.ker (F.dualDifferential t (m + i + 1)).vecMulLinear ≤
        LinearMap.range (F.dualDifferential t (m + i)).vecMulLinear →
      ∀ x : Ext.{w} (F.stageModule t m) (ModuleCat.of D D) (i + 1), x = 0
  | 0, m, h => F.ext_one_stage_eq_zero t h
  | i + 1, m, h => F.ext_stage_succ_eq_zero t
      (ext_stage_eq_zero_of_exact (i := i) (m + 1) (by rwa [Nat.add_right_comm m 1 i]))

variable {n : ℕ}

/-- **Concentration of extensions.** With regular symbols and a support of height at least `n`,
the extensions of the presented module by the ring vanish away from degree `n`. -/
theorem ext_stage_eq_zero (weak : F.op.HasHeightBound n)
    (hreg : ∀ (P : Ideal S) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    (hsupp : ∀ P : Ideal S, P.IsPrime →
      Module.annihilator S ((Fin t.rank → S) ⧸ F.symbolSpan t.shift t.sub) ≤ P → n ≤ P.height)
    {i : ℕ} (hi : i ≠ n) (x : Ext.{w} (F.stageModule t 0) (ModuleCat.of D D) i) : x = 0 := by
  classical
  obtain ⟨h0, hlt⟩ := F.ker_dualDifferential_le_of_lt weak hreg t hsupp
  cases i with
  | zero =>
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    suffices φ = 0 by rw [this, Ext.mk₀_zero]
    let φ' : (Fin (F.stage t 0).rank → D) →ₗ[D] D := φ.hom.comp (F.stage t 0).sub.mkQ
    have hker : ProjectiveDual.dualVectorEquiv D _ φ' ∈
        LinearMap.ker (F.dualDifferential t 0).vecMulLinear := by
      rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, dualDifferential,
        FilteredAlgebra.dualMatrix, ← ProjectiveDual.dualVectorEquiv_comp, LinearEquiv.map_eq_zero_iff]
      refine LinearMap.ext fun z => ?_
      show φ.hom (Submodule.Quotient.mk _) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).2
        ((F.isSymbolBasis_differential t 0).range_vecMulLinear.le ⟨z, rfl⟩), map_zero]
    rw [h0 (Nat.pos_of_ne_zero (Ne.symm hi)), Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hker
    exact ModuleCat.hom_ext (Submodule.linearMap_qext _ hker)
  | succ i =>
    refine F.ext_stage_eq_zero_of_exact t 0 ?_ x
    rw [Nat.zero_add]
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · exact hlt i h
    · exact F.ker_dualDifferential_le_of_le weak hreg t (by omega)

end FilteredAlgebra.SymbolRing
