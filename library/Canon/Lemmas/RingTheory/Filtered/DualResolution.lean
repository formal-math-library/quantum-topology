import Canon.Lemmas.RingTheory.Filtered.GlobalDimension
import Canon.Lemmas.RingTheory.ProjectiveDual

/-!
# The projective resolution of length `n` and its dual

The chosen free resolution over a filtered ring with regular symbols is cut at place `n`: the
module there is the quotient of the free module by the relations at that place, and nothing is
left above. These modules are finite projective and resolve the presented module. If the support
of its symbols has height at least `n`, the dual complex has homology at place `n` only; by
`ProjectiveDual.exact_dual_dual_iff` its own dual is the resolution again.
-/

namespace FilteredAlgebra.SymbolRing

open Matrix

variable {D S : Type*} [Ring D] [CommRing S] [IsNoetherianRing S] (F : SymbolRing D S) {n : ℕ}
  (t : Stage D)

/-- The submodules divided out when the resolution is cut at place `n`. -/
noncomputable def cutSub (n k : ℕ) : Submodule D (Fin (F.stage t k).rank → D) :=
  if k < n then ⊥ else if k = n then (F.stage t k).sub else ⊤

theorem cutSub_of_lt {k : ℕ} (h : k < n) : F.cutSub t n k = ⊥ := if_pos h

theorem cutSub_self : F.cutSub t n n = (F.stage t n).sub := by
  rw [cutSub, if_neg (lt_irrefl n), if_pos rfl]

theorem cutSub_of_gt {k : ℕ} (h : n < k) : F.cutSub t n k = ⊤ := by
  rw [cutSub, if_neg (by omega), if_neg (by omega)]

/-- The modules of the cut resolution. -/
abbrev CutModule (n k : ℕ) : Type _ := (Fin (F.stage t k).rank → D) ⧸ F.cutSub t n k

theorem differential_mem_cutSub (n k : ℕ) :
    F.cutSub t n (k + 1) ≤ (F.cutSub t n k).comap (F.differential t k).vecMulLinear := by
  rcases lt_trichotomy (k + 1) n with h | h | h
  · rw [F.cutSub_of_lt t h]
    exact bot_le
  · subst h
    rw [F.cutSub_self t]
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mem_ker.1 (show x ∈
      LinearMap.ker (F.differential t k).vecMulLinear from hx)]
    exact zero_mem _
  · intro x _
    rcases Nat.lt_or_ge n k with h' | h'
    · rw [F.cutSub_of_gt t h']
      trivial
    · obtain rfl : k = n := by omega
      rw [F.cutSub_self t, Submodule.mem_comap, ← (F.isSymbolBasis_differential t k).range_vecMulLinear]
      exact ⟨x, rfl⟩

/-- The differentials of the cut resolution. -/
noncomputable def cutDifferential (n k : ℕ) : F.CutModule t n (k + 1) →ₗ[D] F.CutModule t n k :=
  (F.cutSub t n (k + 1)).mapQ (F.cutSub t n k) (F.differential t k).vecMulLinear
    (F.differential_mem_cutSub t n k)

theorem cutSub_zero_le (n : ℕ) : F.cutSub t n 0 ≤ t.sub := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rw [F.cutSub_self t]
    exact le_rfl
  · rw [F.cutSub_of_lt t h]
    exact bot_le

/-- The augmentation of the cut resolution. -/
noncomputable def cutAugmentation (n : ℕ) :
    F.CutModule t n 0 →ₗ[D] ((Fin t.rank → D) ⧸ t.sub) :=
  (F.cutSub t n 0).mapQ t.sub LinearMap.id (F.cutSub_zero_le t n)

theorem cutAugmentation_surjective (n : ℕ) : Function.Surjective (F.cutAugmentation t n) := by
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Submodule.Quotient.mk y, rfl⟩

theorem exact_cutDifferential_augmentation (n : ℕ) :
    Function.Exact (F.cutDifferential t n 0) (F.cutAugmentation t n) := by
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change ((Submodule.Quotient.mk y : (Fin t.rank → D) ⧸ t.sub) = 0) ↔ _
  refine ⟨fun hy => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (F.range_differential_zero t).ge ((Submodule.Quotient.mk_eq_zero t.sub).1 hy)
    exact ⟨Submodule.Quotient.mk z, congrArg Submodule.Quotient.mk hz⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [cutDifferential, Submodule.mapQ_apply, Submodule.Quotient.eq] at hz
    refine (Submodule.Quotient.mk_eq_zero t.sub).2 ?_
    rw [← sub_sub_cancel ((F.differential t 0).vecMulLinear w) y]
    exact sub_mem ((F.range_differential_zero t).le ⟨w, rfl⟩) (F.cutSub_zero_le t n hz)

theorem exact_cutDifferential (n k : ℕ) :
    Function.Exact (F.cutDifferential t n (k + 1)) (F.cutDifferential t n k) := by
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [cutDifferential, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨fun hy => ?_, ?_⟩
  · rcases Nat.lt_or_ge n (k + 1) with h | h
    · refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, Submodule.Quotient.mk_eq_zero, F.cutSub_of_gt t h]
      trivial
    · rw [F.cutSub_of_lt t (by omega), Submodule.mem_bot] at hy
      obtain ⟨z, hz⟩ := (F.range_differential_succ t k).ge (LinearMap.mem_ker.2 hy)
      exact ⟨Submodule.Quotient.mk z, congrArg Submodule.Quotient.mk hz⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [cutDifferential, Submodule.mapQ_apply, Submodule.Quotient.eq] at hz
    have hmem : (F.differential t (k + 1)).vecMulLinear w - y ∈
        (F.cutSub t n k).comap (F.differential t k).vecMulLinear :=
      F.differential_mem_cutSub t n k hz
    rw [Submodule.mem_comap, map_sub, LinearMap.mem_ker.1
      ((F.range_differential_succ t k).le ⟨w, rfl⟩), zero_sub, neg_mem_iff] at hmem
    exact hmem

theorem subsingleton_cutModule {k : ℕ} (h : n < k) : Subsingleton (F.CutModule t n k) := by
  rw [Submodule.Quotient.subsingleton_iff]
  exact F.cutSub_of_gt t h

/-- The modules of the cut resolution are projective. -/
theorem projective_cutModule (weak : F.op.HasHeightBound n)
    (hreg : ∀ (P : Ideal S) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    {N : ℕ} (hN : ∀ P : Ideal S, P.IsPrime → P.height ≤ N) (k : ℕ) :
    Module.Projective D (F.CutModule t n k) := by
  rcases lt_trichotomy k n with h | h | h
  · exact Module.Projective.of_equiv (Submodule.quotEquivOfEqBot _ (F.cutSub_of_lt t h)).symm
  · subst h
    have := F.projective_stage_sub weak hreg hN t (i := k) (Nat.le_succ k)
    have := F.finite_stage_sub t k
    obtain ⟨ρ, hρ⟩ := exists_retraction_of_forall_extends (F.stage t k).sub
      (F.exists_extension weak hreg t le_rfl)
    have := projective_quotient_of_retraction (F.stage t k).sub hρ
    exact Module.Projective.of_equiv (Submodule.quotEquivOfEq _ _ (F.cutSub_self t).symm)
  · have := F.subsingleton_cutModule t h
    infer_instance

/-- The dual complex of the cut resolution has no homology away from place `n` when the support
of the symbols has height at least `n`. -/
theorem exact_dual_cutDifferential (weak : F.op.HasHeightBound n)
    (hreg : ∀ (P : Ideal S) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    (hsupp : ∀ P : Ideal S, P.IsPrime →
      Module.annihilator S ((Fin t.rank → S) ⧸ F.symbolSpan t.shift t.sub) ≤ P → n ≤ P.height) :
    (0 < n → Function.Injective (LinearMap.lcomp Dᵐᵒᵖ D (F.cutDifferential t n 0))) ∧
      ∀ k, k + 1 ≠ n → Function.Exact (LinearMap.lcomp Dᵐᵒᵖ D (F.cutDifferential t n k))
        (LinearMap.lcomp Dᵐᵒᵖ D (F.cutDifferential t n (k + 1))) := by
  classical
  obtain ⟨h0, hlt⟩ := F.ker_dualDifferential_le_of_lt weak hreg t hsupp
  have hvec : ∀ (k : ℕ) (φ : F.CutModule t n k →ₗ[D] D), φ.comp (F.cutDifferential t n k) = 0 →
      ProjectiveDual.dualVectorEquiv D _ (φ.comp (F.cutSub t n k).mkQ) ∈
        LinearMap.ker (F.dualDifferential t k).vecMulLinear := fun k φ hφ => by
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, dualDifferential, FilteredAlgebra.dualMatrix,
      ← ProjectiveDual.dualVectorEquiv_comp, LinearMap.comp_assoc,
      ← Submodule.mapQ_mkQ (F.cutSub t n (k + 1)) (F.cutSub t n k)
        (F.differential t k).vecMulLinear (h := F.differential_mem_cutSub t n k),
      ← LinearMap.comp_assoc]
    rw [show φ.comp ((F.cutSub t n (k + 1)).mapQ (F.cutSub t n k)
      (F.differential t k).vecMulLinear (F.differential_mem_cutSub t n k)) = 0 from hφ,
      LinearMap.zero_comp, map_zero]
  refine ⟨fun hn => (injective_iff_map_eq_zero _).2 fun φ hφ => ?_, fun k hk φ => ⟨fun hφ => ?_, ?_⟩⟩
  · have := hvec 0 φ (LinearMap.ext fun x => LinearMap.congr_fun hφ x)
    rw [h0 hn, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at this
    exact Submodule.linearMap_qext _ (by simpa using this)
  · rcases Nat.lt_or_ge n (k + 1) with h | h
    · have := F.subsingleton_cutModule t h
      refine ⟨0, LinearMap.ext fun x => ?_⟩
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    · obtain ⟨u, hu⟩ := hlt k (by omega) (hvec (k + 1) φ
        (LinearMap.ext fun x => LinearMap.congr_fun hφ x))
      let ψ : F.CutModule t n k →ₗ[D] D := (F.cutSub t n k).liftQ
        ((ProjectiveDual.dualVectorEquiv D _).symm u)
        (by rw [F.cutSub_of_lt t (by omega)]; exact bot_le)
      refine ⟨ψ, Submodule.linearMap_qext _ ((ProjectiveDual.dualVectorEquiv D _).injective ?_)⟩
      rw [← hu]
      have hψ : (LinearMap.lcomp Dᵐᵒᵖ D (F.cutDifferential t n k) ψ).comp
          (F.cutSub t n (k + 1)).mkQ =
            ((ProjectiveDual.dualVectorEquiv D _).symm u).comp (F.differential t k).vecMulLinear :=
        LinearMap.ext fun x => rfl
      rw [hψ, ProjectiveDual.dualVectorEquiv_comp, LinearEquiv.apply_symm_apply]
      rfl
  · rintro ⟨ψ, rfl⟩
    refine LinearMap.ext fun x => ?_
    show ψ (F.cutDifferential t n k (F.cutDifferential t n (k + 1) x)) = 0
    rw [(F.exact_cutDifferential t n k).apply_apply_eq_zero, map_zero]

end FilteredAlgebra.SymbolRing
