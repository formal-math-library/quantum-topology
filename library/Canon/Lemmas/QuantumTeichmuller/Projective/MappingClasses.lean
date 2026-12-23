import Canon.Lemmas.FareySet.SymmetryIsotopy
import Canon.Lemmas.FareySet.SymmetryLifts
import Canon.Lemmas.Published5.PunctureFunction
import Canon.Lemmas.QuantumTeichmuller.ModularGroupoid
import Canon.Lemmas.Surface.PuncturedType
import Canon.Lemmas.Teichmuller.Penner.IsotopySurface
import Canon.Surface.MappingClassGroup

/-!
# Mapping classes as symmetries of the Farey set

The symmetries of the lifts of the diffeomorphisms of one mapping class differ by deck
transformations, so a class that preserves a function of the punctures does so with all its
symmetries.  A punctured surface has one orbit of cusps for each puncture.

## Main results

* `FareySet.IdealTriangulation.exists_smul_of_mk_eq`: one class.
* `FareySet.IdealTriangulation.mem_cuspFunctionStabilizer`: classes that preserve a function.
* `FareySet.IdealTriangulation.exists_puncture_representatives`: the orbits of cusps.
-/

open Filter Teichmuller Teichmuller.DecoratedSpace
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [T2Space S]

/-- Diffeomorphisms of one mapping class induce the same symmetries up to deck transformations. -/
theorem exists_smul_of_mk_eq (T : IdealTriangulation G p cusp ι)
    {ψ ψ' : Surface.diffeoGroup o (∅ : Set S)}
    (h : (QuotientGroup.mk ψ : Surface.Mod o ∅) = QuotientGroup.mk ψ') {Φ Φ' : Equiv.Perm C}
    (hs : IsSymmetryOver p cusp (ψ : S ≃ₜ S) Φ) (hs' : IsSymmetryOver p cusp (ψ' : S ≃ₜ S) Φ') :
    ∃ g : G, ∀ c, Φ' c = g • Φ c := by
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨F, -, hsm, hF0, hF1⟩ := Surface.Mod.mk_eq_mk_iff.1 h
  have hc : Continuous fun q : ℝ × S => F q.1 q.2 := hsm.continuous
  refine T.exists_smul_of_isotopy
    ⟨fun q : I × S => F q.1 ((ψ : S ≃ₜ S).symm q.2), hc.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((ψ : S ≃ₜ S).symm.continuous.comp continuous_snd))⟩
    (fun t => (F t).isHomeomorph.comp (ψ : S ≃ₜ S).symm.isHomeomorph) (fun x => ?_) (fun x => ?_)
    hs hs'
  · show F 0 _ = x
    rw [hF0, Homeomorph.apply_symm_apply]
  · show F 1 _ = _
    rw [hF1, Homeomorph.symm_apply_apply]

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] in
/-- Symmetries that differ by a deck transformation move triangulations in the same way. -/
theorem smul_eq_smul_of_forall (A : IdealTriangulation G p cusp ι)
    {Φ Φ' : orderNormalizer G C} {g : G}
    (h : ∀ c, (Φ' : Equiv.Perm C) c = g • (Φ : Equiv.Perm C) c) : Φ' • A = Φ • A := by
  have := A.isFareyAction
  have e : Φ' = smulPerm g * Φ := Subtype.ext (Equiv.ext h)
  rw [e, mul_smul, smulPerm_smul]

variable {Sbar X : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {g k : ℕ} {lam : Puncture j → X}
  {μ : C → X}

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] in
/-- A function of the punctures gives a function of the cusps that is invariant under deck
transformations. -/
theorem smul_eq_of_tendsto (T : IdealTriangulation G p cusp ι)
    (hS : Surface.IsPuncturedSurface j g k)
    (hμ : ∀ c (P : Puncture j), Tendsto (fun e => j (p e)) (cusp c) (𝓝 P.1) → μ c = lam P)
    (a : G) (c : C) : μ (a • c) = μ c := by
  obtain ⟨pt, hpt, hrange, h⟩ := T.exists_punctureMap hS
  have hmem (c : C) : pt c ∉ Set.range j := hrange.subset (Set.mem_range_self c)
  rw [hμ _ ⟨_, hmem _⟩ (hpt _), hμ _ ⟨_, hmem _⟩ (hpt c)]
  exact congrArg lam (Subtype.ext ((h c (a • c)).2 ⟨a, rfl⟩).symm)

omit [T2Space S] in
/-- A mapping class preserves a function of the punctures when all its symmetries preserve the
function of the cusps. -/
theorem mem_cuspFunctionStabilizer (T : IdealTriangulation G p cusp ι)
    (hS : Surface.IsPuncturedSurface j g k) (ho : InducesOrientation o p cusp)
    (hμ : ∀ c (P : Puncture j), Tendsto (fun e => j (p e)) (cusp c) (𝓝 P.1) → μ c = lam P)
    {x : Surface.Mod o (∅ : Set S)} :
    x ∈ Published5.cuspFunctionStabilizer hS o lam ↔
      ∀ (ψ : Surface.diffeoGroup o (∅ : Set S)) (Φ : Equiv.Perm C),
        (QuotientGroup.mk ψ : Surface.Mod o ∅) = x → IsSymmetryOver p cusp (ψ : S ≃ₜ S) Φ →
          ∀ c, μ (Φ c) = μ c := by
  have : T2Space Sbar := hS.1.t2Space
  obtain ⟨pt, hpt, hrange, -⟩ := T.exists_punctureMap hS
  have hmem (c : C) : pt c ∉ Set.range j := hrange.subset (Set.mem_range_self c)
  have hperm {ψ : S ≃ₜ S} {Φ : Equiv.Perm C} (h : IsSymmetryOver p cusp ψ Φ) (c : C) :
      (⟨pt (Φ c), hmem _⟩ : Puncture j) = punctureMap j ψ ⟨pt c, hmem c⟩ := Subtype.ext <| by
    obtain ⟨L, hL, hc⟩ := h
    have := T.cusp_neBot c
    have h1 : Tendsto (fun e => j (p (L e))) (cusp c) (𝓝 (pt (Φ c))) := (hpt (Φ c)).comp (hc c).le
    simp only [hL] at h1
    exact tendsto_nhds_unique h1
      ((tendsto_punctureMap hS ψ ⟨pt c, hmem c⟩).comp (tendsto_comap_iff.2 (hpt c)))
  constructor
  · rintro h ψ Φ rfl hΦ c
    rw [hμ _ ⟨_, hmem _⟩ (hpt _), hμ _ ⟨_, hmem _⟩ (hpt c), hperm hΦ,
      (Published5.mk_mem_cuspFunctionStabilizer_iff hS ψ).1 h]
  · intro h
    obtain ⟨ψ, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨Φ, hΦ⟩ := exists_isSymmetryOver T ho ψ.2.1.1.2.2
    refine (Published5.mk_mem_cuspFunctionStabilizer_iff hS ψ).2 fun q => ?_
    obtain ⟨c, hc⟩ : q.1 ∈ Set.range pt := hrange ▸ q.2
    obtain rfl : ⟨pt c, hmem c⟩ = q := Subtype.ext hc
    rw [← hperm hΦ, ← hμ _ ⟨_, hmem _⟩ (hpt _), h ψ Φ rfl hΦ, hμ _ ⟨_, hmem _⟩ (hpt c)]

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] in
/-- Representatives of the orbits of cusps, one over each puncture. -/
theorem exists_puncture_representatives (T : IdealTriangulation G p cusp ι)
    (hS : Surface.IsPuncturedSurface j g k) :
    ∃ c : Fin k → C, ∀ d : C, ∃! i, d ∈ MulAction.orbit G (c i) := by
  obtain ⟨pt, -, hrange, hpt⟩ := T.exists_punctureMap hS
  let e : Fin k ≃ ((Set.range j)ᶜ : Set Sbar) :=
    (Fin.castOrderIso ((Nat.card_coe_set_eq _).trans hS.2.2.2).symm).toEquiv.trans
      (have := hS.2.2.1.to_subtype; (Finite.equivFin _).symm)
  have hex : ∀ i, ∃ c, pt c = e i := fun i => by
    have h : (e i : Sbar) ∈ Set.range pt := by rw [hrange]; exact (e i).2
    exact h
  choose c hc using hex
  refine ⟨c, fun d => ?_⟩
  have hd : pt d ∈ (Set.range j)ᶜ := hrange ▸ Set.mem_range_self d
  refine ⟨e.symm ⟨pt d, hd⟩, ?_, fun i hi => ?_⟩
  · obtain ⟨a, ha⟩ := (hpt (c (e.symm ⟨pt d, hd⟩)) d).1 (by rw [hc, Equiv.apply_symm_apply])
    exact ⟨a, ha⟩
  · obtain ⟨a, ha⟩ := hi
    rw [Equiv.eq_symm_apply]
    exact Subtype.ext ((hc i).symm.trans ((hpt (c i) d).2 ⟨a, ha⟩))

end IdealTriangulation

end FareySet
