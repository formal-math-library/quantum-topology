import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoverHomology
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CyclicCoverVanishing

/-!
# The homology of intermediate coverings modulo a prime

When the integral homology of a covering between the maximal abelian one and the space is
divisible by `p` in one degree and free of `p`-torsion in the degree below, the cellular complex
with coefficients reduced modulo `p` has no homology in that degree.

## Main results

* `BasedChainComplex.subsingleton_homology_reduction`
* `CellularChainComplex.subsingleton_homology_reduction`
-/

noncomputable section

namespace Canon

open Set Topology

namespace BasedChainComplex

variable {R S : Type*} [CommRing R] [CommRing S] (C : BasedChainComplex R)

/-- If the homology is divisible by `p` in one degree and has no `p`-torsion in the degree below,
the complex reduced modulo a `p` that kills no non-zero element has no homology in that degree. -/
theorem subsingleton_homology_reduction {f : R →+* S} {p : R} (hf : Function.Surjective f)
    (hreg : ∀ r, p * r = 0 → r = 0) (hker : ∀ r, f r = 0 ↔ p ∣ r) {i : ℕ}
    (hdiv : ∀ ζ : C.Homology (i + 1), ∃ η, ζ = p • η)
    (htor : ∀ ζ : C.Homology i, p • ζ = 0 → ζ = 0) :
    Subsingleton ((C.baseChange f).Homology (i + 1)) := by
  have hinj : ∀ {m} {u : C.Chains m}, p • u = 0 → u = 0 := fun h ↦
    funext fun k ↦ hreg _ (congrFun h k)
  refine (C.subsingleton_reduction_iff hf).2 fun z hz ↦ ?_
  choose u hu using fun k ↦ (hker _).1 (hz k)
  have hdz : C.d i z = p • u := funext hu
  have hu0 : u ∈ C.cycles i := by
    cases i with
    | zero => trivial
    | succ m =>
      refine LinearMap.mem_ker.2 (hinj ?_)
      rw [← map_smul, ← hdz]
      exact LinearMap.mem_ker.1 (C.boundaries_le_cycles (m + 1) ⟨z, rfl⟩)
  obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1
    (htor (Submodule.Quotient.mk ⟨u, hu0⟩) ((Submodule.Quotient.mk_eq_zero _).2 ⟨z, hdz⟩))
  have hcyc : z - p • b ∈ C.cycles (i + 1) := by
    refine LinearMap.mem_ker.2 ?_
    rw [map_sub, map_smul, hdz, show C.d i b = u from hb, sub_self]
  obtain ⟨η, hη⟩ := hdiv (Submodule.Quotient.mk ⟨_, hcyc⟩)
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ η
  obtain ⟨e, he⟩ := (Submodule.Quotient.eq _).1 hη
  refine ⟨e, fun k ↦ (hker _).2 ⟨b k + c k, ?_⟩⟩
  have := congrFun (show C.d (i + 1) e = z - p • b - p • c from he) k
  rw [this]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end BasedChainComplex

variable {X : Type} [TopologicalSpace X] {x : X} [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)]
  {P : MaximalAbelianCover X x} {G : Type} [CommGroup G] {E : Type} [TopologicalSpace E]
  [MulAction G E] [ContinuousConstSMul G E] {π : Abelianization (FundamentalGroup X x) →* G}
  {p : E → X} {q : C(P.Total, E)}

/-- When the homology of an intermediate covering is divisible by `ℓ` in one degree and has no
`ℓ`-torsion below, the cellular complex with coefficients in a reduction of `ℤ[G]` modulo `ℓ` has
no homology in that degree. -/
theorem CellularChainComplex.subsingleton_homology_reduction (K : CellularChainComplex P)
    (hq : P.IsIntermediateCover π p q) {ℓ : ℕ} (hℓ : ℓ ≠ 0) {S : Type*} [CommRing S]
    {θ : MonoidAlgebra ℤ G →+* S} (hθ : Function.Surjective θ)
    (hker : ∀ a, θ a = 0 ↔ (ℓ : MonoidAlgebra ℤ G) ∣ a) {i : ℕ}
    (hdiv : ∀ c : singularHomology (i + 1) E, ∃ c', c = ℓ • c')
    (htor : ∀ c : singularHomology i E, ℓ • c = 0 → c = 0) :
    Subsingleton ((K.complex.baseChange (θ.comp (MonoidAlgebra.mapDomainRingHom ℤ π))).Homology
      (i + 1)) := by
  rw [← BasedChainComplex.baseChange_baseChange]
  obtain ⟨f, -⟩ := K.exists_homologyEquiv_intermediateCover hq (i + 1)
  obtain ⟨g, -⟩ := K.exists_homologyEquiv_intermediateCover hq i
  refine BasedChainComplex.subsingleton_homology_reduction _ hθ (fun r hr ↦ ?_) hker
    (fun ζ ↦ ?_) fun ζ hζ ↦ ?_
  · rw [← nsmul_eq_mul] at hr
    refine MonoidAlgebra.ext (Finsupp.ext fun h ↦ ?_)
    have := congrArg (fun a : MonoidAlgebra ℤ G ↦ a.coeff h) hr
    simpa [hℓ, -nsmul_eq_mul] using this
  · obtain ⟨c, hc⟩ := hdiv (f ζ)
    exact ⟨f.symm c,
      f.injective (by rw [Nat.cast_smul_eq_nsmul, map_nsmul, f.apply_symm_apply, hc])⟩
  · rw [Nat.cast_smul_eq_nsmul] at hζ
    exact g.injective (by rw [map_zero]; exact htor _ (by rw [← map_nsmul, hζ, map_zero]))

end Canon

end
