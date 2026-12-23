/-
Dense half-orbits on the space of cosets of a lattice: proof.
-/
import Canon.Lemmas.Dynamics.ContractionDensity
import Canon.MeasureTheory.MostowErgodic.Statements
import Mathlib.Algebra.Order.Positive.Field

/-!
# Proof of Mostow's ergodic theorem

The relation of the affine group shows that the one-parameter groups with image `a` conjugate
`b i s` into `b i (t * s)`, so contract it to `1`; Mautner's phenomenon then makes almost every
half-orbit dense.
-/

open MeasureTheory Set

namespace Subgroup

/-- A homomorphism on the positive reals, continued by `1` to the reals. -/
private noncomputable def extendPos {G : Type*} [Group G] (a : {t : ℝ // 0 < t} →* G) (t : ℝ) :
    G :=
  if h : 0 < t then a ⟨t, h⟩ else 1

private theorem extendPos_apply {G : Type*} [Group G] (a : {t : ℝ // 0 < t} →* G)
    (t : {t : ℝ // 0 < t}) : extendPos a t = a t :=
  dif_pos t.2

private theorem image_extendPos {G : Type*} [Group G] (a : {t : ℝ // 0 < t} →* G) :
    extendPos a '' Ioi 0 = (a.range : Set G) :=
  subset_antisymm (by rintro _ ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (extendPos_apply a ⟨t, ht⟩).symm⟩)
    (by rintro _ ⟨t, rfl⟩; exact ⟨t, t.2, extendPos_apply a t⟩)

/-- Mostow's ergodic theorem: in the presence of contracted one-parameter subgroups that with the
image of `a` generate, almost every half-orbit on the cosets of a lattice is dense.

Route: `MeasureTheory.mem_aeStabilizer_of_conj_tendsto_one` is Mautner's phenomenon, here for
invariant sets rather than square integrable functions (no unitary representation is used);
`MeasureTheory.ae_dense_semiOrbit` gives density from it directly, in place of the ergodicity of
the group of `a`; `MeasureTheory.absolutelyContinuous_of_smulInvariant` carries the null set to
every invariant measure; `MeasureTheory.ae_dense_contractingOrbit` assembles these. -/
theorem ae_dense_halfOrbit_of_hasFiniteCovolume_proved {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (Γ : Subgroup G) (hd : DiscreteTopology Γ) (hc : Γ.HasFiniteCovolume)
    (a : {t : ℝ // 0 < t} →* G) (_ha : Topology.IsEmbedding a)
    {I : Type*} (b : I → Multiplicative ℝ →* G) (hb : ∀ i, Topology.IsEmbedding (b i))
    (hab : ∀ i, ∃ α : {t : ℝ // 0 < t} →* G, Topology.IsEmbedding α ∧ α.range = a.range ∧
      ∀ (s s' : ℝ) (t t' : {t : ℝ // 0 < t}),
        b i (Multiplicative.ofAdd s) * α t * (b i (Multiplicative.ofAdd s') * α t') =
          b i (Multiplicative.ofAdd (s + t * s')) * α (t * t'))
    (hgen : a.range ⊔ ⨆ i, (b i).range = ⊤) :
    letI : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
    ∀ ν : Measure (G ⧸ Γ), SigmaFinite ν → SMulInvariantMeasure G (G ⧸ Γ) ν →
      ∀ᵐ q ∂ν, Dense {g : G | ∃ t : {t : ℝ // 0 < t}, (t : ℝ) ≤ 1 ∧
        (g : G ⧸ Γ) = a t • q} := by
  let : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  have : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  intro ν hν hνG
  obtain ⟨-, m, hm0, hmf, hmG⟩ := hc
  choose α hα hαr hrel using hab
  refine (ae_dense_contractingOrbit m hm0 ν (extendPos a) ?_
    (fun i s => b i (Multiplicative.ofAdd s)) (fun i => extendPos (α i)) ?_ ?_ ?_ ?_ ?_).mono
    fun q hq => hq.mono ?_
  · intro t t' ht ht'
    have h := map_mul a ⟨t, ht⟩ ⟨t', ht'⟩
    rw [← extendPos_apply a, ← extendPos_apply a, ← extendPos_apply a] at h
    exact h
  · exact fun i => ((hb i).continuous.comp continuous_ofAdd).continuousAt
  · exact fun i => by simp
  · intro i t ht
    change extendPos (α i) ((⟨t, ht⟩ : {t : ℝ // 0 < t}) : ℝ) ∈ _
    rw [image_extendPos, extendPos_apply, ← hαr i]
    exact ⟨_, rfl⟩
  · intro i s t ht
    rw [show extendPos (α i) t = α i ⟨t, ht⟩ from extendPos_apply (α i) ⟨t, ht⟩]
    have h := hrel i 0 s ⟨t, ht⟩ 1
    simp only [ofAdd_zero, map_one, one_mul, mul_one, zero_add] at h
    exact (eq_mul_inv_of_mul_eq h.symm).symm
  · rw [image_extendPos, ← hgen, Subgroup.closure_union, Subgroup.closure_eq,
      Subgroup.closure_iUnion]
    refine congrArg (a.range ⊔ ·) (iSup_congr fun i => ?_)
    rw [show range (fun s => b i (Multiplicative.ofAdd s)) = ((b i).range : Set G) from
      Multiplicative.ofAdd.surjective.range_comp (b i)]
    exact Subgroup.closure_eq _
  · rintro g ⟨t, ht, k, rfl, γ, hγ, rfl⟩
    refine ⟨⟨t, ht.1⟩, ht.2, ?_⟩
    rw [QuotientGroup.mk_mul_of_mem _ hγ, ← extendPos_apply a ⟨t, ht.1⟩]
    rfl

end Subgroup
