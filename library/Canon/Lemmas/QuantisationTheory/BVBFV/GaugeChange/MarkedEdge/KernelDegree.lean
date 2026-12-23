/-
The shape and degree of the collapse with a mark.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorDegree
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Kernel
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.BoundaryKernel

/-!
# The kernel with a mark has degree zero

A mark lowers the degree of the form of a face by one, so the composite field of a collapsed
subgraph with a mark has the degree of the collapsed fields.

## Main results

* `QuantisationTheory.BVBFV.isWordKernel_markedKernel`: it gives constants or composite fields.
* `QuantisationTheory.BVBFV.isEvenKernel_markedKernel`: **it has degree zero.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} (V : Interaction n P.M ι)
  (G : GaugeData n P.M P.N) (lam : P.PairForm q) (oN : Manifold.Orientation (𝓡 n) P.N) (K : ℕ)

/-- A collapse with a mark gives a constant or a composite field. -/
theorem isWordKernel_markedKernel : IsWordKernel G (markedKernel V G lam oN K) := by
  intro S c hc
  simp only [markedKernel, List.mem_flatMap] at hc
  obtain ⟨inA, -, hc⟩ := hc
  split_ifs at hc with h
  · simp only [List.mem_flatMap, markedEntry, List.mem_map, collapsedEntry] at hc
    obtain ⟨k', -, τ, -, Q, -, g, -, d, hd, rfl⟩ := hc
    split_ifs at hd
    · exact .inr ⟨_, _, _, _, congrArg Prod.snd (List.mem_singleton.1 hd)⟩
    · simp at hd
    · exact .inl (congrArg Prod.snd (List.mem_singleton.1 hd))
    · simp at hd
  · simp at hc

variable {V G lam}

/-- **The kernel with a mark has degree zero.** -/
theorem isEvenKernel_markedKernel (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) :
    IsEvenKernel (markedKernel V G lam oN K) F := by
  classical
  intro S c hc
  simp only [markedKernel, List.mem_flatMap] at hc
  obtain ⟨inA, -, hc⟩ := hc
  split_ifs at hc with hS
  swap
  · simp at hc
  simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    Finset.mem_filter] at hc
  obtain ⟨k', -, τ, Q, hQ, g, hg, hc⟩ := hc
  have hdeg := internalDegree_add hS hQ
  simp only [markedEntry, List.mem_map] at hc
  obtain ⟨d, hd, rfl⟩ := hc
  by_cases hle : k' * (n + 1) + boundaryCount G S * n + 1 ≤ internalDegree V G τ S Q
  · have hr : ((boundaryFaceDegree V G S τ Q - 1 : ℕ) : ℤ) = (internalDegree V G τ S Q : ℤ) -
        (k' * (n + 1) + boundaryCount G S * n : ℕ) - 1 := by
      rw [boundaryFaceDegree]
      omega
    unfold collapsedEntry at hd
    split_ifs at hd with hJ hσ hn'
    · obtain rfl := List.mem_singleton.1 hd
      refine ⟨by simp, Or.inl ?_⟩
      simp only [GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero] at hdeg ⊢
      show compositeDegree n inA (externalWord V G τ S Q).length -
        ((boundaryFaceDegree V G S τ Q - 1 : ℕ) : ℤ) = (List.map _ S).sum
      omega
    · simp at hd
    · obtain rfl := List.mem_singleton.1 hd
      refine ⟨by simp, Or.inl ?_⟩
      have hJ' : (externalWord V G τ S Q).length = 0 := by
        rw [List.length_eq_zero_iff]; exact not_not.1 hJ
      have h0 : compositeDegree n inA 0 = n := by cases inA <;> simp [compositeDegree]
      rw [hJ', h0] at hdeg
      show (0 : ℤ) = (G.variables ι).listDegree S
      omega
    · simp at hd
  · obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 hg).1
    have hzero : markedFaceForm lam Q g oN inA = 0 := by
      funext y
      rw [markedFaceForm, Pi.smul_apply,
        variedFaceForm_markForms_eq_zero hincl heta hlam hq hS hQ.1 hg hg'
          (by rw [boundaryFaceDegree]; omega) oN y, smul_zero]
      rfl
    unfold collapsedEntry at hd
    split_ifs at hd with hJ hσ hn'
    · obtain rfl := List.mem_singleton.1 hd
      refine ⟨by simp, Or.inr fun pre post => ?_⟩
      simp only [List.singleton_append]
      have h0 := hF.2.1 pre post
        (Sum.inr (inA, ⟨externalWord V G τ S Q, hJ⟩, boundaryFaceDegree V G S τ Q - 1)) 0
        (0 : sideForms n P.N (bif inA then G.aPart else G.aPartᶜ)
          (boundaryFaceDegree V G S τ Q - 1))
      refine (congrArg (fun z => F (pre ++ ⟨_, z⟩ :: post)) (Subtype.ext ?_)).trans
        (h0.trans (zero_smul ℝ _))
      exact hzero.trans (zero_smul ℝ (0 : _)).symm
    · simp at hd
    · obtain rfl := List.mem_singleton.1 hd
      rw [boundaryFaceDegree] at hn'
      omega
    · simp at hd

end QuantisationTheory.BVBFV
