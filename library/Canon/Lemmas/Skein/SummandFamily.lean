/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.StatedSummand
import Canon.Lemmas.Skein.TangleGluingUnique
import Canon.Skein.Splitting
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The stated skein module of a surface that falls into pieces

Let the stated tangles of a surface `S` be cut into pieces: to every stated tangle `T` of `S` and
every index `f` there belongs a stated tangle `p f T` of a surface `S₀`, its part over the `f`-th
piece, in such a way that isotopic tangles have isotopic parts and every picture of a defining
relation of the stated skein module lies over one piece, the parts over the other pieces being
the same for all the tangles of the picture.  Then the tensor product of the classes of the
parts is a linear map on the stated skein module of `S`.

This applies to a surface that is the disjoint union of summands `j f : S₀ → S`
(`Skein.IsSummand`), copies of one surface `S₀`: the parts are the parts over the summands
(`Skein.StatedTangle.boundaryPart`), and the family of the parts of a stated tangle is its only
lift along the maps `j f`.

## Main statements

* `Skein.StatedSkein.exists_linearMap_tprod_of_parts`: the linear map
  `[T] ↦ ⨂ₜ f, [p f T]`.
* `Skein.StatedSkein.exists_linearMap_tprod_boundaryPart`: the linear map
  `[T] ↦ ⨂ₜ f, [part of T over the summand f]` of a disjoint union of summands.
* `Skein.IsTriangularDecomposition.lifts_eq_singleton_boundaryPart`: the lifts of a stated
  tangle to the summands.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function

universe u

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {S₀ : Type*} [TopologicalSpace S₀] [ChartedSpace H S₀] [IsManifold I ∞ S₀]
  {F : Type*}

/-- A family that differs from another one in at most one place is an update of it. -/
theorem eq_update_of_forall_ne {α : Type*} [DecidableEq F] {m m' : F → α} {f₀ : F}
    (h : ∀ f, f ≠ f₀ → m' f = m f) : m' = update m f₀ (m' f₀) := by
  funext f
  by_cases hf : f = f₀
  · subst hf
    rw [update_self]
  · rw [update_of_ne hf, h f hf]

namespace StatedSkein

variable (o : Manifold.Orientation I S) (o₀ : Manifold.Orientation I S₀) (R : Type*) [CommRing R]
  (r : Rˣ)

/-- **The tensor product of the classes of the parts.**  Let `p f T` be stated tangles of `S₀`,
one for every index `f` and every stated tangle `T` of `S`, such that isotopic tangles have
isotopic parts, and such that for every skein triple, every union with a trivial loop, every
union with a trivial arc at the boundary and every exchange of states of `S` there is an index
`f₀` for which the parts `p f₀` form a picture of the same kind in `S₀`, while for every other
index the parts of the tangles of the picture coincide.  Then there is a linear map from the
stated skein module of `S` to the tensor power, indexed by `f`, of the stated skein module of
`S₀` which sends the class of every stated tangle to the tensor product of the classes of its
parts. -/
theorem exists_linearMap_tprod_of_parts
    (p : F → StatedSurfaceTangle I S → StatedSurfaceTangle I S₀)
    (hiso : ∀ f (T T' : StatedSurfaceTangle I S), T.IsotopicB T' → (p f T).IsotopicB (p f T'))
    (hskein : ∀ Tp TA TB : StatedSurfaceTangle I S, StatedTangle.IsSkeinTriple o Tp TA TB →
      ∃ f₀, StatedTangle.IsSkeinTriple o₀ (p f₀ Tp) (p f₀ TA) (p f₀ TB) ∧
        ∀ f, f ≠ f₀ → p f TA = p f Tp ∧ p f TB = p f Tp)
    (hloop : ∀ T T' : StatedSurfaceTangle I S, StatedTangle.IsTrivialLoopUnion o T T' →
      ∃ f₀, StatedTangle.IsTrivialLoopUnion o₀ (p f₀ T) (p f₀ T') ∧
        ∀ f, f ≠ f₀ → p f T' = p f T)
    (harc : ∀ (μ ν : ℤˣ) (T T' : StatedSurfaceTangle I S),
      StatedTangle.IsTrivialArcUnion o μ ν T T' →
      ∃ f₀, StatedTangle.IsTrivialArcUnion o₀ μ ν (p f₀ T) (p f₀ T') ∧
        ∀ f, f ≠ f₀ → p f T' = p f T)
    (hexch : ∀ (μ ν : ℤˣ) (T₁ T₂ T₃ : StatedSurfaceTangle I S),
      StatedTangle.IsStateExchange o μ ν T₁ T₂ T₃ →
      ∃ f₀, StatedTangle.IsStateExchange o₀ μ ν (p f₀ T₁) (p f₀ T₂) (p f₀ T₃) ∧
        ∀ f, f ≠ f₀ → p f T₂ = p f T₁ ∧ p f T₃ = p f T₁) :
    ∃ ρ : StatedSkein o R r →ₗ[R] ⨂[R] _ : F, StatedSkein o₀ R r,
      ∀ T : StatedSurfaceTangle I S,
        ρ (mk o R r T) = PiTensorProduct.tprod R fun f => mk o₀ R r (p f T) := by
  classical
  let m : StatedSurfaceTangle I S → F → StatedSkein o₀ R r := fun T f => mk o₀ R r (p f T)
  have hm : ∀ (T T' : StatedSurfaceTangle I S) (f₀ : F), (∀ f, f ≠ f₀ → p f T' = p f T) →
      m T' = update (m T) f₀ (mk o₀ R r (p f₀ T')) := fun T T' f₀ h =>
    eq_update_of_forall_ne fun f hf => congrArg (mk o₀ R r) (h f hf)
  have hself : ∀ (T : StatedSurfaceTangle I S) (f₀ : F),
      m T = update (m T) f₀ (mk o₀ R r (p f₀ T)) := fun T f₀ => (update_eq_self f₀ (m T)).symm
  refine exists_lift o R r (fun T => PiTensorProduct.tprod R (m T)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro T T' hT
    exact congrArg _ (funext fun f => mk_eq_of_isotopic (hiso f T T' hT))
  · intro Tp TA TB hT
    obtain ⟨f₀, h₀, hne⟩ := hskein Tp TA TB hT
    change PiTensorProduct.tprod R (m Tp) = _ • PiTensorProduct.tprod R (m TA) +
      _ • PiTensorProduct.tprod R (m TB)
    rw [hm Tp TA f₀ fun f hf => (hne f hf).1, hm Tp TB f₀ fun f hf => (hne f hf).2,
      ← MultilinearMap.map_update_smul, ← MultilinearMap.map_update_smul,
      ← MultilinearMap.map_update_add, ← mk_skein h₀]
    exact congrArg _ (hself Tp f₀)
  · intro T T' hT
    obtain ⟨f₀, h₀, hne⟩ := hloop T T' hT
    change PiTensorProduct.tprod R (m T') = -(_ • PiTensorProduct.tprod R (m T))
    rw [hm T T' f₀ hne, mk_loop h₀, ← neg_smul, MultilinearMap.map_update_smul, neg_smul,
      ← hself T f₀]
  · intro T T' hT
    obtain ⟨f₀, h₀, hne⟩ := harc 1 (-1) T T' hT
    change PiTensorProduct.tprod R (m T') = _ • PiTensorProduct.tprod R (m T)
    rw [hm T T' f₀ hne, mk_trivialArc h₀, MultilinearMap.map_update_smul, ← hself T f₀]
  · intro T T' hT
    have key : ∃ f₀, mk o₀ R r (p f₀ T') = 0 ∧ ∀ f, f ≠ f₀ → p f T' = p f T := by
      rcases hT with hT | hT
      · obtain ⟨f₀, h₀, hne⟩ := harc 1 1 T T' hT
        exact ⟨f₀, mk_trivialArc_eq_zero (Or.inl h₀), hne⟩
      · obtain ⟨f₀, h₀, hne⟩ := harc (-1) (-1) T T' hT
        exact ⟨f₀, mk_trivialArc_eq_zero (Or.inr h₀), hne⟩
    obtain ⟨f₀, h₀, hne⟩ := key
    change PiTensorProduct.tprod R (m T') = 0
    rw [hm T T' f₀ hne, h₀]
    exact MultilinearMap.map_update_zero _ _ _
  · intro T₁ T₂ T₃ hT
    obtain ⟨f₀, h₀, hne⟩ := hexch (-1) 1 T₁ T₂ T₃ hT
    change PiTensorProduct.tprod R (m T₁) = _ • PiTensorProduct.tprod R (m T₂) +
      _ • PiTensorProduct.tprod R (m T₃)
    rw [hm T₁ T₂ f₀ fun f hf => (hne f hf).1, hm T₁ T₃ f₀ fun f hf => (hne f hf).2,
      ← MultilinearMap.map_update_smul, ← MultilinearMap.map_update_smul,
      ← MultilinearMap.map_update_add, ← mk_stateExchange h₀]
    exact congrArg _ (hself T₁ f₀)

/-- **The stated skein module of a disjoint union of copies of a surface.**  Let the surface `S`
be the disjoint union of the summands `j f : S₀ → S`.  Then there is a linear map from the
stated skein module of `S` to the tensor power, indexed by `f`, of the stated skein module of
`S₀` which sends the class of every stated tangle to the tensor product of the classes of its
parts over the summands. -/
theorem exists_linearMap_tprod_boundaryPart {j : F → S₀ → S} {ret : F → S → S₀}
    (h : ∀ f, IsSummand o₀ o (j f) (ret f)) (hcover : ∀ x, ∃ f, x ∈ range (j f))
    (hdisj : ∀ f g, f ≠ g → Disjoint (range (j f)) (range (j g))) :
    ∃ ρ : StatedSkein o R r →ₗ[R] ⨂[R] _ : F, StatedSkein o₀ R r,
      ∀ T : StatedSurfaceTangle I S,
        ρ (mk o R r T) =
          PiTensorProduct.tprod R fun f => mk o₀ R r (T.boundaryPart (h f)) := by
  have hne : ∀ {f f₀ : F} {x : S}, x ∈ range (j f₀) → f ≠ f₀ → x ∉ range (j f) :=
    fun hx hf hx' => disjoint_left.1 (hdisj _ _ hf) hx' hx
  have hne' : ∀ {f f₀ : F} {q : S × ℝ}, q ∈ range (Prod.map (j f₀) (id : ℝ → ℝ)) → f ≠ f₀ →
      q ∉ range (Prod.map (j f) (id : ℝ → ℝ)) := by
    rintro f f₀ _ ⟨p, rfl⟩ hf ⟨p', hp'⟩
    exact hne ⟨p.1, rfl⟩ hf ⟨p'.1, congrArg Prod.fst hp'⟩
  have hcov : ∀ q : S × ℝ, ∃ f, q ∈ range (Prod.map (j f) (id : ℝ → ℝ)) := fun q => by
    obtain ⟨f, x, hx⟩ := hcover q.1
    exact ⟨f, (x, q.2), Prod.ext hx rfl⟩
  refine exists_linearMap_tprod_of_parts o o₀ R r (fun f T => T.boundaryPart (h f))
    (fun f T T' hT => hT.boundaryPart (h f)) ?_ ?_ ?_ ?_
  · rintro Tp TA TB ⟨φ, hφ, hdata⟩
    obtain ⟨f₀, h0⟩ := hcov (φ 0)
    refine ⟨f₀, ((h f₀).isSkeinTriple_part hφ h0 hdata).copy _, fun f hf => ?_⟩
    have hd := ((h f).disjoint_range_of_notMem hφ.1.continuous (hne' h0 hf)).mono_left
      (image_subset_range φ standardBall)
    exact ⟨((h f).boundaryPart_eq_of_diff_eq hd hdata.2.2.2.2.1 hdata.2.2.2.2.2.2.1).symm,
      ((h f).boundaryPart_eq_of_diff_eq hd hdata.2.2.2.2.2.1 hdata.2.2.2.2.2.2.2).symm⟩
  · rintro T T' ⟨φ, hφ, hdata⟩
    obtain ⟨f₀, h0⟩ := hcov (φ 0)
    refine ⟨f₀, ((h f₀).isTrivialLoopUnion_part hφ h0 hdata).copy _, fun f hf => ?_⟩
    have hd := ((h f).disjoint_range_of_notMem hφ.1.continuous (hne' h0 hf)).mono_left
      (image_subset_range φ standardAnnulus)
    have hdiff : T'.1.1 \ φ '' standardAnnulus = T.1.1 \ φ '' standardAnnulus := by
      rw [hdata.2.1, union_sdiff_right]
    exact (h f).boundaryPart_eq_of_diff_eq hd hdiff hdata.2.2
  · rintro μ ν T T' ⟨ψ, g, hψ, hg, hd, hno, hT', he⟩
    obtain ⟨f₀, h0⟩ := hcover (ψ 0)
    exact ⟨f₀, (h f₀).isTrivialArcUnion_boundaryPart hψ h0 hg ⟨hd, hno, hT', he⟩, fun f hf =>
      (h f).boundaryPart_eq_of_trivialArc hψ.1.continuous (hne h0 hf) hT' he⟩
  · rintro μ ν T₁ T₂ T₃ ⟨ψ, g, hψ, hg, h1, h3, h13, h21, hno, he1, he2⟩
    obtain ⟨f₀, h0⟩ := hcover (ψ 0)
    exact ⟨f₀, (h f₀).isStateExchange_boundaryPart hψ h0 hg ⟨h1, h3, h13, h21, hno, he1, he2⟩,
      fun f hf => (h f).boundaryPart_eq_of_stateExchange hψ.1.continuous (hne h0 hf) h13 h21
        he1 he2⟩

end StatedSkein

omit [FiniteDimensional ℝ E] in
/-- **The lifts of a stated tangle to the summands of a disjoint union.**  For summands
`j f : S₀ → S` with pairwise disjoint ranges, a stated tangle of `S` has exactly one lift along
the maps `j f`: the family of its parts over the summands. -/
theorem IsTriangularDecomposition.lifts_eq_singleton_boundaryPart {S S₀ : Type u}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [TopologicalSpace S₀]
    [ChartedSpace H S₀] [IsManifold I ∞ S₀] {o : Manifold.Orientation I S}
    {o₀ : Manifold.Orientation I S₀} {j : F → S₀ → S} {ret : F → S → S₀}
    (h : ∀ f, IsSummand o₀ o (j f) (ret f))
    (hdisj : ∀ f g, f ≠ g → Disjoint (range (j f)) (range (j g)))
    (T : StatedSurfaceTangle I S) :
    IsTriangularDecomposition.lifts j T = {fun f => T.boundaryPart (h f)} := by
  ext T₀
  simp only [IsTriangularDecomposition.lifts, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hB, hE, -⟩
    funext f
    refine Subtype.ext (Prod.ext (hB f) (funext fun l => ?_))
    ext p
    rw [StatedTangle.boundaryPart_snd]
    by_cases hp : j f p.1 ∈ I.boundary S
    · exact hE f l p hp
    · exact ⟨fun h' => absurd ((h f).boundary _ ((T₀ f).fst_mem_of_mem_ends h')) hp,
        fun h' => absurd (T.fst_mem_of_mem_ends h') hp⟩
  · rintro rfl
    refine ⟨fun f => rfl, fun f l p _ => Iff.rfl, fun f g l p q hpq hh => ?_⟩
    have hfg : f = g := by
      by_contra hne
      exact disjoint_left.1 (hdisj f g hne) ⟨p.1, rfl⟩ ⟨q.1, hpq.symm⟩
    subst hfg
    rw [Prod.ext ((h f).injective hpq) hh]

end Skein
