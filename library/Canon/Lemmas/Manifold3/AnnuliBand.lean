/-
Finitely many disjoint open annuli form a band about the union of their cores.
-/
import Canon.Manifold3.CutAlong
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Cutting along the cores of disjoint annuli

## Main results

* `AnnuliBand.isCutAlong_iUnion`: taking disjoint open annuli out of a Hausdorff space is cutting
  it along the union of their cores.
-/

open Set Function Topology

namespace AnnuliBand

/-- Disjoint open annuli `A i` with cores `c i` show that the complement of the parts
`A i (S¹ × (-1, 1))` is the space cut along the union of the cores. -/
theorem isCutAlong_iUnion {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*} [Finite ι]
    {c : ι → Set X} (A : ι → Circle × ℝ → X) (hA : ∀ i, IsOpenEmbedding (A i))
    (hcore : ∀ i, A i '' (univ ×ˢ {0}) = c i)
    (hdisj : Pairwise (Disjoint on fun i => range (A i))) :
    Manifold3.IsCutAlong (⋃ i, c i) (⋃ i, A i '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ := by
  let F : (Σ _ : ι, Circle × ℝ) → X := fun p => A p.1 p.2
  have hF : IsOpenEmbedding F := by
    refine .of_continuous_injective_isOpenMap (continuous_sigma fun i => (hA i).continuous) ?_
      (isOpenMap_sigma.2 fun i => (hA i).isOpenMap)
    rintro ⟨i, p⟩ ⟨j, q⟩ h
    obtain rfl : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (hdisj hij) ⟨p, rfl⟩ ⟨q, h.symm⟩
    exact congrArg _ ((hA i).injective h)
  let G : (Σ _ : ι, Circle) → ↥(⋃ i, c i) := fun p =>
    ⟨A p.1 (p.2, 0), mem_iUnion.2 ⟨p.1, hcore p.1 ▸ mem_image_of_mem _ ⟨trivial, rfl⟩⟩⟩
  have hGc : Continuous G := Continuous.subtype_mk (continuous_sigma fun i =>
    (hA i).continuous.comp (continuous_id.prodMk continuous_const)) _
  have hGi : Injective G := by
    rintro ⟨i, z⟩ ⟨j, w⟩ h
    have h' : F ⟨i, z, 0⟩ = F ⟨j, w, 0⟩ := congrArg Subtype.val h
    obtain ⟨rfl, h''⟩ := Sigma.mk.inj (hF.injective h')
    simpa using h''
  have hGs : Surjective G := by
    rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [← hcore i] at hi
    obtain ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩ := hi
    exact ⟨⟨i, z⟩, rfl⟩
  let e : (Σ _ : ι, Circle) ≃ₜ ↥(⋃ i, c i) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G ⟨hGi, hGs⟩) hGc
  let b : ↥(⋃ i, c i) × ℝ ≃ₜ Σ _ : ι, Circle × ℝ :=
    (e.symm.prodCongr (Homeomorph.refl ℝ)).trans Homeomorph.sigmaProdDistrib
  have hb : ∀ i z t, b (e ⟨i, z⟩, t) = ⟨i, z, t⟩ := fun i z t => by
    simp [b, Homeomorph.sigmaProdDistrib]
  have himage : ∀ J : Set ℝ, (F ∘ b) '' {p | p.2 ∈ J} = ⋃ i, A i '' (univ ×ˢ J) := by
    intro J
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, ht, rfl⟩
      obtain ⟨⟨i, z⟩, rfl⟩ := e.surjective y
      exact mem_iUnion.2 ⟨i, (z, t), ⟨trivial, ht⟩, by simp [F, hb]⟩
    · intro hx
      obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hx
      exact ⟨(e ⟨i, z⟩, t), ht, by simp [F, hb]⟩
  refine ⟨F ∘ b, hF.comp b.isOpenEmbedding, fun x => ?_, ?_, by rw [himage]⟩
  · obtain ⟨⟨i, z⟩, rfl⟩ := e.surjective x
    simp only [comp_apply, hb]
    rfl
  · rw [himage]
    exact isClosed_iUnion_of_finite fun i =>
      ((isCompact_univ.prod isCompact_Icc).image (hA i).continuous).isClosed

end AnnuliBand
