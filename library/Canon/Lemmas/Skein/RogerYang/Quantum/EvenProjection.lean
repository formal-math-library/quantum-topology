/-
The projection of the skein module to the even links.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Parity

/-!
# The projection to the even links

The four relations relate links of one parity of the numbers of ends at the punctures, so keeping
the links with an even number of ends at every puncture and dropping the others is an endomorphism
of the skein module.

## Main results

* `Skein.RogerYang.Quantum.exists_evenProjection`: the projection.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}

open scoped _root_.Classical in
/-- **The projection to the even links.** -/
theorem exists_evenProjection (hV : V.Finite) (o : Manifold.Orientation (𝓡 2) Sbar)
    (R : Type*) [CommRing R] (s : Rˣ) (u : V → Rˣ) :
    ∃ P : SkeinModule o R s u →ₗ[R] SkeinModule o R s u,
      ∀ L : Link V, P (SkeinModule.mk o R s u L) =
        if parity L = 0 then SkeinModule.mk o R s u L else 0 := by
  let N : Submodule R (LinkClass V →₀ R) := Submodule.span R (relators o R s u)
  let f : LinkClass V → LinkClass V →₀ R :=
    Quot.lift (fun L => if parity L = 0 then Finsupp.single (LinkClass.mk L) 1 else 0)
      fun L L' h => by
        have e : LinkClass.mk L = LinkClass.mk L' := Quot.sound h
        simp only [parity_eq_of_mk_eq hV e, e]
  have hf : ∀ L : Link V, Finsupp.linearCombination R f (Finsupp.single (LinkClass.mk L) 1) =
      if parity L = 0 then Finsupp.single (LinkClass.mk L) 1 else 0 := fun L => by
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  have hker : N ≤ N.comap (Finsupp.linearCombination R f) := Submodule.span_le.2 fun y hy => by
    suffices e : Finsupp.linearCombination R f y = 0 ∨ Finsupp.linearCombination R f y = y by
      rw [SetLike.mem_coe, Submodule.mem_comap]
      rcases e with e | e <;> rw [e]
      exacts [N.zero_mem, Submodule.subset_span hy]
    rcases hy with ((⟨Lp, LA, LB, h, rfl⟩ | ⟨v, Lp, Ll, Lr, h, rfl⟩) | ⟨L, L', h, rfl⟩) |
      ⟨v, L, L', h, rfl⟩ <;>
      simp only [map_sub, map_add, map_smul, hf]
    · obtain ⟨⟨-, hA⟩, -, hB⟩ := parity_eq_of_isCrossingTriple h
      by_cases hp : parity Lp = 0 <;> simp [hp, hA, hB]
    · obtain ⟨⟨-, hl⟩, -, hr⟩ := resolution_counts_of_isPunctureTriple h
      by_cases hp : parity Lp = 0 <;> simp [hp, hl, hr]
    · obtain ⟨-, he⟩ := parity_eq_of_isTrivialLoopUnion h
      by_cases hp : parity L = 0 <;> simp [hp, he]
    · obtain ⟨-, he⟩ := parity_eq_of_isPunctureLoopUnion h
      by_cases hp : parity L = 0 <;> simp [hp, he]
  refine ⟨N.mapQ N _ hker, fun L => ?_⟩
  change N.mkQ (Finsupp.linearCombination R f (Finsupp.single (LinkClass.mk L) 1)) = _
  rw [hf]
  split_ifs <;> rfl

end Skein.RogerYang.Quantum
