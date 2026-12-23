/-
A deformation of stable curves from a cut surface.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Topology
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.NearlyWithin
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Glued

/-!
# Deformations from cut surfaces

To give a deformation of `D` onto `C` it suffices to cut `C` open along circles round branches: a
compact piece `X` of the normalisation of `C` is mapped onto `D` by `H` and collapsed onto `C` by
`P`, and the deformation sends `H x` to `P x`.

## Main results

* `StableMappingClass.Moduli.toGlued_eq_node_iff`: the branches of a node.
* `StableMappingClass.Moduli.isDeformationWithin_of_cut`: the criterion.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {C D : StableNodalCurve g n}

/-- A point identified with a branch of a node is a branch of that node. -/
theorem toGlued_eq_node_iff {x : C.carrier} {k : Fin C.nodes} :
    C.toGlued x = C.toGlued (C.node k).1 ↔ x = (C.node k).1 ∨ x = (C.node k).2 := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases toGlued_eq_iff.1 h with h | h
    · exact Or.inl h
    · have he : s(x, (C.node k).1) = s((C.node k).1, (C.node k).2) :=
        eq_of_mem_nodePairs h ⟨k, rfl⟩ (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
      exact Sym2.mem_iff.1 (he ▸ Sym2.mem_mk_left x _)
  · rintro (rfl | rfl)
    exacts [rfl, (Quot.sound ⟨k, rfl⟩).symm]

/-- A compact piece `X` of the normalisation of `C`, mapped onto `D` by `H` and collapsed onto `C`
by `P`, gives a deformation: points with one image in `D` collapse to one point, a smooth point
has one source, and what collapses to a node is a node or a circle of smooth points of `D`. -/
theorem isDeformationWithin_of_cut {K : Set C.carrier} {ε : ℝ} {X : Set C.carrier}
    (hX : IsCompact X) {H : C.carrier → D.carrier} (hH : ContinuousOn H X)
    (honto : ∀ y, ∃ x ∈ X, H x = y) {P : C.carrier → C.carrier} (hP : ContinuousOn P X)
    (hPonto : ∀ z, ∃ x ∈ X, C.toGlued (P x) = C.toGlued z)
    (hcompat : ∀ x ∈ X, ∀ y ∈ X, H x = H y → C.toGlued (P x) = C.toGlued (P y))
    (hnode : ∀ j, ∃ k, ∀ x ∈ X, H x = (D.node j).1 ∨ H x = (D.node j).2 →
      P x = (C.node k).1 ∨ P x = (C.node k).2)
    (hinj : ∀ x ∈ X, ∀ y ∈ X, P x = P y → P x ∉ C.branchSet → H x = H y)
    (hmark : ∀ i, ∃ x ∈ X, H x = D.mark i ∧ P x = C.mark i)
    (hfibre : ∀ k, (∃ j, ∀ x ∈ X, P x = (C.node k).1 ∨ P x = (C.node k).2 →
        H x = (D.node j).1 ∨ H x = (D.node j).2) ∨
      ∃ c : C(Circle, D.carrier), Injective c ∧ Disjoint (range c) D.branchSet ∧
        H '' {x ∈ X | P x = (C.node k).1 ∨ P x = (C.node k).2} = range c)
    {U : Set C.carrier} (hU : IsOpen U) (hKU : K ⊆ U) (hUX : U ⊆ X) (hPU : EqOn P id U)
    (hHU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 H U) (hdil : HasDilatationLE H K ε) :
    C.IsDeformationWithin K ε D := by
  have := isCompact_iff_compactSpace.1 hX
  let p : X → D.carrier := fun x => H x
  have hp : Surjective p := fun y => by
    obtain ⟨x, hx, rfl⟩ := honto y
    exact ⟨⟨x, hx⟩, rfl⟩
  have hpc : Continuous p := hH.domRestrict
  let q : X → C.Glued := fun x => C.toGlued (P x)
  have hqc : Continuous q := continuous_quot_mk.comp hP.domRestrict
  let f₀ : D.carrier → C.Glued := fun y => q (surjInv hp y)
  have hf₀ : ∀ x : X, f₀ (H x) = C.toGlued (P x) := fun x =>
    hcompat _ (surjInv hp (H x)).2 _ x.2 (surjInv_eq hp (H x))
  have hf₀c : Continuous f₀ := by
    rw [(IsQuotientMap.of_surjective_continuous hp hpc).continuous_iff]
    exact hqc.congr fun x => (hf₀ x).symm
  have hdesc : ∀ a b, (∃ j, D.node j = (a, b)) → f₀ a = f₀ b := by
    rintro a b ⟨j, hj⟩
    obtain ⟨k, hk⟩ := hnode j
    obtain ⟨x, hx, rfl⟩ := honto a
    obtain ⟨y, hy, rfl⟩ := honto b
    rw [hf₀ ⟨x, hx⟩, hf₀ ⟨y, hy⟩, toGlued_eq_node_iff.2 (hk x hx (Or.inl (by simp [hj]))),
      toGlued_eq_node_iff.2 (hk y hy (Or.inr (by simp [hj])))]
  let f : C(D.Glued, C.Glued) := ⟨Quot.lift f₀ hdesc, continuous_quot_lift hdesc hf₀c⟩
  have hf : ∀ x ∈ X, f (D.toGlued (H x)) = C.toGlued (P x) := fun x hx => hf₀ ⟨x, hx⟩
  have hrep : ∀ q : D.Glued, ∃ x ∈ X, D.toGlued (H x) = q := fun q => by
    induction q using Quot.ind with
    | mk y =>
      obtain ⟨x, hx, rfl⟩ := honto y
      exact ⟨x, hx, rfl⟩
  refine ⟨f, fun z => ?_, fun i => ?_, ?_, ?_, ?_, U, H, hU, hKU, hHU, fun x hx => ?_, hdil⟩
  · induction z using Quot.ind with
    | mk z =>
      obtain ⟨x, hx, e⟩ := hPonto z
      exact ⟨D.toGlued (H x), (hf x hx).trans e⟩
  · obtain ⟨x, hx, e₁, e₂⟩ := hmark i
    rw [← e₁, hf x hx, e₂]
  · rintro _ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := hnode j
    obtain ⟨x, hx, e⟩ := honto (D.node j).1
    change f (D.toGlued (D.node j).1) ∈ C.nodeSet
    rw [← e, hf x hx]
    exact ⟨k, (toGlued_eq_node_iff.2 (hk x hx (Or.inl e))).symm⟩
  · intro a ha b _ hab
    obtain ⟨x, hx, rfl⟩ := hrep a
    obtain ⟨y, hy, rfl⟩ := hrep b
    rw [mem_preimage, hf x hx, mem_compl_iff, toGlued_mem_nodeSet_iff] at ha
    rw [hf x hx, hf y hy] at hab
    exact congrArg _ (hinj x hx y hy (eq_of_toGlued_eq ha hab) ha)
  · rintro _ ⟨k, rfl⟩
    have hpre : f ⁻¹' {C.toGlued (C.node k).1} =
        D.toGlued '' (H '' {x ∈ X | P x = (C.node k).1 ∨ P x = (C.node k).2}) := by
      ext z
      constructor
      · intro hz
        obtain ⟨x, hx, rfl⟩ := hrep z
        rw [mem_preimage, mem_singleton_iff, hf x hx, toGlued_eq_node_iff] at hz
        exact ⟨H x, ⟨x, ⟨hx, hz⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, ⟨hx, hPx⟩, rfl⟩, rfl⟩
        rw [mem_preimage, mem_singleton_iff, hf x hx, toGlued_eq_node_iff]
        exact hPx
    rcases hfibre k with ⟨j, hj⟩ | ⟨c, hc, hcd, hcr⟩
    · refine Or.inl ⟨D.toGlued (D.node j).1, ⟨j, rfl⟩, ?_⟩
      rw [hpre]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨x, ⟨hx, hPx⟩, rfl⟩, rfl⟩
        exact toGlued_eq_node_iff.2 (hj x hx hPx)
      · rintro _ rfl
        obtain ⟨x, hx, e⟩ := hPonto (C.node k).1
        have hPx := toGlued_eq_node_iff.1 e
        exact ⟨H x, ⟨x, ⟨hx, hPx⟩, rfl⟩, toGlued_eq_node_iff.2 (hj x hx hPx)⟩
    · refine Or.inr ⟨⟨D.toGlued ∘ c, continuous_quot_mk.comp c.continuous⟩, fun a b hab => ?_,
        ?_, ?_⟩
      · exact hc (eq_of_toGlued_eq (disjoint_left.1 hcd (mem_range_self a)) hab)
      · rw [disjoint_left]
        rintro _ ⟨a, rfl⟩ h
        exact disjoint_left.1 hcd (mem_range_self a) (toGlued_mem_nodeSet_iff.1 h)
      · rw [hpre, hcr]
        exact (range_comp _ _).symm
  · rw [hf x (hUX hx), hPU hx]
    rfl

end StableMappingClass.Moduli
