/-
Two drawings of a connected surface in the plane differ by one sign.
-/
import Canon.Lemmas.Topology.PlanarChartSign

/-!
# The signs of two drawings of a surface

A drawing of a surface is an injective continuous map to the plane.  It reads every parametrisation
of the surface with a local sign, and a second drawing of a connected surface reads all of them
with the same signs, or all of them with the opposite ones.

* `Complex.localSign_conj_comp`: complex conjugation changes the local sign.
* `Complex.localSign_eq_or_eq_neg`: two drawings differ by one sign.
-/

open Filter Topology Set
open scoped ComplexConjugate

namespace Complex

/-- The conjugate of an injective continuous map of the plane has the opposite local sign. -/
theorem localSign_conj_comp {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn g U)
    (hi : InjOn g U) {x : ℂ} (hx : x ∈ U) :
    localSign (fun z => conj (g z)) x = -localSign g x := by
  unfold localSign
  by_cases h : IsOrientationPreservingAt g x
  · rw [if_pos h, if_neg (not_isOrientationPreservingAt_conj h)]
  · rw [if_neg h, if_pos ((isOrientationPreservingAt_or_conj hU hc hi hx).resolve_left h), neg_neg]

/-- **Two drawings of a connected surface differ by one sign.**  Let `h` and `h'` be injective
continuous maps of a connected surface to the plane.  Then every parametrisation of the surface is
read by both with the same local sign, or every one is read with opposite local signs. -/
theorem localSign_eq_or_eq_neg {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    (hE : ∀ e : E, ∃ Q : OpenPartialHomeomorph ℂ E, e ∈ Q.target) {h h' : E → ℂ}
    (hc : Continuous h) (hi : Function.Injective h) (hc' : Continuous h')
    (hi' : Function.Injective h') :
    (∀ (g : ℂ → E) (U : Set ℂ), IsOpen U → ContinuousOn g U → InjOn g U → ∀ w ∈ U,
        localSign (fun z => h' (g z)) w = localSign (fun z => h (g z)) w) ∨
      ∀ (g : ℂ → E) (U : Set ℂ), IsOpen U → ContinuousOn g U → InjOn g U → ∀ w ∈ U,
        localSign (fun z => h' (g z)) w = -localSign (fun z => h (g z)) w := by
  rcases isEmpty_or_nonempty E with hE' | ⟨⟨e₀⟩⟩
  · exact Or.inl fun g _ _ _ _ w => (hE'.false (g w)).elim
  -- the drawing is an open embedding
  have hopen : IsOpenMap h := by
    refine IsOpenMap.of_nhds_le fun e => ?_
    obtain ⟨Q, hQ⟩ := hE e
    intro N hN
    have hW : IsOpen (Q.source ∩ Q ⁻¹' interior (h ⁻¹' N)) :=
      Q.continuousOn.isOpen_inter_preimage Q.open_source isOpen_interior
    have hW' := isOpen_image_of_continuousOn_of_injOn hW
      ((hc.comp_continuousOn Q.continuousOn).mono inter_subset_left)
      (fun a ha b hb hab => Q.injOn ha.1 hb.1 (hi hab))
    refine mem_of_superset (hW'.mem_nhds ⟨Q.symm e, ⟨Q.map_target hQ, ?_⟩, ?_⟩) ?_
    · show Q (Q.symm e) ∈ interior (h ⁻¹' N)
      rw [Q.right_inv hQ]
      exact mem_interior_iff_mem_nhds.2 hN
    · show h (Q (Q.symm e)) = h e
      rw [Q.right_inv hQ]
    · rintro _ ⟨z, hz, rfl⟩
      exact interior_subset (s := h ⁻¹' N) hz.2
  have hemb : IsOpenEmbedding h := .of_continuous_injective_isOpenMap hc hi hopen
  -- the change of drawing
  have : Nonempty E := ⟨e₀⟩
  set κ : ℂ → ℂ := fun z => h' (Function.invFun h z) with hκ
  have hκh : ∀ e, κ (h e) = h' e := fun e => congrArg h' (Function.leftInverse_invFun hi e)
  have hκc : ContinuousOn κ (range h) := by
    rintro _ ⟨e, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [← hemb.continuousAt_iff]
    exact hc'.continuousAt.congr (Eventually.of_forall fun e => (hκh e).symm)
  have hκi : InjOn κ (range h) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    rw [hκh, hκh] at hab
    rw [hi' hab]
  have hconst : ∀ z ∈ range h, localSign κ z = localSign κ (h e₀) := fun z hz =>
    localSign_eq_of_isPreconnected hemb.isOpen_range hκc hκi
      (isPreconnected_range hc) subset_rfl hz (mem_range_self e₀)
  have key : ∀ (g : ℂ → E) (U : Set ℂ), IsOpen U → ContinuousOn g U → InjOn g U → ∀ w ∈ U,
      localSign (fun z => h' (g z)) w = localSign κ (h e₀) * localSign (fun z => h (g z)) w := by
    intro g U hU hg hgi w hw
    rw [← hconst _ (mem_range_self (g w))]
    refine Eq.trans ?_ (localSign_comp (g := fun z => h (g z)) hU (hc.comp_continuousOn hg)
      (fun a ha b hb hab => hgi ha hb (hi hab)) hemb.isOpen_range hκc hκi hw (mem_range_self (g w)))
    exact congrArg (fun k => localSign k w) (funext fun z => (hκh (g z)).symm)
  rcases localSign_eq_one_or κ (h e₀) with h1 | h1
  · exact Or.inl fun g U hU hg hgi w hw => by rw [key g U hU hg hgi w hw, h1, one_mul]
  · exact Or.inr fun g U hU hg hgi w hw => by rw [key g U hU hg hgi w hw, h1, neg_one_mul]

end Complex
