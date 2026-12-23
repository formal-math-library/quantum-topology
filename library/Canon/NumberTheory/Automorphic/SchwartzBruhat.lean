import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Maps.OpenQuotient

open scoped SchwartzMap

noncomputable section

namespace ComplementaryLemmas

/-- The **Schwartz–Bruhat space** `S(G)` of the additive group `G` of a finite-dimensional algebra
over a local field, archimedean or not. It is spanned by the functions that are `φ(π(x - a))` on a
coset `a + H` and `0` elsewhere, where `H` is an open subgroup of `G`, `π` an open continuous
homomorphism of `H` onto some `ℝⁿ` with compact kernel and `φ` a Schwartz function on `ℝⁿ`.
For a real vector space this is the space of Schwartz functions, for a totally disconnected `G` the
space of locally constant functions with compact support. Bruhat defines `S(G)` for every locally
compact abelian group; on groups with quotients such as `ℤ` or a circle the present space is
smaller than his.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 1). -/
def schwartzBruhat (G : Type*) [AddCommGroup G] [TopologicalSpace G] : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ {f | ∃ (a : G) (H : AddSubgroup G) (n : ℕ) (π : H →+ EuclideanSpace ℝ (Fin n))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)), IsOpen (H : Set G) ∧ IsOpenQuotientMap π ∧
      IsCompact (π.ker : Set H) ∧ (∀ x : H, f (a + x) = φ (π x)) ∧ ∀ x, x - a ∉ H → f x = 0}

/-- An isomorphism `e : G ≃ G'` of topological groups carries `S(G')` to `S(G)`. -/
theorem comp_mem_schwartzBruhat {G G' : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup G'] [TopologicalSpace G'] (e : G ≃ₜ+ G') {f : G' → ℂ}
    (hf : f ∈ schwartzBruhat G') : f ∘ e ∈ schwartzBruhat G := by
  suffices h : schwartzBruhat G' ≤ (schwartzBruhat G).comap (LinearMap.funLeft ℂ ℂ e) from h hf
  refine Submodule.span_le.2 ?_
  rintro f ⟨a, H, n, π, φ, hH, hπ, hc, hf, h0⟩
  let r : H.comap (e : G →+ G') ≃ₜ H := e.toHomeomorph.subtype fun _ => Iff.rfl
  let ρ : H.comap (e : G →+ G') →+ H :=
    { toFun := r, map_zero' := Subtype.ext (map_zero e),
      map_add' := fun x y => Subtype.ext (map_add e _ _) }
  refine Submodule.subset_span ⟨e.symm a, H.comap (e : G →+ G'), n, π.comp ρ, φ,
    hH.preimage e.continuous, hπ.comp r.isOpenQuotientMap, r.isCompact_preimage.2 hc, fun x => ?_,
    fun x hx => h0 _ fun h => hx ?_⟩
  · refine (congrArg f ?_).trans (hf (ρ x))
    rw [map_add, ContinuousAddEquiv.apply_symm_apply]
    rfl
  · rw [AddSubgroup.mem_comap]
    convert h using 1
    exact (map_sub e _ _).trans (congrArg _ (e.apply_symm_apply a))

end ComplementaryLemmas
