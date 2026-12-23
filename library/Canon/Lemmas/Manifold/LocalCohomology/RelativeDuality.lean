/-
Duality for relative de Rham cohomology.
-/
import Canon.Lemmas.Manifold.LocalCohomology.BoundaryPullback
import Canon.Lemmas.Manifold.LocalCohomology.PoincareLefschetz

/-!
# Relative de Rham cohomology of a compact manifold with boundary

Let `j` embed a manifold `N` without boundary as the boundary of a compact manifold `M` and let
`s` be open and closed in `N`.  The relative de Rham cohomology `Manifold.relativeDeRhamCohomology`
of `M` for `s` is finite-dimensional and, if `M` is oriented, dual to the one for the complement
of `s` by integration of the wedge product.

## Main results

* `Manifold.finiteDimensional_relativeDeRhamCohomology`
* `Manifold.mem_relativeExactForms_of_integral_wedgeForms_eq_zero`: duality, injectivity.
* `Manifold.exists_integral_wedgeForms_eq`: duality, surjectivity.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

open LocalCohomology

variable {k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  {j : N → M} (hj : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j)
  (hinj : ∀ y, Function.Injective (mfderiv (𝓡 k) (𝓡∂ (k + 1)) j y))
  (hrange : range j = (𝓡∂ (k + 1)).boundary M) (hemb : Topology.IsEmbedding j)
  (s : Set N) (hs : IsClopen s)

include hrange hemb hs

omit [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [T2Space M] [CompactSpace M] in
/-- The images of the two parts of a clopen partition are closed, disjoint and make up the
boundary. -/
theorem isClosed_image_and_boundary_eq :
    IsClosed (j '' s) ∧ IsClosed (j '' sᶜ) ∧ Disjoint (j '' s) (j '' sᶜ) ∧
      (𝓡∂ (k + 1)).boundary M = j '' s ∪ j '' sᶜ := by
  have hc : IsClosed (range j) := hrange ▸ ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  have hce : Topology.IsClosedEmbedding j := ⟨hemb, hc⟩
  exact ⟨hce.isClosedMap _ hs.isClosed, hce.isClosedMap _ hs.compl.isClosed,
    disjoint_image_of_injective hemb.injective disjoint_compl_right,
    by rw [← image_union, union_compl_self, image_univ, hrange]⟩

include hj hinj

omit [T2Space M] [CompactSpace M] hemb hs in
/-- The closed relative forms are closed forms tangentially zero on the image. -/
theorem mem_cocyclesOn_of_mem_ker {q : ℕ}
    (η : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j s q)) :
    η.1.1 ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero (j '' s)) univ q :=
  ⟨(mem_relativeForms_iff hj hrange.subset hinj s).1 η.1.2, fun x _ =>
    congrFun (LinearMap.mem_ker.1 η.2) x⟩

/-- **Relative de Rham cohomology of a compact manifold with boundary is finite-dimensional.** -/
theorem finiteDimensional_relativeDeRhamCohomology (q : ℕ) :
    FiniteDimensional ℝ
      (relativeDeRhamCohomology (𝓡∂ (k + 1)) M (𝓡 k) hj.toContMDiffMap ⟨s, hs.isOpen⟩ q) := by
  obtain ⟨hR₁, hR₂, hd, hb⟩ := isClosed_image_and_boundary_eq hrange hemb s hs
  set Z := cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero (j '' s)) univ q
  set B := coboundariesOn (I := 𝓡∂ (k + 1)) (tangentialZero (j '' s)) univ q
  have : FiniteDimensional ℝ (Z ⧸ B.comap Z.subtype) :=
    finiteDimensional_relative hR₁ (hb ▸ subset_union_left)
      (eventually_mem_of_boundary_eq_union hR₂ hd hb) q
  set K := LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j s q)
  set B' := (relativeExactForms (𝓡∂ (k + 1)) M (𝓡 k) j s q).comap
    ((relativeForms (𝓡∂ (k + 1)) M (𝓡 k) j s q).subtype ∘ₗ K.subtype)
  let L : K →ₗ[ℝ] Z :=
    { toFun := fun η => ⟨η.1.1, mem_cocyclesOn_of_mem_ker hj hinj hrange s η⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : B' = (B.comap Z.subtype).comap L := by
    ext η
    show η.1.1 ∈ relativeExactForms (𝓡∂ (k + 1)) M (𝓡 k) j s q ↔ η.1.1 ∈ B
    rw [mem_relativeExactForms_iff hj hrange.subset hinj]
  show FiniteDimensional ℝ (K ⧸ B')
  exact Module.Finite.of_injective (B'.mapQ (B.comap Z.subtype) L hL.le) fun a b hab => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq, ← map_sub] at hab
    rw [Submodule.Quotient.eq, hL]
    exact hab

variable (oM : Orientation (𝓡∂ (k + 1)) M) {p q : ℕ} (hdim : p + q = k + 1)

include hdim

/-- **Poincaré-Lefschetz duality, injectivity.**  A closed form with vanishing pull-back on `s`
which pairs to zero with every closed form with vanishing pull-back on the complement is the
derivative of a form with vanishing pull-back on `s`. -/
theorem mem_relativeExactForms_of_integral_wedgeForms_eq_zero
    (η : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j s p))
    (h0 : ∀ θ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j sᶜ q),
      integral (𝓡∂ (k + 1)) oM (wedgeForms η.1.1 θ.1.1) = 0) :
    η.1.1 ∈ relativeExactForms (𝓡∂ (k + 1)) M (𝓡 k) j s p := by
  obtain ⟨hR₁, hR₂, hd, hb⟩ := isClosed_image_and_boundary_eq hrange hemb s hs
  rw [mem_relativeExactForms_iff hj hrange.subset hinj]
  exact mem_coboundariesOn_of_pairing_eq_zero_relative (o := oM) hR₁ hR₂ hd hb hdim
    (mem_cocyclesOn_of_mem_ker hj hinj hrange s η) fun θ hθ =>
    h0 ⟨⟨θ, (mem_relativeForms_iff hj hrange.subset hinj sᶜ).2 hθ.1⟩,
      LinearMap.mem_ker.2 (funext fun x => hθ.2 x (mem_univ x))⟩

/-- **Poincaré-Lefschetz duality, surjectivity.**  Every functional on the cohomology relative to
the complement of `s` is the pairing with a closed form with vanishing pull-back on `s`. -/
theorem exists_integral_wedgeForms_eq
    (φ : Dual ℝ (relativeDeRhamCohomology (𝓡∂ (k + 1)) M (𝓡 k) hj.toContMDiffMap
      ⟨sᶜ, hs.compl.isOpen⟩ q)) :
    ∃ η : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j s p),
      ∀ θ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j sᶜ q),
        integral (𝓡∂ (k + 1)) oM (wedgeForms η.1.1 θ.1.1) = φ (Submodule.Quotient.mk θ) := by
  obtain ⟨hR₁, hR₂, hd, hb⟩ := isClosed_image_and_boundary_eq hrange hemb s hs
  set Z := cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero (j '' sᶜ)) (univ : Set M) q
  set B := coboundariesOn (I := 𝓡∂ (k + 1)) (tangentialZero (j '' sᶜ)) univ q
  set K := LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j sᶜ q)
  set B' := (relativeExactForms (𝓡∂ (k + 1)) M (𝓡 k) j sᶜ q).comap
    ((relativeForms (𝓡∂ (k + 1)) M (𝓡 k) j sᶜ q).subtype ∘ₗ K.subtype)
  let L : Z →ₗ[ℝ] K :=
    { toFun := fun θ => ⟨⟨θ.1, (mem_relativeForms_iff hj hrange.subset hinj sᶜ).2 θ.2.1⟩,
        LinearMap.mem_ker.2 (funext fun x => θ.2.2 x (mem_univ x))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : B.comap Z.subtype ≤ B'.comap L := fun θ hθ => by
    show θ.1 ∈ relativeExactForms (𝓡∂ (k + 1)) M (𝓡 k) j sᶜ q
    rw [mem_relativeExactForms_iff hj hrange.subset hinj]
    exact hθ
  obtain ⟨η, hη, h⟩ := exists_pairing_eq_relative (o := oM) hR₁ hR₂ hd hb hdim
    ((φ : (K ⧸ B') →ₗ[ℝ] ℝ) ∘ₗ (B.comap Z.subtype).mapQ B' L hL)
  exact ⟨⟨⟨η, (mem_relativeForms_iff hj hrange.subset hinj s).2 hη.1⟩,
    LinearMap.mem_ker.2 (funext fun x => hη.2 x (mem_univ x))⟩, fun θ =>
    h ⟨θ.1.1, mem_cocyclesOn_of_mem_ker hj hinj hrange sᶜ θ⟩⟩

end Manifold
