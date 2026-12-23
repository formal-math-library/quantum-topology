import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LinkingExponents
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.PhaseExponents

/-!
# The exponents of the arcs of cells off a link

Let values of pairs of points be minus the linking cocycles of paths in regions, changed by a
potential. The phase of a loop made of two arcs and a path in a region is the value between the
marked points changed by the coboundary of the linking of each arc less the potential at its end.
Their signed sum over arcs from one point is minus the sweep of the chain that the arcs form.

## Main results

* `Canon.Link.sum_arcValue_eq_neg_sweep`
* `Canon.SpatialFramedLink.IsMeridianLift.phaseCharacter_loop_eq_exponentChar`
-/

noncomputable section

open Set Topology Complex
open scoped Manifold ContDiff Real

namespace Canon

namespace Link

variable (L : Link)

/-- If a map of chains sees the arcs from one point as minus the linking cocycles changed by a
potential, and the signs of the arcs count to zero, then on their signed sum it is minus the
signed sum of the linking of the arcs less the potential at their ends. -/
theorem sum_arcValue_eq_neg_sweep {Y : Type} [TopologicalSpace Y] {j : C(Y, ↥(L.sphereImage)ᶜ)}
    {G : Type*} [AddCommGroup G] (f : G →+ ℤ) (i : Fin L.numComponents) (δ : Y → ℤ) {x₀ : Y}
    {α : Type*} [Fintype α] (sign : α → ℤ) (hsign : ∑ a, sign a = 0) (pt : α → Y)
    (q : ∀ a, Path x₀ (pt a)) (chain : α → G)
    (hf : ∀ a, f (chain a) =
      -L.linkingCocycle i (Hurewicz.pathSimplex ((q a).map j.continuous)) + (δ (pt a) - δ x₀)) :
    ∑ a, sign a * (L.linkingCocycle i (Hurewicz.pathSimplex ((q a).map j.continuous)) - δ (pt a)) =
      -f (∑ a, sign a • chain a) := by
  simp only [map_sum, map_zsmul, hf, smul_eq_mul, mul_add, mul_sub, mul_neg,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
    hsign, zero_mul]
  ring

end Link

namespace SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {X : Type} [TopologicalSpace X]

/-- The phase of a loop made of arcs from a point and a path between their ends in a region with
values `W`, minus the linking cocycles changed by the potential `θ`, is that of minus the value
between the marked points plus the difference of the linking of each arc less the potential at its
end and the value from there to its mark. -/
theorem IsMeridianLift.phaseCharacter_loop_eq_exponentChar
    {c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {a : Fin F.numComponents → ℂ} (ha : F.IsMeridianLift ψ c a)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) {ι : C(X, M)} {j : C(X, ↥(F.toLink.sphereImage)ᶜ)}
    (hι : ι.Homotopic (g.exteriorMap.comp j)) {R : Set X}
    {W : X → X → Fin F.numComponents → ℤ} {θ : X → Fin F.numComponents → ℤ}
    (hW : ∀ {y z} (γ : Path y z), range γ ⊆ R → ∀ i,
      W y z i = -F.toLink.linkingCocycle i (Hurewicz.pathSimplex (γ.map j.continuous)) +
        θ z i - θ y i)
    (hadd : ∀ y ∈ R, ∀ z ∈ R, ∀ w ∈ R, W y z + W z w = W y w)
    {x y z : X} (p : Path x y) (γ : Path y z) (q : Path x z) (hγ : range γ ⊆ R) {y' z' : X}
    (hy : y' ∈ R) (hz : z' ∈ R) :
    phaseCharacter (c.comp (hurewiczHom (ι x))) (MonoidAlgebra.of ℤ _ (Abelianization.of
      (FundamentalGroup.fromPath (((Path.Homotopic.Quotient.mk (p.map ι.continuous)).trans
        (Path.Homotopic.Quotient.mk (γ.map ι.continuous))).trans
          (Path.Homotopic.Quotient.mk (q.map ι.continuous)).symm)))) =
      (exponentChar (fun i => π * I * a i / 2) (-W y' z' +
        ((fun i => F.toLink.linkingCocycle i (Hurewicz.pathSimplex (p.map j.continuous))) -
          θ y - W y y') -
        ((fun i => F.toLink.linkingCocycle i (Hurewicz.pathSimplex (q.map j.continuous))) -
          θ z - W z z')) : ℂ) := by
  let W₀ : X → X → Fin F.numComponents → ℤ := fun y z => W y z - θ z + θ y
  have h := F.toLink.apply_loop_eq_exponentChar_values j j (ContinuousMap.id X)
    (ContinuousMap.comp_id j) (R := R) (W := W₀)
    (fun {y z} δ hδ i => by simp only [W₀, Pi.add_apply, Pi.sub_apply, hW δ hδ i]; ring)
    (fun y hy z hz w hw => by simp only [W₀, ← hadd y hy z hz w hw]; abel)
    (u := fun i => π * I * a i / 2) (fun γ => ha.phaseCharacter_eq_exp hτ g hι x γ) p γ q
    (by simpa using hγ) hy hz
  convert h using 1
  · rw [RingHom.comp_apply]
    congr 1
    refine Eq.symm ((MonoidAlgebra.mapDomain_single).trans ?_)
    show MonoidAlgebra.single (Abelianization.map _ (Abelianization.of _)) 1 = _
    rw [Abelianization.map_of, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    show MonoidAlgebra.single (Abelianization.of (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (((p.trans γ).trans q.symm).map ι.continuous)))) 1 = _
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rfl
  · have hy₀ : y ∈ R := hγ ⟨0, γ.source⟩
    have hz₀ : z ∈ R := hγ ⟨1, γ.target⟩
    have h0 : W y' z' + W z' y' = 0 := by
      rw [hadd _ hy _ hz _ hy]
      simpa using hadd _ hy _ hy _ hy
    congr 2
    simp only [W₀, ContinuousMap.id_apply, eq_neg_of_add_eq_zero_left h0]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring

end SpatialFramedLink

end Canon

end
