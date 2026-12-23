/-
The cusp part of the pieces of a cut is injective on fundamental groups.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape

/-!
# Injectivity for the pieces of a cut

A loop of the cusp part of a piece that is null in the piece is null in the level, so in the old
cusp part; it is then null in its component as soon as the components map injectively to the old
cusp part.  An annulus in a torus or annulus with a rim that is not null does so.

## Main results

* `Manifold3.Hyperbolisation.injective_map_annulus`
* `Manifold3.Hyperbolisation.isPi1Injective_child`
-/

noncomputable section

open Set Function Topology TopManifold
open scoped unitInterval
open FundamentalGroup (RepresentsLoop)

namespace Manifold3.Hyperbolisation

/-- **An annulus with an essential rim in a torus or an annulus is injective on fundamental
groups.** -/
theorem injective_map_annulus {Z : Type} [TopologicalSpace Z]
    (hZ : Nonempty (Z ≃ₜ Circle × Circle) ∨ Nonempty (Z ≃ₜ Circle × Icc (-1 : ℝ) 1))
    (e : C(Circle × Icc (-1 : ℝ) 1, Z))
    (he : ¬ (e.comp ⟨fun u => (u, ⟨-1, by norm_num⟩), by fun_prop⟩ : C(Circle, Z)).Nullhomotopic)
    (x : Circle × Icc (-1 : ℝ) 1) : Injective (FundamentalGroup.map e x) := by
  have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).contractibleSpace (nonempty_Icc.2 (by norm_num))
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  -- the group of the target has no torsion
  have htf : ∀ (g : FundamentalGroup Z (e x)) (n : ℤ), n ≠ 0 → g ^ n = 1 → g = 1 := by
    intro g n hn hg
    rcases hZ with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
    · let Φ := (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective φ (e x))).trans
        (FundamentalGroup.torusEquiv (φ (e x)).1 (φ (e x)).2)
      have h : Φ g ^ n = 1 := by rw [← map_zpow, hg, map_one]
      exact Φ.map_eq_one_iff.1 (zpow_left_injective hn (h.trans (one_zpow n).symm))
    · let Φ := (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective φ (e x))).trans
        (FundamentalGroup.circleProdEquiv (φ (e x)).1 (φ (e x)).2)
      have h : Φ g ^ n = 1 := by rw [← map_zpow, hg, map_one]
      exact Φ.map_eq_one_iff.1 (zpow_left_injective hn (h.trans (one_zpow n).symm))
  let rim : C(Circle, Circle × Icc (-1 : ℝ) 1) :=
    ⟨fun u => (u, ⟨-1, by norm_num⟩), by fun_prop⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop x rim
  have hfg : FundamentalGroup.map e x g ≠ 1 := fun h =>
    he ((hg.map e).eq_one_iff_nullhomotopic.1 h)
  rw [injective_iff_map_eq_one]
  intro k hk
  let Ψ := FundamentalGroup.circleProdEquiv x.1 x.2
  by_contra hk1
  have hi : Multiplicative.toAdd (Ψ k) ≠ 0 := fun h => hk1 (Ψ.map_eq_one_iff.1 (toAdd_eq_zero.1 h))
  refine hfg (htf _ _ hi ?_)
  have hgk : g ^ Multiplicative.toAdd (Ψ k) = k ^ Multiplicative.toAdd (Ψ g) := Ψ.injective <| by
    apply Multiplicative.toAdd.injective
    simp [mul_comm]
  rw [← map_zpow, hgk, map_zpow, hk, one_zpow]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The cusp part of a piece is injective**, if each of its components is injective in the old
cusp part. -/
theorem isPi1Injective_child {A C S : Set E} {A' : Set (E × ℝ)}
    (hinj : IsPi1Injective (Subtype.val ⁻¹' C : Set A)) (hA' : IsBandCut A S A')
    (hQ : ∀ y ∈ A' ∩ Prod.fst ⁻¹' C,
      ∀ f : C(connectedComponentIn (A' ∩ Prod.fst ⁻¹' C) y, C), (∀ w, (f w : E) = (w : E × ℝ).1) →
        ∀ z, Injective (FundamentalGroup.map f z))
    (x : A') : IsPi1Injective (Subtype.val ⁻¹'
      (connectedComponentIn A' x ∩ (A' ∩ Prod.fst ⁻¹' C)) : Set (connectedComponentIn A' x)) := by
  set U := connectedComponentIn A' x
  set C' := A' ∩ Prod.fst ⁻¹' C
  intro y
  rw [Canon.fundamentalGroup_map_injective_iff]
  intro γ hγ
  induction γ using Path.Homotopic.Quotient.ind with | mk l => ?_
  have hsubA : U ⊆ A' := connectedComponentIn_subset _ _
  set Q := connectedComponentIn C' ((y : U) : E × ℝ)
  let ev : (Subtype.val ⁻¹' (U ∩ C') : Set U) → E × ℝ := fun w => ((w : U) : E × ℝ)
  let P : I → E × ℝ := fun t => (l t : U)
  have hP : Continuous P := continuous_subtype_val.comp (continuous_subtype_val.comp l.continuous)
  have hl : ∀ t, P t ∈ Q := fun t =>
    (isPreconnected_range hP).subset_connectedComponentIn
      ⟨0, congrArg ev l.source⟩
      (range_subset_iff.2 fun t => (l t).2.2) ⟨t, rfl⟩
  have hyQ : ((y : U) : E × ℝ) ∈ Q := mem_connectedComponentIn (F := C') y.2.2
  have hQA : Q ⊆ A' := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hQU : Q ⊆ U := by
    have h := isPreconnected_connectedComponentIn.subset_connectedComponentIn hyQ hQA
    rwa [← connectedComponentIn_eq (y : U).2] at h
  let y' : Q := ⟨_, hyQ⟩
  let l' : Path y' y' := ⟨⟨fun t => ⟨P t, hl t⟩, hP.subtype_mk _⟩,
    Subtype.ext (congrArg ev l.source),
    Subtype.ext (congrArg ev l.target)⟩
  let ι : C(Q, (Subtype.val ⁻¹' (U ∩ C') : Set U)) :=
    ⟨fun w => ⟨⟨w, hQU w.2⟩, hQU w.2, connectedComponentIn_subset C' _ w.2⟩, by fun_prop⟩
  let π : C(U, A) := ⟨fun z => ⟨(z : E × ℝ).1, hA'.mapsTo (connectedComponentIn_subset _ _ z.2)⟩,
    by fun_prop⟩
  let k : C(Q, (Subtype.val ⁻¹' C : Set A)) :=
    ⟨fun w => ⟨⟨(w : E × ℝ).1, hA'.mapsTo (hQA w.2)⟩,
      ((connectedComponentIn_subset C' _ w.2).2 :)⟩, by fun_prop⟩
  let κ : C((Subtype.val ⁻¹' C : Set A), C) := ⟨fun w => ⟨(w : A), w.2⟩, by fun_prop⟩
  let Γ : Path.Homotopic.Quotient y' y' := Path.Homotopic.Quotient.mk l'
  have hk : Γ.map k = Path.Homotopic.Quotient.refl _ := by
    refine (Canon.fundamentalGroup_map_injective_iff _ _).1 (hinj (k y')) _ ?_
    have h := congrArg (Path.Homotopic.Quotient.map · π) hγ
    rw [← Path.Homotopic.Quotient.map_comp] at h ⊢
    exact h
  have hf : Γ.map (κ.comp k) = Path.Homotopic.Quotient.refl _ := by
    rw [Path.Homotopic.Quotient.map_comp, hk]
    exact Path.Homotopic.Quotient.eq.2 (by rfl)
  have hΓ := (Canon.fundamentalGroup_map_injective_iff _ _).1
    (hQ _ y.2.2 (κ.comp k) (fun _ => rfl) y') Γ hf
  exact congrArg (Path.Homotopic.Quotient.map · ι) hΓ

end Manifold3.Hyperbolisation

end
