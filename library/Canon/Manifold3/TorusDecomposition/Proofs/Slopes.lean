/-
Two independent slopes of a boundary torus that move into the group of a boundary component.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Commensurable

/-!
# Two slopes moved along one path

Two classes in a free abelian group of rank two with no relation between them generate a subgroup
of finite index.  So if two such classes of a boundary torus of a compact aspherical 3-manifold,
say a fibre and a side of an annulus, move along one class of paths that is no class of the
boundary into the group of a boundary component, that group has finite index.

## Main results

* `NormalSurfaces.TorusFamily.finiteIndex_closure_pair`
* `NormalSurfaces.TorusFamily.finiteIndex_range_of_two_slopes`

This file contains auxiliary lemmas only.
-/

open Set Function Topology Canon
open Path.Homotopic (Quotient)

noncomputable section

namespace NormalSurfaces.TorusFamily

/-- Two classes without a relation generate a subgroup of finite index of a free abelian group of
rank two. -/
theorem finiteIndex_closure_pair {G : Type*} [Group G] (e : G ≃* Multiplicative (ℤ × ℤ)) {u v : G}
    (h : ∀ m n : ℤ, u ^ m * v ^ n = 1 → m = 0 ∧ n = 0) :
    (Subgroup.closure {u, v}).FiniteIndex := by
  obtain ⟨a, b, hu⟩ : ∃ a b : ℤ, u = e.symm (.ofAdd (a, b)) :=
    ⟨(e u).toAdd.1, (e u).toAdd.2, by simp⟩
  obtain ⟨c, d, hv⟩ : ∃ c d : ℤ, v = e.symm (.ofAdd (c, d)) :=
    ⟨(e v).toAdd.1, (e v).toAdd.2, by simp⟩
  have hpow : ∀ m n : ℤ, u ^ m * v ^ n = e.symm (.ofAdd (m * a + n * c, m * b + n * d)) :=
    fun m n => by
      rw [hu, hv, ← map_zpow e.symm, ← map_zpow e.symm, ← map_mul e.symm]
      congr 1
  -- the determinant does not vanish
  have hdet : a * d - b * c ≠ 0 := fun h0 => by
    have h1 := h d (-b) (by
      rw [hpow, show d * a + -b * c = 0 by linarith, show d * b + -b * d = 0 by ring]
      exact map_one _)
    have h2 := h c (-a) (by
      rw [hpow, show c * a + -a * c = 0 by ring, show c * b + -a * d = 0 by linarith]
      exact map_one _)
    simp only [neg_eq_zero] at h1 h2
    have := (h 1 0 (by
      rw [hpow, h1.2, h2.2]
      simp)).1
    exact one_ne_zero this
  set D := a * d - b * c
  have : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.2 hdet⟩
  let f : G →* Multiplicative (ZMod D.natAbs × ZMod D.natAbs) :=
    (AddMonoidHom.toMultiplicative
      ((Int.castAddHom _).prodMap (Int.castAddHom _))).comp e.toMonoidHom
  refine Subgroup.finiteIndex_of_le (H := f.ker) fun x hx => ?_
  obtain ⟨p, q, rfl⟩ : ∃ p q : ℤ, x = e.symm (.ofAdd (p, q)) :=
    ⟨(e x).toAdd.1, (e x).toAdd.2, by simp⟩
  have hp : ((p : ZMod D.natAbs) = 0) ∧ ((q : ZMod D.natAbs) = 0) := by
    simpa [f, Prod.ext_iff] using hx
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd] at hp
  obtain ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩ := hp
  -- a multiple of the determinant is a combination of the two classes
  have : e.symm (.ofAdd (D * s, D * t)) = u ^ (d * s - c * t) * v ^ (a * t - b * s) := by
    rw [hpow]
    congr 3 <;> simp only [D] <;> ring
  rw [this]
  exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _)
    (zpow_mem (Subgroup.subset_closure (by simp)) _)

/-- If two classes without a relation of the component of `c` of the boundary, a torus, move along
a class of paths that is no class of the boundary into the group of the component of `a`, that
group has finite index; if the components differ it is the whole group. -/
theorem finiteIndex_range_of_two_slopes {M A : Type} [TopologicalSpace M]
    [TopologicalSpace A] [CompactSpace M] [ConnectedSpace M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hπ : ∀ x : M, Subsingleton (π_ 2 M x))
    {ι : C(A, M)} (hι : IsEmbedding ι) (hrange : range ι = manifoldBoundary 3 M) {a c : A}
    (hinj : Injective (FundamentalGroup.map ι a)) (γ : Quotient (ι a) (ι c))
    (hne : ∀ η : Quotient a c, η.map ι ≠ γ)
    (e : FundamentalGroup A c ≃* Multiplicative (ℤ × ℤ)) {u v : FundamentalGroup A c}
    (h : ∀ m n : ℤ, u ^ m * v ^ n = 1 → m = 0 ∧ n = 0)
    (hu : ∃ α : Quotient a a, (α.map ι).trans γ = γ.trans (Path.Homotopic.Quotient.map u ι))
    (hv : ∃ α : Quotient a a, (α.map ι).trans γ = γ.trans (Path.Homotopic.Quotient.map v ι)) :
    (FundamentalGroup.map ι a).range.FiniteIndex ∧
      (c ∉ connectedComponent a → (FundamentalGroup.map ι a).range = ⊤ ∧
        ∀ z, z ∈ connectedComponent a ∨ z ∈ connectedComponent c) := by
  have := finiteIndex_closure_pair e h
  refine finiteIndex_range_of_commensurable_boundary_groups hM hπ hι hrange hinj γ hne
    (Subgroup.closure {u, v}) fun β hβ => ?_
  induction hβ using Subgroup.closure_induction with
  | mem x hx => rcases hx with rfl | rfl <;> assumption
  | one =>
    refine ⟨.refl a, ?_⟩
    show (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.refl a) ι).trans γ =
      γ.trans (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.refl c) ι)
    have hr : ∀ z : A,
        Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.refl z) ι = .refl (ι z) := fun _ => rfl
    rw [hr, hr, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  | mul x y _ _ hx hy =>
    obtain ⟨α, hα⟩ := hx
    obtain ⟨α', hα'⟩ := hy
    refine ⟨α'.trans α, ?_⟩
    show (Path.Homotopic.Quotient.map (α'.trans α) ι).trans γ =
      γ.trans (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.trans y x) ι)
    rw [quotient_map_trans, quotient_map_trans, Path.Homotopic.Quotient.trans_assoc, hα,
      ← Path.Homotopic.Quotient.trans_assoc, hα', Path.Homotopic.Quotient.trans_assoc]
  | inv x _ hx =>
    obtain ⟨α, hα⟩ := hx
    refine ⟨α.symm, ?_⟩
    show (Path.Homotopic.Quotient.map α.symm ι).trans γ =
      γ.trans (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.symm x) ι)
    rw [quotient_map_symm, quotient_map_symm]
    have h' := congrArg
      (fun z => ((α.map ι).symm.trans z).trans (Path.Homotopic.Quotient.map x ι).symm) hα
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at h'
    simpa [Path.Homotopic.Quotient.trans_assoc] using h'.symm

end NormalSurfaces.TorusFamily

end
