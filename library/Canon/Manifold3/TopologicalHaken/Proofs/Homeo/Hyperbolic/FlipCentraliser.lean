/-
Involutions of the group of a mirrored space and their centralisers.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.ExtendConjugacy
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.FlipSplitting
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Peripheral

/-!
# Centralisers of lattices in the group of a mirrored space

An involution outside the group of the double is a crossing times the flip, and what commutes with
it in the group of the double is a copy of the group of a seam component.  So when no seam
component has a group that holds a copy of a lattice with a cusp, only the identity commutes with
such a lattice.

## Main results

* `LowDimensionalTopology.Doubling.exists_seamHom_of_involution`: the centraliser of an involution.
* `LowDimensionalTopology.Doubling.eq_one_or_involution_of_commute_lattice`: what commutes with a lattice.
* `LowDimensionalTopology.Doubling.eq_one_of_commute_vertexLattice`: centralisers of cusped lattices are
  trivial.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace LowDimensionalTopology.Doubling

universe u

variable {X M : Type u} [TopologicalSpace X] [TopologicalSpace M] {D : Doubling X M} {a₀ : D.seam}
  {C : Canon.TwoSidedCut M}

/-- The square of each element lies in the group of the double. -/
theorem sq_mem_range_inl (g : D.FlipGroup a₀) :
    g * g ∈ (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range := by
  rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul]
  generalize SemidirectProduct.rightHom g = z
  revert z
  decide

/-- An element outside the group of the double is one of it times the flip. -/
theorem exists_eq_inl_mul_flipElem (g : D.FlipGroup a₀)
    (hg : g ∉ (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range) :
    g = SemidirectProduct.inl g.left * D.flipElem a₀ := by
  rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker] at hg
  refine SemidirectProduct.ext (by simp [flipElem]) ?_
  have h2 : ∀ z : Multiplicative (ZMod 2), z ≠ 1 → z = Multiplicative.ofAdd 1 := by decide
  simpa [flipElem] using h2 g.right hg

/-- **The centraliser of an involution outside the group of the double is the group of a seam
component.** -/
theorem exists_seamHom_of_involution [T2Space M] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] (hC : D.IsFlipCut a₀ C)
    (hinj : ∀ a : D.seam, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(D.seam, X)) a)) {g : D.FlipGroup a₀}
    (hg : g ∉ (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range)
    (hg2 : g * g = 1) :
    ∃ (a : D.seam) (j : FundamentalGroup D.seam a →* FundamentalGroup M (D.base a₀)),
      Function.Injective j ∧ ∀ k, g * SemidirectProduct.inl k = SemidirectProduct.inl k * g →
        k ∈ j.range := by
  obtain ⟨c, rfl⟩ : ∃ c, g = SemidirectProduct.inl c * D.flipElem a₀ :=
    ⟨_, exists_eq_inl_mul_flipElem g hg⟩
  have hswap : ∀ c k : FundamentalGroup M (D.base a₀),
      SemidirectProduct.inl c * D.flipElem a₀ * SemidirectProduct.inl k =
        SemidirectProduct.inl (c * D.flipHom a₀ k) * D.flipElem a₀ := fun c k => by
    rw [mul_assoc, D.flipElem_mul_inl, ← mul_assoc, ← map_mul]
  have hc : c * D.flipHom a₀ c = 1 := by
    rw [← mul_assoc, hswap, mul_assoc, D.flipElem_mul_self, mul_one] at hg2
    exact SemidirectProduct.inl_injective (hg2.trans (map_one _).symm)
  obtain ⟨a, p, rfl⟩ := hC.exists_eq_crossing hc
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  let ι : C(D.seam, M) := (D.copy false).comp ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨a, (FundamentalGroup.fundamentalGroupMulEquivOfPath p.symm).toMonoidHom.comp
    (FundamentalGroup.map ι a), ?_, fun k hk => ?_⟩
  · refine (FundamentalGroup.fundamentalGroupMulEquivOfPath p.symm).injective.comp fun u w e => ?_
    refine hinj a ?_
    induction u using Path.Homotopic.Quotient.ind with | mk u => ?_
    induction w using Path.Homotopic.Quotient.ind with | mk w => ?_
    replace e : qmk (u.map ι.continuous) = qmk (w.map ι.continuous) := e
    have e' := congrArg
      (fun q : Quotient (ι a) (ι a) => (q.map D.fold).cast (D.fold_copy false a).symm
        (D.fold_copy false a).symm) e
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast] at e'
    show qmk (u.map continuous_subtype_val) = qmk (w.map continuous_subtype_val)
    convert e' using 2 <;> exact Path.ext (funext fun t => (D.fold_copy false _).symm)
  · rw [hswap, ← mul_assoc, ← map_mul] at hk
    have hk' := SemidirectProduct.inl_injective (mul_right_cancel hk)
    obtain ⟨l, hl, hkl⟩ := (hC.mul_crossing_eq_iff (qmk p) k).1 hk'.symm
    have hl' : ∀ t, D.fold (l t) ∈ D.seam ∧ D.copy false (D.fold (l t)) = l t := fun t => by
      obtain ⟨x, hx, he⟩ : l t ∈ D.copy false '' D.seam := hC.surface_eq ▸ hl t
      rw [← he, D.fold_copy]
      exact ⟨hx, rfl⟩
    let m : Path a a := ⟨⟨fun t => ⟨D.fold (l t), (hl' t).1⟩, by fun_prop⟩,
      Subtype.ext (by simp [D.fold_copy]), Subtype.ext (by simp [D.fold_copy])⟩
    refine ⟨FundamentalGroup.fromPath (qmk m), ?_⟩
    have hm : FundamentalGroup.map ι a (FundamentalGroup.fromPath (qmk m)) =
        FundamentalGroup.fromPath (qmk l) :=
      congrArg qmk (Path.ext (funext fun t => (hl' t).2))
    rw [MonoidHom.comp_apply, hm]
    show FundamentalGroup.fromPath _ = FundamentalGroup.fromPath k.toPath
    rw [hkl]
    congr 1
    show (Path.Homotopic.Quotient.trans (qmk p.symm).symm ((qmk l).trans (qmk p.symm))) = _
    rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_symm]

/-- What commutes with a lattice in the group of a mirrored space is the identity or an involution
outside the group of the double. -/
theorem eq_one_or_involution_of_commute_lattice (K : Subgroup (FundamentalGroup M (D.base a₀)))
    (r : K →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)) (hr : Function.Injective r)
    (hΓ : IsTorsionFreeLattice r.range) {G : Subgroup (D.FlipGroup a₀)}
    (hGK : ∀ k, SemidirectProduct.inl k ∈ G ↔ k ∈ K) {g : D.FlipGroup a₀} (hg : g ∈ G)
    (hcomm : ∀ k ∈ K, g * SemidirectProduct.inl k = SemidirectProduct.inl k * g) :
    g = 1 ∨ g ∉ (SemidirectProduct.inl :
      FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range ∧ g * g = 1 := by
  have hin : ∀ k, SemidirectProduct.inl k ∈ G →
      (∀ m ∈ K, SemidirectProduct.inl k * SemidirectProduct.inl m =
        (SemidirectProduct.inl m * SemidirectProduct.inl k : D.FlipGroup a₀)) → k = 1 := by
    intro k hk hc
    have h1 : r ⟨k, (hGK k).1 hk⟩ = 1 := eq_one_of_commute_lattice two_ne_zero hΓ fun γ hγ x => by
      obtain ⟨m, rfl⟩ := hγ
      have e : (⟨k, (hGK k).1 hk⟩ : K) * m = m * ⟨k, (hGK k).1 hk⟩ :=
        Subtype.ext (SemidirectProduct.inl_injective
          ((map_mul _ _ _).trans ((hc m m.2).trans (map_mul _ _ _).symm)))
      exact DFunLike.congr_fun (by rw [← map_mul, ← map_mul, e] :
        r ⟨k, (hGK k).1 hk⟩ * r m = r m * r ⟨k, (hGK k).1 hk⟩) x
    exact congrArg Subtype.val (hr (h1.trans (map_one r).symm))
  by_cases hgP : g ∈ (SemidirectProduct.inl :
      FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range
  · obtain ⟨k, rfl⟩ := hgP
    exact Or.inl (by rw [hin k hg hcomm, map_one])
  obtain ⟨k, hk⟩ := sq_mem_range_inl g
  have hg2 : g * g = 1 := by
    rw [← hk, hin k (hk ▸ G.mul_mem hg hg) fun m hm => by
      rw [hk, mul_assoc, hcomm m hm, ← mul_assoc, hcomm m hm, mul_assoc], map_one]
  exact Or.inr ⟨hgP, hg2⟩

/-- **Only the identity commutes with a cusped lattice**, when the group of each seam component is
commutative or has only dependent commuting pairs. -/
theorem eq_one_of_commute_vertexLattice [T2Space M] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] (hC : D.IsFlipCut a₀ C)
    (hinj : ∀ a : D.seam, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(D.seam, X)) a))
    (hseam : ∀ a : D.seam, (∀ x y : FundamentalGroup D.seam a, Commute x y) ∨
      ∀ x y : FundamentalGroup D.seam a, Commute x y →
        ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ x ^ m * y ^ n = 1)
    (K : Subgroup (FundamentalGroup M (D.base a₀)))
    (r : K →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)) (hr : Function.Injective r)
    (hΓ : IsTorsionFreeLattice r.range) (hne : ∃ x y : K, ¬ Commute x y)
    (hpair : ∃ x y : K, Commute x y ∧ ∀ m n : ℤ, x ^ m * y ^ n = 1 → m = 0 ∧ n = 0)
    {G : Subgroup (D.FlipGroup a₀)}
    (hGK : ∀ k, SemidirectProduct.inl k ∈ G ↔ k ∈ K) {g : D.FlipGroup a₀} (hg : g ∈ G)
    (hcomm : ∀ k ∈ K, g * SemidirectProduct.inl k = SemidirectProduct.inl k * g) : g = 1 := by
  refine (eq_one_or_involution_of_commute_lattice K r hr hΓ hGK hg hcomm).resolve_right
    fun ⟨hgP, hg2⟩ => ?_
  obtain ⟨a, j, hj, hjK⟩ := exists_seamHom_of_involution hC hinj hgP hg2
  choose f hf using fun k : K => hjK k (hcomm k k.2)
  have hmul : ∀ x y, f (x * y) = f x * f y := fun x y => hj (by
    rw [map_mul, hf, hf, hf, Subgroup.coe_mul])
  let F : K →* FundamentalGroup D.seam a := MonoidHom.mk' f hmul
  have hF : Function.Injective F := fun x y e =>
    Subtype.ext ((hf x).symm.trans ((congrArg j e).trans (hf y)))
  rcases hseam a with hab | hdep
  · obtain ⟨x, y, hxy⟩ := hne
    exact hxy (hF (by rw [map_mul, map_mul]; exact hab _ _))
  · obtain ⟨x, y, hxy, hind⟩ := hpair
    obtain ⟨m, n, hmn, e⟩ := hdep (F x) (F y) (hxy.map F)
    rw [← map_zpow, ← map_zpow, ← map_mul] at e
    obtain ⟨rfl, rfl⟩ := hind m n (hF (e.trans (map_one F).symm))
    simp at hmn

end LowDimensionalTopology.Doubling
