/-
Vertices of the splitting of a mirrored space over hyperbolic pieces.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.FlipCentraliser
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.LatticeVertex
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.PieceLattice
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.PiecePlanes

/-!
# Lattice vertices of the mirrored space

Let a rigid vertex with trivial fibre of a splitting of the group of a mirrored space have, in
the group of the double, the group of a piece with interior of finite volume, whose boundary
planes go equivariantly to its edges.  Then its whole stabiliser is a group of isometries whose
parabolic points are the edges.

## Main results

* `LowDimensionalTopology.Doubling.exists_latticeVertex_of_piece`.
-/

open MulAction Hyperbolic Hyperbolic.HalfSpaceModel NormalSurfaces.TorusUniqueness
open Canon (Piece manifoldBoundary)
open LowDimensionalTopology.Splitting

noncomputable section

namespace LowDimensionalTopology.Doubling

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {D : Doubling X M} {a₀ : D.seam}
  {C : Canon.TwoSidedCut M} {W : Type} [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W}
  {small : Set W} {fibre : W → D.FlipGroup a₀}

variable {P : Subgroup (D.FlipGroup a₀)} [P.Normal]

/-- **The lattice vertices of the mirrored space.** -/
theorem exists_latticeVertex_of_piece [T2Space M] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M]
    (hP : P = (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range)
    (hC : D.IsFlipCut a₀ C)
    (hinj : ∀ a : D.seam, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(D.seam, X)) a))
    (hseam : ∀ a : D.seam, (∀ x y : FundamentalGroup D.seam a, Commute x y) ∨
      ∀ x y : FundamentalGroup D.seam a, Commute x y →
        ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ x ^ m * y ^ n = 1)
    (h : IsRigidSplitting P T small fibre) {v : W} (hv : v ∉ small) (hfib : fibre v = 1)
    (hedge : ∃ w, T.Adj v w) {Q : Type} [TopologicalSpace Q] {q₀ : Q} (hQ : IsToralPiece Q)
    (S : CompleteStructure ↥(TopManifold.boundary 3 Q)ᶜ) (hS : S.volume < ⊤)
    (φ : FundamentalGroup Q q₀ →* FundamentalGroup M (D.base a₀)) (hφ : Function.Injective φ)
    (hrange : ∀ k, k ∈ φ.range ↔ (SemidirectProduct.inl k : D.FlipGroup a₀) • v = v)
    (f : Piece q₀ (manifoldBoundary 3 Q) → W) (hadj : ∀ w, T.Adj v (f w))
    (hf : ∀ g w, f (g • w) = (SemidirectProduct.inl (φ g) : D.FlipGroup a₀) • f w) :
    (P.subgroupOf (stabilizer (D.FlipGroup a₀) v)).FiniteIndex ∧
    ∃ (ρ : stabilizer (D.FlipGroup a₀) v →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2))
        (c : W → (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)),
      Function.Injective ρ ∧
      IsTorsionFreeLattice ((P.subgroupOf (stabilizer (D.FlipGroup a₀) v)).map ρ) ∧
      (∀ a, ∀ g ∈ cuspStab ((P.subgroupOf (stabilizer (D.FlipGroup a₀) v)).map ρ) a,
        (∀ x, (a (g x)).height = (a x).height) →
          ∃ u, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) u (a x)) ∧
      (∀ w, T.Adj v w → ∃ k : P.subgroupOf (stabilizer (D.FlipGroup a₀) v), k ≠ 1 ∧
        fixedBoundary (ρ k) = {cuspPoint (c w)}) ∧
      (∀ w, T.Adj v w → ∀ g : stabilizer (D.FlipGroup a₀) v,
        boundaryMap (ρ g) (cuspPoint (c w)) = cuspPoint (c ((g : D.FlipGroup a₀) • w))) ∧
      (∀ w w', T.Adj v w → T.Adj v w' → cuspPoint (c w) = cuspPoint (c w') → w = w') ∧
      ∀ H : Subgroup (P.subgroupOf (stabilizer (D.FlipGroup a₀) v)),
        Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
          ∃ w, T.Adj v w ∧ ∀ g ∈ H,
            ((g : stabilizer (D.FlipGroup a₀) v) : D.FlipGroup a₀) • w = w := by
  subst hP
  have : (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →*
      D.FlipGroup a₀).range.FiniteIndex := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  refine ⟨inferInstance, ?_⟩
  set P' := (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →*
    D.FlipGroup a₀).range.subgroupOf (stabilizer (D.FlipGroup a₀) v)
  have hmem : ∀ g, (SemidirectProduct.inl (φ g) : D.FlipGroup a₀) • v = v :=
    fun g => (hrange _).1 ⟨g, rfl⟩
  let ψ : FundamentalGroup Q q₀ →* P' := MonoidHom.mk'
    (fun g => ⟨⟨SemidirectProduct.inl (φ g), hmem g⟩, φ g, rfl⟩) fun a b =>
      Subtype.ext (Subtype.ext
      (((congrArg _ (map_mul φ a b)).trans (map_mul _ _ _))))
  have hψ : Function.Bijective ψ := by
    refine ⟨fun a b e => hφ (SemidirectProduct.inl_injective
      (congrArg (fun u : P' => ((u : stabilizer (D.FlipGroup a₀) v) : D.FlipGroup a₀)) e)),
      fun ⟨⟨x, hx⟩, k, hk⟩ => ?_⟩
    obtain rfl : (SemidirectProduct.inl k : D.FlipGroup a₀) = x := hk
    obtain ⟨g, rfl⟩ := (hrange k).2 hx
    exact ⟨g, rfl⟩
  let e := MulEquiv.ofBijective ψ hψ
  obtain ⟨r, hr, hΓ, htrans⟩ := exists_latticeRep_toralPiece hQ S hS q₀
  set r' := r.comp e.symm.toMonoidHom with hr'def
  have hr' : Function.Injective r' := hr.comp e.symm.injective
  have hr'range : r'.range = r.range := by
    rw [hr'def, MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.symm.surjective,
      ← MonoidHom.range_eq_map]
  have hcusp : ∀ H : Subgroup P', Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ w, T.Adj v w ∧ ∀ g ∈ H,
        ((g : stabilizer (D.FlipGroup a₀) v) : D.FlipGroup a₀) • w = w := fun H hH => by
    let ι : P' →* D.FlipGroup a₀ := (stabilizer (D.FlipGroup a₀) v).subtype.comp P'.subtype
    have hι : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
    obtain ⟨iso⟩ := hH
    obtain ⟨w, hw, hfix⟩ := exists_neighbour_fixed hQ S (SemidirectProduct.inl.comp φ)
      (SemidirectProduct.inl_injective.comp hφ) f hadj hf (H.map ι)
      (by
        rintro _ ⟨x, -, rfl⟩
        exact ⟨e.symm x, congrArg (fun u : P' => ι u) (e.apply_symm_apply x)⟩)
      ⟨(H.equivMapOfInjective ι hι).symm.trans iso⟩
    exact ⟨w, hw, fun g hg => hfix _ (Subgroup.mem_map_of_mem ι hg)⟩
  -- the group of the piece in the group of the double
  let rK : φ.range →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) := r.comp
      (MonoidHom.ofInjective hφ).symm.toMonoidHom
  have hrK : rK.range = r.range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 (MonoidHom.ofInjective hφ).symm.surjective,
      ← MonoidHom.range_eq_map]
  obtain ⟨w₀, hw₀⟩ := hedge
  obtain ⟨x, ⟨kx, rfl⟩, y, ⟨ky, rfl⟩, hxv, hxw, hyv, hyw, hind⟩ := h.noncyclic hw₀
  have hxy : Commute kx ky := by
    have := (h.commute hw₀ _ ⟨kx, rfl⟩ _ ⟨ky, rfl⟩ hxv hxw hyv hyw).eq
    rw [← map_mul, ← map_mul] at this
    exact SemidirectProduct.inl_injective this
  have hpair : ∃ x y : φ.range, Commute x y ∧ ∀ m n : ℤ, x ^ m * y ^ n = 1 → m = 0 ∧ n = 0 :=
    ⟨⟨kx, (hrange _).2 hxv⟩, ⟨ky, (hrange _).2 hyv⟩, Subtype.ext hxy.eq, fun m n e => by
      have e' := congrArg (fun u : φ.range => (SemidirectProduct.inl (u : FundamentalGroup M
        (D.base a₀)) : D.FlipGroup a₀)) e
      simp only [Subgroup.coe_mul, SubgroupClass.coe_zpow, Subgroup.coe_one, map_mul, map_zpow,
        map_one] at e'
      obtain ⟨hm, hn⟩ := hind m (-n) (by rw [zpow_neg, ← mul_eq_one_iff_eq_inv, e'])
      exact ⟨hm, neg_eq_zero.1 hn⟩⟩
  have hne : ∃ x y : φ.range, ¬ Commute x y := by
    by_contra! hall
    obtain ⟨x, y, -, hi⟩ := hpair
    have h1 : rK x = 1 := eq_one_of_commute_lattice two_ne_zero (hrK ▸ hΓ) fun γ hγ p => by
      obtain ⟨z, rfl⟩ := hγ
      exact DFunLike.congr_fun (by rw [← map_mul, ← map_mul, (hall x z).eq] :
        rK x * rK z = rK z * rK x) p
    have hx1 : x = 1 :=
      (hr.comp (MonoidHom.ofInjective hφ).symm.injective) (h1.trans (map_one rK).symm)
    exact one_ne_zero (hi 1 0 (by rw [hx1]; simp)).1
  have hcent : ∀ g : stabilizer (D.FlipGroup a₀) v, (∀ k ∈ P', g * k = k * g) → g = 1 := by
    refine fun g hg => Subtype.ext (eq_one_of_commute_vertexLattice hC hinj hseam φ.range rK
      (hr.comp (MonoidHom.ofInjective hφ).symm.injective) (hrK ▸ hΓ) hne hpair
      (G := stabilizer (D.FlipGroup a₀) v) (fun k => (hrange k).symm) g.2 fun k hk => ?_)
    exact congrArg Subtype.val (hg ⟨SemidirectProduct.inl k, (hrange k).1 hk⟩ ⟨k, rfl⟩)
  obtain ⟨ρ, c, hρ, hρk, hmap, hc, hequiv, hci, -⟩ := h.exists_latticeVertex hv hfib r' hr'
    (hr'range ▸ hΓ) (hr'range ▸ htrans) hcent hcusp
  refine ⟨ρ, c, hρ, hmap ▸ hr'range ▸ hΓ, hmap ▸ hr'range ▸ htrans, fun w hw => ?_, hequiv, hci,
    hcusp⟩
  obtain ⟨k, hk, hkc⟩ := hc w hw
  exact ⟨k, hk, by rw [hρk]; exact hkc⟩

end LowDimensionalTopology.Doubling
