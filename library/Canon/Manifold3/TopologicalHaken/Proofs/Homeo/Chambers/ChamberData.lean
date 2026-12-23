/-
The bordered group of a chamber with cores on its boundary tori.
-/
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.CyclicPresentation
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.TorusBasis
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberFibre
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberGroup
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.NormalGroup
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SolidChamber

/-!
# The bordered group of a chamber

A chamber with a normalised class of infinite order in its boundary groups is a toral piece or a
solid torus, so its group is bordered.  Any base points of the boundary tori and paths from them
give conjugates of the boundary subgroups, and a generating pair of such a group whose first
element has a power equal to the class is the fibre and the circle, up to signs and fibres.

## Main results

* `LowDimensionalTopology.Chambers.exists_conj_range_eq`: base points and paths give conjugates.
* `LowDimensionalTopology.Chambers.exists_chamberBorderedData`: the group step.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Canon (IsIrreducible IsOrientableManifold manifoldBoundary)
open FundamentalGroup (fundamentalGroupMulEquivOfPath peripheralSubgroupB)
open LowDimensionalTopology.SeifertBordered
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

/-- **Other base points and paths give conjugates** of the group of a path connected space. -/
theorem exists_conj_range_eq {Y X : Type} [TopologicalSpace Y] [PathConnectedSpace Y]
    [TopologicalSpace X] (φ : C(Y, X)) {a b : Y} {x : X} (p : Path (φ a) x) (p' : Path (φ b) x) :
    ∃ z : FundamentalGroup X x, (FundamentalGroup.map φ b).range.map
        (fundamentalGroupMulEquivOfPath p').toMonoidHom =
      ((FundamentalGroup.map φ a).range.map (fundamentalGroupMulEquivOfPath p).toMonoidHom).map
        (MulAut.conj z).toMonoidHom := by
  let q : Path a b := PathConnectedSpace.somePath a b
  let ℓ : Path x x := p.symm.trans ((q.map φ.continuous).trans p')
  refine ⟨FundamentalGroup.fromPath (qmk ℓ), ?_⟩
  have h : ∀ u : FundamentalGroup Y a,
      fundamentalGroupMulEquivOfPath p'
        (FundamentalGroup.map φ b (fundamentalGroupMulEquivOfPath q u)) =
        MulAut.conj (FundamentalGroup.fromPath (qmk ℓ))
          (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map φ a u)) := fun u => by
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
    show _ = fundamentalGroupMulEquivOfPath ℓ
      (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map φ a u))
    rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
    have hq : qmk ((q.map φ.continuous).trans p') = qmk (p.trans ℓ) := by
      simp only [ℓ, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans]
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_congr (Path.Homotopic.Quotient.eq.1 hq)]
  ext v
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    obtain ⟨u, rfl⟩ := (fundamentalGroupMulEquivOfPath q).surjective u
    exact ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, (h u).symm⟩
  · rintro ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, h u⟩

variable {Q : Type} [TopologicalSpace Q] [CompactSpace Q] [ConnectedSpace Q]
  (hor : IsOrientableManifold 3 Q) (hirr : IsIrreducible Q)
  (hne : (manifoldBoundary 3 Q).Nonempty)
  (htor : ∀ y ∈ manifoldBoundary 3 Q,
    Nonempty (connectedComponentIn (manifoldBoundary 3 Q) y ≃ₜ Circle × Circle))
include hor hirr hne htor

/-- **The bordered group of a chamber**, with cores and loops put on the fibre and the circles. -/
theorem exists_chamberBorderedData {x₀ : Q} (c : FundamentalGroup Q x₀) (hinf : ¬ IsOfFinOrder c)
    (hn : (Subgroup.zpowers c).Normal)
    (hper : ∀ z : manifoldBoundary 3 Q, ∃ a ∈ connectedComponent z, ∃ γ : Path (a : Q) x₀,
      c ∈ peripheralSubgroupB (manifoldBoundary 3 Q) a γ) :
    ∃ (n : ℕ) (φ : Fin n → C(Circle × Circle, Q)), 0 < n ∧
      (∀ i, IsClosedEmbedding (φ i)) ∧
      (Pairwise fun i k => Disjoint (range (φ i)) (range (φ k))) ∧
      ⋃ i, range (φ i) = manifoldBoundary 3 Q ∧
      ∀ (b : Fin n → Circle × Circle) (p : ∀ i, Path (φ i (b i)) x₀) (chained : Fin n → Prop)
        (core τ : Fin n → FundamentalGroup Q x₀),
        (∀ i, chained i →
          Subgroup.closure {core i, τ i} = (FundamentalGroup.map (φ i) (b i)).range.map
            (fundamentalGroupMulEquivOfPath (p i)).toMonoidHom ∧
          ∃ m : ℤ, m ≠ 0 ∧ (core i ^ m = c ∨ core i ^ m = c⁻¹)) →
        ∃ (ε : Bool) (g r : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ)
          (e : FundamentalGroup Q x₀ ≃* BorderedGroup ε g n α β)
          (y : Fin n → BorderedGroup ε g n α β),
          (ε = false → 0 < g) ∧ (∀ i, 2 ≤ α i) ∧ (∀ i, IsCoprime (α i : ℤ) (β i)) ∧
          (∀ i, (FundamentalGroup.map (φ i) (b i)).range.map
              (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath (p i)).toMonoidHom) =
            (peripheralSubgroup i).map (MulAut.conj (y i)).toMonoidHom) ∧
          ∀ i, chained i → (e (core i) = fibre ∨ e (core i) = fibre⁻¹) ∧
            ∃ (a : ℤˣ) (k : ℤ), e (τ i) = y i * (periph i ^ (a : ℤ) * fibre ^ k) * (y i)⁻¹ := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have := hor.1.t2Space
  have := hor.1.locallyPathConnectedSpace
  have : PathConnectedSpace Q := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  rcases exists_chamberFibre hor hirr hne htor c hinf hn hper with
    ⟨hX, -, -, hW⟩ | ⟨⟨s⟩⟩
  · -- a toral piece
    obtain ⟨ε, g, r, n, α, β, φ, e, hn0, hg, hα, hco, hφ, hd, hcov, hp₁, i₀, j₀, hi₀, -, hij⟩ :=
      exists_borderedGroup_of_normal hX x₀ hinf hn hW
    refine ⟨n, φ, hn0, hφ, hd, hcov, fun b p chained core τ hch => ?_⟩
    choose q hq using hp₁
    choose z hz using fun i => exists_conj_range_eq (φ i) (q i) (p i)
    have hper' : ∀ i, (FundamentalGroup.map (φ i) (b i)).range.map
        (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath (p i)).toMonoidHom) =
          (peripheralSubgroup i).map (MulAut.conj (e (z i))).toMonoidHom := fun i => by
      rw [← Subgroup.map_map, hz i, ← hq i, Subgroup.map_map, Subgroup.map_map, Subgroup.map_map]
      congr 1
      exact MonoidHom.ext fun v =>
        show e (z i * fundamentalGroupMulEquivOfPath (q i) v * (z i)⁻¹) = _ by
          rw [map_mul e, map_mul e, map_inv e]
          rfl
    refine ⟨ε, g, r, α, β, e, fun i => e (z i), fun h => Nat.pos_of_ne_zero (hg h), hα, hco,
      hper', fun i hi => ?_⟩
    obtain ⟨hgen, m, hm, hcm⟩ := hch i hi
    have hgen' : Subgroup.closure {e (core i), e (τ i)} =
        (peripheralSubgroup i).map (MulAut.conj (e (z i))).toMonoidHom := by
      rw [← hper' i, ← Subgroup.map_map, ← hgen, MonoidHom.map_closure, image_pair]
      rfl
    obtain ⟨k', hk'⟩ : ∃ k' : ℤ, e (core i) ^ (m * i₀) = fibre ^ k' := by
      rw [zpow_mul, ← map_zpow]
      rcases hcm with h | h <;> rw [h]
      · exact ⟨j₀, hij⟩
      · exact ⟨-j₀, by rw [map_inv, inv_zpow, hij, zpow_neg]⟩
    exact exists_periph_of_closure_eq
      (fun u v h => periph_independent hX hφ hd hcov (fun k => ⟨q k, hq k⟩) i h)
      hgen' (mul_ne_zero hm hi₀) hk'
  · -- a solid torus
    let B : C(Circle × Circle, Canon.SolidTorus) :=
      ⟨Canon.SolidTorus.boundaryMap, Canon.SolidTorus.continuous_boundaryMap⟩
    let φ₀ : C(Circle × Circle, Q) := (s.symm : C(Canon.SolidTorus, Q)).comp B
    have hφ₀ : IsClosedEmbedding φ₀ :=
      s.symm.isClosedEmbedding.comp
        (B.continuous.isClosedEmbedding Canon.SolidTorus.boundaryMap_injective)
    have hr : range φ₀ = manifoldBoundary 3 Q := by
      rw [← Canon.image_manifoldBoundary s.symm]
      show range (s.symm ∘ B) = _
      rw [range_comp]
      refine congrArg _ (Set.ext fun v => ?_)
      rw [Canon.mem_manifoldBoundary_solidTorus_iff]
      refine ⟨fun ⟨u, hu⟩ => hu ▸ u.2.norm_coe, fun hv => ⟨(v.1, ⟨v.2, ?_⟩), rfl⟩⟩
      exact mem_sphere_zero_iff_norm.2 hv
    obtain ⟨⟨f⟩, htop₁⟩ := solidChamber_facts s φ₀ hφ₀.isEmbedding hr x₀
    refine ⟨1, fun _ => φ₀, one_pos, fun _ => hφ₀,
      fun i k h => absurd (Subsingleton.elim i k) h, (iUnion_const _).trans hr,
      fun b p chained core τ hch => ?_⟩
    have htop : ∀ i, (FundamentalGroup.map φ₀ (b i)).range.map
        (fundamentalGroupMulEquivOfPath (p i)).toMonoidHom = ⊤ := fun i => by
      obtain ⟨z, hz⟩ := exists_conj_range_eq φ₀ (PathConnectedSpace.somePath (φ₀ (1, 1)) x₀) (p i)
      rw [hz, htop₁, Subgroup.map_top_of_surjective _ (MulAut.conj z).surjective]
    obtain ⟨w, t, hgen, hw, hwt⟩ : ∃ w t : FundamentalGroup Q x₀,
        Subgroup.closure {w, t} = ⊤ ∧ w ≠ 1 ∧ ∀ i, chained i → core i = w ∧ τ i = t := by
      by_cases h : chained 0
      · obtain ⟨hgen, m, -, hcm⟩ := hch 0 h
        refine ⟨core 0, τ 0, hgen.trans (htop 0), fun h1 => hinf ?_, fun i _ => by
          rw [Subsingleton.elim i 0]; exact ⟨rfl, rfl⟩⟩
        rw [h1, one_zpow] at hcm
        rcases hcm with h2 | h2
        exacts [h2 ▸ IsOfFinOrder.one, inv_eq_one.1 h2.symm ▸ IsOfFinOrder.one]
      · refine ⟨f.symm (.ofAdd 1), 1, ?_, fun h1 => ?_, fun i hi => absurd
          (Subsingleton.elim i 0 ▸ hi) h⟩
        · refine eq_top_iff.2 fun v _ => ?_
          rw [show v = f.symm (.ofAdd 1) ^ (f v).toAdd by
            rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd, f.symm_apply_apply]]
          exact zpow_mem (Subgroup.subset_closure (mem_insert _ _)) _
        · have h2 := (f.apply_symm_apply _).symm.trans ((congrArg f h1).trans (map_one f))
          exact absurd (congrArg Multiplicative.toAdd h2) (by simp)
    obtain ⟨r, α, β, e, -, hα, hco, hew, hτ, hP⟩ := exists_borderedGroup_cyclic f hgen hw
    refine ⟨true, 0, r, α, β, e, fun _ => 1, fun h => absurd h (by decide), hα, hco, fun i => ?_,
      fun i hi => ?_⟩
    · rw [← Subgroup.map_map, htop i, Subgroup.map_top_of_surjective _ e.surjective,
        Subsingleton.elim i 0, hP, Subgroup.map_top_of_surjective _ (MulAut.conj _).surjective]
    · obtain ⟨rfl, rfl⟩ := hwt i hi
      obtain ⟨a, k, h⟩ := hτ
      exact ⟨hew, a, k, by rw [h, Subsingleton.elim i 0]; simp⟩

end LowDimensionalTopology.Chambers

end
