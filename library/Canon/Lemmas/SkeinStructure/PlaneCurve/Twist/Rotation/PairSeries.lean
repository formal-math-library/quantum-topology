/-
Coefficients of orbit series of sets of subspaces as Euler characteristics of sets of pairs.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Integral
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.TypeCuts
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.FramedPairs
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Subquot

/-!
# Series of sets of subspaces

A set of subspaces attached to each pair gives on an ideal the subspaces between the multiples of
`x` and the ideal.  The coefficient of the series of its Euler characteristic is the Euler
characteristic of the pairs of an ideal and such a subspace.  Subspaces of given types and
dimension are such a set, read off the ideal by the blocks on the subquotients.

## Main results

* `SkeinStructure.PlaneCurve.coeff_orbitSeries_eq_subspaceChi_pairs`.
* `SkeinStructure.PlaneCurve.IdealFrame.comap_mem_typeCutSet_iff`.
-/

open Set Module Matrix
open SkeinStructure.Constructible
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The subspaces of given types with a condition on the dimension form a constructible set. -/
theorem isConstructible_typeCutSet_inter (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ))
    (x y : MvPolynomial ℕ ℤ) (D : ℕ → Prop) :
    IsConstructible (subspaceCoord '' (typeCutSet a η x y ∩ {U | D (finrank ℂ U)})) := by
  convert isConstructible_setOf_types a η fun d x' y' => x' = x ∧ y' = y ∧ D d using 2
  ext U
  exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2, h3, h4⟩, h5⟩⟩

/-- Their Euler characteristic is invariant under a change of coordinates. -/
theorem subspaceChi_typeCutSet_inter_conj (e : (ι → ℂ) ≃ₗ[ℂ] κ → ℂ) (a : End ℂ (ι → ℂ))
    (η : Dual ℂ (ι → ℂ)) (x y : MvPolynomial ℕ ℤ) (D : ℕ → Prop) :
    subspaceChi (typeCutSet (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (η ∘ₗ e.symm.toLinearMap)
        x y ∩ {U | D (finrank ℂ U)}) =
      subspaceChi (typeCutSet a η x y ∩ {U | D (finrank ℂ U)}) := by
  rw [← image_typeCutSet_conj, ← subspaceChi_image_linearEquiv e
    (isConstructible_typeCutSet_inter a η x y D)]
  congr 1
  ext W
  constructor
  · rintro ⟨⟨U, hU, rfl⟩, hd⟩
    exact ⟨U, ⟨hU, by rwa [mem_ofPred_eq, e.finrank_map_eq] at hd⟩, rfl⟩
  · rintro ⟨U, ⟨hU, hd⟩, rfl⟩
    exact ⟨⟨U, hU, rfl⟩, by rwa [mem_ofPred_eq, e.finrank_map_eq]⟩

variable {f : Polynomial (PowerSeries ℂ)} {l : ℕ}

/-- **Cuts on a frame.** A subspace between `x W` and `W` cuts a subspace of given types on the
frame exactly if it has the same types as a subquotient. -/
theorem IdealFrame.comap_mem_typeCutSet_iff
    {W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)}
    {g : Matrix (Fin (l + 1) × Fin f.natDegree) (Fin f.natDegree) ℂ}
    {φ : Matrix (Fin f.natDegree) (Fin (l + 1) × Fin f.natDegree) ℂ}
    {a : End ℂ (Fin f.natDegree → ℂ)} {η : Dual ℂ (Fin f.natDegree → ℂ)}
    (h : IdealFrame f l W g φ a η) (hf : f.Monic) (hW : W ∈ idealSubspaces f l)
    {θ : Dual ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)} {ζ : Dual ℂ (Fin f.natDegree → ℂ)}
    (hθ : ∀ v ∈ W, θ v = ζ (φ *ᵥ v)) (x y : MvPolynomial ℕ ℤ)
    {J : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)}
    (hJ : W.map (mulX (l + 1) f.natDegree) ≤ J) (hJW : J ≤ W) :
    J.comap g.toLin' ∈ typeCutSet a ζ x y ↔
      J ≤ J.comap (mulY f (l + 1) f.natDegree) ∧ J ≤ LinearMap.ker θ ∧
      subquotProd (fun k => complete ℤ k) (mulY f (l + 1) f.natDegree)
        (W.map (mulX (l + 1) f.natDegree)) J = x ∧
      subquotProd (fun k => complete ℤ k) (mulY f (l + 1) f.natDegree) J W = y := by
  have hU := h.map_eq_comap hJ hJW
  have hY : ∀ v ∈ W, φ.toLin' (mulY f (l + 1) f.natDegree v) = a (φ.toLin' v) := fun v hv => by
    simpa only [Matrix.toLin'_apply] using h.map_mulY v hv
  have hst : J.comap g.toLin' ≤ (J.comap g.toLin').comap a ↔
      J ≤ J.comap (mulY f (l + 1) f.natDegree) := by
    rw [← hU]
    refine ⟨fun hs v hv => ?_, ?_⟩
    · have hv' : a (φ.toLin' v) ∈ J.map φ.toLin' := hs ⟨v, hv, rfl⟩
      rw [hU, ← hY v (hJW hv)] at hv'
      exact (h.inf_comap_eq hJ hJW).le ⟨hW.2.1 (hJW hv), hv'⟩
    · rintro hs _ ⟨v, hv, rfl⟩
      exact ⟨_, hs hv, hY v (hJW hv)⟩
  have hker : J.comap g.toLin' ≤ LinearMap.ker ζ ↔ J ≤ LinearMap.ker θ := by
    rw [← hU, Submodule.map_le_iff_le_comap]
    exact ⟨fun hk v hv => by simpa [hθ v (hJW hv)] using hk hv,
      fun hk v hv => by simpa [hθ v (hJW hv)] using hk hv⟩
  have hXW : (W.map (mulX (l + 1) f.natDegree)).map φ.toLin' = ⊥ := by
    rw [← le_bot_iff, Submodule.map_le_iff_le_comap]
    exact fun v hv => (h.map_eq_zero_iff v (hJW (hJ hv))).2 hv
  have htop : W.map φ.toLin' = ⊤ := top_unique fun z _ =>
    ⟨g *ᵥ z, h.mem z, by rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h.leftInverse,
      Matrix.one_mulVec]⟩
  have hkerW : ∀ v ∈ W, φ.toLin' v = 0 → v ∈ W.map (mulX (l + 1) f.natDegree) := fun v hv h0 =>
    (h.map_eq_zero_iff v hv).1 (by simpa only [Matrix.toLin'_apply] using h0)
  have hBy : W.map (mulX (l + 1) f.natDegree) ≤
      (W.map (mulX (l + 1) f.natDegree)).comap (mulY f (l + 1) f.natDegree) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hW.2.1 hv, (mulY_mulX hf v).symm⟩
  have htypes : ∀ (hs : J ≤ J.comap (mulY f (l + 1) f.natDegree))
      (ha : J.comap g.toLin' ≤ (J.comap g.toLin').comap a),
      blockProd (fun k => complete ℤ k) (a.restrict ha) =
          subquotProd (fun k => complete ℤ k) (mulY f (l + 1) f.natDegree)
            (W.map (mulX (l + 1) f.natDegree)) J ∧
        blockProd (fun k => complete ℤ k) ((J.comap g.toLin').mapQ _ a ha) =
          subquotProd (fun k => complete ℤ k) (mulY f (l + 1) f.natDegree) J W := by
    intro hs ha
    constructor
    · rw [← subquotProd_bot _ ha, ← subquotProd_map _ φ.toLin' hs hBy hJ
        (fun v hv => hY v (hJW hv)) (fun v hv => hkerW v (hJW hv.1) hv.2), hXW, hU]
    · rw [← subquotProd_top _ ha, ← subquotProd_map _ φ.toLin' hW.2.1 hs hJW hY
        (fun v hv => hJ (hkerW v hv.1 hv.2)), htop, hU]
  constructor
  · rintro ⟨hk, ha, hx, hy⟩
    obtain ⟨h₁, h₂⟩ := htypes (hst.1 ha) ha
    exact ⟨hst.1 ha, hker.1 hk, h₁.symm.trans hx, h₂.symm.trans hy⟩
  · rintro ⟨hs, hk, hx, hy⟩
    obtain ⟨h₁, h₂⟩ := htypes hs (hst.2 hs)
    exact ⟨hker.2 hk, hst.2 hs, h₁.trans hx, h₂.trans hy⟩

/-- **Series of sets of subspaces.** If `R` holds for an ideal and a subspace above its multiples
of `x` exactly if this cuts on frames of the ideal a member of `C`, the pairs with `R` have the
coefficient of the series of `C` as Euler characteristic. -/
theorem coeff_orbitSeries_eq_subspaceChi_pairs (hf : f.Monic) (l : ℕ)
    (C : ∀ d : ℕ, End ℂ (Fin d → ℂ) → Dual ℂ (Fin d → ℂ) → Set (Submodule ℂ (Fin d → ℂ)))
    (hC : ∀ a η, IsConstructible (subspaceCoord '' C f.natDegree a η))
    {c : ℕ} (hc : ∀ a η, ∀ U ∈ C f.natDegree a η, finrank ℂ U = c)
    (hconj : ∀ d (e : (Fin d → ℂ) ≃ₗ[ℂ] Fin d → ℂ) a η,
      subspaceChi (C d (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (η ∘ₗ e.symm.toLinearMap)) =
        subspaceChi (C d a η))
    (R : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ) →
      Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ) → Prop)
    (hR : ∀ W J, R W J →
      W ∈ idealSubspaces f l ∧ W.map (mulX (l + 1) f.natDegree) ≤ J ∧ J ≤ W)
    (hframe : ∀ W g φ a η, W ∈ idealSubspaces f l → IdealFrame f l W g φ a η →
      ∀ J, W.map (mulX (l + 1) f.natDegree) ≤ J → J ≤ W →
        (R W J ↔ J.comap g.toLin' ∈ C f.natDegree a η)) :
    IsConstructible (subspaceCoord '' {Q | ∃ W J, R W J ∧ Q = pairSubspace W J}) ∧
      PowerSeries.coeff l (orbitSeries (fun d a η => subspaceChi (C d a η)) f) =
        subspaceChi {Q | ∃ W J, R W J ∧ Q = pairSubspace W J} := by
  obtain ⟨N, P, a, η, g, φ, hU, hd, hPc, hg, hφ, hfr⟩ := exists_orbitPieces f hf l
  have hP : ∀ k, P k ⊆ idealSubspaces f l := fun k => hU ▸ subset_iUnion P k
  let T : Fin N → Set (Submodule ℂ
      ((Fin (l + 1) × Fin f.natDegree) ⊕ (Fin (l + 1) × Fin f.natDegree) → ℂ)) := fun k =>
    {Q | ∃ W J, W ∈ P k ∧ W.map (mulX (l + 1) f.natDegree) ≤ J ∧ J ≤ W ∧
      J.comap (g k (subspaceCoord W)).toLin' ∈ C f.natDegree (a k) (η k) ∧ Q = pairSubspace W J}
  have hT : ∀ k, IsConstructible (subspaceCoord '' T k) ∧
      subspaceChi (T k) = subspaceChi (P k) * subspaceChi (C f.natDegree (a k) (η k)) := fun k =>
    isConstructible_and_chi_framedPairs hf (hP k) (hPc k) (hg k) (hφ k) (hfr k)
      (hC (a k) (η k)) (hc (a k) (η k))
  have hTd : Pairwise fun k k' => Disjoint (T k) (T k') := fun k k' hk => by
    refine disjoint_left.2 ?_
    rintro _ ⟨W, J, hW, -, -, -, rfl⟩ ⟨W', J', hW', -, -, -, hQ⟩
    obtain ⟨rfl, -⟩ := pairSubspace_inj.1 hQ
    exact disjoint_left.1 (hd hk) hW hW'
  have hset : {Q | ∃ W J, R W J ∧ Q = pairSubspace W J} = ⋃ k, T k := by
    ext Q
    constructor
    · rintro ⟨W, J, hWJ, rfl⟩
      obtain ⟨hW, hJ, hJW⟩ := hR W J hWJ
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hU.le hW)
      exact mem_iUnion.2
        ⟨k, W, J, hk, hJ, hJW, (hframe W _ _ _ _ hW (hfr k W hk) J hJ hJW).1 hWJ, rfl⟩
    · intro hQ
      obtain ⟨k, W, J, hk, hJ, hJW, hJC, rfl⟩ := mem_iUnion.1 hQ
      exact ⟨W, J, (hframe W _ _ _ _ (hP k hk) (hfr k W hk) J hJ hJW).2 hJC, rfl⟩
  rw [hset]
  have himage : subspaceCoord '' (⋃ k, T k) =
      ⋃ k ∈ (Finset.univ : Finset (Fin N)), subspaceCoord '' T k := by
    simp [image_iUnion]
  refine ⟨himage ▸ IsConstructible.iUnion_finset _ fun k _ => (hT k).1, ?_⟩
  rw [subspaceChi, himage, chi_iUnion_finset _ (fun k _ => (hT k).1) fun k _ k' _ hk =>
    (disjoint_image_iff subspaceCoord_injective).2 (hTd hk), orbitSeries, PowerSeries.coeff_mk,
    subspaceSum_eq_sum P (fun k => subspaceChi (C f.natDegree (a k) (η k))) hPc hd hU
      fun k W hW => (hfr k W hW).idealValue_eq hf (hP k hW) hconj]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, ← (hT k).2, subspaceChi]

end SkeinStructure.PlaneCurve

end
