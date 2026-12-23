/-
Relative cocycles of a piece extended by zero.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Cut.Chains

/-!
# Extension by zero from a piece

A relative cocycle of the piece `P` of a collapse is carried by the deformation to a cocycle of
the whole space that vanishes near the other piece `A`; on `P` it is the pulled back cocycle.  The
intersection number of two extensions on a cycle is the one of the two cocycles on the part of
the cycle in `P`.

## Main results

* `FarTopology.Rank.exists_extension_of_piece`: the extension.
* `FarTopology.Rank.cupValue_gaugePull`: intersection numbers of pulled back cocycles.
* `FarTopology.Rank.cupValue_extension`: intersection numbers of extensions.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology GroupRing
open TopManifold TopManifold.IsEquivariantL2Signature SingularSimplex
open TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rank

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}
  {A P : Set X}

/-- **Extension by zero** of a relative cocycle of the piece `P`. -/
theorem exists_extension_of_piece (c : Collapse A P) (ha : IsGroupCocycle a) {n : ℕ}
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) n)
    (hφ : equivariantCoboundary a φ ∈ vanishingCochains P (n + 1))
    (h0 : φ ∈ vanishingCochains (A ∩ P) n) :
    ∃ ψ : singularCochain X (MonoidAlgebra ℂ Γ) n, equivariantCoboundary a ψ = 0 ∧
      ψ ∈ vanishingCochains c.U n ∧ ψ - gaugePull a c.H φ ∈ vanishingCochains P n := by
  classical
  let Φ : singularCochain X (MonoidAlgebra ℂ Γ) n := fun σ =>
    if ∀ s, toMap σ s ∈ c.U then 0 else gaugePull a c.H φ σ
  have hΦP : ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌, (∀ s, toMap σ s ∈ P) →
      Φ σ = gaugePull a c.H φ σ := fun σ hσ => by
    simp only [Φ]
    split_ifs with h
    · rw [gaugePull, pullCochain,
        mem_relativeCochains_iff_forall.1 h0
          ((TopCat.toSSet.map (TopCat.ofHom (deformationEnd c.H))).app (op ⦋n⦌) σ)
          fun s => ⟨c.mapsU _ (h s), c.mapsB _ (hσ s)⟩,
        mul_zero]
    · rfl
  obtain ⟨ψ, hψ, hψΦ⟩ := exists_cocycle_eq_on_small c.iUnion_interior ha Φ fun σ hσ => by
    obtain ⟨V, hV, hσ⟩ := hσ
    rw [Set.range_subset_iff] at hσ
    rcases hV with rfl | hV
    · have := fun i : Fin (n + 2) => show Φ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) = 0 from
        if_pos (forall_toMap_map_mem _ hσ)
      simp [equivariantCoboundary, this]
    · obtain rfl : V = P := hV
      have h : equivariantCoboundary a Φ σ = equivariantCoboundary a (gaugePull a c.H φ) σ := by
        simp only [equivariantCoboundary]
        have := fun i : Fin (n + 2) => hΦP ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)
          (forall_toMap_map_mem _ hσ)
        simp only [this]
      rw [h, equivariantCoboundary_gaugePull ha c.zero, gaugePull, pullCochain,
        mem_relativeCochains_iff_forall.1 hφ
          ((TopCat.toSSet.map (TopCat.ofHom (deformationEnd c.H))).app (op ⦋n + 1⦌) σ)
          (fun s => c.mapsB _ (hσ s)), mul_zero]
  refine ⟨ψ, hψ, mem_relativeCochains_iff_forall.2 fun σ hσ => ?_,
    mem_relativeCochains_iff_forall.2 fun σ hσ => ?_⟩
  · rw [hψΦ σ ⟨c.U, Set.mem_insert _ _, Set.range_subset_iff.2 hσ⟩]
    exact if_pos hσ
  · rw [Pi.sub_apply, hψΦ σ (c.isSmall_of_forall_mem_right hσ), hΦP σ hσ, sub_self]

/-- The track value of the first vertex of a face is carried along the edge to it. -/
theorem trackValue_edge (ha : IsGroupCocycle a) {H : C(ℝ × X, X)} (h0 : ∀ x, H (0, x) = x)
    {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (j : Fin (n + 1)) :
    edgeValue a 0 j (Fin.zero_le _) σ * trackValue a H (toMap σ (stdSimplex.vertex j)) =
      trackValue a H (toMap σ (stdSimplex.vertex 0)) *
        edgeValue a 0 j (Fin.zero_le _)
          ((TopCat.toSSet.map (TopCat.ofHom (deformationEnd H))).app (op ⦋n⦌) σ) := by
  have h := trackValue_mul ha h0
    ((TopCat.toSSet.obj (TopCat.of X)).map (SimplexCategory.mkOfLe 0 j (Fin.zero_le _)).op σ)
  rw [toMap_map_op_apply, toMap_map_op_apply, stdSimplex.map_vertex, stdSimplex.map_vertex] at h
  exact h.symm

/-- The conjugate of a group element times an element. -/
theorem adjointElement_single_mul (g : Γ) (x : MonoidAlgebra ℂ Γ) :
    adjointElement (MonoidAlgebra.single g 1 * x) =
      adjointElement x * MonoidAlgebra.single g⁻¹ 1 := by
  rw [adjointElement_mul]
  simp [adjointElement]

/-- **Pulled back cochains** meet on a chain as the cochains do on the pushed chain. -/
theorem cupValue_gaugePull (ha : IsGroupCocycle a) {H : C(ℝ × X, X)} (h0 : ∀ x, H (0, x) = x)
    (p q n : ℕ) (z : singularChain X n) (φ : singularCochain X (MonoidAlgebra ℂ Γ) p)
    (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    cupValue a p q n z (gaugePull a H φ) (gaugePull a H ψ) =
      cupValue a p q n (singularChainPush n (deformationEnd H) z) φ ψ := by
  rw [cupValue_apply, cupValue_apply]
  show _ = Finsupp.linearCombination ℤ _ (Finsupp.mapDomain _ z)
  rw [Finsupp.linearCombination_mapDomain]
  refine congrArg (fun f => Finsupp.linearCombination ℤ f z) (funext fun σ => ?_)
  have hfront : (frontFace p n).toOrderHom 0 = 0 := Fin.ext (Nat.zero_min n)
  have hv : ∀ {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌), toMap ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ)
      (stdSimplex.vertex 0) = toMap σ (stdSimplex.vertex (f.toOrderHom 0)) := fun f => by
    rw [toMap_map_op_apply, stdSimplex.map_vertex]
  simp only [twistedCup, gaugePull, pullCochain, adjointElement_single_mul, hv, hfront,
    Function.comp_apply]
  rw [mul_assoc, ← mul_assoc (edgeFromZero a ((backFace q n).toOrderHom 0) σ),
    ← mul_assoc (MonoidAlgebra.single _ (1 : ℂ)), ← mul_assoc (MonoidAlgebra.single _ (1 : ℂ)),
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, mul_one,
    mul_assoc (trackValue a H _)⁻¹, trackValue_edge ha h0, inv_mul_cancel_left]
  rfl

/-- The value on the boundary of a chain of `P` of two cochains that are cocycles there is zero. -/
theorem cupValue_boundary_eq_zero (ha : IsGroupCocycle a) {p q : ℕ}
    {w : singularChain X (p + q + 1)} (hw : w ∈ singularChainsIn X P (p + q + 1))
    {φ : singularCochain X (MonoidAlgebra ℂ Γ) p} {ψ : singularCochain X (MonoidAlgebra ℂ Γ) q}
    (hφ : equivariantCoboundary a φ ∈ vanishingCochains P (p + 1))
    (hψ : equivariantCoboundary a ψ ∈ vanishingCochains P (q + 1)) :
    cupValue a p q (p + q) (singularChainBoundary X (p + q + 1) w) φ ψ = 0 := by
  rw [cupValue_singularChainBoundary ha, cupValue_eq_zero_of_left hw hφ,
    cupValue_eq_zero_of_right hw φ hψ, smul_zero, add_zero]

/-- **Intersection numbers of extensions.** If a cycle `z` is cut into `zA` and `zP`, extensions
of relative cocycles of `P` meet on `z` as the cocycles do on `zP`. -/
theorem cupValue_extension (c : Collapse A P) (hP : ∀ t, ∀ x ∈ P, c.H (t, x) ∈ P)
    (ha : IsGroupCocycle a) {z zA zP : singularChain X 4}
    (hzA : zA ∈ singularChainsIn X A 4) (hzP : zP ∈ singularChainsIn X P 4)
    (hdP : singularChainBoundary X 4 zP ∈ singularChainsIn X (A ∩ P) 3)
    (hz : ∃ w, z - zA - zP = singularChainBoundary X 5 w)
    {φ φ' ψ ψ' : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    (hφ : equivariantCoboundary a φ ∈ vanishingCochains P 3)
    (hφ0 : φ ∈ vanishingCochains (A ∩ P) 2)
    (hφ' : equivariantCoboundary a φ' ∈ vanishingCochains P 3)
    (hψ : equivariantCoboundary a ψ = 0) (hψA : ψ ∈ vanishingCochains A 2)
    (hψP : ψ - gaugePull a c.H φ ∈ vanishingCochains P 2)
    (hψ' : equivariantCoboundary a ψ' = 0)
    (hψP' : ψ' - gaugePull a c.H φ' ∈ vanishingCochains P 2) :
    cupValue a 2 2 4 z ψ ψ' = cupValue a 2 2 4 zP φ φ' := by
  obtain ⟨w, hw⟩ := hz
  obtain ⟨w', hw', u, hu, hpush⟩ := exists_push_sub_eq c hP hzP hdP
  have hadd : ∀ (x y : singularChain X 4) (f g : singularCochain X (MonoidAlgebra ℂ Γ) 2),
      cupValue a 2 2 4 (x - y) f g = cupValue a 2 2 4 x f g - cupValue a 2 2 4 y f g :=
    fun x y f g => by simp only [cupValue_apply, map_sub]
  have h1 : cupValue a 2 2 4 (z - zA - zP) ψ ψ' = 0 := by
    rw [hw]
    refine cupValue_boundary_eq_zero (P := univ) (p := 2) (q := 2) ha (w := w) ?_ ?_ ?_
    · exact (mem_singularChainsIn_iff _).2 fun _ _ _ => trivial
    · exact hψ ▸ (relativeCochains ℤ X (MonoidAlgebra ℂ Γ) univ 3).zero_mem
    · exact hψ' ▸ (relativeCochains ℤ X (MonoidAlgebra ℂ Γ) univ 3).zero_mem
  have h2 : cupValue a 2 2 4 (singularChainPush 4 (deformationEnd c.H) zP - zP - u) φ φ' = 0 := by
    rw [hpush]
    exact cupValue_boundary_eq_zero (P := P) (p := 2) (q := 2) ha hw' hφ hφ'
  rw [hadd, hadd, cupValue_eq_zero_of_left hzA hψA, sub_zero, sub_eq_zero] at h1
  rw [hadd, hadd, cupValue_eq_zero_of_left hu hφ0, sub_zero, sub_eq_zero] at h2
  rw [h1, cupValue_congr_left hzP hψP, cupValue_congr_right hzP _ hψP',
    cupValue_gaugePull ha c.zero, h2]

end FarTopology.Rank

end
