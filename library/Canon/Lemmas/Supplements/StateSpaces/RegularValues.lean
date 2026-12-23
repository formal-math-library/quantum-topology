/-
Framed links whose values on the gluings form a regular matrix have independent vectors.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Checks.PointStateSpace.DisjointUnion
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Skein.Functoriality
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Independent vectors from a regular matrix of values

Let `M` and `N` be 3-manifolds with the boundary `S`, and `L i` and `K k` framed links in them.  If
the values of `θ_p` on the gluings of `(M, L i)` and `(N, K k)` form a regular matrix, then the
vectors of `(M, L i)` in `V_p(S)` are linearly independent, without any hypothesis that the values
are unique.  Where `κ` is not zero the values on disjoint unions are products up to one factor, so
regular matrices for two surfaces give one for their disjoint union.

## Main results

* `Supplements.linearIndependent_mk_of_det_ne_zero`
* `Supplements.exists_linearIndependent_mk_sum`
-/

open scoped Manifold ContDiff Kronecker
open BordismB Set TopologicalSpace WRT

noncomputable section

namespace Supplements

variable {p : ℕ} {A : ℂˣ} {E S E' F T F' : ExtendedSurface}

/-- **Independent vectors.**  Framed links of a 3-manifold with boundary whose values on the
gluings with some framed links of another one form a regular matrix have independent vectors. -/
theorem linearIndependent_mk_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsEmpty E.surface.carrier] [hE' : IsEmpty E'.surface.carrier] {M : ExtendedBordismB E S}
    {N : ExtendedBordismB S E'} {L : ι → Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier}
    {K : ι → Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier} {v : Matrix ι ι ℂ}
    (hL : Function.Injective L) (hv : ∀ i k, IsGluedValue p A M (L i) N (K k) (v i k))
    (hdet : v.det ≠ 0) : LinearIndependent ℂ fun i => StateSpace.mk p A M (L i) := by
  classical
  let f : ι → Filling S := fun i => ⟨⟨E, inferInstance⟩, M, L i⟩
  have hf : Function.Injective f := fun i k h =>
    hL (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2)
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have ha' : ∑ i, a i • Finsupp.single (f i) (1 : ℂ) ∈ stateKernel p A S := by
    refine (Submodule.Quotient.mk_eq_zero _).1 (Eq.trans ?_ ha)
    exact (map_sum (stateKernel p A S).mkQ _ _).trans
      (Finset.sum_congr rfl fun i _ => map_smul (stateKernel p A S).mkQ _ _)
  have h0 : Matrix.vecMul a v = 0 := funext fun k => by
    let z : Filling S → ℂ := fun x => if h : ∃ i, f i = x then v h.choose k else
      if h : ∃ w, IsGluedValue p A x.2.1 x.2.2 N (K k) w then h.choose else 0
    have hz : ∀ i, z (f i) = v i k := fun i => by
      have h : ∃ i', f i' = f i := ⟨i, rfl⟩
      simp only [z, dif_pos h]
      rw [hf h.choose_spec]
    have hzv : ∀ x : Filling S, IsGluedValue p A x.2.1 x.2.2 N (K k) (z x) ∨
        ((¬ ∃ w, IsGluedValue p A x.2.1 x.2.2 N (K k) w) ∧ z x = 0) := fun x => by
      by_cases h : ∃ i, f i = x
      · obtain ⟨i, rfl⟩ := h
        rw [hz]
        exact Or.inl (hv i k)
      · by_cases h' : ∃ w, IsGluedValue p A x.2.1 x.2.2 N (K k) w
        · simp only [z, dif_neg h, dif_pos h']
          exact Or.inl h'.choose_spec
        · exact Or.inr ⟨h', by simp only [z, dif_neg h, dif_neg h']⟩
    simp only [stateKernel, Submodule.mem_iInf] at ha'
    have h := ha' ⟨E', hE'⟩ N (K k) ⟨z, hzv⟩
    rw [LinearMap.mem_ker, map_sum] at h
    simpa [Finsupp.linearCombination_single, hz, Matrix.vecMul, dotProduct] using h
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet h0)

/-- The images of two links in the two pieces of a disjoint union of gluings. -/
theorem image_sum_union {W₁ W₂ W₁' W₂' X X' : Type*} (j₁ : W₁ → X) (j₂ : W₂ → X) (j₁' : W₁' → X')
    (j₂' : W₂' → X') (L : Set W₁) (K : Set W₂) (L' : Set W₁') (K' : Set W₂') :
    Sum.inl '' (j₁ '' L ∪ j₂ '' K) ∪ Sum.inr '' (j₁' '' L' ∪ j₂' '' K') =
      Sum.map j₁ j₁' '' (Sum.inl '' L ∪ Sum.inr '' L') ∪
        Sum.map j₂ j₂' '' (Sum.inl '' K ∪ Sum.inr '' K') := by
  simp only [image_union, image_image, Sum.map_inl, Sum.map_inr]
  exact union_union_union_comm _ _ _ _

/-- **Values of disjoint unions.**  Up to one factor, which depends on the four 3-manifolds and not
on the framed links, the values of `θ_p` on the gluings of disjoint unions are products. -/
theorem exists_isGluedValue_sum [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
    [IsEmpty F.surface.carrier] [IsEmpty F'.surface.carrier] (hκ : kappa p A ≠ 0)
    (M : ExtendedBordismB E S) (N : ExtendedBordismB S E') (M' : ExtendedBordismB F T)
    (N' : ExtendedBordismB T F') :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
      (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
      (L' : Skein.FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier)
      (K' : Skein.FramedLink (𝓡∂ (2 + 1)) N'.toBordismB.carrier)
      (L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (M.sum M').toBordismB.carrier)
      (K'' : Skein.FramedLink (𝓡∂ (2 + 1)) (N.sum N').toBordismB.carrier) (v v' : ℂ),
      (L'' : Set (M.sum M').toBordismB.carrier) =
        Sum.inl '' (L : Set M.toBordismB.carrier) ∪ Sum.inr '' (L' : Set M'.toBordismB.carrier) →
      (K'' : Set (N.sum N').toBordismB.carrier) =
        Sum.inl '' (K : Set N.toBordismB.carrier) ∪ Sum.inr '' (K' : Set N'.toBordismB.carrier) →
      IsGluedValue p A M L N K v → IsGluedValue p A M' L' N' K' v' →
        IsGluedValue p A (M.sum M') L'' (N.sum N') K'' (u * (v * v')) := by
  obtain ⟨β, hβ, -⟩ := S.isLagrangian
  obtain ⟨β', hβ', -⟩ := T.isLagrangian
  obtain ⟨β'', hβ'', -⟩ := (S.sum T).isLagrangian
  let w : ℤ := M.weight + N.weight - β.maslovIndexB (M.toBordismB.pushLagrangian E.lagrangian)
    S.lagrangian (N.toBordismB.pullLagrangian E'.lagrangian)
  let w' : ℤ := M'.weight + N'.weight - β'.maslovIndexB
    (M'.toBordismB.pushLagrangian F.lagrangian) T.lagrangian
    (N'.toBordismB.pullLagrangian F'.lagrangian)
  let w'' : ℤ := (M.sum M').weight + (N.sum N').weight - β''.maslovIndexB
    ((M.sum M').toBordismB.pushLagrangian (E.sum F).lagrangian) (S.sum T).lagrangian
    ((N.sum N').toBordismB.pullLagrangian (E'.sum F').lagrangian)
  refine ⟨kappa p A ^ (w'' - (w + w')), zpow_ne_zero _ hκ, ?_⟩
  rintro L K L' K' L'' K'' - - hL hK ⟨X, LX, j₁, j₂, ⟨hg, γ, hγ, hw⟩, hLX, -, -, n, U, x, hUc, hUd,
    hUu, hUv, rfl⟩ ⟨X', LX', j₁', j₂', ⟨hg', γ', hγ', hw'⟩, hLX', -, -, m, V, y, hVc, hVd, hVu, hVv,
    rfl⟩
  obtain rfl : γ = β := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hγ hβ
  obtain rfl : γ' = β' := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hγ' hβ'
  obtain ⟨Λ, hΛ⟩ := Skein.FramedLink.exists_coe_eq_image_union_image
    (o := X.toBordismB.orientation) (o₂ := X'.toBordismB.orientation)
    (o' := X.toBordismB.orientation.sum X'.toBordismB.orientation) ContMDiff.inl Sum.inl_injective
    (Manifold.Orientation.preserves_inl _ _) ContMDiff.inr Sum.inr_injective
    (Manifold.Orientation.preserves_inr _ _) isCompl_range_inl_range_inr.disjoint LX LX'
  let Y : ExtendedBordismB (E.sum F) (E'.sum F') := ⟨X.toBordismB.sum X'.toBordismB, w''⟩
  refine ⟨Y, Λ, Sum.map j₁ j₁', Sum.map j₂ j₂', ⟨hg.sum hg', β'', hβ'', rfl⟩, ?_, ?_⟩
  · refine hΛ.trans ?_
    rw [hLX, hLX', hL, hK]
    exact image_sum_union j₁ j₂ j₁' j₂' _ _ _ _
  let W : Fin n ⊕ Fin m → Opens Y.toBordismB.carrier :=
    Sum.elim (fun i => ⟨Sum.inl '' (U i : Set X.toBordismB.carrier),
        isOpenMap_inl _ (U i).2⟩)
      fun i => ⟨Sum.inr '' (V i : Set X'.toBordismB.carrier), isOpenMap_inr _ (V i).2⟩
  have h := Checks.PointVectors.isExtendedValue_of_family (p := p) (A := A)
    (inferInstance : IsEmpty (E.sum F).surface.carrier)
    (inferInstance : IsEmpty (E'.sum F').surface.carrier) Y Λ W (Sum.elim x y) ?_ ?_ ?_ ?_
  · convert h using 1
    rw [Fintype.prod_sum_type, hw, hw', zpow_sub₀ hκ, zpow_add₀ hκ w w']
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : kappa p A ^ w ≠ 0 := zpow_ne_zero _ hκ
    have h2 : kappa p A ^ w' ≠ 0 := zpow_ne_zero _ hκ
    show kappa p A ^ w'' / (kappa p A ^ w * kappa p A ^ w') *
      (kappa p A ^ w * (∏ i, x i) * (kappa p A ^ w' * ∏ i, y i)) =
        kappa p A ^ w'' * ((∏ i, x i) * ∏ i, y i)
    field_simp
  · rintro (i | i)
    · exact (hUc i).image _ continuous_inl.continuousOn
    · exact (hVc i).image _ continuous_inr.continuousOn
  · rintro (i | i) (k | k) hik <;> rw [← Opens.coe_disjoint]
    · exact (disjoint_image_iff Sum.inl_injective).2
        (Opens.coe_disjoint.2 (hUd i k fun h => hik (congrArg _ h)))
    · exact isCompl_range_inl_range_inr.disjoint.mono (image_subset_range _ _)
        (image_subset_range _ _)
    · exact isCompl_range_inl_range_inr.disjoint.symm.mono (image_subset_range _ _)
        (image_subset_range _ _)
    · exact (disjoint_image_iff Sum.inr_injective).2
        (Opens.coe_disjoint.2 (hVd i k fun h => hik (congrArg _ h)))
  · rw [iUnion_sum]
    show (⋃ i, Sum.inl '' (U i : Set X.toBordismB.carrier)) ∪
      (⋃ i, Sum.inr '' (V i : Set X'.toBordismB.carrier)) = univ
    rw [← image_iUnion, ← image_iUnion, hUu, hVu, image_univ, image_univ,
      range_inl_union_range_inr]
  · have hml : ∀ a : X.toBordismB.carrier, a ∈ (LX : Set X.toBordismB.carrier) ↔
        (Sum.inl a : X.toBordismB.carrier ⊕ X'.toBordismB.carrier) ∈
          (Λ : Set (X.toBordismB.carrier ⊕ X'.toBordismB.carrier)) := fun a => by simp [hΛ]
    have hmr : ∀ a : X'.toBordismB.carrier, a ∈ (LX' : Set X'.toBordismB.carrier) ↔
        (Sum.inr a : X.toBordismB.carrier ⊕ X'.toBordismB.carrier) ∈
          (Λ : Set (X.toBordismB.carrier ⊕ X'.toBordismB.carrier)) := fun a => by simp [hΛ]
    rintro (i | i)
    · exact (Checks.PointVectors.exists_isPairValue_iff
        (fun a _ => _root_.isLocalDiffeomorphAt_inl a)
        (fun a _ => Manifold.Orientation.preserves_inl _ _ a) Sum.inl_injective.injOn rfl
        (fun a _ => hml a) _).1 (hUv i)
    · exact (Checks.PointVectors.exists_isPairValue_iff
        (fun a _ => _root_.isLocalDiffeomorphAt_inr a)
        (fun a _ => Manifold.Orientation.preserves_inr _ _ a) Sum.inr_injective.injOn rfl
        (fun a _ => hmr a) _).1 (hVv i)

/-- **Independent vectors of a disjoint union.**  Where regular matrices of values make the vectors
of the framed links `L i` and `L' k` independent, the unions of `L i` and `L' k` have independent
vectors in the space of the disjoint union of the two surfaces. -/
theorem exists_linearIndependent_mk_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
    [IsEmpty F.surface.carrier] [IsEmpty F'.surface.carrier] (hκ : kappa p A ≠ 0)
    {M : ExtendedBordismB E S} {N : ExtendedBordismB S E'} {M' : ExtendedBordismB F T}
    {N' : ExtendedBordismB T F'} {L : ι → Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier}
    {K : ι → Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier}
    {L' : κ → Skein.FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier}
    {K' : κ → Skein.FramedLink (𝓡∂ (2 + 1)) N'.toBordismB.carrier} {v : Matrix ι ι ℂ}
    {v' : Matrix κ κ ℂ} (hL : Function.Injective L) (hL' : Function.Injective L')
    (hv : ∀ i k, IsGluedValue p A M (L i) N (K k) (v i k))
    (hv' : ∀ i k, IsGluedValue p A M' (L' i) N' (K' k) (v' i k)) (hdet : v.det ≠ 0)
    (hdet' : v'.det ≠ 0) :
    ∃ Λ : ι × κ → Skein.FramedLink (𝓡∂ (2 + 1)) (M.sum M').toBordismB.carrier,
      (∀ i, (Λ i : Set (M.sum M').toBordismB.carrier) =
        Sum.inl '' (L i.1 : Set M.toBordismB.carrier) ∪
          Sum.inr '' (L' i.2 : Set M'.toBordismB.carrier)) ∧
      LinearIndependent ℂ fun i => StateSpace.mk p A (M.sum M') (Λ i) := by
  have hunion : ∀ {R₁ R₂ R₁' R₂' : ExtendedSurface} (W : ExtendedBordismB R₁ R₂)
      (W' : ExtendedBordismB R₁' R₂') (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier)
      (Λ' : Skein.FramedLink (𝓡∂ (2 + 1)) W'.toBordismB.carrier),
      ∃ Λ'' : Skein.FramedLink (𝓡∂ (2 + 1)) (W.sum W').toBordismB.carrier,
        (Λ'' : Set (W.sum W').toBordismB.carrier) =
          Sum.inl '' (Λ : Set W.toBordismB.carrier) ∪
            Sum.inr '' (Λ' : Set W'.toBordismB.carrier) := fun W W' Λ Λ' =>
    Skein.FramedLink.exists_coe_eq_image_union_image
      (o := W.toBordismB.orientation) (o₂ := W'.toBordismB.orientation)
      (o' := W.toBordismB.orientation.sum W'.toBordismB.orientation) ContMDiff.inl
      Sum.inl_injective (Manifold.Orientation.preserves_inl _ _) ContMDiff.inr Sum.inr_injective
      (Manifold.Orientation.preserves_inr _ _) isCompl_range_inl_range_inr.disjoint Λ Λ'
  choose Λ hΛ using fun i : ι × κ => hunion M M' (L i.1) (L' i.2)
  choose Ω hΩ using fun i : ι × κ => hunion N N' (K i.1) (K' i.2)
  obtain ⟨u, hu, huv⟩ := exists_isGluedValue_sum hκ M N M' N'
  refine ⟨Λ, hΛ, linearIndependent_mk_of_det_ne_zero (N := N.sum N') (K := Ω)
    (v := u • (v ⊗ₖ v')) (fun i k h => ?_) (fun i k => ?_) ?_⟩
  · have h' := congrArg (fun Z : Skein.FramedLink (𝓡∂ (2 + 1)) (M.sum M').toBordismB.carrier =>
      (Z : Set (M.sum M').toBordismB.carrier)) h
    simp only [hΛ] at h'
    refine Prod.ext (hL (SetLike.coe_injective ?_)) (hL' (SetLike.coe_injective ?_))
    · simpa [preimage_image_eq _ Sum.inl_injective] using congrArg (Sum.inl ⁻¹' ·) h'
    · simpa [preimage_image_eq _ Sum.inr_injective] using congrArg (Sum.inr ⁻¹' ·) h'
  · exact huv _ _ _ _ _ _ _ _ (hΛ i) (hΩ k) (hv i.1 k.1) (hv' i.2 k.2)
  · rw [Matrix.det_smul, Matrix.det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ hu)
      (mul_ne_zero (pow_ne_zero _ hdet) (pow_ne_zero _ hdet'))

end Supplements
