import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientIso
import Canon.Other.Proofs.Lemmas.Manifold.PushInterior
import Canon.Other.Proofs.Lemmas.Manifold.SlopeHomotopy
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusp

/-!
# A slope has only one length

In embedded cusp neighbourhoods two elements representing a slope are conjugate, or conjugate to
each other's inverse, by an element that keeps the horoball: a free homotopy of their loops is
pushed off the boundary of the manifold and lifted to hyperbolic space. So the length of the slope
is unique.

## Main results

* `Canon.IsEmbeddedCuspNeighborhoods.isOpen_cuspRegion`
* `Canon.IsSlopeLength.eq`
-/

noncomputable section

open Topology Set
open scoped MatrixGroups unitInterval

namespace Canon

open UpperHalfSpace3

variable {ι M : Type*} [TopologicalSpace M] {U : Set M}
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {e : ι → Torus → M}
  {φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {B : ι → Set UpperHalfSpace3}

/-- Horoballs are open. -/
theorem UpperHalfSpace3.IsHoroball.isOpen {s : Set UpperHalfSpace3} (hs : IsHoroball s) :
    IsOpen s := by
  obtain ⟨g, h, -, rfl⟩ := hs
  exact (Homeomorph.smul g).isOpenMap _ (isOpen_lt continuous_const continuous_height)

/-- A horoball has a horosphere. -/
theorem UpperHalfSpace3.IsHoroball.frontier_nonempty {s : Set UpperHalfSpace3}
    (hs : IsHoroball s) : (frontier s).Nonempty := by
  obtain ⟨g, h, hh, rfl⟩ := hs
  refine nonempty_frontier_iff.2 ⟨⟨_, ⟨0, h + 1, by linarith⟩, by simp, rfl⟩,
    (ne_univ_iff_exists_notMem _).2 ⟨g • ⟨0, h, hh⟩, ?_⟩⟩
  rintro ⟨p, hp, he⟩
  rw [show p = ⟨0, h, hh⟩ from MulAction.injective g he] at hp
  exact lt_irrefl h hp

/-- The condition on a loop to lie in a set. -/
private def IsLoopIn (V : Set M) (f : C(I, M)) : Prop := f 0 = f 1 ∧ ∀ t, f t ∈ V

/-- A periodic square in a set is a homotopy of loops in it. -/
private theorem homotopicWith_of_square {V : Set M} {f g : C(I, M)} (H : C(I × I, M))
    (hloop : ∀ u, H (u, 0) = H (u, 1)) (hV : ∀ x, H x ∈ V) (h0 : ∀ t, H (0, t) = f t)
    (h1 : ∀ t, H (1, t) = g t) : f.HomotopicWith g (IsLoopIn V) :=
  ⟨{ toContinuousMap := H, map_zero_left := h0, map_one_left := h1,
     prop' := fun u => ⟨hloop u, fun _ => hV _⟩ }⟩

namespace IsEmbeddedCuspNeighborhoods

variable (h : IsEmbeddedCuspNeighborhoods e φ B) {i : ι}

/-- The projection of a path in hyperbolic space to `M`. -/
private def project (φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (w : C(I, UpperHalfSpace3)) : C(I, M) :=
  ⟨fun t => φ.symm (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (w t)),
    continuous_subtype_val.comp
      (φ.symm.continuous.comp (continuous_quotient_mk'.comp w.continuous))⟩

include h in
/-- The region of a cusp is open. -/
theorem isOpen_cuspRegion (i : ι) : IsOpen (cuspRegion e φ B i) := by
  have := h.isUniformizingGroup.properlyDiscontinuous
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  rcases hx with hx | hx
  · exact mem_nhdsSet_iff_forall.1 (h.mem_nhdsSet i) x hx
  · refine Filter.mem_of_superset (IsOpen.mem_nhds ?_ hx) subset_union_right
    have hU : IsOpen U := h.eq_manifoldInterior ▸ isOpen_manifoldInterior
    exact hU.isOpenMap_subtype_val _
      ((isOpenMap_quotient_mk'_mul _ (h.isHoroball i).isOpen).preimage φ.continuous)

include h in
/-- Two paths in a horoball whose projections are freely homotopic loops in the cusp region come
from translations that are conjugate by a symmetry of the horoball. -/
private theorem exists_conj_of_homotopicWith {w w' : C(I, UpperHalfSpace3)} {γ γ' : Γ}
    (hwB : ∀ t, w t ∈ B i) (hw : w 1 = γ • w 0) (hw'B : ∀ t, w' t ∈ B i)
    (hw' : w' 1 = γ' • w' 0)
    (hhom : (project φ w).HomotopicWith (project φ w')
      fun f => f 0 = f 1 ∧ ∀ t, f t ∈ cuspRegion e φ B i) :
    ∃ δ : Γ, (fun p => δ • p) '' B i = B i ∧ γ * δ = δ * γ' := by
  have hpd := h.isUniformizingGroup.properlyDiscontinuous
  set V := cuspRegion e φ B i
  set mk : UpperHalfSpace3 → MulAction.orbitRel.Quotient Γ UpperHalfSpace3 :=
    Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 h.isUniformizingGroup.eq_one_of_smul_eq
  have cov : IsCoveringMap mk := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Γ) (E := UpperHalfSpace3)).isCoveringMap
  have hmk : ∀ (δ : Γ) p, mk (δ • p) = mk p := fun δ p =>
    Quotient.sound' (MulAction.orbitRel_apply.2 ⟨δ, rfl⟩)
  -- the homotopy is pushed into the interior
  obtain ⟨A⟩ := hhom
  obtain ⟨F, hF0, hFV, hFint, hFK⟩ := h.isManifold.exists_push_into_interior
    (h.isOpen_cuspRegion i) (isCompact_range A.continuous) (by
      rintro _ ⟨x, rfl⟩
      exact (A.prop x.1).2 x.2)
  set W := V ∩ manifoldInterior 3 M
  have hends : ∀ v : C(I, UpperHalfSpace3), ∀ (η : Γ), (∀ t, v t ∈ B i) → v 1 = η • v 0 →
      (project φ v).HomotopicWith ⟨fun t => F (1, project φ v t), by fun_prop⟩ (IsLoopIn W) := by
    intro v η hv hv1
    refine homotopicWith_of_square ⟨fun x => F (x.1, project φ v x.2), by fun_prop⟩
      (fun u => ?_) (fun x => ?_) (fun t => hF0 _) fun t => rfl
    · show F (u, project φ v 0) = F (u, project φ v 1)
      simp only [project, ContinuousMap.coe_mk, hv1]
      rw [show Quotient.mk _ (η • v 0) = Quotient.mk _ (v 0) from hmk η (v 0)]
    · have hint : project φ v x.2 ∈ manifoldInterior 3 M :=
        h.eq_manifoldInterior ▸ (φ.symm _).2
      refine ⟨hFV _ _ (Or.inr ⟨φ.symm (mk (v x.2)), ⟨v x.2, hv _, ?_⟩, rfl⟩), hFint _ _ hint⟩
      exact (φ.apply_symm_apply _).symm
  have hmid : ContinuousMap.HomotopicWith
      ⟨fun t => F (1, project φ w t), by fun_prop⟩ ⟨fun t => F (1, project φ w' t), by fun_prop⟩
      (IsLoopIn W) := by
    refine homotopicWith_of_square ⟨fun x => F (1, A x), by fun_prop⟩
      (fun u => congrArg (fun y => F (1, y)) (A.prop u).1)
      (fun x => ⟨hFV _ _ ((A.prop x.1).2 x.2), hFK _ ⟨x, rfl⟩⟩)
      (fun t => by simp) fun t => by simp
  obtain ⟨A'⟩ := ((hends w γ hwB hw).trans hmid).trans (hends w' γ' hw'B hw').symm
  -- and lifted
  have hA' : ∀ x, A' x ∈ U := fun x => h.eq_manifoldInterior ▸ ((A'.prop x.1).2 x.2).2
  let P : C(I × I, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨fun x => φ ⟨A' x, hA' x⟩, by fun_prop⟩
  have hP0 : ∀ t, P (0, t) = mk (w t) := fun t => by
    show φ ⟨A' (0, t), hA' _⟩ = _
    rw [← φ.apply_symm_apply (mk (w t))]
    exact congrArg φ (Subtype.ext (A'.apply_zero t))
  have hP1 : ∀ t, P (1, t) = mk (w' t) := fun t => by
    show φ ⟨A' (1, t), hA' _⟩ = _
    rw [← φ.apply_symm_apply (mk (w' t))]
    exact congrArg φ (Subtype.ext (A'.apply_one t))
  let L := cov.liftHomotopy P w hP0
  have hL : ∀ x, mk (L x) = P x := fun x => congr_fun (cov.liftHomotopy_lifts P w hP0) x
  have hL0 : ∀ t, L (0, t) = w t := cov.liftHomotopy_zero P w hP0
  have hside : ∀ u, L (u, 1) = γ • L (u, 0) := fun u =>
    congr_fun (cov.eq_of_comp_eq (g₁ := fun u => L (u, 1)) (g₂ := fun u => γ • L (u, 0))
      (L.continuous.comp (by fun_prop))
      ((continuous_const_smul γ).comp (L.continuous.comp (by fun_prop)))
      (funext fun u => by
        show mk _ = mk _
        rw [hmk, hL, hL]
        exact congrArg φ (Subtype.ext (A'.prop u).1.symm))
      0 (by show L (0, 1) = γ • L (0, 0); rw [hL0, hL0, hw])) u
  obtain ⟨δ, hδ⟩ : ∃ δ : Γ, δ • w' 0 = L (1, 0) :=
    Quotient.exact ((hL (1, 0)).trans (hP1 0))
  have hfin : ∀ t, L (1, t) = δ • w' t := fun t =>
    congr_fun (cov.eq_of_comp_eq (g₁ := fun t => L (1, t)) (g₂ := fun t => δ • w' t)
      (L.continuous.comp (by fun_prop)) ((continuous_const_smul δ).comp w'.continuous)
      (funext fun t => by show mk _ = mk _; rw [hmk, hL, hP1])
      0 hδ.symm) t
  refine ⟨δ, ?_, h.isUniformizingGroup.eq_of_smul_eq (p := w' 0) ?_⟩
  · -- the lift stays in the horoball
    have hcover : ∀ u, ∃ η : Γ, L (u, 0) ∈ (fun p => η • p) '' B i := fun u => by
      obtain ⟨hV, hint⟩ := (A'.prop u).2 0
      rcases hV with hr | ⟨y, ⟨b, hb, hy⟩, hyx⟩
      · exact absurd hint (h.iUnion_range.subset (mem_iUnion.2 ⟨i, hr⟩))
      · obtain ⟨η, hη⟩ : ∃ η : Γ, η • b = L (u, 0) := Quotient.exact ((hL (u, 0)).trans
          ((congrArg φ (show (⟨A' (u, 0), hA' _⟩ : U) = y from Subtype.ext hyx.symm)).trans
            hy.symm))
        exact ⟨η, b, hb, hη⟩
    let S := {u | L (u, 0) ∈ B i}
    have hop : ∀ η : Γ, IsOpen {u : I | L (u, 0) ∈ (fun p => η • p) '' B i} := fun η =>
      ((Homeomorph.smul η).isOpenMap _ (h.isHoroball i).isOpen).preimage
        (L.continuous.comp (continuous_id.prodMk continuous_const))
    have hS : IsClopen S := by
      refine ⟨⟨?_⟩, (h.isHoroball i).isOpen.preimage
        (L.continuous.comp (continuous_id.prodMk continuous_const))⟩
      rw [show Sᶜ = ⋃ η ∈ {η : Γ | (fun p => η • p) '' B i ≠ B i},
        {u | L (u, 0) ∈ (fun p => η • p) '' B i} from ?_]
      · exact isOpen_biUnion fun η _ => hop η
      ext u
      refine ⟨fun hu => ?_, fun hu hS => ?_⟩
      · obtain ⟨η, hη⟩ := hcover u
        exact mem_iUnion₂.2 ⟨η, fun he => hu (he.subset hη), hη⟩
      · obtain ⟨η, hne, hη⟩ := mem_iUnion₂.1 hu
        exact hne (h.eq_of_inter_nonempty i i η ⟨_, hη, hS⟩).2
    have hLB : L (1, 0) ∈ B i :=
      (hS.eq_univ ⟨0, show L (0, 0) ∈ B i from hL0 0 ▸ hwB 0⟩).ge (mem_univ 1)
    exact (h.eq_of_inter_nonempty i i δ ⟨_, ⟨_, hw'B 0, hδ⟩, hLB⟩).2
  · rw [mul_smul, mul_smul, ← hw', ← hfin 1, hside 1, hfin 0]

end IsEmbeddedCuspNeighborhoods

/-- A slope has at most one length. -/
theorem IsSlopeLength.eq {i : ι} {s : Slope} {L L' : ℝ} (hL : IsSlopeLength e φ B i s L)
    (hL' : IsSlopeLength e φ B i s L') : L = L' := by
  obtain ⟨h, γ, ⟨c, w, H, hc, hs, hwB, hw, hH, hloop, h0, h1⟩, hd⟩ := hL
  obtain ⟨-, γ', ⟨c', w', H', hc', hs', hw'B, hw', hH', hloop', h0', h1'⟩, hd'⟩ := hL'
  obtain ⟨T, hT, hT0, hT1⟩ := hs.exists_free_homotopy hc hc' hs'
  have he : Continuous (e i) := h.isEmbedding.continuous.comp (continuous_sigmaMk (i := i))
  let core (f : C(I, Torus)) : C(I, M) := ⟨fun t => e i (f t), he.comp f.continuous⟩
  have hhead := homotopicWith_of_square H hloop hH
    (f := core ⟨fun t => c (Circle.exp (2 * Real.pi * t)), by fun_prop⟩)
    (g := IsEmbeddedCuspNeighborhoods.project φ w) h0 h1
  have hback : γ'⁻¹ • w' 1 = w' 0 := by rw [hw', inv_smul_smul]
  obtain ⟨v, η, hv, hv1, hη, hhom⟩ : ∃ (v : C(I, UpperHalfSpace3)) (η : Γ),
      (∀ t, v t ∈ B i) ∧ v 1 = η • v 0 ∧ (η = γ' ∨ η = γ'⁻¹) ∧
      (IsEmbeddedCuspNeighborhoods.project φ w).HomotopicWith
        (IsEmbeddedCuspNeighborhoods.project φ v) (IsLoopIn (cuspRegion e φ B i)) := by
    have htorus : ∀ f : C(I, Torus), (∀ t, T (1, t) = f t) →
        (IsEmbeddedCuspNeighborhoods.project φ w).HomotopicWith (core f)
          (IsLoopIn (cuspRegion e φ B i)) := fun f hf =>
      hhead.symm.trans (homotopicWith_of_square ⟨fun x => e i (T x), he.comp T.continuous⟩
        (fun u => congrArg (e i) (hT u)) (fun x => Or.inl ⟨_, rfl⟩)
        (fun t => congrArg (e i) (hT0 t)) fun t => congrArg (e i) (hf t))
    rcases hT1 with hT1 | hT1
    · exact ⟨w', γ', hw'B, hw', Or.inl rfl,
        (htorus ⟨fun t => c' (Circle.exp (2 * Real.pi * t)), by fun_prop⟩ hT1).trans
          (homotopicWith_of_square H' hloop' hH' h0' h1')⟩
    · refine ⟨w'.comp ⟨σ, unitInterval.continuous_symm⟩, γ'⁻¹, fun t => hw'B _, ?_, Or.inr rfl,
        (htorus ⟨fun t => c' (Circle.exp (2 * Real.pi * σ t)), by fun_prop⟩ hT1).trans
          (homotopicWith_of_square ⟨fun x => H' (x.1, σ x.2), by fun_prop⟩
            (fun u => by simpa using (hloop' u).symm) (fun x => hH' _) (fun t => h0' _)
            fun t => h1' _)⟩
      simpa using hback.symm
  obtain ⟨δ, hδB, hconj⟩ := h.exists_conj_of_homotopicWith hwB hw hv hv1 hhom
  obtain ⟨q, hq⟩ := (h.isHoroball i).frontier_nonempty
  have hmove : ∀ η : Γ, (fun p => η • p) '' B i = B i → ∀ p ∈ frontier (B i),
      η • p ∈ frontier (B i) := fun η hηB p hp => by
    rw [← hηB]
    exact ((Homeomorph.smul η).image_frontier (B i)).subset (mem_image_of_mem _ hp)
  have hd1 := hd _ (hmove δ hδB q hq)
  rw [← mul_smul, hconj, mul_smul] at hd1
  have hdist : horosphericalDist (δ • q) (δ • (η • q)) = horosphericalDist q (η • q) := by
    rw [horosphericalDist, horosphericalDist,
      show dist (δ • q) (δ • (η • q)) = dist q (η • q) from δ.1.isometry.dist_eq _ _]
  rw [hdist] at hd1
  rcases hη with rfl | rfl
  · rw [← hd1, hd' q hq]
  · have hγB : (fun p => γ'⁻¹ • p) '' B i = B i :=
      (h.eq_of_inter_nonempty i i γ'⁻¹ ⟨_, ⟨_, hw'B 1, hback⟩, hw'B 0⟩).2
    have := hd' _ (hmove _ hγB q hq)
    rw [smul_inv_smul, horosphericalDist, dist_comm, ← horosphericalDist] at this
    rw [← hd1, this]

end Canon

end
