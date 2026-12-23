/-
The double of a compact manifold along its boundary, with the collar of the seam.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Reflection
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree

/-!
# The double of a manifold along its boundary

Two copies of a compact manifold glued along the boundary make a closed manifold with a fold and a
flip, and the collar of the boundary in the two copies is a collar of the seam that the flip turns
round.  The double is path connected if the manifold is and has a boundary.

## Main results

* `LowDimensionalTopology.exists_doubling`.
* `LowDimensionalTopology.Doubling.pathConnectedSpace`.
-/

open Set Topology
open scoped unitInterval Manifold
open Canon (manifoldBoundary TwoSidedCut IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology

variable {X : Type} [TopologicalSpace X]

/-- Two copies glued along a closed set make a double. -/
theorem exists_doubling_of_isClosed {B : Set X} (hB : IsClosed B) :
    ∃ (M : Type) (_ : TopologicalSpace M) (D : Doubling X M), D.seam = B ∧
      IsClosedEmbedding (D.copy false) ∧ IsClosedEmbedding (D.copy true) := by
  obtain ⟨h₁, h₂, -, -⟩ := GluedCopies.isGlued_quotient hB
  refine ⟨Quotient (GluedCopies.setoid B), inferInstance,
    { fold := ⟨Quotient.lift (Sum.elim id id) ?_, ?_⟩
      copy := fun b => if b then ⟨_, h₂.continuous⟩ else ⟨_, h₁.continuous⟩
      flip := ⟨Quotient.lift (fun a => Quotient.mk (GluedCopies.setoid B) a.swap) ?_, ?_⟩
      seam := B
      fold_copy := ?_
      flip_copy := ?_
      exists_copy := ?_
      copy_eq_iff := ?_ }, rfl, h₁, h₂⟩
  · exact fun a b h => h.elim (fun h => h ▸ rfl) fun h => h.1
  · exact Continuous.quotient_lift (continuous_sumElim.2 ⟨continuous_id, continuous_id⟩) _
  · rintro a b (rfl | h)
    · rfl
    refine Quotient.sound (Or.inr ?_)
    cases a <;> cases b <;> exact h
  · exact Continuous.quotient_lift (continuous_quotient_mk'.comp
      (continuous_sumElim.2 ⟨continuous_inr, continuous_inl⟩ : Continuous Sum.swap)) _
  · intro b x
    cases b <;> rfl
  · intro b x
    cases b <;> rfl
  · intro y
    obtain ⟨x | x, rfl⟩ := Quotient.mk_surjective y
    exacts [⟨false, x, rfl⟩, ⟨true, x, rfl⟩]
  · intro x
    exact GluedCopies.mk_inl_eq_mk_inr_iff.trans (and_iff_right rfl)

namespace Doubling

variable {M : Type} [TopologicalSpace M] (D : Doubling X M)

/-- The copies cover. -/
theorem range_copy_union : range (D.copy false) ∪ range (D.copy true) = univ :=
  eq_univ_of_forall fun y => by
    obtain ⟨b, x, rfl⟩ := D.exists_copy y
    cases b
    exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]

/-- Copies of two points agree only at one point of the seam. -/
theorem copy_false_eq_copy_true_iff (x y : X) :
    D.copy false x = D.copy true y ↔ x = y ∧ x ∈ D.seam := by
  refine ⟨fun h => ?_, fun ⟨e, hx⟩ => e ▸ (D.copy_eq_iff x).2 hx⟩
  obtain rfl : x = y := by simpa [D.fold_copy] using congrArg D.fold h
  exact ⟨rfl, (D.copy_eq_iff x).1 h⟩

/-- A double of a path connected space with a seam is path connected. -/
theorem pathConnectedSpace [PathConnectedSpace X] (h : D.seam.Nonempty) :
    PathConnectedSpace M := by
  obtain ⟨a, ha⟩ := h
  refine ⟨⟨D.copy false a⟩, fun y z => ?_⟩
  have hj : ∀ y, Joined (D.copy false a) y := fun y => by
    obtain ⟨b, x, rfl⟩ := D.exists_copy y
    obtain ⟨γ⟩ := PathConnectedSpace.joined a x
    exact ⟨(γ.map (D.copy b).continuous).cast (D.copy_seam ha false b) rfl⟩
  exact (hj y).symm.trans (hj z)

/-- A collar of the seam in both copies is a collar that the flip turns round. -/
theorem exists_flipCollar [CompactSpace X] [T2Space M] (h₁ : IsClosedEmbedding (D.copy false))
    (h₂ : IsClosedEmbedding (D.copy true)) (hB : IsClosed D.seam) (k : C(D.seam × I, X))
    (hk : IsClosedEmbedding k) (hk0 : ∀ y, k (y, 0) = y)
    (hks : ∀ y t, k (y, t) ∈ D.seam → t = 0) (hop : IsOpen (k '' {p | (p.2 : ℝ) < 1})) :
    ∃ C : TwoSidedCut M, C.surface = D.copy false '' D.seam ∧
      ∀ s t, D.flip (C.collar (s, t)) = C.collar (s, -t) := by
  have : CompactSpace D.seam := isCompact_iff_compactSpace.1 hB.isCompact
  let c : D.seam × Icc (-1 : ℝ) 1 → M := fun p =>
    if (p.2 : ℝ) ≤ 0 then D.copy false (k (p.1, projIcc 0 1 zero_le_one (-p.2)))
    else D.copy true (k (p.1, projIcc 0 1 zero_le_one p.2))
  have hzero : ∀ y : D.seam, k (y, ⟨0, left_mem_Icc.2 zero_le_one⟩) ∈ D.seam :=
    fun y => (hk0 y).symm ▸ y.2
  have hc : Continuous c := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const fun p hp => ?_
    · exact (D.copy false).continuous.comp (k.continuous.comp
        (continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop))))
    · exact (D.copy true).continuous.comp (k.continuous.comp
        (continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop))))
    · rw [hp, neg_zero, projIcc_left]
      exact D.copy_seam (hzero p.1) _ _
  have hlow : ∀ p : D.seam × Icc (-1 : ℝ) 1, (p.2 : ℝ) ≤ 0 →
      c p = D.copy false (k (p.1, projIcc 0 1 zero_le_one (-p.2))) := fun p hp => if_pos hp
  have hhigh : ∀ p : D.seam × Icc (-1 : ℝ) 1, 0 ≤ (p.2 : ℝ) →
      c p = D.copy true (k (p.1, projIcc 0 1 zero_le_one p.2)) := fun p hp => by
    rcases hp.eq_or_lt with h | h
    · rw [hlow p h.ge, ← h, neg_zero, projIcc_left]
      exact D.copy_seam (hzero p.1) _ _
    · exact if_neg h.not_ge
  have hinj : Function.Injective c := by
    rintro ⟨y, u, hu⟩ ⟨z, v, hv⟩ h
    have hsplit : ∀ {y z : D.seam} {u v : Icc (-1 : ℝ) 1}, (u : ℝ) ≤ 0 → 0 ≤ (v : ℝ) →
        c (y, u) = c (z, v) → (y, u) = (z, v) := by
      intro y z u v hu hv h
      rw [hlow _ hu, hhigh _ hv, D.copy_false_eq_copy_true_iff] at h
      obtain ⟨h1, h2⟩ := h
      have h3 := hks _ _ h2
      have h4 := hk.injective h1
      simp only [Prod.mk.injEq] at h4
      have hu' : -(u : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [u.2.1]⟩
      have hv' : (v : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hv, v.2.2⟩
      have h5 := congrArg Subtype.val (h4.2.symm.trans h3)
      have h6 := congrArg Subtype.val h3
      rw [projIcc_of_mem _ hv'] at h5
      rw [projIcc_of_mem _ hu'] at h6
      refine Prod.ext h4.1 (Subtype.ext ?_)
      show (u : ℝ) = v
      simp only [Icc.coe_zero] at h5 h6
      linarith
    rcases le_total u 0 with hu0 | hu0 <;> rcases le_total v 0 with hv0 | hv0
    · rw [hlow _ hu0, hlow _ hv0] at h
      have h4 := hk.injective (h₁.injective h)
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h4
      have e3 := congrArg Subtype.val e2
      simp only at e3
      rw [projIcc_of_mem _ ⟨neg_nonneg.2 hu0, neg_le.1 hu.1⟩,
        projIcc_of_mem _ ⟨neg_nonneg.2 hv0, neg_le.1 hv.1⟩] at e3
      exact Prod.ext e1 (Subtype.ext (neg_injective e3))
    · exact hsplit hu0 hv0 h
    · exact (hsplit hv0 hu0 h.symm).symm
    · rw [hhigh _ hu0, hhigh _ hv0] at h
      have h4 := hk.injective (h₂.injective h)
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h4
      have e3 := congrArg Subtype.val e2
      simp only at e3
      rw [projIcc_of_mem _ ⟨hu0, hu.2⟩, projIcc_of_mem _ ⟨hv0, hv.2⟩] at e3
      exact Prod.ext e1 (Subtype.ext e3)
  have hce : IsClosedEmbedding c := hc.isClosedEmbedding hinj
  let e : ℝ → Icc (-1 : ℝ) 1 := fun t =>
    ⟨orderIsoIooNegOneOne ℝ t, Ioo_subset_Icc_self (orderIsoIooNegOneOne ℝ t).2⟩
  have he : IsEmbedding e := (IsEmbedding.subtypeVal.comp
    (orderIsoIooNegOneOne ℝ).toHomeomorph.isEmbedding).codRestrict _ _
  have hval : ∀ t : ℝ, ((e t : Icc (-1 : ℝ) 1) : ℝ) = t / (1 + |t|) := fun t => by
    show ((orderIsoIooNegOneOne ℝ t : Ioo (-1 : ℝ) 1) : ℝ) = _
    rw [orderIsoIooNegOneOne]
    rfl
  let toSeam : D.copy false '' D.seam → D.seam := fun s => ⟨D.fold s.1, by
    obtain ⟨_, x, hx, rfl⟩ := s
    rwa [D.fold_copy]⟩
  have hts : IsEmbedding toSeam := IsEmbedding.of_comp (by fun_prop)
    ((D.copy false).continuous.comp continuous_subtype_val) (by
      convert IsEmbedding.subtypeVal (p := (· ∈ D.copy false '' D.seam)) using 1
      funext ⟨_, x, hx, rfl⟩
      simp [toSeam, D.fold_copy])
  let col : (D.copy false '' D.seam) × ℝ → M := fun p => c (toSeam p.1, e p.2)
  have hrange : range col = D.copy false '' (k '' {p | (p.2 : ℝ) < 1}) ∪
      D.copy true '' (k '' {p | (p.2 : ℝ) < 1}) := by
    ext y
    constructor
    · rintro ⟨⟨s, t⟩, rfl⟩
      have ht := (orderIsoIooNegOneOne ℝ t).2
      rcases le_total (e t : ℝ) 0 with h | h
      · refine Or.inl ⟨_, ⟨(toSeam s, projIcc 0 1 zero_le_one (-(e t : ℝ))), ?_, rfl⟩,
          (hlow (toSeam s, e t) h).symm⟩
        show ((projIcc 0 1 zero_le_one (-(e t : ℝ)) : I) : ℝ) < 1
        rw [projIcc_of_mem _ ⟨neg_nonneg.2 h, by linarith [ht.1, hval t]⟩]
        exact neg_lt.1 ht.1
      · refine Or.inr ⟨_, ⟨(toSeam s, projIcc 0 1 zero_le_one (e t : ℝ)), ?_, rfl⟩,
          (hhigh (toSeam s, e t) h).symm⟩
        show ((projIcc 0 1 zero_le_one (e t : ℝ) : I) : ℝ) < 1
        rw [projIcc_of_mem _ ⟨h, (e t).2.2⟩]
        exact ht.2
    · have hs : ∀ y : D.seam, toSeam ⟨D.copy false y, mem_image_of_mem _ y.2⟩ = y := fun y =>
        Subtype.ext (D.fold_copy _ _)
      rintro (⟨_, ⟨⟨y, τ⟩, hτ, rfl⟩, rfl⟩ | ⟨_, ⟨⟨y, τ⟩, hτ, rfl⟩, rfl⟩)
      · obtain ⟨t, ht⟩ := (orderIsoIooNegOneOne ℝ).surjective
          ⟨-(τ : ℝ), neg_lt_neg hτ, lt_of_le_of_lt (neg_nonpos.2 τ.2.1) one_pos⟩
        have het : (e t : ℝ) = -(τ : ℝ) := congrArg Subtype.val ht
        refine ⟨(⟨D.copy false y, mem_image_of_mem _ y.2⟩, t), ?_⟩
        show c (toSeam _, e t) = _
        rw [hs, hlow (y, e t) (het.trans_le (neg_nonpos.2 τ.2.1)), het, neg_neg, projIcc_val]
      · obtain ⟨t, ht⟩ := (orderIsoIooNegOneOne ℝ).surjective
          ⟨(τ : ℝ), lt_of_lt_of_le (by norm_num) τ.2.1, hτ⟩
        have het : (e t : ℝ) = (τ : ℝ) := congrArg Subtype.val ht
        refine ⟨(⟨D.copy false y, mem_image_of_mem _ y.2⟩, t), ?_⟩
        show c (toSeam _, e t) = _
        rw [hs, hhigh (y, e t) (het.symm ▸ τ.2.1), het, projIcc_val]
  refine ⟨⟨D.copy false '' D.seam, col, hB.isCompact.image (D.copy false).continuous,
    ⟨hce.isEmbedding.comp (hts.prodMap he), hrange ▸ GluedCopies.isOpen_image_union_image h₁ h₂
      D.range_copy_union (fun x y h => ((D.copy_false_eq_copy_true_iff x y).1 h).1) hop⟩, ?_⟩,
    rfl, ?_⟩
  · rintro ⟨_, x, hx, rfl⟩
    have h0 : (e 0 : ℝ) = 0 := by rw [hval]; simp
    show c (_, e 0) = D.copy false x
    rw [hlow _ h0.le, h0, neg_zero, projIcc_left]
    exact congrArg (D.copy false) ((hk0 _).trans (D.fold_copy _ _))
  · intro s t
    have hneg : (e (-t) : ℝ) = -(e t : ℝ) := by rw [hval, hval, abs_neg, neg_div]
    show D.flip (c (toSeam s, e t)) = c (toSeam s, e (-t))
    rcases le_total (e t : ℝ) 0 with h | h
    · rw [hlow (_, e t) h, D.flip_copy, hhigh (_, e (-t)) (hneg.symm ▸ neg_nonneg.2 h), hneg]
      rfl
    · rw [hhigh (_, e t) h, D.flip_copy, hlow (_, e (-t)) (hneg.symm ▸ neg_nonpos.2 h), hneg,
        neg_neg]
      rfl

end Doubling

/-- **The double of a compact manifold along its boundary**, with the collar of the seam. -/
theorem exists_doubling [CompactSpace X] (hX : IsTopologicalManifoldWithBoundary 3 X) :
    ∃ (M : Type) (_ : TopologicalSpace M) (D : Doubling X M) (C : TwoSidedCut M),
      TopManifold.IsClosedManifold 3 M ∧ D.seam = manifoldBoundary 3 X ∧
      C.surface = D.copy false '' D.seam ∧
      (∀ s t, D.flip (C.collar (s, t)) = C.collar (s, -t)) ∧
      ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
        l.Homotopic (Path.refl a) := by
  have hT := TopManifold.IsTopologicalManifold.ofOther hX
  have hb := TopManifold.boundary_eq_other_of_other hX
  have hcl : IsClosed (TopManifold.boundary 3 X) :=
    TopManifold.isClosed_boundary_of_forall_exists_chart hT.exists_halfSpace_chart
  obtain ⟨M, _, D, hD, h₁, h₂⟩ := exists_doubling_of_isClosed hcl
  have hM : TopManifold.IsClosedManifold 3 M := TopManifold.isClosedManifold_of_glued hT h₁ h₂
    D.range_copy_union fun x y => (D.copy_false_eq_copy_true_iff x y).trans (by rw [hD])
  have := hM.2.1
  obtain ⟨k, hk, hk0, hks, hop⟩ : ∃ k : C(D.seam × I, X), IsClosedEmbedding k ∧
      (∀ y, k (y, 0) = y) ∧ (∀ y t, k (y, t) ∈ D.seam → t = 0) ∧
      IsOpen (k '' {p | (p.2 : ℝ) < 1}) := by
    rw [hD]
    exact TopManifold.exists_boundaryCollar hT
  obtain ⟨C, hC, hflip⟩ := D.exists_flipCollar h₁ h₂ (hD ▸ hcl) k hk hk0 hks hop
  let := hM.chartedSpace
  exact ⟨M, inferInstance, D, C, hM, hD.trans hb, hC, hflip,
    Canon.exists_nhds_loops_nullhomotopic_of_model 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟩

end LowDimensionalTopology

end
