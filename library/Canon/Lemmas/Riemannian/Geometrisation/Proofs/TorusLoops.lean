/-
Loops outside a tube bounded by a carried torus.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Exchange
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.CompactPiece
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.LoopImages

/-!
# Loops outside a tube bounded by a carried torus

Let a collared torus in a 3-manifold have a complement whose fundamental groups have abelian
subgroups of finite index.  For each compact set there is a larger one such that, whenever a
neighbourhood of the larger one is carried into another manifold and a tube there is bounded by the
carried torus, the carried set has amenable image outside the tube
(`Geometrisation.exists_compact_torus_loops`).

Route: exactly one side of the collar goes outside the tube; pushing along it deforms the part of
the carried set outside the tube to the image of a compact subset of the complement of the torus.

## Main results

* `Geometrisation.HasAmenableImage.of_homotopy`: amenable images are kept by homotopies.
* `Geometrisation.exists_collar_side`: one side of a collar of the boundary torus lies outside.
* `Geometrisation.exists_compact_torus_loops`: the amenable image outside the tube.
-/

noncomputable section

open Set Function Topology
open SingularSubdivision (HasInvariantMean)
open Canon (SolidTorus IsTube knotExterior)

namespace Geometrisation

/-- An amenable image is kept by homotopies. -/
theorem HasAmenableImage.of_homotopy {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f g : C(A, B)} (H : f.Homotopy g) (h : HasAmenableImage g) : HasAmenableImage f := fun u => by
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt u)
  have he : ∀ a : (FundamentalGroup.map f u).range, e a.1 ∈ (FundamentalGroup.map g u).range := by
    rintro ⟨_, a, rfl⟩
    induction a using Path.Homotopic.Quotient.ind with | mk γ => ?_
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ), ?_⟩
    have key : Path.Homotopic.Quotient.mk ((γ.map f.continuous).trans (H.evalAt u)) =
        Path.Homotopic.Quotient.mk ((H.evalAt u).trans (γ.map g.continuous)) :=
      Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H γ)
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at key
    show _ = e _
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
    show Path.Homotopic.Quotient.mk (γ.map g.continuous) = Path.Homotopic.Quotient.trans _
      (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (γ.map f.continuous)) _)
    rw [key, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  exact (h u).of_injective
    ((e.toMonoidHom.comp (FundamentalGroup.map f u).range.subtype).codRestrict _ he)
    fun a b hab => Subtype.ext (e.injective (congrArg Subtype.val hab))

/-- A component of a manifold carries its fundamental group injectively. -/
theorem injective_map_connectedComponent {X : Type*} [TopologicalSpace X] {y : X}
    (z : connectedComponent y) :
    Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponent y, X)) z) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  induction a using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨F⟩ : (l.map continuous_subtype_val).Homotopic (Path.refl (z : X)) :=
    Path.Homotopic.Quotient.eq.1 ha
  have hF : ∀ q, F q ∈ connectedComponent y := fun q => by
    exact (connectedComponent_eq z.2).ge
      ((isPreconnected_range F.continuous).subset_connectedComponent
        ⟨(1, 0), F.apply_one 0⟩ (mem_range_self q))
  exact Path.Homotopic.Quotient.eq.2
    ⟨{  toFun := fun q => ⟨F q, hF q⟩
        continuous_toFun := F.continuous.subtype_mk _
        map_zero_left := fun t => Subtype.ext (F.apply_zero t)
        map_one_left := fun t => Subtype.ext (F.apply_one t)
        prop' := fun t s hs => Subtype.ext (F.eq_fst t hs) }⟩

/-- A point of the boundary of a tube has nearby points in the open tube. -/
theorem boundary_mem_closure_openPart {M : Type*} [TopologicalSpace M] {τ : SolidTorus → M}
    (hτ : IsTube τ) (t : Canon.Torus) :
    τ (SolidTorus.boundaryMap t) ∈ closure (τ '' SolidTorus.openPart) := by
  obtain ⟨f, hf, hτf⟩ := id hτ
  have hc : Continuous fun s : ℝ => f (t.1, s • (t.2 : ℂ)) := hf.continuous.comp (by fun_prop)
  have h := mem_closure_image (x := (1 : ℝ)) hc.continuousAt (s := Ico 0 1)
    (by rw [closure_Ico zero_ne_one]; exact right_mem_Icc.2 zero_le_one)
  simp only [one_smul] at h
  rw [hτf]
  refine closure_mono ?_ h
  rintro _ ⟨s, hs, rfl⟩
  have h1 : ‖s • (t.2 : ℂ)‖ < 1 := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  exact ⟨(t.1, ⟨_, mem_closedBall_zero_iff.2 h1.le⟩), h1, hτf _⟩

/-- One side of a collar of the boundary torus of a tube lies outside, the other inside. -/
theorem exists_collar_side {M : Type*} [TopologicalSpace M] [T2Space M] {τ : SolidTorus → M}
    (hτ : IsTube τ) {c : Canon.Torus × ℝ → M} (hc : Continuous c)
    (hinj : InjOn c (univ ×ˢ Icc (-1) 1)) (hopen : IsOpen (c '' (univ ×ˢ Ioo (-1) 1)))
    (hbd : τ '' range SolidTorus.boundaryMap = range fun t => c (t, 0)) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ t, ∀ r ∈ Ioo (-1 : ℝ) 1, c (t, r) ∈ knotExterior τ ↔ 0 ≤ σ * r := by
  obtain ⟨hP, hcl, -⟩ := Manifold3.CompressibleTorus.tube_region hτ
  set P := τ '' SolidTorus.openPart
  have hext : ∀ y, y ∈ knotExterior τ ↔ y ∉ P := fun y => by
    simp [Canon.tubeExterior, P]
  have hrange : ∀ y ∈ range τ, y ∈ P ∨ y ∈ τ '' range SolidTorus.boundaryMap := by
    rintro _ ⟨q, rfl⟩
    exact (Canon.openPart_union_range_boundaryMap ▸ mem_univ q :
      q ∈ SolidTorus.openPart ∪ range SolidTorus.boundaryMap).imp (mem_image_of_mem τ)
        (mem_image_of_mem τ)
  have hoff : ∀ t, ∀ r ∈ Icc (-1 : ℝ) 1, c (t, r) ∈ τ '' range SolidTorus.boundaryMap → r = 0 := by
    intro t r hr h
    rw [hbd] at h
    obtain ⟨t', ht⟩ := h
    exact (congrArg Prod.snd (hinj ⟨trivial, by norm_num⟩ ⟨trivial, hr⟩ ht)).symm
  -- each open side lies inside or outside
  have hside : ∀ J ⊆ Icc (-1 : ℝ) 1, IsPreconnected J → (0 : ℝ) ∉ J →
      c '' (univ ×ˢ J) ⊆ P ∨ c '' (univ ×ˢ J) ⊆ (range τ)ᶜ := by
    intro J hJ hJc hJ0
    refine ((isPreconnected_univ.prod hJc).image _ hc.continuousOn).subset_or_subset hP
      hcl.isOpen_compl (disjoint_compl_right.mono_left (image_subset_range _ _)) ?_
    rintro _ ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩
    by_cases hR : c (t, r) ∈ range τ
    · exact (hrange _ hR).imp_right fun h => absurd (hoff t r (hJ hr) h ▸ hr) hJ0
    · exact Or.inr hR
  -- the points of the torus have nearby points on both sides
  obtain ⟨q, hq⟩ : ∃ q : Canon.Torus, τ (SolidTorus.boundaryMap q) ∈ c '' (univ ×ˢ Ioo (-1) 1) := by
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hbd.ge (mem_range_self ((1, 1) : Canon.Torus))
    exact ⟨q, hq ▸ ⟨((1, 1), 0), ⟨trivial, by norm_num⟩, rfl⟩⟩
  obtain ⟨_, ⟨⟨t₁, r₁⟩, ⟨-, hr₁⟩, rfl⟩, hout⟩ := mem_closure_iff.1
    (Manifold3.CompressibleTorus.boundary_mem_closure_compl hτ q) _ hopen hq
  obtain ⟨_, ⟨⟨t₂, r₂⟩, ⟨-, hr₂⟩, rfl⟩, hin⟩ := mem_closure_iff.1
    (boundary_mem_closure_openPart hτ q) _ hopen hq
  have h₂ : r₂ ≠ 0 := by
    rintro rfl
    obtain ⟨_, ⟨t, rfl⟩, hqe⟩ : c (t₂, (0 : ℝ)) ∈ τ '' range SolidTorus.boundaryMap :=
      hbd ▸ mem_range_self t₂
    obtain ⟨p, hp, hpe⟩ := hin
    exact SolidTorus.boundaryMap_notMem_openPart t
      (hτ.isEmbedding.injective (hpe.trans hqe.symm) ▸ hp)
  have h₁ : r₁ ≠ 0 := by
    rintro rfl
    exact hout (image_subset_range _ _ (hbd ▸ mem_range_self t₁))
  -- so exactly one of them is outside
  have hneg : Ioo (-1 : ℝ) 0 ⊆ Icc (-1) 1 := fun r hr => ⟨hr.1.le, by linarith [hr.2]⟩
  have hpos : Ioo (0 : ℝ) 1 ⊆ Icc (-1) 1 := fun r hr => ⟨by linarith [hr.1], hr.2.le⟩
  have key : ∀ J ⊆ Icc (-1 : ℝ) 1, IsPreconnected J → (0 : ℝ) ∉ J → r₁ ∈ J →
      c '' (univ ×ˢ J) ⊆ (range τ)ᶜ := fun J hJ hJc hJ0 hr =>
    (hside J hJ hJc hJ0).resolve_left fun h =>
      hout (image_subset_range _ _ (h ⟨(t₁, r₁), ⟨trivial, hr⟩, rfl⟩))
  have key' : ∀ J ⊆ Icc (-1 : ℝ) 1, IsPreconnected J → (0 : ℝ) ∉ J → r₂ ∈ J →
      c '' (univ ×ˢ J) ⊆ P := fun J hJ hJc hJ0 hr =>
    (hside J hJ hJc hJ0).resolve_right fun h =>
      h ⟨(t₂, r₂), ⟨trivial, hr⟩, rfl⟩ (image_subset_range _ _ hin)
  have h0 : ∀ t, c (t, 0) ∈ knotExterior τ := fun t => by
    obtain ⟨_, ⟨q', rfl⟩, hq'⟩ : c (t, (0 : ℝ)) ∈ τ '' range SolidTorus.boundaryMap :=
      hbd ▸ mem_range_self t
    rw [hext]
    rintro ⟨p, hp, hpe⟩
    exact SolidTorus.boundaryMap_notMem_openPart q'
      (hτ.isEmbedding.injective (hpe.trans hq'.symm) ▸ hp)
  have hne : ∀ {J : Set ℝ}, c '' (univ ×ˢ J) ⊆ (range τ)ᶜ → ∀ t, ∀ r ∈ J,
      c (t, r) ∈ knotExterior τ := fun h t r hr => (hext _).2 fun hp =>
    h ⟨(t, r), ⟨trivial, hr⟩, rfl⟩ (image_subset_range _ _ hp)
  rcases lt_or_gt_of_ne h₁ with hr | hr
  · have hA := key _ hneg isPreconnected_Ioo (by simp) ⟨hr₁.1, hr⟩
    have hr' : 0 < r₂ := (lt_or_gt_of_ne h₂).resolve_left fun hlt =>
      hA ⟨(t₂, r₂), ⟨trivial, hr₂.1, hlt⟩, rfl⟩ (image_subset_range _ _ hin)
    have hB := key' _ hpos isPreconnected_Ioo (by simp) ⟨hr', hr₂.2⟩
    refine ⟨-1, by simp, fun t r hrI => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra! hlt
      exact (hext _).1 h (hB ⟨(t, r), ⟨trivial, by linarith, hrI.2⟩, rfl⟩)
    · rcases eq_or_lt_of_le (show r ≤ 0 by linarith) with rfl | hlt
      · exact h0 t
      · exact hne hA t r ⟨hrI.1, hlt⟩
  · have hA := key _ hpos isPreconnected_Ioo (by simp) ⟨hr, hr₁.2⟩
    have hr' : r₂ < 0 := (lt_or_gt_of_ne h₂).resolve_right fun hlt =>
      hA ⟨(t₂, r₂), ⟨trivial, hlt, hr₂.2⟩, rfl⟩ (image_subset_range _ _ hin)
    have hB := key' _ hneg isPreconnected_Ioo (by simp) ⟨hr₂.1, hr'⟩
    refine ⟨1, by simp, fun t r hrI => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra! hlt
      exact (hext _).1 h (hB ⟨(t, r), ⟨trivial, hrI.1, by linarith⟩, rfl⟩)
    · rcases eq_or_lt_of_le (show 0 ≤ r by linarith) with rfl | hlt
      · exact h0 t
      · exact hne hA t r ⟨hlt, hrI.2⟩

/-- **Loops outside a tube bounded by a carried torus.** -/
theorem exists_compact_torus_loops (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] [T2Space H]
    [SecondCountableTopology H] [ChartedSpace E H] {e : Canon.Torus × ℝ → H}
    (he : IsOpenEmbedding e)
    (hgroup : ∀ z : ↥(range fun t => e (t, 0))ᶜ, ∃ A : Subgroup (FundamentalGroup
      ↥(range fun t => e (t, 0))ᶜ z), A.FiniteIndex ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    {K : Set H} (hK : IsCompact K) :
    ∃ W, IsCompact W ∧ K ⊆ W ∧ ∀ {M : Type} [TopologicalSpace M] [T2Space M]
      (Φ : OpenPartialHomeomorph H M), W ⊆ Φ.source → ∀ (τ : SolidTorus → M), IsTube τ →
        τ '' range SolidTorus.boundaryMap = Φ '' (range fun t => e (t, 0)) → ∀ S ⊆ Φ '' K,
          HasAmenableImage (⟨Set.inclusion (inter_subset_right : S ∩ knotExterior τ ⊆ _),
            continuous_inclusion _⟩ : C(↥(S ∩ knotExterior τ), ↥(knotExterior τ))) := by
  have : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace E H
  set T := range fun t => e (t, 0)
  have hT : IsCompact T := isCompact_range (he.continuous.comp (by fun_prop))
  let X : TopologicalSpace.Opens H := ⟨Tᶜ, hT.isClosed.isOpen_compl⟩
  have : LocallyCompactSpace X := X.isOpen.locallyCompactSpace
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  -- the collar and the pushed set
  set Dc : Set H := e '' (univ ×ˢ Icc (-1) 1)
  have hDc : IsCompact Dc := (isCompact_univ.prod isCompact_Icc).image he.continuous
  set K' : Set H := (K ∪ Dc) \ e '' (univ ×ˢ Ioo (-(1 / 2)) (1 / 2))
  have hK' : IsCompact K' := (hK.union hDc).diff
    (he.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
  have hK'X : K' ⊆ range (Subtype.val : X → H) := fun y hy => ⟨⟨y, fun ⟨t, ht⟩ =>
    hy.2 ⟨(t, 0), ⟨trivial, by norm_num⟩, ht⟩⟩, rfl⟩
  have hKX : IsCompact ((Subtype.val : X → H) ⁻¹' K') := Subtype.isCompact_iff.2 (by
    rwa [image_preimage_eq_of_subset hK'X])
  obtain ⟨Y, hY⟩ := hKX.elim_finite_subcover (fun y : X => connectedComponent y)
    (fun y => isOpen_connectedComponent) fun y _ => mem_iUnion.2 ⟨y, mem_connectedComponent⟩
  -- the compact pieces in the components
  have hpiece : ∀ y : X, ∃ W : Set (connectedComponent y), IsCompact W ∧
      (∀ z : connectedComponent y, ((z : X) : H) ∈ K' → z ∈ W) ∧
      ∀ {N : Type} [TopologicalSpace N] (f : C(W, N)) (q : W),
        (((q : connectedComponent y) : X) : H) ∈ K' → ∃ F : Subgroup (FundamentalGroup N (f q)), HasInvariantMean F ∧
          ∀ δ : Path q q, (∀ t, (((δ t : connectedComponent y) : X) : H) ∈ K') →
            FundamentalGroup.map f q
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) ∈ F := by
    intro y
    let C : TopologicalSpace.Opens X := ⟨connectedComponent y, isOpen_connectedComponent⟩
    have : LocallyCompactSpace C := C.isOpen.locallyCompactSpace
    have : LocallyPathConnectedSpace C := ChartedSpace.locallyPathConnectedSpace E C
    have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    let z₀ : C := ⟨y, mem_connectedComponent⟩
    obtain ⟨A, hA, hAc⟩ := hgroup y
    let i : C(C, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have hi : Injective (FundamentalGroup.map i z₀) := injective_map_connectedComponent (y := y) z₀
    have : A.IsFiniteRelIndex (FundamentalGroup.map i z₀).range :=
      Subgroup.isFiniteRelIndex_of_finiteIndex (h := hA)
    have : (A.comap (FundamentalGroup.map i z₀)).FiniteIndex :=
      ⟨(A.index_comap _).trans_ne Subgroup.relIndex_ne_zero⟩
    obtain ⟨W, hW, hKW, hloops⟩ := _root_.LocalModels.exists_compact_virtuallyAbelian E
      (A.comap (FundamentalGroup.map i z₀))
      (fun a ha b hb => hi (by rw [map_mul, map_mul, hAc _ ha _ hb]))
      (K := (fun z : C => ((z : X) : H)) ⁻¹' K')
      (Subtype.isCompact_iff.2 (by
        rw [show (fun z : C => ((z : X) : H)) ⁻¹' K' = (Subtype.val : C → X) ⁻¹'
          ((Subtype.val : X → H) ⁻¹' K') from rfl, image_preimage_eq_inter_range,
          Subtype.range_coe_subtype]
        exact hKX.inter_right isClosed_connectedComponent))
    refine ⟨W, hW, hKW, fun {N} _ f q hq => ?_⟩
    obtain ⟨F, -, hF, B, hB, hBc⟩ := hloops f q hq
    exact ⟨F, hasInvariantMean_of_virtuallyAbelian B hBc, hF⟩
  choose W hW hKW hloops using hpiece
  set WH : Set H := K ∪ Dc ∪ ⋃ y ∈ Y, (fun z : connectedComponent y => ((z : X) : H)) '' W y
  refine ⟨WH, (hK.union hDc).union (Y.isCompact_biUnion fun y _ => (hW y).image
    (continuous_subtype_val.comp continuous_subtype_val)),
    subset_union_left.trans subset_union_left, fun {M} _ _ Φ hΦ τ hτ hbd S hS => ?_⟩
  have hDs : Dc ⊆ Φ.source := subset_union_right.trans (subset_union_left.trans hΦ)
  have hcs : ∀ p : Canon.Torus × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → e p ∈ Φ.source := fun p hp =>
    hDs ⟨p, ⟨trivial, hp⟩, rfl⟩
  -- the side of the collar outside the tube
  let κ : Canon.Torus × ℝ → Canon.Torus × ℝ := fun p => (p.1, max (-1) (min p.2 1))
  have hκ : ∀ p : Canon.Torus × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → κ p = p := fun p hp =>
    Prod.ext rfl (show max (-1) (min p.2 1) = p.2 by rw [min_eq_left hp.2, max_eq_right hp.1])
  obtain ⟨σ, hσ, hside⟩ := exists_collar_side hτ (c := Φ ∘ e ∘ κ)
    (Φ.continuousOn.comp_continuous (he.continuous.comp (by fun_prop)) fun p =>
      hcs (κ p) ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩)
    (fun p hp p' hp' h => by
      have := he.injective (Φ.injOn (hcs _ (by rw [hκ p hp.2]; exact hp.2))
        (hcs _ (by rw [hκ p' hp'.2]; exact hp'.2)) h)
      rwa [hκ p hp.2, hκ p' hp'.2] at this)
    (by
      rw [show (Φ ∘ e ∘ κ) '' (univ ×ˢ Ioo (-1) 1) = Φ '' (e '' (univ ×ˢ Ioo (-1) 1)) by
        rw [← image_comp]
        exact image_congr fun p hp => congrArg (Φ ∘ e) (hκ p (Ioo_subset_Icc_self hp.2))]
      exact Φ.isOpen_image_of_subset_source (he.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
        (image_subset_iff.2 fun p hp => hcs p (Ioo_subset_Icc_self hp.2)))
    (by
      rw [hbd, ← range_comp]
      exact congrArg range (funext fun t => by simp [κ, Function.comp_apply]))
  have hext : ∀ t, ∀ r ∈ Ioo (-1 : ℝ) 1, Φ (e (t, r)) ∈ knotExterior τ ↔ 0 ≤ σ * r :=
    fun t r hr => by simpa [hκ (t, r) (Ioo_subset_Icc_self hr)] using hside t r hr
  -- the push along the collar
  let : Nonempty (Canon.Torus × ℝ) := ⟨((1, 1), 0)⟩
  let ei := (he.toOpenPartialHomeomorph e).symm
  have hei : ∀ p, ei (e p) = p := fun p =>
    (he.toOpenPartialHomeomorph e).left_inv (x := p) (by simp)
  let mv : ℝ × Canon.Torus × ℝ → H := fun p => e (p.2.1, p.2.2 + p.1 * σ * (1 - |p.2.2|) / 2)
  classical
  let push : ℝ × H → H := fun p => if p.2 ∈ Dc then mv (p.1, ei p.2) else p.2
  have hpushD : ∀ s t r, r ∈ Icc (-1 : ℝ) 1 → push (s, e (t, r)) = mv (s, t, r) :=
      fun s t r hr => by
    show ite _ _ _ = _
    rw [if_pos ⟨(t, r), ⟨trivial, hr⟩, rfl⟩, hei]
  have hfix : ∀ s y, y ∉ e '' (univ ×ˢ Ioo (-1) 1) → push (s, y) = y := fun s y hy => by
    by_cases hyD : y ∈ Dc
    · obtain ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩ := hyD
      have : |r| = 1 := le_antisymm (abs_le.2 hr) (not_lt.1 fun h =>
        hy ⟨(t, r), ⟨trivial, abs_lt.1 h⟩, rfl⟩)
      rw [hpushD s t r hr]
      show e _ = _
      simp [this]
    · exact if_neg hyD
  have hpush : Continuous push := by
    rw [← continuousOn_univ,
      show (univ : Set (ℝ × H)) = Prod.snd ⁻¹' Dc ∪ Prod.snd ⁻¹' (e '' (univ ×ˢ Ioo (-1) 1))ᶜ from
        (eq_univ_of_forall fun p => or_iff_not_imp_left.2 fun h h' =>
          h (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) h')).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hDc.isClosed.preimage continuous_snd)
      ((he.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl.preimage continuous_snd)
    · refine ContinuousOn.congr ((he.continuous.comp (by fun_prop : Continuous
        fun p : ℝ × Canon.Torus × ℝ =>
          (p.2.1, p.2.2 + p.1 * σ * (1 - |p.2.2|) / 2))).comp_continuousOn
        (continuousOn_fst.prodMk ((he.toOpenPartialHomeomorph e).continuousOn_symm.comp
          continuousOn_snd ?_))) fun p hp => if_pos hp
      rintro p hp
      simpa using image_subset_range _ _ (show p.2 ∈ Dc from hp)
    · exact continuousOn_snd.congr fun p hp => hfix p.1 p.2 hp
  -- what the push does to points outside the tube
  have hprop : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, Φ y ∈ knotExterior τ →
      push (s, y) ∈ K ∪ Dc ∧ Φ (push (s, y)) ∈ knotExterior τ := by
    intro s hs y hy hye
    by_cases hI : y ∈ e '' (univ ×ˢ Ioo (-1) 1)
    · obtain ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩ := hI
      have hσr : 0 ≤ σ * r := (hext t r hr).1 hye
      have h1 : |r| = σ * r := by rw [← abs_of_nonneg hσr, abs_mul, hσ, one_mul]
      have h2 : σ * σ = 1 := by rw [← abs_mul_abs_self σ, hσ, one_mul]
      rw [hpushD s t r (Ioo_subset_Icc_self hr)]
      set r' := r + s * σ * (1 - |r|) / 2
      have h3 : σ * r' = σ * r + s * (1 - σ * r) / 2 := by
        rw [show r' = r + s * σ * (1 - |r|) / 2 from rfl, h1]
        linear_combination (s * (1 - σ * r) / 2) * h2
      have h4 : |r| < 1 := abs_lt.2 hr
      have h5 : |r'| < 1 := by
        have : |σ * r'| < 1 := by rw [h3]; exact abs_lt.2 ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
        rwa [abs_mul, hσ, one_mul] at this
      exact ⟨Or.inr ⟨(t, r'), ⟨trivial, Ioo_subset_Icc_self (abs_lt.1 h5)⟩, rfl⟩,
        (hext t r' (abs_lt.1 h5)).2 (by rw [h3]; nlinarith [hs.1])⟩
    · rw [hfix s y hI]
      exact ⟨Or.inl hy, hye⟩
  have hone : ∀ y ∈ K, Φ y ∈ knotExterior τ → push (1, y) ∈ K' := by
    intro y hy hye
    refine ⟨(hprop 1 ⟨zero_le_one, le_rfl⟩ y hy hye).1, ?_⟩
    by_cases hI : y ∈ e '' (univ ×ˢ Ioo (-1) 1)
    · obtain ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩ := hI
      have hσr : 0 ≤ σ * r := (hext t r hr).1 hye
      have h1 : |r| = σ * r := by rw [← abs_of_nonneg hσr, abs_mul, hσ, one_mul]
      have h2 : σ * σ = 1 := by rw [← abs_mul_abs_self σ, hσ, one_mul]
      rw [hpushD 1 t r (Ioo_subset_Icc_self hr)]
      rintro ⟨⟨t', r'⟩, ⟨-, hr'⟩, h⟩
      have h6 : r' = r + 1 * σ * (1 - |r|) / 2 := congrArg Prod.snd (he.injective h)
      have h7 : |σ * r'| < 1 / 2 := by rw [abs_mul, hσ, one_mul]; exact abs_lt.2 hr'
      rw [h6, h1, show σ * (r + 1 * σ * (1 - σ * r) / 2) = (1 + σ * r) / 2 by
        linear_combination ((1 - σ * r) / 2) * h2] at h7
      linarith [le_abs_self ((1 + σ * r) / 2)]
    · rw [hfix 1 y hI]
      exact fun h => hI (image_mono (prod_mono subset_rfl
        (Ioo_subset_Ioo (by norm_num) (by norm_num))) h)
  -- the homotopy
  let Z : Set M := Φ '' K ∩ knotExterior τ
  have ha : ∀ z : Z, Φ.symm z ∈ K ∧ Φ (Φ.symm (z : M)) = z := fun z => by
    obtain ⟨k, hk, hkz⟩ := z.2.1
    have hks : k ∈ Φ.source := hΦ (Or.inl (Or.inl hk))
    rw [← hkz, Φ.left_inv hks]
    exact ⟨hk, rfl⟩
  have hac : Continuous fun z : Z => Φ.symm (z : M) :=
    Φ.continuousOn_symm.comp_continuous continuous_subtype_val fun z => by
      obtain ⟨k, hk, hkz⟩ := z.2.1
      exact hkz ▸ Φ.map_source (hΦ (Or.inl (Or.inl hk)))
  have hG : ∀ p : unitInterval × Z, push ((p.1 : ℝ), Φ.symm (p.2 : M)) ∈ K ∪ Dc ∧
      Φ (push ((p.1 : ℝ), Φ.symm (p.2 : M))) ∈ knotExterior τ := fun p =>
    hprop p.1 p.1.2 _ (ha p.2).1 (by rw [(ha p.2).2]; exact p.2.2.2)
  let G : C(unitInterval × Z, knotExterior τ) :=
    ⟨fun p => ⟨Φ (push ((p.1 : ℝ), Φ.symm (p.2 : M))), (hG p).2⟩,
      (Φ.continuousOn.comp_continuous (hpush.comp ((continuous_subtype_val.comp
        continuous_fst).prodMk (hac.comp continuous_snd))) fun p : unitInterval × Z => hΦ (Or.inl
          (show push ((p.1 : ℝ), Φ.symm (p.2 : M)) ∈ K ∪ Dc from (hG p).1))).subtype_mk _⟩
  let f₁ : C(Z, knotExterior τ) := ⟨fun z => G (1, z), by fun_prop⟩
  let i₀ : C(Z, knotExterior τ) :=
    ⟨Set.inclusion (inter_subset_right : Z ⊆ _), continuous_inclusion _⟩
  have hzero : ∀ y, push (0, y) = y := fun y => by
    by_cases hy : y ∈ e '' (univ ×ˢ Ioo (-1) 1)
    · obtain ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩ := hy
      rw [hpushD 0 t r (Ioo_subset_Icc_self hr)]
      show e _ = _
      simp
    · exact hfix 0 y hy
  let Hh : i₀.Homotopy f₁ :=
    { toFun := fun p => G p
      continuous_toFun := G.continuous
      map_zero_left := fun z => Subtype.ext (by
        show Φ (push (((0 : unitInterval) : ℝ), Φ.symm (z : M))) = z
        rw [Set.Icc.coe_zero, hzero, (ha z).2])
      map_one_left := fun z => rfl }
  suffices HasAmenableImage f₁ from (this.of_homotopy Hh).comp_right
    ⟨Set.inclusion (inter_subset_inter_left _ hS), continuous_inclusion _⟩
  -- the pushed map goes through the pieces of the complement of the torus
  intro u
  have hp1 : ∀ z : Z, push (1, Φ.symm (z : M)) ∈ K' := fun z =>
    hone _ (ha z).1 (by rw [(ha z).2]; exact z.2.2)
  have hPX : ∀ z : Z, push (1, Φ.symm (z : M)) ∈ (X : Set H) := fun z => by
    obtain ⟨y, hy⟩ := hK'X (hp1 z)
    exact hy ▸ y.2
  let P₁ : C(Z, X) := ⟨fun z => ⟨push (1, Φ.symm (z : M)), hPX z⟩,
    (hpush.comp (continuous_const.prodMk hac)).subtype_mk hPX⟩
  obtain ⟨y, hyY, hyu⟩ := mem_iUnion₂.1 (hY (show P₁ u ∈ Subtype.val ⁻¹' K' from hp1 u))
  let q : W y := ⟨⟨P₁ u, hyu⟩, hKW y _ (hp1 u)⟩
  -- the map of the piece into the exterior
  obtain ⟨-, hcl, -⟩ := Manifold3.CompressibleTorus.tube_region hτ
  have hWs : ∀ z : W y, (((z : connectedComponent y) : X) : H) ∈ Φ.source := fun z =>
    hΦ (Or.inr (mem_biUnion hyY ⟨z, z.2, rfl⟩))
  have hcont : Continuous fun z : W y => Φ (((z : connectedComponent y) : X) : H) :=
    Φ.continuousOn.comp_continuous (by fun_prop) hWs
  let O : Set (W y) := (fun z => Φ (((z : connectedComponent y) : X) : H)) ⁻¹' (range τ)ᶜ
  have hOcl : IsClopen O := by
    refine ⟨?_, hcl.isOpen_compl.preimage hcont⟩
    have hcompl : Oᶜ = (fun z : W y => Φ (((z : connectedComponent y) : X) : H)) ⁻¹'
        (τ '' SolidTorus.openPart) := by
      ext z
      refine ⟨fun hz => ?_, fun ⟨p, _, hp⟩ hz => hz ⟨p, hp⟩⟩
      obtain ⟨p, hp⟩ := not_not.1 hz
      rcases (Canon.openPart_union_range_boundaryMap ▸ mem_univ p :
        p ∈ SolidTorus.openPart ∪ range SolidTorus.boundaryMap) with h | h
      · exact ⟨p, h, hp⟩
      · obtain ⟨w, ⟨t, rfl⟩, hw⟩ :=
          hbd.le ⟨p, h, hp⟩
        exact absurd ⟨t, Φ.injOn (hcs (t, 0) (by norm_num)) (hWs z) hw⟩
          (z : connectedComponent y).1.2
    exact ⟨hcompl ▸ (Manifold3.CompressibleTorus.tube_region hτ).1.preimage hcont⟩
  have hOe : ∀ z ∈ O, Φ (((z : connectedComponent y) : X) : H) ∈ knotExterior τ := fun z hz =>
    (hτ.knotExterior_union_range.ge (mem_univ _)).resolve_right hz
  let gfun : W y → knotExterior τ := fun z => if h : z ∈ O then ⟨_, hOe z h⟩ else f₁ u
  have hg : Continuous gfun := continuous_def.2 fun V hV => by
    obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
    by_cases hu : (f₁ u : M) ∈ V'
    · convert ((hV'.preimage hcont).inter hOcl.isOpen).union hOcl.compl.isOpen using 1
      ext z
      by_cases hz : z ∈ O <;> simp [gfun, hz, hu]
    · convert (hV'.preimage hcont).inter hOcl.isOpen using 1
      ext z
      by_cases hz : z ∈ O <;> simp [gfun, hz, hu]
  let g : C(W y, knotExterior τ) := ⟨gfun, hg⟩
  have hPO : ∀ (z : Z) (hz : P₁ z ∈ connectedComponent y),
      (⟨⟨P₁ z, hz⟩, hKW y _ (hp1 z)⟩ : W y) ∈ O ∧ g ⟨⟨P₁ z, hz⟩, hKW y _ (hp1 z)⟩ = f₁ z := by
    intro z hz
    have hO : (⟨⟨P₁ z, hz⟩, hKW y _ (hp1 z)⟩ : W y) ∈ O := fun hr => by
      obtain ⟨_, ⟨t, rfl⟩, hw⟩ := hbd.le (hτ.knotExterior_inter_range.le
        ⟨(f₁ z).2, hr⟩)
      exact (P₁ z).2 ⟨t, Φ.injOn (hcs (t, 0) (by norm_num))
        (hΦ (Or.inl (hp1 z).1)) hw⟩
    exact ⟨hO, (dif_pos hO).trans (Subtype.ext rfl)⟩
  obtain ⟨F, hF, hFmem⟩ := hloops y g q (hp1 u)
  suffices ∀ v, g q = v → ∀ hv : v = f₁ u, ∃ F' : Subgroup (FundamentalGroup (knotExterior τ) v),
      HasInvariantMean F' ∧ ∀ γ : Path u u, FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((γ.map f₁.continuous).cast hv hv)) ∈ F' by
    obtain ⟨F', hF', hmem⟩ := this (f₁ u) (hPO u hyu).2 rfl
    refine HasInvariantMean.of_injective (Subgroup.inclusion ?_)
      (Subgroup.inclusion_injective _) hF'
    rintro _ ⟨a, rfl⟩
    induction a using Path.Homotopic.Quotient.ind with | mk γ => ?_
    exact hmem γ
  rintro _ rfl hv
  refine ⟨F, hF, fun γ => ?_⟩
  have hγ : ∀ t, P₁ (γ t) ∈ connectedComponent y := fun t => by
    rw [connectedComponent_eq hyu]
    exact (isPreconnected_range (P₁.continuous.comp γ.continuous)).subset_connectedComponent
      ⟨0, congrArg P₁ γ.source⟩ (mem_range_self t)
  let δ : Path q q :=
    { toFun := fun t => ⟨⟨P₁ (γ t), hγ t⟩, hKW y _ (hp1 _)⟩
      continuous_toFun := ((P₁.continuous.comp γ.continuous).subtype_mk _).subtype_mk _
      source' := Subtype.ext (Subtype.ext (congrArg P₁ γ.source))
      target' := Subtype.ext (Subtype.ext (congrArg P₁ γ.target)) }
  have hδ := hFmem δ fun t => hp1 (γ t)
  have hmap : (γ.map f₁.continuous).cast hv hv = δ.map g.continuous :=
    Path.ext (funext fun t => ((hPO (γ t) (hγ t)).2).symm)
  rw [hmap]
  exact hδ

end Geometrisation
