/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsStatement.Satake.ConvolutionStructure
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Translation
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.PolarMinors
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Polar
import Canon.Lemmas.LanglandsSatake.Fibre.SupportSplitting
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInclusion
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInvariant
import Canon.Lemmas.SatakeTheory.SchubertNotions.EquivariantSupport

/-!
# Objects of the Satake category at a fixed point

When the arcs of `G` fix the point `t^l`, the delta modules there form an object `IC_l` of the Satake
category.  If `l` is not dominant, as may happen for a group that is not reductive, this object need
not be a sum of objects `IC_m` with `m` dominant.

## Main results

* `SatakeTheory.isClosed_singleton_loopQuotientPoint`: the points of the affine Grassmannian are closed.
* `SatakeTheory.exists_isIntersectionCohomologySystem_of_fixed`: the object `IC_l`.
* `SatakeTheory.not_isSumOfIntersectionCohomology`: it is no sum when its point lies on no Schubert
  variety of a dominant cocharacter.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsStatement.MatrixRealisation Topology

namespace SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A loop without polar part is an arc. -/
theorem mem_range_toLoopGroup_iff {R : Type u} [CommRing R] [Algebra k R] {g : LoopGroup k H R} :
    g ∈ (ArcGroup.toLoopGroup k H R).range ↔
      ∀ p : H × ℕ, (g.val.ofConv p.1).coeff (-(p.2 + 1 : ℕ) : ℤ) = 0 := by
  constructor
  · rintro ⟨a, rfl⟩ p
    exact (PowerSeries.coeff_coe _ _).trans (if_pos (by omega))
  · intro h
    refine CellDatum.exists_pointsMap_eq (φ := LaurentSeries.ofPowerSeriesAlgHom k R)
      HahnSeries.ofPowerSeries_injective g fun a => ?_
    refine ⟨PowerSeries.mk fun i => (g.val.ofConv a).coeff i, HahnSeries.ext (funext fun i => ?_)⟩
    refine (PowerSeries.coeff_coe _ _).trans ?_
    split_ifs with hi
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i - 1 by omega)
      rw [show i = -(n + 1 : ℕ) by push_cast; omega]
      exact (h (a, n)).symm
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hi)]
      rfl

variable [IsAlgClosed k]

/-- **The points of the affine Grassmannian are closed.** -/
theorem isClosed_singleton_loopQuotientPoint (g₀ : LoopGroup k H k) :
    IsClosed[zariskiTopologyPoints (loopQuotient k H)]
      {loopQuotientPoint k H (CommAlgCat.of k k) g₀} := by
  have hΦ := isClosedLoopCondition_forall_eq_zero (k := k) (H := H) (fun (p : H × ℕ) R g =>
    (((constantLoop k H R g₀)⁻¹ * g).val.ofConv p.1).coeff (-(p.2 + 1 : ℕ) : ℤ))
    fun p R S φ g => by
      rw [← map_constantLoop k H φ g₀]
      change (((loopBaseChange φ (constantLoop k H R g₀))⁻¹ * _).val.ofConv p.1).coeff _ = _
      rw [← map_inv, ← map_mul]
      rfl
  obtain ⟨Z, hZ, hmem⟩ := hΦ.exists_subfunctor fun R g a hg => by
    rw [← mem_range_toLoopGroup_iff] at hg ⊢
    rw [← mul_assoc]
    exact mul_mem hg ⟨a, rfl⟩
  refine isClosed_zariskiTopologyPoints_iff.2 ⟨Z, hZ, Set.ext fun c => ?_⟩
  obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective c
  have h1 : constantLoop k H (CommAlgCat.of k k) g₀ = g₀ :=
    (congrArg (fun φ => loopBaseChange φ g₀) (show constantHom k (CommAlgCat.of k k) = 𝟙 _ from
      CommAlgCat.hom_ext (Subsingleton.elim _ _))).trans
        (loopBaseChange_id (R := CommAlgCat.of k k) g₀)
  rw [hmem, ← mem_range_toLoopGroup_iff, h1, Set.mem_singleton_iff, eq_comm,
    loopQuotientPoint_ground_eq_iff]

end Points

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H) {N : ℕ}

section Fixed

variable [Algebra.Smooth k H] {x : (ρ.latticeAmbient N k).left}
  (h : ∀ φ : JetAlgebra k H (2 * N) →ₐ[k] k, (ρ.jetTranslation N φ).hom.left x = x)

include h

omit [CharZero k] in
/-- The action and the projection pull back a fixed closed point to the same set. -/
theorem preimage_ambientAction_of_fixed (hx : IsClosed {x}) :
    (ρ.ambientAction N).left ⁻¹' {x} =
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ⁻¹' {x} := by
  have := JetAlgebra.smooth k H (2 * N)
  let a := ρ.ambientAction N
  let p := ρ.ambientProjection N (JetAlgebra k H (2 * N))
  let Z := (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * N)))))).obj
    (ρ.latticeAmbient N (JetAlgebra k H (2 * N)))
  have : Smooth Z.hom := ρ.smooth_latticeAmbient_of_smooth N _
  have : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace Z.hom
  have key : ∀ y ∈ closedPoints Z.left, a.left y ∈ ({x} : Set _) ↔ p.left y ∈ ({x} : Set _) := by
    intro y hy
    obtain ⟨φ, hφ⟩ := ρ.exists_jetSlice_eq N (mem_closedPoints_iff.1 hy)
    have hay : a.left y = (ρ.jetTranslation N φ).hom.left (p.left y) :=
      (congrArg a.left hφ.symm).trans congr($(ρ.jetSlice_action N φ).left (p.left y))
    have : IsIso (ρ.jetTranslation N φ).hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map (ρ.jetTranslation N φ).hom))
    rw [hay, Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact ⟨fun hp => (ρ.jetTranslation N φ).hom.left.homeomorph.injective (hp.trans (h φ).symm),
      fun hp => by rw [hp, h φ]⟩
  have ha := hx.isLocallyClosed.preimage a.left.continuous
  have hp := hx.isLocallyClosed.preimage p.left.continuous
  exact subset_antisymm
    (ha.subset_of_inter_closedPoints_subset hp fun y hy => (key y hy.2).1 hy.1)
    (hp.subset_of_inter_closedPoints_subset ha fun y hy => (key y hy.2).2 hy.1)

end Fixed

/-- The delta module at a closed point is invariant along a family that fixes the point. -/
theorem isInvariantAlong_familyAction_of_preimage_eq {K' : Type u} [CommRing K'] [Algebra k K']
    [Algebra.Smooth k K'] [IsDomain K'] (ε : K' →ₐ[k] k)
    {C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K'} {hC : ∀ j, ∃ D, C j * D = 1}
    {x : (ρ.latticeAmbient N k).left} (hx : IsClosed {x})
    (h : (ρ.familyAction N C hC).left ⁻¹' {x} = (ρ.ambientProjection N K').left ⁻¹' {x})
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : IsIntermediateExtensionOfStructure (ρ.latticeAmbient N k) {x} M) :
    IsInvariantAlong (ρ.familyAction N C hC) (ρ.ambientProjection N K') M := by
  let a := ρ.familyAction N C hC
  let p := ρ.ambientProjection N K'
  let Z := (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K')))).obj
    (ρ.latticeAmbient N K')
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := {}
  have : Smooth Z.hom := ρ.smooth_latticeAmbient_of_smooth N K'
  have : Smooth a.left := ρ.smooth_familyAction N C hC
  have : Smooth p.left := ρ.smooth_projection N K'
  have : QuasiCompact Z.hom := inferInstanceAs (QuasiCompact
    ((ρ.latticeAmbient N K').hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k K'))))
  have hqc : ∀ g : Z ⟶ ρ.latticeAmbient N k, QuasiCompact g.left := fun g =>
    have : QuasiCompact (g.left ≫ (ρ.latticeAmbient N k).hom) := by rw [Over.w g]; infer_instance
    QuasiCompact.of_comp g.left (ρ.latticeAmbient N k).hom
  have := hqc a
  have := hqc p
  have h₁ := IsIntermediateExtensionOfStructure.transferPullback a hM
  have h₂ := IsIntermediateExtensionOfStructure.transferPullback p hM
  rw [h] at h₁
  have hirr : IsIrreducible (p.left ⁻¹' {x}) :=
    ⟨⟨(ρ.familySlice N ε).left x, congr($(ρ.familySlice_projection N ε).left x)⟩,
      ρ.isPreirreducible_preimage_projection N _ hx⟩
  obtain ⟨e⟩ := h₁.nonempty_iso (hx.isLocallyClosed.preimage p.left.continuous) hirr h₂
  exact ⟨_, transferUnit a M, DModuleMap.postHom (transferUnit p M) e.inv,
    isUniversal_transferUnit a hM.1.1.1, (isUniversal_transferUnit p hM.1.1.1).postHom_iso e.symm⟩

section Object

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) {l : X →+ ℤ}
  (hl : ∀ h : ArcGroup k H k, ∃ h', ArcGroup.toLoopGroup k H k h * P.loopPoint l =
    P.loopPoint l * ArcGroup.toLoopGroup k H k h')

include hl

omit [CharZero k] in
/-- The Schubert cell of a fixed point is the point. -/
theorem schubertCell_of_fixed (hb : ρ.IsBounded N (P.loopPoint l)) :
    ρ.schubertCell P N l = {ρ.loopClosedPoint N (P.loopPoint l)} := by
  let := zariskiTopologyPoints (loopQuotient k H)
  have ho : P.arcOrbit l = {loopQuotientPoint k H (CommAlgCat.of k k) (P.loopPoint l)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, by simp only [map_one, one_mul]⟩, ?_⟩
    rintro _ ⟨h, rfl⟩
    obtain ⟨h', hh'⟩ := hl h
    refine loopQuotientPoint_ground_eq_iff.2 ⟨h'⁻¹, ?_⟩
    rw [hh', map_inv, mul_inv_rev, inv_mul_cancel_right]
  have hs : ρ.schubertPoints P N l = {ρ.loopClosedPoint N (P.loopPoint l)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, ⟨hb, ho ▸ rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨g, ⟨hg, hgo⟩, rfl⟩
    obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1 (ho.subset hgo)
    rw [eq_inv_mul_iff_mul_eq] at hc
    rw [← hc, loopClosedPoint_eq_iff_window_eq]
    exact fun j => (ρ.window_mul_arc N j ((ρ.isBounded_iff N).1 hg j).1 c).symm
  have hc : closure (P.arcOrbit l) \ P.arcOrbit l = ∅ := by
    rw [ho, (isClosed_singleton_loopQuotientPoint _).closure_eq, Set.sdiff_self]
  have hx : IsClosed {ρ.loopClosedPoint N (P.loopPoint l)} := ρ.isClosed_loopClosedPoint _
  rw [schubertCell, schubertVariety, hs, hx.closure_eq, hc]
  simp [levelPoints]

/-- **The object at a fixed point.**  If the arcs of `G` fix the point `t^l`, there is an object
`IC_l`, whose members are the delta modules there. -/
theorem exists_isIntersectionCohomologySystem_of_fixed [Algebra.Smooth k H] [IsDomain H] :
    ∃ A : ρ.SatakeCategory P, ρ.IsIntersectionCohomologySystem P l A := by
  obtain ⟨N, hb⟩ := ρ.exists_isBounded (P.loopPoint l)
  have := fun n => JetAlgebra.isDomain_of_smooth k H (2 * n)
  have := fun n => JetAlgebra.smooth k H (2 * n)
  obtain ⟨A, hA⟩ := exists_pointSystem ρ hb
  refine ⟨⟨A, N, fun n hn => ?_⟩, N, fun n hn =>
    ⟨hb.mono hn, (schubertCell_of_fixed ρ P hl (hb.mono hn)).symm ▸ hA n hn⟩⟩
  have hbn := hb.mono hn
  have hx : IsClosed {ρ.loopClosedPoint n (P.loopPoint l)} := ρ.isClosed_loopClosedPoint _
  have hnp : ∀ j, ρ.HasNoPolesBelow n j (P.loopPoint l) := fun j => ((ρ.isBounded_iff n).1 hbn j).1
  refine ⟨(hA n hn).1, ⟨{l}, fun V hV W hW => (hA n hn).2.1 W fun y hy hyc => ?_⟩,
    isInvariantAlong_familyAction_of_preimage_eq ρ (C := fun j => ρ.jetMatrix j n)
      (hC := fun j => ρ.jetMatrix_rightInverse j n)
      (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * n)) hx
      (preimage_ambientAction_of_fixed ρ (fun φ => ?_) hx) (hA n hn)⟩
  · obtain rfl := hx.closure_eq.subset hyc
    exact Set.disjoint_left.1 hV (hW hy) (Set.mem_biUnion (Finset.mem_singleton_self l)
      (subset_closure ⟨_, ⟨hbn, 1, by simp only [map_one, one_mul]⟩, rfl⟩))
  · obtain ⟨h, rfl⟩ := ArcGroup.exists_jetPoint_eq φ
    obtain ⟨h', hh'⟩ := hl h
    rw [ρ.jetTranslation_loopClosedPoint n h hnp, hh', loopClosedPoint_eq_iff_window_eq]
    exact fun j => ρ.window_mul_arc n j (hnp j) h'

/-- **An object that is no sum.**  The object `IC_l` at a fixed point that lies on the Schubert
variety of no dominant cocharacter is no sum of objects `IC_m` with `m` dominant. -/
theorem not_isSumOfIntersectionCohomology {A : ρ.SatakeCategory P}
    (hA : ρ.IsIntersectionCohomologySystem P l A)
    (h : ∀ m, P.IsDominant m → ∀ n, N ≤ n →
      ρ.loopClosedPoint n (P.loopPoint l) ∉ ρ.schubertVariety P n m) :
    ¬ ρ.IsSumOfIntersectionCohomology P A := by
  obtain ⟨a, ha⟩ := hA
  have hA' : ∀ n, a ≤ n → IsIntermediateExtensionOfStructure (ρ.latticeAmbient n k)
      {ρ.loopClosedPoint n (P.loopPoint l)} (StableSystem.obj A.obj n) := fun n hn =>
    schubertCell_of_fixed ρ P hl (ha n hn).1 ▸ (ha n hn).2
  have hx : ∀ n, IsClosed {ρ.loopClosedPoint n (P.loopPoint l)} := fun n =>
    ρ.isClosed_loopClosedPoint _
  rintro ⟨r, m, B, hB, b, rfl, ⟨hb⟩⟩
  have hι : ∀ i, b.ι i = 0 := fun i => by
    obtain ⟨hm, c, hc⟩ := hB i
    obtain ⟨f, hf⟩ := StableSystem.Hom.mk_surjective (b.ι i).hom
    refine InducedCategory.Hom.ext (hf.symm.trans ?_)
    change StableSystem.Hom.mk f = StableSystem.Hom.mk 0
    refine StableSystem.Hom.mk_eq_mk.2 ⟨a + c + N, fun n hn => ?_⟩
    refine LanglandsSatake.eq_zero_of_isZeroOn_sup (eq_top_iff.2 fun y _ => ?_)
      (hc n (by omega)).2.2.1 (hA' n (by omega)).2.1 _
    by_cases hy : y = ρ.loopClosedPoint n (P.loopPoint l)
    · subst hy
      exact Or.inr fun hy => h _ hm n (by omega)
        (closure_minimal Set.sdiff_subset isClosed_closure hy)
    · exact Or.inl fun hc => hy ((hx n).closure_eq.subset hc)
  have hid : 𝟙 b.pt = 0 := hb.isColimit.hom_ext fun ⟨i⟩ => by
    change b.ι i ≫ 𝟙 _ = b.ι i ≫ 0
    rw [hι i, zero_comp, zero_comp]
  obtain ⟨c, hc⟩ := StableSystem.Hom.mk_eq_mk.1 (show StableSystem.Hom.id k b.pt.obj =
    StableSystem.Hom.mk 0 from congrArg InducedCategory.Hom.hom hid)
  have h0 := (IsZero.iff_id_eq_zero _).2 (hc (a + c) (by omega))
  exact (exists_isZeroOn_iff_ne ρ (hx _) (hA' (a + c) (by omega))).1
    ⟨⊤, trivial, fun V _ => subsingleton_sections_of_isZero h0 V⟩ rfl

end Object

omit [CharZero k] in
/-- Loops whose windows have other dimensions do not accumulate at the point of a loop. -/
theorem loopClosedPoint_notMem_closure {S : Set (LoopGroup k H k)} {g : LoopGroup k H k}
    {j : Fin ρ.count}
    (h : ∀ g' ∈ S, Module.finrank k (ρ.window N g' j) ≠ Module.finrank k (ρ.window N g j)) :
    ρ.loopClosedPoint N g ∉ closure (ρ.loopClosedPoint N '' S) := by
  intro hx
  obtain ⟨d, J, hJ, y, hy⟩ := ρ.exists_pointMatrix g N
  have := ρ.isOpenImmersion_standardChart N k hJ
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨_, ⟨p, rfl⟩, g', hg', hp⟩ := mem_closure_iff.1 hx _
    (ρ.standardChart N k hJ).opensRange.isOpen
      ⟨_, ((ρ.loopClosedPoint_eq_standardChart_iff hJ g y).2 hy).symm⟩
  have hpc : p ∈ closedPoints _ := by
    rw [← (ρ.standardChart N k hJ).isOpenEmbedding.preimage_closedPoints, Set.mem_preimage, ← hp]
    exact ρ.isClosed_loopClosedPoint g'
  obtain ⟨z, rfl⟩ := MvPolynomial.exists_pointToPoint hpc
  refine h g' hg' ?_
  have hrank : ∀ z : Grassmannian.ProductVariables J → k,
      Module.finrank k (Submodule.span k (Set.range (ρ.pointMatrix J z j).row)) = d j := fun z => by
    have hli : LinearIndependent k (ρ.pointMatrix J z j).row :=
      LinearIndependent.of_comp (LinearMap.funLeft k k (J j))
        (Matrix.linearIndependent_rows_iff_isUnit.2
          ((Matrix.isUnit_iff_isUnit_det _).2 (ρ.isUnit_det_pointMatrix hJ z j)))
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  rw [(ρ.loopClosedPoint_eq_standardChart_iff hJ g' z).1 hp j, hy j, hrank, hrank]

end SatakeTheory

end
