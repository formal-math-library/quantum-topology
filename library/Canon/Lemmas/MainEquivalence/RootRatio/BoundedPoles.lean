import Canon.Lemmas.LanglandsTheory.RunPush.SectionsBaseChange
import Canon.Lemmas.MainEquivalence.InducedRoots.ChartedParts
import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscLattice

/-!
# Sections off a point have poles of bounded order

A section off the point of a disc of the bundle of a representation becomes one of the bundle on the
disc after multiplication by a power of the coordinate.  For the sections of another bundle that
agrees off the point the power is bounded.

## Main results

* `MainEquivalence.BundleSections.isBaseChangeMap_pullback`: restriction of sections is a change of
  base.
* `MainEquivalence.exists_pow_smul_mem_bundleRange`
* `MainEquivalence.exists_deepRange_le`: multiples of the sections of one bundle by a high power are
  multiples of those of another by a given one.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor ClassicalLanglands
  LanglandsStatement LanglandsSpectral SatakeTheory
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsTheory.PointsDescend (toPunctureAll)
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OneLabel (wholeDisc wholeDisc_punctured)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- **Restriction of sections on discs is a change of base** along the restriction of functions. -/
theorem BundleSections.isBaseChangeMap_pullback [IsProper X.hom] {V : FDComod.{u, u} k H}
    {D D' : PuncturedDiscData X}
    {P : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D))}
    {P' : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D'))} {f : D ⟶ D'}
    (e : MapOver (testHom (functionsFunctor.map f)) P' P) :
    (functionsFunctor.map f).hom.toRingHom.IsBaseChangeMap
      (pullback (V := V) f e).toAddMonoidHom := by
  have hbc := isBaseChangeMap_comparisonHom (U := ⊤) (U' := ⊤) e V (isAffineOpen_top _)
    (isAffineOpen_top _) le_top
  let α := fun D : PuncturedDiscData X =>
    (Scheme.ΓSpecIso (CommRingCat.of (functionsFunctor.obj D))).commRingCatIsoToRingEquiv
  let eM : Γ(P.associatedBundle V, ⊤) ≃+ BundleSections V D P := AddEquiv.refl _
  let eN : Γ(P'.associatedBundle V, ⊤) ≃+ BundleSections V D' P' := AddEquiv.refl _
  refine hbc.of_addEquiv (α D) (α D') (fun r => ?_) eM eN (fun r x => ?_) (fun r x => ?_)
    (fun x => (comparisonHom_le_rfl e V ⊤ x).symm)
  · have h : (testHom (functionsFunctor.map f)).left.appLE ⊤ ⊤ le_top ≫
        (Scheme.ΓSpecIso (CommRingCat.of (functionsFunctor.obj D'))).hom =
      (Scheme.ΓSpecIso (CommRingCat.of (functionsFunctor.obj D))).hom ≫
        CommRingCat.ofHom (functionsFunctor.map f).hom.toRingHom := by
      refine Eq.trans ?_ (Scheme.ΓSpecIso_naturality _)
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) r).symm
  · change _ = DiscSections.globalHom D (globalInv D r) • x
    rw [globalHom_globalInv]
    rfl
  · change _ = DiscSections.globalHom D' (globalInv D' r) • x
    rw [globalHom_globalInv]
    rfl

/-- The sections on a disc are finitely generated. -/
theorem BundleSections.moduleFinite [IsProper X.hom] (V : FDComod.{u, u} k H)
    (D : PuncturedDiscData X)
    (P : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D))) :
    Module.Finite (functionsFunctor.obj D) (BundleSections V D P) := by
  obtain ⟨S, hS⟩ := ((P.isTorsorAction.isLocallyFreeOfRank_associatedBundle
    V).isVectorBundle.moduleFinite (isAffineOpen_top _)).fg_top
  refine ⟨⟨S, Submodule.eq_top_iff'.2 fun x => ?_⟩⟩
  induction hS.ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    rw [← globalHom_globalInv c]
    exact Submodule.smul_mem _ (globalInv D c) hx

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {A : ChainPoint.{u, w} X (hopfGroup k H)} {W : FDComod.{u, u} k H}
  {hA : (colour A.operation).isHecke = true} {i : 𝒜.Chart} (hi : 𝒜.mem i (wholeDisc A))
  (hone : (wholeDisc A).points.card = 1)

include hi hone in
/-- A function off the point has a pole of finite order. -/
theorem exists_pow_outerCoordinate_mul (c : functionsFunctor.obj ((topNode hA).disc A.points)) :
    ∃ (N : ℕ) (a : functionsFunctor.obj (wholeDisc A)), outerCoordinate 𝒜 A hA i ^ N * c =
      (functionsFunctor.map (toPunctureAll (wholeDisc A))).hom a := by
  obtain ⟨E, hE⟩ := DiscExpansion.exists_series_eq_X (wholeDisc_punctured A) hone
    (𝒜.span_coordinate hi (wholeDisc_punctured A) hone)
  obtain ⟨w, hw⟩ := E.exists_inverse hE
  obtain ⟨N, a, ha⟩ := E.exists_eq_pow_mul hE hw c
  refine ⟨N, a, ?_⟩
  rw [ha, outerCoordinate, ← mul_assoc, ← mul_pow, mul_comm _ w, hw, one_pow, one_mul]

omit [IsAlgClosed k] in
/-- Multiples of sections around the point by functions around it. -/
theorem smul_mem_bundleRange {m : ChainNode A.operation} (a : functionsFunctor.obj (wholeDisc A))
    {y : OuterBundle A W hA} (hy : y ∈ bundleRange W hA m) :
    (functionsFunctor.map (toPunctureAll (wholeDisc A))).hom a • y ∈ bundleRange W hA m := by
  obtain ⟨y, rfl⟩ := hy
  exact ⟨(show functionsFunctor.obj (A.discOn Set.univ) from a) • y,
    (BundleSections.pullback _ (A.restrict (le_topNode hA m ∅))).map_smulₛₗ _ _⟩

omit [IsAlgClosed k] in
/-- Higher powers of the coordinate. -/
theorem pow_smul_mem_bundleRange {m : ChainNode A.operation} {N M : ℕ} (h : N ≤ M)
    {y : OuterBundle A W hA} (hy : outerCoordinate 𝒜 A hA i ^ N • y ∈ bundleRange W hA m) :
    outerCoordinate 𝒜 A hA i ^ M • y ∈ bundleRange W hA m := by
  have e := smul_mem_bundleRange (𝒜.coordinate i (wholeDisc A) ^ (M - N)) hy
  rw [map_pow, smul_smul] at e
  rw [← Nat.sub_add_cancel h, pow_add]
  exact e

include hi hone in
/-- **A section off the point has a pole of finite order.** -/
theorem exists_pow_smul_mem_bundleRange (m : ChainNode A.operation) (x : OuterBundle A W hA) :
    ∃ N, outerCoordinate 𝒜 A hA i ^ N • x ∈ bundleRange W hA m := by
  induction (BundleSections.isBaseChangeMap_pullback (V := W) (A.restrict
    (n := m.around Set.univ) (le_topNode hA m ∅))).span_range.ge (Submodule.mem_top (x := x))
      using Submodule.span_induction with
  | mem x hx => exact ⟨0, by rw [pow_zero, one_smul]; exact hx⟩
  | zero => exact ⟨0, by rw [smul_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hx⟩ := hx
    obtain ⟨M, hy⟩ := hy
    refine ⟨max N M, ?_⟩
    rw [smul_add]
    exact add_mem (pow_smul_mem_bundleRange (le_max_left N M) hx)
      (pow_smul_mem_bundleRange (le_max_right N M) hy)
  | smul c x _ hx =>
    obtain ⟨N, hx⟩ := hx
    obtain ⟨M, a, ha⟩ := exists_pow_outerCoordinate_mul (hA := hA) hi hone c
    have e := smul_mem_bundleRange a hx
    rw [← ha, smul_smul, mul_right_comm, ← pow_add, ← smul_smul] at e
    exact ⟨M + N, e⟩

include hi hone in
/-- The sections of a bundle have poles of bounded order in another one. -/
theorem exists_forall_pow_smul_mem (n m : ChainNode A.operation) :
    ∃ N, ∀ x ∈ bundleRange W hA n, outerCoordinate 𝒜 A hA i ^ N • x ∈ bundleRange W hA m := by
  obtain ⟨S, hS⟩ := (BundleSections.moduleFinite W (A.discOn Set.univ)
    (A.torsor (n.around Set.univ))).fg_top
  let ρ := BundleSections.pullback (V := W) _ (A.restrict (n := n.around Set.univ)
    (le_topNode hA n ∅))
  choose N hN using fun s => exists_pow_smul_mem_bundleRange (W := W) (hA := hA) hi hone m (ρ s)
  suffices h : ∀ x, outerCoordinate 𝒜 A hA i ^ S.sup N • ρ x ∈ bundleRange W hA m from
    ⟨_, fun _ ⟨x, hx⟩ => hx ▸ h x⟩
  intro x
  induction hS.ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
  | mem x hx => exact pow_smul_mem_bundleRange (Finset.le_sup hx) (hN x)
  | zero =>
    rw [map_zero, smul_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, smul_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [map_smulₛₗ, smul_comm]
    exact smul_mem_bundleRange c hx

include hi hone in
/-- **Two bundles that agree off the point** contain multiples of each other. -/
theorem exists_deepRange_le (n m : ChainNode A.operation) (e : ℕ) :
    ∃ e', deepRange W hA n e' ≤ deepRange W hA m e := by
  obtain ⟨N, hN⟩ := exists_forall_pow_smul_mem (W := W) (hA := hA) hi hone n m
  refine ⟨e + N, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (mem_deepRange_iff hi hone).1 hx
  exact (mem_deepRange_iff hi hone).2 ⟨_, hN y hy, by rw [smul_smul, pow_add]⟩

end MainEquivalence
