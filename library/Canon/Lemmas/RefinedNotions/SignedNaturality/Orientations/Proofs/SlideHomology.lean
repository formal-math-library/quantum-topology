/-
The homology of the nice model of a slide for the absolute signs.
-/
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.FiniteHatOrbit
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.CoordinateSystem
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.ChainLaws
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.Proofs.HatMatrix
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.Proofs.NiceCycles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.Proofs.SlideUnit
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.FreeHomology
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.TopStrips

/-!
# The homology of the nice model of a slide

On a flat frame the circles before a slide and the nice family have homology without torsion for the
absolute signs, at some regular path.  The signs of the polygons of the nice model show this for all
coordinate systems of orientations, and the absolute orientations are one of these.

## Main results

* `RefinedNotions.exists_isRegularPath_isTorsionFree`: the path.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.HS FarFloer.Signs
open FarFloer.Based (paths_subset_tamed hatSigned hatGroup Systems HasHatPairSums)
open RefinedNotions.SignedNaturality
open FurtherProofs.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

section Algebra

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The quotient by the boundaries has no torsion when the homology has none. -/
theorem isTorsionFree_quotient_range {C : Type*} [AddCommGroup C] [Module R C]
    [Module.IsTorsionFree R C] {d : C →ₗ[R] C} (hsq : ∀ s, d (d s) = 0) (h : Module.IsTorsionFree R
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))) :
    Module.IsTorsionFree R (C ⧸ LinearMap.range d) := by
  rw [isTorsionFree_quotient_iff] at h ⊢
  intro r hr s hs
  have h0 : r • d s = 0 := by
    obtain ⟨t, ht⟩ := hs
    rw [← map_smul, ← ht, hsq]
  exact h r hr ⟨s, (smul_eq_zero_iff_right hr).1 h0⟩ hs

/-- The quotient by the image of a block of a matrix has no torsion when that of the matrix has
none. -/
theorem isTorsionFree_of_block {G H : Type*} [Finite G] {c : G → G → R} {f : H → G}
    (hf : Injective f) (hc : ∀ x y, c x y ≠ 0 → (x ∈ range f ↔ y ∈ range f))
    (h : Module.IsTorsionFree R ((G →₀ R) ⧸ LinearMap.range (matrixMap c))) :
    Module.IsTorsionFree R
      ((H →₀ R) ⧸ LinearMap.range (matrixMap fun x y => c (f x) (f y))) := by
  have := Finite.of_injective f hf
  have key (u : G →₀ R) (y : H) : matrixMap c u (f y) =
      matrixMap (fun x y => c (f x) (f y)) (u.comapDomain f hf.injOn) y := by
    rw [matrixMap_apply, matrixMap_apply, ← finsum_mem_univ]
    exact (finsum_mem_inter_support_eq' _ _ (range f) fun x hx => iff_of_true trivial
      ((hc x _ (right_ne_zero_of_mul hx)).2 (mem_range_self y))).trans (finsum_mem_range hf)
  rw [isTorsionFree_quotient_iff] at h ⊢
  rintro r hr s ⟨t, ht⟩
  have hs : r • s.mapDomain f ∈ LinearMap.range (matrixMap c) := by
    refine ⟨t.mapDomain f, Finsupp.ext fun y => ?_⟩
    by_cases hy : y ∈ range f
    · obtain ⟨y, rfl⟩ := hy
      rw [key, Finsupp.comapDomain_mapDomain f hf, ht, Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.mapDomain_apply hf]
    · rw [matrixMap_apply, Finsupp.smul_apply, Finsupp.mapDomain_of_notMem_range _ _ hy, smul_zero]
      refine (finsum_congr fun x => ?_).trans finsum_zero
      by_contra hne
      have hx := mt (hc x y (right_ne_zero_of_mul hne)).1 hy
      exact left_ne_zero_of_mul hne (Finsupp.mapDomain_of_notMem_range _ _ hx)
  obtain ⟨u, hu⟩ := h r hr _ hs
  exact ⟨u.comapDomain f hf.injOn, Finsupp.ext fun y => by
    rw [← key, hu, Finsupp.mapDomain_apply hf]⟩

end Algebra

/-- The absolute numbers of discs between the generators of a closed set have homology without
torsion when the signed hat group of the absolute orientations is free. -/
theorem isTorsionFree_of_free_hatGroup {D : FarFloer.Based.BasedDiagram}
    {A : FarFloer.Based.AnalyticData D} (hl : IsSmoothFamily D.lower) (hu : IsSmoothFamily D.upper)
    (hx : Crosses D.lower D.upper) (m : Fin D.k) (hk : ∀ i, i = m)
    {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : A.IsPath P) (hfin : ∀ x y : D.Generator, Finite (HatOrbit P x y)) :
    let o := restrictPaths (discOrientation hl hu hx) (paths_subset_tamed A)
    hatSigned o P ∘ₗ hatSigned o P = 0 → Module.Free ℤ (hatGroup o P) → ∀ {S : Set D.Generator},
      (∀ x y : D.Generator, (absoluteRule D.Surface D.d).discCount (D.w m) P x y ≠ 0 →
        (x ∈ S ↔ y ∈ S)) → Module.IsTorsionFree ℤ ((S →₀ ℤ) ⧸ LinearMap.range
          (matrixMap fun x y : S => (absoluteRule D.Surface D.d).discCount (D.w m) P x.1 y.1)) := by
  intro o hsq h S hS
  have := D.finite_generator
  have hhom : Module.IsTorsionFree ℤ (_ ⧸ LinearMap.range (hatSigned o P)) :=
    isTorsionFree_quotient_range (fun s => LinearMap.congr_fun hsq s)
      (inferInstanceAs (Module.IsTorsionFree ℤ (hatGroup o P)))
  have hmat : hatSigned o P = matrixMap fun x y : ↥(univ : Set D.Generator) =>
      (absoluteRule D.Surface D.d).discCount (D.w m) P x.1 y.1 :=
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun y =>
      (hatSigned_discOrientation hl hu hx m hk hP x y (hfin x.1 y.1)).trans
        ((matrixMap_single_apply _ x 1 y).trans (one_mul _)).symm
  rw [hmat] at hhom
  let f (x : S) : ↥(univ : Set D.Generator) := ⟨x.1, mem_univ _⟩
  have hf (x) : x ∈ range f ↔ x.1 ∈ S :=
    ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨x.1, h⟩, rfl⟩⟩
  exact isTorsionFree_of_block
    (c := fun x y : ↥(univ : Set D.Generator) =>
      (absoluteRule D.Surface D.d).discCount (D.w m) P x.1 y.1)
    (f := f) (fun x y h => Subtype.ext (congrArg (·.1) h))
    (fun x y hne => (hf x).trans ((hS x.1 y.1 hne).trans (hf y).symm)) hhom

/-- **The nice pair of a slide** on a flat frame has a regular path at which the absolute signs give
homology without torsion. -/
theorem exists_isRegularPath_isTorsionFree [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N}
    {i j : Fin N} (hij : i ≠ j) (Δ : MultiAnalyticData D) (m : Fin D.k) (hk : D.k = 1)
    {K : Set D.Surface} (hw : range D.w ⊆ K) {B : SlideFrame D.Surface D.d K} {e δ : ℝ} {E : ℂ → ℂ}
    {χ : OpenPartialHomeomorph D.Surface ℂ} (h : IsFlatFrame B e δ E χ) (hδ : 0 < δ)
    (he : B.shape.IsPictureSmall e (frameMargin B)) (heδ : e < B.δ) (hi : D.curve i = B.coreCurve)
    (hj : D.curve j = niceAt B e 1) :
    ∃ P, Δ.IsRegularPath 3 i j hij P ∧ Module.IsTorsionFree ℤ
      ((torsionGenerators D m i j →₀ ℤ) ⧸
        LinearMap.range ((absoluteRule _ _).differential m P (torsionGenerators D m i j))) := by
  let Q := D.pair i j hij
  let A := Δ.pairData i j hij
  have hl : IsSmoothFamily Q.lower := ⟨Q.isCurveFamily_lower, Q.contMDiff_lower⟩
  have hu : IsSmoothFamily Q.upper := ⟨Q.isCurveFamily_upper, Q.contMDiff_upper⟩
  obtain ⟨R, hR⟩ := FarFloer.Based.exists_isFramed (D := toBasedDiagram Q) he heδ hi hj hw
  have ho := isCoordinateSystem_discOrientation hl hu Q.crosses
  have ht := paths_subset_tamed (toBasedData A)
  obtain ⟨O, hO, hnear⟩ := eventually_iff_exists_mem.1 (eventually_nhdsWithin_iff.1
    (eventually_niceCycles R (toBasedData A) (restrictPaths (discOrientation hl hu Q.crosses) ht)
      (fun _ _ _ => rfl)
      (fun _ _ _ _ h h' hne => polygonSign_eq_neg_of_isFramed he hR A ho ht h h' hne)
      (polygonSign_mul_eq_one h hδ he heδ hR A ho ht)))
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨P, hPO, hP, hgen⟩ := A.toNearlySymmetricData.exists_generic_near_complexStructure
    (A.toNearlySymmetricData.holdsForGenericPath_forall (ι := Fin 3) (P := fun k J => match k with
      | 0 => Δ.IsRegularPath 3 i j hij J
      | 1 => (toBasedDiagram Q).IsHatRegular 3 J
      | 2 => ∀ o : Systems (toBasedData A),
          HasHatPairSums o J ∧ hatSigned o J ∘ₗ hatSigned o J = 0) fun k => by
        fin_cases k
        exacts [Δ.holdsForGenericPath_isRegularPath hp hp' hij,
          (toBasedData A).holdsForGenericPath_isHatRegular hp hp',
          FarFloer.Based.holdsForGenericPath_hasHatPairSums (toBasedData A) R.isAdmissible
            (hasEndDirections _)]) hO
  have hk' (l : Fin D.k) : l = m := Fin.ext (by omega)
  obtain ⟨hpairs, hsq⟩ := hgen 2 (restrictPaths (discOrientation hl hu Q.crosses) ht)
  exact ⟨P, hgen 0, isTorsionFree_of_free_hatGroup (A := toBasedData A) hl hu Q.crosses m hk' hP
    (finite_hatOrbit (toBasedData A) hp hp' R.isAdmissible hP (hgen 1)) hsq
    ((hnear P hPO hP hpairs).2.2 hsq).1 fun x y hne =>
      SignRule.mem_iff_of_discs_ne_zero (isClassClosed_torsionGenerators m hij) hne⟩

end RefinedNotions
