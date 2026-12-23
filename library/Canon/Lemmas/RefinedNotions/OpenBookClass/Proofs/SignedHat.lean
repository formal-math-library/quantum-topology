/-
The signed hat complexes of a diagram and of its structures.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.HatEntries
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.IntegralDegreeSpread
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.PlusSquare
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TriangleLabels

/-!
# The signed hat complexes of a diagram

On an admissible diagram the hat complex over the integers of all generators contains those of the
structures.  So a number that bounds the differences of the degrees of homogeneous cycles that are
no boundaries in one structure bounds them in the whole complex.

## Main results

* `RefinedNotions.OpenBookClass.signedCoefficients_eq_sums`: the coefficients.
* `RefinedNotions.OpenBookClass.exists_degree`: degrees on a rational homology sphere.
* `RefinedNotions.OpenBookClass.exists_signed_hat_eq`: low cycles are boundaries.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis Manifold3 Finsupp
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open FloerAnalysis.Degeneration (Cls)
open FurtherProofs.OpenBook FurtherProofs.ContactClass

noncomputable section

namespace RefinedNotions.OpenBookClass

section Diagram

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- Where a coefficient of the signed differential is not zero, there is a class of discs. -/
theorem exists_class_of_signedCoefficients_ne_zero {or : D.Orientations} {J : D.StructurePath}
    {G : Set D.Generator} {x y : G} {n : ℤ} (h : signedCoefficients or J G x y n ≠ 0) :
    ∃ φ : Cls D.lower D.upper x.1 y.1, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n := by
  by_contra! hc
  refine h ?_
  unfold signedCoefficients AnalyticDiagram.integralHomology.count
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ =>
      if_neg fun hφ => hc φ ((hφ.1 1).2 rfl) ((hφ.2 n).2 rfl)

/-- The signed hat differential has the same entries for all sets of generators. -/
theorem signed_hat_inclusion {or : D.Orientations} {J : D.StructurePath} {G G' : Set D.Generator}
    (h : G ⊆ G') (x x' : G × Flavour.hat.levels) :
    levelDifferential (signedCoefficients or J G) Flavour.hat.levels (single x 1) x' =
      levelDifferential (signedCoefficients or J G') Flavour.hat.levels
        (single (Prod.map (inclusion h) id x) 1) (Prod.map (inclusion h) id x') := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have h1 := levelMap_hat_single (signedCoefficients or J G) x x'
  have h2 := levelMap_hat_single (signedCoefficients or J G') (Prod.map (inclusion h) id x)
    (Prod.map (inclusion h) id x')
  exact h1.trans h2.symm

/-- The domains between the generators of an admissible diagram are an antichain. -/
theorem hasDomainAntichain {hd : 0 < D.genus + 1 - 1}
    (hadm : IsAdmissibleDiagram univ D.lower D.upper {D.basepoint}) (G : Set D.Generator) :
    FlavourLevels.HasDomainAntichain (pointed D hd) G :=
  FlavourLevels.hasDomainAntichain_of_isAdmissible (D := pointed D hd)
    ((congrArg (IsAdmissibleDiagram univ D.lower D.upper) range_const).mpr hadm) G

section Regular

variable {hd : 0 < D.genus + 1 - 1} {J : D.StructurePath} (hJ : IsRegular D hd J)
  (hadm : IsAdmissibleDiagram univ D.lower D.upper {D.basepoint}) (or : D.Orientations)
include hJ hadm

/-- **The signed coefficients of an admissible diagram** are sums over discs. -/
theorem signedCoefficients_eq_sums {G : Set D.Generator} (x y : G) (n : ℤ) :
    signedCoefficients or J G x y n = signedSums or J G x y n :=
  congrFun₃ (signedCoefficients_eq_weightCount hJ (hasDomainAntichain hadm G) or).2 x y n

/-- The signed hat differential of a structure squares to zero. -/
theorem signed_hat_eq_zero [CompactSpace Y] {t : Manifold.VectorFieldClass (𝓡 3) Y}
    (v : D.spinGenerators t × Flavour.hat.levels →₀ ℤ) :
    levelDifferential (signedCoefficients or J (D.spinGenerators t)) Flavour.hat.levels
      (levelDifferential (signedCoefficients or J (D.spinGenerators t)) Flavour.hat.levels v) =
        0 := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  exact levelDifferential_hat_eq_zero (fun _ _ _ hn => if_pos hn)
    (levelDifferential_plus_comp_self_of_antichain hJ (hasDomainAntichain hadm _) or) v

end Regular

/-- Cycles are boundaries where the hat group is trivial. -/
theorem exists_hat_eq_of_subsingleton {or : D.Orientations} {J : D.StructurePath}
    {G : Set D.Generator} (h : Subsingleton (D.integralHomology or J Flavour.hat G))
    {v : G × Flavour.hat.levels →₀ ℤ}
    (hv : levelDifferential (signedCoefficients or J G) Flavour.hat.levels v = 0) :
    ∃ b, levelDifferential (signedCoefficients or J G) Flavour.hat.levels b = v := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  exact (PolynomialHomology.cycleClass_eq_zero
    (ContactCurves.CobordismReduction.commute_lowerLevel_hat _)).1
      (h.elim (PolynomialHomology.cycleClass _ v hv) 0)

/-- **Degrees on a rational homology sphere**, for all points of the symmetric product. -/
theorem exists_degree [CompactSpace Y] (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hg : 0 < D.genus) : ∃ M : D.SymProduct → ℤ,
      (∀ (x y : D.SymProduct) (φ : WhitneyClass (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x y) (μ m : ℤ),
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ m →
            M x - M y = μ - 2 * m) ∧
      ∀ G, D.IsRelativeGrading G fun x => M x.1 := by
  classical
  obtain ⟨M, hM⟩ := RationalGrading.exists_isRelativeGrading hY D hg
  let M' : D.SymProduct → ℤ := fun x =>
    if h : x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper) then M ⟨x, h⟩ else 0
  have hM' (x : D.Generator) : M' x.1 = M x := dif_pos x.2
  refine ⟨M', fun x y φ μ m hμ hm => ?_, fun G => ?_⟩
  · obtain ⟨hx, hy⟩ := mem_of_whitneyClass φ
    have h : M ⟨x, hx⟩ - M ⟨y, hy⟩ ≡ μ - 2 * m [ZMOD (D.gradingIndeterminacy univ : ℤ)] :=
      hM univ ⟨x, hx⟩ trivial ⟨y, hy⟩ trivial φ μ m hμ hm
    rw [RationalGrading.gradingIndeterminacy_eq_zero hY D hg univ, Nat.cast_zero,
      Int.modEq_zero_iff] at h
    exact (congrArg₂ (· - ·) (hM' ⟨x, hx⟩) (hM' ⟨y, hy⟩)).trans h
  · exact (funext hM' : (fun x : D.Generator => M' x.1) = M) ▸ hM G

end Diagram

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {J : D.StructurePath}

/-- The signed hat complex of a structure is part of that of all generators. -/
theorem mapDomain_signed_hat {o : D.Orientations} (t : X.SpinClass)
    (v : D.spinGenerators t × Flavour.hat.levels →₀ ℤ) :
    (levelDifferential (signedCoefficients o J (D.spinGenerators t)) Flavour.hat.levels v).mapDomain
        (Prod.map (inclusion (subset_univ _)) id) =
      levelDifferential (signedCoefficients o J univ) Flavour.hat.levels
        (v.mapDomain (Prod.map (inclusion (subset_univ _)) id)) := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  refine mapDomain_apply_of_closed ((inclusion_injective _).prodMap injective_id)
    (signed_hat_inclusion (subset_univ _)) (fun x z hz => ?_) v
  refine (levelMap_hat_single _ (Prod.map (inclusion (subset_univ _)) id x) z).trans ?_
  by_contra h
  obtain ⟨φ, -⟩ := exists_class_of_signedCoefficients_ne_zero h
  exact hz ⟨(⟨z.1.1, (SpinClass.mem_spinGenerators_iff_joined D x.1.2).2 ⟨φ⟩⟩, z.2), rfl⟩

/-- **Low cycles are boundaries.**  Let the point `v₀` be a cycle and no boundary, and let `s` bound
the differences of the degrees of such cycles in its structure.  Then the cycles over the integers
whose degree is less than that of `v₀` by a multiple of `s` are boundaries. -/
theorem exists_signed_hat_eq {o : D.Orientations} {M : D.Generator → ℤ} {s : ℤ}
    {v₀ : (univ : Set D.Generator)} {t : X.SpinClass}
    (ht : v₀.1 ∈ D.spinGenerators t)
    (hs : ∀ (v v' : D.spinGenerators t × Flavour.hat.levels →₀ ℤ) (e e' : ℤ),
      IsEssentialCycle o J M v e → IsEssentialCycle o J M v' e' → |e - e'| < s)
    (h0 : levelDifferential (signedCoefficients o J univ) Flavour.hat.levels
      (single (v₀, ⟨0, rfl⟩) 1) = 0)
    (hne : ∀ b, levelDifferential (signedCoefficients o J univ) Flavour.hat.levels b ≠
      single (v₀, ⟨0, rfl⟩) 1)
    {v : ↥(univ : Set D.Generator) × Flavour.hat.levels →₀ ℤ} {e : ℤ} (he : e < M v₀)
    (hes : e ≡ M v₀ [ZMOD s])
    (hv : levelDifferential (signedCoefficients o J univ) Flavour.hat.levels v = 0)
    (hve : ∀ y, v y ≠ 0 → M y.1 = e ∧ Nonempty (Cls D.lower D.upper v₀.1 y.1.1)) :
    ∃ b, levelDifferential (signedCoefficients o J univ) Flavour.hat.levels b = v := by
  let i : D.spinGenerators t × Flavour.hat.levels →
    ↥(univ : Set D.Generator) × Flavour.hat.levels := Prod.map (inclusion (subset_univ _)) id
  have hi : Injective i := (inclusion_injective _).prodMap injective_id
  have hmem {y : ↥(univ : Set D.Generator) × Flavour.hat.levels} (hy : y.1.1 ∈ D.spinGenerators t) :
      y ∈ range i := ⟨(⟨y.1.1, hy⟩, y.2), rfl⟩
  have hδ := mapDomain_signed_hat (o := o) (J := J) t
  by_contra! hb
  -- both cycles are essential in the structure
  have key {w : ↥(univ : Set D.Generator) × Flavour.hat.levels →₀ ℤ} {e : ℤ}
      (hw : levelDifferential (signedCoefficients o J univ) Flavour.hat.levels w = 0)
      (hwb : ∀ b, levelDifferential (signedCoefficients o J univ) Flavour.hat.levels b ≠ w)
      (hwe : ∀ y, w y ≠ 0 → M y.1 = e ∧ Nonempty (Cls D.lower D.upper v₀.1 y.1.1)) :
      IsEssentialCycle o J M (w.comapDomain i hi.injOn) e := by
    have h : (w.comapDomain i hi.injOn).mapDomain i = w :=
      mapDomain_comapDomain i hi w fun y hy =>
        hmem ((SpinClass.mem_spinGenerators_iff_joined D ht).2 (hwe y (mem_support_iff.1 hy)).2)
    exact ⟨mapDomain_injective hi ((hδ _).trans ((congrArg _ h).trans (hw.trans
      mapDomain_zero.symm))), fun y hy => (hwe (i y) hy).1,
      fun b hb => hwb (b.mapDomain i) ((hδ b).symm.trans ((congrArg (mapDomain i) hb).trans h))⟩
  have h1 := hs _ _ _ _ (key h0 hne (e := M v₀) fun y hy => by
    obtain rfl : (v₀, ⟨0, rfl⟩) = y := by
      by_contra hy'
      exact hy (single_eq_of_ne fun e => hy' e.symm)
    exact ⟨rfl, (SpinClass.mem_spinGenerators_iff_joined D ht).1 ht⟩) (key hv hb hve)
  rw [abs_of_pos (by linarith)] at h1
  obtain ⟨k, hk⟩ := hes.dvd
  have hs0 : 0 < s := by linarith
  have : 0 < k := by
    by_contra! hk0
    nlinarith
  nlinarith

end RefinedNotions.OpenBookClass

end
