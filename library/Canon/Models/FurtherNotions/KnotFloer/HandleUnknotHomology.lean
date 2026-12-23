/-
Model: the disks of a diagram of the unknot in `S² × S¹`.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.HatGroup
import Canon.Lemmas.FurtherNotions.SuturedPaths.DiscSigns
import Canon.Lemmas.FurtherNotions.SuturedPaths.SignedDiscs
import Canon.Models.FurtherNotions.KnotFloer.HandleUnknot
import Canon.FurtherNotions.KnotFloer.HatHomology.Sanity

/-!
# The disks of a diagram of the unknot

The Heegaard diagram of genus one of `S² × S¹` with two crossings has two bigons.  With both
basepoints outside the bigons it is a diagram of the unknot.  The bigons are the only disks of the
complex structure.  For a coherent system of orientations their signs are opposite or equal, and two
generic paths have the same homology, so the disks of a generic path cancel or give torsion.

## Main results

* `FurtherNotions.KnotFloer.HandleUnknot.isAdmissible`: the diagram is admissible.
* `FurtherNotions.KnotFloer.HandleUnknot.differential_eq`: the disks that avoid both basepoints.
* `FurtherNotions.KnotFloer.HandleUnknot.isRelativeGrading`: the gradings.
* `FurtherNotions.KnotFloer.HandleUnknot.holdsForGenericPath`: the disks of a generic path cancel
  exactly when the homology over the integers is free, and modulo two none are counted.
* `FurtherNotions.KnotFloer.HandleUnknot.isKnotDiagram_knotDiagram`: the diagram with its basepoints.
-/

open scoped Manifold ContDiff ENNReal
open Set hiding inclusion
open HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis FarFloer FarFloer.Based
open FurtherTheory.OrientationSystems FurtherTheory.OrientationSystems.SphereCircle
open SphereCircleFinger (offCircles inclusion)
open FloerTheory.SphereCircleVertex (upperRegion lowerRegion)

noncomputable section

namespace FurtherNotions.KnotFloer.HandleUnknot

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

open Classical in
/-- The degrees of the crossings: zero for the first and minus one for the second. -/
def degree (x : SymmetricProductSpace AngleTorus 1) : ℤ :=
  if x = SineBigon.upperGen.1 then 0 else -1

section Curves

variable {a b : Fin 1 → Set AngleTorus} (ha : a = range ∘ TorusSlopes.flat)
  (hb : b = range ∘ SineBigon.wave 1)

include ha hb

/-- Outside the bigons every class has multiplicity zero. -/
theorem isClassMultiplicity_iff {v : AngleTorus} (hv : v ∈ offCurves a b) (hu : v ∉ upperRegion)
    (hl : v ∉ lowerRegion) {x y : SymmetricProductSpace AngleTorus 1} (hx : x ∈ torus a ∩ torus b)
    (hy : y ∈ torus a ∩ torus b) (φ : WhitneyClass (torus a) (torus b) x y) (n : ℤ) :
    IsClassMultiplicity a b v φ n ↔ n = 0 := by
  subst ha hb
  obtain ⟨f, hf⟩ := exists_isDomain φ
  refine (hf v hv n).trans (Eq.congr_right ?_)
  have hd : FloerTheory.SphereCircleVertex.bigonDifference v = 0 := by
    rw [FloerTheory.SphereCircleVertex.bigonDifference, if_neg hu, if_neg hl]
  rcases SineBigon.eq_upperGen_or_eq_lowerGen ⟨x, hx⟩ with e | e <;>
    rcases SineBigon.eq_upperGen_or_eq_lowerGen ⟨y, hy⟩ with e' | e' <;>
    obtain rfl := congrArg Subtype.val e <;> obtain rfl := congrArg Subtype.val e'
  · obtain ⟨m, hm⟩ := FloerTheory.SphereCircleVertex.domain_loop (x := SineBigon.upperGen) hf
    rw [hm v hv, hd, mul_zero]
  · obtain ⟨m, hm⟩ := FloerTheory.SphereCircleVertex.domain_upperGen hf
    exact (hm v hv).2.2 hu hl
  · obtain ⟨g, hg, hg'⟩ := FloerTheory.SphereCircleVertex.exists_domain_upper
    obtain ⟨m, hm⟩ := FloerTheory.SphereCircleVertex.domain_loop (x := SineBigon.lowerGen)
      (isDomain_juxtapose SineBigon.lowerGen.2 SineBigon.upperGen.2 SineBigon.lowerGen.2 hf hg)
    have h : f v + g v = m * _ := hm v hv
    rwa [(hg' v hv).2 hu, add_zero, hd, mul_zero] at h
  · obtain ⟨m, hm⟩ := FloerTheory.SphereCircleVertex.domain_loop (x := SineBigon.lowerGen) hf
    rw [hm v hv, hd, mul_zero]

/-- The classes counted for a basepoint outside the bigons are those of index one, and they have
multiplicity zero. -/
theorem isCounted_iff {v : AngleTorus} (hv : v ∈ offCurves a b) (hu : v ∉ upperRegion)
    (hl : v ∉ lowerRegion) {x y : SymmetricProductSpace AngleTorus 1} (hx : x ∈ torus a ∩ torus b)
    (hy : y ∈ torus a ∩ torus b) (φ : WhitneyClass (torus a) (torus b) x y) (n : ℤ) :
    AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk a b v φ n ↔
      IsMaslovIndex a b φ 1 ∧ n = 0 := by
  have hm := isClassMultiplicity_iff ha hb hv hu hl hx hy φ
  refine ⟨fun h => ⟨(h.1 1).2 rfl, ((h.2 0).1 ((hm 0).2 rfl)).symm⟩, ?_⟩
  rintro ⟨h, rfl⟩
  refine ⟨fun μ => ?_, hm⟩
  subst ha hb
  have h1 := SineBigon.isMaslovIndex_iff_height ⟨x, hx⟩ ⟨y, hy⟩ φ
  exact (h1 μ).trans (by rw [(h1 1).1 h])

/-- The Maslov index of a class is the difference of the degrees of its ends. -/
theorem isMaslovIndex_iff {x y : SymmetricProductSpace AngleTorus 1} (hx : x ∈ torus a ∩ torus b)
    (hy : y ∈ torus a ∩ torus b) (φ : WhitneyClass (torus a) (torus b) x y) (μ : ℤ) :
    IsMaslovIndex a b φ μ ↔ μ = degree x - degree y := by
  subst ha hb
  have h : ∀ u : SineBigon.Gen, SineBigon.crossingHeight u = degree u.1 + 1 := fun u => by
    by_cases hu : u = SineBigon.upperGen
    · rw [hu, SineBigon.crossingHeight_upperGen, degree, if_pos rfl, zero_add]
    · rw [SineBigon.crossingHeight, if_neg hu, degree, if_neg fun h => hu (Subtype.ext h),
        neg_add_cancel]
  refine (SineBigon.isMaslovIndex_iff_height ⟨x, hx⟩ ⟨y, hy⟩ φ μ).trans (Eq.congr_right ?_)
  rw [h, h, add_sub_add_right_eq_sub]

end Curves

variable {w : AngleTorus} (hw : inclusion w ∈ offCircles)

/-- The degree of the first crossing. -/
theorem degree_source : degree (source hw).1 = 0 := if_pos rfl

/-- The degree of the second crossing. -/
theorem degree_target : degree (target hw).1 = -1 :=
  if_neg fun h => source_ne_target hw (Subtype.ext h.symm)

/-- The greatest degree is zero. -/
theorem isGreatest_degree : IsGreatest (range fun x : (diagram hw).Generator => degree x.1) 0 := by
  refine ⟨⟨source hw, degree_source hw⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  rcases eq_source_or_eq_target hw x with rfl | rfl
  exacts [(degree_source hw).le, (degree_target hw).le.trans (by norm_num)]

/-- The two crossings are all generators. -/
theorem bijective_crossings : Function.Bijective ![source hw, target hw] := by
  refine ⟨fun i j h => ?_, fun x => ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [rfl, (source_ne_target hw h).elim, (source_ne_target hw h.symm).elim, rfl]
  · rcases eq_source_or_eq_target hw x with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- The diagram without its three-manifold. -/
abbrev basedDiagram : BasedDiagram := hatDiagram (diagram hw) Nat.one_pos

/-- The data for nearly symmetric paths on it. -/
abbrev basedData : Based.AnalyticData (basedDiagram hw) := hatData (diagram hw) Nat.one_pos

variable (hu : w ∉ upperRegion) (hl : w ∉ lowerRegion)

include hu hl

/-- **The diagram is admissible**: a periodic domain is a multiple of the difference of the bigons.
-/
theorem isAdmissible : (diagram hw).IsAdmissible := by
  have hb : SphereCircleFinger.bigons (inclusion w) = 0 := by
    rw [bigons_inclusion, FloerTheory.SphereCircleVertex.bigonDifference, if_neg hu, if_neg hl]
  intro φ hφ h0
  rw [(inclusion_comp_curves hw).1, (inclusion_comp_curves hw).2] at hφ h0 ⊢
  obtain ⟨a, m, hm⟩ := SphereCircleFinger.exists_eq_of_isPeriodicDomain hφ
  have ha := hm _ hw
  have h3 : φ (inclusion w) = 0 := hφ.2.1 _ rfl
  rw [h3, hb] at ha
  have k1 := h0 _ SphereCircleFinger.bigons_bigonPoint.1
  have k2 := h0 _ SphereCircleFinger.bigons_lowPoint.1
  rw [hm _ SphereCircleFinger.bigons_bigonPoint.1, SphereCircleFinger.bigons_bigonPoint.2] at k1
  rw [hm _ SphereCircleFinger.bigons_lowPoint.1, SphereCircleFinger.bigons_lowPoint.2] at k2
  obtain rfl : m = 0 := by omega
  intro y hy
  rw [hm y hy]
  omega

/-- It is admissible without its three-manifold as well. -/
theorem isAdmissible_basedDiagram : (basedDiagram hw).IsAdmissible :=
  isAdmissible_hatDiagram _ _ (isAdmissible hw hu hl)

/-- **The complex structure is regular.** -/
theorem isHatRegular_complexPath {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    (basedDiagram hw).IsHatRegular p (complexPath hw) := by
  intro x y φ hfree u hu' hne
  obtain ⟨wt, hwt⟩ := SuturedPaths.exists_weight_lt_of_disc (basedData hw)
    (J := complexPath hw) (AnalyticBridge.data (diagram hw) Nat.one_pos).isPath_complexStructurePath
    (isAdmissible_basedDiagram hw hu hl)
  have hxy : x ≠ y := fun h => by
    subst h
    exact lt_irrefl _ (hwt x x φ hfree u hu' hne)
  obtain ⟨G, hG⟩ := FurtherTheory.FloerCount.exists_metric_forall_domain_nonneg_and_energy_le
    (AnalyticBridge.pointed (diagram hw) Nat.one_pos)
  obtain ⟨g, hg, hg0, -⟩ := (hG (AnalyticBridge.data (diagram hw) Nat.one_pos) _
    (AnalyticBridge.data (diagram hw) Nat.one_pos).isPath_complexStructurePath x y φ).1 u hu'
  rcases FloerTheory.SphereCircleVertex.index_one_or_trivial (curves_eq hw).1 (curves_eq hw).2 x.2 y.2
    hg hg0 with h1 | h1
  swap
  · exact absurd (Subtype.ext h1.2) hxy
  obtain ⟨e, e'⟩ := eq_of_isMaslovIndex (curves_eq hw).1 (curves_eq hw).2 x.2 y.2 h1
  obtain rfl : x = source hw := Subtype.ext e
  obtain rfl : y = target hw := Subtype.ext e'
  obtain ⟨s, rfl⟩ := exists_eq_bigon (curves_eq hw).1 (curves_eq hw).2 hg hg0
  obtain ⟨f, M, hf, huniq, hf₁, hf₀⟩ := exists_bigonModel (curves_eq hw).1 (curves_eq hw).2 s
  obtain ⟨O, hO, hreg⟩ := FurtherTheory.FloerCount.exists_unparametrizedModuli_eq_singleton
    (AnalyticBridge.data (diagram hw) Nat.one_pos) hp hp'
    (x := source hw) (y := target hw) hf huniq M hf₁ hf₀
  exact hreg u hu'

omit hu hl in
/-- The signed number of the disks of the path `J` from the first crossing to the second. -/
def crossingCount (or : (diagram hw).Orientations) (J : (diagram hw).StructurePath) : ℤ :=
  CoherentOrientation.signedCount or J (source hw) (target hw) fun φ =>
    HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ (diagram hw).lower)
      (range ∘ (diagram hw).upper) φ 1

omit hu hl in
/-- Only from the first crossing to the second there are classes of index one. -/
theorem signedCount_eq_zero (or : (diagram hw).Orientations) (J : (diagram hw).StructurePath)
    {x y : (diagram hw).Generator} {P : DiskClass (diagram hw) x y → Prop}
    (hP : ∀ φ, P φ → HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ (diagram hw).lower)
      (range ∘ (diagram hw).upper) φ 1) (h : ¬ (x = source hw ∧ y = target hw)) :
    CoherentOrientation.signedCount or J x y P = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hφ => h
    ((eq_of_isMaslovIndex (curves_eq hw).1 (curves_eq hw).2 x.2 y.2 (hP φ hφ)).imp Subtype.ext
      Subtype.ext)

/-- **The hat group of a path** is free of rank two if the disks cancel, and otherwise cyclic of the
order of their number. -/
theorem nonempty_equiv (or : (diagram hw).Orientations) (J : (diagram hw).StructurePath) :
    (crossingCount hw or J = 0 →
      Nonempty ((diagram hw).integralHomology or J .hat univ ≃+ ℤ × ℤ)) ∧
    (crossingCount hw or J ≠ 0 → Nonempty ((diagram hw).integralHomology or J .hat univ ≃+
      ZMod (crossingCount hw or J).natAbs)) := by
  let c : ↥(univ : Set (diagram hw).Generator) → ↥(univ : Set (diagram hw).Generator) → ℤ → ℤ :=
    fun x y => AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk
      (range ∘ (diagram hw).lower) (range ∘ (diagram hw).upper) w J x.1.1 y.1.1
      fun φ O => CoherentOrientation.diskSign or (x := x.1) (y := y.1) J φ O
  have hi := fun (x y : (diagram hw).Generator) φ n => isCounted_iff (curves_eq hw).1
    (curves_eq hw).2 (basepoint_mem (D := diagram hw)) hu hl x.2 y.2 φ n
  have hxy : (⟨source hw, mem_univ _⟩ : ↥(univ : Set (diagram hw).Generator)) ≠
      ⟨target hw, mem_univ _⟩ := fun h => source_ne_target hw (congrArg Subtype.val h)
  have hG : ∀ u : ↥(univ : Set (diagram hw).Generator),
      u = ⟨source hw, mem_univ _⟩ ∨ u = ⟨target hw, mem_univ _⟩ := fun u =>
    (eq_source_or_eq_target hw u.1).imp Subtype.ext Subtype.ext
  have hc' : ∀ u v n, c u v n ≠ 0 →
      u = ⟨source hw, mem_univ _⟩ ∧ v = ⟨target hw, mem_univ _⟩ ∧ n = 0 := fun u v n h => by
    rcases eq_or_ne n 0 with rfl | hn
    · by_contra hn
      exact h ((if_neg (lt_irrefl 0)).trans (signedCount_eq_zero hw or J
        (fun φ hφ => ((hi u.1 v.1 φ 0).1 hφ).1)
        fun h' => hn ⟨Subtype.ext h'.1, Subtype.ext h'.2, rfl⟩))
    · exact (h (ite_eq_left_iff.2 fun _ => finsum_eq_zero_of_forall_eq_zero fun φ =>
        if_neg fun h => hn ((hi u.1 v.1 φ n).1 h).2)).elim
  have h0 : c ⟨source hw, mem_univ _⟩ ⟨target hw, mem_univ _⟩ 0 = crossingCount hw or J :=
    (if_neg (lt_irrefl 0)).trans (congrArg (CoherentOrientation.signedCount or J _ _)
      (funext fun φ => propext ((hi _ _ φ 0).trans (and_iff_left rfl))))
  refine ⟨fun h => nonempty_hat_equiv_of_eq_zero hxy hG hc' (h0.trans h), fun h => ?_⟩
  have : NeZero (crossingCount hw or J).natAbs := ⟨Int.natAbs_ne_zero.2 h⟩
  exact nonempty_hat_equiv_of_ne_zero hxy hG hc' (congrArg Int.natAbs h0)

/-- **The disks of the complex structure**: for every coherent system of orientations they cancel,
or they give a group of order two. -/
theorem nonempty_hatGroup_equiv (or : (diagram hw).Orientations) :
    Nonempty (hatGroup hw or ≃+ ℤ × ℤ) ∨ Nonempty (hatGroup hw or ≃+ ZMod 2) := by
  choose O hO hO' using exists_orbit hw
  have hε : ∀ s, ∃ ε : ℤˣ,
      CoherentOrientation.diskSign or (complexPath hw) (theta hw s) (O s) = ε := fun s => by
    rcases hO' s or with e | e
    exacts [⟨1, e⟩, ⟨-1, e⟩]
  choose ε hε using hε
  have h := nonempty_hat_equiv hw hu hl or hO hε
  exact (em (ε true = ε false)).elim (fun h' => .inr (h.2 h')) fun h' => .inl (h.1 h')

omit hu hl hw in
/-- A group of order two is not free. -/
theorem not_free_of_equiv {G : Type*} [AddCommGroup G] (g : G ≃+ ZMod 2) : ¬ Module.Free ℤ G :=
  fun _ => by
    have : Module.Free ℤ (ZMod 2) := Module.Free.of_equiv g.toIntLinearEquiv
    exact one_ne_zero (α := ZMod 2) ((smul_eq_zero (M := ZMod 2) (R := ℤ)).1 (by decide :
      (2 : ℤ) • (1 : ZMod 2) = 0) |>.resolve_left two_ne_zero)

/-- The hat group of the complex structure is free exactly if it has rank two. -/
theorem free_hatGroup_iff {or : (diagram hw).Orientations} :
    Module.Free ℤ (hatGroup hw or) ↔ Nonempty (hatGroup hw or ≃+ ℤ × ℤ) :=
  ⟨fun hf => (nonempty_hatGroup_equiv hw hu hl or).resolve_right fun ⟨g⟩ => not_free_of_equiv g hf,
    fun ⟨f⟩ => Module.Free.of_equiv f.symm.toIntLinearEquiv⟩

/-- A path with the hat group of the complex structure has an even number of disks from the first
crossing to the second, and none exactly when its hat group is free. -/
theorem even_crossingCount {or : (diagram hw).Orientations} {J : (diagram hw).StructurePath}
    (e : hatGroup hw or ≃+ (diagram hw).integralHomology or J .hat univ) :
    Even (crossingCount hw or J) ∧ (crossingCount hw or J = 0 ↔
      Module.Free ℤ ((diagram hw).integralHomology or J .hat univ)) := by
  obtain ⟨h0, h1⟩ := nonempty_equiv hw hu hl or J
  by_cases h : crossingCount hw or J = 0
  · obtain ⟨f⟩ := h0 h
    rw [h]
    exact ⟨Even.zero, iff_of_true rfl (Module.Free.of_equiv f.symm.toIntLinearEquiv)⟩
  obtain ⟨f⟩ := h1 h
  have : NeZero (crossingCount hw or J).natAbs := ⟨Int.natAbs_ne_zero.2 h⟩
  obtain ⟨g⟩ := (nonempty_hatGroup_equiv hw hu hl or).resolve_left fun ⟨g⟩ =>
    not_finite_iff_infinite.2 (inferInstanceAs (Infinite (ℤ × ℤ)))
      (Finite.of_equiv _ (f.symm.trans (e.symm.trans g)).toEquiv)
  have hcard := Nat.card_congr (f.symm.trans (e.symm.trans g)).toEquiv
  rw [Nat.card_zmod, Nat.card_zmod] at hcard
  exact ⟨Int.natAbs_even.1 (hcard ▸ even_two), iff_of_false h fun hf =>
    not_free_of_equiv (e.symm.trans g) hf⟩

section SecondBasepoint

variable {z : AngleTorus} (hz : inclusion z ∈ offCircles) (hzu : z ∉ upperRegion)
  (hzl : z ∉ lowerRegion)

include hz hzu hzl

/-- The differential of the disks that avoid both basepoints sends the first crossing to a multiple
of the second. -/
theorem differential_eq (or : (diagram hw).Orientations) (J : (diagram hw).StructurePath)
    (R : Type) [CommRing R] :
    IsHatHomology.differential SymmetricProductSpace.mk (range ∘ (diagram hw).lower)
      (range ∘ (diagram hw).upper) w z J (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) R =
        (crossingCount hw or J : R) •
          (Finsupp.lsingle (target hw) ∘ₗ Finsupp.lapply (source hw)) := by
  have hi := fun (x y : (diagram hw).Generator) φ => (and_congr (isCounted_iff (curves_eq hw).1
    (curves_eq hw).2 (basepoint_mem (D := diagram hw)) hu hl x.2 y.2 φ 0) (isCounted_iff
      (curves_eq hw).1 (curves_eq hw).2 (basepoint_mem (D := diagram hz)) hzu hzl x.2 y.2 φ 0))
  have hc0 : ∀ x y, ¬ (x = source hw ∧ y = target hw) → IsHatHomology.count SymmetricProductSpace.mk
      (range ∘ (diagram hw).lower) (range ∘ (diagram hw).upper) w z J
      (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) x y = 0 := fun x y h =>
    (IsHatHomology.count_eq_signedCount or J x y).trans
      (signedCount_eq_zero hw or J (fun φ hφ => ((hi x y φ).1 hφ).1.1) h)
  have hc1 : IsHatHomology.count SymmetricProductSpace.mk (range ∘ (diagram hw).lower)
      (range ∘ (diagram hw).upper) w z J (fun _ _ φ O => CoherentOrientation.diskSign or J φ O)
        (source hw) (target hw) = crossingCount hw or J :=
    (IsHatHomology.count_eq_signedCount or J _ _).trans
      (congrArg (CoherentOrientation.signedCount or J _ _) (funext fun φ => propext
        ((hi _ _ φ).trans ⟨fun h => h.1.1, fun h => ⟨⟨h, rfl⟩, h, rfl⟩⟩)))
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  refine (Finsupp.linearCombination_single R 1 x).trans ((one_smul R _).trans
    ((finsum_eq_single _ (target hw) fun y hy => ?_).trans ?_))
  · exact (congrArg (fun n : ℤ => Finsupp.single y (n : R)) (hc0 x y fun h => hy h.2)).trans
      ((congrArg (Finsupp.single y) Int.cast_zero).trans (Finsupp.single_zero y))
  · by_cases h : x = source hw
    · subst h
      refine (congrArg (fun n : ℤ => Finsupp.single (target hw) (n : R)) hc1).trans (Eq.symm ?_)
      refine (congrArg (fun r : R => (crossingCount hw or J : R) • Finsupp.single (target hw) r)
        Finsupp.single_eq_same).trans ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · refine (congrArg (fun n : ℤ => Finsupp.single (target hw) (n : R))
        (hc0 x _ fun h' => h h'.1)).trans (Eq.symm ?_)
      refine (congrArg (fun r : R => (crossingCount hw or J : R) • Finsupp.single (target hw) r)
        (Finsupp.single_eq_of_ne (Ne.symm h))).trans ?_
      simp

/-- Modulo two the differential of the disks that avoid one basepoint is zero, for a regular path
with an even number of disks. -/
theorem hatDifferential_eq_zero {or : (diagram hw).Orientations} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) {J : (diagram hw).StructurePath} (hJ : (basedData hw).IsPath J)
    (hr : (basedDiagram hw).IsHatRegular p J) (hor : Even (crossingCount hw or J)) :
    IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk (range ∘ (diagram hw).lower)
      (range ∘ (diagram hw).upper) z J = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  refine (Finsupp.linearCombination_single (ZMod 2) 1 x).trans ((one_smul (ZMod 2) _).trans
    (finsum_eq_zero_of_forall_eq_zero fun y => ?_))
  have havoid : ∀ φ : DiskClass (diagram hw) x y,
      IsMaslovIndex (range ∘ (diagram hw).lower) (range ∘ (diagram hw).upper) φ 1 →
        SuturedPaths.Avoids (D := basedDiagram hw) (x := x) (y := y) 1 φ := fun φ h =>
    ⟨fun _ n => isClassMultiplicity_iff (curves_eq hw).1 (curves_eq hw).2
      (basepoint_mem (D := diagram hw)) hu hl x.2 y.2 φ n, h⟩
  have hfin := SuturedPaths.finite_hatOrbit (basedData hw) hp hp'
    (isAdmissible_basedDiagram hw hu hl) hJ hr x y
  have h0 := intCast_signedCount (a := range ∘ (diagram hw).lower) (b := range ∘ (diagram hw).upper)
    or J (x := x) (y := y)
    (P := fun φ => HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ (diagram hw).lower)
      (range ∘ (diagram hw).upper) φ 1)
    (Q := fun φ => HasClassMultiplicity SymmetricProductSpace.mk (range ∘ (diagram hw).lower)
      (range ∘ (diagram hw).upper) z φ 0)
    (fun φ => (and_iff_left ((isClassMultiplicity_iff (curves_eq hw).1 (curves_eq hw).2
      (basepoint_mem (D := diagram hz)) hzu hzl x.2 y.2 φ 0).2
        rfl)).symm)
    (fun φ h O hO => SuturedPaths.diskSign_eq_one_or (basedData hw) hp hp'
      (fun _ h => h) or hJ h (fun u hu' => SuturedPaths.isRegularDisc_of_isMaslovIndex
        (basedData hw) hJ hr (havoid φ h).1 h one_ne_zero hu') hO)
    ((finite_range fun t : SuturedPaths.HatOrbit (D := basedDiagram hw) J x y =>
      t.1.1).subset fun φ ⟨h, O, hO⟩ => ⟨⟨⟨φ, havoid φ h⟩, ⟨O, hO⟩⟩, rfl⟩)
  refine (congrArg (Finsupp.single y) (h0.symm.trans ?_)).trans (Finsupp.single_zero y)
  by_cases h : x = source hw ∧ y = target hw
  · obtain ⟨rfl, rfl⟩ := h
    exact ZMod.intCast_eq_zero_iff_even.2 hor
  · exact (congrArg Int.cast (signedCount_eq_zero hw or J (fun _ h => h) h)).trans Int.cast_zero

/-- **The disks of a generic path**, for every coherent system of orientations.  Modulo two no disks
are counted that avoid one of the basepoints, and the disks that avoid both cancel exactly when the
homology over the integers is free. -/
theorem holdsForGenericPath (or : (diagram hw).Orientations) :
    (diagram hw).HoldsForGenericPath fun J =>
      (∀ v ∈ ({w, z} : Set AngleTorus), IsKnotFilteredComplex.hatDifferential
        SymmetricProductSpace.mk (range ∘ (diagram hw).lower) (range ∘ (diagram hw).upper) v J
          = 0) ∧
      (crossingCount hw or J = 0 ↔
        Module.Free ℤ ((diagram hw).integralHomology or J .hat univ)) ∧
      Nonempty (hatGroup hw or ≃+ (diagram hw).integralHomology or J .hat univ) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨U, hU, hU0, G, hG, hGd, h⟩ := AnalyticBridge.holdsForGenericPath_and_data
    (D := diagram hw) Nat.one_pos (AnalyticBridge.holdsForGenericPath_of_data (diagram hw)
      (hd := Nat.one_pos) (NearlySymmetricData.HoldsForGenericPath.and_isPath
        (SuturedPaths.holdsForGenericPath_isHatRegular (basedData hw) hp hp')))
    (holdsForGenericPath_hat_equiv (D := diagram hw) Nat.one_pos (isAdmissible hw hu hl) hp hp' or
      (AnalyticBridge.data (diagram hw) Nat.one_pos).isPath_complexStructurePath
      (isHatRegular_complexPath hw hu hl hp hp'))
  refine ⟨U, hU, hU0, G, hG, hGd, fun J hJ => ?_⟩
  obtain ⟨⟨hr, hJ⟩, ⟨e⟩⟩ := h J hJ
  obtain ⟨h2, hfree⟩ := even_crossingCount hw hu hl e
  refine ⟨fun v hv => ?_, hfree, ⟨e⟩⟩
  rcases hv with rfl | rfl
  · exact hatDifferential_eq_zero hw hu hl hw hu hl hp hp' hJ hr h2
  · exact hatDifferential_eq_zero hw hu hl hz hzu hzl hp hp' hJ hr h2

/-- **The gradings**: the degree is a Maslov grading, and the Alexander grading is constant. -/
theorem isRelativeGrading : IsKnotFilteredComplex.IsRelativeGrading (X := (diagram hw).SymProduct)
      SymmetricProductSpace.mk (range ∘ (diagram hw).lower) (range ∘ (diagram hw).upper) w z
      (fun x => degree x.1) fun _ => 0 := by
  have hw' := fun (x y : (diagram hw).Generator) (φ : DiskClass (diagram hw) x y) n =>
    isClassMultiplicity_iff (curves_eq hw).1 (curves_eq hw).2 (basepoint_mem (D := diagram hw)) hu
      hl x.2 y.2 φ n
  have hz' := fun (x y : (diagram hw).Generator) (φ : DiskClass (diagram hw) x y) n =>
    isClassMultiplicity_iff (curves_eq hw).1 (curves_eq hw).2 (basepoint_mem (D := diagram hz)) hzu
      hzl x.2 y.2 φ n
  refine ⟨fun x y φ μ n h h' => ?_, fun x y φ n n' h h' => ?_⟩
  · rw [(hw' x y φ n).1 h', (isMaslovIndex_iff (curves_eq hw).1 (curves_eq hw).2 x.2 y.2 φ μ).1 h]
    ring
  · rw [(hw' x y φ n).1 h, (hz' x y φ n').1 h']

end SecondBasepoint

omit hu hl

/-- The point of the torus where the diameter of the disk of the unknot has height `x`. -/
def basepoint (x : ℝ) : AngleTorus := AngleTorus.mk SphereCircleFinger.half (cayley x)⁻¹

/-- It lies on the disk that the unknot bounds. -/
theorem inclusion_basepoint {x : ℝ} (hx : x ^ 2 ≤ 1) : inclusion (basepoint x) = disc x 0 := by
  rw [disc_zero x hx]
  simp [inclusion, basepoint, AngleTorus.mk, SphereCircleFinger.half_mul_half]

/-- It lies off the circles. -/
theorem inclusion_basepoint_mem {x : ℝ} (hx : x ^ 2 ≤ 1) :
    inclusion (basepoint x) ∈ offCircles := by
  rw [inclusion_basepoint hx]
  exact disc_zero_mem x hx

/-- It lies outside the bigons. -/
theorem basepoint_notMem (x : ℝ) : basepoint x ∉ upperRegion ∧ basepoint x ∉ lowerRegion := by
  have h : (((basepoint x).1 : Circle) : ℂ).im = 0 := by
    simp [basepoint, AngleTorus.mk]
  have h' : (((SineBigon.reflect (basepoint x)).1 : Circle) : ℂ).im = 0 := by
    simp [SineBigon.reflect, basepoint, AngleTorus.mk]
  exact ⟨fun hx => (hx.1.trans hx.2).ne' h, fun hx => (hx.1.trans hx.2).ne' h'⟩

/-- The diagram with the one end of the diameter as its basepoint. -/
abbrev knotDiagram : AnalyticDiagram SphereCircleModel.orientation :=
  diagram (inclusion_basepoint_mem (x := -1) (by norm_num))

/-- **The diagram of the unknot**: the second basepoint is the other end of the diameter. -/
theorem isKnotDiagram_knotDiagram : Manifold3.IsKnotDiagram knotDiagram.genus 1
    knotDiagram.lowerBody knotDiagram.upperBody
    (fun i => knotDiagram.inclusion ∘ knotDiagram.lower i)
    (fun i => knotDiagram.inclusion ∘ knotDiagram.upper i)
    (fun _ => knotDiagram.inclusion knotDiagram.basepoint)
    (fun _ => knotDiagram.inclusion (basepoint 1)) unknot := by
  have h := isKnotDiagram
  have e1 : (fun _ : Fin 1 => knotDiagram.inclusion knotDiagram.basepoint) = ![disc (-1) 0] :=
    funext fun i => (inclusion_basepoint (x := -1) (by norm_num)).trans (by fin_cases i; rfl)
  have e2 : (fun _ : Fin 1 => knotDiagram.inclusion (basepoint 1)) = ![disc 1 0] :=
    funext fun i => (inclusion_basepoint (x := 1) (by norm_num)).trans (by fin_cases i; rfl)
  rw [(inclusion_comp_curves _).1, (inclusion_comp_curves _).2, e1, e2]
  exact h

end FurtherNotions.KnotFloer.HandleUnknot
