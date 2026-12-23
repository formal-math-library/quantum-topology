/-
The two bigons of a diagram of `S² × S¹` and its systems of orientations.
-/
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.Count
import Canon.Models.FurtherTheory.OrientationSystems.SphereCircleDiagram

/-!
# Systems of orientations over the two bigons

On the torus of `S² × S¹` the meridian and the sine wave meet twice and bound two bigons, from one
crossing to the other.  Two systems of orientations are equivalent exactly when they differ by the
same sign over both bigons; all signs over the bigons occur and they determine the system.

## Main results

* `FurtherTheory.OrientationSystems.SphereCircle.areEquivalent_iff_ratio_theta`: equivalence by the
  two bigons.
* `FurtherTheory.OrientationSystems.SphereCircle.exists_ratio_theta_eq`: all signs occur.
* `FurtherTheory.OrientationSystems.SphereCircle.ratio_eq_one_of_theta`: they determine the system.
-/

open scoped Manifold ContDiff
open Set hiding inclusion
open HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis
open SphereCircleFinger (bigons offCircles inclusion)
open FloerTheory.SphereCircleVertex (upperRegion lowerRegion bigonDifference)

noncomputable section

namespace FurtherTheory.OrientationSystems.SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The difference of the bigons on the torus. -/
theorem bigons_inclusion (q : AngleTorus) : bigons (inclusion q) = bigonDifference q := by
  have hh : SphereCircleFinger.height (inclusion q) = -(q.1 : ℂ).im := by
    rw [inclusion, SphereCircleFinger.height_equator]
    simp
  have ht : Complex.arg ((inclusion q).2 : ℂ) =
      if Complex.arg q.2 = Real.pi then Real.pi else -Complex.arg q.2 := by
    rw [← Complex.arg_inv, ← Circle.coe_inv]
    rfl
  have h1 := SineBigon.im_circle_mem q.1
  have hπ := Real.pi_gt_three
  have hl : q ∈ lowerRegion ↔ 0 < Complex.arg ((inclusion q).2 : ℂ) ∧
      Complex.arg ((inclusion q).2 : ℂ) < -(q.1 : ℂ).im := by
    have h : ((SineBigon.reflect q).1 : ℂ).im = -(q.1 : ℂ).im := by
      show ((q.1⁻¹ : Circle) : ℂ).im = _
      rw [Circle.coe_inv_eq_conj, Complex.conj_im]
    rw [← h]
    rfl
  classical
  unfold bigonDifference
  simp only [bigons, hl, hh, ht, upperRegion, mem_ofPred_eq]
  split_ifs <;> first | rfl | (exfalso; grind)

variable {a b : Fin 1 → Set AngleTorus} (ha : a = range ∘ TorusSlopes.flat)
  (hb : b = range ∘ SineBigon.wave 1)

/-- The class of the upper bigon and that of the lower one, for curves with the given ranges. -/
def bigon (s : Bool) :
    WhitneyClass (torus a) (torus b) SineBigon.upperGen.1 SineBigon.lowerGen.1 := by
  subst ha hb
  exact match s with
    | true => SineBigon.bigonClass
    | false => SineBigon.reflectClass SineBigon.bigonClass

include ha hb

/-- The generators are the two crossings. -/
theorem mem_torus_iff (x : SymmetricProductSpace AngleTorus 1) :
    x ∈ torus a ∩ torus b ↔ x = SineBigon.upperGen.1 ∨ x = SineBigon.lowerGen.1 := by
  subst ha hb
  refine ⟨fun h => ?_, ?_⟩
  · exact (SineBigon.eq_upperGen_or_eq_lowerGen ⟨x, h⟩).imp (congrArg Subtype.val)
      (congrArg Subtype.val)
  · rintro (rfl | rfl)
    exacts [SineBigon.upperGen.2, SineBigon.lowerGen.2]

/-- The domains of the two bigons differ by their difference. -/
theorem exists_domains : ∃ f : Bool → AngleTorus → ℤ,
    (∀ s, IsDomain a b (bigon ha hb s) (f s)) ∧
      ∀ q ∈ offCurves a b, f true q - f false q = bigons (inclusion q) := by
  classical
  subst ha hb
  obtain ⟨f, hf, hv⟩ := FloerTheory.SphereCircleVertex.exists_domain_upper
  obtain ⟨g, hg, hw⟩ := FloerTheory.SphereCircleVertex.exists_domain_lower
  refine ⟨fun s => bif s then f else g, fun s => by cases s; exacts [hg, hf], fun q hq => ?_⟩
  show f q - g q = _
  rw [bigons_inclusion]
  unfold bigonDifference
  split_ifs with hu hl
  · rw [(hv q hq).1 hu,
      (hw q hq).2 (disjoint_left.1 FloerTheory.SphereCircleVertex.disjoint_regions hu), sub_zero]
  · rw [(hv q hq).2 hu, (hw q hq).1 hl, zero_sub]
  · rw [(hv q hq).2 hu, (hw q hq).2 hl, sub_zero]

omit ha hb

variable {z : AngleTorus} (hz : inclusion z ∈ offCircles)

/-- The curves of the diagram are the meridian and the wave. -/
theorem curves_eq :
    (range ∘ (diagram hz).lower : Fin 1 → Set AngleTorus) = range ∘ TorusSlopes.flat ∧
      (range ∘ (diagram hz).upper : Fin 1 → Set AngleTorus) = range ∘ SineBigon.wave 1 :=
  range_curves

/-- The crossing from which the bigons start. -/
def source : (diagram hz).Generator :=
  ⟨SineBigon.upperGen.1, (mem_torus_iff (curves_eq hz).1 (curves_eq hz).2 _).2 (Or.inl rfl)⟩

/-- The crossing at which the bigons end. -/
def target : (diagram hz).Generator :=
  ⟨SineBigon.lowerGen.1, (mem_torus_iff (curves_eq hz).1 (curves_eq hz).2 _).2 (Or.inr rfl)⟩

/-- There is no other crossing. -/
theorem eq_source_or_eq_target (x : (diagram hz).Generator) : x = source hz ∨ x = target hz :=
  ((mem_torus_iff (curves_eq hz).1 (curves_eq hz).2 _).1 x.2).imp Subtype.ext Subtype.ext

/-- The two crossings differ. -/
theorem source_ne_target : source hz ≠ target hz := fun h =>
  SineBigon.upperGen_ne_lowerGen
    (Subtype.ext (congrArg (fun x : (diagram hz).Generator => x.1) h))

/-- The classes of the two bigons on the diagram. -/
def theta (s : Bool) : DiskClass (diagram hz) (source hz) (target hz) :=
  bigon (curves_eq hz).1 (curves_eq hz).2 s

/-- A class from a crossing to itself has a multiple of the difference of the bigons as domain. -/
theorem exists_isDomain_mul {x : (diagram hz).Generator} (φ : DiskClass (diagram hz) x x) :
    ∃ m : ℤ, IsDomain (range ∘ (diagram hz).lower) (range ∘ (diagram hz).upper) φ
      fun p => m * bigons (inclusion p) := by
  have key : ∀ a b : Fin 1 → Set AngleTorus, a = range ∘ TorusSlopes.flat →
      b = range ∘ SineBigon.wave 1 → ∀ x (_ : x ∈ torus a ∩ torus b)
        (φ : WhitneyClass (torus a) (torus b) x x), ∃ m : ℤ, IsDomain a b φ
          fun p => m * bigons (inclusion p) := by
    rintro _ _ rfl rfl x hx φ
    obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨m, hm⟩ := FloerTheory.SphereCircleVertex.domain_loop (x := ⟨x, hx⟩) hf
    exact ⟨m, fun q hq n => (hf q hq n).trans (Eq.congr_right ((hm q hq).trans
      (congrArg (m * ·) (bigons_inclusion q).symm)))⟩
  exact key _ _ (curves_eq hz).1 (curves_eq hz).2 x.1 x.2 φ

/-- A class from the first crossing to itself around both bigons. -/
theorem exists_loop : ∃ φ : DiskClass (diagram hz) (source hz) (source hz),
    IsDomain (range ∘ (diagram hz).lower) (range ∘ (diagram hz).upper) φ
        (fun p => domain hz p + bigons (inclusion z)) ∧
      ∀ or or₂ : (diagram hz).Orientations,
        ratio or or₂ φ = ratio or or₂ (theta hz true) * ratio or or₂ (theta hz false) := by
  obtain ⟨f, hf, hd⟩ := exists_domains (curves_eq hz).1 (curves_eq hz).2
  obtain ⟨ψ, hψ, hr⟩ := exists_inverse (genus_pos hz) (theta hz false)
  have h := isDomain_juxtapose (source hz).2 (target hz).2 (source hz).2 (hf true) (hψ _ (hf false))
  refine ⟨juxtapose (theta hz true) ψ, fun q hq n => (h q hq n).trans (Eq.congr_right ?_),
    fun or or₂ => ?_⟩
  · show f true q + -f false q = bigons (inclusion q) - bigons (inclusion z) + _
    rw [← hd q hq]
    ring
  · rw [ratio_juxtapose (genus_pos hz) (x := source hz) (y := target hz) (z := source hz), hr]

variable {hz} {or or₂ : (diagram hz).Orientations}

/-- **Equivalence by the two bigons**: two systems are equivalent exactly when they differ by the
same sign over both. -/
theorem areEquivalent_iff_ratio_theta : (diagram hz).AreEquivalent or or₂ univ ↔
    ratio or or₂ (theta hz true) = ratio or or₂ (theta hz false) := by
  obtain ⟨φ, hφ, h⟩ := exists_loop hz
  rw [areEquivalent_iff_of_basis (genus_pos hz) (isPeriodicBasis hz) (mem_univ (source hz))
    (fun y _ => (nonempty_generator_and_diskClass hz).2 _ y) (φ := fun _ => φ) (fun _ => hφ),
    Unique.forall_iff, h, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self]

/-- **All signs over the two bigons occur.** -/
theorem exists_ratio_theta_eq (or : (diagram hz).Orientations) (ε : Bool → ℤˣ) :
    ∃ or₂ : (diagram hz).Orientations, ∀ s, ratio or or₂ (theta hz s) = ε s := by
  obtain ⟨φ, hφ, h⟩ := exists_loop hz
  have ht : ∀ y, y ≠ source hz → y = target hz := fun y hy =>
    (eq_source_or_eq_target hz y).resolve_left hy
  obtain ⟨or₂, h1, h2⟩ := exists_orientations_on_complete_paths (genus_pos hz) (isPeriodicBasis hz)
    (G := univ) (x := source hz) or (fun y _ hy => ht y hy ▸ theta hz false) (φ := fun _ => φ)
    (fun _ => hφ) (fun _ => ε true * ε false) fun _ => ε false
  have h3 := h2 (target hz) (mem_univ _) (source_ne_target hz).symm
  refine ⟨or₂, fun s => ?_⟩
  cases s
  · exact h3
  · refine mul_right_cancel (b := ratio or or₂ (theta hz false)) ((h or or₂).symm.trans ?_)
    rw [h1 0]
    exact congrArg (ε true * ·) h3.symm

/-- **The signs over the two bigons determine a system.** -/
theorem ratio_eq_one_of_theta (h : ∀ s, ratio or or₂ (theta hz s) = 1)
    {x y : (diagram hz).Generator} (ψ : DiskClass (diagram hz) x y) : ratio or or₂ ψ = 1 := by
  obtain ⟨φ, hφ, hr⟩ := exists_loop hz
  have ht : ∀ y, y ≠ source hz → y = target hz := fun y hy =>
    (eq_source_or_eq_target hz y).resolve_left hy
  exact ratio_eq_one_of_complete_paths (genus_pos hz) (isPeriodicBasis hz) (G := univ)
    (x := source hz) (fun y _ hy => ht y hy ▸ theta hz false) (φ := fun _ => φ) (fun _ => hφ)
    (fun _ => by rw [hr, h, h, one_mul]) (fun y _ hy => by obtain rfl := ht y hy; exact h false)
    (mem_univ x) (mem_univ y) ψ

end FurtherTheory.OrientationSystems.SphereCircle
