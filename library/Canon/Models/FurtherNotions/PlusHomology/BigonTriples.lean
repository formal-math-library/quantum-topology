/-
Model: the classes of disks on a diagram of `S² × S¹` and the triples they join.
-/
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.FurtherNotions.PlusHomology.TwistedSquare
import Canon.Models.FurtherNotions.KnotFloer.HandleUnknotHomology

/-!
# The triples of the totally twisted complex of `S² × S¹`

On the Heegaard diagram of genus one of `S² × S¹` with two crossings, two classes with the same ends
differ by a multiple of the loop around both bigons, which changes the level when the basepoint is
in one of them.  So a triple of a crossing, a level and the domain of a class is given by the
crossing and two numbers.

## Main definitions

* `FurtherNotions.PlusHomology.loopShift`: what the loop adds to a level and a function.
* `FurtherNotions.PlusHomology.triple`: the triple with the given numbers.

## Main results

* `FurtherNotions.PlusHomology.isCounted_iff`: the multiplicities of the two bigons.
* `FurtherNotions.PlusHomology.exists_shift_eq_iff`: what the classes from a crossing add.
* `FurtherNotions.PlusHomology.triple_injective`, `FurtherNotions.PlusHomology.triple_false`: the triples
  and the two bigons.
-/

open scoped Manifold ContDiff
open Set hiding inclusion
open HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis
open FurtherTheory.OrientationSystems FurtherTheory.OrientationSystems.SphereCircle
open FurtherNotions.KnotFloer.HandleUnknot (isClassMultiplicity_iff)
open SphereCircleFinger (bigons offCircles inclusion)
open AnalyticDiagram.integralHomology (IsCounted)

noncomputable section

namespace FurtherNotions.PlusHomology

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

section Curves

variable {a b : Fin 1 → Set AngleTorus} (ha : a = range ∘ TorusSlopes.flat)
  (hb : b = range ∘ SineBigon.wave 1)

include ha hb

/-- The domains of the two bigons are the positive and the negative part of their difference. -/
theorem exists_domains_eq_max : ∃ f : Bool → AngleTorus → ℤ,
    (∀ s, IsDomain a b (bigon ha hb s) (f s)) ∧ ∀ q ∈ offCurves a b,
      f true q = max (bigons (inclusion q)) 0 ∧ f false q = max (-bigons (inclusion q)) 0 := by
  classical
  subst ha hb
  obtain ⟨f, hf, hv⟩ := FloerTheory.SphereCircleVertex.exists_domain_upper
  obtain ⟨g, hg, hw⟩ := FloerTheory.SphereCircleVertex.exists_domain_lower
  refine ⟨fun s => bif s then f else g, fun s => by cases s; exacts [hg, hf], fun q hq => ?_⟩
  show f q = _ ∧ g q = _
  rw [bigons_inclusion]
  unfold FloerTheory.SphereCircleVertex.bigonDifference
  split_ifs with hu hl
  · exact ⟨(hv q hq).1 hu,
      (hw q hq).2 (disjoint_left.1 FloerTheory.SphereCircleVertex.disjoint_regions hu)⟩
  · exact ⟨(hv q hq).2 hu, (hw q hq).1 hl⟩
  · exact ⟨(hv q hq).2 hu, (hw q hq).2 hl⟩

/-- A bigon is counted at its multiplicity at the basepoint. -/
theorem isCounted_iff {q : AngleTorus} (hq : q ∈ offCurves a b) (n : ℤ) :
    (IsCounted SymmetricProductSpace.mk a b q (bigon ha hb true) n ↔
        n = max (bigons (inclusion q)) 0) ∧
      (IsCounted SymmetricProductSpace.mk a b q (bigon ha hb false) n ↔
        n = max (-bigons (inclusion q)) 0) := by
  obtain ⟨f, hf, hd⟩ := exists_domains_eq_max ha hb
  have key : ∀ s, IsCounted SymmetricProductSpace.mk a b q (bigon ha hb s) n ↔ n = f s q := by
    refine fun s => (and_iff_right (isMaslovIndex_bigon ha hb s)).trans
      ⟨fun h => ((h _).1 ((hf s q hq _).2 rfl)).symm, ?_⟩
    rintro rfl
    exact hf s q hq
  rw [key, key, (hd q hq).1, (hd q hq).2]
  exact ⟨Iff.rfl, Iff.rfl⟩

end Curves

variable {z : AngleTorus} (hz : inclusion z ∈ offCircles)

/-- What a loop around the two bigons adds. -/
def loopShift : ℤ × ((diagram hz).Surface → ℤ) :=
  (-bigons (inclusion z), (offDiagram (diagram hz)).indicator (domain hz))

section Classes

variable {x y : (diagram hz).Generator}

/-- What a class with a given domain adds. -/
theorem shift_eq {φ : DiskClass (diagram hz) x y} {f : (diagram hz).Surface → ℤ}
    (hf : IsDomain (range ∘ (diagram hz).lower) (range ∘ (diagram hz).upper) φ f) :
    shift (diagram hz).basepoint φ = (-f (diagram hz).basepoint,
      (offDiagram (diagram hz)).indicator fun p => f p - f (diagram hz).basepoint) := by
  set g := fun p => f p - f (diagram hz).basepoint
  exact ((eq_shift_iff (t := (_, (offDiagram (diagram hz)).indicator g))
    (basepoint_mem (D := diagram hz)) hf).2
      ⟨rfl, fun _ hp => indicator_of_mem hp g, fun _ hp => indicator_of_notMem hp g⟩).symm

/-- A class that covers the two bigons `m` times, with opposite signs, adds `m` loops. -/
theorem shift_eq_smul {φ : DiskClass (diagram hz) x x} {m : ℤ}
    (h : IsDomain (range ∘ (diagram hz).lower) (range ∘ (diagram hz).upper) φ
      fun p => m * bigons (inclusion p)) :
    shift (diagram hz).basepoint φ = m • loopShift hz :=
  (shift_eq hz h).trans <| Prod.ext (mul_neg m _).symm <|
    (indicator_congr fun _ _ => (mul_sub m _ _).symm).trans (indicator_const_smul _ m (domain hz))

/-- A class from a crossing to itself adds a multiple of the loop. -/
theorem exists_shift_eq_smul (φ : DiskClass (diagram hz) x x) :
    ∃ m : ℤ, shift (diagram hz).basepoint φ = m • loopShift hz :=
  (exists_isDomain_mul hz φ).imp fun _ => shift_eq_smul hz

/-- All multiples occur. -/
theorem exists_loop_shift_eq_smul (x : (diagram hz).Generator) (m : ℤ) :
    ∃ φ : DiskClass (diagram hz) x x, shift (diagram hz).basepoint φ = m • loopShift hz := by
  obtain ⟨hu, hl⟩ := FloerTheory.SphereCircleVertex.torusBasepoint_notMem
  have hv := basepoint_mem (D := diagram SphereCircleFinger.inclusion_torusBasepoint_mem)
  obtain ⟨φ, c, -, hφ⟩ := exists_class_of_isPeriodicDomain (genus_pos hz) x (isPeriodic_mul hz m)
  have hc : m * (bigons (inclusion SphereCircleFinger.torusBasepoint) - bigons (inclusion z)) + c =
      0 := (isClassMultiplicity_iff (curves_eq hz).1 (curves_eq hz).2 hv hu hl x.2 x.2 φ _).1
        ((hφ _ hv _).2 rfl)
  rw [SphereCircleFinger.inclusion_torusBasepoint, SphereCircleFinger.bigons_outerPoint.2] at hc
  have h : ∀ p, m * domain hz p + c = m * bigons (inclusion p) := fun p => by
    unfold domain
    linear_combination hc
  simp only [h] at hφ
  exact ⟨φ, shift_eq_smul hz hφ⟩

/-- Two classes with the same ends differ by a multiple of the loop. -/
theorem exists_shift_eq_add (φ ψ : DiskClass (diagram hz) x y) :
    ∃ m : ℤ, shift (diagram hz).basepoint ψ =
      shift (diagram hz).basepoint φ + m • loopShift hz := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses (diagram hz).isDiagram
    fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨η, hη⟩ := exists_shift_eq_neg ha hb hab (basepoint_mem (D := diagram hz)) φ
  obtain ⟨m, hm⟩ := exists_shift_eq_smul hz (juxtapose η ψ)
  refine ⟨m, ?_⟩
  rw [← hm, ← shift_juxtapose (basepoint_mem (D := diagram hz)), hη, add_neg_cancel_left]

/-- All multiples occur. -/
theorem exists_shift_eq_add_smul (φ : DiskClass (diagram hz) x y) (m : ℤ) :
    ∃ ψ : DiskClass (diagram hz) x y, shift (diagram hz).basepoint ψ =
      shift (diagram hz).basepoint φ + m • loopShift hz := by
  obtain ⟨η, hη⟩ := exists_loop_shift_eq_smul hz y m
  exact ⟨juxtapose φ η, by
    rw [← hη, shift_juxtapose (basepoint_mem (D := diagram hz))]⟩

/-- The bigon that has the basepoint lowers the level by one, and the two bigons differ by the
loop. -/
theorem shift_theta :
    (shift (diagram hz).basepoint (theta hz true)).1 = -max (bigons (inclusion z)) 0 ∧
      (shift (diagram hz).basepoint (theta hz false)).1 = -max (-bigons (inclusion z)) 0 ∧
        shift (diagram hz).basepoint (theta hz true) =
          shift (diagram hz).basepoint (theta hz false) + loopShift hz := by
  obtain ⟨f, hf, hd⟩ := exists_domains_eq_max (curves_eq hz).1 (curves_eq hz).2
  rw [shift_eq hz (φ := theta hz true) (hf true), shift_eq hz (φ := theta hz false) (hf false)]
  obtain ⟨h1, h2⟩ := hd _ (basepoint_mem (D := diagram hz))
  have hb : ∀ p ∈ offDiagram (diagram hz), f true p - f false p = bigons (inclusion p) :=
    fun p hp => by rw [(hd p hp).1, (hd p hp).2, max_zero_sub_max_neg_zero_eq_self]
  have h0 : f true z - f false z = bigons (inclusion z) := hb _ (basepoint_mem (D := diagram hz))
  refine ⟨congrArg Neg.neg h1, congrArg Neg.neg h2, Prod.ext ?_
    ((indicator_congr fun p hp => ?_).trans (indicator_add _ _ (domain hz)))⟩
  · show -f true z = -f false z + -bigons (inclusion z)
    linear_combination -h0
  · show f true p - f true z = f false p - f false z + (bigons (inclusion p) - bigons (inclusion z))
    linear_combination hb p hp - h0

variable {hz} in
/-- The classes from a crossing `x₀` to the first crossing, for `g = true`, and to the second add
the multiples of the loop and what one of them adds. -/
theorem exists_shift_eq_iff {x₀ : (diagram hz).Generator}
    (ψ : DiskClass (diagram hz) x₀ (source hz)) (g : Bool) (c : ℤ × ((diagram hz).Surface → ℤ)) :
    (∃ φ : DiskClass (diagram hz) x₀ (bif g then source hz else target hz),
      shift (diagram hz).basepoint φ = c) ↔ ∃ k : ℤ, c = shift (diagram hz).basepoint ψ +
        (bif g then 0 else shift (diagram hz).basepoint (theta hz false)) + k • loopShift hz := by
  obtain ⟨η, hη⟩ : ∃ η : DiskClass (diagram hz) x₀ (bif g then source hz else target hz),
      shift (diagram hz).basepoint η = shift (diagram hz).basepoint ψ + bif g then 0 else
        shift (diagram hz).basepoint (theta hz false) := by
    cases g
    · exact ⟨juxtapose ψ (theta hz false),
        (shift_juxtapose (basepoint_mem (D := diagram hz)) _ _).symm⟩
    · exact ⟨ψ, (add_zero _).symm⟩
  rw [← hη]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, rfl⟩
    exact exists_shift_eq_add hz η φ
  · rintro ⟨k, rfl⟩
    exact exists_shift_eq_add_smul hz η k

end Classes

/-- The triple at the first crossing, for `true`, or the second with a given level and number of
loops, where `a` is what a class to the first crossing adds. -/
def triple (a : ℤ × ((diagram hz).Surface → ℤ)) (b : Bool × ℤ × ℤ) :
    (diagram hz).Generator × ℤ × ((diagram hz).Surface → ℤ) :=
  (bif b.1 then source hz else target hz, (b.2.1, 0) +
    (a + bif b.1 then 0 else shift (diagram hz).basepoint (theta hz false)) + b.2.2 • loopShift hz)

/-- The loop adds a function that is not constant. -/
theorem loopShift_injective : Function.Injective fun m : ℤ => (m • loopShift hz).2 := by
  have hval : ∀ y ∈ offCircles, ∃ p, ∀ m : ℤ,
      (m • loopShift hz).2 p = m * (bigons y - bigons (inclusion z)) := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := offCircles_eq_image hz ▸ hy
    exact ⟨p, fun m => congrArg (m * ·) (indicator_of_mem hp (domain hz))⟩
  obtain ⟨p, hp⟩ := hval _ SphereCircleFinger.bigons_bigonPoint.1
  obtain ⟨q, hq⟩ := hval _ SphereCircleFinger.bigons_outerPoint.1
  rw [SphereCircleFinger.bigons_bigonPoint.2] at hp
  rw [SphereCircleFinger.bigons_outerPoint.2] at hq
  intro m n h
  have h1 := (hp m).symm.trans ((congrFun h p).trans (hp n))
  have h2 := (hq m).symm.trans ((congrFun h q).trans (hq n))
  linear_combination h2 - h1

/-- Each triple has one number. -/
theorem triple_injective (a : ℤ × ((diagram hz).Surface → ℤ)) :
    Function.Injective (triple hz a) := by
  rintro ⟨g, i, k⟩ ⟨g', i', k'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain rfl : g = g' := by
    cases g <;> cases g'
    exacts [rfl, (source_ne_target hz h1.symm).elim, (source_ne_target hz h1).elim, rfl]
  set c := a + bif g then 0 else shift (diagram hz).basepoint (theta hz false)
  have h3 : 0 + c.2 + (k • loopShift hz).2 = 0 + c.2 + (k' • loopShift hz).2 :=
    congrArg Prod.snd h2
  obtain rfl := loopShift_injective hz (add_left_cancel h3)
  have h4 : i + c.1 + (k • loopShift hz).1 = i' + c.1 + (k • loopShift hz).1 :=
    congrArg Prod.fst h2
  exact congrArg (fun i => (g, i, k)) (add_right_cancel (add_right_cancel h4))

/-- `U` and the loops act on the numbers of the triples. -/
theorem comp_triple (a : ℤ × ((diagram hz).Surface → ℤ)) (m : ℤ) :
    (fun t => (t.1, t.2.1 - 1, t.2.2)) ∘ triple hz a =
        triple hz a ∘ (fun b => (b.1, b.2.1 - 1, b.2.2)) ∧
      (fun t => (t.1, t.2 + m • loopShift hz)) ∘ triple hz a =
        triple hz a ∘ fun b => (b.1, b.2.1, b.2.2 + m) := by
  refine ⟨funext fun b => Prod.ext rfl (Prod.ext ?_ rfl), funext fun b => Prod.ext rfl ?_⟩
  · show b.2.1 + _ + _ - 1 = b.2.1 - 1 + _ + _
    ring
  · exact (add_assoc _ _ _).trans (congrArg _ (add_smul _ _ _).symm)

/-- A bigon leads from one triple to another. -/
theorem triple_false (a : ℤ × ((diagram hz).Surface → ℤ)) (i k : ℤ) :
    triple hz a (false, i, k + 1) = (target hz, (triple hz a (true, i, k)).2 +
        shift (diagram hz).basepoint (theta hz true)) ∧
      triple hz a (false, i, k) = (target hz, (triple hz a (true, i, k)).2 +
        shift (diagram hz).basepoint (theta hz false)) := by
  rw [(shift_theta hz).2.2]
  constructor <;> refine Prod.ext rfl ?_
  · show ((i, 0) : ℤ × ((diagram hz).Surface → ℤ)) +
      (a + shift (diagram hz).basepoint (theta hz false)) + (k + 1) • loopShift hz =
        (i, 0) + (a + 0) + k • loopShift hz + (_ + _)
    rw [add_smul, one_smul]
    abel
  · show ((i, 0) : ℤ × ((diagram hz).Surface → ℤ)) +
      (a + shift (diagram hz).basepoint (theta hz false)) + k • loopShift hz =
        (i, 0) + (a + 0) + k • loopShift hz + _
    abel

end FurtherNotions.PlusHomology
