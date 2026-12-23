/-
The homology of the product of the sphere and the circle for its two systems of orientations.
-/
import Canon.Lemmas.FurtherTheory.OrientationSystems.DiskSign
import Canon.Lemmas.FurtherTheory.OrientationSystems.HatArrow
import Canon.Lemmas.FurtherTheory.OrientationSystems.Homology
import Canon.Models.FurtherTheory.FloerCount.Energy
import Canon.Models.FurtherTheory.FloerCount.OrbitCount
import Canon.Models.FurtherTheory.OrientationSystems.SphereCircleBigons

/-!
# Homology of the product of the sphere and the circle

With the basepoint outside the bigons and the complex structure as path, each bigon of the diagram
of `S² × S¹` has one disc up to translation.  The two discs have opposite signs for the systems of
one class and equal signs for those of the other, so the hat homology over the integers is `ℤ²` for
the first and `ℤ/2` for the second.

## Main results

* `FurtherTheory.OrientationSystems.SphereCircle.exists_orbit`: the disc of a bigon and its sign.
* `FurtherTheory.OrientationSystems.SphereCircle.areEquivalent_iff_nonempty_hat_equiv`: the homology
  of the two systems.
-/

open scoped Manifold ContDiff ENNReal
open Set hiding inclusion
open HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis
open SphereCircleFinger (offCircles inclusion)
open FloerTheory.SphereCircleVertex (upperRegion lowerRegion)
open AnalyticDiagram.integralHomology (IsCounted count)

noncomputable section

namespace FurtherTheory.OrientationSystems.SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

section Curves

variable {a b : Fin 1 → Set AngleTorus} (ha : a = range ∘ TorusSlopes.flat)
  (hb : b = range ∘ SineBigon.wave 1)

include ha hb

/-- A class of index one leads from the first crossing to the second. -/
theorem eq_of_isMaslovIndex {x y : SymmetricProductSpace AngleTorus 1} (hx : x ∈ torus a ∩ torus b)
    (hy : y ∈ torus a ∩ torus b) {φ : WhitneyClass (torus a) (torus b) x y}
    (h : IsMaslovIndex a b φ 1) : x = SineBigon.upperGen.1 ∧ y = SineBigon.lowerGen.1 := by
  subst ha hb
  have h1 := (SineBigon.isMaslovIndex_iff_height ⟨x, hx⟩ ⟨y, hy⟩ φ 1).1 h
  rcases SineBigon.eq_upperGen_or_eq_lowerGen ⟨x, hx⟩ with e | e <;>
    rcases SineBigon.eq_upperGen_or_eq_lowerGen ⟨y, hy⟩ with e' | e' <;>
    simp [e, e', SineBigon.crossingHeight_upperGen, SineBigon.crossingHeight_lowerGen] at h1
  exact ⟨congrArg Subtype.val e, congrArg Subtype.val e'⟩

/-- The classes of the bigons have index one. -/
theorem isMaslovIndex_bigon (s : Bool) (μ : ℤ) :
    IsMaslovIndex a b (bigon ha hb s) μ ↔ μ = 1 := by
  subst ha hb
  exact (SineBigon.isMaslovIndex_iff_height SineBigon.upperGen SineBigon.lowerGen _ μ).trans
    (by rw [SineBigon.crossingHeight_upperGen, SineBigon.crossingHeight_lowerGen]; rfl)

/-- A bigon is counted at multiplicity zero when the basepoint is outside both. -/
theorem isCounted_bigon_iff {z : AngleTorus} (hz : z ∈ offCurves a b) (hu : z ∉ upperRegion)
    (hl : z ∉ lowerRegion) (s : Bool) (n : ℤ) :
    IsCounted SymmetricProductSpace.mk a b z (bigon ha hb s) n ↔ n = 0 := by
  have hm : ∀ k, HasClassMultiplicity SymmetricProductSpace.mk a b z (bigon ha hb s) k ↔ k = 0 := by
    subst ha hb
    obtain ⟨f, hf⟩ := exists_isDomain (bigon (a := range ∘ TorusSlopes.flat) rfl rfl s)
    obtain ⟨m, hm⟩ := FloerTheory.SphereCircleVertex.domain_upperGen hf
    exact fun k => (hf z hz k).trans (by rw [(hm z hz).2.2 hu hl])
  refine ⟨fun h => ((h.2 0).1 ((hm 0).2 rfl)).symm, ?_⟩
  rintro rfl
  exact ⟨isMaslovIndex_bigon ha hb s, hm⟩

/-- Each bigon has a model with the domain of its class, which no other class has. -/
theorem exists_bigonModel (s : Bool) : ∃ (f : AngleTorus → ℤ)
    (M : NICE.BigonModel a b SineBigon.upperGen.1 SineBigon.lowerGen.1),
    IsDomain a b (bigon ha hb s) f ∧
    (∀ ψ : WhitneyClass (torus a) (torus b) SineBigon.upperGen.1 SineBigon.lowerGen.1,
      IsDomain a b ψ f → ψ = bigon ha hb s) ∧
    (∀ q ∈ offCurves a b, q ∈ M.chart.param '' Metric.ball 0 1 → f q = 1) ∧
    ∀ q ∈ offCurves a b, q ∉ M.chart.param '' Metric.closedBall 0 1 → f q = 0 := by
  subst ha hb
  obtain ⟨⟨f, M, hf, -, hf₁, hf₀⟩, g, N, hg, -, hg₁, hg₀⟩ :=
    FloerTheory.SphereCircleVertex.exists_bigonPair
  cases s
  · exact ⟨g, N, hg, fun ψ hψ =>
      FloerTheory.SphereCircleVertex.eq_of_domain_eq hψ hg fun _ _ => rfl, hg₁, hg₀⟩
  · exact ⟨f, M, hf, fun ψ hψ =>
      FloerTheory.SphereCircleVertex.eq_of_domain_eq hψ hf fun _ _ => rfl, hf₁, hf₀⟩

/-- A class with a non-negative domain is that of a bigon. -/
theorem exists_eq_bigon
    {φ : WhitneyClass (torus a) (torus b) SineBigon.upperGen.1 SineBigon.lowerGen.1}
    {f : AngleTorus → ℤ} (hf : IsDomain a b φ f)
    (hpos : ∀ q ∈ offCurves a b, 0 ≤ f q) : ∃ s, φ = bigon ha hb s := by
  subst ha hb
  rcases FloerTheory.SphereCircleVertex.eq_or_eq_of_nonneg_domain hf hpos with e | e
  exacts [⟨true, e⟩, ⟨false, e⟩]

/-- The two classes differ. -/
theorem bigon_true_ne_false : bigon ha hb true ≠ bigon ha hb false := by
  subst ha hb
  exact (SineBigon.reflectClass_ne _).symm

end Curves

variable {z : AngleTorus} (hz : inclusion z ∈ offCircles)

/-- The constant path at the complex structure. -/
abbrev complexPath : (diagram hz).StructurePath :=
  complexStructurePath (diagram hz).SymProduct

/-- The discs of the class `φ` between the crossings, up to translation, at the complex
structure. -/
abbrev discs (φ : DiskClass (diagram hz) (source hz) (target hz)) :
    Set (Set C(Metric.closedBall (0 : ℂ) 1, (diagram hz).SymProduct)) :=
  unparametrizedModuli 𝓘(ℝ, Fin ((diagram hz).genus + 1 - 1) → ℂ) (complexPath hz)
    (torus (range ∘ (diagram hz).lower)) (torus (range ∘ (diagram hz).upper))
    (source hz : (diagram hz).SymProduct) (target hz) φ

/-- The hat homology over the integers of the diagram at the complex structure. -/
abbrev hatGroup (or : (diagram hz).Orientations) : ModuleCat (Polynomial ℤ) :=
  (diagram hz).integralHomology or (complexPath hz) .hat univ

/-- **The disc of a bigon**: at the complex structure each bigon has one disc up to translation, and
every system gives it a sign. -/
theorem exists_orbit (s : Bool) :
    ∃ O, discs hz (theta hz s) = {O} ∧ ∀ or : (diagram hz).Orientations,
      CoherentOrientation.diskSign or (complexPath hz) (theta hz s) O = 1 ∨
        CoherentOrientation.diskSign or (complexPath hz) (theta hz s) O = -1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hd : 0 < (diagram hz).genus + 1 - 1 := Nat.one_pos
  let A := AnalyticBridge.data (diagram hz) hd
  obtain ⟨f, M, hf, huniq, hf₁, hf₀⟩ := exists_bigonModel (curves_eq hz).1 (curves_eq hz).2 s
  obtain ⟨O, hO, hreg⟩ := FurtherTheory.FloerCount.exists_unparametrizedModuli_eq_singleton A hp hp'
    (x := source hz) (y := target hz) hf huniq M hf₁ hf₀
  refine ⟨O, hO, fun or => ?_⟩
  exact diskSign_eq_one_or A hp hp' (FurtherTheory.FloerCount.hasSmoothDiscs A)
    (TR.hasDiscIndex_of_smooth hp hp' (FurtherTheory.FloerCount.hasSmoothDiscs A))
    (fun _ h => h) or A.isPath_complexStructurePath (x := source hz) (y := target hz)
    ((isMaslovIndex_bigon (curves_eq hz).1 (curves_eq hz).2 s 1).2 rfl) hreg (hO ▸ mem_singleton O)

/-- Nothing is counted but from the first crossing to the second. -/
theorem count_eq_zero {x y : (diagram hz).Generator} (h : ¬ (x = source hz ∧ y = target hz))
    (J : (diagram hz).StructurePath) (w : DiskClass (diagram hz) x y →
      Set C(Metric.closedBall (0 : ℂ) 1, (diagram hz).SymProduct) → ℤ) (n : ℤ) :
    count SymmetricProductSpace.mk (range ∘ (diagram hz).lower) (range ∘ (diagram hz).upper) z J
      x.1 y.1 w n = 0 := by
  classical
  unfold count
  split_ifs
  · rfl
  refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hc => h ?_
  obtain ⟨e, e'⟩ := eq_of_isMaslovIndex (curves_eq hz).1 (curves_eq hz).2 x.2 y.2 (φ := φ)
    ((hc.1 1).2 rfl)
  exact ⟨Subtype.ext e, Subtype.ext e'⟩

/-- A class with a disc at the complex structure is that of a bigon. -/
theorem exists_eq_theta {φ : DiskClass (diagram hz) (source hz) (target hz)}
    (h : (discs hz φ).Nonempty) : ∃ s, φ = theta hz s := by
  have hd : 0 < (diagram hz).genus + 1 - 1 := Nat.one_pos
  let A := AnalyticBridge.data (diagram hz) hd
  obtain ⟨G, hG⟩ := FurtherTheory.FloerCount.exists_metric_forall_domain_nonneg_and_energy_le
    (AnalyticBridge.pointed (diagram hz) hd)
  obtain ⟨O, v, hv, -⟩ := h
  obtain ⟨g, hg, hg0, -⟩ := (hG A _ A.isPath_complexStructurePath (source hz) (target hz) φ).1 v hv
  exact exists_eq_bigon (curves_eq hz).1 (curves_eq hz).2 hg hg0

/-- A sum with two terms. -/
theorem finsum_eq_add {α : Type*} {F : α → ℤ} {a b : α} (hab : a ≠ b)
    (h : ∀ x, x ≠ a → x ≠ b → F x = 0) : ∑ᶠ x, F x = F a + F b := by
  classical
  rw [finsum_eq_sum_of_support_subset F (s := {a, b}) fun x hx => ?_, Finset.sum_pair hab]
  by_contra hn
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
    not_or] at hn
  exact hx (h x hn.1 hn.2)

/-- **The count of the two bigons.** -/
theorem count_eq (hu : z ∉ upperRegion) (hl : z ∉ lowerRegion)
    {O : Bool → Set C(Metric.closedBall (0 : ℂ) 1, (diagram hz).SymProduct)}
    (hO : ∀ s, discs hz (theta hz s) = {O s})
    (w : DiskClass (diagram hz) (source hz) (target hz) →
      Set C(Metric.closedBall (0 : ℂ) 1, (diagram hz).SymProduct) → ℤ) (n : ℤ) :
    count SymmetricProductSpace.mk (range ∘ (diagram hz).lower) (range ∘ (diagram hz).upper) z
        (complexPath hz) (source hz).1 (target hz).1 w n =
      if n = 0 then w (theta hz true) (O true) + w (theta hz false) (O false) else 0 := by
  classical
  have hc := fun s n => isCounted_bigon_iff (curves_eq hz).1 (curves_eq hz).2
    (basepoint_mem (D := diagram hz)) hu hl s n
  unfold count
  by_cases hn : n < 0
  · rw [if_pos hn, if_neg (by omega)]
  rw [if_neg hn]
  refine (finsum_eq_add (a := theta hz true) (b := theta hz false)
    (bigon_true_ne_false (curves_eq hz).1 (curves_eq hz).2) fun φ h1 h2 => ?_).trans ?_
  · refine ite_eq_right_iff.2 fun _ => ?_
    refine (congrArg (fun S => ∑ᶠ O ∈ S, w φ O) (not_nonempty_iff_eq_empty.1 fun h => ?_)).trans
      finsum_mem_empty
    obtain ⟨s, hs⟩ := exists_eq_theta hz h
    cases s
    exacts [h2 hs, h1 hs]
  have hs : ∀ s, ∑ᶠ O ∈ discs hz (theta hz s), w (theta hz s) O = w (theta hz s) (O s) := fun s =>
    (congrArg (fun S => ∑ᶠ O ∈ S, w (theta hz s) O) (hO s)).trans finsum_mem_singleton
  refine (congrArg₂ (· + ·) (if_congr (hc true n) (hs true) rfl)
    (if_congr (hc false n) (hs false) rfl)).trans ?_
  split_ifs <;> simp

/-- **The hat homology of a system**: it is free of rank two when the discs of the two bigons have
opposite signs and of order two when they have the same sign. -/
theorem nonempty_hat_equiv (hu : z ∉ upperRegion) (hl : z ∉ lowerRegion)
    (or : (diagram hz).Orientations)
    {O : Bool → Set C(Metric.closedBall (0 : ℂ) 1, (diagram hz).SymProduct)}
    (hO : ∀ s, discs hz (theta hz s) = {O s})
    {ε : Bool → ℤˣ} (hε : ∀ s,
      CoherentOrientation.diskSign or (complexPath hz) (theta hz s) (O s) = ε s) :
    (ε true ≠ ε false → Nonempty (hatGroup hz or ≃+ ℤ × ℤ)) ∧
      (ε true = ε false → Nonempty (hatGroup hz or ≃+ ZMod 2)) := by
  let c : ↥(univ : Set (diagram hz).Generator) → ↥(univ : Set (diagram hz).Generator) → ℤ → ℤ :=
    fun x y => count SymmetricProductSpace.mk (range ∘ (diagram hz).lower)
      (range ∘ (diagram hz).upper) z (complexPath hz) x.1.1 y.1.1
      fun φ O => CoherentOrientation.diskSign or (x := x.1) (y := y.1) (complexPath hz) φ O
  have hxy : (⟨source hz, mem_univ _⟩ : ↥(univ : Set (diagram hz).Generator)) ≠
      ⟨target hz, mem_univ _⟩ := fun h => source_ne_target hz (congrArg Subtype.val h)
  have hG : ∀ u : ↥(univ : Set (diagram hz).Generator),
      u = ⟨source hz, mem_univ _⟩ ∨ u = ⟨target hz, mem_univ _⟩ := fun u =>
    (eq_source_or_eq_target hz u.1).imp Subtype.ext Subtype.ext
  have hval : ∀ n, c ⟨source hz, mem_univ _⟩ ⟨target hz, mem_univ _⟩ n =
      if n = 0 then (ε true : ℤ) + ε false else 0 := fun n => by
    rw [← hε, ← hε]
    exact count_eq hz hu hl hO _ n
  have hc : ∀ u v n, c u v n ≠ 0 →
      u = ⟨source hz, mem_univ _⟩ ∧ v = ⟨target hz, mem_univ _⟩ ∧ n = 0 := fun u v n h => by
    have huv : u.1 = source hz ∧ v.1 = target hz := by
      by_contra hn
      exact h (count_eq_zero hz hn _ _ n)
    obtain rfl : u = ⟨source hz, mem_univ _⟩ := Subtype.ext huv.1
    obtain rfl : v = ⟨target hz, mem_univ _⟩ := Subtype.ext huv.2
    refine ⟨rfl, rfl, ?_⟩
    by_contra hn
    exact h ((hval n).trans (if_neg hn))
  have h0 := (hval 0).trans (if_pos rfl)
  constructor <;> intro h
  · refine nonempty_hat_equiv_of_eq_zero hxy hG hc (h0.trans ?_)
    rcases Int.units_eq_one_or (ε true) with e | e <;>
      rcases Int.units_eq_one_or (ε false) with e' | e' <;> simp [e, e'] at h ⊢
  · refine nonempty_hat_equiv_of_ne_zero hxy hG hc ?_
    rw [h0, h]
    rcases Int.units_eq_one_or (ε false) with e | e <;> simp [e]

/-- **The two systems have different homology**: two systems are equivalent exactly when their hat
homologies are isomorphic, and `ℤ²` and `ℤ/2` both occur. -/
theorem areEquivalent_iff_nonempty_hat_equiv (hu : z ∉ upperRegion) (hl : z ∉ lowerRegion) :
    (∀ or or' : (diagram hz).Orientations,
      (diagram hz).AreEquivalent or or' univ ↔ Nonempty (hatGroup hz or ≃+ hatGroup hz or')) ∧
    (∃ or, Nonempty (hatGroup hz or ≃+ ℤ × ℤ)) ∧ ∃ or, Nonempty (hatGroup hz or ≃+ ZMod 2) := by
  choose O hO hO' using exists_orbit hz
  have hε : ∀ (or : (diagram hz).Orientations) s, ∃ ε : ℤˣ,
      CoherentOrientation.diskSign or (complexPath hz) (theta hz s) (O s) = ε := fun or s => by
    rcases hO' s or with e | e
    exacts [⟨1, e⟩, ⟨-1, e⟩]
  choose ε hε using hε
  have hrat : ∀ or or' s, ε or' s = ratio or or' (theta hz s) * ε or s :=
    fun or or' s => Units.ext <| (hε or' s).symm.trans <|
      (diskSign_eq (genus_pos hz) (complexPath hz) (theta hz s) (O s)).trans
        ((congrArg (_ * ·) (hε or s)).trans (Units.val_mul _ _).symm)
  have hat := fun or => nonempty_hat_equiv hz hu hl or hO (hε or)
  have hno : ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B], Nonempty (A ≃+ ℤ × ℤ) →
      Nonempty (B ≃+ ZMod 2) → ¬ Nonempty (A ≃+ B) := fun ⟨e⟩ ⟨e'⟩ ⟨f⟩ =>
    not_finite_iff_infinite.2 (inferInstanceAs (Infinite (ℤ × ℤ)))
      (Finite.of_equiv (ZMod 2) ((e.symm.trans f).trans e').symm.toEquiv)
  have hiff : ∀ or or', (diagram hz).AreEquivalent or or' univ ↔
      (ε or true = ε or false ↔ ε or' true = ε or' false) := fun or or' => by
    rw [areEquivalent_iff_ratio_theta, hrat or or' true, hrat or or' false]
    rcases Int.units_eq_one_or (ε or true) with e | e <;>
      rcases Int.units_eq_one_or (ε or false) with e' | e' <;>
      rcases Int.units_eq_one_or (ratio or or' (theta hz true)) with r | r <;>
      rcases Int.units_eq_one_or (ratio or or' (theta hz false)) with r' | r' <;>
      simp [e, e', r, r']
  refine ⟨fun or or' => (hiff or or').trans ?_, ?_⟩
  · by_cases h : ε or true = ε or false <;> by_cases h' : ε or' true = ε or' false <;>
      simp only [h, h', iff_true, true_iff, iff_false, false_iff, not_true]
    · exact ((hat or).2 h).elim fun e => ((hat or').2 h').elim fun e' => ⟨e.trans e'.symm⟩
    · exact fun ⟨f⟩ => hno ((hat or').1 h') ((hat or).2 h) ⟨f.symm⟩
    · exact hno ((hat or).1 h) ((hat or').2 h')
    · exact ((hat or).1 h).elim fun e => ((hat or').1 h').elim fun e' => ⟨e.trans e'.symm⟩
  · obtain ⟨or⟩ := (diagram hz).nonempty_orientations
    obtain ⟨or', hr⟩ := exists_ratio_theta_eq or fun s => bif s then 1 else -1
    have h : ¬ (diagram hz).AreEquivalent or or' univ := by
      rw [areEquivalent_iff_ratio_theta, hr, hr]
      decide
    rw [hiff] at h
    by_cases h1 : ε or true = ε or false
    · exact ⟨⟨or', (hat or').1 fun h2 => h (iff_of_true h1 h2)⟩, or, (hat or).2 h1⟩
    · exact ⟨⟨or, (hat or).1 h1⟩, or', (hat or').2 (by_contra fun h2 => h (iff_of_false h1 h2))⟩

end FurtherTheory.OrientationSystems.SphereCircle

end
