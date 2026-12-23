/-
The classes of systems of orientations of the crossed diagram of the shell.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Difference.Point
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Difference.Unique
import Canon.Models.FloerTheory.SuturedShellCount.Domains

/-!
# Classes of systems on the shell

On the crossed diagram of the shell two systems of orientations have the ratio `1` or `-1` over the
loop around both bigons, and all other classes from a generator to itself are its powers.  So they
have trivial difference or the parity of the turns along the trajectories through one bigon.

## Main results

* `FurtherNotions.ShellGroups.exists_ratio`: the ratios of two systems.
* `FurtherNotions.ShellGroups.exists_forall_xor`: the two differences.
-/

open scoped Manifold ContDiff
open Set Sutured Sutured.Shell HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerTheory.SuturedShellCount FurtherNotions.SuturedTransfer
open SurfaceFloerData (IsDifference)

noncomputable section

namespace FurtherNotions.ShellGroups

/-- A class of disks from a generator of the crossed diagram to a generator. -/
abbrev Disks (x y : crossed.Generator) : Type :=
  WhitneyClass (torus (range ∘ crossed.lower)) (torus (range ∘ crossed.upper))
    (x : crossed.SymProduct) y

/-- The domain of a class of disks vanishes outside the bigons. -/
theorem domain_eq_zero {x y : crossed.Generator} {φ : Disks x y} {P : crossed.Surface → ℤ}
    (hP : IsDomain (range ∘ crossed.lower) (range ∘ crossed.upper) φ P) {q : Equator}
    (hq : |cosArg (q : ℂ)| < |logRadius (q : ℂ)|) : P q = 0 :=
  have hq := mem_outerRegions_iff.2 hq
  ((hP q (crossed.outerRegions_subset_offCurves hq) 0).1
    ((FarFloer.Sutured.hasClassMultiplicity_iff_of_mem_outerRegions φ hq 0).2 rfl)).symm

/-- A class from a generator to itself has opposite multiplicities at the centres of the bigons. -/
theorem add_centres_eq_zero {φ : Disks startGenerator startGenerator} {P : crossed.Surface → ℤ}
    (hP : IsDomain (range ∘ crossed.lower) (range ∘ crossed.upper) φ P) :
    P (centre false) + P (centre true) = 0 := by
  obtain ⟨B, hB, -⟩ := exists_domain false
  have h1 := add_centres_eq_one hB fun q hq =>
    domain_eq_zero (x := startGenerator) (y := finishGenerator) hB hq
  have hs := isDomain_juxtapose startGenerator.2 startGenerator.2 finishGenerator.2 hP hB
  have h2 : P (centre false) + B (centre false) + (P (centre true) + B (centre true)) = 1 :=
    add_centres_eq_one hs fun q hq =>
      domain_eq_zero (x := startGenerator) (y := finishGenerator) hs hq
  linarith

/-- **The ratio of two systems** over a class from a generator to itself is a power of one sign,
whose exponent is the multiplicity at the centre of a bigon. -/
theorem exists_ratio {T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)}
    (or or' : T.Orientations) : ∃ ε : ℤˣ, ∀ (x : crossed.Generator) (φ : Disks x x)
      (P : crossed.Surface → ℤ), IsDomain (range ∘ crossed.lower) (range ∘ crossed.upper) φ P →
        HasSignRatio (x := x) (y := x) or or' φ (ε ^ P (centre false)) := by
  obtain ⟨χ, hχ, hmul, hone⟩ := exists_ratioCharacter_balanced one_pos or or'
  obtain ⟨B, hB, hB1, -⟩ := exists_domain false
  obtain ⟨C, hC, -, hC0⟩ := exists_domain true
  obtain ⟨b, -, hb⟩ := FarFloer.Signs.exists_inverse startGenerator.2 finishGenerator.2
    (bigonClass false)
  obtain ⟨c, -, hc⟩ := FarFloer.Signs.exists_inverse startGenerator.2 finishGenerator.2
    (bigonClass true)
  have hcen := shape_mem_offCurves false (z := 0) (by simp)
  have hB1 : B (centre false) = 1 := hB1 _ hcen ⟨0, by simp, rfl⟩
  have hC0 : C (centre false) = 0 := hC0 _ hcen (centre_notMem false)
  -- the loop around both bigons and its inverse
  let l : Disks startGenerator startGenerator :=
    juxtapose (y := finishPoint) (bigonClass false) c
  let l' : Disks startGenerator startGenerator :=
    juxtapose (y := finishPoint) (bigonClass true) b
  have hl := isDomain_juxtapose startGenerator.2 finishGenerator.2 startGenerator.2 hB (hc C hC)
  have hl' := isDomain_juxtapose startGenerator.2 finishGenerator.2 startGenerator.2 hC (hb B hB)
  have hinv : χ (x := startGenerator) (y := startGenerator) l' =
      χ (x := startGenerator) (y := startGenerator) l := by
    have := hone (x := startGenerator) (juxtapose l l')
      ((isDomain_juxtapose startGenerator.2 startGenerator.2 startGenerator.2 hl hl').congr
        fun q _ => show B q + -C q + (C q + -B q) = 0 by ring)
    rw [hmul] at this
    exact (eq_inv_of_mul_eq_one_right this).trans (Int.units_inv_eq_self _)
  have key : ∀ (n : ℤ) (φ : Disks startGenerator startGenerator) (P : crossed.Surface → ℤ),
      IsDomain (range ∘ crossed.lower) (range ∘ crossed.upper) φ P → P (centre false) = n →
      χ (x := startGenerator) (y := startGenerator) φ =
        χ (x := startGenerator) (y := startGenerator) l ^ n := by
    intro n
    induction n with
    | zero =>
      intro φ P hP h0
      have h1 := add_centres_eq_zero hP
      refine (hone φ (hP.congr fun q hq => ?_)).trans (zpow_zero _).symm
      exact (domain_eq_of_outer hP (fun _ => domain_eq_zero hP) hq).trans (by
        rw [h0, show P (centre true) = 0 by linarith, ite_self, ite_self, add_zero]
        rfl)
    | succ n ih =>
      intro φ P hP hn
      have h1 := ih (juxtapose φ l') _
        (isDomain_juxtapose startGenerator.2 startGenerator.2 startGenerator.2 hP hl')
        (show P (centre false) + (C (centre false) + -B (centre false)) = n by
          rw [hn, hC0, hB1]; ring)
      rw [hmul, hinv] at h1
      rw [zpow_add_one, ← h1, mul_assoc, Int.units_mul_self, mul_one]
    | pred n ih =>
      intro φ P hP hn
      have h1 := ih (juxtapose φ l) _
        (isDomain_juxtapose startGenerator.2 startGenerator.2 startGenerator.2 hP hl)
        (show P (centre false) + (B (centre false) + -C (centre false)) = -n by
          rw [hn, hC0, hB1]; ring)
      rw [hmul] at h1
      rw [zpow_sub_one, ← h1, mul_inv_cancel_right]
  refine ⟨χ (x := startGenerator) (y := startGenerator) l, fun x φ P hP => ?_⟩
  convert hχ x x φ
  rcases generator_eq_or x with rfl | rfl
  · exact (key _ φ P hP rfl).symm
  · let a : Disks startGenerator finishGenerator := bigonClass false
    have hab := isDomain_juxtapose startGenerator.2 finishGenerator.2 startGenerator.2 hB (hb B hB)
    have h0 := hone (x := startGenerator) (juxtapose a b)
      (hab.congr fun q _ => show B q + -B q = 0 by ring)
    have h1 := key (P (centre false)) (juxtapose (juxtapose a φ) b) _
      (isDomain_juxtapose startGenerator.2 finishGenerator.2 startGenerator.2
        (isDomain_juxtapose startGenerator.2 finishGenerator.2 finishGenerator.2 hB hP) (hb B hB))
      (show B (centre false) + P (centre false) + -B (centre false) = _ by ring)
    rw [hmul] at h0
    rw [hmul, hmul, mul_right_comm, h0, one_mul] at h1
    exact h1.symm

/-- Some class from a generator to itself has multiplicity one at the centre of the first bigon. -/
theorem exists_loop : ∃ (φ : Disks startGenerator startGenerator) (P : crossed.Surface → ℤ),
    IsDomain (range ∘ crossed.lower) (range ∘ crossed.upper) φ P ∧ P (centre false) = 1 := by
  obtain ⟨B, hB, hB1, -⟩ := exists_domain false
  obtain ⟨C, hC, -, hC0⟩ := exists_domain true
  obtain ⟨c, -, hc⟩ := FarFloer.Signs.exists_inverse startGenerator.2 finishGenerator.2
    (bigonClass true)
  have hcen := shape_mem_offCurves false (z := 0) (by simp)
  refine ⟨_, _, isDomain_juxtapose startGenerator.2 finishGenerator.2 startGenerator.2 hB (hc C hC),
    ?_⟩
  show B (centre false) + -C (centre false) = 1
  rw [hB1 _ hcen ⟨0, by simp, rfl⟩, hC0 _ hcen (centre_notMem false), neg_zero, add_zero]

/-- **Two classes of systems**: two systems of the crossed diagram have trivial difference or one
other, and not both. -/
theorem exists_forall_xor :
    ∃ δ : sutures.Spinc → C(OnePoint ((𝓡∂ 3).interior Shell), Circle) →* ℤˣ,
      ∀ (T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper))
        (or or' : T.Orientations), Xor (IsDifference or or' 1) (IsDifference or or' δ) := by
  obtain ⟨f, hf⟩ := exists_pointSign (D := crossed) (p := centre false)
    (shape_mem_offCurves false (by simp))
  refine ⟨fun _ => f, fun T or or' => ?_⟩
  obtain ⟨ε, hε⟩ := exists_ratio or or'
  have key : ∀ (g : C(OnePoint ((𝓡∂ 3).interior Shell), Circle) →* ℤˣ) (ε' : ℤˣ),
      (∀ η P, IsMapDomain crossed η P → g η = ε' ^ P (centre false)) →
      (IsDifference or or' (fun _ => g) ↔ ε = ε') := fun g ε' hg => by
    refine ⟨fun h => ?_, fun h => isDifference_iff.2 fun x s _ φ P η hP hη =>
      hg η P hη ▸ h ▸ hε x φ P hP⟩
    obtain ⟨φ, P, hP, h1⟩ := exists_loop
    obtain ⟨s, hs, -⟩ := crossed.existsUnique_isGeneratorSpinc startGenerator
    obtain ⟨η, hη⟩ := exists_isMapDomain_of_isPeriodicDomain (isPeriodicDomain_of_loop hP)
    have := SurfaceFloerData.hasSignRatio_unique (hε _ φ P hP)
      (isDifference_iff.1 h _ s hs φ P η hP hη)
    rwa [hg η P hη, h1, zpow_one, zpow_one] at this
  have h1 : IsDifference or or' 1 ↔ ε = 1 := key 1 1 fun _ _ _ => (one_zpow _).symm
  rw [h1, key f (-1) hf]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> decide

end FurtherNotions.ShellGroups

end
