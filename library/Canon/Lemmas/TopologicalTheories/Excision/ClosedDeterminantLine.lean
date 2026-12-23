/-
The orientation of the determinant line of a connection over a closed almost complex bifold.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Canon.Lemmas.TopologicalTheories.Excision.ClosedOrientation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.TransportChange
import Canon.Lemmas.GaugeAnalysis.ExcisionSignReversal
import Canon.Lemmas.Supplements.DeterminantLine.FramingSigns

/-!
# One orientation of the determinant line over a closed bifold

Over a closed almost complex bifold a homotopy from the linearised operator `D_c` to a complex
linear operator orients the determinant line of `D_c`: the complex orientation at the end is carried
back to the start.  The homotopy to the complex linear part of `D_c` and the standard homotopy to
`∂̄_c + ∂̄_c*` give the same orientation.

## Main result

* `FarTopology.Excision.CobordismData.existsUnique_orientation_of_isEmpty`
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open FarFloer.Taubes (IsCarriedToComplex)
open FloerAnalysis.Orientation (transportSign_change_left)
open Supplements.DeterminantLine (IsInducedBy Line exists_equiv_units exists_isInducedBy)
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FarTopology.Excision.CobordismData

/-- If two homotopies from one linear map to complex linear maps carry each framing to complex
framings with the same sign, then they give one orientation of the determinant line. -/
private theorem existsUnique_ray {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {A B : ℝ → U → T}
    (hA : IsLinearMap ℝ fun u : U0 => A 0 u) (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0)
    (h0 : (fun _ => 0) ∈ Q0) {J : U → U} {K : T → T} {h₀ f g : Border U T}
    (hh₀ : h₀.IsFraming (A 0) U0 T0 Q0) (hf : f.IsComplexFraming (A 1) J K U0 T0 Q0)
    (hg : g.IsComplexFraming (B 1) J K U0 T0 Q0)
    (h : ∀ {h f g}, h.IsFraming (A 0) U0 T0 Q0 → f.IsComplexFraming (A 1) J K U0 T0 Q0 →
      g.IsComplexFraming (B 1) J K U0 T0 Q0 → ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ σ,
        (TransportSign A U0 T0 Q0 h f σ ↔ σ = s) ∧ (TransportSign B U0 T0 Q0 h g σ ↔ σ = s)) :
    ∃! o : Module.Ray ℝ (Line hA T0), ∀ h, h.IsFraming (A 0) U0 T0 Q0 →
      (IsInducedBy h o ↔ IsCarriedToComplex A J K U0 T0 Q0 h) ∧
      (IsInducedBy h o ↔ IsCarriedToComplex B J K U0 T0 Q0 h) := by
  choose s hs hfg using fun b : {b : Border U T // b.IsFraming (A 0) U0 T0 Q0} => h b.2 hf hg
  have hu (b) : IsUnit (s b) := Int.isUnit_iff.2 (hs b)
  obtain ⟨e, he⟩ := exists_equiv_units hA T0 hQ h0 hh₀ (u := fun b => (hu b).unit) fun b b' => by
    have h1 := (hfg b _).1.1 (transportSign_change_left hA b.2 b'.2 ((hfg b' _).1.2 rfl))
    rw [Units.ext_iff, IsUnit.unit_spec, IsUnit.unit_spec, ← h1]
    rcases hs b' with h2 | h2 <;> rw [h2] <;> omega
  have h1 {b} (hb : b.IsFraming (A 0) U0 T0 Q0) (o) :
      IsInducedBy b o ↔ e o = (hu ⟨b, hb⟩).unit := by
    refine ⟨he ⟨b, hb⟩ o, fun h2 => ?_⟩
    obtain ⟨o', ho'⟩ := exists_isInducedBy (hD := hA) (T0 := T0) (f := b)
      ⟨hb.1, fun _ => trivial, hb.2.2⟩
    rwa [e.injective (h2.trans (he ⟨b, hb⟩ o' ho').symm)]
  have h2 {b} (hb : b.IsFraming (A 0) U0 T0 Q0) :
      (s ⟨b, hb⟩ = 1 ↔ IsCarriedToComplex A J K U0 T0 Q0 b) ∧
        (s ⟨b, hb⟩ = 1 ↔ IsCarriedToComplex B J K U0 T0 Q0 b) := by
    refine ⟨⟨fun h3 => ⟨f, hf, (hfg ⟨b, hb⟩ _).1.2 h3.symm⟩, ?_⟩,
      fun h3 => ⟨g, hg, (hfg ⟨b, hb⟩ _).2.2 h3.symm⟩, ?_⟩
    · rintro ⟨f', hf', h3⟩
      obtain ⟨t, -, h4⟩ := h hb hf' hg
      exact ((hfg ⟨b, hb⟩ 1).2.1 ((h4 1).2.2 ((h4 1).1.1 h3))).symm
    · rintro ⟨g', hg', h3⟩
      obtain ⟨t, -, h4⟩ := h hb hf hg'
      exact ((hfg ⟨b, hb⟩ 1).1.1 ((h4 1).1.2 ((h4 1).2.1 h3))).symm
  refine ⟨e.symm 1, fun b hb => ?_, fun o ho => ?_⟩
  · rw [h1 hb, e.apply_symm_apply, eq_comm, Units.ext_iff, IsUnit.unit_spec, Units.val_one]
    exact h2 hb
  · rw [← e.symm_apply_apply o]
    exact congrArg e.symm ((by decide : ∀ a b : ℤˣ, (a = b ↔ (b : ℤ) = 1) → a = 1) _ _
      ((h1 hh₀ o).symm.trans ((ho h₀ hh₀).1.trans (h2 hh₀).1.symm)))

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (X : CobordismData a b left right S₄ w₄ φ₄)
  {α : MarkedConnection a.atlas univ L.curve} {β : MarkedConnection b.atlas univ L'.curve}
  {c : MarkedConnection X.atlas univ w₄}

/-- The start of the homotopies is the linearised operator with its self-dual summand doubled. -/
private theorem deformed_zero : X.deformed α β c (fun _ => 0) = fun u =>
    deformed.doubled (X.linearised α β c u) := funext fun u => by
  have h {T : Type} [AddCommGroup T] [Module ℝ T] (v v' : T) :
    (1 - 0 / 2 : ℝ) • v - (0 / 2 : ℝ) • v' = v := by module
  exact h (T := FrameZeroForm X.atlas × FrameTwoForm X.atlas) _ _

variable [IsEmpty L.Y] [IsEmpty L'.Y] [Nonempty W]

/-- **One orientation of the determinant line over a closed bifold.**  Let `D` be the linearised
operator of a connection over a closed almost complex bifold, which is the start of both homotopies.
There is exactly one orientation `o` of its determinant line `det (ker D) ⊗ (det (coker D))^*` such
that the framings which give `o` are those that the homotopy to the complex linear part of `D`
carries to complex framings, and also those that the standard homotopy carries to complex framings
of `∂̄_c + ∂̄_c*`.  So the complex orientations of both operators, carried back to `D`, are `o`. -/
theorem existsUnique_orientation_of_isEmpty {ε : ℝ} {U : Submodule ℝ (FrameOneForm X.atlas)}
    {V : Submodule ℝ (FrameZeroForm X.atlas × FrameTwoForm X.atlas)}
    (hU : (U : Set (FrameOneForm X.atlas)) = X.variations c ε)
    (hV : (V : Set (FrameZeroForm X.atlas × FrameTwoForm X.atlas)) = X.values c ε)
    (hD : IsLinearMap ℝ fun u : U => X.deformed α β c (fun _ => 0) u) :
    ∃! o : Module.Ray ℝ (Line hD V),
      ∀ h : Border (FrameOneForm X.atlas) (FrameZeroForm X.atlas × FrameTwoForm X.atlas),
      h.IsFraming (X.deformed α β c fun _ => 0) U V (oneFormEvals X.atlas) →
      (IsInducedBy h o ↔ IsCarriedToComplex (fun t => X.deformed α β c fun _ => t)
        X.complexField.oneFormI X.complexField.valueI U V (oneFormEvals X.atlas) h) ∧
      (IsInducedBy h o ↔ IsCarriedToComplex (fun t => X.standardHomotopy α β c fun _ => t)
        X.complexField.oneFormI X.complexField.valueI U V (oneFormEvals X.atlas) h) := by
  have h1 := X.exists_isFraming_of_isEmpty α β c ε
  obtain ⟨h1, h2, h3⟩ := h1
  obtain ⟨h₀, hh₀⟩ := h1
  obtain ⟨f, hf⟩ := h2
  obtain ⟨g, hg⟩ := h3
  rw [← hU, ← hV] at hh₀ hf hg
  rw [← X.deformed_zero] at hh₀
  rw [← X.standardHomotopy_one (α := α) (β := β)] at hg
  have h0 : (fun _ => 0) ∈ oneFormEvals X.atlas := by
    obtain ⟨i, z, hz, -⟩ := X.atlas.exists_chart (Classical.arbitrary W)
    exact ⟨i, z, 0, hz, funext fun u => by simp [innerEnd]⟩
  refine existsUnique_ray (T := FrameZeroForm X.atlas × FrameTwoForm X.atlas)
    (A := fun t => X.deformed α β c fun _ => t) (B := fun t => X.standardHomotopy α β c fun _ => t)
    hD (fun _ => GaugeAnalysis.Excision.neg_mem_oneFormEvals) h0 hh₀ hf hg fun {h f g} hh hf hg => ?_
  rw [hU, hV] at hh hf hg ⊢
  rw [X.deformed_zero] at hh
  rw [X.standardHomotopy_one] at hg
  exact X.exists_transportSign_iff_of_isEmpty hh hf hg

end FarTopology.Excision.CobordismData
