/-
The orientation of the linearised operator of a cobordism without ends.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ClosedCobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TameDolbeault
import Canon.Lemmas.FurtherProofs.SingularSigns.ClosedOperators
import Canon.Lemmas.FurtherProofs.SingularSigns.ComplexEnds
import Canon.Lemmas.FurtherProofs.SingularSigns.DolbeaultOperator
import Canon.Lemmas.FurtherProofs.SingularSigns.StraightLines
import Canon.Lemmas.FurtherProofs.SingularSigns.UnperturbedOperator

/-!
# The orientation over a closed bifold

The determinant line of the linearised operator `D_c` of a connection over a closed almost complex
bifold is oriented by a homotopy from `D_c` to the complex linear operator `∂̄_c + ∂̄_c*`.  The
homotopy `FarTopology.Excision.CobordismData.deformed`, which ends at the complex linear part of
`D_c`, gives the same orientation.

## Main results

* `FarTopology.Excision.CobordismData.exists_isFraming_of_isEmpty`: framings.
* `FarTopology.Excision.CobordismData.exists_transportSign_iff_of_isEmpty`: **the orientations are
  equal.**
-/

open scoped Manifold ContDiff
open Set MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (ImaginaryForm)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (approximable)
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  {R : Realisation U0 T0 Q0 W E}

/-- The complex linear part of a map. -/
private theorem Realises.exists_complexPart {D : U → T} {L : W →L[ℝ] E} (h : R.Realises D L)
    {I : U → U} {J : T → T} {j : W →L[ℝ] W} {j' : E →L[ℝ] E}
    (hI : ∀ u : U0, ∃ v : U0, (v : U) = I u ∧ R.emb v = j (R.emb u))
    (hJ : ∀ f : T0, ∃ g : T0, (g : T) = J f ∧ R.tgt g = j' (R.tgt f)) (u : U0) : ∃ v : T0,
      (v : T) = (2 : ℝ)⁻¹ • D u - (2 : ℝ)⁻¹ • J (D (I u)) ∧
        R.tgt v = FurtherProofs.PropertyP.complexPart j j' L (R.emb u) := by
  obtain ⟨v, hv, hv'⟩ := hI u
  obtain ⟨g, hg, hg'⟩ := hJ ⟨_, h.mapsTo v⟩
  refine ⟨(2 : ℝ)⁻¹ • (⟨_, h.mapsTo u⟩ - g), ?_, ?_⟩
  · rw [← smul_sub, ← hv, ← hg]
    rfl
  · rw [map_smul, map_sub, hg', ← h.comm, ← h.comm, hv']
    rfl

end FloerAnalysis.Orientation.Realisation

namespace FarTopology.Excision.CobordismData

/-- The ends of a straight line. -/
private theorem eq_of_line {U T : Type*} [AddCommGroup T] [Module ℝ T] {D : ℝ → U → T}
    {A B : U → T} (h : ∀ t u, D t u = A u + t • (B u - A u)) : D 0 = A ∧ D 1 = B :=
  ⟨funext fun u => by simp [h], funext fun u => by simp [h]⟩

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (X : CobordismData a b left right S₄ w₄ φ₄)
  {α : MarkedConnection a.atlas univ L.curve} {β : MarkedConnection b.atlas univ L'.curve}
  {c : MarkedConnection X.atlas univ w₄}

/-- The deformed operators lie on a straight line. -/
private theorem deformed_eq (t : ℝ) (u : FrameOneForm X.atlas) :
    X.deformed α β c (fun _ => t) u = deformed.doubled (X.linearised α β c u) +
      t • (X.deformed α β c (fun _ => 1) u - deformed.doubled (X.linearised α β c u)) := by
  have h {T : Type} [AddCommGroup T] [Module ℝ T] (v v' : T) : (1 - t / 2) • v - (t / 2) • v' =
      v + t • ((1 - 1 / 2 : ℝ) • v - (1 / 2 : ℝ) • v' - v) := by module
  exact h (T := FrameZeroForm X.atlas × FrameTwoForm X.atlas) _ _

/-- The standard homotopy is a straight line. -/
private theorem standardHomotopy_eq (t : ℝ) (u : FrameOneForm X.atlas) :
    X.standardHomotopy α β c (fun _ => t) u = deformed.doubled (X.linearised α β c u) +
      t • (X.dolbeault c u - deformed.doubled (X.linearised α β c u)) := by
  have h {T : Type} [AddCommGroup T] [Module ℝ T] (v v' : T) : (1 - t) • v + t • v' =
      v + t • (v' - v) := by module
  exact h (T := FrameZeroForm X.atlas × FrameTwoForm X.atlas) _ _

variable [IsEmpty L.Y] [IsEmpty L'.Y]

/-- Without ends the Sobolev spaces have no weight. -/
private theorem tendsToIn_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ε : ℝ} {k : ℕ}
    {v : ℕ → X.atlas.Index → Coord 4 → F} {u : X.atlas.Index → Coord 4 → F} :
    TendsToIn X.leftEnd X.rightEnd ε k v u ↔ TendsToIn X.leftEnd X.rightEnd 0 k v u := by
  have h1 : IsEmpty a.atlas.Index := ⟨fun i => isEmptyElim (a.atlas.chart i 0)⟩
  have h2 : IsEmpty b.atlas.Index := ⟨fun i => isEmptyElim (b.atlas.chart i 0)⟩
  simp only [TendsToIn, IsEmpty.forall_iff]

private theorem variations_eq (ε : ℝ) : X.variations c ε = X.variations c 0 := by
  simp only [variations, weightedForms, X.tendsToIn_iff (ε := ε)]

private theorem values_eq (ε : ℝ) : X.values c ε = X.values c 0 := by
  simp only [values, weightedValues, X.tendsToIn_iff (ε := ε)]

private theorem isSmoothFunction_time [LindelofSpace W] :
    IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold X.atlas) (time left right) := by
  have h : (time left right : Bifold X.atlas → ℝ) = 0 := time_eq_zero
  exact h ▸ contMDiff_const

section Paths

variable {X} {κ : Type} [IsEmpty κ] {N : κ → BifoldSlice} {δ ρ : κ → ℝ}
  {Φ : BifoldEnds X.metric c.bundle N δ ρ} {S : ∀ e, SliceTerm (N e).quaternions} {r : ℝ}
  [MeasurableSpace W] [BorelSpace W] [LindelofSpace W] {m : Φ.Model X.isOriented X.isConvex S r}
  {U : Submodule ℝ (FrameOneForm X.atlas)}
  {V : Submodule ℝ (FrameZeroForm X.atlas × FrameTwoForm X.atlas)}
  {Q : Set (FrameOneForm X.atlas → ℝ)}
  {R : Realisation U V Q m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume)}
  {w : m.bundle.TwoForm} {ξ : ∀ e, OrbifoldField (N e).metric}

omit [IsEmpty L.Y] [IsEmpty L'.Y] [IsEmpty κ] in
/-- Both homotopies over the orbifold, for operators which gain one derivative. -/
private theorem IsWeighted.isPathToComplex_and [Finite κ] (hR : IsWeighted m 0 R)
    (hw : m.IsFormOf X.complexField ξ w)
    {K : m.bundle.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 m.frame.volume}
    (hL : R.Realises (fun u => deformed.doubled (X.linearised α β c u)) K)
    (hg : IsGaining m.ends.formJet m.ends.valueClass m.ends.formSize m.ends.valueSize K)
    (hc : w.complexPart K - K ∈
      approximable m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume))
    (ht : ∃ C, IsTame m.ends.formJet m.ends.valueClass m.ends.formSize m.ends.valueSize 4 C
      (w.complexPart K - K))
    (hd : ∀ u : U, ∃ f : V, (f : FrameZeroForm X.atlas × FrameTwoForm X.atlas) = X.dolbeault c u ∧
      R.tgt f = w.dolbeaultPart K (R.emb u)) :
    R.IsPathToComplex hR.formSize hR.valueSize (fun t => X.deformed α β c fun _ => t)
        (fun t => K + t • (w.complexPart K - K)) w.jetStructure w.lpStructure ∧
      R.IsPathToComplex hR.formSize hR.valueSize (fun t => X.standardHomotopy α β c fun _ => t)
        (fun t => K + t • (w.dolbeaultPart K - K)) w.jetStructure w.lpStructure := by
  have h (u : U) : ∃ f : V, (f : FrameZeroForm X.atlas × FrameTwoForm X.atlas) =
      deformed.doubled (X.linearised α β c u) ∧ R.tgt f = K (R.emb u) :=
    ⟨⟨_, hL.mapsTo u⟩, rfl, (hL.comm u).symm⟩
  have ht' : ∃ C, IsTame m.ends.formJet m.ends.valueClass m.ends.formSize m.ends.valueSize 4 C
      (w.dolbeaultPart K - K) := by
    obtain ⟨C, hC⟩ := ht
    exact QuaternionBundle.Ends.exists_isTame_dolbeaultPart hw.isSmooth
      (hw.isAtEnds.exists_orderSize_le hw.isSmooth) hC
  refine ⟨hR.isPathToComplex hg ht hc (w.complexPart_comp_jetStructure K) X.deformed_eq h
    fun u => ?_, hR.isPathToComplex hg ht' (QuaternionBundle.TwoForm.dolbeaultPart_sub_mem hc)
      (w.dolbeaultPart_comp_jetStructure K) X.standardHomotopy_eq h hd⟩
  have h1 := hL.exists_complexPart (hR.exists_oneFormI hw) (hR.exists_valueI hw) u
  exact h1.imp fun v hv =>
    ⟨hv.1.trans (GaugeAnalysis.ComplexCobordism.deformed_one X α β c u).symm, hv.2⟩

variable (α β) in
/-- Both homotopies over the orbifold. -/
private theorem IsWeighted.exists_isPathToComplex (hR : IsWeighted m 0 R) (hr : 0 ≤ r)
    (hw : m.IsFormOf X.complexField ξ w) :
    ∃ K : m.bundle.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 m.frame.volume, K.IsFredholm ∧
      R.IsPathToComplex hR.formSize hR.valueSize (fun t => X.deformed α β c fun _ => t)
        (fun t => K + t • (w.complexPart K - K)) w.jetStructure w.lpStructure ∧
      R.IsPathToComplex hR.formSize hR.valueSize (fun t => X.standardHomotopy α β c fun _ => t)
        (fun t => K + t • (w.dolbeaultPart K - K)) w.jetStructure w.lpStructure := by
  have hA := m.isConnection_read (GaugeAnalysis.isOneForm_sub c.isConnection m.isConnection)
  have hb := m.ends.exists_norm_le_of_isEmpty hA
  have hE := m.ends.exists_isEmbedded
  obtain ⟨C, hC⟩ := hE
  have hτ : m.ends.IsClock (time left right) fun e => isEmptyElim e :=
    ⟨X.isSmoothFunction_time, fun e => isEmptyElim e⟩
  have h0 := hR.realises_unperturbed (left_mem_Icc.2 zero_le_one) hr hτ
    (fun e => isEmptyElim e) (C := fun e => isEmptyElim e) (fun e => isEmptyElim e) (P := 0)
      (r := 0) (fun e => isEmptyElim e) hA (fun e => isEmptyElim e) c.isConnection hb
        (by rw [sub_self]; exact zero_mem _)
  have h2 := hR.exists_dolbeault hw _ h0
  simp only [QuaternionBundle.withWeight_zero hτ.isExponent,
    Family.operator_eq_sliceDeriv hA hb hC (P := (0 : Perturbation m.bundle).family Unit)
      (l := ()) rfl ((0 : Perturbation m.bundle).family_term ()).symm] at h0 h2
  have hG := m.ends.isGaining_of_isEmpty 0 hA hb hC
  refine ⟨_, hG.isFredholm, hR.isPathToComplex_and hw (Realisation.realises_of_exists
    (fun u => ⟨⟨_, h0.mapsTo u⟩, congrArg deformed.doubled (ClosedCobordism.linearised_eq X α β c
      (isC1_of_mem_weightedForms (hR.coe_left.le u.2))).symm, (h0.comm u).symm⟩) h0.regular) hG
    (neg_sub _ (w.complexPart _) ▸ neg_mem (m.ends.sub_complexPart_mem 0 hA hb hC w))
    (QuaternionBundle.Ends.exists_isTame_complexPart_zero (R := 0) (B := fun e => isEmptyElim e) hA
      (fun e => isEmptyElim e) hA (by rw [sub_self]; exact zero_mem _) hb hC 4 hw.isSmooth
      hw.isAtEnds) h2⟩

end Paths

variable (c) in
/-- The closed bifold as an orbifold, with its Sobolev spaces. -/
private theorem exists_isWeighted_noEnds : ∃ (_ : MeasurableSpace W) (_ : BorelSpace W)
    (_ : LindelofSpace W)
    (m : (X.noEnds c.bundle).Model X.isOriented X.isConvex (fun e => e.elim) 1)
    (U : Submodule ℝ (FrameOneForm X.atlas))
    (V : Submodule ℝ (FrameZeroForm X.atlas × FrameTwoForm X.atlas))
    (Q : Set (FrameOneForm X.atlas → ℝ))
    (R : Realisation U V Q m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume))
    (w : m.bundle.TwoForm), IsWeighted m 0 R ∧ m.IsFormOf X.complexField (fun e => e.elim) w := by
  let _ : MeasurableSpace W := borel W
  have _ : BorelSpace W := ⟨rfl⟩
  have _ : CompactSpace W := ⟨X.isCompact_univ_of_isEmpty⟩
  have h1 := BifoldEnds.nonempty_model (ho := X.isOriented) (hA := X.isConvex)
    (S := fun e => e.elim) (D := X.noEnds c.bundle) c.isConnection one_pos
  obtain ⟨m⟩ := h1
  have h2 := exists_isWeighted (m := m) (X.areEnds_noEnds c.bundle) zero_le_one
    X.isSmoothFunction_time 0
  obtain ⟨U, V, Q, R, hR⟩ := h2
  have h3 := exists_isFormOf_noEnds m
  obtain ⟨w, hw⟩ := h3
  exact ⟨_, ‹_›, inferInstance, m, U, V, Q, R, w, hR, hw⟩

variable (α β c) in
/-- **Framings over a closed bifold** exist: of the linearised operator `D_c` with its self-dual
summand doubled, and complex ones of its complex linear part and of `∂̄_c + ∂̄_c*`. -/
theorem exists_isFraming_of_isEmpty (ε : ℝ) :
    (∃ h : Border (FrameOneForm X.atlas) (FrameZeroForm X.atlas × FrameTwoForm X.atlas),
      h.IsFraming (fun u => deformed.doubled (X.linearised α β c u)) (X.variations c ε)
        (X.values c ε) (oneFormEvals X.atlas)) ∧
    (∃ f : Border (FrameOneForm X.atlas) (FrameZeroForm X.atlas × FrameTwoForm X.atlas),
      f.IsComplexFraming (X.deformed α β c fun _ => 1) X.complexField.oneFormI
        X.complexField.valueI (X.variations c ε) (X.values c ε) (oneFormEvals X.atlas)) ∧
    ∃ g : Border (FrameOneForm X.atlas) (FrameZeroForm X.atlas × FrameTwoForm X.atlas),
      g.IsComplexFraming (X.dolbeault c) X.complexField.oneFormI X.complexField.valueI
        (X.variations c ε) (X.values c ε) (oneFormEvals X.atlas) := by
  rw [X.variations_eq, X.values_eq]
  have h1 := X.exists_isWeighted_noEnds c
  obtain ⟨_, _, _, m, U, V, Q, R, w, hR, hw⟩ := h1
  have h2 := hR.exists_isPathToComplex α β zero_le_one hw
  obtain ⟨K, hK, h1, h2⟩ := h2
  have h3 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h4 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have d := eq_of_line (T := FrameZeroForm X.atlas × FrameTwoForm X.atlas)
    (X.deformed_eq (α := α) (β := β) (c := c))
  have s := eq_of_line (T := FrameZeroForm X.atlas × FrameTwoForm X.atlas)
    (X.standardHomotopy_eq (α := α) (β := β) (c := c))
  have hK' : (K + (0 : ℝ) • (w.complexPart K - K)).IsFredholm := by simpa using hK
  have hK'' : (K + (0 : ℝ) • (w.dolbeaultPart K - K)).IsFredholm := by simpa using hK
  refine ⟨?_, ?_, ?_⟩
  · have h5 := (h1.realises 0 h3).exists_isFraming hK' (Q₁ := oneFormEvals X.atlas)
      (fun q hq => ((isLinearMap_oneFormEvals hq).mk' _ ∘ₗ U.subtype).isLinear)
      fun u hu => Subtype.ext (eq_zero_of_oneFormEvals (hR.coe_left.le u.2) hu)
    obtain ⟨b, hb, -⟩ := h5
    exact ⟨b, hR.coe_left ▸ hR.coe_right ▸ d.1 ▸ hb⟩
  · exact ((hR.exists_isComplexFraming_and_iff hw (h1.realises 1 h4) h1.comm (h1.isFredholm hK' h4)
      (p := fun _ => True) (q := True) fun _ _ _ _ => Iff.rfl).2 trivial).imp fun f hf => hf.1
  · exact s.2 ▸ ((hR.exists_isComplexFraming_and_iff hw (h2.realises 1 h4) h2.comm
      (h2.isFredholm hK'' h4) (p := fun _ => True) (q := True) fun _ _ _ _ => Iff.rfl).2
        trivial).imp fun f hf => hf.1

/-- **The orientation over a closed bifold.**  Let `h` be a framing of the linearised operator `D_c`
with its self-dual summand doubled, `f` a complex framing of its complex linear part and `g` one of
`∂̄_c + ∂̄_c*`.  The homotopies from `D_c` to these operators carry `h` to `f` and to `g` with one
and the same sign.  So they give the same orientation of the determinant line of `D_c`.  Such
framings exist (`FarTopology.Excision.CobordismData.exists_isFraming_of_isEmpty`). -/
theorem exists_transportSign_iff_of_isEmpty {ε : ℝ}
    {h f g : Border (FrameOneForm X.atlas) (FrameZeroForm X.atlas × FrameTwoForm X.atlas)}
    (hh : h.IsFraming (fun u => deformed.doubled (X.linearised α β c u)) (X.variations c ε)
      (X.values c ε) (oneFormEvals X.atlas))
    (hf : f.IsComplexFraming (X.deformed α β c fun _ => 1) X.complexField.oneFormI
      X.complexField.valueI (X.variations c ε) (X.values c ε) (oneFormEvals X.atlas))
    (hg : g.IsComplexFraming (X.dolbeault c) X.complexField.oneFormI X.complexField.valueI
      (X.variations c ε) (X.values c ε) (oneFormEvals X.atlas)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ σ,
      (TransportSign (fun t => X.deformed α β c fun _ => t) (X.variations c ε) (X.values c ε)
        (oneFormEvals X.atlas) h f σ ↔ σ = s) ∧
      (TransportSign (fun t => X.standardHomotopy α β c fun _ => t) (X.variations c ε)
        (X.values c ε) (oneFormEvals X.atlas) h g σ ↔ σ = s) := by
  rw [X.variations_eq, X.values_eq] at hh hf hg ⊢
  have h1 := X.exists_isWeighted_noEnds c
  obtain ⟨_, _, _, m, U, V, Q, R, w, hR, hw⟩ := h1
  have h2 := hR.exists_isPathToComplex α β zero_le_one hw
  obtain ⟨K, hK, h1, h2⟩ := h2
  have d := eq_of_line (T := FrameZeroForm X.atlas × FrameTwoForm X.atlas)
    (X.deformed_eq (α := α) (β := β) (c := c))
  have s := eq_of_line (T := FrameZeroForm X.atlas × FrameTwoForm X.atlas)
    (X.standardHomotopy_eq (α := α) (β := β) (c := c))
  rw [← hR.coe_left, ← hR.coe_right] at hh hf hg ⊢
  exact h1.exists_transportSign_iff w.jetStructure_comp_self w.lpStructure_comp_self
    (hR.exists_oneFormI hw) (hR.exists_valueI hw) (hR.areControlled zero_le_one
      X.isSmoothFunction_time)
    (fun u hu => Subtype.ext (eq_zero_of_oneFormEvals (hR.coe_left.le u.2) hu))
    (by simpa using hK) (d.1 ▸ hh) h2 (s.1.trans d.1.symm) (by simp) hf (s.2 ▸ hg)

end FarTopology.Excision.CobordismData
