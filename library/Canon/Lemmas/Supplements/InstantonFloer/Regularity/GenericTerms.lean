/-
Generic smooth perturbations of families of equations are regular in all dimensions, over orbifolds.
-/
import Canon.Lemmas.Supplements.InstantonFloer.Regularity.SingularPerturbations
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CountableClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.NearbySolutions

/-!
# Generic smooth perturbations

In a family of metrics and smooth perturbations on an orbifold with ends, generic further
perturbations from a smooth space make the solutions of all dimensions regular where these
perturbations are not switched off, if the linearised equation with variable perturbations is onto.

## Main result

* `Supplements.Orbifold.exists_isGδ_forall_isRegularTo`: generic perturbations.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Manifold MeasureTheory Function Filter
open FurtherProofs.InstantonKnot (ImaginaryForm IsOntoOver toForm)
open FurtherProofs.Orbifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace Supplements.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {ι : Type} [Fintype ι] {P : Family F Λ} {D : PerturbationSpace F X} {b : ι → Λ → ℝ} {f : Λ → Φ}

/-- The solutions with the limits `x` where one of the perturbations is switched on. -/
private abbrev switchedOn (X : Type*) (b : ι → Λ → ℝ) (W : F.Ends N ε)
    (x : ∀ k, (N k).CriticalClass) : Set ((Λ × (ι → X)) × (M → FormSpace)) :=
  {z | z.2 ∈ W.withLimits x ∧ ∃ i, b i z.1.1 ≠ 0}

/-- An operator is onto for fixed perturbations if it has a dense range there, up to its values. -/
private theorem isOntoOver_of_denseRange {P Q V Y : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace V] [CompleteSpace Y]
    {L : (P × Q) × V →L[ℝ] Y} (hL : (L ∘L .inr ℝ (P × Q) V).IsFredholm) {K : P × V → Y}
    (hK : DenseRange K)
    (h : ∀ v, K v - L ((v.1, 0), v.2) ∈ (L ∘L .inr ℝ (P × Q) V).range) :
    IsOntoOver L (ContinuousLinearMap.snd ℝ P Q).ker := by
  set L' : P × V →L[ℝ] Y := L ∘L (ContinuousLinearMap.inl ℝ P Q).prodMap (.id ℝ V)
  have h1 : range K ⊆ L'.range := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := h v
    refine ⟨v + (0, w), ?_⟩
    have h2 : L' (0, w) = K v - L ((v.1, 0), v.2) := hw
    have h3 : L' v = L ((v.1, 0), v.2) := rfl
    exact (map_add L' _ _).trans (by rw [h2, h3, add_sub_cancel])
  have h2 : L'.IsFredholm := (FurtherProofs.PropertyP.isFredholm_of_comp_inr (L := L') hL).1
  intro y
  obtain ⟨v, hv⟩ := closure_minimal h1 h2.isClosed_range (hK y)
  exact ⟨(v.1, 0), rfl, v.2, hv⟩

variable (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hf : ContDiff ℝ ∞ f)
include hb hf

omit [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] [Finite κ] in
private theorem isInvariant_switchedOn :
    (P.universal D b fun l _ => f l).IsInvariant (switchedOn X b W x) :=
  (Family.isGaugeInvariant_universal hb hf).isInvariant fun _ hz _ h =>
    let ⟨⟨A₀, R, hA₀, h0, hR⟩, hi⟩ := hz
    ⟨⟨A₀, R, hA₀, h0.of_isGaugeEquivalent h, hR⟩, hi⟩

variable (hW : P.IsAdapted W)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
  (hN : ∀ k, (N k).term.IsRegular) [(P.universal D b fun l _ => f l).IsInvariant (switchedOn X b W x)]
include hW hM hN

/-- The linearised equation at a solution is onto for fixed perturbations if the derivative of a
slice map has a dense range. -/
private theorem isOntoOver_ker_snd {z : (Λ × (ι → X)) × (M → FormSpace)}
    {Ψ : (Λ × (ι → X)) × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hΨ : (P.universal D b fun l _ => f l).IsSliceMap z Ψ)
    {v : (Λ × (ι → X)) × F.imaginaryForms.jets} (hΨ' : DifferentiableAt ℝ Ψ v)
    (hv : DenseRange fun u : Λ × F.imaginaryForms.jets => fderiv ℝ Ψ v ((u.1, 0), u.2))
    {y : (P.universal D b fun l _ => f l).SolutionSpace (switchedOn X b W x)}
    {g : F.boundedGaugeGroup} (hg : F.theory.IsTranslate z v ((g • y).parameter, (g • y).field))
    {L : (Λ × (ι → X)) × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : (P.universal D b fun l _ => f l).IsLinearization (y.parameter, y.field) L) :
    IsOntoOver L (ContinuousLinearMap.snd ℝ Λ (ι → X)).ker := by
  have := FiniteDimensional.complete ℝ Φ
  obtain ⟨Ψ', -, -, hL'⟩ := Family.exists_isSliceMap_isLinearization hb W hf (g • y).isSolution
  obtain ⟨h1, h2⟩ := Family.isFredholm_universal hb hW hM hN hf (g • y).isSolution (g • y).mem.1 hL'
  set π : FormSpace →L[ℝ] Fin 3 → ℍ[ℝ] := .pi fun i => PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i.succ
  refine hL'.isOntoOver (Family.isGaugeInvariant_universal hb hf) (g • y).isSolution.isField
    y.isSolution.isField (F.theory.equivalence.symm
      (Problem.SolutionSpace.exists_smul_eq_iff.1 ⟨g, rfl⟩).2) hL
        (isOntoOver_of_denseRange h1 hv fun u => ?_)
  obtain ⟨h3, h4⟩ := hΨ.ae_fderiv_apply_eq (π := π) (fun _ _ _ _ => funext fun i => rfl) hΨ' hg hL'
    ((u.1, 0), u.2)
  have h5 : fderiv ℝ Ψ v ((u.1, 0), u.2) - fderiv ℝ Ψ' 0 ((u.1, 0), u.2) =
      ((fderiv ℝ Ψ v ((u.1, 0), u.2)).1 - (fderiv ℝ Ψ' 0 ((u.1, 0), u.2)).1, 0) :=
    Prod.ext rfl (sub_eq_zero.2 h4)
  refine (congrArg (· ∈ (fderiv ℝ Ψ' 0 ∘L .inr ℝ (Λ × (ι → X)) F.imaginaryForms.jets).range)
    h5).mpr (h2 _ ?_)
  filter_upwards [h3, Lp.coeFn_sub (fderiv ℝ Ψ v ((u.1, 0), u.2)).1 _] with p h4 h5 i
  rw [h5, Pi.sub_apply, map_sub]
  exact sub_eq_zero.2 (congrFun h4 i)

variable [CompleteSpace X] (hP : P.fixedTerm.IsSmoothTerm) (hP' : ∀ m, (P.localTerm m).IsSmoothTerm)
  (hD : IsSmoothSpace D)
include hP hP' hD

/-- Near a solution with bounded derivatives the perturbations with a singular solution form a
closed set without interior. -/
private theorem exists_isClosed_of_orderSize_le
    (z : (P.universal D b fun l _ => f l).SolutionSpace (switchedOn X b W x)) {k : ℝ≥0}
    (hk : ∀ p, F.forms.orderSize 1 z.field p ≤ k)
    (hs : ∀ L, (P.universal D b fun l _ => f l).IsLinearization (z.parameter, z.field) L →
      Surjective L) :
    ∃ Z : Set (ι → X), IsClosed Z ∧ interior Z = ∅ ∧ ∀ᶠ y in 𝓝 z, y.parameter.2 ∉ Z →
      ∀ L, (P.universal D b fun l _ => f l).IsLinearization (y.parameter, y.field) L →
        IsOntoOver L (ContinuousLinearMap.snd ℝ Λ (ι → X)).ker := by
  obtain ⟨Ψ, hΨ, hΨ', hΨL⟩ := Family.exists_isSliceMap_isLinearization hb W hf z.isSolution
  obtain ⟨Z, hZ, hZ', h⟩ := exists_isClosed_singular hb hP hP' hD hf W z.isSolution hk
    (hΨ.of_le one_le_two) hΨ' (Family.isFredholm_universal hb hW hM hN hf z.isSolution z.mem.1 hΨL).1
      (hs _ hΨL)
  refine ⟨(· - z.parameter.2) ⁻¹' Z, hZ.preimage (by fun_prop), ?_, ?_⟩
  · exact ((Homeomorph.subRight z.parameter.2).preimage_interior Z).symm.trans (by rw [hZ']; rfl)
  filter_upwards [Family.eventually_exists_isTranslate_universal hM (fun k B _ f hf hre h =>
    (hN k).eq_zero_of_covForm B.2 ⟨hf, .of_compactSpace _, hre⟩ h) (fun i => (hb i).continuous)
      z z.mem.1 hΨ' h] with y ⟨v, hv, hv0, g, hg⟩ hyZ L hL
  have hv' : v.1 = y.parameter - z.parameter := by
    obtain ⟨w, -, h3⟩ := hg
    exact eq_sub_of_add_eq' (congrArg Prod.fst h3).symm
  exact isOntoOver_ker_snd hb hf hW hM hN hΨ' (hΨ.differentiable (by simp) v)
    (hv hv0 (by rw [hv']; exact hyZ)) hg hL

/-- Near each solution the perturbations with a singular solution form a closed set without
interior. -/
private theorem exists_isClosed_near [∀ k, ConnectedSpace (N k).Slice]
    (hs : ∀ z, (P.universal D b fun l _ => f l).IsSolution z → (∃ i, b i z.1.1 ≠ 0) →
      z.2 ∈ W.withLimits x → ∀ L, (P.universal D b fun l _ => f l).IsLinearization z L →
        Surjective L)
    (z : (P.universal D b fun l _ => f l).SolutionSpace (switchedOn X b W x)) :
    ∃ Z : Set (ι → X), IsClosed Z ∧ interior Z = ∅ ∧ ∀ᶠ y in 𝓝 z, y.parameter.2 ∉ Z →
      ∀ L, (P.universal D b fun l _ => f l).IsLinearization (y.parameter, y.field) L →
        IsOntoOver L (ContinuousLinearMap.snd ℝ Λ (ι → X)).ker := by
  have hA := z.isSolution.isField.1
  obtain ⟨g, hg, h1⟩ := W.exists_orderSize_le hN hA z.mem.1 (Family.IsAdapted.exists_isSolutionAfter
    (P := P.withTerms D z.parameter.2 hb) hW hA
      ((Family.isSolution_withTerms_iff hb).2 z.isSolution).equation_eq_zero)
  obtain ⟨k, hk⟩ := h1 1
  have hB : F.theory.IsField (F.gaugeTransform g z.field) := ⟨hA.gaugeTransform hg, k, fun y =>
    enorm_le_coe.1 ((F.forms.enorm_le_orderSize 1 _ y).trans (hk y))⟩
  let z' : (P.universal D b fun l _ => f l).SolutionSpace (switchedOn X b W x) :=
    ⟨(z.parameter, F.gaugeTransform g z.field),
      Problem.IsInvariant.mem_solutions z.2 hB ⟨g, hg, rfl⟩⟩
  obtain ⟨u, hu⟩ : ∃ u : F.boundedGaugeGroup, u • z = z' :=
    Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, g, hg, rfl⟩
  obtain ⟨Z, hZ, hZ', h⟩ := exists_isClosed_of_orderSize_le hb hf hW hM hN hP hP' hD z' hk
    (hs _ z'.isSolution z'.mem.2 z'.mem.1)
  rw [← hu] at h
  refine ⟨Z, hZ, hZ', ((continuous_const_smul u).continuousAt.eventually h).mono
    fun y hy hyZ L hL => ?_⟩
  obtain ⟨_, -, -, hL'⟩ := Family.exists_isSliceMap_isLinearization hb W hf (u • y).isSolution
  exact hL'.isOntoOver (Family.isGaugeInvariant_universal hb hf) (u • y).isSolution.isField
    y.isSolution.isField (F.theory.equivalence.symm
      (Problem.SolutionSpace.exists_smul_eq_iff.1 ⟨u, rfl⟩).2) hL (hy hyZ _ hL')

/-- Generic perturbations for the solutions with given limits. -/
private theorem exists_isGδ_isRegularTo [SecondCountableTopology X]
    [∀ k, ConnectedSpace (N k).Slice]
    (hs : ∀ z, (P.universal D b fun l _ => f l).IsSolution z → (∃ i, b i z.1.1 ≠ 0) →
      z.2 ∈ W.withLimits x → ∀ L, (P.universal D b fun l _ => f l).IsLinearization z L →
        Surjective L) :
    ∃ G : Set (ι → X), IsGδ G ∧ Dense G ∧ ∀ w ∈ G, ∀ d,
      ((P.withTerms D w hb).problem fun l _ => f l).IsRegularTo
        {z | z.2 ∈ W.withLimits x ∧ ∃ i, b i z.1 ≠ 0} d := by
  obtain ⟨𝒜, h𝒜, hc, hA⟩ := exists_countable_inClass W.isEndSystem x
  have key (A₀ : M → FormSpace) : ∃ G : Set (ι → X), IsGδ G ∧ Dense G ∧
      ∀ y : (P.universal D b fun l _ => f l).SolutionSpace (switchedOn X b W x),
        T.IsNear y.field A₀ → y.parameter.2 ∈ G → ∀ L,
          (P.universal D b fun l _ => f l).IsLinearization (y.parameter, y.field) L →
            IsOntoOver L (ContinuousLinearMap.snd ℝ Λ (ι → X)).ker := by
    have := Problem.SolutionSpace.secondCountableTopology (P := P.universal D b fun l _ => f l)
      (K := switchedOn X b W x) A₀
    obtain ⟨G, hG, hGd, h1⟩ := FurtherProofs.PropertyP.exists_isGδ_of_nhds
      (S := {z : (P.universal D b fun l _ => f l).SolutionSpace (switchedOn X b W x) //
        T.IsNear z.field A₀})
      (f := fun s => s.1.parameter.2) (C := {s | ¬ ∀ L, (P.universal D b fun l _ =>
        f l).IsLinearization (s.1.parameter, s.1.field) L →
          IsOntoOver L (ContinuousLinearMap.snd ℝ Λ (ι → X)).ker}) fun s _ => by
      obtain ⟨Z, hZ, hZ', h⟩ := exists_isClosed_near hb hf hW hM hN hP hP' hD hs s.1
      refine ⟨_, continuous_subtype_val.continuousAt.eventually h, Z, hZ, hZ', ?_⟩
      rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact by_contra fun hyZ => hy' (hy hyZ)
    exact ⟨G, hG, hGd, fun y hy hyG => by_contra fun h => h1 ⟨y, hy⟩ h hyG⟩
  choose G hG hGd h1 using key
  have := h𝒜.to_subtype
  refine ⟨⋂ A₀ : 𝒜, G A₀, .iInter fun A₀ => hG A₀, dense_iInter_of_Gδ (fun A₀ : 𝒜 => hG A₀)
    fun A₀ => hGd A₀, fun w hw d => ?_⟩
  rintro ⟨l, A⟩ ⟨hz, hAx, hi⟩ L hL - -
  have hz' := (Family.isSolution_withTerms_iff hb).1 hz
  obtain ⟨A₀, hA₀, u, hu, hn⟩ := hA A hAx
  have hA' : F.theory.IsField (F.gaugeTransform u A) := by
    obtain ⟨h4, R, hR⟩ := hc A₀ hA₀
    obtain ⟨B, hB⟩ := W.exists_norm_le h4 hR
    obtain ⟨B', hB'⟩ := hn.exists_norm_le
    exact ⟨hz.isField.1.gaugeTransform hu, B' + B, fun y =>
      (norm_le_norm_sub_add _ (A₀ y)).trans (add_le_add (hB' y) (hB y))⟩
  let y : (P.universal D b fun l _ => f l).SolutionSpace (switchedOn X b W x) :=
    ⟨((l, w), F.gaugeTransform u A), Problem.IsInvariant.mem_solutions (z := ((l, w), A))
      (K := switchedOn X b W x) ⟨hz', hAx, hi⟩ hA' ⟨u, hu, rfl⟩⟩
  obtain ⟨_, -, -, hL'⟩ := Family.exists_isSliceMap_isLinearization hb W hf hz'
  obtain ⟨_, -, -, hL''⟩ := Family.exists_isSliceMap_isLinearization hb W hf y.isSolution
  obtain rfl := hL.eq (Family.isLinearization_withTerms hb hz.isField.1 hL')
  intro v
  obtain ⟨⟨l', w'⟩, hw', J, hJ⟩ := hL''.isOntoOver (Family.isGaugeInvariant_universal hb hf) hA'
    hz.isField (F.theory.equivalence.symm ⟨u, hu, rfl⟩) hL'
      (h1 A₀ y hn (mem_iInter.1 hw ⟨A₀, hA₀⟩) _ hL'') v
  obtain rfl : w' = 0 := hw'
  exact ⟨(l', J), hJ⟩

omit [(P.universal D b fun l _ => f l).IsInvariant (switchedOn X b W x)] in
/-- **Generic smooth perturbations** make a family of smooth equations regular in all dimensions
where these perturbations are not switched off, if the linearised equation with variable
perturbations is onto. -/
theorem exists_isGδ_forall_isRegularTo [SecondCountableTopology X] [∀ k, Finite (N k).CriticalClass]
    [∀ k, ConnectedSpace (N k).Slice]
    (hs : ∀ z, (P.universal D b fun l _ => f l).IsSolution z → (∃ i, b i z.1.1 ≠ 0) → ∀ x,
      z.2 ∈ W.withLimits x → ∀ L, (P.universal D b fun l _ => f l).IsLinearization z L →
        Surjective L) :
    ∃ G : Set (ι → X), IsGδ G ∧ Dense G ∧ ∀ w ∈ G, ∀ x d,
      ((P.withTerms D w hb).problem fun l _ => f l).IsRegularTo
        {z | z.2 ∈ W.withLimits x ∧ ∃ i, b i z.1 ≠ 0} d := by
  choose G hG hGd h using fun x =>
    have := isInvariant_switchedOn (P := P) (D := D) (W := W) (x := x) hb hf
    exists_isGδ_isRegularTo hb hf hW hM hN hP hP' hD fun z hz hi hx => hs z hz hi x hx
  exact ⟨⋂ x, G x, .iInter hG, dense_iInter_of_Gδ hG hGd, fun w hw x => h x w (mem_iInter.1 hw x)⟩

end Supplements.Orbifold
