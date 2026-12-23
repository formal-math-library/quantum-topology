/-
The linearised equations of the surfaces of rigid currents, with further unknowns and equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSystems
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeBorders
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The signs of rigid currents

The linearised equations of the surfaces of a rigid current become uniquely solvable if further
unknowns and equations are added at the hyperbolic orbits at its ends, and one more equation, which
is positive on translations. If the equations become complex linear instead, the sign changes by
the sign of the current and by signs that depend on the generators only.

## Main result

* `SeibergWitten.VortexSurface.exists_curveBorders`
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Function Manifold3
open SeibergWitten.LargeField SeibergWitten.VortexLine Set
open FurtherProofs.InstantonKnot (sign)
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A finite set can be listed in a given order. -/
private theorem exists_list_precedes {ι β : Type*} [Finite ι] (o : LinearOrder β) {g : ι → β}
    (hg : Injective g) (s : Set ι) :
    ∃ l : List ι, l.Pairwise (fun i j => g i ≠ g j ∧ Precedes o (g i) (g j)) ∧
      ∀ i, i ∈ l ↔ i ∈ s := by
  let := LinearOrder.lift' g hg
  refine ⟨s.toFinite.toFinset.sort, .imp ?_ (Finset.sortedLT_sort _).pairwise, fun i => by simp⟩
  exact fun {i j} h => ⟨hg.ne h.ne, h.le⟩

section Surface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {E : TangentBundle (𝓡 3) Y → Y}

/-- The surface lies over `K`, and its equation is complex linear. -/
private def IsLinearOver (K : Set Y) (C : NormalGraph α J (leftMul he v) E) : Prop :=
  ∀ z ∈ C.curve.interior, (C.map z).2 ∈ K ∧ ∀ (δ : ℝ) (θ : ℝ → ℝ) (q : ℂ × ℂ × ℂ),
    let B := deformedTerm α J (leftMul he v) E C.curve C.frame C.field C.function δ θ z
    B (I • q) = I * B q

/-- The cylinders over elliptic orbits have complex linear equations. -/
private theorem isLinearOver_of_isOrbitGraph {C : NormalGraph α J (leftMul he v) E}
    {T : LinearTube e} {A : ℝ → ℂ →L[ℝ] ℂ} {p q : C.curve.Domain} (h : IsOrbitGraph C T A p q)
    (hA : ∀ t z, A t (I * z) = I * A t z) {K : Set Y} (hK : T.orbit ⊆ K) : IsLinearOver K C := by
  refine fun z hz => ⟨hK ?_, fun δ θ w => ?_⟩
  · rw [h.map_eq z hz]
    exact ⟨(_, 0), rfl, rfl⟩
  intro B
  set s := θ ((constantMove α J E C.curve C.frame (C.function z)).map z).1
  have h1 : fieldJet C.field C.function z = 0 := by
    rw [h.function_eq]
    exact fieldJet_of_eventuallyEq (w := 0) .rfl
  have h2 (w : ℂ × ℂ × ℂ) :
      B w = -A (endCoordinate C.curve p 1 z).im w.1 + s • (δ * T.period * w.1) := by
    have h3 : B w = fderiv ℝ (graphTerm α J (leftMul he v) E C.curve C.frame C.field z)
        (fieldJet C.field C.function z) w + s • graphPart α J (leftMul he v) E C.curve C.frame
          C.field C.function δ z w.1 := rfl
    rw [h3, h1, h.fderiv_eq z w hz, h.graphPart_eq δ z w.1 hz, hA, ← mul_assoc, I_mul_I]
    simp
  rw [h2, h2, show (I • w).1 = I * w.1 from rfl, hA, real_smul, real_smul]
  ring

/-- Surfaces with complex linear equations may be left out if the functions of the further unknowns
and equations vanish there. -/
private theorem exists_forall_lift {m n n' : ℕ} {G' : Fin m → NormalGraph α J (leftMul he v) E}
    {G : Fin n → NormalGraph α J (leftMul he v) E} {f : Fin n → Fin m} {f' : Fin n' → Fin m}
    (hG : G = fun k => G' (f k)) (hf : Injective f) (hf' : Injective f')
    (hff : range f' = (range f)ᶜ) {K : Set Y} (hK : ∀ k, IsLinearOver K (G' (f' k))) :
    ∃ c > 0, ∀ {δ : ℝ} {θ θ' : ℝ → ℝ} {A : (graphsCurve G').Domain → ℝ → ℂ →L[ℝ] ℂ}
      {b b' : FunctionBorder Y} {κ : ℝ}, (∀ a ∈ ({b, b'} : Set (FunctionBorder Y)),
        (∀ i t, ∀ y ∈ K, a.unknown i t y = 0) ∧ ∀ i t, ∀ y ∈ K, a.equation i t y = 0) →
      ∀ (hS : (graphsSystem G' δ θ A b).IsRegular (isSurfaceField_graphs G') κ)
        (hS' : (graphsSystem G' δ θ' A b').IsRegular (isSurfaceField_graphs G') κ)
        (h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ))
        (h' : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ')),
        let S := b.lift (graphsOperator h) (functionVector _) (functionForm _) 0
        let S' := b'.lift (graphsOperator h') (functionVector _) (functionForm _) 0
        (S.IsInvertible ∧ ∀ x, c * κ * ‖x‖ ≤ ‖S x‖) ∧ sign S S' = sign
          ((graphsSystem G' δ θ A b).operator (isSurfaceField_graphs G') hS.isBoundedTerm)
          ((graphsSystem G' δ θ' A b').operator (isSurfaceField_graphs G') hS'.isBoundedTerm) := by
  subst hG
  obtain ⟨c, hc, h⟩ := exists_isInvertible_of_injective G' hf hf' hff
  refine ⟨c, hc, fun {δ θ θ' A b b' κ} hb hS hS' h₁ h₂ => ?_⟩
  have h3 := h (fun k z hz => ⟨?_, fun θ₁ _ => (hK k z hz).2 δ θ₁⟩) hS hS' h₁ h₂
  · exact ⟨h3.1, h3.2.2⟩
  have h4 := hb b (.inl rfl)
  have h5 := hb b' (.inr rfl)
  rintro _ (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  exacts [h4.1 i _ _ (hK k z hz).1, h4.2 i _ _ (hK k z hz).1, h5.1 i _ _ (hK k z hz).1,
    h5.2 i _ _ (hK k z hz).1]

end Surface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*} [Finite ι]
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}
  (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsRegularStructure α J) (hL : L < L₁)
  (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T)

include hP hα hn hJ

/-- The surfaces of a current and the cylinders over its orbits of higher multiplicity. -/
private theorem exists_append_graphs {k : Fin R.card} {n : ℕ}
    {G : Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition}
    {i : Fin n → ι} (hG : IsCurrentGraphs (R.current k) G i) :
    ∃ (n' : ℕ) (G' : Fin (n + n') → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition)
      (i' : Fin (n + n') → ι), (∀ j, ∃ p q, IsOrbitGraph (G' j) (T (i' j))
        (framedLoop (T (i' j)).period 0 1 fun t => R.flow (i' j) (1, t)) p q) ∧ Injective i' ∧
      (∀ j, j ∈ range i' ↔ (R.current k).rest (T j).orbit ≠ 0) ∧
      (∀ j, G' (Fin.castAdd n' j) = G j.succ) ∧
      ∀ j, 1 < (R.current k).rest (T (i' (Fin.natAdd n j))).orbit := by
  choose G₁ p₁ q₁ hG₁ using fun i => exists_isOrbitGraph hP hα hn hJ.1 R i
  obtain ⟨n', ⟨e⟩⟩ := Finite.exists_equiv_fin {j // 1 < (R.current k).rest (T j).orbit}
  let i₂ (j : Fin n') : ι := e.symm j
  refine ⟨n', Fin.append (fun j => G j.succ) fun j => G₁ (i₂ j), Fin.append i i₂, fun j => ?_,
    Fin.append_injective_iff.2 ⟨hG.injective, Subtype.val_injective.comp e.symm.injective,
      fun j j' h => (e.symm j').2.ne' ?_⟩, fun j => ⟨?_, fun h => ?_⟩, Fin.append_left _ _,
        fun j => ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left, Fin.append_left]
      exact hG.exists_isOrbitGraph j
    · rw [Fin.append_right, Fin.append_right]
      exact ⟨_, _, hG₁ (i₂ j)⟩
  · exact (congrArg (fun i => (R.current k).rest (T i).orbit) h).symm.trans
      ((hG.mem_range_iff _).1 ⟨j, rfl⟩)
  · rintro ⟨x, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) x
    · rw [Fin.append_left, (hG.mem_range_iff _).1 ⟨j, rfl⟩]
      exact one_ne_zero
    · rw [Fin.append_right]
      exact (pos_of_gt (e.symm j).2).ne'
  · obtain h4 | h4 := (Nat.one_le_iff_ne_zero.2 h).eq_or_lt
    · obtain ⟨x, rfl⟩ := (hG.mem_range_iff j).2 h4.symm
      exact ⟨_, Fin.append_left _ _ x⟩
    · exact ⟨_, (Fin.append_right i i₂ (e ⟨j, h4⟩)).trans (by simp [i₂])⟩
  · rw [Fin.append_right]
    exact (e.symm j).2

include hL

set_option maxHeartbeats 400000 in
-- the statement names the operators of many surfaces
/-- **The signs of rigid currents**: further unknowns and equations for the linearised equations of
their surfaces. -/
theorem exists_curveBorders : ∃ δ₁ > 0, ∀ δ, 0 < δ → δ < δ₁ →
    ∃ (F F' : GeneratorBelow α Γ L → FunctionBorder Y) (ζ : GeneratorBelow α Γ L → ℤˣ),
      (∀ m, Even (F m).m ∧ ∀ b ∈ ({F m, F' m} : Set (FunctionBorder Y)),
        let Ω := ⋃ i ∈ {i | m.1.1 (T i).orbit = 1}, univ ×ˢ (T i).image (T i).radius
        (∀ i, IsTestField Ω (b.unknown i)) ∧ ∀ i, IsTestField Ω (b.equation i)) ∧
      ∀ (k : Fin R.card) {n : ℕ}
        {G : Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition}
        {i : Fin n → ι}, IsCurrentGraphs (R.current k) G i →
        (F (R.lower k)).n + (F' (R.lower k)).n = (F (R.lower k)).m + (F' (R.lower k)).m ∧
        let Ω : Set (ℝ × Y) := ⋂ i ∈ {i | 1 < (R.current k).rest (T i).orbit},
          (univ ×ˢ (T i).orbit)ᶜ
        ∀ χ : ℝ → Y → ℝ, IsTestField Ω χ → (∀ t y, 0 ≤ χ t y) →
        (∃ z ∈ (G 0).curve.interior, 0 < χ ((G 0).map z).1 ((G 0).map z).2 ∧ ∀ b,
          curveDeriv (moved R.addition (G 0).curve
            (frameSection α J (G 0).curve (G 0).frame (G 0).function ())) z b ≠ (1, 0)) →
        ∀ s₁ : ℝ, ∃ (c : FunctionBorder Y) (s₀ κ : ℝ), s₁ ≤ s₀ ∧
          ((∀ i, IsTestField Ω (c.unknown i)) ∧ ∀ i, IsTestField Ω (c.equation i)) ∧ 0 < κ ∧
        let before := (translationBorder v χ).before (F (R.lower k)) (F' (R.lower k))
        let after := (F (R.upper k)).after (c.double (-v)) (F' (R.lower k))
        let S θ (h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ)) (b : FunctionBorder Y) :=
          b.lift (graphsOperator h) (functionVector G) (functionForm G) 0
        (∀ s s', s₀ ≤ s → s₀ ≤ s' →
          (∀ h, (S (timeSwitch (-s') s) h (after s s')).IsInvertible ∧
            ∀ x, κ * ‖x‖ ≤ ‖S (timeSwitch (-s') s) h (after s s') x‖) ∧
          (s + s₀ ≤ s' → ∀ h, (S (timeSwitch (-s') (-s)) h (before s s')).IsInvertible ∧
            ∀ x, κ * ‖x‖ ≤ ‖S (timeSwitch (-s') (-s)) h (before s s') x‖)) ∧
        ∀ h h', sign (S (timeSwitch (-2 * s₀) (-s₀)) h (before s₀ (2 * s₀)))
            (S (timeSwitch (-2 * s₀) s₀) h' (after s₀ (2 * s₀))) =
          (R.current k).sign * ζ (R.upper k) * ζ (R.lower k) := by
  have hX := isInvariantStructure_leftMul hP.isReebFrame
  obtain ⟨δ₁, hδ₁, hδ⟩ := R.exists_turningFunctions
  refine ⟨δ₁, hδ₁, fun δ h0 h1 => ?_⟩
  obtain ⟨hA, hA', f, f', hf⟩ := hδ δ h0 h1
  obtain ⟨ζ, hζ⟩ := exists_curveSystems hP hα hn hJ hX hL R h0 hA hA' (f := f) (f' := f')
    fun i _ => ⟨(hf i).1, (hf i).2.1, (hf i).2.2.1, (hf i).2.2.2.1⟩
  have horb (i : ι) : (T i).orbit ⊆ (T i).image (T i).radius :=
    image_mono fun p (hp : p.2 = 0) => by simp [hp, (T i).radius_pos]
  -- the hyperbolic orbits of a generator have multiplicity one
  have hhyp (m : GeneratorBelow α Γ L) {i : ι} (hi : (T i).shear ≠ 0) : m.1.1 (T i).orbit ≤ 1 :=
    m.1.2.1.2 _ ((hP.isHyperbolicOrbit_iff i).2 hi)
  choose l hl hl' using fun m : GeneratorBelow α Γ L => exists_list_precedes d.order
    (injective_orbit hP.isFlatBelow.disjoint) {i | (T i).shear ≠ 0 ∧ m.1.1 (T i).orbit ≠ 0}
  let Ω (m : GeneratorBelow α Γ L) : Set (ℝ × Y) :=
    ⋃ i ∈ {i | m.1.1 (T i).orbit = 1}, univ ×ˢ (T i).image (T i).radius
  have hΩ (m : GeneratorBelow α Γ L) {i : ι} (hi : i ∈ l m) :
      univ ×ˢ (T i).image (T i).radius ⊆ Ω m := by
    obtain ⟨h2, h3⟩ := (hl' m i).1 hi
    exact subset_biUnion_of_mem (u := fun i => univ ×ˢ (T i).image (T i).radius)
      (show m.1.1 (T i).orbit = 1 from le_antisymm (hhyp m h2) (Nat.one_le_iff_ne_zero.2 h3))
  have hF (m : GeneratorBelow α Γ L) := isTestField_tubeBorders (P.isLocalFrameOn 0) (f := f)
    (l := l m) fun i hi => ⟨(hf i).1, hΩ m hi⟩
  have hF' (m : GeneratorBelow α Γ L) := isTestField_tubeBorders (P.isLocalFrameOn 0) (f := f')
    (l := l m) fun i hi => ⟨(hf i).2.1, hΩ m hi⟩
  refine ⟨fun m => tubeBorders T f (l m), fun m => tubeBorders T f' (l m),
    fun m => ((l m).map ζ).prod, fun m => ⟨even_tubeBorders fun i _ => (hf i).2.2.1.even, ?_⟩,
      fun k n G i hG => ⟨tubeBorders_add_eq fun i _ => (hf i).2.2.2.2, ?_⟩⟩
  · rintro b (rfl | rfl)
    exacts [hF m, hF' m]
  intro Ω' χ hχ hχ0 hχz s₁
  obtain ⟨n', G', i', h2, h3, h4, h5, h6⟩ := exists_append_graphs hP hα hn hJ R hG
  have h7 := hG.zero_eq hα hJ.1 hX
  rw [h7] at hχz
  obtain ⟨A, c, s₀, κ, hs₁, hc, hκ, hreg⟩ := hζ k h2 h3 h4 χ hχ hχ0 hχz (max s₁ 0)
  obtain ⟨l', e₁, e₂, hl₁⟩ : ∃ l' : ℤˣ → List ι, l' 1 = l (R.upper k) ∧ l' (-1) = l (R.lower k) ∧
      ∀ τ, l' τ = l (if τ = 1 then R.upper k else R.lower k) :=
    ⟨_, congrArg l (if_pos rfl), congrArg l (if_neg (by decide)), fun _ => rfl⟩
  obtain ⟨hreg, hsign⟩ := hreg l' fun τ => hl₁ τ ▸ ⟨hl _, hl' _⟩
  beta_reduce at hreg hsign
  rw [e₁, e₂] at hreg hsign
  -- the functions vanish on the orbits of higher multiplicity
  let K : Set Y := ⋃ i ∈ {i | 1 < (R.current k).rest (T i).orbit}, (T i).orbit
  have hrest {m : GeneratorBelow α Γ L} (hm : m = R.upper k ∨ m = R.lower k) (i : ι) :
      (R.current k).rest (T i).orbit ≤ m.1.1 (T i).orbit := by
    obtain ⟨h8, h9⟩ := (R.current k).rest_le hP.isReebFrame.isContactForm
      (isTamedStructure_leftMul hP.isReebFrame) (T i).orbit
    rcases hm with rfl | rfl
    exacts [h8, h9]
  have hK {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {Ω₁ : Set (ℝ × Y)} {g : ℝ → Y → W}
      (hg : IsTestField Ω₁ g) (h : ∀ t, ∀ y ∈ K, (t, y) ∉ Ω₁) (t : ℝ) (y : Y) (hy : y ∈ K) :
      g t y = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => g p.1 p.2)
      fun h' => h t y hy (hg.2.2 h')
  have hKΩ {m : GeneratorBelow α Γ L} (hm : m = R.upper k ∨ m = R.lower k) (t : ℝ) (y : Y)
      (hy : y ∈ K) : (t, y) ∉ Ω m := by
    intro h8
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 h8
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hP.isFlatBelow.disjoint hij) (horb i hyi) hyj.2
    exact (hi.trans_le (hrest hm i)).ne' hj
  have hKΩ' (t : ℝ) (y : Y) (hy : y ∈ K) : (t, y) ∉ Ω' := by
    intro h8
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
    exact mem_iInter₂.1 h8 i hi ⟨trivial, hyi⟩
  have hvan := before_after_eq_zero (v := v) (K := K) (F := tubeBorders T f (l (R.lower k)))
    (F₁ := tubeBorders T f (l (R.upper k))) (F' := tubeBorders T f' (l (R.lower k))) (c := c)
    (hK hχ hKΩ') (by
      rintro b (rfl | rfl | rfl | rfl)
      · exact ⟨fun i => hK ((hF _).1 i) (hKΩ (.inr rfl)), fun i => hK ((hF _).2 i) (hKΩ (.inr rfl))⟩
      · exact ⟨fun i => hK ((hF _).1 i) (hKΩ (.inl rfl)), fun i => hK ((hF _).2 i) (hKΩ (.inl rfl))⟩
      · exact ⟨fun i => hK ((hF' _).1 i) (hKΩ (.inr rfl)),
          fun i => hK ((hF' _).2 i) (hKΩ (.inr rfl))⟩
      · exact ⟨fun i => hK (hc.1 i) hKΩ', fun i => hK (hc.2 i) hKΩ'⟩)
  -- so the cylinders over these orbits may be left out
  have hlin (j : Fin n') : IsLinearOver K (G' (Fin.natAdd n j)) := by
    obtain ⟨p, q, hpq⟩ := h2 (Fin.natAdd n j)
    have h8 : (T (i' (Fin.natAdd n j))).shear = 0 := by
      by_contra h8
      exact ((h6 j).trans_le (hrest (.inl rfl) _)).not_ge (hhyp (R.upper k) h8)
    refine isLinearOver_of_isOrbitGraph hpq (fun t z => ?_)
      (subset_biUnion_of_mem (u := fun i => (T i).orbit) (h6 j))
    have h9 (w : ℂ) : framedLoop (T (i' (Fin.natAdd n j))).period 0 1
        (fun t => R.flow (i' (Fin.natAdd n j)) (1, t)) t w = (T (i' (Fin.natAdd n j))).period *
          ((T (i' (Fin.natAdd n j))).rotation ((T (i' (Fin.natAdd n j))).period * t) * w) := by
      simp [framedLoop, R.flow_one, h8]
    rw [h9, h9]
    ring
  obtain ⟨c₀, hc₀, hdrop⟩ := exists_forall_lift (G := G) (K := K)
    (G' := Fin.cons ((R.current k).toNormalGraph hα hJ.1 hX) G')
    (f := Fin.castLE (by omega : n + 1 ≤ n + n' + 1))
    (f' := fun j : Fin n' => (Fin.natAdd n j).succ)
    (funext fun j => by
      refine Fin.cases h7 (fun j => ?_) j
      exact (h5 j).symm)
    (Fin.castLE_injective _) ((Fin.succ_injective _).comp (Fin.natAdd_injective _ _)) (by
      ext x
      simp only [mem_range, mem_compl_iff, Fin.ext_iff, Fin.val_succ, Fin.val_natAdd,
        Fin.val_castLE]
      constructor
      · rintro ⟨j, hj⟩ ⟨j', hj'⟩
        omega
      · intro h
        have h8 : n + 1 ≤ x := by
          by_contra! h8
          exact h ⟨⟨x, h8⟩, rfl⟩
        exact ⟨⟨x - (n + 1), by omega⟩, by simp; omega⟩) hlin
  refine ⟨c, s₀, c₀ * κ, (le_max_left _ _).trans hs₁, hc, mul_pos hc₀ hκ,
    fun s s' hs hs' => ⟨fun h => ?_, fun hss h => ?_⟩, ?_⟩
  · have h8 := (hreg s s' hs hs').1
    exact (hdrop (by simpa using hvan s s' _ (.inr rfl)) h8 h8 h h).1
  · have h8 := (hreg s s' hs hs').2 hss
    exact (hdrop (by simpa using hvan s s' _ (.inl rfl)) h8 h8 h h).1
  · rw [neg_mul]
    intro h h'
    have h8 := hreg s₀ (2 * s₀) le_rfl (by linarith [(le_max_right s₁ 0).trans hs₁])
    refine (hdrop (hvan _ _) (h8.2 (by linarith)) h8.1 h h').2.trans ((hsign _ _).trans ?_)
    rw [List.prod_append, Units.val_mul, mul_assoc]

end SeibergWitten.VortexSurface
