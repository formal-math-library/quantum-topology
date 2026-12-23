/-
Long necks for the birth of a pair of circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.LowerLongNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.BirthNecks

/-!
# Long necks for births

Let a disc of a surface be replaced by a torus with a thin triple of circles, where the second
family of circles off the disc is a lower one and the other two are related upper ones.  Then there
is a marked surface on which the stabilised triple is a long neck.

## Main results

* `RefinedNotions.SignedNaturality.exists_birthLongNeck`: the neck.
-/

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles FurtherProofs.FloerNaturality
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3} {m : Fin D.k}
  {S : ∀ a b, Set (D.Generator a b)} (N : MultiPlace D) {c : BoundaryCoordinates D.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2))

/-- **Long necks for births.** -/
theorem exists_birthLongNeck (H : IsSideSetting D m .minus {1} {0, 2} S) {Δ : MultiAnalyticData D}
    (hΔ : ∀ x : SymmetricProductSpace D.Surface D.d,
      (∃ a ∈ SymmetricProductSpace.points x, a ∈ (c.coord 0).source) → x ∈ Δ.nearDiagonal) :
    ∃ T : MarkedCircles, T.IsThinTriple ∧ ∃ (Z : MarkedSurface D.Surface)
      (X : MarkedSurface (N.model hc T.isTorusSystem).Surface)
      (Δ' : MultiAnalyticData (N.model hc T.isTorusSystem))
      (J' : Fin 3 → Fin 3 → MarkedPath (M := N.model hc T.isTorusSystem) X)
      (J : Fin 3 → Fin 3 → (markedMulti D Z).PathOn) (K : (markedMulti D Z).FamilyOn),
      (∀ i j, i < j → IsNearlySymmetricPathFor SymmetricProductSpace.mk
        (markedMultiData X Δ').nearDiagonal (markedMultiData X Δ').metric (J' i j)) ∧
      IsLongNeck (middleSets (D := markedMulti D Z) m fun i j => markedPoint D Z i j '' S i j)
        (markedMultiData Z Δ) J K T.circle (markedMulti (N.model hc T.isTorusSystem) X)
        (markedMultiData X Δ') J' (markedOver N hc Z T.isTorusSystem X) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨φ, -, -, hfix, hval, hφ⟩ := exists_discTranslation N.coord N.target
  obtain ⟨Z, hZ⟩ : ∃ Z : MarkedSurface D.Surface, (N.pair h01).IsKeptBy Z :=
    ⟨.refl D.Surface, fun x _ u => by
      have : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (MarkedSurface.refl D.Surface).map x =
        ContinuousLinearMap.id ℝ ℂ := mfderiv_id
      rw [this]
      rfl⟩
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) (show (1 : Fin 3) ≠ 2 by decide)
  obtain ⟨Q, hQ⟩ := exists_regularPath (markedMultiData Z Δ) (show (0 : Fin 3) ≠ 2 by decide)
  have H₁ := H.marked Z
  obtain ⟨-, n, hn, hn'⟩ := H₁.exists_lowBounds
  obtain ⟨F, hF, key⟩ := exists_finite_splitNecks H₁.one hn hn' hP hQ
  obtain ⟨p, ⟨hp1, hpF⟩, hp⟩ := ((eventually_centre_notMem N Z hF).and
    (nhdsWithin_le_nhds hval)).exists
  have hτ : IsDiscTranslation N.coord p (φ p) := ⟨hφ p, hfix p, hp⟩
  have hdis := disjoint_source_of_shrunk hc N.disjoint
  let N₀ : MultiPlace D := ⟨c, hc.target, hdis⟩
  obtain ⟨N', hp', -, hN'⟩ := exists_movedPlace (N := N₀) hc hZ hp1
  obtain ⟨c₂, hc₂, hpt⟩ := exists_isShrunkCoordinate N'.coord N'.target (l := 1 / 2) (by norm_num)
    (by norm_num)
  have hsrc : ∀ y ∈ (c₂.coord 0).source, Z.map.symm y ∈ (c.coord 0).source := fun y hy => by
    obtain ⟨hy, hy2⟩ := (hc₂.mem_source y).1 hy
    obtain ⟨x, hx⟩ : ∃ x, φ p x = Z.map.symm y := (φ p).surjective _
    have hxy : (markedThrough ⟨D.Surface, φ p, hτ.1⟩ Z).map.symm y = x :=
      (congrArg (φ p).symm hx.symm).trans ((φ p).symm_apply_apply x)
    have hxc : x ∈ (c.coord 0).source := hxy ▸ (hN' _ hτ).symm.mem_source _ hy
    have hxc' : c.coord 0 x = N'.coord.coord 0 y := hxy ▸ (hN' _ hτ).symm.coord_eq _ hy
    obtain ⟨hxN, -⟩ := (hc.mem_source x).1 hxc
    have h1 : ‖N.coord.coord 0 x‖ < 1 := by
      rw [hc.coord_eq x hxc, hxc', norm_mul]
      norm_num
      linarith
    obtain ⟨h2, h3⟩ := hτ.coord_eq x hxN (h1.trans one_lt_two)
    rw [← hx]
    refine (hc.mem_source _).2 ⟨h2, ?_⟩
    rw [h3]
    exact (norm_add_le _ _).trans_lt (by linarith)
  let N₂ : MultiPlace (markedMulti D Z) := ⟨c₂, hc₂.target,
    N'.disjoint.mono_left fun x hx => ((hc₂.mem_source x).1 hx).1⟩
  obtain ⟨T, N₁, J, K, hT, ⟨r, hr, hr₁⟩, -, -, hS⟩ := key N₂
    (isQuiet_moved (M := N₀) (hij := h01) hΔ hsrc) (hpt ▸ hp' ▸ hpF)
  obtain ⟨U, hU, B, C, O, hev⟩ := hS _ ⟨rfl, rfl, fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨ρ, hev⟩ := hev.exists
  obtain ⟨t, hρ, χ, c', hc', hdis', β, Δ₁, J₁, K₁, Θ, hneck, hd, hs⟩ := hev.exists
  have hc₁ : IsShrunkCoordinate c' N₁.coord (t ^ 20) := hU ▸ hneck.shrunk
  have hcN := isShrunkCoordinate_trans (isShrunkCoordinate_trans hc₂ hr₁) hc₁
  obtain ⟨s, hs0, e⟩ : ∃ s, 0 ≤ s ∧ Real.exp (-s) = 1 / 2 * r * t ^ 20 :=
    ⟨-Real.log (1 / 2 * r * t ^ 20), neg_nonneg.2 (Real.log_nonpos hcN.pos.le hcN.le_one), by
      rw [neg_neg, Real.exp_log hcN.pos]⟩
  let Y : MarkedSurface D.Surface := stretchedSurface N.coord hc.target₀ ⟨D.Surface, φ p, hτ.1⟩ s
  have hY : ∀ x ∈ circleUnion D ∪ range D.w, Y.map x = x := fun x hx => by
    have hx : x ∉ (N.coord.coord 0).source := fun h => disjoint_left.1 N.disjoint h hx
    exact (congrArg (φ p) ((exists_stretchFlow N.coord hc.target₀ (a := 2) (b := 3) two_pos
      (by norm_num) (by norm_num)).choose_spec.choose_spec.2.2.1 s x (.inl hx))).trans
        (hfix p x (.inl hx))
  have hm := IsMatched.squeezed (Z := markedThrough ⟨D.Surface, φ p, hτ.1⟩ Z) (hN' _ hτ) hc hs0
    (e ▸ hcN)
  have hdis₁ := disjoint_source_of_shrunk hc₁ N₁.disjoint
  have e₁ := markedMulti_sewnMarking hc.target hdis T.isTorusSystem Y.isOrientationPreservingOn hY
    hm hdis₁
  obtain ⟨Δ', hΔ'⟩ := exists_markedMultiData_heq e₁ Δ₁
  obtain ⟨J', hJ', hpath⟩ := exists_markedPaths_heq e₁ hΔ' hneck.path
  refine ⟨T, hT, Z, _, Δ', J', J, K, hpath, IsLongNeck.of_eq (.mk hT hneck hd hs hρ) e₁ hΔ' hJ'
    fun i j y q hq => ?_⟩
  have h := markedPoint_overGenerator hc.target hdis T.isTorusSystem Y.isOrientationPreservingOn hY
    hm hdis₁ ((markedPoint D Z i j).symm y) hq
  rw [Equiv.apply_symm_apply] at h
  exact heq_of_eq h.symm

end RefinedNotions.SignedNaturality
