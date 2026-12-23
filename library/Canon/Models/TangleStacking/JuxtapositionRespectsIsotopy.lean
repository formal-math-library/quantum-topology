import Canon.Models.TangleStacking.JuxtapositionWith
import Canon.Models.TangleStacking.JuxtapositionUnique
import Canon.Models.TangleStacking.CompactSupportImage
import Canon.Models.TangleStacking.CompactSupportReduction

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A compact set of `ℝ³` is bounded in the horizontal coordinate. -/
theorem exists_abs_fst_le_of_isCompact {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ R : ℝ, ∀ p ∈ K, |p.1| ≤ R := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun p : ℝ × ℝ × ℝ => p.1)
    continuous_fst.continuousOn
  exact ⟨C, fun p hp => by simpa only [Real.norm_eq_abs] using hC p hp⟩

/-- The renumbering of the components of a side-by-side placing that renumbers the left ones by
`e` and keeps the right ones. -/
def leftEquiv {a a' b : ℕ} (e : Fin a ≃ Fin a') : Fin (a + b) ≃ Fin (a' + b) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv)

/-- The renumbering of the components of a side-by-side placing that keeps the left ones and
renumbers the right ones by `e`. -/
def rightEquiv {a b b' : ℕ} (e : Fin b ≃ Fin b') : Fin (a + b) ≃ Fin (a + b') :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) e).trans finSumFinEquiv)

/-- `leftEquiv` on a left component. -/
theorem leftEquiv_castAdd {a a' b : ℕ} (e : Fin a ≃ Fin a') (i : Fin a) :
    leftEquiv (b := b) e (Fin.castAdd b i) = Fin.castAdd b (e i) := by
  simp [leftEquiv]

/-- `leftEquiv` on a right component. -/
theorem leftEquiv_natAdd {a a' b : ℕ} (e : Fin a ≃ Fin a') (i : Fin b) :
    leftEquiv e (Fin.natAdd a i) = Fin.natAdd a' i := by
  simp [leftEquiv]

/-- `rightEquiv` on a left component. -/
theorem rightEquiv_castAdd {a b b' : ℕ} (e : Fin b ≃ Fin b') (i : Fin a) :
    rightEquiv e (Fin.castAdd b i) = Fin.castAdd b' i := by
  simp [rightEquiv]

/-- `rightEquiv` on a right component. -/
theorem rightEquiv_natAdd {a b b' : ℕ} (e : Fin b ≃ Fin b') (i : Fin b) :
    rightEquiv (a := a) e (Fin.natAdd a i) = Fin.natAdd a (e i) := by
  simp [rightEquiv]

/-- Reparametrisations `ρ` of the left components, the identity on the right ones. -/
def leftFamily {a b : ℕ} {X : Type*} [TopologicalSpace X] (ρ : Fin a → (X ≃ₜ X)) :
    Fin (a + b) → (X ≃ₜ X) :=
  fun i => Fin.addCases (motive := fun _ => X ≃ₜ X) ρ (fun _ => Homeomorph.refl X) i

/-- The identity on the left components, reparametrisations `ρ` of the right ones. -/
def rightFamily {a b : ℕ} {X : Type*} [TopologicalSpace X] (ρ : Fin b → (X ≃ₜ X)) :
    Fin (a + b) → (X ≃ₜ X) :=
  fun i => Fin.addCases (motive := fun _ => X ≃ₜ X) (fun _ => Homeomorph.refl X) ρ i

/-- The identity reparametrisation of an annulus keeps the side and turns once. -/
theorem refl_side_and_lift :
    (∀ z, ((Homeomorph.refl (Circle × I)) (z, 0)).2 = 0) ∧ ∃ Θ : C(ℝ × I, ℝ),
      (∀ θ s, ((Homeomorph.refl (Circle × I)) (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) ∧
      ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi :=
  ⟨fun _ => rfl, ⟨ContinuousMap.fst, fun _ _ => rfl, fun _ => (zero_add _).symm⟩⟩

/-- The left move: an isotopy with compact support from `T₁` to `T₁'` carries `juxtWith T₁ T₂` to
`juxtWith T₁' T₂` through the same isotopy, once the width is small and the far shift large
(bounds `ε`, `R` given by the isotopy and `T₂`). -/
theorem exists_isotopicCS_juxtWith_left {T₁ T₁' : RibbonTangle Lab} (h : IsotopicCS T₁ T₁')
    (T₂ : RibbonTangle Lab) :
    ∃ ε R : ℝ, 0 < ε ∧ ∀ (F W : ℝ) (hW4 : W ≤ 1 / 4) (hS₁ : StraightAt T₁ W)
      (hS₁' : StraightAt T₁' W) (hS₂ : StraightAt T₂ W) (hF : farShift T₁ T₂ ≤ F)
      (hF' : farShift T₁' T₂ ≤ F), W ≤ ε → R ≤ F →
      IsotopicCS (juxtWith T₁ T₂ F W hW4 hS₁ hS₂ hF) (juxtWith T₁' T₂ F W hW4 hS₁' hS₂ hF') := by
  obtain ⟨hs, ht, φ, eb, ea, ρb, ρa, hφ, hinv, h0, ⟨ε, hε, hfix⟩, hl, hb, ha, hρ,
    ⟨K, hK, hKfix⟩⟩ := h
  obtain ⟨R₀, hR₀⟩ := exists_abs_fst_le_of_isCompact hK
  refine ⟨ε, R₀ + fstBound T₂ + 1, hε, fun F W hW4 hS₁ hS₁' hS₂ hF hF' hWε hRF => ?_⟩
  have hW := hS₁.1
  have hpl := placeRight_congr hs ht F W
  have hright : ∀ (t : ℝ) y,
      φ (t, placeRight T₁ F W (T₂.toFun y)) = placeRight T₁ F W (T₂.toFun y) := by
    intro t y
    have hqh : (placeRight T₁ F W (T₂.toFun y)).2.2 = (T₂.toFun y).2.2 := rfl
    rcases lt_or_ge (T₂.toFun y).2.2 ε with h1 | h1
    · exact hfix t _ (Or.inl (by rw [hqh]; exact h1))
    rcases lt_or_ge (1 - ε) (T₂.toFun y).2.2 with h2 | h2
    · exact hfix t _ (Or.inr (by rw [hqh]; exact h2))
    apply hKfix t
    intro hqK
    have hq := abs_le.1 (hR₀ _ hqK)
    have hx : (placeRight T₁ F W (T₂.toFun y)).1 = (T₂.toFun y).1 + F := by
      show (T₂.toFun y).1 + wShift _ _ F W (T₂.toFun y).2.2 = _
      rw [wShift_of_mem hW (by linarith) (by linarith)]
    have hB := abs_le.1 (abs_fst_le_fstBound T₂ y)
    linarith
  refine ⟨?_, ?_, φ, leftEquiv eb, leftEquiv ea, leftFamily ρb, leftFamily ρa, hφ, hinv, h0,
    ⟨ε, hε, hfix⟩, fun c => ?_, fun i p => ?_, fun j p => ?_, fun j => ?_, ⟨K, hK, hKfix⟩⟩
  · show T₁.source ++ T₂.source = T₁'.source ++ T₂.source
    rw [hs]
  · show T₁.target ++ T₂.target = T₁'.target ++ T₂.target
    rw [ht]
  · rcases c with i | j
    · induction i using Fin.addCases with
      | left b =>
        show juxtLabel T₁' T₂ (.inl (leftEquiv eb (Fin.castAdd _ b))) =
          juxtLabel T₁ T₂ (.inl (Fin.castAdd _ b))
        rw [leftEquiv_castAdd]
        simpa [juxtLabel] using hl (.inl b)
      | right b =>
        show juxtLabel T₁' T₂ (.inl (leftEquiv eb (Fin.natAdd _ b))) =
          juxtLabel T₁ T₂ (.inl (Fin.natAdd _ b))
        rw [leftEquiv_natAdd]
        simp [juxtLabel]
    · induction j using Fin.addCases with
      | left a =>
        show juxtLabel T₁' T₂ (.inr (leftEquiv ea (Fin.castAdd _ a))) =
          juxtLabel T₁ T₂ (.inr (Fin.castAdd _ a))
        rw [leftEquiv_castAdd]
        simpa [juxtLabel] using hl (.inr a)
      | right a =>
        show juxtLabel T₁' T₂ (.inr (leftEquiv ea (Fin.natAdd _ a))) =
          juxtLabel T₁ T₂ (.inr (Fin.natAdd _ a))
        rw [leftEquiv_natAdd]
        simp [juxtLabel]
  · induction i using Fin.addCases with
    | left b =>
      show φ (1, juxtWithFun T₁ T₂ F W (.inl (Fin.castAdd _ b, p))) =
        juxtWithFun T₁' T₂ F W (.inl (leftEquiv eb (Fin.castAdd _ b),
          leftFamily ρb (Fin.castAdd _ b) p))
      rw [leftEquiv_castAdd]
      simp only [juxtWithFun, leftFamily, Fin.addCases_left]
      exact hb b p
    | right b =>
      show φ (1, juxtWithFun T₁ T₂ F W (.inl (Fin.natAdd _ b, p))) =
        juxtWithFun T₁' T₂ F W (.inl (leftEquiv eb (Fin.natAdd _ b),
          leftFamily ρb (Fin.natAdd _ b) p))
      rw [leftEquiv_natAdd]
      simp only [juxtWithFun, leftFamily, Fin.addCases_right, Homeomorph.refl_apply, id]
      rw [hright 1 (.inl (b, p)), hpl]
  · induction j using Fin.addCases with
    | left a =>
      show φ (1, juxtWithFun T₁ T₂ F W (.inr (Fin.castAdd _ a, p))) =
        juxtWithFun T₁' T₂ F W (.inr (leftEquiv ea (Fin.castAdd _ a),
          leftFamily ρa (Fin.castAdd _ a) p))
      rw [leftEquiv_castAdd]
      simp only [juxtWithFun, leftFamily, Fin.addCases_left]
      exact ha a p
    | right a =>
      show φ (1, juxtWithFun T₁ T₂ F W (.inr (Fin.natAdd _ a, p))) =
        juxtWithFun T₁' T₂ F W (.inr (leftEquiv ea (Fin.natAdd _ a),
          leftFamily ρa (Fin.natAdd _ a) p))
      rw [leftEquiv_natAdd]
      simp only [juxtWithFun, leftFamily, Fin.addCases_right, Homeomorph.refl_apply, id]
      rw [hright 1 (.inr (a, p)), hpl]
  · induction j using Fin.addCases with
    | left a =>
      have e : leftFamily (b := T₂.annuli) ρa (Fin.castAdd _ a) = ρa a := Fin.addCases_left _
      rw [e]
      exact hρ a
    | right a =>
      have e : leftFamily ρa (Fin.natAdd T₁.annuli a) = Homeomorph.refl _ :=
        Fin.addCases_right _
      rw [e]
      exact refl_side_and_lift

/-- The right move: an isotopy with compact support from `T₂` to `T₂'`, conjugated by the
placing `placeRight T₁ F W`, carries `juxtWith T₁ T₂` to `juxtWith T₁ T₂'`, once the width is
small and the far shift large (bounds `ε`, `R` given by the isotopy and `T₁`). -/
theorem exists_isotopicCS_juxtWith_right (T₁ : RibbonTangle Lab) {T₂ T₂' : RibbonTangle Lab}
    (h : IsotopicCS T₂ T₂') :
    ∃ ε R : ℝ, 0 < ε ∧ ∀ (F W : ℝ) (hW4 : W ≤ 1 / 4) (hS₁ : StraightAt T₁ W)
      (hS₂ : StraightAt T₂ W) (hS₂' : StraightAt T₂' W) (hF : farShift T₁ T₂ ≤ F)
      (hF' : farShift T₁ T₂' ≤ F), W ≤ ε → R ≤ F →
      IsotopicCS (juxtWith T₁ T₂ F W hW4 hS₁ hS₂ hF) (juxtWith T₁ T₂' F W hW4 hS₁ hS₂' hF') := by
  obtain ⟨hs, ht, φ, eb, ea, ρb, ρa, hφ, hinv, h0, ⟨ε, hε, hfix⟩, hl, hb, ha, hρ,
    ⟨K, hK, hKfix⟩⟩ := h
  obtain ⟨R₀, hR₀⟩ := exists_abs_fst_le_of_isCompact hK
  refine ⟨ε, R₀ + fstBound T₁ + 1, hε, fun F W hW4 hS₁ hS₂ hS₂' hF hF' hWε hRF => ?_⟩
  have hW := hS₁.1
  have hleft : ∀ (t : ℝ) y,
      φ (t, unplaceRight T₁ F W (T₁.toFun y)) = unplaceRight T₁ F W (T₁.toFun y) := by
    intro t y
    have hqh : (unplaceRight T₁ F W (T₁.toFun y)).2.2 = (T₁.toFun y).2.2 := rfl
    rcases lt_or_ge (T₁.toFun y).2.2 ε with h1 | h1
    · exact hfix t _ (Or.inl (by rw [hqh]; exact h1))
    rcases lt_or_ge (1 - ε) (T₁.toFun y).2.2 with h2 | h2
    · exact hfix t _ (Or.inr (by rw [hqh]; exact h2))
    apply hKfix t
    intro hqK
    have hq := abs_le.1 (hR₀ _ hqK)
    have hx : (unplaceRight T₁ F W (T₁.toFun y)).1 = (T₁.toFun y).1 - F := by
      show (T₁.toFun y).1 - wShift _ _ F W (T₁.toFun y).2.2 = _
      rw [wShift_of_mem hW (by linarith) (by linarith)]
    have hB := abs_le.1 (abs_fst_le_fstBound T₁ y)
    linarith
  refine ⟨?_, ?_, fun q => placeRight T₁ F W (φ (q.1, unplaceRight T₁ F W q.2)),
    rightEquiv eb, rightEquiv ea, rightFamily ρb, rightFamily ρa,
    (contDiff_placeRight T₁ F W).comp
      (hφ.comp (contDiff_fst.prodMk ((contDiff_unplaceRight T₁ F W).comp contDiff_snd))),
    fun t => ?_, fun p => ?_, ⟨ε, hε, fun t p hp => ?_⟩, fun c => ?_, fun i p => ?_,
    fun j p => ?_, fun j => ?_,
    ⟨placeRight T₁ F W '' K, hK.image (contDiff_placeRight T₁ F W).continuous,
      fun t p hp => ?_⟩⟩
  · show T₁.source ++ T₂.source = T₁.source ++ T₂'.source
    rw [hs]
  · show T₁.target ++ T₂.target = T₁.target ++ T₂'.target
    rw [ht]
  · obtain ⟨ψ, hψ, hψ1, hψ2⟩ := hinv t
    refine ⟨fun q => placeRight T₁ F W (ψ (unplaceRight T₁ F W q)),
      (contDiff_placeRight T₁ F W).comp (hψ.comp (contDiff_unplaceRight T₁ F W)),
      fun p => ?_, fun p => ?_⟩
    · simp only [unplaceRight_placeRight, hψ1, placeRight_unplaceRight]
    · simp only [unplaceRight_placeRight, hψ2, placeRight_unplaceRight]
  · show placeRight T₁ F W (φ (0, unplaceRight T₁ F W p)) = p
    rw [h0, placeRight_unplaceRight]
  · show placeRight T₁ F W (φ (t, unplaceRight T₁ F W p)) = p
    rw [hfix t (unplaceRight T₁ F W p) hp, placeRight_unplaceRight]
  · rcases c with i | j
    · induction i using Fin.addCases with
      | left b =>
        show juxtLabel T₁ T₂' (.inl (rightEquiv eb (Fin.castAdd _ b))) =
          juxtLabel T₁ T₂ (.inl (Fin.castAdd _ b))
        rw [rightEquiv_castAdd]
        simp [juxtLabel]
      | right b =>
        show juxtLabel T₁ T₂' (.inl (rightEquiv eb (Fin.natAdd _ b))) =
          juxtLabel T₁ T₂ (.inl (Fin.natAdd _ b))
        rw [rightEquiv_natAdd]
        simpa [juxtLabel] using hl (.inl b)
    · induction j using Fin.addCases with
      | left a =>
        show juxtLabel T₁ T₂' (.inr (rightEquiv ea (Fin.castAdd _ a))) =
          juxtLabel T₁ T₂ (.inr (Fin.castAdd _ a))
        rw [rightEquiv_castAdd]
        simp [juxtLabel]
      | right a =>
        show juxtLabel T₁ T₂' (.inr (rightEquiv ea (Fin.natAdd _ a))) =
          juxtLabel T₁ T₂ (.inr (Fin.natAdd _ a))
        rw [rightEquiv_natAdd]
        simpa [juxtLabel] using hl (.inr a)
  · induction i using Fin.addCases with
    | left b =>
      show placeRight T₁ F W (φ (1, unplaceRight T₁ F W
          (juxtWithFun T₁ T₂ F W (.inl (Fin.castAdd _ b, p))))) =
        juxtWithFun T₁ T₂' F W (.inl (rightEquiv eb (Fin.castAdd _ b),
          rightFamily ρb (Fin.castAdd _ b) p))
      rw [rightEquiv_castAdd]
      simp only [juxtWithFun, rightFamily, Fin.addCases_left, Homeomorph.refl_apply, id]
      rw [hleft 1 (.inl (b, p)), placeRight_unplaceRight]
    | right b =>
      show placeRight T₁ F W (φ (1, unplaceRight T₁ F W
          (juxtWithFun T₁ T₂ F W (.inl (Fin.natAdd _ b, p))))) =
        juxtWithFun T₁ T₂' F W (.inl (rightEquiv eb (Fin.natAdd _ b),
          rightFamily ρb (Fin.natAdd _ b) p))
      rw [rightEquiv_natAdd]
      simp only [juxtWithFun, rightFamily, Fin.addCases_right]
      rw [unplaceRight_placeRight, hb b p]
  · induction j using Fin.addCases with
    | left a =>
      show placeRight T₁ F W (φ (1, unplaceRight T₁ F W
          (juxtWithFun T₁ T₂ F W (.inr (Fin.castAdd _ a, p))))) =
        juxtWithFun T₁ T₂' F W (.inr (rightEquiv ea (Fin.castAdd _ a),
          rightFamily ρa (Fin.castAdd _ a) p))
      rw [rightEquiv_castAdd]
      simp only [juxtWithFun, rightFamily, Fin.addCases_left, Homeomorph.refl_apply, id]
      rw [hleft 1 (.inr (a, p)), placeRight_unplaceRight]
    | right a =>
      show placeRight T₁ F W (φ (1, unplaceRight T₁ F W
          (juxtWithFun T₁ T₂ F W (.inr (Fin.natAdd _ a, p))))) =
        juxtWithFun T₁ T₂' F W (.inr (rightEquiv ea (Fin.natAdd _ a),
          rightFamily ρa (Fin.natAdd _ a) p))
      rw [rightEquiv_natAdd]
      simp only [juxtWithFun, rightFamily, Fin.addCases_right]
      rw [unplaceRight_placeRight, ha a p]
  · induction j using Fin.addCases with
    | left a =>
      have e : rightFamily (b := T₂.annuli) ρa (Fin.castAdd _ a) = Homeomorph.refl _ :=
        Fin.addCases_left _
      rw [e]
      exact refl_side_and_lift
    | right a =>
      have e : rightFamily ρa (Fin.natAdd T₁.annuli a) = ρa a := Fin.addCases_right _
      rw [e]
      exact hρ a
  · show placeRight T₁ F W (φ (t, unplaceRight T₁ F W p)) = p
    have hpK : unplaceRight T₁ F W p ∉ K := fun hm =>
      hp ⟨_, hm, placeRight_unplaceRight T₁ F W p⟩
    rw [hKfix t _ hpK, placeRight_unplaceRight]

/-- Juxtaposition is unique up to isotopy with compact support: two juxtapositions of `T₁` and
`T₂` with the ends `T₁.source ++ T₂.source`, `T₁.target ++ T₂.target` are isotopic through an
isotopy with compact support (the proof of uniqueness, with the compactly supported image
isotopy). -/
theorem IsJuxtaposition.isotopicCSP {T₁ T₂ T T' : RibbonTangle Lab}
    (hs : T.source = T₁.source ++ T₂.source) (ht : T.target = T₁.target ++ T₂.target)
    (hs' : T'.source = T₁.source ++ T₂.source) (ht' : T'.target = T₁.target ++ T₂.target)
    (h : T₁.IsJuxtaposition T₂ T) (h' : T₁.IsJuxtaposition T₂ T') : IsotopicCS T T' := by
  obtain ⟨f₁, f₂, g, hf₁, hf₂, hp₁, hp₂, hg₁, hg₂, hA⟩ := h
  obtain ⟨f₁', f₂', g', hf₁', hf₂', hp₁', hp₂', hg₁', hg₂', hA'⟩ := h'
  obtain ⟨φ, hφ, hφp, e₁, e₂⟩ :=
    exists_glue hf₁ hf₂ hf₁' hf₂' hp₁ hp₂ hp₁' hp₂' hg₁ hg₂ hg₁' hg₂'
  refine isotopicCS_of_isAssembledFrom_image hφ hφp hA ?_ (hs'.trans hs.symm)
    (ht'.trans ht.symm)
  rw [Set.image_union, image_flagMap_comp e₁, image_flagMap_comp e₂]
  exact hA'

/-- When `T₁ ~ T₁'` and `T₂ ~ T₂'` through isotopies with compact support, a juxtaposition of
`T₁`, `T₂` is isotopic, through an isotopy with compact support, to some juxtaposition of `T₁'`,
`T₂'`. -/
theorem IsJuxtaposition.exists_isotopicCS_of_isotopicCS {T₁ T₁' T₂ T₂' T : RibbonTangle Lab}
    (h₁ : IsotopicCS T₁ T₁') (h₂ : IsotopicCS T₂ T₂')
    (hs : T.source = T₁.source ++ T₂.source) (ht : T.target = T₁.target ++ T₂.target)
    (h : T₁.IsJuxtaposition T₂ T) : ∃ T'' : RibbonTangle Lab,
      T''.source = T₁'.source ++ T₂'.source ∧ T''.target = T₁'.target ++ T₂'.target ∧
      T₁'.IsJuxtaposition T₂' T'' ∧ IsotopicCS T T'' := by
  obtain ⟨ε₁, R₁, hε₁, hL⟩ := exists_isotopicCS_juxtWith_left h₁ T₂
  obtain ⟨ε₂, R₂, hε₂, hR⟩ := exists_isotopicCS_juxtWith_right T₁' h₂
  obtain ⟨a₁, ha₁⟩ := exists_straightAt T₁
  obtain ⟨a₁', ha₁'⟩ := exists_straightAt T₁'
  obtain ⟨a₂, ha₂⟩ := exists_straightAt T₂
  obtain ⟨a₂', ha₂'⟩ := exists_straightAt T₂'
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ,
      W = min (min (min a₁ a₁') (min a₂ a₂')) (min (min ε₁ ε₂) (1 / 4)) := ⟨_, rfl⟩
  have hW : 0 < W := by
    rw [hWdef]
    exact lt_min (lt_min (lt_min ha₁.1 ha₁'.1) (lt_min ha₂.1 ha₂'.1))
      (lt_min (lt_min hε₁ hε₂) (by norm_num))
  have hW4 : W ≤ 1 / 4 := by
    rw [hWdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hWε₁ : W ≤ ε₁ := by
    rw [hWdef]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hWε₂ : W ≤ ε₂ := by
    rw [hWdef]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hS₁ : StraightAt T₁ W := ha₁.mono hW (by
    rw [hWdef]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hS₁' : StraightAt T₁' W := ha₁'.mono hW (by
    rw [hWdef]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hS₂ : StraightAt T₂ W := ha₂.mono hW (by
    rw [hWdef]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hS₂' : StraightAt T₂' W := ha₂'.mono hW (by
    rw [hWdef]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ,
      F = max (max (farShift T₁ T₂) (farShift T₁' T₂)) (max (farShift T₁' T₂') (max R₁ R₂)) :=
    ⟨_, rfl⟩
  have hF₁ : farShift T₁ T₂ ≤ F := by
    rw [hFdef]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hF₂ : farShift T₁' T₂ ≤ F := by
    rw [hFdef]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hF₃ : farShift T₁' T₂' ≤ F := by
    rw [hFdef]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hR₁ : R₁ ≤ F := by
    rw [hFdef]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hR₂ : R₂ ≤ F := by
    rw [hFdef]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hA := hL F W hW4 hS₁ hS₁' hS₂ hF₁ hF₂ hWε₁ hR₁
  have hB := hR F W hW4 hS₁' hS₂ hS₂' hF₂ hF₃ hWε₂ hR₂
  refine ⟨juxtWith T₁' T₂' F W hW4 hS₁' hS₂' hF₃, rfl, rfl,
    isJuxtaposition_juxtWith T₁' T₂' F W hW4 hS₁' hS₂' hF₃, ?_⟩
  have h0 : IsotopicCS T (juxtWith T₁ T₂ F W hW4 hS₁ hS₂ hF₁) :=
    IsJuxtaposition.isotopicCSP hs ht rfl rfl h (isJuxtaposition_juxtWith T₁ T₂ F W hW4 hS₁ hS₂ hF₁)
  exact (h0.trans hA).trans hB

/-- When `T₁ ~ T₁'` and `T₂ ~ T₂'` through isotopies with compact support, a juxtaposition of
`T₁`, `T₂` is isotopic to some juxtaposition of `T₁'`, `T₂'`. -/
theorem IsJuxtaposition.exists_isotopic_of_isotopicCS {T₁ T₁' T₂ T₂' T : RibbonTangle Lab}
    (h₁ : IsotopicCS T₁ T₁') (h₂ : IsotopicCS T₂ T₂')
    (hs : T.source = T₁.source ++ T₂.source) (ht : T.target = T₁.target ++ T₂.target)
    (h : T₁.IsJuxtaposition T₂ T) : ∃ T'' : RibbonTangle Lab,
      T''.source = T₁'.source ++ T₂'.source ∧ T''.target = T₁'.target ++ T₂'.target ∧
      T₁'.IsJuxtaposition T₂' T'' ∧ T.Isotopic T'' := by
  obtain ⟨T'', hs'', ht'', hj'', hiso⟩ :=
    IsJuxtaposition.exists_isotopicCS_of_isotopicCS h₁ h₂ hs ht h
  exact ⟨T'', hs'', ht'', hj'', hiso.isotopic⟩

/-- Juxtaposition respects isotopy with compact support, for every placing on both sides: the
two juxtapositions are isotopic. -/
theorem IsJuxtaposition.isotopic_of_isotopicCS {T₁ T₁' T₂ T₂' T T' : RibbonTangle Lab}
    (h₁ : IsotopicCS T₁ T₁') (h₂ : IsotopicCS T₂ T₂')
    (hs : T.source = T₁.source ++ T₂.source) (ht : T.target = T₁.target ++ T₂.target)
    (hs' : T'.source = T₁'.source ++ T₂'.source) (ht' : T'.target = T₁'.target ++ T₂'.target)
    (h : T₁.IsJuxtaposition T₂ T) (h' : T₁'.IsJuxtaposition T₂' T') : T.Isotopic T' :=
  isJuxtaposition_isotopic_of_isotopicCS_of
    (fun hs ht hs' ht' h h' => IsJuxtaposition.isotopic hs ht hs' ht' h h')
    (fun h₁ h₂ hs ht h => IsJuxtaposition.exists_isotopic_of_isotopicCS h₁ h₂ hs ht h)
    h₁ h₂ hs ht hs' ht' h h'

/-- Juxtaposition respects isotopy with compact support, for every placing on both sides: the
two juxtapositions are isotopic through an isotopy with compact support. -/
theorem IsJuxtaposition.isotopicCS_of_isotopicCS {T₁ T₁' T₂ T₂' T T' : RibbonTangle Lab}
    (h₁ : IsotopicCS T₁ T₁') (h₂ : IsotopicCS T₂ T₂')
    (hs : T.source = T₁.source ++ T₂.source) (ht : T.target = T₁.target ++ T₂.target)
    (hs' : T'.source = T₁'.source ++ T₂'.source) (ht' : T'.target = T₁'.target ++ T₂'.target)
    (h : T₁.IsJuxtaposition T₂ T) (h' : T₁'.IsJuxtaposition T₂' T') : IsotopicCS T T' := by
  obtain ⟨T'', hs'', ht'', hj'', hiso⟩ :=
    IsJuxtaposition.exists_isotopicCS_of_isotopicCS h₁ h₂ hs ht h
  exact hiso.trans (IsJuxtaposition.isotopicCSP hs'' ht'' hs' ht' hj'' h')

end TangleStacking
