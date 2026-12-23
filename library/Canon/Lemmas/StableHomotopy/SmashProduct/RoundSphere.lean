import Canon.Lemmas.StableHomotopy.SignThom.SphereRound
import Canon.Lemmas.StableHomotopy.SmashProduct.SmashMap
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Smash products of a spectrum with the round spheres

For every spectrum `X` the structure maps of the spectrum of the round spheres `S^{n+1}` give weak
equivalences `X ∧ S^{n+1} → Ω (X ∧ S^{n+2})`.

## Main statements

* `SequentialSpectrum.weakEquivalences_smashLoop_roundSpectrum`
* `SequentialSpectrum.weakEquivalences_smashCircle`: the same for `X ∧ S¹`, with `S¹` as the
  quotient of the interval.
-/

open CategoryTheory Matrix GenLoop
open scoped unitInterval

noncomputable section

namespace GSpectrum.SignThom

variable {n : ℕ}

instance : T2Space (RoundSphere n) := by
  let ρ (v : Fin (n + 1) → ℝ) : ℝ := max 0 (1 - v ⬝ᵥ v)
  have hρ {v} (h : 1 ≤ v ⬝ᵥ v) : ρ v = 0 := max_eq_left (by linarith)
  refine T2Space.of_injective_continuous (Y := ℝ × (Fin (n + 1) → ℝ))
    (f := Quot.lift (fun v => (ρ v, ρ v • v)) fun v w h => by simp [hρ h.1, hρ h.2])
    (Quot.ind fun v => Quot.ind fun w h => ?_) (continuous_quot_lift _ (by fun_prop))
  obtain ⟨h1, h2⟩ : ρ v = ρ w ∧ ρ v • v = ρ w • w := Prod.ext_iff.1 h
  rcases le_or_gt 1 (v ⬝ᵥ v) with hv | hv
  · have : 1 - w ⬝ᵥ w ≤ ρ w := le_max_right _ _
    exact round_eq_round hv (by rw [← h1, hρ hv] at this; linarith)
  · have : ρ v ≠ 0 := (lt_max_of_lt_right (by linarith)).ne'
    rw [← h1] at h2
    rw [smul_right_injective _ this h2]

/-- A map out of `A × S^{n+1}` is continuous if it is so on `A × ℝ^{n+1}`. -/
theorem continuous_of_comp_round {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    {f : A × RoundSphere n → Y}
    (hf : Continuous fun p : A × (Fin (n + 1) → ℝ) => f (p.1, round p.2)) : Continuous f := by
  let g (v : Set.Icc (-1 : Fin (n + 1) → ℝ) 1) : RoundSphere n := round v
  have hg : Continuous g := continuous_round.comp continuous_subtype_val
  have hs : Function.Surjective g := Quot.ind fun v => by
    rcases le_or_gt 1 (v ⬝ᵥ v) with hv | hv
    · exact ⟨⟨1, by simp [Pi.le_def], le_rfl⟩, round_eq_round one_le_one_dotProduct hv⟩
    · refine ⟨⟨v, ?_⟩, rfl⟩
      have h (i) : |v i| ≤ 1 := (norm_le_pi_norm v i).trans
        (not_lt.1 fun h => hv.not_ge (one_le_dotProduct_of_norm h.le))
      exact ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩
  have hp : IsProperMap (Prod.map (id : A → A) g) := isProperMap_id.prodMap hg.isProperMap
  have hq := hp.isClosedMap.isQuotientMap hp.continuous (Function.surjective_id.prodMap hs)
  exact hq.continuous_iff.2 (hf.comp (continuous_id.prodMap continuous_subtype_val))

/-- The first coordinate may be replaced by its nearest point in `[-1, 1]`. -/
theorem round_vecCons_clip (a : ℝ) (v : Fin n → ℝ) :
    round (vecCons (2 * (clip a : ℝ) - 1) v) = round (vecCons a v) := by
  rcases le_total |a| 1 with h | h
  · rw [coord_clip h]
  · exact round_eq_round (one_le_cons (Or.inl (one_le_sq_of_mem (clip_of_one_le_abs h))))
      (one_le_cons (Or.inl ((one_le_sq_iff_one_le_abs a).2 h)))

theorem one_le_smul_dotProduct_smul {c : ℝ} (hc : 1 ≤ c) {v : Fin n → ℝ} (h : 1 ≤ v ⬝ᵥ v) :
    1 ≤ (c • v) ⬝ᵥ (c • v) := by
  simpa using one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le hc h)

/-- The multiplication of the vectors by `1 + s`, for `0 ≤ s ≤ 1`. -/
def scale (n : ℕ) : C(I × RoundSphere n, RoundSphere n) where
  toFun p := Quot.lift (fun v => round ((1 + (p.1 : ℝ)) • v)) (fun v w h => round_eq_round
    (one_le_smul_dotProduct_smul (le_add_of_nonneg_right p.1.2.1) h.1)
    (one_le_smul_dotProduct_smul (le_add_of_nonneg_right p.1.2.1) h.2)) p.2
  continuous_toFun := isQuotientMap_quot_mk.continuous_lift_prod_right
    (continuous_round.comp (by fun_prop))

theorem scale_round_one (s : I) : scale n (s, round 1) = round 1 :=
  round_eq_round (one_le_smul_dotProduct_smul (le_add_of_nonneg_right s.2.1) one_le_one_dotProduct)
    one_le_one_dotProduct

end GSpectrum.SignThom

namespace SequentialSpectrum

open GSpectrum.SignThom

variable (X : SequentialSpectrum.{0}) {Z : Type} [TopologicalSpace Z] {A : Set Z} {z₀ : Z} {n : ℕ}

/-- The map `X ∧ S^{n+1} → X ∧ (Z/A)` of a map `ℝ^{n+1} → Z` that takes the vectors of length at
least one to `A`. -/
def smashRound (φ : C(Fin (n + 1) → ℝ, Z)) (hφ : ∀ w, 1 ≤ w ⬝ᵥ w → φ w ∈ A) :
    X.smash (RoundSphere n) (round 1) ⟶ X.smashPair Z A z₀ :=
  have h (k : ℕ) (x : X.space k) (v w : Fin (n + 1) → ℝ) (h : 1 ≤ v ⬝ᵥ v ∧ 1 ≤ w ⬝ᵥ w) :
      (Quot.mk _ (x, φ v) : X.SmashSpace Z A k) = Quot.mk _ (x, φ w) :=
    Quot.sound ⟨Or.inr (hφ v h.1), Or.inr (hφ w h.2)⟩
  { app := fun k => ⟨Quot.lift (fun r : X.space k × RoundSphere n => Quot.lift _ (h k r.1) r.2) (by
        have key (r : X.space k × RoundSphere n)
            (hr : X.IsCollapsed (RoundSphere n) {(round 1 : RoundSphere n)} k r) :
            Quot.lift _ (h k r.1) r.2 = Quot.mk _ (X.base k, z₀) := by
          obtain ⟨x, v⟩ := r
          rcases hr with hr | hr
          · induction v using Quot.ind with
            | _ v => exact X.smashSpace_eq_base z₀ (Or.inl hr)
          · obtain rfl : v = (round 1 : RoundSphere n) := hr
            exact X.smashSpace_eq_base z₀ (Or.inr (hφ _ one_le_one_dotProduct))
        exact fun r r' h => (key r h.1).trans (key r' h.2).symm),
      continuous_quot_lift _ (continuous_of_comp_round (continuous_quot_mk.comp (by fun_prop)))⟩
    app_base := fun k => X.smashSpace_eq_base z₀ (Or.inl rfl)
    app_structMap := fun k t => Quot.ind fun ⟨x, v⟩ => by
      induction v using Quot.ind with
      | _ v => rfl }

/-- The map from `X ∧ S¹`, with `S¹` as the quotient of the interval, to `X ∧ S^{n+1}` for
`n = 0`. -/
def smashCircle : X.suspension ⟶ X.smash (RoundSphere 0) (round 1) :=
  X.smashMap ⟨fun t => round (vecCons (2 * (t : ℝ) - 1) 0), continuous_round.comp (by fun_prop)⟩
    fun _ h => round_eq_round (one_le_cons (Or.inl (one_le_sq_of_mem h))) one_le_one_dotProduct

theorem weakEquivalences_smashCircle : weakEquivalences X.smashCircle := by
  have : IsIso X.smashCircle := ⟨⟨X.smashRound ⟨fun w => clip (w 0), continuous_clip.comp
      (continuous_apply 0)⟩ fun w hw => clip_of_one_le_abs (by
        rw [← one_le_sq_iff_one_le_abs, sq]
        simpa [dotProduct] using hw),
    hom_ext fun k => Quot.ind fun r => congrArg (Quot.mk _) (Prod.ext rfl (clip_coord r.2)),
    hom_ext fun k => Quot.ind fun ⟨x, v⟩ => ?_⟩⟩
  · exact weakEquivalences_of_isIso _
  · induction v using Quot.ind with
    | _ w =>
      refine congrArg (Quot.mk _) (Prod.ext rfl ((round_vecCons_clip _ _).trans ?_))
      exact congrArg round (funext fun i => by rw [Subsingleton.elim i 0]; rfl)

/-- The multiplication of the vectors by two gives a weak equivalence. -/
theorem weakEquivalences_smashMap_scale (n : ℕ) : weakEquivalences
    (X.smashMap ⟨fun v => scale n (1, v), by fun_prop⟩ (by rintro _ rfl; exact scale_round_one 1) :
      X.smash (RoundSphere n) (round 1) ⟶ X.smash (RoundSphere n) (round 1)) :=
  X.weakEquivalences_smashMap _ (scale n) (by rintro s _ rfl; exact scale_round_one s)
    (Quot.ind fun v => congrArg round (by simp)) fun _ => rfl

/-- The structure map of the round spheres gives a weak equivalence
`X ∧ S^{n+1} → Ω (X ∧ S^{n+2})`. -/
theorem weakEquivalences_smashLoop_roundSpectrum (n : ℕ) : weakEquivalences
    (X.smashLoop (roundSpectrum.structMap n) (roundSpectrum.structMap_collar n)) := by
  let Y := X.smash (RoundSphere n) (round 1)
  let b : Y ⟶ (X.smash (RoundSphere (n + 1)) (round 1)).loop :=
    X.smashLoop (roundSpectrum.structMap n) (roundSpectrum.structMap_collar n)
  let q := suspensionMap b ≫ loopCounit _
  let φ : C(Fin (n + 2) → ℝ, RoundSphere n × I) :=
    ⟨fun w => (round ((2 : ℝ) • vecTail w), clip (2 * w 0)),
      (continuous_round.comp (by unfold vecTail; fun_prop)).prodMk
        (continuous_clip.comp (by fun_prop))⟩
  let j : X.smash (RoundSphere (n + 1)) (round 1) ⟶ Y.suspension :=
    X.smashRound φ (fun w hw => by
      rw [← cons_head_tail w, cons_dotProduct_cons] at hw
      rcases le_total 1 |2 * w 0| with h | h
      · exact Or.inr (clip_of_one_le_abs h)
      · refine Or.inl (round_eq_round ?_ one_le_one_dotProduct)
        rw [← sq_le_one_iff_abs_le_one] at h
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
        change 1 ≤ w 0 * w 0 + _ at hw
        linarith) ≫ X.smashAssoc
  have h1 : weakEquivalences (j ≫ q) := by
    refine (?_ : X.smashMap _ _ = j ≫ q) ▸ X.weakEquivalences_smashMap_scale (n + 1)
    refine hom_ext fun k => Quot.ind fun ⟨x, v⟩ => ?_
    induction v using Quot.ind with
    | _ w =>
      refine congrArg (Quot.mk _) (Prod.ext rfl (Eq.trans ?_
        (round_vecCons_clip (2 * w 0) ((2 : ℝ) • vecTail w)).symm))
      refine congrArg round (funext (Fin.cases ?_ fun i => ?_)) <;> norm_num [vecTail]
  have h2 : weakEquivalences (q ≫ j) := by
    let K : C(I × I, I) := ⟨fun p => clip ((1 + (p.1 : ℝ)) * (2 * (p.2 : ℝ) - 1)),
      continuous_clip.comp (by fun_prop)⟩
    have hK (s t : I) (ht : t ∈ ({0, 1} : Set I)) : K (s, t) ∈ ({0, 1} : Set I) := by
      rw [show K (s, t) = t from clip_mul_mem ht (le_add_of_nonneg_right s.2.1)]
      exact ht
    let κ : C(I, I) := ⟨fun t => K (1, t), by fun_prop⟩
    let c : Y.suspension ⟶ Y.suspension := Y.smashMap κ (hK 1)
    have hc : weakEquivalences c := Y.weakEquivalences_smashMap (g := κ) (hK 1) K hK
      (fun t => by simp [K, clip_coord]) fun _ => rfl
    refine (?_ : suspensionMap (X.smashMap _ _) ≫ c = q ≫ j) ▸ weakEquivalences.comp_mem _ _
      (weakEquivalences_suspensionMap _ (X.weakEquivalences_smashMap_scale n)) hc
    refine hom_ext fun k => Quot.ind fun ⟨y, t⟩ => ?_
    induction y using Quot.ind with
    | _ r =>
      obtain ⟨x, v⟩ := r
      induction v using Quot.ind with
      | _ w =>
        refine congrArg (Quot.mk _) (Prod.ext (congrArg (Quot.mk _) (Prod.ext rfl ?_)) ?_)
        · exact congrArg (fun a : ℝ => round (a • w)) one_add_one_eq_two
        · exact congrArg (fun a : ℝ => clip (a * (2 * (t : ℝ) - 1))) one_add_one_eq_two
  have hq : weakEquivalences q := fun k => by
    have e1 : ⇑((q ≫ j).homotopyGroupMap k) = j.homotopyGroupMap k ∘ q.homotopyGroupMap k :=
      funext (Hom.homotopyGroupMap_comp q j k)
    have e2 : ⇑((j ≫ q).homotopyGroupMap k) = q.homotopyGroupMap k ∘ j.homotopyGroupMap k :=
      funext (Hom.homotopyGroupMap_comp j q k)
    exact ⟨(e1 ▸ (h2 k).1).of_comp, (e2 ▸ (h1 k).2).of_comp⟩
  have hb : b = loopUnit _ ≫ loopMap q := hom_ext fun _ _ => Path.ext (funext fun _ => rfl)
  change weakEquivalences b
  rw [hb]
  exact weakEquivalences.comp_mem _ _ (weakEquivalences_loopUnit _)
    ((weakEquivalences_loopMap_iff q).2 hq)

end SequentialSpectrum
