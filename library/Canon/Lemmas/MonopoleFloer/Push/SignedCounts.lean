/-
Signed counts of monopole Floer theory which agree in the limit.
-/
import Canon.Lemmas.MonopoleFloer.GradedCounts
import Canon.Lemmas.MonopoleFloer.Push.Orientation

/-!
# Signed counts in the limit

The signed counts of a sequence of sets of trajectories are in the end the count of a finite set, if
each of its members is the limit of one sequence of members, which have its sign, and every sequence
of members has one of its members as a limit.

## Main results

* `MonopoleFloer.eventually_signedCount_eq`: counts which agree in the limit.
* `FurtherProofs.MonopoleKnot.SliceDatum.integralRigid_eq`,
  `FurtherProofs.MonopoleKnot.SliceDatum.integralCut_eq`,
  `FurtherProofs.MonopoleKnot.SliceDatum.integralRigidReducible_eq`,
  `FurtherProofs.MonopoleKnot.SliceDatum.integralCutReducible_eq`: the matrix entries are signed
  counts.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace MonopoleFloer

/-- A unit which changes the signs of all members changes the sign of the count. -/
theorem signedCount_mul {α : Type*} (S : Set α) (R : α → ℤ → Prop) {ε : ℤ} (hε : ε * ε = 1) :
    signedCount S (fun P s => R P (ε * s)) = ε * signedCount S R := by
  classical
  rw [signedCount, signedCount]
  split_ifs with h
  · rw [← smul_eq_mul, smul_finsum_mem h]
    refine finsum_mem_congr rfl fun P _ => ?_
    have h1 (s : ℤ) : ε * (ε * s) = s := by rw [← mul_assoc, hε, one_mul]
    by_cases h2 : ∃! s, R P s
    · have h3 : ∃! s, R P (ε * s) := by
        obtain ⟨s, hs, hs'⟩ := h2
        exact ⟨ε * s, by simpa only [h1] using hs, fun t ht => by rw [← hs' _ ht, h1]⟩
      rw [dif_pos h2, dif_pos h3, smul_eq_mul, ← h2.unique h3.choose_spec.1 h2.choose_spec.1, h1]
    · have h3 : ¬ ∃! s, R P (ε * s) := fun ⟨s, hs, hs'⟩ =>
        h2 ⟨ε * s, hs, fun t ht => by rw [← hs' (ε * t) (by simpa only [h1] using ht), h1]⟩
      rw [dif_neg h2, dif_neg h3, smul_zero]
  · rw [mul_zero]

/-- The count of one positive member. -/
theorem signedCount_singleton {α : Type*} (P : α) :
    signedCount {P} (fun _ (s : ℤ) => s = 1) = 1 := by
  have h : ∃! s : ℤ, s = 1 := ⟨1, rfl, fun _ => id⟩
  rw [signedCount, if_pos (finite_singleton P), finsum_mem_singleton, dif_pos h, h.choose_spec.1]

/-- **Counts which agree in the limit.**  The sets `A n` of paths tend to the set `A₀` in the sense
of `L`, and the classes are counted. -/
theorem eventually_signedCount_eq {Γ Q : Type*} {O : Γ → Q} {L : (ℕ → Γ) → Γ → Prop} {A₀ : Set Γ}
    {A : ℕ → Set Γ} {R₀ : Q → ℤ → Prop} {R : ℕ → Q → ℤ → Prop} (hfin : (O '' A₀).Finite)
    (hex : ∀ γ ∈ A₀, ∃ γ', L γ' γ ∧ ∀ᶠ n in atTop, γ' n ∈ A n)
    (hsign : ∀ γ ∈ A₀, ∀ γ', L γ' γ → (∀ᶠ n in atTop, γ' n ∈ A n) →
      ∀ᶠ n in atTop, ∀ s, R n (O (γ' n)) s ↔ R₀ (O γ) s)
    (hinj : ∀ γ ∈ A₀, ∀ δ ∈ A₀, ∀ γ' δ', (∀ᶠ n in atTop, γ' n ∈ A n) → L γ' γ → L δ' δ →
      (∃ᶠ n in atTop, O (γ' n) = O (δ' n)) → O γ = O δ)
    (hlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ γ : ℕ → Γ, (∀ i, γ i ∈ A (φ i)) → ∃ γ₀ ∈ A₀,
      ∀ δ ∈ A₀, O δ = O γ₀ → ∀ δ', L δ' δ → (∀ᶠ n in atTop, δ' n ∈ A n) →
        ∃ i, O (γ i) = O (δ' (φ i))) :
    ∀ᶠ n in atTop, signedCount (O '' A n) (R n) = signedCount (O '' A₀) R₀ := by
  classical
  have h1 (P : O '' A₀) : ∃ γ ∈ A₀, O γ = P ∧ ∃ γ', L γ' γ ∧ ∀ᶠ n in atTop, γ' n ∈ A n := by
    obtain ⟨-, γ, hγ, rfl⟩ := P
    exact ⟨γ, hγ, rfl, hex γ hγ⟩
  choose γ hγ hO γ' hL hA using h1
  have := hfin.to_subtype
  have h2 : ∀ᶠ n in atTop, O '' A n ⊆ range fun P => O (γ' P n) := by
    by_contra h
    obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop (not_eventually.1 h)
    simp only [not_subset, exists_mem_image] at h
    choose δ hδ hδ' using h
    obtain ⟨γ₀, hγ₀, h⟩ := hlim φ hφ δ hδ
    let P : O '' A₀ := ⟨O γ₀, mem_image_of_mem _ hγ₀⟩
    obtain ⟨i, hi⟩ := h (γ P) (hγ P) (hO P) (γ' P) (hL P) (hA P)
    exact hδ' i ⟨P, hi.symm⟩
  have h3 : ∀ᶠ n in atTop, Function.Injective fun P => O (γ' P n) := by
    have h3 : ∀ᶠ n in atTop, ∀ P P', O (γ' P n) = O (γ' P' n) → P = P' := by
      refine eventually_all.2 fun P => eventually_all.2 fun P' => ?_
      by_cases h : P = P'
      · exact Eventually.of_forall fun _ _ => h
      · refine (not_frequently.1 fun h' => h (Subtype.ext ?_)).mono fun n hn h' => absurd h' hn
        rw [← hO, ← hO]
        exact hinj _ (hγ P) _ (hγ P') _ _ (hA P) (hL P) (hL P') h'
    exact h3.mono fun n hn P P' => hn P P'
  filter_upwards [h2, h3, eventually_all.2 hA,
    eventually_all.2 fun P => hsign _ (hγ P) _ (hL P) (hA P)] with n h2 h3 h4 h5
  have h6 : O '' A n = range fun P => O (γ' P n) :=
    h2.antisymm (range_subset_iff.2 fun P => mem_image_of_mem _ (h4 P))
  rw [signedCount, signedCount, if_pos hfin, h6, if_pos (finite_range _), finsum_mem_range h3,
    ← finsum_set_coe_eq_finsum_mem]
  refine finsum_congr fun P => ?_
  have h7 : R n (O (γ' P n)) = R₀ P := funext fun s => propext (hO P ▸ h5 P s)
  exact congrArg (fun r : ℤ → Prop => if h : ∃! s, r s then h.choose else 0) h7

/-- The parity of a border is a sign. -/
theorem borderParity_mul_self {U T : Type*} (b : SingularInstanton.Border U T) :
    borderParity b * borderParity b = 1 := by
  rw [borderParity, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} (d : D.OrientationData) {a b : D.BlownUpClass} {p : D.Slice}
  (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ})

/-- The entries of the differential from classes that are not stable are signed counts. -/
theorem integralRigid_eq (ha : a ∉ stableClasses _ _ _) :
    integralRigid d a b =
      signedCount (rigidTrajectories _ _ _ a b) (D.IsRigidSign d a b) := by
  rw [integralRigid, if_neg fun h => ha h.1]
  refine congrArg _ (funext fun P => funext fun s => ?_)
  rw [IsRigidSign, if_neg fun h => ha h.1]

/-- The entries of the action from classes that are not stable are signed counts. -/
theorem integralCut_eq (ha : a ∉ stableClasses _ _ _) :
    integralCut d σ a b =
      signedCount (cutTrajectories _ _ _ σ a b) fun P s => D.IsCutSign d a b P s σ := by
  rw [integralCut, if_neg fun h => ha h.1]
  refine congrArg _ (funext fun P => funext fun s => ?_)
  rw [IsCutSign, if_neg fun h => ha h.1]

/-- The entries of the differential from stable classes are signed counts. -/
theorem integralRigidReducible_eq (ha : a ∈ stableClasses _ _ _) :
    integralRigidReducible d a b =
      signedCount (rigidReducibleTrajectories _ _ _ a b) (D.IsRigidSign d a b) := by
  have h1 : a ∉ unstableClasses _ _ _ := disjoint_left.1 (disjoint_classes D).2.2 ha
  rw [integralRigidReducible]
  by_cases hb : b ∈ unstableClasses _ _ _
  · rw [if_pos ⟨ha, hb⟩, ← signedCount_mul _ _ (borderParity_mul_self _)]
    refine congrArg _ (funext fun P => funext fun s => ?_)
    rw [IsRigidSign, if_pos ⟨ha, hb⟩]
  · rw [if_neg fun h => hb h.2, if_neg fun h => h1 h.1, if_neg h1]
    refine congrArg _ (funext fun P => funext fun s => ?_)
    rw [IsRigidSign, if_neg fun h => hb h.2]

/-- The entries of the action from stable classes are signed counts. -/
theorem integralCutReducible_eq (ha : a ∈ stableClasses _ _ _) :
    integralCutReducible d σ a b =
      signedCount (cutReducibleTrajectories _ _ _ σ a b) fun P s => D.IsCutSign d a b P s σ := by
  have h1 : a ∉ unstableClasses _ _ _ := disjoint_left.1 (disjoint_classes D).2.2 ha
  rw [integralCutReducible]
  by_cases hb : b ∈ unstableClasses _ _ _
  · rw [if_pos ⟨ha, hb⟩, ← signedCount_mul _ _ ((neg_mul_neg _ _).trans (borderParity_mul_self _))]
    refine congrArg _ (funext fun P => funext fun s => ?_)
    rw [IsCutSign, if_pos ⟨ha, hb⟩]
  · rw [if_neg fun h => hb h.2, if_neg fun h => h1 h.1]
    refine congrArg _ (funext fun P => funext fun s => ?_)
    rw [IsCutSign, if_neg fun h => hb h.2]

end FurtherProofs.MonopoleKnot.SliceDatum
