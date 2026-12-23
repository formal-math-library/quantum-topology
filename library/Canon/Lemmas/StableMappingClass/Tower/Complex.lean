/-
The complexes of the tower and the stability theorem that they give.
-/
import Canon.Lemmas.StableMappingClass.Stability.General
import Canon.Lemmas.StableMappingClass.Tower.Groups

/-!
# The complexes of the tower

The faces with `k` entries at a stage are the translates of the last `k` loops of the chain below
it, so transitivity is built in, and the stabiliser of such a tuple is the image of the stage `k`
lower.  If every step of the chain can be made by an element with small support (`HasChainSteps`)
these form a `GroupStability.StabilityTower`, so exactness of their chains in a range gives
stability.

## Main definitions

* `StableMappingClass.Tower.stageFaces`, `StableMappingClass.Tower.stabilityTower`.

## Main results

* `StableMappingClass.Tower.bijective_trivialMap_stageIncl`.
-/

open Surface Surface.Johnson
open StableMappingClass.Boundaries (protectedStabilizer mem_protectedStabilizer)
open StableMappingClass.GroupStability

noncomputable section

namespace StableMappingClass.Tower

variable {g p : ℕ}

/-- The chain indexed by the natural numbers, `1` beyond its end. -/
def chainAt (g i : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  if h : i < 2 * g then chainLoop g ⟨i, h⟩ else 1

/-- Inside the chain. -/
theorem chainAt_of_lt {i : ℕ} (h : i < 2 * g) : chainAt g i = chainLoop g ⟨i, h⟩ := dif_pos h

/-- Steps of the chain with small support: for each `t` an element of the stabiliser of the word
moves `c (t + 1)` to `c t`, fixes the other loops of the chain, fixes the handles well below and
commutes with every element of the stabiliser that fixes the chain from `t` on. -/
def HasChainSteps (g : ℕ) : Prop :=
  ∀ t, t + 1 < 2 * g → ∃ β ∈ wordStabilizer g,
    β (chainAt g (t + 1)) = chainAt g t ∧
    (∀ i, i < 2 * g → i ≠ t → i ≠ t + 1 → β (chainAt g i) = chainAt g i) ∧
    (∀ j : Fin g, 2 * j.1 + 1 < t → β (genA j) = genA j) ∧
    ∀ θ ∈ wordStabilizer g, (∀ i, t ≤ i → i < 2 * g → θ (chainAt g i) = chainAt g i) →
      Commute β θ

/-- Composed steps move `c (s + 1), …, c (s + i)` down by one and fix the loops after them. -/
theorem exists_shift (H : HasChainSteps g) {s : ℕ} : ∀ i, s + i < 2 * g →
    ∃ β ∈ wordStabilizer g, (∀ l, l < i → β (chainAt g (s + 1 + l)) = chainAt g (s + l)) ∧
      (∀ l, l < 2 * g → s + i < l → β (chainAt g l) = chainAt g l) ∧
      (∀ j : Fin g, 2 * j.1 + 1 < s → β (genA j) = genA j) ∧
      ∀ θ ∈ wordStabilizer g, (∀ l, s ≤ l → l < 2 * g → θ (chainAt g l) = chainAt g l) →
        Commute β θ := by
  intro i
  induction i with
  | zero =>
    exact fun _ => ⟨1, one_mem _, fun l hl => absurd hl (Nat.not_lt_zero _),
      fun _ _ _ => rfl, fun _ _ => rfl, fun θ _ _ => Commute.one_left θ⟩
  | succ i ih =>
    intro hi
    obtain ⟨β, hβ, hmove, hfix, hlow, hcomm⟩ := ih (by omega)
    obtain ⟨γ, hγ, gmove, gfix, glow, gcomm⟩ := H (s + i) (by omega)
    refine ⟨γ * β, mul_mem hγ hβ, fun l hl => ?_, fun l hl hls => ?_, fun j hj => ?_,
      fun θ hθ hθc => Commute.mul_left (gcomm θ hθ fun l hl => hθc l (by omega)) (hcomm θ hθ hθc)⟩
    · rw [MulAut.mul_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
      · rw [hmove l h, gfix (s + l) (by omega) (by omega) (by omega)]
      · subst h
        rw [hfix (s + 1 + l) (by omega) (by omega), show s + 1 + l = s + l + 1 by omega, gmove]
    · rw [MulAut.mul_apply, hfix l hl (by omega), gfix l hl (by omega) (by omega)]
    · rw [MulAut.mul_apply, hlow j hj, glow j (by omega)]

/-- The standard tuple with `k` entries below `m`. -/
def standardList (g m k : ℕ) : List (FreeGroup (Fin g ⊕ Fin g)) :=
  List.ofFn fun l : Fin k => chainAt g (m - k + l)

/-- The faces of stage `N` with `k` entries: translates of the standard tuple. -/
def stageFaces (p N k : ℕ) :
    Set (List (FreeGroup (Fin (stageGenus p N) ⊕ Fin (stageGenus p N)))) :=
  {l | k ≤ N ∧ ∃ θ : stageGroup p N,
    (standardList (stageGenus p N) (2 * p + N) k).map (θ • ·) = l}

/-- The standard tuple is a face. -/
theorem standardList_mem {N k : ℕ} (hk : k ≤ N) :
    standardList (stageGenus p N) (2 * p + N) k ∈ stageFaces p N k :=
  ⟨hk, 1, by simp⟩

/-- Each face of the next standard tuple is the standard tuple moved by an element commuting
with everything that fixes the larger one. -/
theorem exists_face (H : ∀ g, HasChainSteps g) {N k : ℕ} (hk : k + 1 ≤ N) (i : Fin (k + 1)) :
    ∃ η : stageGroup p N,
      (∀ θ : stageGroup p N, (∀ l, 2 * p + (N - (k + 1)) ≤ l → l < 2 * stageGenus p N →
        θ.1 (chainAt _ l) = chainAt _ l) → Commute η θ) ∧
      (standardList (stageGenus p N) (2 * p + N) k).map (η • ·) =
        (standardList (stageGenus p N) (2 * p + N) (k + 1)).eraseIdx i := by
  have hm : 2 * p + N ≤ 2 * stageGenus p N := by simp only [stageGenus]; omega
  obtain ⟨β, hβ, hmove, hfix, hlow, hcomm⟩ :=
    exists_shift (H (stageGenus p N)) (s := 2 * p + (N - (k + 1))) i (by omega)
  have hmem : β ∈ suffixStabilizer (stageGenus p N) p (2 * p + N) := by
    refine mem_suffixStabilizer.2 ⟨mem_protectedStabilizer.2 ⟨hβ, fun j hj => ?_⟩, fun l hl => ?_⟩
    · exact hlow j (by omega)
    · have e := hfix l.1 l.2 (by omega)
      rwa [chainAt_of_lt l.2] at e
  refine ⟨⟨β, hmem⟩, fun θ hθ => Subtype.ext
    (hcomm θ.1 (mem_protectedStabilizer.1 (mem_suffixStabilizer.1 θ.2).1).1 hθ),
    List.ext_getElem ?_ fun l h₁ h₂ => ?_⟩
  · have := i.isLt
    simp [standardList, List.length_eraseIdx, this]
  simp only [standardList, List.getElem_map, List.getElem_ofFn, List.getElem_eraseIdx]
  have hl : l < k := by simpa [standardList] using h₁
  change β (chainAt _ _) = _
  split_ifs with h
  · rw [show 2 * p + N - k + l = 2 * p + (N - (k + 1)) + 1 + l by omega, hmove l h]
    congr 1
    omega
  · rw [hfix _ (by omega) (by omega)]
    congr 1
    omega

/-- The complex of stage `N`. -/
def stageComplex (H : ∀ g, HasChainSteps g) (p N : ℕ) :
    ListComplex (stageGroup p N) (FreeGroup (Fin (stageGenus p N) ⊕ Fin (stageGenus p N))) where
  faces := stageFaces p N
  length_eq := by
    rintro k l ⟨-, θ, rfl⟩
    simp [standardList]
  eraseIdx_mem := by
    rintro k l i ⟨hk, θ, rfl⟩
    obtain ⟨η, -, hη⟩ := exists_face H hk i
    refine ⟨by omega, θ * η, ?_⟩
    rw [List.eraseIdx_map, ← hη, List.map_map]
    simp only [Function.comp_def, mul_smul]
  map_smul_mem := by
    rintro φ k l ⟨hk, θ, rfl⟩
    refine ⟨hk, φ * θ, ?_⟩
    rw [List.map_map]
    simp only [Function.comp_def, mul_smul]

/-- The image of a lower stage fixes the loops of the standard tuple. -/
theorem stageIncl_fixes {a N : ℕ} (h : a ≤ N) (α : stageGroup p a) {l : ℕ}
    (hl : 2 * p + a ≤ l) (hl' : l < 2 * stageGenus p N) :
    (stageIncl p h α).1 (chainAt _ l) = chainAt _ l := by
  rw [coe_stageIncl, chainAt_of_lt hl']
  exact (mem_suffixStabilizer.1 (ext_mem_stage h α.2)).2 ⟨l, hl'⟩ hl

/-- **The tower.** -/
def stabilityTower (H : ∀ g, HasChainSteps g) (p : ℕ) :
    StabilityTower (fun N => stageGroup p N)
      (fun N => FreeGroup (Fin (stageGenus p N) ⊕ Fin (stageGenus p N))) where
  incl := stageIncl p
  incl_trans := stageIncl_trans
  incl_injective := stageIncl_injective
  complex := stageComplex H p
  base N k hk := ⟨standardList (stageGenus p N) (2 * p + N) k, standardList_mem hk⟩
  transitive N k hk := by
    rintro ⟨w, -, θ, rfl⟩
    exact ⟨θ, rfl⟩
  smul_base N k hk α := Subtype.ext <| by
    change (standardList (stageGenus p N) (2 * p + N) k).map
        (stageIncl p (Nat.sub_le N k) α • ·) = standardList (stageGenus p N) (2 * p + N) k
    rw [standardList, List.map_ofFn]
    refine congrArg List.ofFn (funext fun l => ?_)
    refine stageIncl_fixes (Nat.sub_le N k) α (by omega) ?_
    simp only [stageGenus]
    omega
  mem_range N k hk θ hθ := by
    refine exists_stageIncl_eq (Nat.sub_le N k) fun i hi => ?_
    rcases Nat.lt_or_ge i.1 (2 * p + N) with h | h
    · have e := congrArg (fun w => (Subtype.val w)[i.1 - (2 * p + (N - k))]?) hθ
      change ((standardList _ (2 * p + N) k).map (θ • ·))[i.1 - (2 * p + (N - k))]? =
        (standardList _ (2 * p + N) k)[i.1 - (2 * p + (N - k))]? at e
      have hlt : i.1 - (2 * p + (N - k)) < k := by omega
      simp only [standardList, List.getElem?_map, List.getElem?_ofFn, hlt, dif_pos,
        Option.map_some, Option.some.injEq,
        show 2 * p + N - k + (i.1 - (2 * p + (N - k))) = i.1 by omega,
        chainAt_of_lt i.2] at e
      exact e
    · exact (mem_suffixStabilizer.1 θ.2).2 i h
  face_eq N k hk i := by
    obtain ⟨η, hc, hη⟩ := exists_face H hk i
    exact ⟨η, fun α => hc _ fun l hl hl' => stageIncl_fixes _ α (by omega) hl', Subtype.ext hη⟩

/-- **Stability of the tower** from exactness of its chains in a range. -/
theorem bijective_trivialMap_stageIncl (H : ∀ g, HasChainSteps g) (p : ℕ) (f : ℕ → ℕ)
    (hf0 : ∀ q, q + 2 ≤ f q) (hf : ∀ j q, j < q → f j + (q + 2 - j) ≤ f q)
    (hexact : ∀ q N, f q ≤ N → ∀ k, k ≤ q →
      ∀ z ∈ Finsupp.supported ℤ ℤ (stageFaces p N (k + 1)), Acyclic.bd z = 0 →
        ∃ y ∈ Finsupp.supported ℤ ℤ (stageFaces p N (k + 2)), Acyclic.bd y = z) :
    ∀ q n, f q ≤ n → Function.Bijective (trivialMap (stageIncl p n.le_succ) q) :=
  (stabilityTower H p).bijective_trivialMap_incl f hf0 hf hexact

end StableMappingClass.Tower
