import Canon.Lemmas.OrderedGroup.Cone
import Mathlib.Analysis.Real.Cardinality

/-!
# Constructions of positive cones

A positive cone of a group `G` is a subset `P` that is closed under products, does not contain
`1`, and contains `g` or `g⁻¹` for every `g ≠ 1`; it is the set of the elements above `1` for a
strict total order on `G` invariant under multiplication on the left. The three conditions are
written out as hypotheses, for a bare subset.

## Main definitions and results

* `LeftInvariantOrder.lexCone P r l`: the cone that compares first by a homomorphism `r` to the
  integers, then by a real-valued function `l` that is additive on the kernel of `r`, then by `P`.
* `LeftInvariantOrder.replaceCone P S Q`: the cone `P` with its part in the subgroup `S`
  replaced by a cone `Q` of `S`; it is a cone when `S` absorbs the elements of `P` outside it.
* `LeftInvariantOrder.not_countable_of_injective_cones`: a group with an injective family of
  positive cones indexed by the real numbers has uncountably many left-invariant strict total
  orders.
-/

namespace LeftInvariantOrder

variable {G : Type*} [Group G]

/-- A subset that is closed under products, does not contain `1` and contains `g` or `g⁻¹` for
every `g ≠ 1` satisfies the trichotomy of `LeftInvariantOrder.exists_of_cone`. -/
theorem cone_trichotomy_of {P : Set G} (hmul : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) (hone : (1 : G) ∉ P)
    (htot : ∀ g : G, g ≠ 1 → g ∈ P ∨ g⁻¹ ∈ P) (g : G) :
    (g = 1 ∧ g ∉ P ∧ g⁻¹ ∉ P) ∨ (g ≠ 1 ∧ g ∈ P ∧ g⁻¹ ∉ P) ∨ (g ≠ 1 ∧ g ∉ P ∧ g⁻¹ ∈ P) := by
  by_cases hg : g = 1
  · subst hg
    exact Or.inl ⟨rfl, hone, by rwa [inv_one]⟩
  · have hboth : ¬(g ∈ P ∧ g⁻¹ ∈ P) := fun h => hone (by simpa using hmul g h.1 g⁻¹ h.2)
    rcases htot g hg with h | h
    · exact Or.inr (Or.inl ⟨hg, h, fun h' => hboth ⟨h, h'⟩⟩)
    · exact Or.inr (Or.inr ⟨hg, fun h' => hboth ⟨h', h⟩, h⟩)

/-- The lexicographic cone of a homomorphism `r` to the integers, a real-valued function `l`
and a subset `P`: an element belongs to it when `r` is positive on it, or `r` is trivial and
`l` is positive on it, or `r` is trivial, `l` vanishes on it and it belongs to `P`. -/
def lexCone (P : Set G) (r : G →* Multiplicative ℤ) (l : G → ℝ) : Set G :=
  {g | 0 < Multiplicative.toAdd (r g) ∨ (r g = 1 ∧ 0 < l g) ∨ (r g = 1 ∧ l g = 0 ∧ g ∈ P)}

section lexCone

variable {P : Set G} {r : G →* Multiplicative ℤ} {l : G → ℝ}

/-- A function that is additive on the kernel of `r` vanishes at `1`. -/
private theorem l_one (hl : ∀ g h : G, r g = 1 → r h = 1 → l (g * h) = l g + l h) : l 1 = 0 := by
  have h := hl 1 1 (map_one r) (map_one r)
  rw [mul_one] at h
  linarith

/-- The lexicographic cone is closed under products, when `P` is and `l` is additive on the
kernel of `r`. -/
theorem lexCone_mul (hmul : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P)
    (hl : ∀ g h : G, r g = 1 → r h = 1 → l (g * h) = l g + l h) :
    ∀ a ∈ lexCone P r l, ∀ b ∈ lexCone P r l, a * b ∈ lexCone P r l := by
  intro a ha b hb
  have key : ∀ g ∈ lexCone P r l, 0 ≤ Multiplicative.toAdd (r g) := by
    rintro g (h | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h.le
    · simp [h]
    · simp [h]
  have hab : Multiplicative.toAdd (r (a * b)) =
      Multiplicative.toAdd (r a) + Multiplicative.toAdd (r b) := by
    rw [map_mul, toAdd_mul]
  rcases ha with ha1 | ha2
  · exact Or.inl (by have := key b hb; omega)
  · rcases hb with hb1 | hb2
    · exact Or.inl (by have := key a (Or.inr ha2); omega)
    · have hra : r a = 1 := ha2.elim (fun h => h.1) fun h => h.1
      have hrb : r b = 1 := hb2.elim (fun h => h.1) fun h => h.1
      have hrab : r (a * b) = 1 := by rw [map_mul, hra, hrb, mul_one]
      have hlab := hl a b hra hrb
      rcases ha2 with ⟨-, ha⟩ | ⟨-, ha, haP⟩ <;> rcases hb2 with ⟨-, hb⟩ | ⟨-, hb, hbP⟩
      · exact Or.inr (Or.inl ⟨hrab, by linarith⟩)
      · exact Or.inr (Or.inl ⟨hrab, by linarith⟩)
      · exact Or.inr (Or.inl ⟨hrab, by linarith⟩)
      · exact Or.inr (Or.inr ⟨hrab, by linarith, hmul a haP b hbP⟩)

/-- The lexicographic cone does not contain `1`, when `P` does not and `l` is additive on the
kernel of `r`. -/
theorem one_notMem_lexCone (hone : (1 : G) ∉ P)
    (hl : ∀ g h : G, r g = 1 → r h = 1 → l (g * h) = l g + l h) : (1 : G) ∉ lexCone P r l := by
  have h0 := l_one hl
  rintro (h | ⟨-, h⟩ | ⟨-, -, h⟩)
  · simp at h
  · linarith
  · exact hone h

/-- The lexicographic cone contains `g` or `g⁻¹` for every `g ≠ 1`, when `P` does and `l` is
additive on the kernel of `r`. -/
theorem lexCone_total (htot : ∀ g : G, g ≠ 1 → g ∈ P ∨ g⁻¹ ∈ P)
    (hl : ∀ g h : G, r g = 1 → r h = 1 → l (g * h) = l g + l h) :
    ∀ g : G, g ≠ 1 → g ∈ lexCone P r l ∨ g⁻¹ ∈ lexCone P r l := by
  intro g hg
  have h0 := l_one hl
  rcases lt_trichotomy (Multiplicative.toAdd (r g)) 0 with h | h | h
  · refine Or.inr (Or.inl ?_)
    rw [map_inv, toAdd_inv]
    omega
  · have hr : r g = 1 := by
      apply Multiplicative.toAdd.injective
      simpa using h
    have hr' : r g⁻¹ = 1 := by rw [map_inv, hr, inv_one]
    have hinv : l g + l g⁻¹ = 0 := by
      rw [← hl g g⁻¹ hr hr', mul_inv_cancel, h0]
    rcases lt_trichotomy (l g) 0 with h1 | h1 | h1
    · exact Or.inr (Or.inr (Or.inl ⟨hr', by linarith⟩))
    · rcases htot g hg with h2 | h2
      · exact Or.inl (Or.inr (Or.inr ⟨hr, h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hr', by linarith, h2⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨hr, h1⟩))
  · exact Or.inl (Or.inl h)

end lexCone

/-- The subset obtained from `P` by replacing its part in the subgroup `S` by `Q`: the elements
of `P` outside `S`, together with the elements of `Q`. -/
def replaceCone (P : Set G) (S : Subgroup G) (Q : Set G) : Set G :=
  {g | (g ∈ P ∧ g ∉ S) ∨ g ∈ Q}

section replaceCone

variable {P Q : Set G} {S : Subgroup G}

/-- `replaceCone P S Q` is closed under products, when `P` and `Q` are, `P` does not contain
`1`, `Q` lies in `S`, and the products of an element of `P` outside `S` with the elements of `S`
stay in `P`. -/
theorem replaceCone_mul (hmul : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) (hone : (1 : G) ∉ P)
    (hS : ∀ g ∈ P, g ∉ S → ∀ s ∈ S, s * g ∈ P ∧ g * s ∈ P) (hQS : Q ⊆ ↑S)
    (hQmul : ∀ a ∈ Q, ∀ b ∈ Q, a * b ∈ Q) :
    ∀ a ∈ replaceCone P S Q, ∀ b ∈ replaceCone P S Q, a * b ∈ replaceCone P S Q := by
  rintro a (⟨haP, haS⟩ | haQ) b (⟨hbP, hbS⟩ | hbQ)
  · refine Or.inl ⟨hmul a haP b hbP, fun hab => hone ?_⟩
    have h1 : (a * b)⁻¹ * a ∈ P := (hS a haP haS _ (S.inv_mem hab)).1
    have h2 := hmul _ h1 b hbP
    rwa [mul_assoc, inv_mul_cancel] at h2
  · refine Or.inl ⟨(hS a haP haS b (hQS hbQ)).2, fun hab => haS ?_⟩
    have h := S.mul_mem hab (S.inv_mem (hQS hbQ))
    rwa [mul_inv_cancel_right] at h
  · refine Or.inl ⟨(hS b hbP hbS a (hQS haQ)).1, fun hab => hbS ?_⟩
    have h := S.mul_mem (S.inv_mem (hQS haQ)) hab
    rwa [inv_mul_cancel_left] at h
  · exact Or.inr (hQmul a haQ b hbQ)

/-- `replaceCone P S Q` does not contain `1`, when `Q` does not. -/
theorem one_notMem_replaceCone (hQone : (1 : G) ∉ Q) : (1 : G) ∉ replaceCone P S Q := by
  rintro (⟨-, h⟩ | h)
  · exact h S.one_mem
  · exact hQone h

/-- `replaceCone P S Q` contains `g` or `g⁻¹` for every `g ≠ 1`, when `P` does and `Q` does for
the elements of `S`. -/
theorem replaceCone_total (htot : ∀ g : G, g ≠ 1 → g ∈ P ∨ g⁻¹ ∈ P)
    (hQtot : ∀ s ∈ S, s ≠ 1 → s ∈ Q ∨ s⁻¹ ∈ Q) :
    ∀ g : G, g ≠ 1 → g ∈ replaceCone P S Q ∨ g⁻¹ ∈ replaceCone P S Q := by
  intro g hg
  by_cases hgS : g ∈ S
  · exact (hQtot g hgS hg).imp Or.inr Or.inr
  · have hgS' : g⁻¹ ∉ S := fun h => hgS (by simpa using S.inv_mem h)
    exact (htot g hg).imp (fun h => Or.inl ⟨h, hgS⟩) fun h => Or.inl ⟨h, hgS'⟩

/-- The part of `replaceCone P S Q` in `S` is `Q`, when `Q` lies in `S`. -/
theorem replaceCone_inter (hQS : Q ⊆ ↑S) : replaceCone P S Q ∩ ↑S = Q := by
  ext g
  constructor
  · rintro ⟨⟨-, h⟩ | h, hgS⟩
    · exact absurd hgS h
    · exact h
  · exact fun h => ⟨Or.inr h, hQS h⟩

end replaceCone

/-- A group with an injective family of positive cones indexed by the real numbers has
uncountably many strict total orders invariant under multiplication on the left. -/
theorem not_countable_of_injective_cones (F : ℝ → Set G) (hF : Function.Injective F)
    (hmul : ∀ t, ∀ a ∈ F t, ∀ b ∈ F t, a * b ∈ F t) (hone : ∀ t, (1 : G) ∉ F t)
    (htot : ∀ t, ∀ g : G, g ≠ 1 → g ∈ F t ∨ g⁻¹ ∈ F t) :
    ¬Set.Countable {lt : G → G → Prop |
      IsStrictTotalOrder G lt ∧ ∀ f g h : G, lt g h → lt (f * g) (f * h)} := by
  intro hc
  let φ : ℝ → G → G → Prop := fun t g h => g⁻¹ * h ∈ F t
  have hmem : Set.MapsTo φ Set.univ {lt : G → G → Prop |
      IsStrictTotalOrder G lt ∧ ∀ f g h : G, lt g h → lt (f * g) (f * h)} := by
    intro t _
    obtain ⟨lt, h1, h2, h3⟩ := exists_of_cone (F t) (hmul t)
      (cone_trichotomy_of (hmul t) (hone t) (htot t))
    have hlt : lt = φ t := by
      funext g h
      exact propext (h3 g h)
    rw [← hlt]
    exact ⟨h1, h2⟩
  have hinj : Set.InjOn φ Set.univ := by
    intro t _ t' _ h
    apply hF
    ext g
    have h' := congrFun (congrFun h 1) g
    simp only [φ, inv_one, one_mul] at h'
    rw [h']
  exact Cardinal.not_countable_real (hmem.countable_of_injOn hinj hc)

end LeftInvariantOrder
