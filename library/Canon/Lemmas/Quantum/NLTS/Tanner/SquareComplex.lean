import Canon.Lemmas.Quantum.NLTS.Tanner.ProductExpansion
import Canon.Lemmas.Quantum.NLTS.Tanner.BadSquares

/-!
# Small-set expansion on the quadripartite square complex

A square `(g, a, b)` of the complex of two labelled families `α : A → G`, `β : B → G` has corners
`g`, `α a * g`, `g * β b`, `α a * g * β b` in four copies of `G`. If the local pair of codes is
product expanding and both families mix small sets, then a word of small weight that no single
vertex of the two odd kinds can shorten has weight at most a constant times the number of violated
vertices of the two even kinds. This is the small-set expansion behind the linear distance and the
clustering of approximate code words of quantum Tanner codes.

## Main results

* `QuantumTanner.hammingNorm_le_card_violated`: the small-set expansion.
-/

open Finset

namespace QuantumTanner

variable {F G A B : Type*} [Field F] [DecidableEq F]

/-- The view of a word from the first corner `g` of its squares. -/
def view₀₀ (y : G × A × B → F) (g : G) : A × B → F := fun p => y (g, p)

/-- The number of squares with a property is the sum over the vertices of the number seen from
each, for any of the four kinds of corner. -/
theorem sum_card_view [Fintype G] [Fintype A] [Fintype B] (σ : A × B → Equiv.Perm G)
    (Φ : G × A × B → Prop) [DecidablePred Φ] :
    ∑ u, #({p | Φ (σ p u, p)} : Finset (A × B)) = #({q | Φ q} : Finset (G × A × B)) := by
  simp only [card_filter]
  rw [sum_comm, Fintype.sum_prod_type_right (f := fun q : G × A × B => if Φ q then 1 else 0)]
  exact sum_congr rfl fun p _ => Equiv.sum_comp (σ p) fun u => if Φ (u, p) then 1 else 0

variable [Group G] (α : A → G) (β : B → G)

/-- The view of a word from the corner `α a * g` of its squares. -/
def view₁₀ (y : G × A × B → F) (u : G) : A × B → F := fun p => y ((α p.1)⁻¹ * u, p)

/-- The view of a word from the corner `g * β b` of its squares. -/
def view₀₁ (y : G × A × B → F) (v : G) : A × B → F := fun p => y (v * (β p.2)⁻¹, p)

/-- The view of a word from the corner `α a * g * β b` of its squares. -/
def view₁₁ (y : G × A × B → F) (w : G) : A × B → F :=
  fun p => y ((α p.1)⁻¹ * w * (β p.2)⁻¹, p)

omit [Group G] [DecidableEq F] in
/-- The four lines of a square: if the two decompositions agree and no two opposite sides are
present, then exactly two adjacent sides are present, with equal values, or none. -/
theorem crossing_cases [CharP F 2] (c₀ r₀ c₁ r₁ : F) (h : c₀ + r₀ = c₁ + r₁)
    (hr : r₀ = 0 ∨ r₁ = 0) (hc : c₀ = 0 ∨ c₁ = 0) :
    (c₀ = 0 ∧ r₀ = 0 ∧ c₁ = 0 ∧ r₁ = 0) ∨ (c₀ = r₀ ∧ r₀ ≠ 0 ∧ c₁ = 0 ∧ r₁ = 0) ∨
      (c₀ = 0 ∧ r₀ = 0 ∧ c₁ ≠ 0 ∧ r₁ = c₁) ∨ (c₀ = 0 ∧ r₀ ≠ 0 ∧ c₁ = r₀ ∧ r₁ = 0) ∨
      (c₀ ≠ 0 ∧ r₀ = 0 ∧ c₁ = 0 ∧ r₁ = c₀) := by
  rcases hr with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp only [add_zero, zero_add] at h
  · have : r₁ = c₁ := (CharTwo.add_eq_zero.1 h.symm).symm
    by_cases h0 : c₁ = 0 <;> simp [h0, this]
  · by_cases h0 : c₀ = 0 <;> simp [h0, ← h]
  · by_cases h0 : r₀ = 0 <;> simp [h0, ← h]
  · have : c₀ = r₀ := CharTwo.add_eq_zero.1 h
    by_cases h0 : r₀ = 0 <;> simp [h0, this]

variable {α β}

variable [Fintype G] [DecidableEq G] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Group G] in
/-- The improvement step summed over a kind of vertex: if a word cannot be shortened at any vertex
by the product code, the squares outside `S` on which it follows the row arrays of a set `H` of
vertices number at most `(1 + |B| / k) |S|`. -/
theorem card_le_of_minimal_views [CharP F 2] {P : Submodule F (A → F)}
    {R : Submodule F (B → F)} {k : ℝ} (hPR : ProductExpanding P R k) (hk : 0 < k)
    (σ : A × B → Equiv.Perm G) (y : G × A × B → F) (c r : G → A × B → F)
    (hc : ∀ u, c u ∈ colSpace P) (hr : ∀ u, r u ∈ rowSpace R)
    (hmin : ∀ u, ∀ t ∈ colSpace P ⊓ rowSpace R,
      hammingNorm (fun p => y (σ p u, p)) ≤ hammingNorm ((fun p => y (σ p u, p)) + t))
    (H : Finset G) (S T : Finset (G × A × B))
    (hT : ∀ u p, (σ p u, p) ∈ T → u ∈ H ∧ (σ p u, p) ∉ S ∧ r u p ≠ 0)
    (hS : ∀ u ∈ H, ∀ p, (σ p u, p) ∉ S →
      c u p = r u p ∧ (r u p ≠ 0 → y (σ p u, p) = r u p)) :
    (T.card : ℝ) ≤ (1 + Fintype.card B / k) * S.card := by
  have hS' : ∑ u, #({p | (σ p u, p) ∈ S} : Finset (A × B)) = S.card := by
    rw [sum_card_view σ fun q => q ∈ S, filter_univ_mem]
  have hT' : ∑ u, #({p | (σ p u, p) ∈ T} : Finset (A × B)) = T.card := by
    rw [sum_card_view σ fun q => q ∈ T, filter_univ_mem]
  rw [← hT', ← hS', Nat.cast_sum, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun u _ => ?_
  by_cases hu : u ∈ H
  · have hmem : ∀ p : A × B, p ∉ ({p | (σ p u, p) ∈ S} : Finset (A × B)) → (σ p u, p) ∉ S :=
      fun p hp h => hp (mem_filter.2 ⟨mem_univ _, h⟩)
    refine le_trans (Nat.cast_le.2 (card_le_card fun p hp => ?_))
      (hPR.card_le_of_isMinimal hk (hc u) (hr u) (hmin u) {p | (σ p u, p) ∈ S}
        (fun p hp => (hS u hu p (hmem p hp)).1) fun p hp => (hS u hu p (hmem p hp)).2)
    obtain ⟨-, h1, h2⟩ := hT u p (mem_filter.1 hp).2
    exact mem_filter.2 ⟨mem_univ _, fun h => h1 (mem_filter.1 h).2, h2⟩
  · have : ({p | (σ p u, p) ∈ T} : Finset (A × B)) = ∅ :=
      filter_eq_empty_iff.2 fun p _ hp => hu (hT u p hp).1
    rw [this, card_empty, Nat.cast_zero]
    positivity

/-- Small-set expansion. Let the local pair be product expanding with constant `k`, let both
families mix sets of size `η`, and let `(3 + 2D/k)(e + 2h + 4De/h) ≤ k/4`, where `D` bounds the
degrees and `h` is a threshold of at least one. A word of weight at most `kη/2` whose views at the
odd vertices cannot be shortened by the product code, and whose views at the even vertices outside
two sets lie in the sum code, has weight at most `2(3 + 2D/k) D²` times the size of the sets. -/
theorem hammingNorm_le_card_violated [CharP F 2]
    {P : Submodule F (A → F)} {R : Submodule F (B → F)} {k η e h D : ℝ}
    (hPR : ProductExpanding P R k) (hk : 0 < k)
    (hA : (Fintype.card A : ℝ) ≤ D) (hB : (Fintype.card B : ℝ) ≤ D)
    (hα : SmallSetMixing (fun a g => α a * g) η e)
    (hβ : SmallSetMixing (fun b g => g * β b) η e) (he : 0 ≤ e) (hh : 1 ≤ h)
    (hpar : (3 + 2 * D / k) * (e + 2 * h + 4 * D * e / h) ≤ k / 4)
    {y : G × A × B → F} (hsmall : 2 * (hammingNorm y : ℝ) ≤ k * η)
    (V₀ V₁ : Finset G)
    (hV₀ : ∀ g ∉ V₀, view₀₀ y g ∈ colSpace P ⊔ rowSpace R)
    (hV₁ : ∀ w ∉ V₁, view₁₁ α β y w ∈ colSpace P ⊔ rowSpace R)
    (hmin₁₀ : ∀ u, ∀ t ∈ colSpace P ⊓ rowSpace R,
      hammingNorm (view₁₀ α y u) ≤ hammingNorm (view₁₀ α y u + t))
    (hmin₀₁ : ∀ v, ∀ t ∈ colSpace P ⊓ rowSpace R,
      hammingNorm (view₀₁ β y v) ≤ hammingNorm (view₀₁ β y v + t)) :
    (hammingNorm y : ℝ) ≤ 2 * (3 + 2 * D / k) * D ^ 2 * (V₀.card + V₁.card) := by
  have hD : 0 ≤ D := (Nat.cast_nonneg _).trans hA
  -- decompositions at all even vertices, zero at the violated ones
  have dec : ∀ (v : A × B → F) (V : Finset G) (g : G),
      (g ∉ V → v ∈ colSpace P ⊔ rowSpace R) → ∃ c ∈ colSpace P, ∃ r ∈ rowSpace R,
        (g ∉ V → c + r = v) ∧ k * ((#(colSupport c) : ℝ) + #(rowSupport r)) ≤ hammingNorm v := by
    intro v V g hv
    by_cases hg : g ∈ V
    · exact ⟨0, zero_mem _, 0, zero_mem _, fun h' => absurd hg h',
        by simp [colSupport, rowSupport]⟩
    · obtain ⟨c, hc, r, hr, he⟩ := Submodule.mem_sup.1 (hv hg)
      obtain ⟨c', hc', r', hr', he', hle⟩ := hPR c hc r hr
      exact ⟨c', hc', r', hr', fun _ => he'.trans he, he ▸ hle⟩
  choose c₀ hc₀ r₀ hr₀ heq₀ hle₀ using fun g => dec (view₀₀ y g) V₀ g (hV₀ g)
  choose c₁ hc₁ r₁ hr₁ heq₁ hle₁ using fun w => dec (view₁₁ α β y w) V₁ w (hV₁ w)
  obtain ⟨R₀, hR₀⟩ : ∃ L : Finset (G × A), ∀ g a, (g, a) ∈ L ↔ a ∈ rowSupport (r₀ g) :=
    ⟨univ.filter fun x => x.2 ∈ rowSupport (r₀ x.1), fun g a => by simp⟩
  obtain ⟨C₀, hC₀⟩ : ∃ L : Finset (G × B), ∀ g b, (g, b) ∈ L ↔ b ∈ colSupport (c₀ g) :=
    ⟨univ.filter fun x => x.2 ∈ colSupport (c₀ x.1), fun g b => by simp⟩
  obtain ⟨R₁, hR₁⟩ : ∃ L : Finset (G × A),
      ∀ g a, (g, a) ∈ L ↔ a ∈ rowSupport (r₁ (α a * g)) :=
    ⟨univ.filter fun x => x.2 ∈ rowSupport (r₁ (α x.2 * x.1)), fun g a => by simp⟩
  obtain ⟨C₁, hC₁⟩ : ∃ L : Finset (G × B),
      ∀ g b, (g, b) ∈ L ↔ b ∈ colSupport (c₁ (g * β b)) :=
    ⟨univ.filter fun x => x.2 ∈ colSupport (c₁ (x.1 * β x.2)), fun g b => by simp⟩
  -- the lines are few
  have hk₀ : k * (R₀.card + C₀.card : ℝ) ≤ hammingNorm y := by
    have hg : ∀ g, k * (degree₀₀ R₀ C₀ g : ℝ) ≤ hammingNorm (view₀₀ y g) := fun g => by
      refine le_trans (le_of_eq ?_) (hle₀ g)
      simp [degree₀₀, hR₀, hC₀, add_comm]
    have hw : ∑ g, hammingNorm (view₀₀ y g) = hammingNorm y :=
      sum_card_view (fun _ => Equiv.refl G) fun q => y q ≠ 0
    rw [← Nat.cast_add, ← sum_degree₀₀, ← hw, Nat.cast_sum, Nat.cast_sum, mul_sum]
    exact sum_le_sum fun g _ => hg g
  have hk₁ : k * (R₁.card + C₁.card : ℝ) ≤ hammingNorm y := by
    have hg : ∀ w, k * (degree₁₁ α β R₁ C₁ w : ℝ) ≤ hammingNorm (view₁₁ α β y w) := fun w => by
      refine le_trans (le_of_eq ?_) (hle₁ w)
      simp [degree₁₁, hR₁, hC₁, add_comm]
    have hw : ∑ w, hammingNorm (view₁₁ α β y w) = hammingNorm y :=
      sum_card_view (fun p => (Equiv.mulLeft (α p.1)⁻¹).trans (Equiv.mulRight (β p.2)⁻¹))
        fun q => y q ≠ 0
    rw [← Nat.cast_add, ← sum_degree₁₁ α β, ← hw, Nat.cast_sum, Nat.cast_sum, mul_sum]
    exact sum_le_sum fun w _ => hg w
  set N : ℝ := R₀.card + C₀.card + R₁.card + C₁.card with hN
  have hkN : k * N ≤ 2 * hammingNorm y := by rw [hN]; linarith
  have hNη : N ≤ η := le_of_mul_le_mul_left (hkN.trans hsmall) hk
  have hScard := card_badSquares_le hA hB hα hβ he hh R₀ C₀ R₁ C₁ hNη V₀ V₁
  obtain ⟨S, hS⟩ : ∃ S, badSquares α β R₀ C₀ R₁ C₁ h V₀ V₁ = S := ⟨_, rfl⟩
  obtain ⟨H₀₀, hH₀₀⟩ : ∃ H, heavy (degree₀₀ R₀ C₀) h = H := ⟨_, rfl⟩
  obtain ⟨H₁₀, hH₁₀⟩ : ∃ H, heavy (degree₁₀ α R₀ C₁) h = H := ⟨_, rfl⟩
  obtain ⟨H₀₁, hH₀₁⟩ : ∃ H, heavy (degree₀₁ β R₁ C₀) h = H := ⟨_, rfl⟩
  obtain ⟨H₁₁, hH₁₁⟩ : ∃ H, heavy (degree₁₁ α β R₁ C₁) h = H := ⟨_, rfl⟩
  rw [hS, ← hN] at hScard
  have key : ∀ g a b, (g, a, b) ∉ S →
      (α a * g ∈ H₁₀ → r₀ g (a, b) = c₁ (α a * g * β b) (a, b) ∧
        (r₀ g (a, b) ≠ 0 → y (g, a, b) = r₀ g (a, b))) ∧
      (g * β b ∈ H₀₁ → c₀ g (a, b) = r₁ (α a * g * β b) (a, b) ∧
        (r₁ (α a * g * β b) (a, b) ≠ 0 → y (g, a, b) = r₁ (α a * g * β b) (a, b))) ∧
      (y (g, a, b) ≠ 0 → (α a * g ∈ H₁₀ ∧ r₀ g (a, b) ≠ 0) ∨
        (g * β b ∈ H₀₁ ∧ r₁ (α a * g * β b) (a, b) ≠ 0)) := by
    intro g a b hq
    rw [← hS] at hq
    simp only [badSquares, hH₀₀, hH₁₀, hH₀₁, hH₁₁, mem_union, mem_filter, mem_univ, true_and,
      not_or, not_and, not_not, ← mul_assoc] at hq
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hE₀, hE₁⟩, hPr⟩, hPc⟩, hX₀₀⟩, hX₁₀⟩, hX₀₁⟩, hX₁₁⟩, hK₁⟩, hK₂⟩, hK₃⟩,
      hK₄⟩ := hq
    have memR₀ : r₀ g (a, b) ≠ 0 → (g, a) ∈ R₀ := fun hne =>
      (hR₀ g a).2 (mem_filter.2 ⟨mem_univ _, b, hne⟩)
    have memC₀ : c₀ g (a, b) ≠ 0 → (g, b) ∈ C₀ := fun hne =>
      (hC₀ g b).2 (mem_filter.2 ⟨mem_univ _, a, hne⟩)
    have memR₁ : r₁ (α a * g * β b) (a, b) ≠ 0 → (g * β b, a) ∈ R₁ := fun hne =>
      (hR₁ _ a).2 (mem_filter.2 ⟨mem_univ _, b, by rwa [← mul_assoc]⟩)
    have memC₁ : c₁ (α a * g * β b) (a, b) ≠ 0 → (α a * g, b) ∈ C₁ := fun hne =>
      (hC₁ _ b).2 (mem_filter.2 ⟨mem_univ _, a, hne⟩)
    have hy₀ : y (g, a, b) = c₀ g (a, b) + r₀ g (a, b) :=
      (congrFun (heq₀ g hE₀) (a, b)).symm
    have hy₁ : y (g, a, b) = c₁ (α a * g * β b) (a, b) + r₁ (α a * g * β b) (a, b) := by
      refine Eq.trans ?_ (congrFun (heq₁ _ hE₁) (a, b)).symm
      simp [view₁₁, mul_assoc]
    rcases crossing_cases _ _ _ _ (hy₀.symm.trans hy₁)
      (or_iff_not_and_not.2 fun hh' => hPr (memR₀ hh'.1) (memR₁ hh'.2))
      (or_iff_not_and_not.2 fun hh' => hPc (memC₀ hh'.1) (memC₁ hh'.2))
      with ⟨x₁, x₂, x₃, x₄⟩ | ⟨x₁, x₂, x₃, x₄⟩ | ⟨x₁, x₂, x₃, x₄⟩ | ⟨x₁, x₂, x₃, x₄⟩ |
        ⟨x₁, x₂, x₃, x₄⟩
    · simp [hy₀, x₁, x₂, x₃, x₄]
    · have hg := hX₀₀ (memR₀ x₂) (memC₀ (by rwa [x₁]))
      have hy : y (g, a, b) = 0 := by rw [hy₀, x₁, CharTwo.add_self_eq_zero]
      exact ⟨fun hu => absurd hu (hK₁ hg), fun hv => absurd hv (hK₂ hg), fun h' => absurd hy h'⟩
    · have hw := hX₁₁ (memR₁ (by rwa [x₄])) (memC₁ x₃)
      have hy : y (g, a, b) = 0 := by rw [hy₁, x₄, CharTwo.add_self_eq_zero]
      exact ⟨fun hu => absurd hw (hK₄ hu), fun hv => absurd hw (hK₃ hv),
        fun h' => absurd hy h'⟩
    · have hu := hX₁₀ (memR₀ x₂) (memC₁ (by rwa [x₃]))
      simp [hy₀, x₁, x₂, x₃, x₄, hu]
    · have hv := hX₀₁ (memC₀ x₁) (memR₁ (by rwa [x₄]))
      simp [hy₀, x₁, x₂, x₃, x₄, hv]
  obtain ⟨T₁, hT₁⟩ : ∃ T : Finset (G × A × B),
      ∀ q, q ∈ T ↔ α q.2.1 * q.1 ∈ H₁₀ ∧ q ∉ S ∧ r₀ q.1 q.2 ≠ 0 :=
    ⟨univ.filter fun q => α q.2.1 * q.1 ∈ H₁₀ ∧ q ∉ S ∧ r₀ q.1 q.2 ≠ 0, fun q => by simp⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T : Finset (G × A × B),
      ∀ q, q ∈ T ↔ q.1 * β q.2.2 ∈ H₀₁ ∧ q ∉ S ∧ r₁ (α q.2.1 * q.1 * β q.2.2) q.2 ≠ 0 :=
    ⟨univ.filter fun q => q.1 * β q.2.2 ∈ H₀₁ ∧ q ∉ S ∧ r₁ (α q.2.1 * q.1 * β q.2.2) q.2 ≠ 0,
      fun q => by simp⟩
  have b₁ : (T₁.card : ℝ) ≤ (1 + Fintype.card B / k) * S.card := by
    refine card_le_of_minimal_views hPR hk (fun p => Equiv.mulLeft (α p.1)⁻¹) y
      (fun u p => c₁ (u * β p.2) p) (fun u p => r₀ ((α p.1)⁻¹ * u) p)
      (fun u b => hc₁ (u * β b) b) (fun u a => hr₀ ((α a)⁻¹ * u) a) hmin₁₀ H₁₀ S T₁
      (fun u p hp => ?_) fun u hu p hp => ?_
    · have := (hT₁ _).1 hp
      simp only [Equiv.coe_mulLeft, mul_inv_cancel_left] at this ⊢
      exact this
    · simp only [Equiv.coe_mulLeft] at hp ⊢
      have := (key _ p.1 p.2 hp).1 (by rwa [mul_inv_cancel_left])
      rw [mul_inv_cancel_left] at this
      exact ⟨this.1.symm, this.2⟩
  have b₂ : (T₂.card : ℝ) ≤ (1 + Fintype.card B / k) * S.card := by
    refine card_le_of_minimal_views hPR hk (fun p => Equiv.mulRight (β p.2)⁻¹) y
      (fun v p => c₀ (v * (β p.2)⁻¹) p) (fun v p => r₁ (α p.1 * v) p)
      (fun v b => hc₀ (v * (β b)⁻¹) b) (fun v a => hr₁ (α a * v) a) hmin₀₁ H₀₁ S T₂
      (fun v p hp => ?_) fun v hv p hp => ?_
    · have := (hT₂ _).1 hp
      simp only [Equiv.coe_mulRight, mul_assoc, inv_mul_cancel, mul_one] at this ⊢
      exact this
    · simp only [Equiv.coe_mulRight] at hp ⊢
      have := (key _ p.1 p.2 hp).2.1 (by rwa [mul_assoc, inv_mul_cancel, mul_one])
      simpa [mul_assoc] using this
  have hcover : (hammingNorm y : ℝ) ≤ T₁.card + T₂.card + S.card := by
    refine le_trans (Nat.cast_le.2 (le_trans (card_le_card (t := T₁ ∪ T₂ ∪ S) fun q hq => ?_)
      ((card_union_le _ _).trans (add_le_add (card_union_le _ _) le_rfl)))) (by simp)
    simp only [mem_filter, mem_univ, true_and] at hq
    by_cases hqS : q ∈ S
    · exact mem_union_right _ hqS
    · refine mem_union_left _ (mem_union.2 ?_)
      rcases (key q.1 q.2.1 q.2.2 hqS).2.2 hq with hh' | hh'
      · exact Or.inl ((hT₁ q).2 ⟨hh'.1, hqS, hh'.2⟩)
      · exact Or.inr ((hT₂ q).2 ⟨hh'.1, hqS, hh'.2⟩)
  have hy : (hammingNorm y : ℝ) ≤ (3 + 2 * D / k) * S.card := by
    have h1 : (1 + Fintype.card B / k) * S.card ≤ (1 + D / k) * (S.card : ℝ) := by gcongr
    rw [mul_div_assoc]
    linarith
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hM0 : 0 ≤ 3 + 2 * D / k := by positivity
  have := mul_le_mul_of_nonneg_left hScard hM0
  have := mul_le_mul_of_nonneg_right hpar hN0
  nlinarith

end QuantumTanner
