/-
Shrinking of mixed Bing–Whitehead trees of solid tori.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.BingShrinkStage
import Canon.Lemmas.TopologicalFour.Skyscraper.BingShrinkInitial
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Data.Nat.Count

/-!
# Shrinking of mixed Bing–Whitehead trees of solid tori

A tree of solid tori in a compact metric space, each child folded inside its parent over a half
(Bing stages) or the whole (Whitehead stages) of the circle.  A move gives each node a
homeomorphism, that of a child agreeing with that of its parent outside the torus of the child.
If the Bing stages outweigh the Whitehead stages, moves which are the identity before any given
level make the tori of some deeper level as small as wished.  Tori of one level may overlap, so
that the trees of designs are covered.

* `TopologicalFour.Skyscraper.IsFoldedTree`: the trees;
* `TopologicalFour.Skyscraper.IsTreeMove`: the moves;
* `TopologicalFour.Skyscraper.IsFoldedTree.exists_treeMove_small`: the shrinking;
* `TopologicalFour.Skyscraper.exists_runCount_eq_zero`: long runs of Bing stages suffice.

Route: Bing's argument, one pair of disjoint closed balls after the other.
-/

noncomputable section

open Set Function

namespace TopologicalFour.Skyscraper

/-- The bound on interlacing after `i` stages from level `k`: a Bing stage lowers it by one, a
Whitehead stage doubles it. -/
def runCount (w : ℕ → Bool) (k n : ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 => if w (k + i) then 2 * runCount w k n i else runCount w k n i - 1

/-- Runs of Bing stages long against the number of Whitehead stages before them bring every bound
on interlacing down to zero. -/
theorem exists_runCount_eq_zero {w : ℕ → Bool}
    (h : ∀ C : ℕ, ∃ l, C ≤ l ∧ ∃ L, C * 2 ^ Nat.count (fun j => w j = true) l ≤ L ∧
      ∀ j, l ≤ j → j < l + L → w j = false)
    (k n : ℕ) : ∃ i, runCount w k n i = 0 := by
  obtain ⟨l, hl, L, hL, hrun⟩ := h (max k n)
  have h1 : ∀ i, runCount w k n i ≤ n * 2 ^ Nat.count (fun j => w j = true) (k + i) := by
    intro i
    induction i with
    | zero => exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    | succ i ih =>
      rw [← add_assoc, Nat.count_succ]
      simp only [runCount]
      cases hw : w (k + i) <;> simp only [Bool.false_eq_true, if_false, if_true, add_zero]
      · exact (Nat.sub_le _ _).trans ih
      · rw [pow_succ]; linarith
  have h2 : ∀ j ≤ L, runCount w k n (l - k + j) ≤ runCount w k n (l - k) - j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc]
      simp only [runCount]
      rw [if_neg (by rw [hrun _ (by omega) (by omega)]; simp)]
      have := ih (by omega)
      omega
  refine ⟨l - k + L, Nat.le_zero.1 ((h2 L le_rfl).trans ?_)⟩
  have h3 := h1 (l - k)
  rw [Nat.add_sub_of_le (le_of_max_le_left hl)] at h3
  have h4 := Nat.mul_le_mul_right (2 ^ Nat.count (fun j => w j = true) l) (le_max_right k n)
  omega

variable {D X : Type*} [TopologicalSpace D] [MetricSpace X] {ι : ℕ → Type*}

/-- A tree of solid tori in `X` with folded children: `w k` says that stage `k` is a Whitehead
stage. -/
structure IsFoldedTree (μ : D → ℝ) (o : D) (w : ℕ → Bool) (η : ℕ → ℝ)
    (par : ∀ k, ι (k + 1) → ι k) (τ : ∀ k, ι k → AddCircle (1 : ℝ) × D → X) : Prop where
  /-- The parametrisations are continuous. -/
  continuous : ∀ k v, Continuous (τ k v)
  /-- The parametrisations are injective. -/
  injective : ∀ k v, Injective (τ k v)
  /-- The open tori are open in `X`. -/
  isOpen : ∀ k v, IsOpen (τ k v '' {z | μ z.2 ≠ 0})
  /-- The turning zones are short. -/
  zone : ∀ k, 0 < η k ∧ η k < if w k then 1 / 2 else 1 / 4
  /-- Each torus is folded inside its parent. -/
  folded : ∀ k v, ∃ b, τ (k + 1) v = τ k (par k v) ∘ b ∧
    if w k then IsFolded {x | μ x = 1} o b 0 1 (η k)
    else IsFolded {x | μ x = 1} o b 0 (1 / 2) (η k) ∨ IsFolded {x | μ x = 1} o b (1 / 2) 1 (η k)

/-- A move of the tree: the homeomorphism of a child is that of its parent outside the torus of
the child, those before level `k` are the identity, and those after level `l` copy the parent. -/
structure IsTreeMove (par : ∀ k, ι (k + 1) → ι k) (τ : ∀ k, ι k → AddCircle (1 : ℝ) × D → X)
    (k l : ℕ) (E : ∀ j, ι j → X ≃ₜ X) : Prop where
  /-- A root is moved only inside its torus. -/
  root : ∀ v x, x ∉ range (τ 0 v) → E 0 v x = x
  /-- Nothing moves before level `k`. -/
  before : ∀ j < k, ∀ v, E j v = Homeomorph.refl X
  /-- A child agrees with its parent outside its torus. -/
  coherent : ∀ j u x, x ∉ range (τ (j + 1) u) → E (j + 1) u x = E j (par j u) x
  /-- Later levels copy their parents. -/
  after : ∀ j, l ≤ j → ∀ u, E (j + 1) u = E j (par j u)

/-- The move `E` followed down to level `j`, where the torus of `v` is first moved by `S v`, and
copied below. -/
def refineMove (par : ∀ k, ι (k + 1) → ι k) (E : ∀ j, ι j → X ≃ₜ X) (j : ℕ)
    (S : ι j → X ≃ₜ X) : ∀ m, ι m → X ≃ₜ X
  | 0, v => if h : 0 = j then (S (h ▸ v)).trans (E 0 v) else E 0 v
  | m + 1, u =>
    if h : m + 1 = j then (S (h ▸ u)).trans (E (m + 1) u)
    else if m + 1 < j then E (m + 1) u else refineMove par E j S m (par m u)

theorem refineMove_self (par : ∀ k, ι (k + 1) → ι k) (E : ∀ j, ι j → X ≃ₜ X) :
    ∀ (j : ℕ) (S : ι j → X ≃ₜ X) (v : ι j), refineMove par E j S j v = (S v).trans (E j v)
  | 0, _, _ => dif_pos rfl
  | _ + 1, _, _ => dif_pos rfl

theorem refineMove_of_lt (par : ∀ k, ι (k + 1) → ι k) (E : ∀ j, ι j → X ≃ₜ X) {j : ℕ}
    (S : ι j → X ≃ₜ X) : ∀ {m}, m < j → ∀ v, refineMove par E j S m v = E m v
  | 0, h, _ => dif_neg (Nat.ne_of_lt h)
  | _ + 1, h, _ => (dif_neg (Nat.ne_of_lt h)).trans (if_pos h)

theorem refineMove_of_le (par : ∀ k, ι (k + 1) → ι k) (E : ∀ j, ι j → X ≃ₜ X) {j m : ℕ}
    (S : ι j → X ≃ₜ X) (h : j ≤ m) (u : ι (m + 1)) :
    refineMove par E j S (m + 1) u = refineMove par E j S m (par m u) :=
  (dif_neg (by omega : ¬m + 1 = j)).trans (if_neg (by omega : ¬m + 1 < j))

variable [CompactSpace D] [T2Space D] {μ : D → ℝ} {o : D} {w : ℕ → Bool} {η : ℕ → ℝ}
  {par : ∀ k, ι (k + 1) → ι k} {τ : ∀ k, ι k → AddCircle (1 : ℝ) × D → X}

omit [T2Space D] in
/-- A homeomorphism of an embedded torus fixed on its boundary extends by the identity. -/
theorem exists_homeomorph_extend {σ : AddCircle (1 : ℝ) × D → X} (hc : Continuous σ)
    (hi : Injective σ) (ho : IsOpen (σ '' {z | μ z.2 ≠ 0}))
    (h : AddCircle (1 : ℝ) × D ≃ₜ AddCircle (1 : ℝ) × D)
    (hfix : ∀ θ x, μ x = 0 → h (θ, x) = (θ, x)) :
    ∃ S : X ≃ₜ X, (∀ z, S (σ z) = σ (h z)) ∧ ∀ x, x ∉ σ '' {z | μ z.2 ≠ 0} → S x = x := by
  have he := hc.isClosedEmbedding hi
  have hoff : ∀ g : AddCircle (1 : ℝ) × D ≃ₜ AddCircle (1 : ℝ) × D,
      (∀ θ x, μ x = 0 → g (θ, x) = (θ, x)) →
      ∀ x, x ∉ σ '' {z | μ z.2 ≠ 0} → extend σ (σ ∘ g) id x = x := by
    intro g hg x hx
    by_cases hr : x ∈ range σ
    · obtain ⟨z, rfl⟩ := hr
      rw [hi.extend_apply, comp_apply, hg z.1 z.2 (by by_contra hz; exact hx ⟨z, hz, rfl⟩)]
    · rw [extend_apply' _ _ _ hr, id_eq]
  have hcont : ∀ g : AddCircle (1 : ℝ) × D ≃ₜ AddCircle (1 : ℝ) × D,
      (∀ θ x, μ x = 0 → g (θ, x) = (θ, x)) → Continuous (extend σ (σ ∘ g) id) := by
    intro g hg
    rw [← continuousOn_univ, show (univ : Set X) = range σ ∪ (σ '' {z | μ z.2 ≠ 0})ᶜ by
      rw [eq_comm, ← compl_subset_iff_union]; exact compl_subset_compl.2 (image_subset_range _ _)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ he.isClosed_range ho.isClosed_compl
    · rw [continuousOn_iff_continuous_domRestrict,
        ← he.isEmbedding.toHomeomorph.comp_continuous_iff']
      convert hc.comp g.continuous using 1
      ext z
      exact hi.extend_apply _ _ z
    · exact continuousOn_id.congr fun x hx => hoff g hg x hx
  have hinv : ∀ g g' : AddCircle (1 : ℝ) × D ≃ₜ AddCircle (1 : ℝ) × D, (∀ z, g' (g z) = z) →
      ∀ x, extend σ (σ ∘ g') id (extend σ (σ ∘ g) id x) = x := by
    intro g g' hgg x
    by_cases hr : x ∈ range σ
    · obtain ⟨z, rfl⟩ := hr
      simp only [hi.extend_apply, comp_apply, hgg]
    · simp only [extend_apply' _ _ _ hr, id_eq]
  have hfix' : ∀ θ x, μ x = 0 → h.symm (θ, x) = (θ, x) := fun θ x hx => by
    conv_lhs => rw [← hfix θ x hx]
    exact h.symm_apply_apply _
  exact ⟨⟨⟨extend σ (σ ∘ h) id, extend σ (σ ∘ h.symm) id, hinv h h.symm h.symm_apply_apply,
    hinv h.symm h h.apply_symm_apply⟩, hcont h hfix, hcont h.symm hfix'⟩,
    fun z => hi.extend_apply _ _ z, hoff h hfix⟩

omit [TopologicalSpace D] [CompactSpace D] [T2Space D] in
/-- Moving the tori of a level inside themselves refines a move, and moves no torus up to that
level. -/
theorem IsTreeMove.refine {k l j : ℕ} {E : ∀ j, ι j → X ≃ₜ X} (hE : IsTreeMove par τ k l E)
    (hlj : l ≤ j) (hkj : k ≤ j) (S : ι j → X ≃ₜ X) (hS : ∀ v x, x ∉ range (τ j v) → S v x = x) :
    IsTreeMove par τ k j (refineMove par E j S) ∧
      ∀ m ≤ j, ∀ v, refineMove par E j S m v '' range (τ m v) = E m v '' range (τ m v) := by
  refine ⟨⟨fun v x hx => ?_, fun m hm v => ?_, fun m u x hx => ?_,
    fun m hm u => refineMove_of_le par E S hm u⟩, fun m hm v => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [refineMove_self, Homeomorph.trans_apply, hS v x hx, hE.root v x hx]
    · rw [refineMove_of_lt par E S hj, hE.root v x hx]
  · rw [refineMove_of_lt par E S (by omega), hE.before m hm v]
  · rcases lt_trichotomy (m + 1) j with h | h | h
    · rw [refineMove_of_lt par E S h, refineMove_of_lt par E S (by omega), hE.coherent m u x hx]
    · subst h
      rw [refineMove_self, refineMove_of_lt par E S (by omega), Homeomorph.trans_apply,
        hS u x hx, hE.coherent m u x hx]
    · rw [refineMove_of_le par E S (by omega) u]
  · rcases hm.lt_or_eq with h | rfl
    · rw [refineMove_of_lt par E S h]
    · rw [refineMove_self]
      show (E m v ∘ S v) '' range (τ m v) = _
      rw [image_comp]
      congr 1
      refine compl_injective ?_
      rw [← image_compl_eq (S v).bijective, Set.EqOn.image_eq (fun x hx =>
        hS v x hx : EqOn (S v) id (range (τ m v))ᶜ),
        image_id']

omit [CompactSpace D] [T2Space D] in
/-- A moved torus lies in the moved torus of any earlier level above it. -/
theorem IsFoldedTree.exists_image_subset (hT : IsFoldedTree μ o w η par τ) {k l : ℕ}
    {E : ∀ j, ι j → X ≃ₜ X} (hE : IsTreeMove par τ k l E) {i m : ℕ} (him : i ≤ m) :
    ∀ u, ∃ a, E m u '' range (τ m u) ⊆ E i a '' range (τ i a) := by
  induction m, him using Nat.le_induction with
  | base => exact fun v => ⟨v, subset_rfl⟩
  | succ m _ ih =>
    intro u
    obtain ⟨a, ha⟩ := ih (par m u)
    obtain ⟨b, hb, -⟩ := hT.folded m u
    refine ⟨a, Subset.trans ?_ ha⟩
    have h : E (m + 1) u '' range (τ (m + 1) u) = E m (par m u) '' range (τ (m + 1) u) :=
      compl_injective (by
        rw [← image_compl_eq (E (m + 1) u).bijective,
          ← image_compl_eq (E m (par m u)).bijective,
          Set.EqOn.image_eq (fun x hx => hE.coherent m u x hx :
            EqOn (E (m + 1) u) (E m (par m u)) (range (τ (m + 1) u))ᶜ)])
    rw [h]
    refine image_mono ?_
    rw [hb]
    exact range_comp_subset_range _ _

section Shrink

variable (hT : IsFoldedTree μ o w η par τ) (hμ : Continuous μ)
  (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1)
  (hsq : ∀ U : Set D, IsOpen U → o ∈ U →
    ∃ s : D ≃ₜ D, (∀ x ∈ {x | μ x = 0}, s x = x) ∧ MapsTo s {x | μ x = 1} U)
include hT hsq

omit [T2Space D] in
private lemma exists_refine_squeeze {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    {E : ∀ j, ι j → X ≃ₜ X} {k l j n : ℕ} (hE : IsTreeMove par τ k l E) (hlj : l ≤ j)
    (hkj : k ≤ j) (hn : ∀ v, Interlaced A B (E j v ∘ τ j v) {o} n) :
    ∃ E', IsTreeMove par τ k j E' ∧
      (∀ m ≤ j, ∀ v, E' m v '' range (τ m v) = E m v '' range (τ m v)) ∧
      ∀ v, Interlaced A B (E' j v ∘ τ j v) {x | μ x = 1} n := by
  choose T hT0 hT1 using fun v =>
    (hn v).exists_squeeze hA hB ((E j v).continuous.comp (hT.continuous j v)) hsq
  choose S hS hS' using fun v =>
    exists_homeomorph_extend (hT.continuous j v) (hT.injective j v) (hT.isOpen j v) (T v)
      fun θ x hx => hT0 v θ x hx
  obtain ⟨h1, h2⟩ := hE.refine hlj hkj S fun v x hx =>
    hS' v x fun hx' => hx (image_subset_range _ _ hx')
  refine ⟨_, h1, h2, fun v => ?_⟩
  convert hT1 v using 1
  funext z
  simp [refineMove_self, hS]

variable [∀ k, Finite (ι k)]
include hμ hμI

/-- After some stages the moved tori of a level miss one of two disjoint closed sets. -/
theorem IsFoldedTree.exists_avoid {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (hw : ∀ k n, ∃ i, runCount w k n i = 0) {E : ∀ j, ι j → X ≃ₜ X}
    {k l : ℕ} (hkl : k ≤ l) (hE : IsTreeMove par τ k l E) :
    ∃ E' l', l ≤ l' ∧ IsTreeMove par τ k l' E' ∧
      (∀ m ≤ l, ∀ v, E' m v '' range (τ m v) = E m v '' range (τ m v)) ∧
      ∀ v, Disjoint (E' l' v '' range (τ l' v)) A ∨ Disjoint (E' l' v '' range (τ l' v)) B := by
  classical
  have := Fintype.ofFinite (ι l)
  choose n₀ hn₀ using fun v =>
    exists_interlaced_core hA hB hAB ((E l v).continuous.comp (hT.continuous l v)) o
  let n := Finset.univ.sup n₀
  have main : ∀ i, ∃ E', IsTreeMove par τ k (l + i) E' ∧
      (∀ m ≤ l, ∀ v, E' m v '' range (τ m v) = E m v '' range (τ m v)) ∧
      ∀ v, Interlaced A B (E' (l + i) v ∘ τ (l + i) v) {x | μ x = 1} (runCount w l n i) := by
    intro i
    induction i with
    | zero => exact exists_refine_squeeze hT hsq hA hB hE le_rfl hkl fun v =>
        (hn₀ v).mono subset_rfl (Finset.le_sup (Finset.mem_univ v))
    | succ i ih =>
      obtain ⟨E₁, hE₁, hmoved, hint⟩ := ih
      have hstage : ∀ v, ∃ T : AddCircle (1 : ℝ) × D ≃ₜ AddCircle (1 : ℝ) × D,
          (∀ θ x, μ x = 0 → T (θ, x) = (θ, x)) ∧ ∀ u, par (l + i) u = v → ∀ b,
            τ (l + i + 1) u = τ (l + i) v ∘ b →
            Interlaced A B ((E₁ (l + i) v ∘ τ (l + i) v) ∘ T ∘ b) {o}
              (runCount w l n (i + 1)) := by
        intro v
        have hc : Continuous (E₁ (l + i) v ∘ τ (l + i) v) :=
          (E₁ (l + i) v).continuous.comp (hT.continuous (l + i) v)
        have hη := hT.zone (l + i)
        simp only [runCount]
        cases hwi : w (l + i) <;> simp only [hwi, Bool.false_eq_true, if_false, if_true] at hη ⊢
        · obtain ⟨T, hT0, hT1⟩ := exists_twist_bing hA hB hc hμ hμI hη.1 hη.2 (hint v)
          refine ⟨T, hT0, fun u hu b hb => hT1 b ?_⟩
          obtain ⟨b', hb', hfold⟩ := hT.folded (l + i) u
          rw [hu, hb] at hb'
          obtain rfl : b = b' := funext fun z => hT.injective _ _ (congrFun hb' z)
          simpa [hwi] using hfold
        · obtain ⟨T, hT0, hT1⟩ :=
            exists_twist_whitehead hA hB hc hμ hμI hη.1 hη.2 (hint v)
          refine ⟨T, hT0, fun u hu b hb => hT1 b ?_⟩
          obtain ⟨b', hb', hfold⟩ := hT.folded (l + i) u
          rw [hu, hb] at hb'
          obtain rfl : b = b' := funext fun z => hT.injective _ _ (congrFun hb' z)
          simpa [hwi] using hfold
      choose T hT0 hT1 using hstage
      choose S hS hS' using fun v => exists_homeomorph_extend (hT.continuous (l + i) v)
        (hT.injective (l + i) v) (hT.isOpen (l + i) v) (T v) (hT0 v)
      obtain ⟨hE₂, hmoved₂⟩ := hE₁.refine le_rfl (by omega) S fun v x hx =>
        hS' v x fun hx' => hx (image_subset_range _ _ hx')
      have hcore : ∀ u, Interlaced A B
          (refineMove par E₁ (l + i) S (l + i + 1) u ∘ τ (l + i + 1) u) {o}
          (runCount w l n (i + 1)) := by
        intro u
        obtain ⟨b, hb, -⟩ := hT.folded (l + i) u
        convert hT1 (par (l + i) u) u rfl b hb using 1
        funext z
        simp [refineMove_of_le par E₁ S le_rfl u, refineMove_self, hb, hS]
      obtain ⟨E₃, hE₃, hmoved₃, hint₃⟩ :=
        exists_refine_squeeze hT hsq hA hB hE₂ (by omega) (by omega) hcore
      exact ⟨E₃, hE₃, fun m hm v => by
        rw [hmoved₃ m (by omega) v, hmoved₂ m (by omega) v, hmoved m hm v], hint₃⟩
  obtain ⟨i, hi⟩ := hw l n
  obtain ⟨E', hE', hmoved, hint⟩ := main i
  refine ⟨E', l + i + 1, by omega, ⟨hE'.root, hE'.before, hE'.coherent,
    fun j hj => hE'.after j (by omega)⟩, hmoved, fun v => ?_⟩
  obtain ⟨b, hb, hfold⟩ := hT.folded (l + i) v
  have hb2 : ∀ z, (b z).2 ∈ {x | μ x = 1} := by
    intro z
    split_ifs at hfold with hw'
    · exact hfold.1 z
    · exact hfold.elim (fun h => h.1 z) fun h => h.1 z
  have hav := hint (par (l + i) v)
  rw [hi] at hav
  rw [hE'.after (l + i) le_rfl v, hb]
  refine (interlaced_zero hav).imp (fun h => ?_) fun h => ?_ <;>
    (rw [Set.disjoint_left]; rintro - ⟨-, ⟨z, rfl⟩, rfl⟩; exact h _ _ (hb2 z))

/-- Moves which are the identity before level `k` make the tori of some deeper level small. -/
theorem IsFoldedTree.exists_treeMove_small [CompactSpace X]
    (hw : ∀ k n, ∃ i, runCount w k n i = 0) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ E l, k ≤ l ∧ IsTreeMove par τ k l E ∧
      ∀ v z z', dist (E l v (τ l v z)) (E l v (τ l v z')) < ε := by
  classical
  obtain ⟨s, -, hsf, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_univ (X := X)) (show (0 : ℝ) < ε / 8 by linarith)
  let P := (hsf.toFinset ×ˢ hsf.toFinset).filter fun p => ε / 2 < dist p.1 p.2
  suffices key : ∀ Q : Finset (X × X), (∀ p ∈ Q, ε / 2 < dist p.1 p.2) →
      ∃ E l, k ≤ l ∧ IsTreeMove par τ k l E ∧ ∀ p ∈ Q, ∀ v,
        Disjoint (E l v '' range (τ l v)) (Metric.closedBall p.1 (ε / 8)) ∨
          Disjoint (E l v '' range (τ l v)) (Metric.closedBall p.2 (ε / 8)) by
    obtain ⟨E, l, hkl, hE, hsep⟩ := key P fun p hp => (Finset.mem_filter.1 hp).2
    refine ⟨E, l, hkl, hE, fun v z z' => ?_⟩
    by_contra! hne
    obtain ⟨a, ha, ha'⟩ := mem_iUnion₂.1 (hcov (mem_univ (E l v (τ l v z))))
    obtain ⟨c, hc, hc'⟩ := mem_iUnion₂.1 (hcov (mem_univ (E l v (τ l v z'))))
    rw [Metric.mem_ball] at ha' hc'
    have hac : ε / 2 < dist a c := by
      linarith [dist_triangle4 (E l v (τ l v z)) a c (E l v (τ l v z')),
        dist_comm c (E l v (τ l v z'))]
    rcases hsep (a, c) (Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨hsf.mem_toFinset.2 ha, hsf.mem_toFinset.2 hc⟩, hac⟩) v with h | h
    · exact disjoint_left.1 h ⟨_, ⟨z, rfl⟩, rfl⟩ (Metric.mem_closedBall.2 ha'.le)
    · exact disjoint_left.1 h ⟨_, ⟨z', rfl⟩, rfl⟩ (Metric.mem_closedBall.2 hc'.le)
  intro Q hQ
  induction Q using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => Homeomorph.refl X, k, le_rfl,
      ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, by simp⟩
  | @insert p Q hp ih =>
    obtain ⟨E, l, hkl, hE, hsep⟩ := ih fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    have hd : Disjoint (Metric.closedBall p.1 (ε / 8)) (Metric.closedBall p.2 (ε / 8)) :=
      Metric.closedBall_disjoint_closedBall (by linarith [hQ p (Finset.mem_insert_self _ _)])
    obtain ⟨E', l', hll', hE', hmoved, hsep'⟩ :=
      hT.exists_avoid hμ hμI hsq Metric.isClosed_closedBall Metric.isClosed_closedBall hd hw hkl hE
    refine ⟨E', l', hkl.trans hll', hE', fun q hq v => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hsep' v
    obtain ⟨a, ha⟩ := hT.exists_image_subset hE' hll' v
    rw [hmoved l le_rfl a] at ha
    exact (hsep q hq a).imp (fun h => h.mono_left ha) fun h => h.mono_left ha

end Shrink

end TopologicalFour.Skyscraper

end
