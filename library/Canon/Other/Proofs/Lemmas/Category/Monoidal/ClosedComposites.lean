import Canon.Other.Proofs.Lemmas.Category.Monoidal.Elbows
import Mathlib.CategoryTheory.Endomorphism

/-!
# Closed composites of elbows and exchanges

In a symmetric monoidal category let two letters carry elbows which satisfy the zigzag equations
and, if the letters are equal, are unchanged by turning. Then a composite of elbows and exchanges
from the empty product to itself is a power of the circle: inserting a pair into a matching of
letters by evaluations gives again a matching, with a circle or a zigzag removed.

## Main definitions

* `MonoidalElbows.IsComposite`: composites of exchanges and elbows.
* `MonoidalElbows.IsMatching`: evaluations after exchanges, times circles.

## Main results

* `MonoidalElbows.IsComposite.cons`: composites are closed under putting a letter in front.
* `MonoidalElbows.IsComposite.exists_eq_pow`: closed composites are powers of the circle.
-/

namespace Canon.MonoidalElbows

open CategoryTheory MonoidalCategory

universe v u o

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {O : Type o}
  (obj : O → C) {a b : O} (e : obj a ⊗ obj b ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ obj a ⊗ obj b)

/-- Composites of exchanges of neighbouring letters, anywhere, and of elbows at the front. -/
inductive IsComposite : ∀ {L L' : List O}, (nest obj L ⟶ nest obj L') → Prop
  /-- A composite of exchanges. -/
  | exchange {L L' : List O} {p : nest obj L ⟶ nest obj L'} (hp : IsExchange obj p) : IsComposite p
  /-- The evaluation at the front. -/
  | ev (L : List O) : IsComposite (L := a :: b :: L) (L' := L) (evFirst e (nest obj L))
  /-- The coevaluation at the front. -/
  | coev (L : List O) : IsComposite (L := L) (L' := a :: b :: L) (coevFirst c (nest obj L))
  /-- A composite. -/
  | comp {L L' L'' : List O} {p : nest obj L ⟶ nest obj L'} {q : nest obj L' ⟶ nest obj L''}
      (hp : IsComposite p) (hq : IsComposite q) : IsComposite (p ≫ q)

/-- Evaluations after exchanges, times circles. -/
inductive IsMatching : ∀ {L : List O}, (nest obj L ⟶ 𝟙_ C) → Prop
  /-- The empty matching. -/
  | nil : IsMatching (L := []) (𝟙 (𝟙_ C))
  /-- A further circle. -/
  | circle {L : List O} {g : nest obj L ⟶ 𝟙_ C} (hg : IsMatching g) : IsMatching (g ≫ c ≫ e)
  /-- A further pair. -/
  | ev {L : List O} {g : nest obj L ⟶ 𝟙_ C} (hg : IsMatching g) :
      IsMatching (L := a :: b :: L) (evFirst e (nest obj L) ≫ g)
  /-- Rearranged letters. -/
  | exchange {L L' : List O} {p : nest obj L ⟶ nest obj L'} {g : nest obj L' ⟶ 𝟙_ C}
      (hp : IsExchange obj p) (hg : IsMatching g) : IsMatching (p ≫ g)

variable {obj e c}

/-- An exchange between empty products is the identity. -/
theorem IsExchange.eq_eqToHom {L L' : List O} {p : nest obj L ⟶ nest obj L'}
    (h : IsExchange obj p) (hL : L.length = 0) :
    ∃ hL' : L = L', p = eqToHom (congrArg (nest obj) hL') := by
  induction h with
  | id => exact ⟨rfl, rfl⟩
  | swap => simp at hL
  | comp hp _ ihp ihq =>
    obtain ⟨rfl, rfl⟩ := ihp hL
    obtain ⟨rfl, rfl⟩ := ihq hL
    exact ⟨rfl, by simp⟩
  | cons => simp at hL

/-- A matching of no letters is a power of the circle. -/
theorem IsMatching.exists_eq_pow {L : List O} {g : nest obj L ⟶ 𝟙_ C}
    (h : IsMatching obj e c g) (hL : L = []) :
    ∃ n : ℕ, g = eqToHom (congrArg (nest obj) hL) ≫ (End.of (c ≫ e) ^ n) := by
  induction h with
  | nil => exact ⟨0, by simp⟩
  | circle _ ih =>
    obtain ⟨n, hn⟩ := ih hL
    refine ⟨n + 1, ?_⟩
    rw [hn, pow_succ', End.mul_def, Category.assoc]
  | ev => simp at hL
  | @exchange L L' p g hp _ ih =>
    obtain ⟨rfl, rfl⟩ := hp.eq_eqToHom (by simp [hL])
    simpa using ih hL

omit [SymmetricCategory C] in
/-- An inserted pair which is removed at once is a circle. -/
theorem coevFirst_evFirst_comp {L : List O} (g : nest obj L ⟶ 𝟙_ C) :
    coevFirst c (nest obj L) ≫ evFirst e (nest obj L) ≫ g = g ≫ c ≫ e := by
  rw [← evFirst_naturality e g, coevFirst_naturality_assoc]
  congr 1
  simp only [coevFirst, evFirst]
  monoidal

variable (hz : IsZigzag e c) (hturn : a = b → HEq (c ≫ (β_ (obj a) (obj b)).hom) c)

include hz in
/-- Removing a pair whose first letter was just inserted. -/
theorem isMatching_coev_pull_ev {L L₁ : List O} (B : Pull b (b :: L) L₁)
    {k : nest obj L₁ ⟶ 𝟙_ C} (hk : IsMatching obj e c k) :
    IsMatching obj e c (coevFirst c (nest obj L) ≫ obj a ◁ B.hom obj ≫ evFirst e _ ≫ k) := by
  cases B with
  | head _ =>
    simp only [Pull.hom, whiskerLeft_id, Category.id_comp, coevFirst_evFirst_comp]
    exact hk.circle
  | cons _ B =>
    simp only [Pull.hom, whiskerLeft_comp, Category.assoc]
    rw [coevFirst_naturality_assoc, reassoc_of% hz.coev_swap_ev]
    exact hk.exchange B.isExchange

include hz hturn in
/-- Inserting a pair, exchanging, and removing a pair gives a matching if inserting into what
follows does. -/
theorem isMatching_coev_pull_pull_ev {L L₀ L₁ : List O} (B₁ : Pull a (a :: b :: L) L₀)
    (B₂ : Pull b L₀ L₁) {k : nest obj L₁ ⟶ 𝟙_ C} (hk : IsMatching obj e c k)
    (hins : ∀ L' (π : nest obj (a :: b :: L') ⟶ nest obj L₁), IsExchange obj π →
      IsMatching obj e c (coevFirst c (nest obj L') ≫ π ≫ k)) :
    IsMatching obj e c
      (coevFirst c (nest obj L) ≫ B₁.hom obj ≫ obj a ◁ B₂.hom obj ≫ evFirst e _ ≫ k) := by
  cases B₁ with
  | head _ =>
    simp only [Pull.hom, Category.id_comp]
    exact isMatching_coev_pull_ev hz B₂ hk
  | cons _ B =>
    cases B with
    | head _ =>
      simp only [Pull.hom, whiskerLeft_id, Category.id_comp]
      rw [← Category.assoc, coevFirst_swap, eq_of_heq (hturn rfl)]
      exact isMatching_coev_pull_ev hz B₂ hk
    | @cons _ _ L₂ B =>
      have hcross : ∀ {W : C} (m : obj a ⊗ (obj a ⊗ (obj b ⊗ nest obj L₂)) ⟶ W),
          coevFirst c (nest obj L) ≫ obj a ◁ (obj b ◁ B.hom obj ≫
              swap (obj b) (obj a) (nest obj L₂)) ≫ swap (obj a) (obj a) _ ≫ m =
            B.hom obj ≫ obj a ◁ coevFirst c (nest obj L₂) ≫ m := fun m => by
        rw [whiskerLeft_coevFirst, whiskerLeft_comp]
        simp only [Category.assoc]
        rw [coevFirst_naturality_assoc]
      cases B₂ with
      | head _ =>
        simp only [Pull.hom, whiskerLeft_id, Category.id_comp, Category.assoc]
        rw [hcross]
        have := hz.coev_swap_swap_ev (nest obj L₂)
        rw [← whiskerLeft_comp_assoc, coevFirst_swap, eq_of_heq (hturn rfl)] at this
        rw [reassoc_of% this]
        exact hk.exchange B.isExchange
      | cons _ B₂ =>
        cases B₂ with
        | head _ =>
          simp only [Pull.hom, whiskerLeft_id, Category.id_comp, Category.assoc]
          rw [hcross, reassoc_of% hz.coev_swap_swap_ev]
          exact hk.exchange B.isExchange
        | @cons _ _ L₃ B₂ =>
          have key : coevFirst c (nest obj L) ≫ (Pull.cons a (Pull.cons b B)).hom obj ≫
              obj a ◁ (Pull.cons a (Pull.cons b B₂)).hom obj ≫ evFirst e _ ≫ k =
              (B.hom obj ≫ obj a ◁ B₂.hom obj) ≫ evFirst e (nest obj L₃) ≫
                coevFirst c (nest obj L₃) ≫ k := by
            simp only [Pull.hom, whiskerLeft_comp, Category.assoc]
            rw [coevFirst_naturality_assoc, ← swap_naturality_assoc,
              ← whiskerLeft_comp_assoc (obj a) (swap _ _ _), ← swap_naturality,
              whiskerLeft_comp_assoc, coevFirst_naturality_assoc]
            rw [reassoc_of% evFirst_coevFirst (nest obj L₃)]
          rw [key]
          exact .exchange (B.isExchange.comp (B₂.isExchange.cons a))
            (IsMatching.ev (by simpa using hins L₃ (𝟙 _) (.id _)))

include hz hturn in
/-- A matching stays one when a pair is inserted anywhere. -/
theorem IsMatching.insert {L' : List O} {g : nest obj L' ⟶ 𝟙_ C} (h : IsMatching obj e c g)
    (L : List O) {π : nest obj (a :: b :: L) ⟶ nest obj L'} (hπ : IsExchange obj π) :
    IsMatching obj e c (coevFirst c (nest obj L) ≫ π ≫ g) := by
  induction h generalizing L with
  | nil => simpa using hπ.length_eq
  | circle _ ih => simpa only [Category.assoc] using (ih L hπ).circle
  | exchange hp _ ih => simpa only [Category.assoc] using ih L (hπ.comp hp)
  | @ev L'' g hg ih =>
    obtain ⟨L₀, B₁, π₁, hπ₁, rfl⟩ := hπ.factor
    obtain ⟨L₁, B₂, π₂, hπ₂, rfl⟩ := hπ₁.factor
    simp only [whiskerLeft_comp, Category.assoc, evFirst_naturality_assoc]
    exact isMatching_coev_pull_pull_ev hz hturn B₁ B₂ (hg.exchange hπ₂) fun L' π hπ' => by
      simpa only [Category.assoc] using ih L' (hπ'.comp hπ₂)

/-- A letter may be put in front of a composite. -/
theorem IsComposite.cons (x : O) {L L' : List O} {p : nest obj L ⟶ nest obj L'}
    (h : IsComposite obj e c p) :
    IsComposite obj e c (L := x :: L) (L' := x :: L') (obj x ◁ p) := by
  induction h with
  | exchange hp => exact .exchange (hp.cons x)
  | comp _ _ ihp ihq => rw [whiskerLeft_comp]; exact ihp.comp ihq
  | ev L =>
    rw [whiskerLeft_evFirst]
    exact (IsComposite.exchange (.swap x a (b :: L))).comp
      ((IsComposite.exchange ((IsExchange.swap x b L).cons a)).comp (.ev (x :: L)))
  | coev L =>
    rw [whiskerLeft_coevFirst]
    exact (IsComposite.coev (x :: L)).comp
      ((IsComposite.exchange ((IsExchange.swap b x L).cons a)).comp
        (.exchange (.swap a x (b :: L))))

include hz hturn in
/-- A composite followed by a matching is a matching. -/
theorem IsComposite.isMatching {L L' : List O} {p : nest obj L ⟶ nest obj L'}
    (h : IsComposite obj e c p) {g : nest obj L' ⟶ 𝟙_ C} (hg : IsMatching obj e c g) :
    IsMatching obj e c (p ≫ g) := by
  induction h with
  | exchange hp => exact hg.exchange hp
  | ev L => exact hg.ev
  | coev L => simpa using hg.insert hz hturn L (.id _)
  | comp _ _ ihp ihq => rw [Category.assoc]; exact ihp (ihq hg)

include hz hturn in
/-- A composite of elbows and exchanges from the empty product to itself is a power of the
circle. -/
theorem IsComposite.exists_eq_pow {p : nest obj [] ⟶ nest obj []}
    (h : IsComposite obj e c p) : ∃ n : ℕ, p = End.of (c ≫ e) ^ n := by
  obtain ⟨n, hn⟩ := (h.isMatching hz hturn .nil).exists_eq_pow rfl
  exact ⟨n, by simpa using hn⟩

end Canon.MonoidalElbows
