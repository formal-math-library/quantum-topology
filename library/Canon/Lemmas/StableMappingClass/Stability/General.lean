/-
The general homological stability theorem for a tower of groups.
-/
import Canon.Lemmas.StableMappingClass.Stability.Step

/-!
# Homological stability for a tower of groups

Groups `G 0 → G 1 → ⋯` act on complexes of lists with standard faces whose stabilisers are the
smaller groups.  If the complexes are exact in a range that grows with `N`, the maps
`H_q(G n) → H_q(G (n + 1))` are bijective for `n` large against `q`.
-/

open CategoryTheory groupHomology Finsupp

noncomputable section

namespace StableMappingClass.GroupStability

/-- A tower of groups acting on complexes of lists with standard faces. -/
structure StabilityTower (G : ℕ → Type) [∀ n, Group (G n)] (X : ℕ → Type)
    [∀ n, MulAction (G n) (X n)] where
  /-- The inclusions of the tower. -/
  incl : ∀ {a b}, a ≤ b → G a →* G b
  incl_trans : ∀ {a b c} (hab : a ≤ b) (hbc : b ≤ c),
    (incl hbc).comp (incl hab) = incl (hab.trans hbc)
  incl_injective : ∀ {a b} (h : a ≤ b), Function.Injective (incl h)
  /-- The complexes. -/
  complex : ∀ N, ListComplex (G N) (X N)
  /-- The standard faces. -/
  base : ∀ N k, k ≤ N → (complex N).Face k
  transitive : ∀ N k (hk : k ≤ N) (w : (complex N).Face k), ∃ g : G N, g • base N k hk = w
  smul_base : ∀ N k (hk : k ≤ N) l, incl (Nat.sub_le N k) l • base N k hk = base N k hk
  mem_range : ∀ N k (hk : k ≤ N) g, g • base N k hk = base N k hk →
    g ∈ (incl (Nat.sub_le N k)).range
  face_eq : ∀ N k (hk : k + 1 ≤ N) (i : Fin (k + 1)), ∃ h : G N,
    (∀ l, Commute h (incl (Nat.sub_le N (k + 1)) l)) ∧
      h • base N k (by omega) = (complex N).face i (base N (k + 1) hk)

namespace StabilityTower

variable {G : ℕ → Type} [∀ n, Group (G n)] {X : ℕ → Type} [∀ n, MulAction (G n) (X n)]
  (T : StabilityTower G X)

/-- The standard faces at stage `N` with at most `m` entries. -/
def standardFaces (N m : ℕ) (hm : m ≤ N) :
    StandardFaces (T.complex N) (fun k => G (N - k)) m where
  incl k := T.incl (Nat.sub_le N k)
  down k := T.incl (show N - (k + 1) ≤ N - k by omega)
  base k hk := T.base N k (hk.trans hm)
  incl_comp_down _ _ := T.incl_trans _ _
  incl_injective _ _ := T.incl_injective _
  smul_base k hk := T.smul_base N k (hk.trans hm)
  mem_range k hk := T.mem_range N k (hk.trans hm)
  transitive k hk := T.transitive N k (hk.trans hm)
  face_eq k hk i := T.face_eq N k (hk.trans hm) i

/-- **Homological stability.**  If in the stages `N ≥ f q` the complexes have reduced homology
zero in degrees up to `q`, then `H_q(G n) → H_q(G (n + 1))` is bijective for `f q ≤ n`. -/
theorem bijective_trivialMap_incl (f : ℕ → ℕ) (hf0 : ∀ q, q + 2 ≤ f q)
    (hf : ∀ j q, j < q → f j + (q + 2 - j) ≤ f q)
    (hexact : ∀ q N, f q ≤ N → ∀ k, k ≤ q →
      ∀ z ∈ supported ℤ ℤ ((T.complex N).faces (k + 1)), Acyclic.bd z = 0 →
        ∃ y ∈ supported ℤ ℤ ((T.complex N).faces (k + 2)), Acyclic.bd y = z) :
    ∀ q n, f q ≤ n → Function.Bijective (trivialMap (T.incl n.le_succ) q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro n hn
    have hlow : ∀ a b (h : a ≤ b) j, b = a + 1 → j < q → f j ≤ a →
        Function.Bijective (trivialMap (T.incl h) j) := by
      rintro a b h j rfl hj hfa
      exact ih j hj a hfa
    have h0 := hf0 q
    exact (T.standardFaces (n + 1) (q + 3) (by omega)).bijective_trivialMap_down le_rfl
      (hexact q (n + 1) (by omega)) fun j k hj _ h2 hjk => by
        have hfj := hf j q hj
        exact hlow _ _ _ j (by omega) hj (by omega)

end StabilityTower

end StableMappingClass.GroupStability
