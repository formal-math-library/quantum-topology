import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.JonesWenzlTrace
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.SplittingFamily
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StandardModule
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.TensorIdeal

/-!
# Negligible morphisms at a root of unity

Suppose the Chebyshev values `S j δ` are non-zero for `j < N` and `S N δ = 0`. Then the Jones–Wenzl
idempotent on `N` strands is negligible, every identity is a combination of maps through the
idempotents on fewer than `N` strands up to maps in any ideal that contains the idempotent on `N`
strands next to further strands, and a negligible morphism lies in every such ideal.
-/

noncomputable section

namespace Canon.TL

open CategoryTheory Polynomial

section Ring

variable {R : Type*} [CommRing R] {δ : R}

/-- The members of Wenzl's sequence are congruent to `1` modulo the ideal of the generators. -/
theorem one_sub_wenzlSeq_mem {l k : ℕ} (hk : k ≤ l) :
    1 - wenzlSeq δ l k ∈ TwoSidedIdeal.span (Set.range (e δ (n := l))) := by
  cases k with
  | zero => simp [wenzlSeq]
  | succ k =>
    exact TemperleyLieb.one_sub_mem_of_recursion (N := l - 1) (e := eNat δ l)
      (f := wenzlSeq δ l)
      (fun i hi => by
        rw [eNat_of_lt hi]
        exact TwoSidedIdeal.subset_span ⟨_, rfl⟩)
      rfl (fun k => (Chebyshev.S R k).eval δ * Ring.inverse ((Chebyshev.S R (k + 1 : ℕ)).eval δ))
      (fun k _ => rfl) k (by omega)

/-- Wenzl's sequence stops as the idempotent next to vertical strands. -/
theorem wenzlSeq_eq_tensorHom_id (N : ℕ) : ∀ r,
    (wenzlSeq δ (N + r) N).asHom = tensorHom δ (jonesWenzl δ N).asHom (𝟙 (TLCat.of δ r))
  | 0 => (tensorHom_id_zero _).symm
  | r + 1 => by
    rw [tensorHom_id_succ, ← wenzlSeq_eq_tensorHom_id N r,
      tensorHom_wenzlSeq_id_one N (Nat.le_add_right N r)]
    rfl

end Ring

section Field

variable {k : Type*} [Field k] {δ : k} {N : ℕ}

/-- The combinations of maps through the Jones–Wenzl idempotents on fewer than `N` strands. -/
def throughJonesWenzl (δ : k) (N n m : ℕ) : Submodule k (TLCat.of δ n ⟶ TLCat.of δ m) :=
  Submodule.span k {x | ∃ i < N, ∃ (v : TLCat.of δ n ⟶ TLCat.of δ i)
    (u : TLCat.of δ i ⟶ TLCat.of δ m), x = v ≫ (jonesWenzl δ i).asHom ≫ u}

/-- The morphisms through the Jones–Wenzl idempotent are closed under composition on both sides. -/
theorem comp_comp_mem_throughJonesWenzl {n p q m : ℕ} (a : TLCat.of δ n ⟶ TLCat.of δ p)
    (b : TLCat.of δ q ⟶ TLCat.of δ m) {x : TLCat.of δ p ⟶ TLCat.of δ q}
    (hx : x ∈ throughJonesWenzl δ N p q) : a ≫ x ≫ b ∈ throughJonesWenzl δ N n m := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, hi, v, u, rfl⟩ := h
    exact Submodule.subset_span ⟨i, hi, a ≫ v, u ≫ b, by simp⟩
  | zero => rw [Limits.zero_comp, Limits.comp_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [Preadditive.add_comp, Preadditive.comp_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [Linear.smul_comp, Linear.comp_smul]; exact Submodule.smul_mem _ r hx

variable (hu : ∀ j : ℕ, 1 ≤ j → j < N → (Chebyshev.S k j).eval δ ≠ 0)
include hu

/-- Up to the bound, the recursively defined elements are Jones–Wenzl idempotents. -/
theorem isJonesWenzl_jonesWenzl_of_le {i : ℕ} (hi : i ≤ N) : IsJonesWenzl (jonesWenzl δ i) :=
  isJonesWenzl_jonesWenzl fun j h1 h2 => (hu j h1 (by omega)).isUnit

/-- The trace of the idempotent on `i < N` strands is non-zero. -/
theorem closureTrace_jonesWenzl_ne_zero {i : ℕ} (hi : i < N) :
    closureTrace (jonesWenzl δ i).asHom ≠ 0 := by
  rw [closureTrace_jonesWenzl i fun j h1 h2 => (hu j h1 (by omega)).isUnit]
  cases i with
  | zero => simp
  | succ i => exact hu _ (by omega) hi

/-- The idempotent on `N` strands is negligible when `S N δ` vanishes. -/
theorem isNegligible_jonesWenzl (h0 : (Chebyshev.S k N).eval δ = 0) :
    IsNegligible (jonesWenzl δ N).asHom := fun g => by
  have hc := (isJonesWenzl_jonesWenzl_of_le hu le_rfl).isInternalClasp.mul_eq (End.of g)
  have hg : g ≫ (jonesWenzl δ N).asHom = idCoeff (End.of g) • (jonesWenzl δ N).asHom := hc
  rw [hg, map_smul, closureTrace_jonesWenzl N fun j h1 h2 => (hu j h1 h2).isUnit, h0, smul_zero]

/-- Morphisms between idempotents on different numbers of strands below `N` vanish. -/
theorem jonesWenzl_comp_comp_eq_zero {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j)
    (g : TLCat.of δ i ⟶ TLCat.of δ j) :
    (jonesWenzl δ i).asHom ≫ g ≫ (jonesWenzl δ j).asHom = 0 :=
  (isSplitFamily_jonesWenzlFamily (n := N - 1) fun l h1 h2 => (hu l h1 (by omega)).isUnit).orth
    ⟨i, by omega⟩ ⟨j, by omega⟩ (fun e => hij (congrArg Fin.val e)) g

/-- The endomorphisms of an idempotent below `N` are scalars. -/
theorem exists_jonesWenzl_comp_comp_eq_smul {i : ℕ} (hi : i < N)
    (g : TLCat.of δ i ⟶ TLCat.of δ i) :
    ∃ a : k, (jonesWenzl δ i).asHom ≫ g ≫ (jonesWenzl δ i).asHom = a • (jonesWenzl δ i).asHom :=
  (isSplitFamily_jonesWenzlFamily (n := N - 1) fun l h1 h2 => (hu l h1 (by omega)).isUnit).scalar
    ⟨i, by omega⟩ g

/-- A negligible morphism between idempotents below `N` vanishes. -/
theorem jonesWenzl_comp_comp_eq_zero_of_isNegligible {i j : ℕ} (hi : i < N) (hj : j < N)
    {g : TLCat.of δ i ⟶ TLCat.of δ j} (hg : IsNegligible g) :
    (jonesWenzl δ i).asHom ≫ g ≫ (jonesWenzl δ j).asHom = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨a, ha⟩ := exists_jonesWenzl_comp_comp_eq_smul hu hi g
    have h := ((hg.comp_right (jonesWenzl δ i).asHom).comp_left (jonesWenzl δ i).asHom) (𝟙 _)
    rw [ha, Category.id_comp, map_smul, smul_eq_mul, mul_eq_zero] at h
    rw [ha, h.resolve_right (closureTrace_jonesWenzl_ne_zero hu hi), zero_smul]
  · exact jonesWenzl_comp_comp_eq_zero hu hi hj hij g

/-- An identity is a combination of maps through the idempotents below `N`, up to a member of any
family of subspaces that is closed under composition and contains the idempotent on `N` strands
next to further strands, as far as the strands of the identity go. -/
theorem id_mem_throughJonesWenzl_sup (P : ∀ n m, Submodule k (TLCat.of δ n ⟶ TLCat.of δ m))
    (hP : ∀ (n p q m : ℕ) (a : TLCat.of δ n ⟶ TLCat.of δ p) (b : TLCat.of δ q ⟶ TLCat.of δ m)
      (x : TLCat.of δ p ⟶ TLCat.of δ q), x ∈ P p q → a ≫ x ≫ b ∈ P n m)
    {l : ℕ} (hN : ∀ r, N + r ≤ l → (wenzlSeq δ (N + r) N).asHom ∈ P (N + r) (N + r)) :
    𝟙 (TLCat.of δ l) ∈ throughJonesWenzl δ N l l ⊔ P l l := by
  refine id_mem_of_exists_one_sub_mem (n := l) (fun l => throughJonesWenzl δ N l l ⊔ P l l)
    (fun l p a b x hx => ?_) (fun p hl => ?_) l le_rfl
  · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [Preadditive.add_comp, Preadditive.comp_add]
    exact Submodule.add_mem_sup (comp_comp_mem_throughJonesWenzl a b hy) (hP _ _ _ _ a b z hz)
  · rcases lt_or_ge p N with hp | hp
    · exact ⟨jonesWenzl δ p, (isJonesWenzl_jonesWenzl_of_le hu hp.le).one_sub_mem,
        Submodule.mem_sup_left (Submodule.subset_span ⟨p, hp, 𝟙 _, 𝟙 _, by simp⟩)⟩
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
      exact ⟨wenzlSeq δ (N + r) N, one_sub_wenzlSeq_mem hp, Submodule.mem_sup_right (hN r hl)⟩

/-- A negligible morphism lies in every family of subspaces that is closed under composition and
contains the idempotent on `N` strands next to further strands, as far as the ends of the morphism
go. -/
theorem mem_of_isNegligible (P : ∀ n m, Submodule k (TLCat.of δ n ⟶ TLCat.of δ m))
    (hP : ∀ (n p q m : ℕ) (a : TLCat.of δ n ⟶ TLCat.of δ p) (b : TLCat.of δ q ⟶ TLCat.of δ m)
      (x : TLCat.of δ p ⟶ TLCat.of δ q), x ∈ P p q → a ≫ x ≫ b ∈ P n m)
    {n m : ℕ} (hN : ∀ r, N + r ≤ max n m → (wenzlSeq δ (N + r) N).asHom ∈ P (N + r) (N + r))
    {a : TLCat.of δ n ⟶ TLCat.of δ m} (ha : IsNegligible a) : a ∈ P n m := by
  obtain ⟨x, hx, p, hp, hxp⟩ := Submodule.mem_sup.1 (id_mem_throughJonesWenzl_sup hu P hP (l := n)
      fun r hr => hN r (hr.trans (le_max_left n m)))
  obtain ⟨y, hy, q, hq, hyq⟩ := Submodule.mem_sup.1 (id_mem_throughJonesWenzl_sup hu P hP (l := m)
      fun r hr => hN r (hr.trans (le_max_right n m)))
  have hxay : x ≫ a ≫ y = 0 := by
    suffices ∀ x ∈ throughJonesWenzl δ N n n, ∀ y ∈ throughJonesWenzl δ N m m,
        x ≫ a ≫ y = 0 from this x hx y hy
    clear! x y
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i, hi, v, u, rfl⟩ := h
      induction hy using Submodule.span_induction with
      | mem y h =>
        obtain ⟨j, hj, v', u', rfl⟩ := h
        have h0 := jonesWenzl_comp_comp_eq_zero_of_isNegligible hu hi hj
          ((ha.comp_left u).comp_right v')
        simp only [Category.assoc] at h0 ⊢
        rw [reassoc_of% h0]
        simp
      | zero => simp
      | add y y' _ _ h h' => simp only [Preadditive.comp_add, h, h', add_zero]
      | smul r y _ h => simp only [Linear.comp_smul, h, smul_zero]
    | zero => simp
    | add x x' _ _ h h' => rw [Preadditive.add_comp, h, h', add_zero]
    | smul r x _ h => rw [Linear.smul_comp, h, smul_zero]
  have h1 : a = p ≫ a + x ≫ a ≫ q := by
    calc a = (x + p) ≫ a ≫ (y + q) := by rw [hxp, hyq, Category.id_comp, Category.comp_id]
      _ = p ≫ a ≫ (y + q) + (x ≫ a ≫ y + x ≫ a ≫ q) := by
        simp only [Preadditive.add_comp, Preadditive.comp_add]
        abel
      _ = p ≫ a + x ≫ a ≫ q := by rw [hxay, zero_add, hyq, Category.comp_id]
  rw [h1]
  refine Submodule.add_mem _ ?_ ?_
  · simpa using hP _ _ _ _ (𝟙 _) a p hp
  · simpa using hP _ _ _ _ (x ≫ a) (𝟙 _) q hq

/-- The idempotents below `N` split the category modulo negligible morphisms. -/
theorem isSplittingIdempotents_jonesWenzl (h0 : (Chebyshev.S k N).eval δ = 0) :
    IsSplittingIdempotents fun i : Fin N => jonesWenzl δ (i : ℕ) where
  orth i j hij x := jonesWenzl_comp_comp_eq_zero hu i.isLt j.isLt (Fin.val_injective.ne hij) x
  scalar i x := exists_jonesWenzl_comp_comp_eq_smul hu i.isLt x
  not_negligible i h := closureTrace_jonesWenzl_ne_zero hu i.isLt (by
    have h' := h (𝟙 _)
    rwa [Category.id_comp] at h')
  id_mem_span l := by
    have h := id_mem_throughJonesWenzl_sup hu
      (fun n m => Submodule.span k {x : TLCat.of δ n ⟶ TLCat.of δ m | IsNegligible x})
      (fun n p q m a b x hx => Submodule.subset_span
        (((isNegligible_of_mem_span hx).comp_right b).comp_left a))
      (l := l) (fun r _ => Submodule.subset_span (show IsNegligible _ by
        rw [wenzlSeq_eq_tensorHom_id]
        exact (isNegligible_jonesWenzl hu h0).tensorHom_id r))
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 h
    refine Submodule.mem_sup.2 ⟨x, Submodule.span_mono ?_ hx, y, hy, hxy⟩
    rintro x ⟨i, hi, v, u, rfl⟩
    exact ⟨⟨i, hi⟩, v, u, rfl⟩

end Field

end Canon.TL
