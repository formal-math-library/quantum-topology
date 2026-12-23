/-
The operator of the crossing of two bundles of strands.
-/
import Canon.Lemmas.QuantumInvariant.TorusKnot.BlockCrossing
import Canon.Lemmas.QuantumInvariant.TypeACabling.SkeinOperator
import Canon.Lemmas.Braid.BlockCrossing

/-!
# The operator of the crossing of two bundles of strands

Two adjacent bundles of `a` and `b` strands that begin at the slot `o` cross by the braid
`blockProd (shift o σ) b a`.  Its operator on the tensor power is the operator
`QuantumInvariant.bundleCross c a b` that carries the first bundle past the second, on the slots
`o, …, o + a + b - 1` (`QuantumInvariant.braidOp_blockProd`).
-/

namespace QuantumInvariant

open IsLinkValue SiteMatrix ArtinFamily

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

section Embed

variable {κ κ' κ'' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
  [Fintype κ''] [DecidableEq κ'']

omit [DecidableEq κ] [Fintype ι] in
/-- The operator on some sites of an operator on some of these sites. -/
theorem embedOp_embedOp {φ : κ → κ'} {ψ : κ' → κ''} (hψ : Function.Injective ψ)
    (A : Matrix (κ → ι) (κ → ι) K) : embedOp ψ (embedOp φ A) = embedOp (ψ ∘ φ) A := by
  ext f g
  simp only [embedOp_apply]
  by_cases h : ∀ j, (∀ a, (ψ ∘ φ) a ≠ j) → f j = g j
  · rw [if_pos h, if_pos fun j hj => h j fun a => hj (φ a),
      if_pos (show ∀ l, (∀ a, φ a ≠ l) → (f ∘ ψ) l = (g ∘ ψ) l from
        fun l hl => h (ψ l) fun a e => hl a (hψ e))]
    rfl
  · rw [if_neg h]
    by_cases h1 : ∀ j, (∀ b, ψ b ≠ j) → f j = g j
    · rw [if_pos h1, if_neg]
      intro h2
      refine h fun j hj => ?_
      by_cases hb : ∃ b, ψ b = j
      · obtain ⟨b, rfl⟩ := hb
        exact h2 b fun a e => hj a (congrArg ψ e)
      · exact h1 j fun b e => hb ⟨b, e⟩
    · rw [if_neg h1]

omit [Fintype ι] in
/-- The operator on all sites. -/
theorem embedOp_id (A : Matrix (κ → ι) (κ → ι) K) : embedOp id A = A := by
  ext f g
  rw [embedOp_apply, if_pos fun j hj => absurd rfl (hj j)]
  rfl

omit [Fintype ι] in
/-- An operator on all but the last factor is the operator on the corresponding sites. -/
theorem extend_eq_embedOp {m : ℕ} (X : Matrix (Fin m → ι) (Fin m → ι) K) :
    extend X = embedOp Fin.castSucc X := by
  ext f g
  rw [extend_apply, embedOp_apply]
  have hiff : (∀ j, (∀ a : Fin m, a.castSucc ≠ j) → f j = g j) ↔
      f (Fin.last m) = g (Fin.last m) := by
    refine ⟨fun h => h _ fun a => (Fin.castSucc_lt_last a).ne, fun h j hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact h
    | cast a => exact absurd rfl (hj a)
  simp only [hiff]
  rfl

/-- The operator on some sites as a homomorphism of monoids. -/
def embedHom {φ : κ → κ'} (hφ : Function.Injective φ) :
    Matrix (κ → ι) (κ → ι) K →* Matrix (κ' → ι) (κ' → ι) K where
  toFun := embedOp φ
  map_one' := embedOp_one φ
  map_mul' := embedOp_mul hφ

end Embed

/-- The operator that carries a bundle of `a` factors past a bundle of `b` factors. -/
def bundleCross (c : Matrix (ι × ι) (ι × ι) K) :
    (a b : ℕ) → Matrix (Fin (a + b) → ι) (Fin (a + b) → ι) K
  | 0, _ => 1
  | p + 1, b => carryOp c p b

variable (c : Matrix (ι × ι) (ι × ι) K) (hc : IsUnit c.det)
  (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
    siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)

/-- The operator of a member of the family of Artin generators. -/
theorem braidOp_σNat (M k : ℕ) :
    (braidOp c hc hybe M (Braid.BraidGroup.σNat M k)).unop = siteNat c M k := by
  by_cases h : k < M - 1
  · rw [Braid.BraidGroup.σNat_of_lt h, braidOp_σ, MulOpposite.unop_op, siteNat_eq_siteOp c h]
  · rw [Braid.BraidGroup.σNat, dif_neg h, map_one, MulOpposite.unop_one, siteNat,
      dif_neg (by omega)]

/-- The operator of a descending product of generators is the ascending product of their
operators. -/
theorem braidOp_descProd (M o : ℕ) : ∀ k : ℕ,
    (braidOp c hc hybe M (descProd (shift o (Braid.BraidGroup.σNat M)) k)).unop =
      Garside.ascProd (fun i => siteNat c M (o + i)) k
  | 0 => by simp [Garside.ascProd_zero]
  | k + 1 => by
    rw [descProd_succ, map_mul, MulOpposite.unop_mul, braidOp_descProd M o k,
      Garside.ascProd_succ, shift_apply, braidOp_σNat]

/-- **The operator of the crossing of two bundles.** -/
theorem braidOp_blockProd {M o a : ℕ} : ∀ {b : ℕ} (φ : Fin (a + b) → Fin M),
    (∀ i, (φ i).val = o + i.val) →
    (braidOp c hc hybe M (blockProd (shift o (Braid.BraidGroup.σNat M)) b a)).unop =
      embedOp φ (bundleCross c a b) := by
  cases a with
  | zero =>
    intro b φ _
    rw [blockProd_zero_right, map_one, MulOpposite.unop_one, bundleCross, embedOp_one]
  | succ p =>
    intro b
    induction b with
    | zero =>
      intro φ _
      rw [blockProd_zero_left, map_one, MulOpposite.unop_one, bundleCross, carryOp, embedOp_one]
    | succ j ih =>
      intro φ hφ
      have hinj : Function.Injective φ := fun i l h => Fin.ext (by
        have h1 := congrArg Fin.val h
        rw [hφ, hφ] at h1
        omega)
      rw [blockProd_succ_left, map_mul, MulOpposite.unop_mul,
        ih (φ ∘ Fin.castSucc) (fun i => hφ i.castSucc), shift_shift, braidOp_descProd,
        bundleCross, bundleCross, carryOp, embedOp_mul hinj, extend_eq_embedOp,
        embedOp_embedOp hinj]
      congr 1
      show _ = embedHom hinj _
      rw [map_ascProd]
      refine ascProd_congr fun i hi => ?_
      have h2 := (φ ⟨j + i + 1, by omega⟩).isLt
      rw [hφ] at h2
      show _ = embedOp φ _
      rw [siteNat_of_lt c (show j + i + 1 < p + 1 + j + 1 by omega), embedOp_pair hinj,
        siteNat_of_lt c (show o + j + i + 1 < M by simp only at h2; omega)]
      congr 1 <;> exact Fin.ext (by simp only [hφ]; omega)

/-- Every braid is the braid of a word, so its operator commutes with whatever the operators of
the words commute with. -/
theorem exists_wordOp_eq_braidOp {M : ℕ} (β : Braid.BraidGroup M) :
    ∃ w : List (Fin (M - 1) × Bool), (braidOp c hc hybe M β).unop = wordOp c w := by
  obtain ⟨u, rfl⟩ := Braid.BraidGroup.mk_surjective M β
  obtain ⟨w, rfl⟩ := Quot.exists_rep u
  exact ⟨w, congrArg MulOpposite.unop (braidOp_mk c hc hybe w)⟩

end QuantumInvariant
