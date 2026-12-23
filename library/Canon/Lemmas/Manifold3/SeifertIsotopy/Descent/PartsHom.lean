/-
The free product of the groups of the tori of the two parts, read on curves of the level.
-/
import Canon.Lemmas.FundamentalGroup.CutCocycle
import Canon.Lemmas.GroupTheory.FreeProductCyclicLength
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.CircleCuts
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PartPieces
import Canon.Lemmas.Surface.NormalCurve

/-!
# The group of the two part tori

Maps of the two parts of the level to the torus that are `1` on the dividing circle give a
cocycle on the paths of the level with values in the free product of two groups `ℤ × ℤ`: a piece
is the letter of its two turns. Freely homotopic loops have conjugate values, so a loop cut into
non-trivial pieces, in the parts in turn, is no longer than any product of letters that is
conjugate to its value.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_partsCocycle`
* `VanKampen.IsCocycleOn.isConj_of_loopHomotopic`
* `Manifold3.SeifertIsotopy.LevelFrame.cuts_le_length`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open Monoid (CoprodI)
open scoped unitInterval Real

noncomputable section

namespace VanKampen

variable {X H : Type*} [TopologicalSpace X] [Group H]

/-- The values of a cocycle on freely homotopic loops are conjugate. -/
theorem IsCocycleOn.isConj_of_loopHomotopic {Φ : ∀ a b : X, Path a b → H}
    (hΦ : IsCocycleOn univ Φ) {γ γ' : C(ℝ, X)} (h : Surface.LoopHomotopic γ γ') :
    IsConj (Φ _ _ ((Path.segment (0 : ℝ) 1).map γ.continuous))
      (Φ _ _ ((Path.segment (0 : ℝ) 1).map γ'.continuous)) := by
  obtain ⟨F, hF, h0, h1, hper⟩ := h
  set k : C(ℝ × ℝ, X) := ⟨F, hF⟩
  set bottom := (Path.segment ((0 : ℝ), (0 : ℝ)) (1, 0)).map k.continuous
  set top := (Path.segment ((0 : ℝ), (1 : ℝ)) (1, 1)).map k.continuous
  have hsq := hΦ.map_eq k (fun _ => mem_univ _)
    ((Path.segment ((0 : ℝ), (0 : ℝ)) (0, 1)).trans (Path.segment (0, 1) (1, 1)))
    ((Path.segment ((0 : ℝ), (0 : ℝ)) (1, 0)).trans (Path.segment (1, 0) (1, 1)))
  rw [hΦ.map_trans k fun _ => mem_univ _, hΦ.map_trans k fun _ => mem_univ _] at hsq
  have hside : Φ _ _ top = Φ _ _ bottom := congr_of_forall_eq Φ _ _ fun r => by
    simp [top, bottom, k, AffineMap.lineMap_apply_module]
    simpa using hper r 0
  rw [congr_of_forall_eq Φ ((Path.segment (0 : ℝ) 1).map γ.continuous)
      ((Path.segment ((0 : ℝ), (0 : ℝ)) (0, 1)).map k.continuous) fun r => by
        simp [k, AffineMap.lineMap_apply_module, h0],
    congr_of_forall_eq Φ ((Path.segment (0 : ℝ) 1).map γ'.continuous)
      ((Path.segment ((1 : ℝ), (0 : ℝ)) (1, 1)).map k.continuous) fun r => by
        simp [k, AffineMap.lineMap_apply_module, h1], isConj_iff]
  refine ⟨(Φ _ _ bottom)⁻¹, ?_⟩
  rw [inv_inv]
  conv_lhs => arg 2; rw [← hside]
  rw [mul_assoc, hsq, inv_mul_cancel_left]

end VanKampen

namespace Manifold3.SeifertIsotopy

/-- The free product of the groups of the part tori. -/
abbrev PartsGroup : Type :=
  CoprodI fun _ : Fin 3 => Multiplicative (ℤ × ℤ)

/-- The letter of the two turns `v` in the torus of the part `i`. -/
def partLetter (i : Fin 3) (v : ℤ × ℤ) : PartsGroup :=
  CoprodI.of (i := i) (Multiplicative.ofAdd v)

theorem partLetter_zero (i : Fin 3) : partLetter i 0 = 1 :=
  map_one _

theorem partLetter_add (i : Fin 3) (v w : ℤ × ℤ) :
    partLetter i (v + w) = partLetter i v * partLetter i w :=
  map_mul _ _ _

theorem partLetter_zpow (i : Fin 3) (v : ℤ × ℤ) (n : ℤ) :
    partLetter i v ^ n = partLetter i (n • v) :=
  (map_zpow _ _ _).symm

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (F : LevelFrame L A A' D D' α β)

/-- Two turns of the path `p` in the torus of the part `i`. -/
def HasPartTurns (G : Fin 3 → M → Circle × Circle) (i : Fin 3) {a b : L} (p : Path a b)
    (v : ℤ × ℤ) : Prop :=
  (a : M) ∈ D' ∧ (b : M) ∈ D' ∧ (∀ r, (p r : M) ∈ F.part i) ∧
    ∃ θ θ' : I → ℝ, Continuous θ ∧ Continuous θ' ∧ θ 1 - θ 0 = v.1 ∧ θ' 1 - θ' 0 = v.2 ∧
      ∀ r, G i (p r) = (Circle.exp (2 * π * θ r), Circle.exp (2 * π * θ' r))

/-- **The cocycle of the part tori.** -/
theorem exists_partsCocycle (G : Fin 3 → M → Circle × Circle)
    (hG : ∀ i, i ≠ 0 → ContinuousOn (G i) (F.part i ∩ L))
    (hG1 : ∀ i, i ≠ 0 → ∀ x ∈ F.part i ∩ L, x ∈ D' → G i x = 1) :
    ∃ Φ : ∀ a b : L, Path a b → PartsGroup, VanKampen.IsCocycleOn univ Φ ∧
      ∀ i, i ≠ 0 → ∀ {a b : L} (p : Path a b) (v : ℤ × ℤ),
        F.HasPartTurns G i p v → Φ _ _ p = partLetter i v := by
  have hc : ∀ i : Fin 3, Commute (partLetter i (1, 0)) (partLetter i (0, 1)) := fun i => by
    rw [Commute, SemiconjBy, ← partLetter_add, ← partLetter_add, add_comm]
  have hsub : ∀ i, i ≠ 0 → MapsTo (Subtype.val : L → M) (Subtype.val ⁻¹' F.part i)
      (F.part i ∩ L) := fun i _ x hx => ⟨hx, x.2⟩
  have hD : ∀ {x : L}, (x : M) ∈ D' ↔
      x ∈ (Subtype.val ⁻¹' F.part 1 : Set L) ∩ Subtype.val ⁻¹' F.part 2 := fun {x} => by
    rw [← preimage_inter, F.inter_part]
    exact ⟨fun h => ⟨(F.level_subset x.2).2, h⟩, fun h => h.2⟩
  obtain ⟨Φ, hΦ, hval⟩ := VanKampen.exists_isCocycleOn_pieces_prod
    (P := (Subtype.val : L → M) ⁻¹' F.part 1) (Q := Subtype.val ⁻¹' F.part 2)
    (W := G 1 ∘ Subtype.val) (W' := G 2 ∘ Subtype.val)
    ((F.isClosed_part 1 (by decide)).preimage continuous_subtype_val)
    ((F.isClosed_part 2 (by decide)).preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => F.union_part.ge (F.level_subset x.2).2)
    ((hG 1 (by decide)).comp continuous_subtype_val.continuousOn (hsub 1 (by decide)))
    ((hG 2 (by decide)).comp continuous_subtype_val.continuousOn (hsub 2 (by decide)))
    (fun x hx => hG1 1 (by decide) _ ⟨hx.1, x.2⟩ (hD.2 hx))
    (fun x hx => hG1 2 (by decide) _ ⟨hx.2, x.2⟩ (hD.2 hx)) (hc 1) (hc 2)
  refine ⟨Φ, hΦ, fun i hi a b p v ⟨ha, hb, hp, θ, θ', hθ, hθ', hv, hv', he⟩ => ?_⟩
  obtain ⟨h1, h2⟩ := hval p θ θ' v.1 v.2 hθ hθ' (hD.1 ha) (hD.1 hb) hv hv'
  have key : ∀ l : Fin 3,
      partLetter l (1, 0) ^ v.1 * partLetter l (0, 1) ^ v.2 = partLetter l v := fun l => by
    rw [partLetter_zpow, partLetter_zpow, ← partLetter_add]
    congr 1
    ext <;> simp
  fin_cases i
  · exact absurd rfl hi
  · exact (h1 hp he).trans (key 1)
  · exact (h2 hp he).trans (key 2)

/-- **The length of a loop cut into essential pieces.** If a loop is cut into pieces with non-zero
turns, in the parts in turn, then no fewer letters multiply to a conjugate of its value. -/
theorem cuts_le_length {G : Fin 3 → M → Circle × Circle}
    {Φ : ∀ a b : L, Path a b → PartsGroup} (hΦ : VanKampen.IsCocycleOn univ Φ)
    (hval : ∀ i, i ≠ 0 → ∀ {a b : L} (p : Path a b) (v : ℤ × ℤ),
      F.HasPartTurns G i p v → Φ _ _ p = partLetter i v)
    (e : C(ℝ, L)) {n : ℕ} (hn : 2 ≤ n) (ν : ℕ → ℝ) (hν : ν n = ν 0 + 1) (hper : Periodic e 1)
    (τ : ℕ → Fin 3) (v : ℕ → ℤ × ℤ) (hτ : ∀ p, τ p ≠ 0) (halt : ∀ p, τ p ≠ τ (p + 1))
    (hτn : Periodic τ n) (hvn : Periodic v n) (hv : ∀ p, v p ≠ 0)
    (hpiece : ∀ p < n, F.HasPartTurns G (τ p)
      ((Path.segment (ν p) (ν (p + 1))).map e.continuous) (v p))
    {w : List (Fin 3 × (ℤ × ℤ))}
    (hw : IsConj (Φ _ _ ((Path.segment (0 : ℝ) 1).map e.continuous))
      (w.map fun l => partLetter l.1 l.2).prod) :
    n ≤ w.length := by
  have hshift : IsConj (Φ _ _ ((Path.segment (ν 0) (ν n)).map e.continuous))
      (Φ _ _ ((Path.segment (0 : ℝ) 1).map e.continuous)) := by
    set c : C(ℝ, L) := e.comp ⟨fun t => ν 0 + t, by fun_prop⟩
    rw [VanKampen.congr_of_forall_eq Φ ((Path.segment (ν 0) (ν n)).map e.continuous)
      ((Path.segment (0 : ℝ) 1).map c.continuous) fun r => by
        simp [c, hν, AffineMap.lineMap_apply_module]; congr 1; ring]
    exact hΦ.isConj_of_loopHomotopic
      ⟨fun q : ℝ × ℝ => e ((1 - q.1) * ν 0 + q.2), by fun_prop, fun t => by simp [c],
        fun t => by simp, fun u t => by simp only; rw [← add_assoc]; exact hper _⟩
  rw [← hΦ.prod_segments e ν n, List.map_congr_left fun p hp =>
    hval _ (hτ p) _ _ (hpiece p (List.mem_range.1 hp))] at hshift
  have h := CoprodI.le_length_of_isConj (G := fun _ : Fin 3 => Multiplicative (ℤ × ℤ)) hn
    (fun p => ⟨τ p, Multiplicative.ofAdd (v p)⟩)
    (fun p => by simp only [hτn p, hvn p]) (fun p => halt p) (fun p => by simpa using hv p)
    (L := w.map fun l => ⟨l.1, Multiplicative.ofAdd l.2⟩)
  rw [List.length_map, List.map_map] at h
  exact h (hshift.trans hw)

end LevelFrame

end Manifold3.SeifertIsotopy

end
