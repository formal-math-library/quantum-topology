/-
The parity of the crossings with closed traces.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.SideColour
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.SummandInfinite
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Cover
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.TraceKinds

/-!
# The parity of the crossings with closed traces

On an exact surface a set of traces that is closed under steps has a parity of crossings, constant
on patches.  When the surface is simply connected and the traces are finitely many, the parity
changes along the sides between pieces and arcs as finitely many cells do.

## Main results

* `NormalSurfaces.Haken.Naming.exists_crossingParity`: the parity of the crossings.
* `NormalSurfaces.Haken.Naming.exists_sideWeights`: its changes are those of finitely many cells.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}

/-- Between two regions of a flag a function constant across the traces between is constant. -/
theorem eq_of_forall_trace {α : Type*} {φ : CellFlag x} (F : ℕ → α) {h h' : ℕ}
    (hh : N.IsRegion φ h) (hh' : N.IsRegion φ h')
    (heq : ∀ v, min h h' ≤ v → v < max h h' → N.IsTrace φ v → F v = F (v + 1)) : F h = F h' := by
  have key : ∀ a b, a ≤ b → N.IsRegion φ a → N.IsRegion φ b →
      (∀ v, a ≤ v → v < b → N.IsTrace φ v → F v = F (v + 1)) → F a = F b := by
    intro a b hab ha hb he
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hab ih =>
      obtain ⟨⟨s, hs⟩, -⟩ := ha
      obtain ⟨-, t, ht⟩ := hb
      have htr : N.IsTrace φ b := ⟨⟨s, hs.trans hab⟩, t, ht⟩
      exact (ih htr.isRegion.1 fun v h₁ h₂ => he v h₁ (h₂.trans b.lt_succ_self)).trans
        (he b hab b.lt_succ_self htr)
  rcases le_total h h' with hle | hle
  · exact key h h' hle hh hh' fun v h₁ h₂ =>
      heq v ((min_le_left _ _).trans h₁) (h₂.trans_le (le_max_right _ _))
  · exact (key h' h hle hh' hh fun v h₁ h₂ =>
      heq v ((min_le_right _ _).trans h₁) (h₂.trans_le (le_max_left _ _))).symm

/-- The height of a name is a region. -/
theorem isRegion_flagHeight (N : Naming g hx) (s : Fin 3) (φ : CellFlag x) :
    N.IsRegion φ (flagHeight (N.names s) φ) :=
  ⟨⟨s, le_rfl⟩, s, le_rfl⟩

/-- The regions of finitely many flags are finitely many. -/
theorem finite_regions {T : Set (CellFlag x)} (hT : T.Finite) :
    {p : CellFlag x × ℕ | p.1 ∈ T ∧ N.IsRegion p.1 p.2}.Finite :=
  (hT.biUnion fun φ _ => (Set.finite_Iic (2 * N.total φ)).image (Prod.mk φ)).subset
    fun p hp => Set.mem_biUnion hp.1 ⟨p.2, hp.2.le_total N, rfl⟩

/-- A trace crosses two of the three sides of its flag. -/
private theorem sum_single_crossesKind {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2)
    [∀ k, Decidable (N.CrossesKind k p)] :
    ∑ k, (if N.CrossesKind k p then Finsupp.single p.1 (1 : ZMod 2) else 0) = 0 := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hp
  rw [Fin.sum_univ_three]
  have hab : ¬ ((p.2 < flagHeight N.piece p.1 ↔ p.2 < flagHeight N.arc p.1) ∧
      (p.2 < flagHeight N.piece p.1 ↔ p.2 < flagHeight N.point p.1)) := fun h => by
    have hall : ∀ c, (p.2 < flagHeight N.piece p.1 ↔ p.2 < flagHeight (N.names c) p.1) :=
      fun c => by fin_cases c; exacts [Iff.rfl, h.1, h.2]
    exact absurd (((hall a).symm.trans (hall b)).2 hb) (not_lt.2 ha)
  have h11 : (Finsupp.single p.1 (1 : ZMod 2) + Finsupp.single p.1 1) = 0 := by
    rw [← Finsupp.single_add, CharTwo.add_self_eq_zero, Finsupp.single_zero]
  simp only [crossesKind_apply, CrossesSide]
  split_ifs <;> first
    | (exfalso; omega)
    | simp only [h11, add_zero, zero_add]

/-- The parity of the crossings with finitely many closed traces changes along the sides between
pieces and arcs as finitely many cells do. -/
theorem exists_sideWeights
    (hsc : IsFlipSimplyConnected ![endPerm x, sidePerm x, g.sheetPerm hx])
    {C : Set (CellFlag x × ℕ)} (hC : C.Finite) (htr : ∀ p ∈ C, N.IsTrace p.1 p.2)
    (hstep : ∀ p q, N.TraceStep p q → p ∈ C → q ∈ C) [DecidablePred (· ∈ C)]
    {q : CellFlag x × ℕ → ZMod 2}
    (hq : ∀ φ v, q (φ, v + 1) = q (φ, v) + if (φ, v) ∈ C then 1 else 0) :
    ∃ w₁ w₂ : CellFlag x →₀ ZMod 2, (∀ φ, w₂ φ.endFlip = w₂ φ) ∧ (∀ φ, w₂ φ.sideFlip = w₂ φ) ∧
      (∀ φ, w₁ (g.sheetFlip hx φ) = w₁ φ) ∧
      ∀ φ, q (φ, flagHeight (N.names 0) φ) + q (φ, flagHeight (N.names 1) φ) = w₁ φ + w₂ φ := by
  classical
  let L : Fin 3 → Perm (CellFlag x) := flips g hx
  let s : Finset (Fin 3 × (CellFlag x × ℕ)) :=
    ((Finset.univ : Finset (Fin 3)) ×ˢ hC.toFinset).filter fun i => N.CrossesKind i.1 i.2
  have hmem : ∀ i, i ∈ s ↔ i.2 ∈ C ∧ N.CrossesKind i.1 i.2 := fun i => by simp [s]
  have hLinv : ∀ k, Function.Involutive (L k) := by
    intro k
    fin_cases k
    exacts [(g.isFlagSurface hx).invol₀, (g.isFlagSurface hx).invol₁,
      (g.isFlagSurface hx).invol₂]
  -- every trace crosses two sides
  have heven : ∑ i ∈ s, Finsupp.single i.2.1 (1 : ZMod 2) = 0 := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    exact Finset.sum_eq_zero fun p hp => sum_single_crossesKind (htr p (hC.mem_toFinset.1 hp))
  obtain ⟨w, hw, hwc⟩ := exists_cellWeight_of_even L hLinv hsc s (fun i => i.1) (fun i => i.2.1)
    (fun i => (i.1, N.kindFlip i.1 i.2))
    (fun i hi => by
      obtain ⟨h₁, h₂⟩ := (hmem i).1 hi
      exact (hmem _).2 ⟨hstep _ _ (traceStep_kindFlip h₂) h₁, h₂.kindFlip.1⟩)
    (fun i hi => Prod.ext rfl ((hmem i).1 hi).2.kindFlip.2)
    (fun i hi e => (traceStep_kindFlip ((hmem i).1 hi).2).ne (congrArg Prod.snd e).symm)
    (fun i _ => rfl) (fun i _ => kindFlip_fst i.1 i.2) heven
  -- the count on a side is the change of the parity along it
  refine ⟨w 1, w 2, fun y => hw 2 0 (by decide) y, fun y => hw 2 1 (by decide) y,
    fun y => hw 1 2 (by decide) y, fun y => ?_⟩
  rw [← Finset.sum_pair (f := fun m => w m y) (show (1 : Fin 3) ≠ 2 by decide),
    show ({1, 2} : Finset (Fin 3)) = Finset.univ.erase 0 from by decide]
  suffices H : ∀ k a b, (∀ v, N.CrossesKind k (y, v) ↔
        CrossesSide y (N.names a) (N.names b) v) →
      q (y, flagHeight (N.names a) y) + q (y, flagHeight (N.names b) y) =
        ∑ m ∈ Finset.univ.erase k, w m y from H 0 0 1 fun _ => Iff.rfl
  · intro k a b hk
    let M := 2 * N.total y + 1
    rw [← hwc, ← sum_neighbours_between (fun v => q (y, v)) (m := M)
      (Nat.le_succ_of_le (N.flagHeight_le a y)) (Nat.le_succ_of_le (N.flagHeight_le b y))]
    let G : CellFlag x × ℕ → ZMod 2 := fun p => if p ∈ C ∧ N.CrossesKind k p ∧ p.1 = y then 1 else 0
    have hl : ∀ v ∈ Finset.range M, (if (v < flagHeight (N.names a) y ↔
        v < flagHeight (N.names b) y) then 0 else q (y, v) + q (y, v + 1)) = G (y, v) := by
      intro v _
      rw [hq]
      simp only [G, hk, CrossesSide, and_true]
      split_ifs <;> simp_all [← add_assoc, CharTwo.add_self_eq_zero]
    rw [Finset.sum_congr rfl hl, Finsupp.finsetSum_apply]
    have hr : ∑ i ∈ s, Finsupp.single (i.1, i.2.1) (1 : ZMod 2) (k, y) =
        ∑ p ∈ hC.toFinset, G p := by
      rw [Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_eq_single k (fun j _ hj => by
          split_ifs
          · exact Finsupp.single_eq_of_ne fun e => hj (congrArg Prod.fst e).symm
          · rfl) fun h => absurd (Finset.mem_univ k) h]
      simp only [G, hC.mem_toFinset.1 hp, true_and, Finsupp.single_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    rw [hr]
    have h₁ : ∑ v ∈ Finset.range M, G (y, v) = ∑ p ∈ {y} ×ˢ Finset.range M, G p := by
      rw [Finset.sum_product, Finset.sum_singleton]
    rw [h₁]
    refine Finset.sum_congr_of_eq_on_inter (fun p _ hp => ?_) (fun p hp hp' => ?_) fun p _ _ => rfl
    · exact if_neg fun h => hp (hC.mem_toFinset.2 h.1)
    · refine if_neg fun ⟨_, hc, hy⟩ => hp' (Finset.mem_product.2
        ⟨Finset.mem_singleton.2 hy, Finset.mem_range.2 ?_⟩)
      obtain ⟨φ, v⟩ := p
      obtain rfl : φ = y := hy
      have ha := N.flagHeight_le a φ
      have hb := N.flagHeight_le b φ
      have := (hk v).1 hc
      unfold CrossesSide at this
      show v < 2 * N.total φ + 1
      omega

/-- The parity of the crossings with a set of traces that is closed under steps. -/
theorem exists_crossingParity
    (hsurf : IsExactSurface (endPerm x) (sidePerm x) (g.sheetPerm hx))
    {C : Set (CellFlag x × ℕ)} (hstep : ∀ p q, N.TraceStep p q → p ∈ C → q ∈ C)
    [DecidablePred (· ∈ C)] :
    ∃ q : CellFlag x × ℕ → ZMod 2,
      (∀ φ v, q (φ, v + 1) = q (φ, v) + if (φ, v) ∈ C then 1 else 0) ∧
      (∀ φ v, Surrounds φ N.piece N.arc v → q (φ.endFlip, v) = q (φ, v)) ∧
      (∀ φ v, Surrounds φ N.piece N.point v →
        q (φ.sideFlip, sideHeight φ (N.total φ) v) = q (φ, v)) ∧
      ∀ φ v, Surrounds φ N.arc N.point v → q (g.sheetFlip hx φ, v) = q (φ, v) := by
  let lam : CellFlag x → ℕ → Multiplicative (ZMod 2) := fun φ v =>
    Multiplicative.ofAdd (if (φ, v) ∈ C then 1 else 0)
  have hiff : ∀ {r s : CellFlag x × ℕ}, N.TraceStep r s → lam r.1 r.2 = lam s.1 s.2 :=
    fun {r s} h => by
      have e : r ∈ C ↔ s ∈ C := ⟨hstep _ _ h, hstep _ _ h.symm⟩
      simp only [lam, Prod.mk.eta, e]
  have hinv : ∀ a : Multiplicative (ZMod 2), a⁻¹ = a := by decide
  obtain ⟨Q, hQe, hQs, hQt, hQ⟩ := N.exists_regionPotential hsurf lam (fun _ _ => 1)
    (fun _ => 1)
    (fun φ v h h' => by
      have hs := hiff (r := (φ, v)) (s := (φ.sideFlip, traceHeight φ (N.total φ) v))
        (Or.inr (Or.inl ⟨crossesSide_of_surrounds h h', rfl⟩))
      dsimp only at hs
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · rw [traceHeight, if_pos hc] at hs
        exact hs.symm
      · rw [traceHeight, if_neg hc] at hs
        rw [hinv]
        exact (congrArg (lam φ.sideFlip) (by omega)).trans hs.symm)
    (fun φ v h h' => by
      have hs := hiff (r := (φ, v)) (s := (g.sheetFlip hx φ, v))
        (Or.inr (Or.inr ⟨crossesSide_of_surrounds h h', rfl⟩))
      exact hs.symm)
    (fun φ v h h' => by
      have hs := hiff (r := (φ, v)) (s := (φ.endFlip, v))
        (Or.inl ⟨crossesSide_of_surrounds h h', rfl⟩)
      rw [mul_one, one_mul]
      exact hs)
    (fun _ => rfl) (fun _ => rfl) (fun _ => by simp)
  simp only [mul_one] at hQe
  let q : CellFlag x × ℕ → ZMod 2 := fun p => (Q p.1 p.2).toAdd
  have hq : ∀ φ v, q (φ, v + 1) = q (φ, v) + if (φ, v) ∈ C then 1 else 0 := fun φ v =>
    (congrArg Multiplicative.toAdd (hQ φ v)).trans rfl
  have hqe : ∀ φ v, Surrounds φ N.piece N.arc v → q (φ.endFlip, v) = q (φ, v) := fun φ v h =>
    by simp only [q, hQe φ v h]
  have hqs : ∀ φ v, Surrounds φ N.piece N.point v →
      q (φ.sideFlip, sideHeight φ (N.total φ) v) = q (φ, v) := fun φ v h =>
    by simp only [q, hQs φ v h]
  have hqt : ∀ φ v, Surrounds φ N.arc N.point v → q (g.sheetFlip hx φ, v) = q (φ, v) :=
    fun φ v h => by simp only [q, hQt φ v h]
  exact ⟨q, hq, hqe, hqs, hqt⟩

end NormalSurfaces.Haken.Naming
