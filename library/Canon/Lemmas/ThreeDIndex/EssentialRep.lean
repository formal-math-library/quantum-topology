/-
Every peripheral class contains an essential multicurve.
-/
import Canon.ThreeDIndex.NormalMulticurve
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Essential representatives

A cycle on the cusp triangulations is the flux of exactly one multicurve whose crossings with each
side all go the same way.  A null-homologous component of it lowers the total flux when it is
taken away, so the cycle of least total flux in a class gives an essential multicurve in the
class, on the cusps where the class is supported.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- With oriented gluings the boundaries are cycles. -/
theorem peripheralBoundaries_le (h : T.IsOrientedIdeal) :
    T.peripheralBoundaries ≤ T.peripheralCycles := by
  rintro _ ⟨u, rfl⟩
  have hflux (t : T.Tet) (π : Perm (Fin 4)) (hπ : Perm.sign π = 1) :=
    sideFlux_eq (T.vertexWeight u) t π hπ
  refine ⟨fun t a => sum_eq_zero fun π hπ => ?_, sum_sideFlux _, fun f a ha => ?_,
    fun t a _ hn => absurd (h.1 t a) hn⟩
  · simp only [mem_filter, mem_univ, true_and] at hπ
    exact absurd (π.injective (hπ.2.1.trans hπ.2.2.symm)) (by decide)
  obtain ⟨π, hπ, rfl, hb⟩ := exists_even_ordering a _ ha
  set π' := T.perm f * π * Equiv.swap 2 3 with hπ'
  have h' : Perm.sign π' = 1 := by
    rw [hπ', Perm.sign_mul, Perm.sign_mul, hπ, h.2 f, Perm.sign_swap (by decide)]; rfl
  have h0 : π' 0 = T.perm f (π 0) := by
    simp [hπ', Perm.mul_apply, show (Equiv.swap (2 : Fin 4) 3) 0 = 0 by decide]
  have h1 : π' 1 = (T.side (f, true)).2 := by
    simp [hπ', Perm.mul_apply, show (Equiv.swap (2 : Fin 4) 3) 1 = 1 by decide, hb, T.perm_apex]
  have hw : ∀ i, i ≠ 1 → i ≠ 0 →
      T.vertexWeight u (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f (π i)) =
        T.vertexWeight u (T.side (f, false)).1 (π 0) (π i) := by
    intro i hi hi0
    have hne : π 0 ≠ π i := π.injective.ne hi0.symm
    rw [vertexWeight, dif_pos ((T.perm f).injective.ne hne), vertexWeight, dif_pos hne]
    refine congrArg u (Quot.sound ?_).symm
    exact ⟨f, rfl, hb ▸ π.injective.ne (by decide), hb ▸ π.injective.ne hi, rfl⟩
  show T.sideFlux (T.vertexWeight u) _ _ _ = -T.sideFlux (T.vertexWeight u) _ _ _
  rw [← h0, ← h1, ← hb, hflux _ _ h', hflux _ _ hπ]
  simp only [hπ', Perm.mul_apply, show (Equiv.swap (2 : Fin 4) 3) 2 = 3 by decide,
    show (Equiv.swap (2 : Fin 4) 3) 3 = 2 by decide, show (Equiv.swap (2 : Fin 4) 3) 0 = 0 by decide,
    hw 2 (by decide) (by decide), hw 3 (by decide) (by decide)]
  ring

/-- The signed number of arcs at a corner whose sides have the outward fluxes `x` and `y`, the
anticlockwise side first. -/
def cornerFlow (x y : ℤ) : ℤ :=
  min (max (-y) 0) (max x 0) - min (max (-x) 0) (max y 0)

/-- The signed numbers of arcs of the multicurve with coherent crossings and flux `φ`. -/
def coherentTurning (φ : T.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) (a c : Fin 4) : ℤ :=
  ∑ π : Perm (Fin 4) with Perm.sign π = 1 ∧ π 0 = a ∧ π 2 = c,
    cornerFlow (φ t a (π 1)) (φ t a (π 3))

/-- The coherent turning at the corner `π 2`. -/
theorem coherentTurning_eq (φ : T.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) (π : Perm (Fin 4))
    (hπ : Perm.sign π = 1) :
    coherentTurning φ t (π 0) (π 2) = cornerFlow (φ t (π 0) (π 1)) (φ t (π 0) (π 3)) := by
  rw [coherentTurning, show ({σ | Perm.sign σ = 1 ∧ σ 0 = π 0 ∧ σ 2 = π 2} :
    Finset (Perm (Fin 4))) = {π} by revert π; decide +kernel, sum_singleton]

/-- The coherent turning at the corner `π 3`. -/
theorem coherentTurning_three (φ : T.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) (π : Perm (Fin 4))
    (hπ : Perm.sign π = 1) :
    coherentTurning φ t (π 0) (π 3) = cornerFlow (φ t (π 0) (π 2)) (φ t (π 0) (π 1)) := by
  have h := coherentTurning_eq φ t (π * (swap 1 2 * swap 2 3))
    (by rw [Perm.sign_mul, Perm.sign_mul, hπ, Perm.sign_swap (by decide),
      Perm.sign_swap (by decide)]; rfl)
  simpa [Perm.mul_apply, show (swap (1 : Fin 4) 2 * swap 2 3 : Perm (Fin 4)) 0 = 0 by decide,
    show (swap (1 : Fin 4) 2 * swap 2 3 : Perm (Fin 4)) 1 = 2 by decide,
    show (swap (1 : Fin 4) 2 * swap 2 3 : Perm (Fin 4)) 2 = 3 by decide,
    show (swap (1 : Fin 4) 2 * swap 2 3 : Perm (Fin 4)) 3 = 1 by decide] using h

/-- On a cycle the coherent turnings at the ends of a side give its flux, without cancellation. -/
theorem coherentTurning_side {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles)
    (t : T.Tet) (π : Perm (Fin 4)) (hπ : Perm.sign π = 1) :
    coherentTurning φ t (π 0) (π 2) - coherentTurning φ t (π 0) (π 3) = φ t (π 0) (π 1) ∧
      (0 ≤ φ t (π 0) (π 1) →
        0 ≤ coherentTurning φ t (π 0) (π 2) ∧ coherentTurning φ t (π 0) (π 3) ≤ 0) ∧
      (φ t (π 0) (π 1) ≤ 0 →
        coherentTurning φ t (π 0) (π 2) ≤ 0 ∧ 0 ≤ coherentTurning φ t (π 0) (π 3)) := by
  have hsum := hφ.2.1 t (π 0)
  rw [← Equiv.sum_comp π, Fin.sum_univ_four, hφ.1] at hsum
  rw [coherentTurning_eq φ t π hπ, coherentTurning_three φ t π hπ]
  simp only [cornerFlow]
  omega

/-- The sign total of equal directions. -/
theorem signedCount_replicate (n : ℕ) (s : Bool) :
    signedCount (List.replicate n s) = if s then (n : ℤ) else -n := by
  cases s <;> simp [signedCount, List.map_replicate, List.sum_replicate]

/-- The multicurve with coherent crossings and flux `φ`. -/
def coherentCurve (h : T.IsOrientedIdeal) {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : φ ∈ T.peripheralCycles) : T.NormalMulticurve where
  arcs t a c := if a = c then [] else
    List.replicate (coherentTurning φ t a c).natAbs (decide (0 < coherentTurning φ t a c))
  arcs_self t a := if_pos rfl
  arcs_ideal t a _ ha := absurd (h.1 t a) ha
  sign_perm := h.2
  glue f π hπ hb := by
    set arcs := fun t a c => if a = c then [] else
      List.replicate (coherentTurning φ t a c).natAbs (decide (0 < coherentTurning φ t a c))
    have key (t : T.Tet) (σ : Perm (Fin 4)) (hσ : Perm.sign σ = 1) : sideCrossings arcs t σ =
        List.replicate (φ t (σ 0) (σ 1)).natAbs (decide (0 < φ t (σ 0) (σ 1))) := by
      obtain ⟨h1, h2, h3⟩ := coherentTurning_side hφ t σ hσ
      rw [List.eq_replicate_iff]
      simp only [sideCrossings, arcs, σ.injective.eq_iff,
        show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide, if_false,
        List.reverse_replicate, List.map_replicate, List.length_append, List.length_replicate,
        List.mem_append, List.mem_replicate]
      refine ⟨by omega, ?_⟩
      rintro b (⟨hne, rfl⟩ | ⟨hne, rfl⟩)
      · refine decide_eq_decide.2 ?_
        omega
      · rw [← decide_not, decide_eq_decide]
        omega
    have h' : Perm.sign (T.perm f * π * swap 2 3) = 1 := by
      rw [Perm.sign_mul, Perm.sign_mul, hπ, h.2 f, Perm.sign_swap (by decide)]; rfl
    have hne : π 0 ≠ (T.side (f, false)).2 := hb ▸ π.injective.ne (by decide)
    have hflip : φ (T.side (f, true)).1 ((T.perm f * π * swap 2 3 : Perm (Fin 4)) 0)
        ((T.perm f * π * swap 2 3 : Perm (Fin 4)) 1) =
          -φ (T.side (f, false)).1 (π 0) (π 1) := by
      simpa [Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
        show swap (2 : Fin 4) 3 1 = 1 by decide, hb, T.perm_apex] using hφ.2.2.1 f (π 0) hne
    rw [key _ _ h', key _ _ hπ, hflip, List.reverse_replicate, List.map_replicate, Int.natAbs_neg]
    by_cases hz : φ (T.side (f, false)).1 (π 0) (π 1) = 0
    · simp [hz]
    · congr 1
      rw [← decide_not, decide_eq_decide]
      omega

/-- The signed arcs of the coherent multicurve. -/
theorem cornerTurning_coherentCurve (h : T.IsOrientedIdeal) {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : φ ∈ T.peripheralCycles) (t : T.Tet) {a c : Fin 4} (hac : a ≠ c) :
    (coherentCurve h hφ).cornerTurning t a c = coherentTurning φ t a c := by
  simp only [NormalMulticurve.cornerTurning, coherentCurve, if_neg hac, signedCount_replicate,
    decide_eq_true_eq]
  split_ifs <;> omega

/-- The flux of the coherent multicurve. -/
theorem sideFlux_coherentCurve (h : T.IsOrientedIdeal) {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : φ ∈ T.peripheralCycles) : T.sideFlux (coherentCurve h hφ).cornerTurning = φ := by
  funext t a b
  by_cases hab : a = b
  · subst hab
    rw [hφ.1]
    exact (coherentCurve h hφ).sideFlux_mem_peripheralCycles.1 t a
  obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
  rw [sideFlux_eq _ _ _ hπ, cornerTurning_coherentCurve h hφ t (π.injective.ne (by decide)),
    cornerTurning_coherentCurve h hφ t (π.injective.ne (by decide))]
  exact (coherentTurning_side hφ t π hπ).1

/-- A component of the coherent multicurve lies between nothing and all of it at each corner, and
is something at the corners it passes. -/
theorem componentTurning_coherentCurve (h : T.IsOrientedIdeal) {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : φ ∈ T.peripheralCycles) (x : T.Tet × Fin 4 × Fin 4 × ℕ) (t : T.Tet) {a c : Fin 4}
    (hac : a ≠ c) :
    (0 ≤ coherentTurning φ t a c → 0 ≤ (coherentCurve h hφ).componentTurning x t a c ∧
      (coherentCurve h hφ).componentTurning x t a c ≤ coherentTurning φ t a c) ∧
    (coherentTurning φ t a c ≤ 0 →
      coherentTurning φ t a c ≤ (coherentCurve h hφ).componentTurning x t a c ∧
      (coherentCurve h hφ).componentTurning x t a c ≤ 0) ∧
    ((∃ i < ((coherentCurve h hφ).arcs t a c).length,
        (coherentCurve h hφ).SameComponent x (t, a, c, i)) →
      (coherentCurve h hφ).componentTurning x t a c ≠ 0) := by
  classical
  set γ := coherentCurve h hφ
  set w := coherentTurning φ t a c
  have hl : γ.arcs t a c = List.replicate w.natAbs (decide (0 < w)) := if_neg hac
  have hn : ((γ.arcs t a c).length : ℤ) = w.natAbs := by rw [hl, List.length_replicate]
  have hc : γ.componentTurning x t a c =
      (if 0 < w then 1 else -1) *
        (#{i : Fin (γ.arcs t a c).length | γ.SameComponent x (t, a, c, (i : ℕ))} : ℤ) := by
    rw [NormalMulticurve.componentTurning, ← sum_boole, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hi : (γ.arcs t a c)[i] = decide (0 < w) :=
      (List.eq_replicate_iff.1 hl).2 _ (List.getElem_mem i.2)
    rw [hi]
    simp only [decide_eq_true_eq]
    split_ifs <;> simp
  have hle : (#{i : Fin (γ.arcs t a c).length | γ.SameComponent x (t, a, c, (i : ℕ))} : ℤ) ≤
      (γ.arcs t a c).length := by
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)
  refine ⟨fun _ => ?_, fun _ => ?_, fun ⟨i, hi, hs⟩ => ?_⟩
  · rw [hc]; split_ifs <;> omega
  · rw [hc]; split_ifs <;> omega
  · have : 0 < #{i : Fin (γ.arcs t a c).length | γ.SameComponent x (t, a, c, (i : ℕ))} :=
      card_pos.2 ⟨⟨i, hi⟩, mem_filter.2 ⟨mem_univ _, hs⟩⟩
    rw [hc]; split_ifs <;> omega

/-- **Essential representatives**: a cycle vanishing outside some triangles is homologous to the
flux of an essential multicurve with no arc outside them. -/
theorem exists_essential (h : T.IsOrientedIdeal) (φ : T.peripheralCycles)
    (S : T.Tet → Fin 4 → Prop) (hS : ∀ t a, ¬S t a → ∀ b, φ.1 t a b = 0) :
    ∃ γ : T.NormalMulticurve, γ.IsEssential ∧ γ.homologyClass = QuotientAddGroup.mk φ ∧
      ∀ t a c, ¬S t a → γ.arcs t a c = [] := by
  classical
  let size (ψ : T.Tet → Fin 4 → Fin 4 → ℤ) : ℕ := ∑ t, ∑ a, ∑ b, (ψ t a b).natAbs
  let P (n : ℕ) : Prop := ∃ ψ ∈ T.peripheralCycles, ψ - φ.1 ∈ T.peripheralBoundaries ∧
    (∀ t a, ¬S t a → ∀ b, ψ t a b = 0) ∧ size ψ = n
  have hP : ∃ n, P n := ⟨_, φ.1, φ.2, by simp, hS, rfl⟩
  obtain ⟨ψ, hψ, hψφ, hψS, hsize⟩ := Nat.find_spec hP
  refine ⟨coherentCurve h hψ, ?_, ?_, fun t a c hta => ?_⟩
  · intro t₀ a₀ c₀ i hi hnull
    set C := (coherentCurve h hψ).componentTurning (t₀, a₀, c₀, i) with hCdef
    have hac₀ : a₀ ≠ c₀ := by
      rintro rfl
      rw [(coherentCurve h hψ).arcs_self] at hi
      exact Nat.not_lt_zero i hi
    have hC (t : T.Tet) (π : Perm (Fin 4)) (hπ : Perm.sign π = 1) :
        ((ψ t (π 0) (π 1) - T.sideFlux C t (π 0) (π 1)).natAbs ≤ (ψ t (π 0) (π 1)).natAbs) ∧
        (C t (π 0) (π 2) ≠ 0 →
          (ψ t (π 0) (π 1) - T.sideFlux C t (π 0) (π 1)).natAbs < (ψ t (π 0) (π 1)).natAbs) := by
      obtain ⟨h1, h2, h3⟩ := coherentTurning_side hψ t π hπ
      obtain ⟨a1, a2, -⟩ := componentTurning_coherentCurve h hψ (t₀, a₀, c₀, i) t
        (π.injective.ne (by decide : (0 : Fin 4) ≠ 2))
      obtain ⟨b1, b2, -⟩ := componentTurning_coherentCurve h hψ (t₀, a₀, c₀, i) t
        (π.injective.ne (by decide : (0 : Fin 4) ≠ 3))
      rw [sideFlux_eq C t π hπ]
      rw [← hCdef] at a1 a2 b1 b2
      rcases le_total 0 (ψ t (π 0) (π 1)) with hs | hs
      · obtain ⟨p2, p3⟩ := h2 hs
        obtain ⟨q1, q2⟩ := a1 p2
        obtain ⟨r1, r2⟩ := b2 p3
        omega
      · obtain ⟨p2, p3⟩ := h3 hs
        obtain ⟨q1, q2⟩ := a2 p2
        obtain ⟨r1, r2⟩ := b1 p3
        omega
    have hle (t : T.Tet) (a b : Fin 4) :
        (ψ t a b - T.sideFlux C t a b).natAbs ≤ (ψ t a b).natAbs := by
      by_cases hab : a = b
      · subst hab
        rw [(peripheralBoundaries_le h hnull).1, sub_zero]
      · obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
        exact (hC t π hπ).1
    have hlt : size (ψ - T.sideFlux C) < size ψ := by
      have hex : ∀ a c : Fin 4, a ≠ c →
          ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ π 0 = a ∧ π 2 = c := by decide +kernel
      obtain ⟨π, hπ, ha, hc⟩ := hex a₀ c₀ hac₀
      refine sum_lt_sum (fun t _ => sum_le_sum fun a _ => sum_le_sum fun b _ => hle t a b)
        ⟨t₀, mem_univ _, sum_lt_sum (fun a _ => sum_le_sum fun b _ => hle t₀ a b)
          ⟨π 0, mem_univ _, sum_lt_sum (fun b _ => hle t₀ _ b) ⟨π 1, mem_univ _, ?_⟩⟩⟩
      refine (hC t₀ π hπ).2 ?_
      rw [ha, hc]
      exact (componentTurning_coherentCurve h hψ (t₀, a₀, c₀, i) t₀ hac₀).2.2
        ⟨i, hi, Relation.EqvGen.refl _⟩
    refine Nat.find_min hP (hsize ▸ hlt) ⟨_, sub_mem hψ (peripheralBoundaries_le h hnull), ?_,
      fun t a hta b => ?_, rfl⟩
    · rw [sub_right_comm]
      exact sub_mem hψφ hnull
    · have h1 := hle t a b
      rw [hψS t a hta b] at h1
      simp only [Pi.sub_apply, hψS t a hta b]
      omega
  · refine QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, sideFlux_coherentCurve]
    rw [show -ψ + φ.1 = -(ψ - φ.1) by abel]
    exact neg_mem hψφ
  · by_cases hac : a = c
    · exact if_pos hac
    · have hex : ∀ a c : Fin 4, a ≠ c →
          ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ π 0 = a ∧ π 2 = c := by decide +kernel
      obtain ⟨π, hπ, rfl, rfl⟩ := hex a c hac
      simp [coherentCurve, coherentTurning_eq ψ t π hπ, hψS t _ hta, cornerFlow]

/-- Every peripheral class contains an essential multicurve. -/
theorem exists_essential_homologyClass (h : T.IsOrientedIdeal) (x : T.PeripheralHomology) :
    ∃ γ : T.NormalMulticurve, γ.IsEssential ∧ γ.homologyClass = x := by
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨γ, hγ, hcl, -⟩ := exists_essential h φ (fun _ _ => True) fun _ _ h => absurd trivial h
  exact ⟨γ, hγ, hcl⟩

end TuraevViro.GluedTetrahedra

end
