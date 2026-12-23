/-
No translate of a closed trace curve is its twin.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Translate
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.FiniteSide
import Mathlib.GroupTheory.OrderOfElement

/-!
# Translates of twins

A translation that takes a closed trace curve to its twin keeps the curve when it is applied
twice, so it has finite order; as no translation is an involution, the order is odd and the
translation itself keeps the curve.  So no translate of the twin is the curve, unless the curve
is its own twin.

## Main results

* `NormalSurfaces.Haken.Naming.not_traceSetoid_translate_twin`: no translate of the twin.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  (hκ : ∀ f, κ f * κ (g.partner f) = 1) {x : τ × Fin 10 → ℕ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- **No translate of the twin of a closed trace curve is the curve**, unless the twin is. -/
theorem not_traceSetoid_translate_twin (hG : ∀ a : G, a * a = 1 → a = 1)
    {p : CellFlag (liftCoordinates G x) × ℕ} (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hfin : {r | (N.lift hκ).traceSetoid p r}.Finite)
    (hne : ¬ (N.lift hκ).traceSetoid p ((N.lift hκ).twin p)) (k : G) :
    ¬ (N.lift hκ).traceSetoid p (translateRegion k ((N.lift hκ).twin p)) := by
  intro hk
  -- the translations that keep the curve
  let S : Subgroup G :=
    { carrier := {a | (N.lift hκ).traceSetoid p (translateRegion a p)}
      one_mem' := by simpa only [Set.mem_ofPred_eq, translateRegion_one] using Setoid.refl' _ p
      mul_mem' := fun {a b} ha hb => by
        have h := N.traceSetoid_translate hκ a hb
        rw [translateRegion_mul] at h
        exact Setoid.trans' _ ha h
      inv_mem' := fun {a} ha => by
        have h := N.traceSetoid_translate hκ a⁻¹ ha
        rw [translateRegion_inv_translateRegion] at h
        exact Setoid.symm' _ h }
  have hinj : Function.Injective fun a : G => translateRegion a p := fun a b h => by
    have h' := congrArg (fun q : CellFlag (liftCoordinates G x) × ℕ => q.1.tetrahedron.2) h
    exact mul_right_cancel h'
  have : Finite S := Set.Finite.to_subtype (s := (S : Set G))
    ((hfin.preimage hinj.injOn).subset fun a ha => ha)
  have htwin : (N.lift hκ).traceSetoid ((N.lift hκ).twin p) (translateRegion k p) := by
    have h := (N.lift hκ).twin_traceSetoid hk
    rwa [N.twin_translate hκ, (N.lift hκ).twin_twin hp] at h
  have hkk : k * k ∈ S := by
    have h := N.traceSetoid_translate hκ k htwin
    rw [translateRegion_mul] at h
    exact Setoid.trans' _ hk h
  -- so `k` has finite order
  obtain ⟨m, hm, hkm⟩ : ∃ m, 0 < m ∧ k ^ m = 1 := by
    obtain ⟨m, hm, h⟩ :=
      isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (⟨k * k, hkk⟩ : S))
    refine ⟨2 * m, by omega, ?_⟩
    have h' := congrArg Subtype.val h
    simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one] at h'
    rwa [pow_mul, pow_two]
  -- and odd order keeps it in the stabiliser of the curve
  have hkS : k ∈ S := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      obtain ⟨i, rfl | rfl⟩ := m.even_or_odd'
      · refine ih i (by omega) (by omega) (hG _ ?_)
        rw [← pow_add, ← two_mul]
        exact hkm
      · have e : k = (k * k) ^ (i + 1) := by
          rw [← pow_two, ← pow_mul, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, pow_succ, hkm,
            one_mul]
        rw [e]
        exact S.pow_mem hkk _
  exact hne (Setoid.trans' _ hkS (Setoid.symm' _ htwin))

end NormalSurfaces.Haken.Naming
