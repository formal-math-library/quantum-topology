/-
A space glued from truncated tetrahedra is Hausdorff.
-/
import Canon.Lemmas.SpineCalculus.Derived.PairedGluing
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff

/-!
# Spaces glued from truncated tetrahedra

The truncated tetrahedra lie in the whole ones, and no gluing leads out of them, so a space glued
from truncated tetrahedra embeds into the Hausdorff space glued from whole tetrahedra.

## Main results

* `SpineCalculus.t2Space`: a triangulated space is Hausdorff.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The truncated tetrahedra in the space glued from the whole ones. -/
def wholeMap : GluedSpace T.side T.perm T.ideal → (pairedGluing T).space :=
  Quot.lift (fun p => Quot.mk _ (⟨p.1, p.2.1, p.2.2.1⟩ : Σ _ : T.Tet, stdSimplex ℝ (Fin 4)))
    fun p q h => by
      obtain ⟨f, h1, h2, h3, h4⟩ := h
      have hp : (p.1, (T.side (f, false)).2) = T.side (f, false) := Prod.ext h1 rfl
      refine Quot.sound ⟨(T.side (f, false)).2, h2, ?_, fun c => ?_⟩
      · show ((pairedGluing T).partner (p.1, _)).1 = q.1
        rw [hp, pairedGluing_partner_side]
        exact h3.symm
      · show (q.2 : Fin 4 → ℝ) ((pairedGluing T).vertexMap (p.1, _) c) = (p.2 : Fin 4 → ℝ) c
        rw [hp, pairedGluing_vertexMap_side, h4]
        simp

/-- The inclusion in the whole tetrahedra is continuous. -/
theorem continuous_wholeMap : Continuous (wholeMap T) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun t =>
    (continuous_sigmaMk (σ := fun _ : T.Tet => stdSimplex ℝ (Fin 4)) (i := t)).comp
      (continuous_subtype_val.subtype_mk _)))

/-- Points of truncated tetrahedra that are glued in the whole ones are glued as they are. -/
theorem injective_wholeMap : Function.Injective (wholeMap T) := by
  let down : ∀ p : Σ _ : T.Tet, stdSimplex ℝ (Fin 4), (∀ a, T.ideal p.1 a → p.2 a ≤ 2 / 3) →
      GluedSpace T.side T.perm T.ideal :=
    fun p hp => Quot.mk _ ⟨p.1, p.2, p.2.2, hp⟩
  have step : ∀ p q, (pairedGluing T).Glued p q →
      ((∀ a, T.ideal p.1 a → p.2 a ≤ 2 / 3) ↔ ∀ a, T.ideal q.1 a → q.2 a ≤ 2 / 3) ∧
        ∀ hp hq, down p hp = down q hq := by
    rintro ⟨t, x⟩ ⟨t', y⟩ ⟨a, ha, ht, hc⟩
    obtain ⟨⟨f, b⟩, hz⟩ := T.side.surjective (t, a)
    dsimp only at ha ht hc ⊢
    rw [← hz, pairedGluing_partner_side] at ht
    simp only [← hz, pairedGluing_vertexMap_side] at hc
    subst ht
    have hid : ∀ c ≠ a, T.ideal t c ↔
        T.ideal (T.side (f, !b)).1 (sideGluing T (T.side (f, b)) c) :=
      fun c hne => by
        have h := ideal_sideGluing T (T.side (f, b)) c (by rw [hz]; exact hne)
        rw [show otherSide T (T.side (f, b)) = T.side (f, !b) from
          pairedGluing_partner_side T (f, b)] at h
        rw [hz] at h ⊢
        exact h
    constructor
    · constructor
      · intro h c hi
        obtain ⟨c, rfl⟩ := (sideGluing T (T.side (f, b))).surjective c
        rw [hc c]
        rcases eq_or_ne c a with rfl | hne
        · rw [ha]
          norm_num
        · exact h c ((hid c hne).2 hi)
      · intro h c hi
        rcases eq_or_ne c a with rfl | hne
        · rw [ha]
          norm_num
        · rw [← hc c]
          exact h _ ((hid c hne).1 hi)
    · intro hp hq
      cases b
      · refine Quot.sound ⟨f, (congrArg Prod.fst hz).symm, ?_, rfl, ?_⟩
        · rw [congrArg Prod.snd hz]
          exact ha
        · funext c
          have h := hc ((T.perm f).symm c)
          simp only [sideGluing_first, Equiv.apply_symm_apply] at h
          exact h
      · refine (Quot.sound ⟨f, rfl, ?_, (congrArg Prod.fst hz).symm, ?_⟩).symm
        · have h := hc a
          rw [sideGluing_second,
            show (T.perm f).symm a = (T.side (f, false)).2 by
              rw [Equiv.symm_apply_eq, T.perm_apex f, hz]] at h
          exact h.trans ha
        · funext c
          have h := (hc c).symm
          rw [sideGluing_second] at h
          exact h
  have key : ∀ p q, Relation.EqvGen (pairedGluing T).Glued p q →
      ((∀ a, T.ideal p.1 a → p.2 a ≤ 2 / 3) ↔ ∀ a, T.ideal q.1 a → q.2 a ≤ 2 / 3) ∧
        ∀ hp hq, down p hp = down q hq := by
    intro p q h
    induction h with
    | rel p q h => exact step p q h
    | refl p => exact ⟨Iff.rfl, fun _ _ => rfl⟩
    | symm p q _ ih => exact ⟨ih.1.symm, fun hp hq => (ih.2 hq hp).symm⟩
    | trans p q r _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hp hr =>
        (ih.2 hp (ih.1.1 hp)).trans (ih'.2 (ih.1.1 hp) hr)⟩
  rintro ⟨p⟩ ⟨q⟩ h
  exact (key _ _ (Quot.eqvGen_exact h)).2 p.2.2.2 q.2.2.2

/-- **A space glued from truncated tetrahedra is Hausdorff.** -/
theorem t2Space (T : GluedTetrahedra M) : T2Space M :=
  have := (pairedGluing T).t2Space_space
  have : T2Space (GluedSpace T.side T.perm T.ideal) :=
    .of_injective_continuous (injective_wholeMap T) (continuous_wholeMap T)
  T.homeo.t2Space

end SpineCalculus

end
