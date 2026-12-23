import Canon.Other.Proofs.LinkHomology.Spectrum.Desuspension
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Transitivity of stable equivalence

Reduced suspension is functorial on based maps and respects homotopies through based maps, and
`Σ^a Σ^N X` is `Σ^(N + a) X`. So based homotopy equivalence is transitive and is preserved by
suspension, and stable equivalence of formal desuspensions is transitive.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval
open Set Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Based homotopy equivalence is transitive. -/
theorem AreBasedHomotopyEquivalent.trans {x₀ : X} {y₀ : Y} {z₀ : Z}
    (h : AreBasedHomotopyEquivalent x₀ y₀) (h' : AreBasedHomotopyEquivalent y₀ z₀) :
    AreBasedHomotopyEquivalent x₀ z₀ := by
  obtain ⟨f, g, hf, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  obtain ⟨f', g', hf', hg', ⟨K₁⟩, ⟨K₂⟩⟩ := h'
  refine ⟨f'.comp f, g.comp g', by simp [hf, hf'], by simp [hg, hg'],
    ContinuousMap.HomotopicRel.trans ⟨?_⟩ ⟨H₁⟩, ContinuousMap.HomotopicRel.trans ⟨?_⟩ ⟨K₂⟩⟩
  · exact
      { toHomotopy := .comp (.refl g) (K₁.toHomotopy.compContinuousMap f)
        prop' := fun t x hx ↦ by
          obtain rfl : x = x₀ := hx
          exact congrArg g (K₁.eq_fst t (show f x ∈ ({y₀} : Set Y) from hf)) }
  · exact
      { toHomotopy := .comp (.refl f') (H₂.toHomotopy.compContinuousMap g')
        prop' := fun t z hz ↦ by
          obtain rfl : z = z₀ := hz
          exact congrArg f' (H₂.eq_fst t (show g' z ∈ ({y₀} : Set Y) from hg')) }

/-- A based homeomorphism is a based homotopy equivalence. -/
theorem AreBasedHomotopyEquivalent.of_homeomorph {x₀ : X} {y₀ : Y} (e : X ≃ₜ Y) (he : e x₀ = y₀) :
    AreBasedHomotopyEquivalent x₀ y₀ :=
  ⟨e, e.symm, he, he ▸ e.symm_apply_apply x₀,
    by simpa using ContinuousMap.HomotopicRel.refl (S := {x₀}) (ContinuousMap.id X),
    by simpa using ContinuousMap.HomotopicRel.refl (S := {y₀}) (ContinuousMap.id Y)⟩

/-- Based homotopy equivalence is symmetric. -/
theorem AreBasedHomotopyEquivalent.symm {x₀ : X} {y₀ : Y}
    (h : AreBasedHomotopyEquivalent x₀ y₀) : AreBasedHomotopyEquivalent y₀ x₀ :=
  let ⟨f, g, hf, hg, hl, hr⟩ := h
  ⟨g, f, hg, hf, hr, hl⟩

namespace IteratedSuspension

variable {x₀ : X} {y₀ : Y} (N : ℕ)

/-- A based map induces a map of suspensions. -/
def map (f : C(X, Y)) (hf : f x₀ = y₀) : C(IteratedSuspension N X x₀,
    IteratedSuspension N Y y₀) where
  toFun := Quot.lift (Sum.elim (fun z ↦ Quot.mk _ (.inl (f z.1, z.2))) fun _ ↦ base N Y y₀) (by
    rintro _ _ ⟨z, rfl, rfl, h⟩
    exact Quot.sound ⟨_, rfl, rfl, h.imp (fun h ↦ (congrArg f h).trans hf) id⟩)
  continuous_toFun := continuous_quot_lift _ (continuous_sumElim.2
    ⟨continuous_quot_mk.comp (continuous_inl.comp
      ((f.continuous.comp continuous_fst).prodMk continuous_snd)), continuous_const⟩)

/-- A homotopy through based maps induces one of suspensions. -/
theorem map_homotopicRel {f g : C(X, Y)} (hf : f x₀ = y₀) (hg : g x₀ = y₀)
    (h : f.HomotopicRel g {x₀}) :
    (map N f hf).HomotopicRel (map N g hg) {base N X x₀} := by
  obtain ⟨H⟩ := h
  have hH : ∀ t, H (t, x₀) = y₀ := fun t ↦ (H.eq_fst t (mem_singleton _)).trans hf
  have hcurry : ∀ t, Continuous fun x ↦ H (t, x) := fun t ↦
    H.continuous.comp (Continuous.prodMk_right t)
  refine ⟨{ toFun := fun p ↦ map N ⟨fun x ↦ H (p.1, x), hcurry p.1⟩ (hH p.1) p.2
            continuous_toFun := ?_
            map_zero_left := fun z ↦ ?_
            map_one_left := fun z ↦ ?_
            prop' := fun t z hz ↦ by
              obtain rfl : z = base N X x₀ := hz
              rfl }⟩
  · refine (isQuotientMap_quot_mk (r := suspensionRel N X x₀)).continuous_lift_prod_right ?_
    have key : Continuous (Sum.elim
        (fun q : I × (X × (Fin N → I)) ↦
          (Quot.mk _ (.inl (H (q.1, q.2.1), q.2.2)) : IteratedSuspension N Y y₀))
        (fun _ : I × PUnit.{1} ↦ base N Y y₀)) :=
      continuous_sumElim.2 ⟨continuous_quot_mk.comp (continuous_inl.comp
        ((H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))), continuous_const⟩
    refine (key.comp Homeomorph.prodSumDistrib.continuous).congr fun p ↦ ?_
    rcases p with ⟨t, z | u⟩ <;> rfl
  · induction z using Quot.ind with
    | mk z =>
      rcases z with z | u
      · exact congrArg (fun y ↦ (Quot.mk _ (.inl (y, z.2)) : IteratedSuspension N Y y₀))
            (H.apply_zero _)
      · rfl
  · induction z using Quot.ind with
    | mk z =>
      rcases z with z | u
      · exact congrArg (fun y ↦ (Quot.mk _ (.inl (y, z.2)) : IteratedSuspension N Y y₀))
            (H.apply_one _)
      · rfl

end IteratedSuspension

/-- Suspension preserves based homotopy equivalence. -/
theorem AreBasedHomotopyEquivalent.suspension (N : ℕ) {x₀ : X} {y₀ : Y}
    (h : AreBasedHomotopyEquivalent x₀ y₀) :
    AreBasedHomotopyEquivalent (IteratedSuspension.base N X x₀) (IteratedSuspension.base N Y y₀) :=
        by
  obtain ⟨f, g, hf, hg, hl, hr⟩ := h
  refine ⟨IteratedSuspension.map N f hf, IteratedSuspension.map N g hg, rfl, rfl, ?_, ?_⟩
  · convert IteratedSuspension.map_homotopicRel (y₀ := x₀) N (by simp [hf,
        hg]) (ContinuousMap.id_apply x₀)
      hl using 1 <;> (ext z; induction z using Quot.ind with | mk z => rcases z with z | u <;> rfl)
  · convert IteratedSuspension.map_homotopicRel (y₀ := y₀) N (by simp [hf,
        hg]) (ContinuousMap.id_apply y₀)
      hr using 1 <;> (ext z; induction z using Quot.ind with | mk z => rcases z with z | u <;> rfl)

namespace IteratedSuspension

/-- `Σ^a Σ^N X` is `Σ^(N + a) X`. -/
def suspensionSuspension (a N : ℕ) (x₀ : X) :
    IteratedSuspension a (IteratedSuspension N X x₀) (base N X x₀) ≃ₜ IteratedSuspension (N + a) X
        x₀ where
  toFun := Quot.lift (Sum.elim (fun z ↦ Quot.lift
      (Sum.elim (fun w ↦ Quot.mk _ (.inl (w.1, Fin.append w.2 z.2))) fun _ ↦ base (N + a) X x₀) (by
        rintro _ _ ⟨w, rfl, rfl, h⟩
        refine Quot.sound ⟨_, rfl, rfl, h.imp id fun ⟨i, hi⟩ ↦ ⟨i.castAdd a, ?_⟩⟩
        simpa using hi) z.1)
      fun _ ↦ base (N + a) X x₀) (by
    rintro _ _ ⟨⟨v, t⟩, rfl, rfl, h⟩
    rcases h with h | ⟨i, hi⟩
    · obtain rfl : v = base N X x₀ := h
      rfl
    · induction v using Quot.ind with
      | mk v =>
        rcases v with w | u
        · exact Quot.sound ⟨_, rfl, rfl, .inr ⟨i.natAdd N, by simpa using hi⟩⟩
        · rfl)
  invFun := Quot.lift (Sum.elim (fun z ↦ Quot.mk _ (.inl
      (Quot.mk _ (.inl (z.1, fun i ↦ z.2 (i.castAdd a))), fun i ↦ z.2 (i.natAdd N))))
      fun _ ↦ base a _ (base N X x₀)) (by
    rintro _ _ ⟨⟨x, u⟩, rfl, rfl, h⟩
    refine Quot.sound ⟨_, rfl, rfl, ?_⟩
    rcases h with h | ⟨i, hi⟩
    · exact .inl (Quot.sound ⟨_, rfl, rfl, .inl h⟩)
    · induction i using Fin.addCases with
      | left i => exact .inl (Quot.sound ⟨_, rfl, rfl, .inr ⟨i, hi⟩⟩)
      | right i => exact .inr ⟨i, hi⟩)
  left_inv z := by
    induction z using Quot.ind with
    | mk z =>
      rcases z with ⟨v, t⟩ | u
      · induction v using Quot.ind with
        | mk v =>
          rcases v with w | u
          · simp only [Sum.elim_inl]
            exact congrArg₂ (fun p q ↦ (Quot.mk _ (.inl (Quot.mk _ (.inl (w.1, p)), q)) :
                IteratedSuspension a (IteratedSuspension N X x₀) (base N X x₀)))
              (funext fun i ↦ Fin.append_left w.2 t i) (funext fun i ↦ Fin.append_right w.2 t i)
          · exact (Quot.sound ⟨_, rfl, rfl, .inl rfl⟩).symm
      · rfl
  right_inv z := by
    induction z using Quot.ind with
    | mk z =>
      rcases z with ⟨x, u⟩ | u
      · exact congrArg (fun p ↦ (Quot.mk _ (.inl (x, p)) : IteratedSuspension (N + a) X x₀))
          (Fin.append_castAdd_natAdd (f := u))
      · rfl
  continuous_toFun := continuous_quot_lift _ (continuous_sumElim.2
    ⟨(isQuotientMap_quot_mk (r := suspensionRel N X x₀)).continuous_lift_prod_left (by
      have key : Continuous (Sum.elim
          (fun q : (X × (Fin N → I)) × (Fin a → I) ↦
            (Quot.mk _ (.inl (q.1.1, Fin.append q.1.2 q.2)) : IteratedSuspension (N + a) X x₀))
          (fun _ : PUnit.{1} × (Fin a → I) ↦ base (N + a) X x₀)) :=
        continuous_sumElim.2 ⟨continuous_quot_mk.comp (continuous_inl.comp
          ((continuous_fst.comp continuous_fst).prodMk ((Fin.continuous_append N a).comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))), continuous_const⟩
      refine (key.comp Homeomorph.sumProdDistrib.continuous).congr fun p ↦ ?_
      rcases p with ⟨w | u, t⟩ <;> rfl), continuous_const⟩)
  continuous_invFun := continuous_quot_lift _ (continuous_sumElim.2
    ⟨continuous_quot_mk.comp (continuous_inl.comp (Continuous.prodMk
      (continuous_quot_mk.comp (continuous_inl.comp (continuous_fst.prodMk
        (continuous_pi fun i ↦ (continuous_apply _).comp continuous_snd))))
      (continuous_pi fun i ↦ (continuous_apply _).comp continuous_snd))), continuous_const⟩)

end IteratedSuspension

/-- Based homotopy equivalent suspensions stay equivalent on suspending both further. -/
theorem AreBasedHomotopyEquivalent.suspension_add (a : ℕ) {N M : ℕ} {x₀ : X} {y₀ : Y}
    (h : AreBasedHomotopyEquivalent (IteratedSuspension.base N X x₀) (IteratedSuspension.base M Y
        y₀)) :
    AreBasedHomotopyEquivalent (IteratedSuspension.base (N + a) X x₀) (IteratedSuspension.base (M +
        a) Y y₀) :=
  (of_homeomorph (IteratedSuspension.suspensionSuspension a N x₀) rfl).symm.trans
    ((h.suspension a).trans (of_homeomorph (IteratedSuspension.suspensionSuspension a M y₀) rfl))

/-- Stable equivalence is symmetric. -/
theorem AreStablyEquivalent.symm {P Q : DesuspendedSpace} (h : AreStablyEquivalent P Q) :
    AreStablyEquivalent Q P :=
  let ⟨m, N, M, hN, hM, h⟩ := h
  ⟨m, M, N, hM, hN, AreBasedHomotopyEquivalent.symm h⟩

/-- Desuspensions by one shift of spaces with based equivalent suspensions are stably
equivalent. -/
theorem AreStablyEquivalent.of_suspension {P Q : DesuspendedSpace} (hs : P.shift = Q.shift)
    (N : ℕ) (h : AreBasedHomotopyEquivalent (IteratedSuspension.base N P.space P.base)
      (IteratedSuspension.base N Q.space Q.base)) :
    AreStablyEquivalent P Q :=
  ⟨P.shift + N, N, N, by omega, by omega, h⟩

/-- Desuspensions by one shift of based equivalent spaces are stably equivalent. -/
theorem AreStablyEquivalent.of_based {P Q : DesuspendedSpace} (hs : P.shift = Q.shift)
    (h : AreBasedHomotopyEquivalent P.base Q.base) : AreStablyEquivalent P Q :=
  .of_suspension hs 0 (h.suspension 0)

/-- Stable equivalence is transitive. -/
theorem AreStablyEquivalent.trans {P Q R : DesuspendedSpace} (h : AreStablyEquivalent P Q)
    (h' : AreStablyEquivalent Q R) : AreStablyEquivalent P R := by
  obtain ⟨m, N, M, hN, hM, h⟩ := h
  obtain ⟨m', M', L, hM', hL, h'⟩ := h'
  refine ⟨m + M', N + M', L + M, by push_cast; omega, by push_cast; omega,
    (h.suspension_add M').trans ?_⟩
  have := h'.suspension_add M
  rwa [Nat.add_comm M' M] at this

end Canon.LinkHomology

end
