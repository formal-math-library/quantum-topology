/-
Joining two ports of a patch.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Surgery

/-!
# Joining two ports

When the surroundings glue the two last ports of a patch to each other, the pair is joined inside
the patch, and the gluing is assembled from the joined patch.
-/

open Equiv

namespace TetrahedralGluing

variable {τ α B : Type}

section Join

/-- What a joined patch pairs with a face that the patch pairs with `y`. -/
def Patch.joinTarget (P : Patch α (B ⊕ Fin 2)) (ν : Perm (Fin 4))
    (y : α × Fin 4 ⊕ (B ⊕ Fin 2)) : (α × Fin 4 ⊕ B) × Perm (Fin 4) :=
  match y with
  | .inl g => (.inl g, 1)
  | .inr (.inl b) => (.inr b, 1)
  | .inr (.inr q) => if q = 0 then (.inl (P.portFace (.inr 1)), P.map (.inr (.inr 1)) * ν)
      else (.inl (P.portFace (.inr 0)), P.map (.inr (.inr 0)) * ν⁻¹)

/-- The face or port paired with `x` when the two last ports are joined. -/
def Patch.joinPartner (P : Patch α (B ⊕ Fin 2)) (ν : Perm (Fin 4)) :
    α × Fin 4 ⊕ B → α × Fin 4 ⊕ B
  | .inl f => (P.joinTarget ν (P.partner (.inl f))).1
  | .inr b => .inl (P.portFace (.inl b))

/-- The relabelling at `x` when the two last ports are joined. -/
def Patch.joinMap (P : Patch α (B ⊕ Fin 2)) (ν : Perm (Fin 4)) :
    α × Fin 4 ⊕ B → Perm (Fin 4)
  | .inl f => (P.joinTarget ν (P.partner (.inl f))).2 * P.map (.inl f)
  | .inr b => P.map (.inr (.inl b))

/-- The patch with its two last ports glued to each other. -/
def Patch.join (P : Patch α (B ⊕ Fin 2)) (ν : Perm (Fin 4)) (hν : ν 3 = 3) : Patch α B where
  partner := P.joinPartner ν
  map := P.joinMap ν
  partner_partner x := by
    have key : ∀ c, P.partner (.inl (P.portFace c)) = .inr c := fun c => by
      rw [P.inl_portFace, P.partner_partner]
    rcases x with f | b
    · rcases hf : P.partner (.inl f) with g | (b | q)
      · have : P.partner (.inl g) = .inl f := by rw [← hf, P.partner_partner]
        simp [joinPartner, joinTarget, hf, this]
      all_goals
        have hc : P.portFace _ = f := Sum.inl_injective
          ((P.inl_portFace _).trans (by rw [← hf, P.partner_partner]))
        subst hc
      · simp [joinPartner, joinTarget, key]
      · obtain rfl | rfl : q = 0 ∨ q = 1 := (by omega) <;> simp [joinPartner, joinTarget, key]
    · simp [joinPartner, joinTarget, key]
  partner_ne x := by
    rcases x with f | b
    · rcases hf : P.partner (.inl f) with g | (b | q)
      · simp only [joinPartner, hf, joinTarget, ne_eq, Sum.inl.injEq]
        exact fun he => P.partner_ne _ (hf.trans (congrArg Sum.inl he))
      · simp [joinPartner, hf, joinTarget]
      · have hc : P.portFace (.inr q) = f := Sum.inl_injective
          ((P.inl_portFace _).trans (by rw [← hf, P.partner_partner]))
        have inj : ∀ r, P.portFace (.inr r) = f → r = q := fun r h => by
          have h' : (Sum.inr (Sum.inr r) : α × Fin 4 ⊕ (B ⊕ Fin 2)) = .inr (.inr q) := by
            rw [← P.partner_partner (.inr (.inr r)), ← P.inl_portFace, h, hf]
          simpa using h'
        obtain rfl | rfl : q = 0 ∨ q = 1 := (by omega) <;>
          simp only [joinPartner, hf, joinTarget, Fin.reduceEq, if_false, if_true, ne_eq,
            Sum.inl.injEq] <;>
          exact fun he => absurd (inj _ he) (by decide)
    · simp [joinPartner]
  map_self x := by
    have hport : ∀ c, P.map (.inr c) 3 = (P.portFace c).2 := fun c => by
      have := P.map_self (.inr c)
      rwa [← P.inl_portFace] at this
    have hν' : ν.symm 3 = 3 := ν.symm_apply_eq.2 hν.symm
    rcases x with f | b
    · have h := P.map_self (.inl f)
      rcases hf : P.partner (.inl f) with g | (b | q) <;> rw [hf] at h <;>
        simp only [portLabel, Sum.elim_inl, Sum.elim_inr] at h
      · simpa [joinPartner, joinMap, joinTarget, portLabel, hf] using h
      · simpa [joinPartner, joinMap, joinTarget, portLabel, hf] using h
      · obtain rfl | rfl : q = 0 ∨ q = 1 := (by omega) <;>
          simp [joinPartner, joinMap, joinTarget, portLabel, hf, h, hν, hν', hport]
    · simp [joinPartner, joinMap, portLabel, hport]
  map_partner x := by
    have key : ∀ c, P.partner (.inl (P.portFace c)) = .inr c := fun c => by
      rw [P.inl_portFace, P.partner_partner]
    have keym : ∀ c, P.map (.inl (P.portFace c)) = (P.map (.inr c))⁻¹ := fun c => by
      rw [P.inl_portFace, P.map_partner]
    rcases x with f | b
    · rcases hf : P.partner (.inl f) with g | (b | q)
      · have h1 : P.partner (.inl g) = .inl f := by rw [← hf, P.partner_partner]
        have h2 : P.map (.inl g) = (P.map (.inl f))⁻¹ := by rw [← hf, P.map_partner]
        simp [joinPartner, joinMap, joinTarget, hf, h1, h2]
      all_goals
        have hc : P.portFace _ = f := Sum.inl_injective
          ((P.inl_portFace _).trans (by rw [← hf, P.partner_partner]))
        subst hc
      · simp [joinPartner, joinMap, joinTarget, key, keym]
      · obtain rfl | rfl : q = 0 ∨ q = 1 := (by omega) <;>
          simp [joinPartner, joinMap, joinTarget, key, keym, mul_assoc]
    · simp [joinPartner, joinMap, joinTarget, key, keym]
  isLeft_port b := rfl

/-- Surroundings that glue the two last ports to each other are surroundings of the joined
patch. -/
theorem Patch.exists_assemble_eq_join (P : Patch α (B ⊕ Fin 2)) (C : Context τ (B ⊕ Fin 2))
    {ν : Perm (Fin 4)} (hν : ν 3 = 3) (h : C.partner (.inr (.inr 0)) = .inr (.inr 1))
    (hm : C.map (.inr (.inr 0)) = ν) :
    ∃ D : Context τ B, P.assemble C = (P.join ν hν).assemble D := by
  have hface : ∀ b, (P.join ν hν).portFace b = P.portFace (.inl b) := fun b =>
    Sum.inl_injective ((P.join ν hν).inl_portFace b)
  refine Patch.exists_eq_assemble (P.join ν hν) _ fun i g hi => ?_
  change P.joinPartner ν (.inl i) = .inl g at hi
  change _ ∧ _ = P.joinMap ν (.inl i)
  rcases hp : P.partner (.inl i) with k | (b | q)
  · simp only [joinPartner, hp, joinTarget, Sum.inl.injEq] at hi
    subst hi
    have := P.assemble_inner C hp
    exact ⟨this.1, by simpa [joinMap, joinTarget, hp] using this.2⟩
  · simp [joinPartner, hp, joinTarget] at hi
  · have hc : P.portFace (.inr q) = i := Sum.inl_injective
      ((P.inl_portFace _).trans (by rw [← hp, P.partner_partner]))
    have hmi : P.map (.inl i) = (P.map (.inr (.inr q)))⁻¹ := by
      rw [← hc, P.inl_portFace, P.map_partner]
    obtain ⟨h1, h2⟩ := P.assemble_embed C (.inr (.inr q))
    simp only [embed, hc] at h1 h2
    obtain rfl | rfl : q = 0 ∨ q = 1 := (by omega)
    · simp only [joinPartner, hp, joinTarget, if_true, Sum.inl.injEq] at hi
      subst hi
      simp only [h, hm] at h1 h2
      rw [h1, h2]
      exact ⟨rfl, by simp [joinMap, joinTarget, hp, hmi]⟩
    · simp only [joinPartner, hp, joinTarget, Fin.reduceEq, if_false, Sum.inl.injEq] at hi
      subst hi
      have h' : C.partner (.inr (.inr 1)) = .inr (.inr 0) := by rw [← h, C.partner_partner]
      have hm' : C.map (.inr (.inr 1)) = ν⁻¹ := by rw [← h, C.map_partner, hm]
      simp only [h', hm'] at h1 h2
      rw [h1, h2]
      exact ⟨rfl, by simp [joinMap, joinTarget, hp, hmi]⟩

end Join

end TetrahedralGluing
