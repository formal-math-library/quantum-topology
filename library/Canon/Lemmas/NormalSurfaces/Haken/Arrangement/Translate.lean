/-
Translations of a lifted naming.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.LiftNaming

/-!
# Translations of the lift

An element of the group moves the copies of the tetrahedra of a lifted gluing from the left, so
it moves the flags of lifted coordinates, and with them the regions, the traces, their steps and
twins, and the components.

## Main definitions

* `NormalSurfaces.Haken.translate`: a moved flag.
* `NormalSurfaces.Haken.translateRegion`: a moved region or trace.

## Main results

* `NormalSurfaces.Haken.exists_eq_translate`: flags over one flag are translates.
* `NormalSurfaces.Haken.Naming.traceSetoid_translate`, `Naming.patchSetoid_translate`,
  `Naming.twin_translate`, `NormalSurfaces.Haken.flagSetoid_translate`: what is kept.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ}

/-- The flag moved by `k`. -/
def translate (k : G) (ψ : CellFlag (liftCoordinates G x)) : CellFlag (liftCoordinates G x) :=
  liftFlag (flagBelow ψ) (k * ψ.tetrahedron.2)

/-- The pair of a flag and a number moved by `k`. -/
def translateRegion (k : G) (p : CellFlag (liftCoordinates G x) × ℕ) :
    CellFlag (liftCoordinates G x) × ℕ :=
  (translate k p.1, p.2)

omit [Group G] in
/-- A flag of the lift is told by the flag below and its copy. -/
theorem eq_of_flagBelow {ψ ψ' : CellFlag (liftCoordinates G x)}
    (h : flagBelow ψ = flagBelow ψ') (he : ψ.tetrahedron.2 = ψ'.tetrahedron.2) : ψ = ψ' :=
  CellFlag.ext (Prod.ext (congrArg CellFlag.tetrahedron h :) he) (congrArg CellFlag.face h :)
    (congrArg CellFlag.corner h :) (congrArg CellFlag.far h :) (congrArg CellFlag.index h :)

/-- A moved flag lies over the same flag. -/
@[simp]
theorem flagBelow_translate (k : G) (ψ : CellFlag (liftCoordinates G x)) :
    flagBelow (translate k ψ) = flagBelow ψ :=
  rfl

/-- The tetrahedron of a moved flag. -/
theorem tetrahedron_translate (k : G) (ψ : CellFlag (liftCoordinates G x)) :
    (translate k ψ).tetrahedron = (ψ.tetrahedron.1, k * ψ.tetrahedron.2) :=
  rfl

/-- The unit moves no flag. -/
theorem translate_one (ψ : CellFlag (liftCoordinates G x)) : translate 1 ψ = ψ :=
  eq_of_flagBelow rfl (one_mul _)

/-- Translations compose. -/
theorem translate_mul (a b : G) (ψ : CellFlag (liftCoordinates G x)) :
    translate (a * b) ψ = translate a (translate b ψ) :=
  eq_of_flagBelow rfl (mul_assoc _ _ _)

/-- The inverse moves back. -/
theorem translate_inv_translate (k : G) (ψ : CellFlag (liftCoordinates G x)) :
    translate k⁻¹ (translate k ψ) = ψ := by
  rw [← translate_mul, inv_mul_cancel, translate_one]

/-- A translation is injective on flags. -/
theorem translate_injective (k : G) : Function.Injective (translate (x := x) k) :=
  fun ψ ψ' h => (translate_inv_translate k ψ).symm.trans
    ((congrArg _ h).trans (translate_inv_translate k ψ'))

/-- Translations of regions compose. -/
theorem translateRegion_mul (a b : G) (p : CellFlag (liftCoordinates G x) × ℕ) :
    translateRegion a (translateRegion b p) = translateRegion (a * b) p :=
  Prod.ext (translate_mul a b p.1).symm rfl

/-- A translation of a region in one copy. -/
theorem translateRegion_liftFlag (a b : G) (φ : CellFlag x) (h : ℕ) :
    translateRegion a (liftFlag φ b, h) = (liftFlag φ (a * b), h) :=
  rfl

/-- The unit moves no region. -/
theorem translateRegion_one (p : CellFlag (liftCoordinates G x) × ℕ) :
    translateRegion 1 p = p :=
  Prod.ext (translate_one p.1) rfl

/-- The inverse moves regions back. -/
theorem translateRegion_inv_translateRegion (k : G) (p : CellFlag (liftCoordinates G x) × ℕ) :
    translateRegion k⁻¹ (translateRegion k p) = p :=
  Prod.ext (translate_inv_translate k p.1) rfl

/-- A translation is injective on regions. -/
theorem translateRegion_injective (k : G) : Function.Injective (translateRegion (x := x) k) :=
  fun _ _ h => Prod.ext (translate_injective k (congrArg Prod.fst h)) (congrArg Prod.snd h :)

/-- A translation that fixes a flag is trivial. -/
theorem eq_one_of_translate_eq {k : G} {ψ : CellFlag (liftCoordinates G x)}
    (h : translate k ψ = ψ) : k = 1 :=
  mul_eq_right.1 (congrArg (fun φ : CellFlag (liftCoordinates G x) => φ.tetrahedron.2) h)

/-- **Flags over one flag are translates.** -/
theorem exists_eq_translate {ψ ψ' : CellFlag (liftCoordinates G x)}
    (h : flagBelow ψ = flagBelow ψ') : ∃ k : G, ψ' = translate k ψ :=
  ⟨ψ'.tetrahedron.2 * ψ.tetrahedron.2⁻¹,
    eq_of_flagBelow h.symm (inv_mul_cancel_right _ _).symm⟩

omit [Group G] in
/-- A flag at a point is in the tetrahedron of its edge. -/
theorem tetrahedron_flagAt {σ : Type} {y : σ × Fin 10 → ℕ} (o : OrientedEdge σ) (c : Fin 4)
    (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2) (i : ℕ) (hi : i < edgeCount y o) :
    (flagAt y o c hca hcb i hi).tetrahedron = o.1.1 := by
  unfold flagAt
  split_ifs <;> rfl

/-- The change of the face commutes with translations. -/
theorem translate_sideFlip (k : G) (ψ : CellFlag (liftCoordinates G x)) :
    (translate k ψ).sideFlip = translate k ψ.sideFlip := by
  refine eq_of_flagBelow ?_ ?_
  · rw [flagBelow_sideFlip, flagBelow_translate, flagBelow_translate, flagBelow_sideFlip]
  · have ht : ∀ φ : CellFlag (liftCoordinates G x), φ.sideFlip.tetrahedron = φ.tetrahedron :=
      fun φ => tetrahedron_flagAt φ.edge _ _ _ φ.index φ.index_lt_edgeCount
    rw [ht, tetrahedron_translate, tetrahedron_translate, ht]

variable (hκ : ∀ f, κ f * κ (g.partner f) = 1)
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}

/-- The change of the tetrahedron commutes with translations. -/
theorem translate_sheetFlip (k : G) (ψ : CellFlag (liftCoordinates G x)) :
    (liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) (translate k ψ) =
      translate k ((liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) ψ) :=
  eq_of_flagBelow rfl (mul_assoc _ _ _)

/-- Components go to components. -/
theorem flagSetoid_translate (k : G) {ψ ψ' : CellFlag (liftCoordinates G x)}
    (h : flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) ψ ψ') :
    flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) (translate k ψ) (translate k ψ') := by
  refine (flagSetoid_le (r := (flagSetoid (endPerm (liftCoordinates G x))
    (sidePerm (liftCoordinates G x))
    ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))).comap (translate k))
    (fun ψ => ?_) (fun ψ => ?_) (fun ψ => ?_)) h <;> rw [Setoid.comap_rel]
  · exact flagSetoid_apply₀ (endPerm _) _ _ (translate k ψ)
  · rw [sidePerm_apply, ← translate_sideFlip]
    exact flagSetoid_apply₁ _ (sidePerm _) _ (translate k ψ)
  · rw [sheetPerm_apply, ← translate_sheetFlip hκ (hx := hx)]
    exact flagSetoid_apply₂ _ _ ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
      (translate k ψ)

namespace Naming

variable (N : Naming g hx)

/-- The heights do not see translations. -/
theorem flagHeight_translate (k : G) (s : Fin 3) (ψ : CellFlag (liftCoordinates G x)) :
    flagHeight ((N.lift hκ).names s) (translate k ψ) = flagHeight ((N.lift hκ).names s) ψ := by
  simp only [N.flagHeight_names_lift hκ, flagBelow_translate]

/-- Traces go to traces. -/
theorem isTrace_translate (k : G) (p : CellFlag (liftCoordinates G x) × ℕ) :
    (N.lift hκ).IsTrace (translateRegion k p).1 (translateRegion k p).2 ↔
      (N.lift hκ).IsTrace p.1 p.2 := by
  simp only [translateRegion, N.isTrace_lift hκ, flagBelow_translate]

/-- Regions go to regions. -/
theorem isRegion_translate (k : G) (p : CellFlag (liftCoordinates G x) × ℕ) :
    (N.lift hκ).IsRegion (translateRegion k p).1 (translateRegion k p).2 ↔
      (N.lift hκ).IsRegion p.1 p.2 := by
  simp only [translateRegion, N.isRegion_lift hκ, flagBelow_translate]

/-- Steps of traces go to steps. -/
theorem traceStep_translate {p q : CellFlag (liftCoordinates G x) × ℕ} (k : G)
    (h : (N.lift hκ).TraceStep p q) :
    (N.lift hκ).TraceStep (translateRegion k p) (translateRegion k q) := by
  obtain ⟨ψ, v⟩ := p
  have hc : ∀ a b, CrossesSide ψ ((N.lift hκ).names a) ((N.lift hκ).names b) v →
      CrossesSide (translate k ψ) ((N.lift hκ).names a) ((N.lift hκ).names b) v := fun a b h => by
    simpa only [CrossesSide, N.flagHeight_translate hκ] using h
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact Or.inl ⟨hc 0 1 h, rfl⟩
  · refine Or.inr (Or.inl ⟨hc 0 2 h, ?_⟩)
    refine Prod.ext (translate_sideFlip k ψ).symm ?_
    simp only [translateRegion, N.total_lift hκ, (sideHeight_flagBelow _ _ _).2,
      flagBelow_translate]
  · exact Or.inr (Or.inr ⟨hc 1 2 h, Prod.ext (translate_sheetFlip hκ (hx := hx) k ψ).symm rfl⟩)

/-- Trace curves go to trace curves. -/
theorem traceSetoid_translate (k : G) {p q : CellFlag (liftCoordinates G x) × ℕ}
    (h : (N.lift hκ).traceSetoid p q) :
    (N.lift hκ).traceSetoid (translateRegion k p) (translateRegion k q) := by
  induction h with
  | rel p q h => exact Relation.EqvGen.rel _ _ (N.traceStep_translate hκ k h)
  | refl p => exact Setoid.refl' _ _
  | symm p q _ ih => exact Setoid.symm' _ ih
  | trans p q r _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- Patches go to patches. -/
theorem patchSetoid_translate (k : G) {p q : CellFlag (liftCoordinates G x) × ℕ}
    (h : (N.lift hκ).patchSetoid p q) :
    (N.lift hκ).patchSetoid (translateRegion k p) (translateRegion k q) := by
  induction h with
  | rel p q h =>
    obtain ⟨ψ, v⟩ := p
    have hc : ∀ a b, Surrounds ψ ((N.lift hκ).names a) ((N.lift hκ).names b) v →
        Surrounds (translate k ψ) ((N.lift hκ).names a) ((N.lift hκ).names b) v := fun a b h => by
      simpa only [Surrounds, N.flagHeight_translate hκ] using h
    refine Relation.EqvGen.rel _ _ ?_
    rcases h with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩
    · exact Or.inl ⟨hc 0 1 hs, rfl⟩
    · refine Or.inr (Or.inl ⟨hc 0 2 hs, ?_⟩)
      refine Prod.ext (translate_sideFlip k ψ).symm ?_
      simp only [translateRegion, N.total_lift hκ, (sideHeight_flagBelow _ _ _).1,
        flagBelow_translate]
    · exact Or.inr (Or.inr ⟨hc 1 2 hs, Prod.ext (translate_sheetFlip hκ (hx := hx) k ψ).symm rfl⟩)
  | refl p => exact Setoid.refl' _ _
  | symm p q _ ih => exact Setoid.symm' _ ih
  | trans p q r _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- **Twins go to twins.** -/
theorem twin_translate (k : G) (p : CellFlag (liftCoordinates G x) × ℕ) :
    (N.lift hκ).twin (translateRegion k p) = translateRegion k ((N.lift hκ).twin p) := by
  have hb₁ := N.twin_below hκ (translateRegion k p)
  have hb₂ := N.twin_below hκ p
  simp only [translateRegion, flagBelow_translate] at hb₁
  rw [← hb₂] at hb₁
  simp only [Prod.mk.injEq] at hb₁
  have ht : ∀ q : CellFlag (liftCoordinates G x) × ℕ,
      ((N.lift hκ).twin q).1.tetrahedron = q.1.tetrahedron := fun q => by
    unfold twin upperTwin upperFlag lowerFlag
    split_ifs <;> first | rfl | exact tetrahedron_flagAt _ _ _ _ _ (by assumption)
  refine Prod.ext (eq_of_flagBelow ?_ ?_) hb₁.2
  · simp only [translateRegion, flagBelow_translate]
    exact hb₁.1
  · simp only [translateRegion, tetrahedron_translate, ht]

end Naming

end NormalSurfaces.Haken
