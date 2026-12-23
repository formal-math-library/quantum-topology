/-
The translates of the side of a closed trace curve.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.InnerSides
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.SameSides

/-!
# Translates of a side

Two finite sides with equally many regions, of different trace curves, share no region: one side
would contain the other.  So the translates of the side of a closed trace curve are equal or
disjoint, and a translation keeps the side exactly when it keeps the curve.  These translations
act freely, so above each region below the side lies one region of the side for each of them, and
they are the same for the twin curve.

## Main results

* `NormalSurfaces.Haken.Naming.IsFiniteSide.eq_false_of_ncard_eq`: equally large sides are
  disjoint.
* `NormalSurfaces.Haken.Naming.IsFiniteSide.translate_eq_of_mem`: translates that meet are equal.
* `NormalSurfaces.Haken.Naming.IsFiniteSide.card_shadow_mul`: the chosen flags below.
* `NormalSurfaces.Haken.Naming.traceSetoid_translate_twin_iff`: the translations keeping twins.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}

/-- **Equally large finite sides of different trace curves are disjoint.** -/
theorem IsFiniteSide.eq_false_of_ncard_eq
    (hinf : ∀ φ : CellFlag x,
      {ψ | flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) φ ψ}.Infinite)
    {p q : CellFlag x × ℕ} {f f' : CellFlag x × ℕ → Bool}
    (hp : N.IsTrace p.1 p.2) (hq : N.IsTrace q.1 q.2)
    (hf : N.IsFiniteSide (N.traceClass p) f) (hf' : N.IsFiniteSide (N.traceClass q) f')
    (hne : ¬ N.traceSetoid p q) (hcard : {r | f r = true}.ncard = {r | f' r = true}.ncard)
    {r : CellFlag x × ℕ} (hr : f r = true) : f' r = false := by
  -- neither curve runs inside the other side
  have hout : ∀ {a b : CellFlag x × ℕ} {e e' : CellFlag x × ℕ → Bool},
      N.IsTrace a.1 a.2 → N.IsTrace b.1 b.2 → N.IsFiniteSide (N.traceClass a) e →
      N.IsFiniteSide (N.traceClass b) e' → ¬ N.traceSetoid a b →
      {r | e r = true}.ncard = {r | e' r = true}.ncard → e b = false := by
    intro a b e e' ha hb he he' hab hc
    by_contra hin
    rw [Bool.not_eq_false] at hin
    have hset := Set.eq_of_subset_of_ncard_le
      (fun r (h : e' r = true) => show r ∈ {r | e r = true} from
        he.le_of_mem hinf ha hb he' hab hin h) hc.le he.finite
    have hee : e' = e := funext fun r => Bool.eq_iff_iff.2 (Set.ext_iff.1 hset r)
    subst hee
    exact hab (Setoid.symm' _ ((he'.jump a.1 a.2 ha).1
      ((he.jump a.1 a.2 ha).2 (Setoid.refl' (N.traceSetoid) a))))
  have h₁ : f q = false := hout hp hq hf hf' hne hcard
  have h₂ : f' p = false := hout hq hp hf' hf (fun h => hne (Setoid.symm' _ h)) hcard.symm
  have h := ((hf.combine hf' and rfl).congr (D := ∅) fun φ v hv => ?_).eq_false hinf
    (fun _ _ _ h => h) r
  · simpa [hr] using h
  refine iff_of_false (fun h => h ?_) id
  by_cases hP : N.traceSetoid p (φ, v)
  · obtain ⟨a, b⟩ := hf'.eq_of_notMem hp
      (fun r hr hrq => hne (Setoid.trans' _ hr (Setoid.symm' _ hrq))) hP
    simp only [a, b, h₂, Bool.and_false]
  by_cases hQ : N.traceSetoid q (φ, v)
  · obtain ⟨a, b⟩ := hf.eq_of_notMem hq
      (fun r hr hrp => hne (Setoid.trans' _ hrp (Setoid.symm' _ hr))) hQ
    simp only [a, b, h₁, Bool.false_and]
  · simp only [not_not.1 fun h => hP ((hf.jump φ v hv).1 h),
      not_not.1 fun h => hQ ((hf'.jump φ v hv).1 h)]

section Lift

variable {G : Type} [Group G] {κ : τ × Fin 4 → G} {hκ : ∀ f, κ f * κ (g.partner f) = 1}

/-- A translation keeps the curve of a twin exactly when it keeps the curve. -/
theorem traceSetoid_translate_twin_iff {p : CellFlag (liftCoordinates G x) × ℕ}
    (hp : (N.lift hκ).IsTrace p.1 p.2) (k : G) :
    (N.lift hκ).traceSetoid ((N.lift hκ).twin p) (translateRegion k ((N.lift hκ).twin p)) ↔
      (N.lift hκ).traceSetoid p (translateRegion k p) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> have h' := (N.lift hκ).twin_traceSetoid h
  · rwa [N.twin_translate hκ, (N.lift hκ).twin_twin hp] at h'
  · rwa [N.twin_translate hκ] at h'

variable {p : CellFlag (liftCoordinates G x) × ℕ} {f : CellFlag (liftCoordinates G x) × ℕ → Bool}

/-- Finitely many translations keep a curve with a finite side. -/
theorem IsFiniteSide.finite_stabiliser (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hf : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f) :
    {k : G | (N.lift hκ).traceSetoid p (translateRegion k p)}.Finite := by
  have hinj : Function.Injective fun a : G => translateRegion a p := fun a b h => by
    have h' := congrArg (fun q : CellFlag (liftCoordinates G x) × ℕ => q.1.tetrahedron.2) h
    exact mul_right_cancel h'
  exact ((hf.finite_traceClass hp).preimage hinj.injOn).subset fun a ha => ha

variable (hinf : ∀ φ, {ψ | flagSetoid (endPerm (liftCoordinates G x))
  (sidePerm (liftCoordinates G x)) ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
  φ ψ}.Infinite)
include hinf

/-- A translation that keeps the curve keeps its side. -/
theorem IsFiniteSide.translate_eq_of_traceSetoid
    (hf : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f) {k : G}
    (hk : (N.lift hκ).traceSetoid p (translateRegion k p))
    (r : CellFlag (liftCoordinates G x) × ℕ) : f (translateRegion k r) = f r := by
  have h := hf.translate hκ k
  rw [← traceClass_eq hk] at h
  have e := congrFun (h.unique hinf hf) (translateRegion k r)
  simpa only [translateRegion_inv_translateRegion] using e.symm

/-- A translation that takes a chosen region to a chosen one keeps the curve. -/
theorem IsFiniteSide.traceSetoid_of_translate (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hf : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f) {k : G}
    {r : CellFlag (liftCoordinates G x) × ℕ} (hr : f r = true)
    (hk : f (translateRegion k r) = true) :
    (N.lift hκ).traceSetoid p (translateRegion k p) := by
  by_contra hne
  have hcard : {r | f r = true}.ncard = {r | f (translateRegion k⁻¹ r) = true}.ncard :=
    (Set.ncard_preimage_of_injective_subset_range (s := {r | f r = true})
      (translateRegion_injective k⁻¹) fun r _ => ⟨translateRegion k r,
        translateRegion_inv_translateRegion k r⟩).symm
  have h := IsFiniteSide.eq_false_of_ncard_eq hinf hp ((N.isTrace_translate hκ k p).2 hp) hf
    (hf.translate hκ k) hne hcard hk
  rw [translateRegion_inv_translateRegion, hr] at h
  exact Bool.noConfusion h

/-- **Translates of a side that share a region are equal.** -/
theorem IsFiniteSide.translate_eq_of_mem (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hf : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f) {a b : G}
    {r : CellFlag (liftCoordinates G x) × ℕ} (ha : f (translateRegion a r) = true)
    (hb : f (translateRegion b r) = true) (r' : CellFlag (liftCoordinates G x) × ℕ) :
    f (translateRegion a r') = f (translateRegion b r') := by
  have e : ∀ r : CellFlag (liftCoordinates G x) × ℕ,
      translateRegion (b * a⁻¹) (translateRegion a r) = translateRegion b r := fun r => by
    rw [translateRegion_mul, inv_mul_cancel_right]
  rw [← e r', hf.translate_eq_of_traceSetoid hinf
    (hf.traceSetoid_of_translate hinf hp (k := b * a⁻¹) ha (by rwa [e]))]

/-- **Above every chosen flag below lies one chosen flag for each translation keeping the
curve.** -/
theorem IsFiniteSide.card_shadow_mul (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hf : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f) (s : Fin 3) :
    Nat.card {φ // shadow f (φ, flagHeight (N.names s) φ) = true} *
        Nat.card {k : G // (N.lift hκ).traceSetoid p (translateRegion k p)} =
      Nat.card {ψ // (N.lift hκ).chosenAt f s ψ = true} := by
  have hsh : ∀ φ : {φ // shadow f (φ, flagHeight (N.names s) φ) = true},
      ∃ a : G, f (liftFlag φ.1 a, flagHeight (N.names s) φ.1) = true := fun φ => by
    simpa [shadow] using φ.2
  choose a ha using hsh
  have hlift : ∀ ψ, (N.lift hκ).chosenAt f s ψ =
      f (ψ, flagHeight (N.names s) (flagBelow ψ)) := fun ψ => by
    unfold chosenAt
    rw [N.flagHeight_names_lift hκ]
  let B : (ψ : {ψ // (N.lift hκ).chosenAt f s ψ = true}) →
      {φ // shadow f (φ, flagHeight (N.names s) φ) = true} := fun ψ => ⟨flagBelow ψ.1, by
    rw [shadow_below f (ψ.1, flagHeight (N.names s) (flagBelow ψ.1))]
    exact ⟨1, by rw [translateRegion_one, ← hlift, ψ.2]⟩⟩
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun i => ⟨liftFlag i.1.1 (i.2.1 * a i.1), ?_⟩
      invFun := fun ψ => (B ψ, ⟨ψ.1.tetrahedron.2 * (a (B ψ))⁻¹, ?_⟩)
      left_inv := fun i => ?_
      right_inv := fun ψ => Subtype.ext ?_ }
  · rw [hlift]
    show f (liftFlag i.1.1 (i.2.1 * a i.1), flagHeight (N.names s) i.1.1) = true
    rw [← translateRegion_liftFlag, hf.translate_eq_of_traceSetoid hinf i.2.2]
    exact ha i.1
  · refine hf.traceSetoid_of_translate hinf hp (ha (B ψ)) ?_
    rw [translateRegion_liftFlag, inv_mul_cancel_right]
    exact (hlift ψ.1).symm.trans ψ.2
  · refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
    show i.2.1 * a i.1 * (a _)⁻¹ = i.2.1
    exact mul_inv_cancel_right _ _
  · show liftFlag (flagBelow ψ.1) (ψ.1.tetrahedron.2 * (a (B ψ))⁻¹ * a (B ψ)) = ψ.1
    rw [inv_mul_cancel_right]
    exact eq_of_flagBelow rfl rfl

end Lift

end NormalSurfaces.Haken.Naming
