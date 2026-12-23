/-
Finite sides at the heights of the names.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.TowardName
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.TwinSheet
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Translate
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.FiniteSide

/-!
# Finite sides at the heights of the names

A finite side has at the height of a name the value of the side of its boundary towards that
height.  If no trace of the boundary runs between an arc and a point, then a finite side contains
no arc and no point, so twins that bound such sides lie on the same geometric sides.  A curve
through infinitely many traces runs between an arc and a point somewhere, as it leaves its
tetrahedron only there.

## Main results

* `NormalSurfaces.Haken.Naming.IsFiniteSide.eq_toward`: the value at the height of a name.
* `NormalSurfaces.Haken.Naming.IsFiniteSide.eq_not_of_noPoint`: same geometric sides.
* `NormalSurfaces.Haken.Naming.exists_crossesSide_of_infinite`: infinite curves change tetrahedra.
* `NormalSurfaces.Haken.Naming.IsFiniteSide.translate`: translates of finite sides.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}

/-- **At the height of a name a side has the value of the side of its trace towards it**, when
the flag has no other trace of its boundary. -/
theorem IsFiniteSide.eq_toward {C : Set (CellFlag x × ℕ)} {f : CellFlag x × ℕ → Bool}
    (hf : N.IsFiniteSide C f) {φ : CellFlag x} {v : ℕ} (hv : N.IsTrace φ v)
    (hone : ∀ w, (φ, w) ∈ C → w = v) (s : Fin 3) {j : Bool} (hj : N.IsToward s (φ, v) j) :
    f (φ, flagHeight (N.names s) φ) = f (traceSide (φ, v) j) := by
  have hside : (traceSide (φ, v) j).2 = v ∨ (traceSide (φ, v) j).2 = v + 1 := by
    unfold traceSide
    dsimp only
    split_ifs <;> simp
  obtain ⟨w, hw⟩ : ∃ w, traceSide (φ, v) j = (φ, w) := ⟨_, rfl⟩
  unfold IsToward at hj
  rw [hw] at hj hside ⊢
  dsimp only at hj hside
  refine eq_of_forall_trace (fun u => f (φ, u)) (N.isRegion_flagHeight s φ)
    (by rcases hside with e | e <;> rw [e]; exacts [hv.isRegion.1, hv.isRegion.2])
    fun u h₁ h₂ hu => ?_
  by_contra hne
  obtain rfl := hone u ((hf.jump φ u hu).1 hne)
  omega

/-- **Twins that bound finite sides without points lie on the same geometric sides.** -/
theorem IsFiniteSide.eq_not_of_noPoint {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2)
    (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
    (hinf : ∀ φ : CellFlag x,
      {ψ | flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) φ ψ}.Infinite)
    {f f₂ : CellFlag x × ℕ → Bool} (hf : N.IsFiniteSide (N.traceClass p) f)
    (hf₂ : N.IsFiniteSide (N.traceClass (N.twin p)) f₂)
    (hno : ∀ q, N.traceSetoid p q → ¬ CrossesSide q.1 N.arc N.point q.2) {i j : Bool}
    (hj : f (traceSide p j) = true) (hi : f₂ (traceSide (N.twin p) i) = true) : i = !j := by
  -- neither side contains a point
  have hpoint : ∀ {C : Set (CellFlag x × ℕ)} {h : CellFlag x × ℕ → Bool}, N.IsFiniteSide C h →
      (∀ q ∈ C, N.IsTrace q.1 q.2 → ¬ CrossesSide q.1 N.arc N.point q.2) →
      ∀ φ, h (φ, flagHeight N.point φ) = false := by
    intro C h hh hC φ
    have harc : ∀ ψ, h (ψ, flagHeight N.arc ψ) = h (ψ, flagHeight N.point ψ) := fun ψ =>
      eq_of_forall_trace (fun u => h (ψ, u)) (N.isRegion_flagHeight 1 ψ)
        (N.isRegion_flagHeight 2 ψ) fun u h₁ h₂ hu => by
          by_contra hne
          exact hC _ ((hh.jump ψ u hu).1 hne) hu (show ¬ (u < flagHeight N.arc ψ ↔
            u < flagHeight N.point ψ) from fun e => by
              change min (flagHeight N.arc ψ) (flagHeight N.point ψ) ≤ u at h₁
              change u < max (flagHeight N.arc ψ) (flagHeight N.point ψ) at h₂
              omega)
    let F : CellFlag x → Bool := fun ψ => h (ψ, flagHeight N.point ψ)
    have hF : ∀ ψ, flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) φ ψ → F φ = F ψ := by
      refine fun ψ hr => flagSetoid_le (r := Setoid.ker F) ?_ ?_ ?_ hr <;> intro χ
      · show F χ = F χ.endFlip
        rw [show F χ.endFlip = h (χ.endFlip, flagHeight N.point χ.endFlip) from rfl, ← harc,
          show F χ = h (χ, flagHeight N.point χ) from rfl, ← harc,
          (N.flagHeight_piece_endFlip χ).2]
        exact hh.patch _ _ (.rel _ _ (Or.inl ⟨(surrounds_self χ N.piece N.arc).2, rfl⟩))
      · show F χ = F χ.sideFlip
        rw [show F χ.sideFlip = h (χ.sideFlip, flagHeight N.point χ.sideFlip) from rfl,
          (N.flagHeight_piece_sideFlip χ).2]
        exact hh.patch _ _
          (.rel _ _ (Or.inr (Or.inl ⟨(surrounds_self χ N.piece N.point).2, rfl⟩)))
      · show F χ = F (g.sheetFlip hx χ)
        rw [show F (g.sheetFlip hx χ) = h (g.sheetFlip hx χ,
          flagHeight N.point (g.sheetFlip hx χ)) from rfl, (N.flagHeight_arc_sheetFlip χ).2]
        exact hh.patch _ _
          (.rel _ _ (Or.inr (Or.inr ⟨(surrounds_self χ N.arc N.point).2, rfl⟩)))
    by_contra hne
    rw [Bool.not_eq_false] at hne
    refine hinf φ ((hh.finite.image Prod.fst).subset fun ψ hψ => ?_)
    exact ⟨(ψ, flagHeight N.point ψ), (hF ψ hψ).symm.trans hne, rfl⟩
  -- so at the trace neither side is towards the point
  obtain ⟨φ, v⟩ := p
  have hone : ∀ w, (φ, w) ∈ N.traceClass (φ, v) → w = v := fun w hw =>
    hf.eq_of_flag hexact hp hw (Setoid.refl' _ _)
  have ht := N.isTrace_twin hp
  have hone₂ : ∀ w, ((N.twin (φ, v)).1, w) ∈ N.traceClass (N.twin (φ, v)) →
      w = (N.twin (φ, v)).2 := fun w hw =>
    hf₂.eq_of_flag hexact ht hw (Setoid.refl' _ _)
  have htw : ∀ q, q ∈ N.traceClass (N.twin (φ, v)) → N.IsTrace q.1 q.2 →
      ¬ CrossesSide q.1 N.arc N.point q.2 := fun q hq hqt hc => by
    have h' := N.twin_traceSetoid hq
    rw [N.twin_twin hp] at h'
    exact hno _ h' (N.crossesSide_twin (s := 1) (t := 2) hc)
  have h₁ : ¬ N.IsToward 2 (φ, v) j := fun ht₂ => by
    have := (hf.eq_toward hp hone 2 ht₂).symm.trans (hpoint hf (fun q hq _ => hno q hq) φ)
    rw [hj] at this
    exact Bool.noConfusion this
  have h₂ : ¬ N.IsToward 2 (N.twin (φ, v)) i := fun ht₂ => by
    have := (hf₂.eq_toward ht hone₂ 2 ht₂).symm.trans (hpoint hf₂ htw _)
    rw [hi] at this
    exact Bool.noConfusion this
  rcases Bool.eq_or_eq_not i j with rfl | rfl
  · refine absurd ?_ h₁
    rwa [← N.isToward_twin 2 hp, isToward_not]
  · rfl

/-- **An infinite trace curve runs between an arc and a point**, when every tetrahedron has
finitely many flags. -/
theorem exists_crossesSide_of_infinite {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2)
    (hinf : {q | N.traceSetoid p q}.Infinite) :
    ∃ q, N.traceSetoid p q ∧ CrossesSide q.1 N.arc N.point q.2 := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hkey : ∀ a b, N.traceSetoid a b →
      N.traceSetoid p a → b.1.tetrahedron = a.1.tetrahedron := by
    intro a b h
    induction h with
    | rel a b h =>
      intro ha
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hc, -⟩
      · rfl
      · exact tetrahedron_flagAt _ _ _ _ _ a.1.index_lt_edgeCount
      · exact absurd hc (hno a ha)
    | refl a => exact fun _ => rfl
    | symm a b h ih => exact fun hb => (ih (Setoid.trans' _ hb (Setoid.symm' _ h))).symm
    | trans a b c h h' ih ih' =>
      exact fun ha => (ih' (Setoid.trans' _ ha h)).trans (ih ha)
  refine hinf ((finite_regions (N := N) (finite_setOf_tetrahedron_eq x p.1.tetrahedron)).subset
    fun q hq => ?_)
  exact ⟨hkey p q hq (Setoid.refl' _ _),
    ((N.isTrace_iff_of_traceSetoid hq).1 hp).isRegion.1⟩

section Translate

variable {G : Type} [Group G] {κ : τ × Fin 4 → G} (hκ : ∀ f, κ f * κ (g.partner f) = 1)

/-- **A translate of a finite side is the finite side of the translated boundary.** -/
theorem IsFiniteSide.translate {p : CellFlag (liftCoordinates G x) × ℕ}
    {f : CellFlag (liftCoordinates G x) × ℕ → Bool}
    (hf : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f) (k : G) :
    (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass (translateRegion k p))
      fun r => f (translateRegion k⁻¹ r) where
  patch a b h := hf.patch _ _ (N.patchSetoid_translate hκ k⁻¹ h)
  region a ha := (N.isRegion_translate hκ k⁻¹ a).1 (hf.region _ ha)
  finite := hf.finite.preimage (translateRegion_injective k⁻¹).injOn
  jump φ v hv := by
    refine (hf.jump (Haken.translate k⁻¹ φ) v ((N.isTrace_translate hκ k⁻¹ (φ, v)).2 hv)).trans
      ⟨fun h => ?_, fun h => ?_⟩
    · have h' := N.traceSetoid_translate hκ k h
      rwa [show ((Haken.translate k⁻¹ φ, v) : CellFlag (liftCoordinates G x) × ℕ) =
        translateRegion k⁻¹ (φ, v) from rfl, translateRegion_mul, mul_inv_cancel,
        translateRegion_one] at h'
    · have h' := N.traceSetoid_translate hκ k⁻¹ h
      rwa [translateRegion_inv_translateRegion] at h'

end Translate

end NormalSurfaces.Haken.Naming
