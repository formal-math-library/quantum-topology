/-
The regluing outside a side of a trace curve and its twin.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.MiddleColour

/-!
# The regluing outside a side

Let a set of regions, whole patches, end at the traces of a trace curve and of its twin and at no
others, and let twins lie on it on opposite sides.  The regions outside it are the kept layer of a
regluing without copies.  This regluing is tight when upstairs all trace curves are infinite and
every component of the set ends at one curve and its twin.

## Main definitions

* `NormalSurfaces.Haken.Naming.bandSetoid`: regions joined without crossing an end of a set.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.isTight_lift_of_band`: tightness outside a side.
* `NormalSurfaces.Haken.Naming.exists_regluing_of_band`: the tight regluing outside a side.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}

/-- Regions joined through patches and straight ahead across the traces where `V` does not
change. -/
def bandSetoid (N : Naming g hx) (V : CellFlag x × ℕ → Bool) : Setoid (CellFlag x × ℕ) :=
  Relation.EqvGen.setoid fun a b => N.patchSetoid a b ∨
    ∃ q j, N.IsTrace q.1 q.2 ∧ ¬ jumpsIn V q ∧ a = traceSide q j ∧ b = traceSide q (!j)

variable {G : Type} [Group G] {κ : τ × Fin 4 → G}

namespace Regluing

variable {N : Naming g hx} {u : τ → Fin 4 → ZMod 2} {R : N.Regluing u}
  {U : CellFlag x × ℕ → Bool}

/-- The points outside a side and on it make all points. -/
theorem card_node_add_of_band [Finite τ] (hcopy : ∀ r, R.mem true r = false)
    (hkept : ∀ r, R.mem false r = !U r) :
    Nat.card R.Node + Nat.card {φ : CellFlag x // U (φ, flagHeight N.point φ) = true} =
      Nat.card (CellFlag x) := by
  have key : ∀ ℓ φ, R.mem ℓ (φ, flagHeight N.point φ) = true ↔
      ℓ = false ∧ ¬ U (φ, flagHeight N.point φ) = true := fun ℓ φ => by
    cases ℓ <;> simp [hcopy, hkept]
  let e : R.Node ≃ {φ : CellFlag x // ¬ U (φ, flagHeight N.point φ) = true} :=
    { toFun := fun n => ⟨n.1.2, ((key _ _).1 n.2).2⟩
      invFun := fun φ => ⟨(false, φ.1), (key _ _).2 ⟨rfl, φ.2⟩⟩
      left_inv := fun n => Subtype.ext (Prod.ext ((key _ _).1 n.2).1.symm rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, add_comm, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl _)

/-- **A regluing outside a side is tight** when upstairs all trace curves are infinite and every
component of the side ends at one curve and its twin. -/
theorem isTight_lift_of_band {hκ : ∀ f, κ f * κ (g.partner f) = 1}
    (hcopy : ∀ r, R.mem true r = false) (hkept : ∀ r, R.mem false r = !U r)
    (hinf : ∀ p, (N.lift hκ).IsTrace p.1 p.2 → {q | (N.lift hκ).traceSetoid p q}.Infinite)
    (hfold : ∀ q j, N.IsTrace q.1 q.2 → jumpsIn U q → U (traceSide q j) = true →
      U (traceSide (N.twin q) (!j)) = true)
    (hboundary : ∀ a b i j, (N.lift hκ).IsTrace a.1 a.2 → (N.lift hκ).IsTrace b.1 b.2 →
      jumpsIn (fun r => U (flagBelow r.1, r.2)) a → jumpsIn (fun r => U (flagBelow r.1, r.2)) b →
      U (traceSide (flagBelow a.1, a.2) i) = true → U (traceSide (flagBelow b.1, b.2) j) = true →
      (N.lift hκ).bandSetoid (fun r => U (flagBelow r.1, r.2)) (traceSide a i) (traceSide b j) →
      (N.lift hκ).traceSetoid a b ∨ (N.lift hκ).traceSetoid ((N.lift hκ).twin a) b)
    (htwins : ∀ a i, (N.lift hκ).IsTrace a.1 a.2 →
      jumpsIn (fun r => U (flagBelow r.1, r.2)) a → U (traceSide (flagBelow a.1, a.2) i) = true →
      (N.lift hκ).bandSetoid (fun r => U (flagBelow r.1, r.2)) (traceSide a i)
        (traceSide ((N.lift hκ).twin a) (!i))) :
    (R.lift hκ).IsTight := by
  let U' : CellFlag (liftCoordinates G x) × ℕ → Bool := fun r => U (flagBelow r.1, r.2)
  have hl : ∀ q, jumpsIn ((R.lift hκ).mem false) q ↔ jumpsIn U' q := fun q => by
    simp only [jumpsIn, Regluing.lift, hkept, U', ne_eq, Bool.not_inj_iff]
  have hlcopy : ∀ q, ¬ jumpsIn ((R.lift hκ).mem true) q := fun q h => by
    simp only [jumpsIn, Regluing.lift, hcopy, ne_eq, not_true_eq_false] at h
  have hcomp : (R.lift hκ).componentSetoid false = (N.lift hκ).bandSetoid U' :=
    congrArg Relation.EqvGen.setoid (funext fun a => funext fun b => propext
      (or_congr_right (exists_congr fun q => exists_congr fun j =>
        and_congr_right fun _ => and_congr_left fun _ => not_congr (hl q))))
  have habsent : ∀ q, jumpsIn ((R.lift hκ).mem false) q →
      U' (traceSide q (!presentSide ((R.lift hκ).mem false) q)) = true := fun q h => by
    have e := h.mem_presentSide.2
    generalize (!presentSide ((R.lift hκ).mem false) q) = i at e ⊢
    change R.mem false (traceSide (flagBelow q.1, q.2) i) = false at e
    show U (traceSide (flagBelow q.1, q.2) i) = true
    simpa only [hkept, Bool.not_eq_false'] using e
  refine
    { kept_twins := fun q hq h h' => ?_
      kept_boundary := fun a b ha hb h h' hab => ?_
      copy_boundary := fun q _ _ _ h => absurd h (hlcopy q)
      copy_finite := fun r _ h => ?_
      copy_twin := fun q _ h => absurd h (hlcopy q)
      finite_class := fun ℓ q hq _ hfin => absurd hfin (hinf q hq) }
  · have hside : U' (traceSide ((N.lift hκ).twin q)
        (!(!presentSide ((R.lift hκ).mem false) q))) = true := by
      have := hfold (flagBelow q.1, q.2) _ ((N.isTrace_lift hκ _ _).1 hq) ((hl q).1 h)
        (habsent q h)
      rwa [← N.twin_below hκ] at this
    have hside' := habsent _ h'
    have he : (!(!presentSide ((R.lift hκ).mem false) q)) =
        !presentSide ((R.lift hκ).mem false) ((N.lift hκ).twin q) :=
      (by decide : ∀ v : Bool → Bool, v true ≠ v false → ∀ i j, v i = true → v j = true → i = j)
        (fun i => U' (traceSide ((N.lift hκ).twin q) i))
        ((jumpsIn_iff U' ((N.lift hκ).twin q) true).1 ((hl _).1 h')) _ _ hside hside'
    rw [hcomp, ← he]
    exact htwins q _ hq ((hl q).1 h) (habsent q h)
  · rw [hcomp] at hab
    exact hboundary a b _ _ ha hb ((hl a).1 h) ((hl b).1 h') (habsent a h) (habsent b h') hab
  · change R.mem true (flagBelow r.1, r.2) = true at h
    rw [hcopy] at h
    exact absurd h Bool.false_ne_true

end Regluing

/-- **The regions outside a side of a trace curve and its twin make a tight regluing.** -/
theorem exists_regluing_of_band [Finite τ] (N : Naming g hx)
    (hκ : ∀ f, κ f * κ (g.partner f) = 1) {u : τ → Fin 4 → ZMod 2} (hu : IsVertexColour g x u)
    (hinf : ∀ p, (N.lift hκ).IsTrace p.1 p.2 → {q | (N.lift hκ).traceSetoid p q}.Infinite)
    {p₀ : CellFlag x × ℕ} (hp₀ : N.IsTrace p₀.1 p₀.2) {U : CellFlag x × ℕ → Bool}
    (hpatch : ∀ q r, N.patchSetoid q r → U q = U r)
    (hjump : ∀ q, N.IsTrace q.1 q.2 →
      (jumpsIn U q ↔ N.traceSetoid p₀ q ∨ N.traceSetoid (N.twin p₀) q))
    (hfold : ∀ q j, N.IsTrace q.1 q.2 → jumpsIn U q → U (traceSide q j) = true →
      U (traceSide (N.twin q) (!j)) = true)
    (hboundary : ∀ a b i j, (N.lift hκ).IsTrace a.1 a.2 → (N.lift hκ).IsTrace b.1 b.2 →
      jumpsIn (fun r => U (flagBelow r.1, r.2)) a → jumpsIn (fun r => U (flagBelow r.1, r.2)) b →
      U (traceSide (flagBelow a.1, a.2) i) = true → U (traceSide (flagBelow b.1, b.2) j) = true →
      (N.lift hκ).bandSetoid (fun r => U (flagBelow r.1, r.2)) (traceSide a i) (traceSide b j) →
      (N.lift hκ).traceSetoid a b ∨ (N.lift hκ).traceSetoid ((N.lift hκ).twin a) b)
    (htwins : ∀ a i, (N.lift hκ).IsTrace a.1 a.2 →
      jumpsIn (fun r => U (flagBelow r.1, r.2)) a → U (traceSide (flagBelow a.1, a.2) i) = true →
      (N.lift hκ).bandSetoid (fun r => U (flagBelow r.1, r.2)) (traceSide a i)
        (traceSide ((N.lift hκ).twin a) (!i))) :
    ∃ R : N.Regluing u, (∀ r, R.mem true r = false) ∧ (∀ r, R.mem false r = !U r) ∧
      (R.lift hκ).IsTight ∧
      Nat.card R.Node + Nat.card {φ : CellFlag x // U (φ, flagHeight N.point φ) = true} =
        Nat.card (CellFlag x) := by
  let m : Bool → CellFlag x × ℕ → Bool := fun ℓ r => !ℓ && !U r
  have hm : ∀ q, jumpsIn (m false) q ↔ jumpsIn U q := fun q => by simp [jumpsIn, m]
  have hcopy : ∀ q, ¬ jumpsIn (m true) q := fun q h => h rfl
  have htwin : ∀ q, N.IsTrace q.1 q.2 → jumpsIn U q → jumpsIn U (N.twin q) := fun q hq h => by
    refine (hjump _ (N.isTrace_twin hq)).2 (((hjump q hq).1 h).elim (fun e => Or.inr ?_)
      fun e => Or.inl ?_)
    · exact N.twin_traceSetoid e
    · simpa only [N.twin_twin hp₀] using N.twin_traceSetoid e
  obtain ⟨R, hR⟩ : ∃ R : N.Regluing u, R.mem = m := ⟨
    { mem := m
      patch := fun ℓ a b h => congrArg (fun v => !ℓ && !v) (hpatch a b h)
      twin := fun ℓ q hq h => by
        cases ℓ
        · exact ⟨false, (hm _).2 (htwin q hq ((hm q).1 h))⟩
        · exact absurd h (hcopy q)
      absent := fun _ _ _ _ => rfl
      side₀ := middleColour u p₀
      middle := fun ℓ q hq h => by
        cases ℓ
        · rcases (hjump q hq).1 ((hm q).1 h) with e | e
          · exact (middleColour_congr hu e).symm
          · exact ((middleColour_congr hu e).symm).trans (middleColour_twin hu hp₀)
        · exact absurd h (hcopy q)
      flip := false
      junction := fun ℓ ℓ' q hq h h' => by
        cases ℓ
        swap; · exact absurd h (hcopy q)
        cases ℓ'
        swap; · exact absurd h' (hcopy _)
        have hj := (jumpsIn_iff U q true).1 ((hm q).1 h)
        have hj' := (jumpsIn_iff U (N.twin q) true).1 ((hm _).1 h')
        show (!U (traceSide (N.twin q) true)) = ((!!U (traceSide q true)) ^^ false)
        cases e : U (traceSide q true)
        · have := hfold q false hq ((hm q).1 h)
            (by simpa [e] using hj.symm)
          simpa using this
        · have := hfold q true hq ((hm q).1 h) e
          cases e' : U (traceSide (N.twin q) true) <;> simp_all }, rfl⟩
  have hkept : ∀ r, R.mem false r = !U r := fun r => by rw [hR]; rfl
  have hcopy' : ∀ r, R.mem true r = false := fun r => by rw [hR]; rfl
  exact ⟨R, hcopy', hkept,
    Regluing.isTight_lift_of_band hcopy' hkept hinf hfold hboundary htwins,
    Regluing.card_node_add_of_band hcopy' hkept⟩

end NormalSurfaces.Haken.Naming
