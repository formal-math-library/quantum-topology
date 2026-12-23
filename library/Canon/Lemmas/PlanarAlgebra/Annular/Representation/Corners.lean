/-
The operators of diagrams at the lowest weight of a shaded annular representation.
-/
import Canon.PlanarAlgebra.AnnularTL.Representation
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Elementary
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.ShadedFactor

/-!
# Corners of shaded annular representations

At the lowest weight `k ≥ 1` every diagram from `[k]` to itself acts as zero or as a power of the
rotation; between empty boundaries every diagram acts as a power of a double loop, after a single
loop if the boundaries differ.

## Main results

* `AnnularTL.HilbertRep.map_eq_zero_of_throughCount_ne`.
* `AnnularTL.HilbertRep.map_marked_eq`, `AnnularTL.HilbertRep.map_rho_pow_eq_one`.
* `AnnularTL.HilbertRep.map_empty_eq_pow`, `AnnularTL.HilbertRep.map_empty_eq_loop_comp_pow`.
-/

universe u

namespace AnnularTL

namespace ShadedDiagram

/-- A shaded diagram from `[k]` to itself all of whose curves cross is, up to whole turns, a
rotation by an even number of marked points less than `2k`. -/
theorem exists_looselyEquivalent_rotation {k : ℕ+}
    (D : ShadedDiagram (.marked k) (.marked k)) (h : D.1.throughCount = 2 * (k : ℕ)) :
    ∃ j : ℕ, D.1.LooselyEquivalent (Diagram.rotation (2 * (k : ℕ)) (2 * (j : ℤ))) := by
  obtain ⟨c, hc⟩ := D.1.exists_eq_rotation (Nat.mul_pos Nat.two_pos k.pos) h
  let o : Point (ShadedObj.marked k).size := (0, ⟨0, Nat.mul_pos Nat.two_pos k.pos⟩)
  have hg := D.2.1 o (o.shift c) (by rw [hc]; rfl)
  rw [Point.pos_shift, show o.pos = 0 by simp [o, Point.pos]] at hg
  simp [ShadedObj.gapShade] at hg
  obtain ⟨m, rfl⟩ : ∃ m, c = 2 * m := ⟨c / 2, by omega⟩
  have hk : (0 : ℤ) < k := by exact_mod_cast k.pos
  refine ⟨(m % (k : ℤ)).toNat, ?_⟩
  rw [hc]
  refine Diagram.rotation_looselyEquivalent ⟨-(m / (k : ℤ)), ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg m hk.ne'), Int.emod_def]
  push_cast [ShadedObj.weight]
  ring

/-- A shaded diagram between empty boundaries consists of concentric curves, in even number
exactly when the shadings agree. -/
theorem exists_eq_concentric {s s' : Bool} (D : ShadedDiagram (.empty s) (.empty s')) :
    D.1 = Diagram.concentric D.1.loops ∧ ((s == s') = decide (D.1.loops % 2 = 0)) :=
  ⟨Diagram.eq_concentric D.1,
    D.2.2 (fun a => a.2.elim0) 0 0 (fun a => a.2.elim0) (fun a => a.2.elim0)⟩

end ShadedDiagram

namespace HilbertRep

variable {δ : ℝ} (V : ShadedRep.{u} δ)

/-- The product of two operators whose diagrams compose without erased circles. -/
theorem map_comp_map {x y z : ShadedObj} {E : ShadedDiagram y z} {D : ShadedDiagram x y}
    {F : ShadedDiagram x z} (h : E.1.comp D.1 = F.1) (hc : E.1.circles D.1 = 0) :
    (V.map E).comp (V.map D) = V.map F := by
  rw [V.map_comp E D (h ▸ F.2), hc, pow_zero, one_smul]
  congr 1
  exact Subtype.ext h

/-- Where all smaller boundaries have zero spaces, a diagram that does not join all inner points to
the outer circle acts as zero. -/
theorem map_eq_zero_of_throughCount_ne {x y : ShadedObj}
    (hlow : ∀ z : ShadedObj, z.size < x.size → Subsingleton (V.space z)) (D : ShadedDiagram x y)
    (h : D.1.throughCount ≠ x.size) : V.map D = 0 := by
  obtain ⟨z, hz, C, E, hEC, hc⟩ := ShadedDiagram.exists_factor D h
  have := hlow z hz
  rw [← V.map_comp_map hEC hc, Subsingleton.elim (V.map C) 0, ContinuousLinearMap.comp_zero]

/-- A power of the rotation acts as the rotation by that many steps. -/
theorem map_rho_pow (k : ℕ+) (j : ℕ)
    (h : Diagram.IsShaded (.marked k) (.marked k) (Diagram.rotation _ (2 * (j : ℤ)))) :
    V.map ⟨Diagram.rotation _ (2 * (j : ℤ)), h⟩ = V.map (ShadedDiagram.rho k) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero]
    refine Eq.trans ?_ (V.map_id (.marked k) (Diagram.isShaded_id _))
    congr 1
    exact Subtype.ext (by simp [Diagram.rotation_zero])
  | succ j ih =>
    have hj : Diagram.IsShaded (.marked k) (.marked k) (Diagram.rotation _ (2 * (j : ℤ))) := by
      refine ⟨fun a b hab => ?_, fun hall => absurd (hall (0, ⟨0, Nat.mul_pos Nat.two_pos k.pos⟩))
        nofun⟩
      obtain rfl : a.shift (2 * (j : ℤ)) = b := Sum.inr.inj hab
      simp [ShadedObj.gapShade, Point.pos_shift, Int.add_mul_emod_self_left]
    rw [pow_succ', ← ih hj]
    refine (V.map_comp_map ?_ (Diagram.rotation_comp_rotation _ _).2).symm
    show (Diagram.rotation _ 2).comp (Diagram.rotation _ _) = Diagram.rotation _ _
    rw [(Diagram.rotation_comp_rotation _ _).1]
    congr 1
    push_cast
    ring

/-- The rotation by an even number of marked points is shaded. -/
theorem isShaded_rotation_even (k : ℕ+) (j : ℤ) :
    Diagram.IsShaded (.marked k) (.marked k) (Diagram.rotation _ (2 * j)) := by
  refine ⟨fun a b hab => ?_, fun hall => absurd (hall (0, ⟨0, Nat.mul_pos Nat.two_pos k.pos⟩))
    nofun⟩
  obtain rfl : a.shift (2 * j) = b := Sum.inr.inj hab
  simp [ShadedObj.gapShade, Point.pos_shift, Int.add_mul_emod_self_left]

/-- The `k`-th power of the rotation of `[k]` acts as the identity. -/
theorem map_rho_pow_eq_one (k : ℕ+) : V.map (ShadedDiagram.rho k) ^ (k : ℕ) = 1 := by
  rw [← V.map_rho_pow k k (isShaded_rotation_even k _)]
  refine Eq.trans (V.map_eq_of_looselyEquivalent _ ⟨Diagram.id _, Diagram.isShaded_id _⟩ ?_)
    (V.map_id _ (Diagram.isShaded_id _))
  show (Diagram.rotation _ _).LooselyEquivalent (Diagram.id _)
  rw [← Diagram.rotation_zero]
  exact Diagram.rotation_looselyEquivalent ⟨-1, by simp [ShadedObj.weight]⟩

/-- A diagram from `[k]` to itself with all curves crossing acts as the power of the rotation
given by `ShadedDiagram.exists_looselyEquivalent_rotation`. -/
theorem map_marked_eq {k : ℕ+} (D : ShadedDiagram (.marked k) (.marked k)) {j : ℕ}
    (h : D.1.LooselyEquivalent (Diagram.rotation (2 * (k : ℕ)) (2 * (j : ℤ)))) :
    V.map D = V.map (ShadedDiagram.rho k) ^ j := by
  rw [← V.map_rho_pow k j (isShaded_rotation_even k _)]
  exact V.map_eq_of_looselyEquivalent _ _ h

/-- An even number of concentric curves is shaded from an empty boundary to itself. -/
theorem isShaded_concentric_even (s : Bool) (j : ℕ) :
    Diagram.IsShaded (.empty s) (.empty s) (Diagram.concentric (2 * j)) := by
  have := Diagram.isShaded_concentric s (2 * j)
  rwa [if_pos (Nat.mul_mod_right 2 j)] at this

/-- A power of the double loop acts as that many pairs of concentric curves. -/
theorem map_doubleLoop_pow (s : Bool) (j : ℕ) :
    V.map (x := .empty s) (y := .empty s) ⟨Diagram.concentric (2 * j), isShaded_concentric_even s j⟩ =
      V.map (ShadedDiagram.doubleLoop s) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero]
    refine Eq.trans ?_ (V.map_id (.empty s) (Diagram.isShaded_id _))
    congr 1
    exact Subtype.ext (Diagram.eq_concentric (Diagram.id 0)).symm
  | succ j ih =>
    rw [pow_succ, ← ih]
    refine (V.map_comp_map ?_ (Diagram.concentric_comp_concentric 2 (2 * j)).2).symm
    show (Diagram.concentric (2 * j)).comp (Diagram.concentric 2) = Diagram.concentric _
    rw [(Diagram.concentric_comp_concentric 2 (2 * j)).1]
    congr 1
    ring

/-- A diagram from an empty boundary to itself acts as a power of the double loop. -/
theorem map_empty_eq_pow {s : Bool} (D : ShadedDiagram (.empty s) (.empty s)) :
    V.map D = V.map (ShadedDiagram.doubleLoop s) ^ (D.1.loops / 2) := by
  obtain ⟨hD, he⟩ := ShadedDiagram.exists_eq_concentric D
  rw [← V.map_doubleLoop_pow]
  congr 1
  refine Subtype.ext (hD.trans (congrArg Diagram.concentric ?_))
  simp at he
  omega

/-- A diagram from the unshaded empty boundary to the shaded one acts as a single loop after a
power of the double loop. -/
theorem map_empty_eq_loop_comp_pow (D : ShadedDiagram (.empty false) (.empty true)) :
    V.map D = (V.map (ShadedDiagram.singleLoop false)).comp
      (V.map (ShadedDiagram.doubleLoop false) ^ (D.1.loops / 2)) := by
  obtain ⟨hD, he⟩ := ShadedDiagram.exists_eq_concentric D
  rw [← V.map_doubleLoop_pow]
  have h := Diagram.concentric_comp_concentric (2 * (D.1.loops / 2)) 1
  refine (V.map_comp_map (F := D) ?_ h.2).symm
  show (Diagram.concentric 1).comp (Diagram.concentric _) = D.1
  rw [h.1, hD]
  congr 1
  simp [Diagram.concentric] at he ⊢
  omega

/-- The two single loops compose to a double loop. -/
theorem map_singleLoop_comp :
    (V.map (ShadedDiagram.singleLoop true)).comp (V.map (ShadedDiagram.singleLoop false)) =
        V.map (ShadedDiagram.doubleLoop false) ∧
      (V.map (ShadedDiagram.singleLoop false)).comp (V.map (ShadedDiagram.singleLoop true)) =
        V.map (ShadedDiagram.doubleLoop true) :=
  ⟨V.map_comp_map (Diagram.concentric_comp_concentric 1 1).1
      (Diagram.concentric_comp_concentric 1 1).2,
    V.map_comp_map (Diagram.concentric_comp_concentric 1 1).1
      (Diagram.concentric_comp_concentric 1 1).2⟩

end HilbertRep

end AnnularTL
