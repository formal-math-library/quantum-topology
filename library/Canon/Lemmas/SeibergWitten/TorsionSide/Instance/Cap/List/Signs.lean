/-
The signs at the glued configurations of all tuples, as signs of the zeros of the pieces.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.List.Form
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.List.Leaves
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.TupleSign
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ZeroSignRepresentative

/-!
# The signs of the glued tuples

On long necks the sign of the configuration glued from adapted representatives of zeros of the
pieces is the parity of a field glued from the turned fields times the product of the signs of
the zeros.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_turnedGluedField`: such a field.
* `SeibergWitten.TorsionSide.TorusCut.Neck.hasGluedSigns_zeroSign`: the signs.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Module Manifold Quaternion TopologicalSpace

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d)

/-- A nowhere vanishing field with the directions of the turned fields on the pieces and of the
neck on the middle tori. -/
theorem exists_turnedGluedField [Finite ι] (Q : ∀ a, (P a).OutwardField) :
    ∃ X : M.Field, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ (∀ x, X x ≠ 0) ∧
      (∀ a z, direction N.isFrame X (C.pushed d a z) =
        direction (N.isFrame_piece a) ((d a).turnedField (Q a)) z) ∧
      ∀ x ∈ C.seamMiddle d, direction N.isFrame X x = direction N.isFrame N.field x := by
  set T : ι → ℝ := fun a => TorusManifold.PreData.turnDepth (Q a) + 1
  obtain ⟨X, hX, hX0, hXp, hXT⟩ := N.exists_gluedField_of_le T
    (fun a => (d a).turnedField (Q a)) (fun a => (d a).isEndField_turnedField (Q a))
    fun a z hz => (d a).direction_turnedField (Q a) hz
  obtain ⟨O, -, hmid, hOU, hOT, -⟩ := C.exists_middleRegion (d := d) T
  exact ⟨X, hX, hX0, hXp, fun x hx => hXT x (hOU (hmid hx)) fun a z hz =>
    hOT a z (hz.symm ▸ hmid hx)⟩

variable [Fintype ι] [∀ a, ConnectedSpace (P a).carrier] [CompactSpace M.carrier]

/-- **The signs of the glued tuples** are the parity of a field glued from the turned fields times
the signs of the zeros. -/
theorem hasGluedSigns_zeroSign (h : C.IsMatched d r) (hr : 0 < r)
    (p : ∀ a, (d a).Zero → EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference)
    (hp : ∀ a z, Quot.mk _ (p a z) = z)
    (hpdir : ∀ a z x, 1 < (d a).exhaustion x →
      direction (d a).isFrame (p a z).1.1 x = direction (d a).isFrame (d a).endField x)
    (hplim : ∀ a z, Tendsto (fun x => (p a z).1.2 x - (d a).reference x)
      (comap (d a).exhaustion atTop) (𝓝 0))
    {v : (∀ a, (d a).Zero) → M.Field}
    (hv : ∀ z, (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, v z x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, v z x ≠ 0)
    (hvU : ∀ z, ∀ x ∈ C.seamRegion d 1,
      direction N.isFrame (v z) x = direction N.isFrame N.field x)
    (hvdir : ∀ z a x, direction N.isFrame (v z) (C.pushed d a x) =
      direction (N.isFrame_piece a) (p a (z a)).1.1 x)
    (Q : ∀ a, (P a).OutwardField) {X : M.Field}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hX0 : ∀ x, X x ≠ 0)
    (hXp : ∀ a z, direction N.isFrame X (C.pushed d a z) =
      direction (N.isFrame_piece a) ((d a).turnedField (Q a)) z)
    (hXm : ∀ x ∈ C.seamMiddle d, direction N.isFrame X x = direction N.isFrame N.field x) :
    N.HasGluedSigns h p v (fun a z => (d a).zeroSign (Q a) z) (M.closedParity X : ℤ) := by
  intro R hR F D N₀ j δ χ χ' ψ c hg z
  have hflim : ∀ a, Tendsto (p a (z a)).1.2 (comap (d a).exhaustion atTop)
      (𝓝 (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)) := fun a => by
    rw [← h.strength_eq a]
    exact tendsto_sub_nhds_zero_iff.1 ((hplim a (z a)).congr'
      (((eventually_gt_atTop (0 : ℝ)).comap (d a).exhaustion).mono fun x hx => by
        rw [(d a).reference_eq hx]))
  have hsgn : ∀ a, (d a).zeroSign (Q a) (z a) =
      (d a).pieceSign (Q a) (p a (z a)).1.1 (p a (z a)).1.2 := fun a => by
    conv_lhs => rw [← hp a (z a)]
    exact (d a).zeroSign_mk (Q a) (p a (z a)) (hpdir a _) (hplim a _)
  filter_upwards [eventually_monopoleSign_glued_tuple N h hr
    (N.isCollar_of_direction_eq h (hvU z)) (hv z) (hvU z)
    (fun a => (p a (z a)).2.1) (hvdir z) (fun a => hpdir a _) (fun a => (p a (z a)).2.2) hflim Q
    hX hX0 hXp hXm hR hg.reference_eq (hg.contMDiff z).continuous (hg.apply_pushed z)
    ((hg.jet_eq z).mono fun x hx => congrArg Prod.fst hx) hg.tendsto_bound hg.cutoff
    hg.eventually_one (hg.isGlued z)] with a ha
  rw [ha, Units.val_mul, Units.coe_prod, Finset.prod_congr rfl fun a _ => hsgn a]

end SeibergWitten.TorsionSide.TorusCut.Neck

end
