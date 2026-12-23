/-
The classes of the round unknot.
-/
import Canon.Models.StatementNotions.DotSlide.Pairs

/-!
# Classes of the unknot

If a lasagna algebra has the values of `gl₂` homology on unlinks, a dot is unique, as caps send it
to the empty diagram, which is not zero.  The flat disc has a value which is not zero, of bidegree
`(0, -1)`: a cap dotted at an interior point and filled with the disc is the cap.  So every class of
quantum degree below `1` is a multiple of it.

## Main results

* `Lasagna.Theory.isDot_unique`: dots are unique.
* `Lasagna.Theory.disc_ne_zero`: the value of the disc.
* `Lasagna.Theory.exists_of_eq_smul_disc`: the classes below a dot.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Metric

noncomputable section

namespace Lasagna.Theory

variable {k : Type} [Field k] {A : Theory.{0} k 2}

/-- A cap has the value of the empty diagram on a dot. -/
theorem evaluate_cap_of_isDot {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x)
    {E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink} (hE : E.IsCap) :
    DirectSum.of (fun q => A.space emptySphereLink q)
      (E.surface.degree 2 fun _ => (0, ((2 : ℕ) : ℤ) - 1))
      (A.evaluate E (fun _ => (0, ((2 : ℕ) : ℤ) - 1)) fun _ => x) = A.unitClass :=
  (hx E hE Diagram.noBalls Diagram.noBalls_carrier).trans
    (A.of_evaluate_noBalls Diagram.noBalls Diagram.noBalls_carrier)

/-- **Dots are unique.** -/
theorem isDot_unique (hA : A.HasUnlinkValues) {x y : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}
    (hx : A.IsDot x) (hy : A.IsDot y) : x = y := by
  obtain ⟨c, rfl⟩ := hA.exists_smul_eq_of_unknot _ x y (hx.ne_zero hA.unitClass_ne_zero)
  obtain ⟨E, hE, -⟩ := CapDiagram.exists_cap
  have h := (A.evaluate E fun _ => (0, ((2 : ℕ) : ℤ) - 1)).map_smul_univ (fun _ => c) fun _ => x
  have hc := evaluate_cap_of_isDot hy hE
  rw [Fintype.prod_unique] at h
  simp only [h, ← DirectSum.lof_eq_of k, map_smul] at hc
  rw [DirectSum.lof_eq_of, evaluate_cap_of_isDot hx hE] at hc
  rw [smul_left_injective k hA.unitClass_ne_zero (hc.trans (one_smul k _).symm), one_smul]

/-- The value of the flat disc has bidegree `(0, -1)`. -/
theorem degree_disc {U : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hUc : U.surface.carrier = flatDisc) :
    (U.surface.degree 2 fun e : Empty => e.elim) = (0, -1) := by
  simp only [Surface.degree]
  rw [hUc, DotSlide.eulerCharacteristic_flatDisc]
  simp

/-- **The value of the flat disc is not zero.** -/
theorem disc_ne_zero (hA : A.HasUnlinkValues)
    {U : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hUc : U.surface.carrier = flatDisc) (hUf : U.surface.frames = FlatDisc.discFrames)
    (hUn : U.surface.normal = Set.range FlatDisc.discField) :
    A.evaluate U (fun e : Empty => e.elim) (fun e => e.elim) ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ := hA.exists_isDot
  obtain ⟨E, hball, hsurf⟩ :=
    CapDiagram.exists_diagram CapDiagram.capSurface rfl rfl CapDiagram.crosses
  have hE : E.IsCap := by
    refine ⟨?_, ?_⟩
    · rw [hball]
      exact CapDiagram.ballMap_image_inter
    · rw [hball, hsurf]
      exact CapDiagram.range_capDisc
  let s := Kirby.UnknotZeroTrace.Disc.mk (0 : EuclideanSpace ℝ (Fin 2)) (by simp)
  have hp : CapDiagram.capDisc s ∈ E.surface.carrier := by
    rw [hsurf]
    exact mem_range_self s
  have hpb : CapDiagram.capDisc s ∉ E.surface.boundary := by
    rw [hsurf]
    rintro ⟨t, ht, e⟩
    rw [CapDiagram.capDisc_injective e] at ht
    have := (Kirby.UnknotZeroTrace.Disc.norm_val_eq_one_iff s).2 ht
    simp [s, Kirby.UnknotZeroTrace.Disc.val_mk] at this
  obtain ⟨D, hD, -, -, hDn⟩ := E.exists_isDottedOn hp hpb isOpen_univ (mem_univ _)
  have h := (A.of_evaluate_eq_of_disc hD hDn hUc hUf hUn (fun _ => (0, ((2 : ℕ) : ℤ) - 1))
    fun _ => x).trans (evaluate_cap_of_isDot hx hE)
  refine hA.unitClass_ne_zero (h.symm.trans ?_)
  rw [MultilinearMap.map_coord_zero (i := none) (h := h0), map_zero]

/-- **Classes below a dot** are multiples of the value of the disc. -/
theorem exists_of_eq_smul_disc (hA : A.HasUnlinkValues)
    {U : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hUc : U.surface.carrier = flatDisc) (hUf : U.surface.frames = FlatDisc.discFrames)
    (hUn : U.surface.normal = Set.range FlatDisc.discField) {j : ℤ} (hj : j < 1)
    (y : A.space roundUnknot (0, j)) :
    ∃ c : k, DirectSum.of (fun q => A.space roundUnknot q) (0, j) y =
      c • DirectSum.of (fun q => A.space roundUnknot q)
        (U.surface.degree 2 fun e : Empty => e.elim)
        (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) := by
  by_cases hj' : j = -1
  · subst hj'
    have key : ∀ (P : ℤ × ℤ) (u : A.space roundUnknot P), P = (0, -1) → u ≠ 0 →
        ∃ c : k, DirectSum.of (fun q => A.space roundUnknot q) (0, -1) y =
          c • DirectSum.of (fun q => A.space roundUnknot q) P u := by
      rintro P u rfl hu
      obtain ⟨c, rfl⟩ := hA.exists_smul_eq_of_unknot _ u y hu
      exact ⟨c, by simp only [← DirectSum.lof_eq_of k, map_smul]⟩
    exact key _ _ (degree_disc hUc) (disc_ne_zero hA hUc hUf hUn)
  · refine ⟨0, ?_⟩
    rw [hA.eq_zero_of_unknot (0, j) y (fun h => hj.ne (congrArg Prod.snd h))
      (fun h => hj' (congrArg Prod.snd h)), map_zero, zero_smul]

end Lasagna.Theory

end
