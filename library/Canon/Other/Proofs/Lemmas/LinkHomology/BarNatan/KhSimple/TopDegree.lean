import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CurveDiscs
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Homogeneous

/-!
# The degree of discs is the highest

A morphism between smoothings that is not zero has at most the degree of discs on the boundary
curves, and differs from it by an even number. There are at most as many curves as circles and
arcs of the source.

## Main results

* `Cobordism.exists_isDiscs`;
* `UndottedCob.le_of_mem_homDegree`.
-/

namespace Canon.BarNatan

open ComponentData LinkHomology CategoryTheory

variable {n : ℕ}

/-- Each arc of the source lies on one curve, and each curve made of arcs has one. -/
theorem card_boundaryCurve_le (S T : Smoothing n) :
    Fintype.card (BoundaryCurve S T) ≤
      Fintype.card S.Circle + Fintype.card T.Circle + S.numArcs := by
  simp only [Fintype.card_sum, Fintype.card_coe, ← add_assoc, Smoothing.numArcs]
  refine Nat.add_le_add_left ?_ _
  refine (Finset.card_le_card (?_ : _ ⊆ (Finset.univ.filter fun i => i < S.arc i).image
    (closureUnder S.arc T.arc))).trans Finset.card_image_le
  intro c hc
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
  rcases lt_or_gt_of_ne (S.arc_ne i).symm with h | h
  · exact Finset.mem_image.2 ⟨i, by simp [h], rfl⟩
  · refine Finset.mem_image.2 ⟨S.arc i, by simp [S.arc_arc, h], ?_⟩
    rw [← Cobordism.orbitSet_pair, orbitSet_eq_iff]
    exact .symm _ _ (.rel _ _ ⟨S.arc, by simp, rfl⟩)

namespace Cobordism

/-- Between any two smoothings there are discs, of degree the number of curves less the arcs of
the source. -/
theorem exists_isDiscs (S T : Smoothing n) : ∃ φ : Cobordism S T,
    φ.IsDiscs ∧ φ.degree = Fintype.card (BoundaryCurve S T) - S.numArcs := by
  refine ⟨labelledCurveDiscs fun _ => KhovanovLabel.x, fun p hp => ?_, ?_⟩
  · refine ⟨(isDottedDiscs_labelledCurveDiscs _ p hp).1, ?_⟩
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hp
    show Cobordism.labelDots (fun _ => KhovanovLabel.x) c = 0
    exact if_pos rfl
  · rw [degree_labelledCurveDiscs]
    simp [KhovanovLabel.degree]

end Cobordism

namespace UndottedCob

variable {k : Type*} [CommRing k]

/-- Between smoothings a morphism that is not zero has at most the degree of discs, and a degree
of the same parity. -/
theorem le_of_mem_homDegree {X Y : UndottedCob k n} {φ : Cobordism X.smoothing Y.smoothing}
    (hφ : φ.IsDiscs) {d : ℤ} {x : X ⟶ Y} (hx : x ∈ homDegree k d X Y) (hne : x ≠ 0) :
    d ≤ φ.degree ∧ Even (φ.degree - d) := by
  by_contra hno
  refine hne ((Submodule.mem_bot k).1 ((Submodule.span_le.2 ?_ : homDegree k d X Y ≤ ⊥) hx))
  rintro _ ⟨g, hg, hgd, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  by_cases hsphere : ∃ p ∈ g.components, p.boundary = ∅ ∧ 0 < p.degree
  · obtain ⟨p, hp, hpe, hp2⟩ := hsphere
    obtain ⟨-, γ, hγ⟩ := g.isSurface p hp
    have hw : walls p = ∅ := by ext i; simp [mem_walls, hpe]
    rw [boundaryCircles_eq_card_image, hpe, hw] at hγ
    simp only [Finset.image_empty, Finset.card_empty] at hγ
    obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem hp
    let h : Cobordism X.smoothing Y.smoothing := ⟨r, fun a => by
      have := g.countP_eq_one a
      rwa [hr, Multiset.countP_cons_of_neg _ (by simp [hpe])] at this,
      fun q hq => g.isSurface q (hr ▸ Multiset.mem_cons_of_mem hq)⟩
    exact Subtype.ext (localClass_eq_zero_of_sphere h g (by
      rw [hr, show p = ⟨∅, 2, 0⟩ from ComponentData.ext hpe (by dsimp only; omega) (hg p hp)]))
  push Not at hsphere
  -- without spheres each component has at most the degree of discs on its curves, evenly less
  have key : ∀ q ∈ g.components,
      0 ≤ (q.closeUp.boundary.card : ℤ) - q.closeUp.degree ∧
        Even ((q.closeUp.boundary.card : ℤ) - q.closeUp.degree) := fun q hq => by
    refine ⟨sub_nonneg.2 (Cobordism.degree_closeUp_le (g.isSurface q hq) (hsphere q hq)), ?_⟩
    obtain ⟨γ, hγ⟩ := (ComponentData.isSurface_zero_iff _).1
      (g.closeUp.isSurface _ (Multiset.mem_map_of_mem _ hq))
    rw [even_iff_two_dvd]
    omega
  have hsum : ∀ f : Cobordism X.smoothing Y.smoothing,
      (f.components.map fun q => (q.closeUp.boundary.card : ℤ) - q.closeUp.degree).sum =
        Fintype.card (Atom (Smoothing.ofCircles (BoundaryCurve X.smoothing Y.smoothing))
          Smoothing.empty) - ((f.components.map ComponentData.degree).sum +
            (Finset.univ.filter fun i => i < X.smoothing.arc i).card) := fun f => by
    rw [Multiset.sum_map_sub, ← f.sum_card_closeUp, ← f.sum_degree_closeUp, Cobordism.closeUp,
      Multiset.map_map, Multiset.map_map]
    rfl
  have hφ0 : (φ.components.map fun q => (q.closeUp.boundary.card : ℤ) - q.closeUp.degree).sum
      = 0 := Multiset.sum_eq_zero fun y hy => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hy
    simp [hφ.closeUp (Multiset.mem_map_of_mem _ hq)]
  have hge := Multiset.sum_nonneg
    (s := g.components.map fun q => (q.closeUp.boundary.card : ℤ) - q.closeUp.degree)
    fun y hy => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hy
      exact (key q hq).1
  have heven : Even
      (g.components.map fun q => (q.closeUp.boundary.card : ℤ) - q.closeUp.degree).sum :=
    Multiset.sum_induction Even _ (fun a b ha hb => ha.add hb) Even.zero fun y hy => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hy
      exact (key q hq).2
  rw [hsum, ← hg.degree_eq, hgd] at hge heven
  rw [hsum, ← hφ.isUndotted.degree_eq] at hφ0
  refine absurd ⟨by linarith, ?_⟩ hno
  convert heven using 1
  linarith

end UndottedCob

end Canon.BarNatan
