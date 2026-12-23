/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsStatement.Satake.CellIntersectionCohomology

/-!
# Schubert varieties do not depend on the level and the realisation

For a connected reductive group the points of level `N` of a set of classes in the affine
Grassmannian, as a subspace of the lattice ambient, are homeomorphic to that set of classes, the
point of a loop going to its class. So at every level of `t^m`, and for every faithful matrix
realisation, the closed points of the Schubert cell and of the Schubert variety of `m` are the orbit
`Gr^m` and its closure in the affine Grassmannian.

## Main results

* `SatakeTheory.exists_homeomorph_levelPoints`.
* `SatakeTheory.exists_homeomorph_schubertVariety`: the Schubert variety and its cell.
* `SatakeTheory.exists_homeomorph_schubertVariety_schubertVariety`: for two levels and realisations.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsStatement.MatrixRealisation
  Topology

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ ρ' : MatrixRealisation k H) {N N' : ℕ} {m : X →+ ℤ}
include hG P

/-- **Classes of level `N` and their points in the ambient.** -/
theorem exists_homeomorph_levelPoints {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hs : ∀ y ∈ s, ∃ g, ρ.IsBounded N g ∧ loopQuotientPoint k H (CommAlgCat.of k k) g = y) :
    ∃ e : ↥(ρ.levelPoints N s) ≃ₜ ↥s, ∀ (g : LoopGroup k H k), ρ.IsBounded N g →
      ∀ h : ρ.loopClosedPoint N g ∈ ρ.levelPoints N s,
        (e ⟨ρ.loopClosedPoint N g, h⟩ : (loopQuotient k H).obj (CommAlgCat.of k k)) =
          loopQuotientPoint k H (CommAlgCat.of k k) g := by
  choose g hg hgx using fun x : ↥(ρ.levelPoints N s) => x.2
  have hcl : ∀ (x : ↥(ρ.levelPoints N s)) (g' : LoopGroup k H k), ρ.IsBounded N g' →
      ρ.loopClosedPoint N g' = x → loopQuotientPoint k H (CommAlgCat.of k k) (g x) =
        loopQuotientPoint k H (CommAlgCat.of k k) g' := fun x g' hg' h =>
    (ρ.loopClosedPoint_eq_iff_class hG P (hg x).1 hg').1 ((hgx x).trans h.symm)
  let F : ↥(ρ.levelPoints N s) → ↥s := fun x => ⟨_, (hg x).2⟩
  have hF : Function.Bijective F := by
    refine ⟨fun x x' h => Subtype.ext ?_, fun y => ?_⟩
    · rw [← hgx x, ← hgx x']
      exact (ρ.loopClosedPoint_eq_iff_class hG P (hg x).1 (hg x').1).2 (congrArg Subtype.val h)
    · obtain ⟨g', hg', hy⟩ := hs y y.2
      exact ⟨⟨_, g', ⟨hg', hy ▸ y.2⟩, rfl⟩, Subtype.ext ((hcl _ g' hg' rfl).trans hy)⟩
  have hind : IsInducing F := by
    refine (IsInducing.subtypeVal.of_comp_iff).1 ((isInducing_iff _).2
      (TopologicalSpace.ext_iff_isClosed.2 fun C => ?_))
    rw [isClosed_induced_iff, isClosed_induced_iff]
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      refine ⟨_, ρ.isClosed_image_loopClosedPoint_mem hG P hZ, Set.ext fun x => ?_⟩
      refine ⟨fun ⟨g', ⟨hg', hmem⟩, he⟩ => ?_,
        fun hx => ⟨g x, ⟨(hg x).1, by rw [hgx]; exact hx⟩, rfl⟩⟩
      rw [Set.mem_preimage, ← hgx x, ← (ρ.loopClosedPoint_eq_iff_class hG P hg' (hg x).1).2 he]
      exact hmem
    · rintro ⟨t, ht, rfl⟩
      refine ⟨closure (ρ.levelPoints N t), isClosed_closure, Set.ext fun x => ?_⟩
      refine ⟨fun hx => ?_, fun hx => subset_closure ⟨g x, ⟨(hg x).1, hx⟩, hgx x⟩⟩
      exact (ρ.loopClosedPoint_mem_levelPoints hG P (hg x).1).1 (by
        rw [hgx]
        exact (ρ.closure_levelPoints_inter_closedPoints_eq hG P ht).subset
          ⟨hx, hgx x ▸ ρ.isClosed_loopClosedPoint (g x)⟩)
  exact ⟨(Equiv.ofBijective F hF).toHomeomorphOfIsInducing hind, fun g' hg' h => hcl _ g' hg' rfl⟩

/-- **The closed points of a Schubert variety** at a level of `t^m` are the closure of the orbit
in the affine Grassmannian, those of its cell the orbit. -/
theorem exists_homeomorph_schubertVariety (hb : ρ.IsBounded N (P.loopPoint m)) :
    ∃ e : ↥(ρ.schubertVariety P N m ∩ closedPoints (ρ.latticeAmbient N k).left) ≃ₜ
        ↥(closure (P.arcOrbit m)),
      (∀ x, x.1 ∈ ρ.schubertPoints P N m ↔ (e x).1 ∈ P.arcOrbit m) ∧
      ∀ (g : LoopGroup k H k), ρ.IsBounded N g → ∀ h,
        (e ⟨ρ.loopClosedPoint N g, h⟩ : (loopQuotient k H).obj (CommAlgCat.of k k)) =
          loopQuotientPoint k H (CommAlgCat.of k k) g := by
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hb
  rw [ρ.schubertVariety_inter_closedPoints hG P hne]
  obtain ⟨e, he⟩ := exists_homeomorph_levelPoints hG P ρ (N := N) (s := closure (P.arcOrbit m))
    fun y hy => ρ.exists_isBounded_of_mem_closure hG P hne hy
  refine ⟨e, ?_, he⟩
  rintro ⟨x, hx⟩
  obtain ⟨g, ⟨hg, hgm⟩, rfl⟩ := id hx
  rw [he g hg hx]
  exact ρ.loopClosedPoint_mem_levelPoints hG P hg

/-- **Schubert varieties do not depend on the level and the realisation.** -/
theorem exists_homeomorph_schubertVariety_schubertVariety (hb : ρ.IsBounded N (P.loopPoint m))
    (hb' : ρ'.IsBounded N' (P.loopPoint m)) :
    ∃ e : ↥(ρ.schubertVariety P N m ∩ closedPoints (ρ.latticeAmbient N k).left) ≃ₜ
        ↥(ρ'.schubertVariety P N' m ∩ closedPoints (ρ'.latticeAmbient N' k).left),
      (∀ x, x.1 ∈ ρ.schubertPoints P N m ↔ (e x).1 ∈ ρ'.schubertPoints P N' m) ∧
      ∀ (g : LoopGroup k H k), ρ.IsBounded N g → ρ'.IsBounded N' g → ∀ h,
        (e ⟨ρ.loopClosedPoint N g, h⟩ : (ρ'.latticeAmbient N' k).left) =
          ρ'.loopClosedPoint N' g := by
  obtain ⟨e, he, heg⟩ := exists_homeomorph_schubertVariety hG P ρ hb
  obtain ⟨e', he', heg'⟩ := exists_homeomorph_schubertVariety hG P ρ' hb'
  refine ⟨e.trans e'.symm, fun x => (he x).trans ?_, fun g hg hg' h => ?_⟩
  · rw [he' ((e.trans e'.symm) x)]
    simp
  · have hne := (ρ'.schubertPoints_nonempty_iff P).2 hb'
    have hmem : ρ'.loopClosedPoint N' g ∈ ρ'.schubertVariety P N' m ∩
        closedPoints (ρ'.latticeAmbient N' k).left := by
      rw [ρ'.schubertVariety_inter_closedPoints hG P hne]
      exact ⟨g, ⟨hg', heg g hg h ▸ (e _).2⟩, rfl⟩
    have hE : e'.symm (e ⟨_, h⟩) = ⟨_, hmem⟩ :=
      e'.symm_apply_eq.2 (Subtype.ext ((heg g hg h).trans (heg' g hg' hmem).symm))
    exact congrArg Subtype.val hE

end SatakeTheory

end
