import Canon.Other.Proofs.Lemmas.LinkHomology.BracketEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.Kink.Splitting

/-!
# Contracting the bracket of a curl

The bracket of a diagram with a curl whose `0`-resolution cuts off a small circle is equivalent to
the bracket of the diagram without it, the degree lowered by one: the part spanned by the small
circle labelled `1` and by the `1`-resolution of the curl contracts.
-/

namespace Canon.UnorientedDiagram.IsSplitKink

open LinkHomology KhovanovGenerator

variable {R : Type*} [CommRing R] {D D' : UnorientedDiagram}
  {e : Fin D.numCrossings → Fin D'.numCrossings} {a : Fin D'.numCrossings} {s : Fin 4}

theorem raisesBidegree_section₁ (h : D'.IsSplitKink D e a s) (hD' : D'.IsPlanar) :
    RaisesBidegree R (h.section₁ (0 : R) 0) (0, -1) := fun g => by
  set z : KhovanovGenerator D → R := Pi.single g 1
  have hz : z ∈ bracketChains R D (g.bracketHeight, g.bracketDegree) :=
    single_mem_supportedChains ⟨rfl, rfl⟩ 1
  have hx : kinkTensor R e a s .x z ∈
      bracketChains R D' (g.bracketHeight, g.bracketDegree - 1) := by
    refine (h.mem_bracketChains_iff _ _ _).2 ⟨by simp [h.coord_kinkTensor], fun m => ?_⟩
    rw [h.coord_kinkTensor]
    split_ifs with hm
    · cases hm
      simpa [KhovanovLabel.degree] using hz
    · exact Submodule.zero_mem _
  have hμ := ((h.mem_bracketChains_iff _ _ _).1 (bracketDifferential_mem hD' hx)).1
  obtain ⟨h0, h1, h2⟩ := h.coord_section₁ (hh := (0 : R)) (t := 0) z
  simp only [Prod.mk_add_mk, add_zero, ← sub_eq_add_neg]
  refine (h.mem_bracketChains_iff _ _ _).2 ⟨by simp [h0], fun m => ?_⟩
  cases m
  · rw [h1]
    refine Submodule.neg_mem _ ?_
    simpa [mergeX, LinkHomology.KhovanovLabel.degree] using hμ
  · rw [h2]
    simpa [LinkHomology.KhovanovLabel.degree] using hz

theorem raisesBidegree_coord_x (h : D'.IsSplitKink D e a s) :
    RaisesBidegree R (h.coord (R := R) (some .x)) (0, 1) := fun g => by
  have hg : (Pi.single g 1 : KhovanovGenerator D' → R) ∈
      bracketChains R D' (g.bracketHeight, g.bracketDegree) :=
    single_mem_supportedChains ⟨rfl, rfl⟩ 1
  simpa [LinkHomology.KhovanovLabel.degree] using ((h.mem_bracketChains_iff _ _ _).1 hg).2 .x

theorem coord_x_comp_section₁ (h : D'.IsSplitKink D e a s) :
    h.coord (some .x) ∘ₗ h.section₁ (0 : R) 0 = LinearMap.id :=
  LinearMap.ext fun z => by simp [(h.coord_section₁ (hh := (0 : R)) (t := 0) z).2.2]

theorem sub_section₁_coord_x (h : D'.IsSplitKink D e a s) :
    LinearMap.id - h.section₁ (0 : R) 0 ∘ₗ h.coord (some .x) =
      bracketDifferential R D' 0 0 ∘ₗ (kinkTensor R e a s .one ∘ₗ h.coord none) +
        (kinkTensor R e a s .one ∘ₗ h.coord none) ∘ₗ bracketDifferential R D' 0 0 := by
  refine LinearMap.ext fun v => h.coord_ext fun o => ?_
  obtain ⟨h0, h1, h2⟩ := h.coord_section₁ (hh := (0 : R)) (t := 0) (h.coord (some .x) v)
  rcases o with _ | (_ | _) <;>
    simp [h.coord_none_differential, h.coord_some_differential, h.coord_kinkTensor, h0, h1, h2,
      sub_eq_add_neg, add_comm]

/-- The bracket is equivalent to that without the curl, shifted down by one in degree. -/
theorem bracketEquivalent (h : D'.IsSplitKink D e a s) (hD' : D'.IsPlanar) :
    BracketEquivalent R D D' ((0 : ℤ), (-1 : ℤ)) :=
  ⟨h.section₁ 0 0, h.coord (some .x), 0, kinkTensor R e a s .one ∘ₗ h.coord none,
    h.raisesBidegree_section₁ hD', h.raisesBidegree_coord_x,
    LinearMap.ext fun z => (h.differential_section₁ hD' z).symm,
    LinearMap.ext (h.coord_some_differential .x), by simp [h.coord_x_comp_section₁],
    h.sub_section₁_coord_x⟩

end Canon.UnorientedDiagram.IsSplitKink
