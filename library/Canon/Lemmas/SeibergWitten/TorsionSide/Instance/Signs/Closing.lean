/-
Closings of manifolds with torus ends.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricFillPath
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Capping
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Reparam
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.SlopeFilling

/-!
# Closings

A closing of a manifold with torus ends puts an open solid torus at every end, read in polar
coordinates around its core after an automorphism of the torus.  It fixes orientations of the
cores.  A filling whose end is read so turns a closing of the filled manifold into one of the
manifold itself.

## Main definitions

* `SeibergWitten.TorsionSide.TorusFilling.IsLinear`: fillings by automorphisms of the torus.
* `SeibergWitten.TorsionSide.TorusManifold.Closing`: closings.
* `SeibergWitten.TorsionSide.TorusManifold.Closing.comp`: a filling followed by a closing.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.IsSlopeStandard.isLinear`: fillings along a slope.
* `SeibergWitten.TorsionSide.TorusManifold.nonempty_closing`: closings exist.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace SeibergWitten.TorsionSide

/-- The filled end is read in the polar coordinates around the core after an automorphism of the
torus. -/
def TorusFilling.IsLinear {E M : TorusManifold} (f : TorusFilling E M) : Prop :=
  ∃ φ : TorusDiffeomorph, (∀ a b, φ (a * b) = φ a * φ b) ∧
    ∀ p, f.incl (E.torusEnd f.slot p) = f.solidTorus (coreCoordinates (φ p.1, p.2))

/-- Standard fillings are linear. -/
theorem TorusFilling.IsStandard.isLinear {E M : TorusManifold} {f : TorusFilling E M}
    (h : f.IsStandard) : f.IsLinear :=
  ⟨Diffeomorph.refl _ _ _, fun _ _ => rfl, h⟩

/-- Fillings along a slope are linear. -/
theorem TorusFilling.IsSlopeStandard.isLinear {E M : TorusManifold} {f : TorusFilling E M}
    (h : f.IsSlopeStandard) : f.IsLinear := by
  obtain ⟨p, q, r, s, hdet, hf⟩ := h
  set φ := slopeDiffeomorph p q r s hdet
  have hmul : ∀ a b, φ (a * b) = φ a * φ b := fun a b => by
    show (((a.1 * b.1) ^ s * (a.2 * b.2) ^ q, (a.1 * b.1) ^ r * (a.2 * b.2) ^ p) : Torus) =
      (a.1 ^ s * a.2 ^ q * (b.1 ^ s * b.2 ^ q), a.1 ^ r * a.2 ^ p * (b.1 ^ r * b.2 ^ p))
    simp only [mul_zpow, mul_mul_mul_comm]
  refine ⟨φ.symm, fun a b => φ.injective ?_, fun x => ?_⟩
  · show φ (φ.symm (a * b)) = φ (φ.symm a * φ.symm b)
    rw [hmul, φ.apply_symm_apply, φ.apply_symm_apply, φ.apply_symm_apply]
  · refine Eq.trans ?_ (hf (φ.symm x.1, x.2))
    rw [φ.apply_symm_apply]

namespace TorusFilling

variable {E M : TorusManifold} (f : TorusFilling E M)

/-- The filled manifold less the core is the unfilled one. -/
theorem range_incl_eq_compl : range f.incl = (f.solidTorus '' {q | q.2 = 0})ᶜ := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, rfl⟩ ⟨q, hq, hy⟩
    obtain ⟨q', hq', h⟩ := f.image_compl_core.ge ⟨mem_range_self y, ⟨q, hy⟩⟩
    exact hq' (f.isOpenEmbedding_solidTorus.injective (h.trans hy.symm) ▸ hq)
  · rcases (f.range_union.ge (mem_univ x) : x ∈ range f.incl ∪ range f.solidTorus) with
      h | ⟨q, rfl⟩
    · exact h
    · exact (f.image_compl_core.le ⟨q, fun h => hx ⟨q, h, rfl⟩, rfl⟩).1

/-- The solid torus avoids the ends of the filled manifold. -/
theorem disjoint_solidTorus_torusEnd (j : Fin M.numEnds) :
    Disjoint (range f.solidTorus) (range (M.torusEnd j)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨q, rfl⟩ ⟨p, hp⟩
  obtain ⟨i, rfl⟩ := f.endEquiv.surjective j
  rw [← f.incl_torusEnd] at hp
  obtain ⟨_, ⟨p', rfl⟩, hp'⟩ := f.range_inter.le ⟨⟨_, hp⟩, mem_range_self q⟩
  exact disjoint_left.1 (E.disjoint_torusEnd i.2)
    (mem_range_self p) ⟨p', f.isOpenEmbedding_incl.injective (hp'.trans hp.symm)⟩

end TorusFilling

namespace TorusManifold

/-- A closing: solid tori at all ends, each in polar coordinates after an automorphism of the
torus. -/
structure Closing (E : TorusManifold) where
  /-- The closed manifold. -/
  space : TorusManifold
  /-- It has no ends. -/
  numEnds_eq : space.numEnds = 0
  /-- The solid tori. -/
  tubes : TorusTubes space E.numEnds
  /-- The inclusion. -/
  incl : C(E.carrier, space.carrier)
  /-- It is open. -/
  isOpenEmbedding_incl : Topology.IsOpenEmbedding incl
  /-- It is smooth, as is its inverse. -/
  isLocalDiffeomorph_incl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ incl
  /-- It preserves orientation. -/
  preserves_incl : E.orientation.Preserves space.orientation incl
  /-- Its image is the complement of the cores. -/
  range_incl : range incl = tubes.coreSetᶜ
  /-- The changes of the coordinates of the tori. -/
  coord : Fin E.numEnds → TorusDiffeomorph
  /-- They are automorphisms. -/
  coord_mul : ∀ i a b, coord i (a * b) = coord i a * coord i b
  /-- An end is a solid torus less its core. -/
  incl_torusEnd : ∀ i p,
    incl (E.torusEnd i p) = tubes.tube i (coreCoordinates (coord i p.1, p.2))

/-- **Every manifold with torus ends has a closing.** -/
theorem nonempty_closing (E : TorusManifold) : Nonempty E.Closing := by
  obtain ⟨Y, T, ⟨d⟩, hY, -⟩ := E.exists_drilling_closed
  have : IsEmpty (Fin Y.numEnds) := by rw [hY]; infer_instance
  let σ : Fin E.numEnds ≃ Fin E.numEnds := d.endEquiv.symm.trans (Equiv.sumEmpty _ _)
  have hσ : ∀ i, d.endEquiv (Sum.inl (σ i)) = i := fun i => by
    obtain ⟨x | x, rfl⟩ := d.endEquiv.surjective i
    · simp [σ]
    · exact isEmptyElim x
  refine ⟨⟨Y, hY,
    { tube := fun i => T.tube (σ i)
      isOpenEmbedding_tube := fun i => T.isOpenEmbedding_tube _
      isLocalDiffeomorph_tube := fun i => T.isLocalDiffeomorph_tube _
      disjoint_tube := fun i j h => T.disjoint_tube fun e => h (σ.injective e)
      disjoint_tube_torusEnd := fun _ j => isEmptyElim j },
    d.incl, d.isOpenEmbedding_incl, d.isLocalDiffeomorph_incl, d.preserves_incl,
    d.range_incl.trans (congrArg _
      (σ.surjective.iUnion_comp fun i => T.tube i '' {q | q.2 = 0}).symm),
    fun _ => Diffeomorph.refl _ _ _, fun _ _ _ => rfl, fun i p => ?_⟩⟩
  have h := d.incl_torusEnd (Sum.inl (σ i)) p
  rwa [hσ] at h

variable {E M : TorusManifold}

namespace Closing

open Classical in
/-- The solid tori of a filling followed by a closing. -/
private def compTube (f : TorusFilling E M) (κ : M.Closing) (i : Fin E.numEnds) :
    C(Circle × ℂ, κ.space.carrier) :=
  if h : i = f.slot then κ.incl.comp f.solidTorus else κ.tubes.tube (f.endEquiv ⟨i, h⟩)

private theorem incl_solidTorus_ne_tube (f : TorusFilling E M) (κ : M.Closing) (j : Fin M.numEnds)
    (q q' : Circle × ℂ) : κ.incl (f.solidTorus q) ≠ κ.tubes.tube j q' := fun h => by
  have hq' : q'.2 ≠ 0 := fun h0 =>
    κ.range_incl.le (mem_range_self _) (h.symm ▸ (κ.tubes.tube_mem_coreSet_iff j q').2 h0)
  obtain ⟨p, rfl⟩ := range_coreCoordinates.ge hq'
  refine disjoint_left.1 (f.disjoint_solidTorus_torusEnd j) (mem_range_self q)
    ⟨((κ.coord j).symm p.1, p.2), κ.isOpenEmbedding_incl.injective ?_⟩
  rw [κ.incl_torusEnd, (κ.coord j).apply_symm_apply, h]

/-- The solid tori at all ends, the new one first in the place of the filled end. -/
private def compTubes (f : TorusFilling E M) (κ : M.Closing) :
    TorusTubes κ.space E.numEnds where
  tube := compTube f κ
  isOpenEmbedding_tube i := by
    by_cases h : i = f.slot
    · simpa [compTube, h] using κ.isOpenEmbedding_incl.comp f.isOpenEmbedding_solidTorus
    · simpa [compTube, h] using κ.tubes.isOpenEmbedding_tube _
  isLocalDiffeomorph_tube i := by
    by_cases h : i = f.slot
    · simpa [compTube, h] using κ.isLocalDiffeomorph_incl.comp' f.isLocalDiffeomorph_solidTorus
    · simpa [compTube, h] using κ.tubes.isLocalDiffeomorph_tube _
  disjoint_tube i j hij := by
    show Disjoint (range (compTube f κ i)) (range (compTube f κ j))
    by_cases hi : i = f.slot <;> by_cases hj : j = f.slot
    · exact absurd (hi.trans hj.symm) hij
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩ ⟨q', h⟩
      simp only [compTube, dif_pos hi, dif_neg hj] at h
      exact incl_solidTorus_ne_tube f κ _ q q' h.symm
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩ ⟨q', h⟩
      simp only [compTube, dif_pos hj, dif_neg hi] at h
      exact incl_solidTorus_ne_tube f κ _ q' q h
    · simp only [compTube, dif_neg hi, dif_neg hj]
      exact κ.tubes.disjoint_tube fun e => hij (congrArg Subtype.val (f.endEquiv.injective e))
  disjoint_tube_torusEnd _ j := absurd j.isLt (by simp [κ.numEnds_eq])

open Classical in
/-- **A filling followed by a closing.** -/
def comp (f : TorusFilling E M) (hf : f.IsLinear) (κ : M.Closing) : E.Closing where
  space := κ.space
  numEnds_eq := κ.numEnds_eq
  tubes := compTubes f κ
  incl := κ.incl.comp f.incl
  isOpenEmbedding_incl := κ.isOpenEmbedding_incl.comp f.isOpenEmbedding_incl
  isLocalDiffeomorph_incl := κ.isLocalDiffeomorph_incl.comp' f.isLocalDiffeomorph_incl
  preserves_incl := κ.preserves_incl.comp f.preserves_incl
    (κ.isLocalDiffeomorph_incl.mdifferentiable (by simp))
    (f.isLocalDiffeomorph_incl.mdifferentiable (by simp))
  range_incl := by
    show range (κ.incl ∘ f.incl) = _
    rw [range_comp, f.range_incl_eq_compl,
      image_compl_eq_range_sdiff_image κ.isOpenEmbedding_incl.injective, κ.range_incl,
      ← image_comp, sdiff_eq, ← compl_union]
    congr 1
    ext x
    simp only [TorusTubes.coreSet, compTubes, mem_union, mem_iUnion]
    constructor
    · rintro (⟨j, hj⟩ | h)
      · exact ⟨(f.endEquiv.symm j).1, by simpa [compTube, (f.endEquiv.symm j).2] using hj⟩
      · exact ⟨f.slot, by simpa [compTube] using h⟩
    · rintro ⟨i, hi⟩
      by_cases h : i = f.slot
      · subst h
        exact Or.inr (by simpa [compTube] using hi)
      · exact Or.inl ⟨_, by simpa [compTube, h] using hi⟩
  coord i := if h : i = f.slot then hf.choose else κ.coord (f.endEquiv ⟨i, h⟩)
  coord_mul i a b := by
    split_ifs
    · exact hf.choose_spec.1 a b
    · exact κ.coord_mul _ a b
  incl_torusEnd i p := by
    show κ.incl (f.incl (E.torusEnd i p)) = compTube f κ i _
    by_cases h : i = f.slot
    · subst h
      simp only [compTube]
      exact congrArg κ.incl (hf.choose_spec.2 p)
    · simp only [compTube, dif_neg h]
      exact (congrArg κ.incl (f.incl_torusEnd ⟨i, h⟩ p)).trans (κ.incl_torusEnd _ p)

/-- The solid torus of a filling followed by a closing at the filled end. -/
theorem comp_tube_slot (f : TorusFilling E M) (hf : f.IsLinear) (κ : M.Closing) (p : Circle × ℂ) :
    (κ.comp f hf).tubes.tube f.slot p = κ.incl (f.solidTorus p) := by
  show compTube f κ f.slot p = _
  simp [compTube]

/-- The solid tori of a filling followed by a closing at the other ends. -/
theorem comp_tube_of_ne (f : TorusFilling E M) (hf : f.IsLinear) (κ : M.Closing)
    {i : Fin E.numEnds} (h : i ≠ f.slot) (p : Circle × ℂ) :
    (κ.comp f hf).tubes.tube i p = κ.tubes.tube (f.endEquiv ⟨i, h⟩) p := by
  show compTube f κ i p = _
  simp [compTube, h]

end Closing

end TorusManifold

end SeibergWitten.TorsionSide

end
