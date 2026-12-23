/-
The exterior of a cable glued from that of a link and a cable space.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableSpace
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.DrillFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Gluing

/-!
# Replacing a solid torus by parallel ones

Let one of the solid tori along which a manifold is drilled be replaced by parallel thinner ones.
The manifold drilled along the new solid tori is glued from the old drilled one, its end at the
torus compressed, and a cable space.

## Main definitions

* `SeibergWitten.TorsionSide.Splitting`: a solid torus replaced by parallel thinner ones.
* `SeibergWitten.TorsionSide.Splitting.gluing`: the gluing.

## Main results

* `SeibergWitten.TorsionSide.Splitting.mapH_comp_inclH₁`,
  `SeibergWitten.TorsionSide.Splitting.mapH_comp_inclH₂`: the maps to the manifold.
-/

open scoped Manifold ContDiff Topology
open Set SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

namespace TorusTubes

variable {A : TorusManifold} {n k : ℕ} (T : TorusTubes A n) (i : Fin n) (ρ : EndProfile)
  (P : PlanePattern k)

/-- A cable space in the manifold. -/
def cableIncl : C((T.cableSpace i ρ P).carrier, A.carrier) :=
  ⟨fun u => u.1.1, continuous_subtype_val.comp continuous_subtype_val⟩

/-- A cable space is open in the manifold. -/
theorem isOpenEmbedding_cableIncl : Topology.IsOpenEmbedding (T.cableIncl i ρ P) :=
  (T.solidOpens i).2.isOpenEmbedding_subtypeVal.comp
    (T.patternTubes i ρ P).complement.2.isOpenEmbedding_subtypeVal

/-- A cable space is smoothly embedded in the manifold. -/
theorem isLocalDiffeomorph_cableIncl :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (T.cableIncl i ρ P) := fun u =>
  IsLocalDiffeomorphAt.comp (𝓡 3) A.carrier
    (Manifold.isLocalDiffeomorph_subtype_val (T.patternTubes i ρ P).complement u)
    (Manifold.isLocalDiffeomorph_subtype_val (T.solidOpens i) _)

/-- A cable space has the orientation of the manifold. -/
theorem preserves_cableIncl :
    (T.cableSpace i ρ P).orientation.Preserves A.orientation (T.cableIncl i ρ P) :=
  (A.orientation.restrictOpens_preserves (T.solidOpens i)).comp
    ((T.solidPiece i ρ).orientation.restrictOpens_preserves (T.patternTubes i ρ P).complement)
    ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) (T.solidOpens i)).contMDiff.mdifferentiable
      (by simp))
    ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞)
      (T.patternTubes i ρ P).complement).contMDiff.mdifferentiable (by simp))

/-- The outer end of the cable space. -/
def outerEnd : Fin (T.cableSpace i ρ P).numEnds :=
  finSumFinEquiv (Sum.inr (⟨0, Nat.one_pos⟩ : Fin 1))

/-- The outer end, in the manifold. -/
theorem cableIncl_outerEnd (p : Torus × ℝ) :
    T.cableIncl i ρ P ((T.cableSpace i ρ P).torusEnd (T.outerEnd i ρ P) p) =
      T.tube i (outerCoordinates ρ p) :=
  congrArg Subtype.val ((Drilling.drill (T.patternTubes i ρ P)).incl_torusEnd
    (Sum.inr (⟨0, Nat.one_pos⟩ : Fin 1)) p)

/-- An inner end, in the manifold. -/
theorem cableIncl_innerEnd (j : Fin k) (p : Torus × ℝ) :
    T.cableIncl i ρ P ((T.cableSpace i ρ P).torusEnd (finSumFinEquiv (Sum.inl j)) p) =
      T.tube i (P.plugMap j (coreCoordinates p)) :=
  congrArg Subtype.val ((Drilling.drill (T.patternTubes i ρ P)).incl_torusEnd (Sum.inl j) p)

/-- The cable space is the solid torus less the new cores. -/
theorem range_cableIncl :
    range (T.cableIncl i ρ P) =
      T.tube i '' (⋃ j, P.plugMap j '' {q | q.2 = 0})ᶜ := by
  have key : ∀ q, T.solidLift i q ∈ (T.patternTubes i ρ P).coreSet ↔
      q ∈ ⋃ j, P.plugMap j '' {q | q.2 = 0} := fun q => by
    refine (mem_iUnion.trans (exists_congr fun j => ?_)).trans mem_iUnion.symm
    exact ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, (T.isOpenEmbedding_solidLift i).injective e⟩,
      fun ⟨z, hz, e⟩ => ⟨z, hz, congrArg (T.solidLift i) e⟩⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨q, rfl⟩ := T.surjective_solidLift i y
    exact ⟨q, fun h => hy ((key q).2 h), rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨⟨T.solidLift i q, fun h => hq ((key q).1 h)⟩, rfl⟩

end TorusTubes

/-- The solid torus `i` replaced by parallel thinner ones. -/
structure Splitting {A : TorusManifold} {n k m : ℕ} (T : TorusTubes A n) (i : Fin n)
    (P : PlanePattern k) (T' : TorusTubes A m) where
  /-- The new solid tori are the other old ones and the thinner ones. -/
  equiv : Fin m ≃ {y // y ≠ i} ⊕ Fin k
  tube_eq : ∀ x, T'.tube x =
    Sum.elim (fun y : {y // y ≠ i} => T.tube y) (fun j => (T.tube i).comp (P.plugMap j)) (equiv x)

namespace Splitting

variable {A E N : TorusManifold} {n k m : ℕ} {T : TorusTubes A n} {i : Fin n}
  {P : PlanePattern k} {T' : TorusTubes A m} (S : Splitting T i P T') (ρ : EndProfile)
  (d : Drilling T E) (d' : Drilling T' N)

include S in
/-- The new cores are the other old ones and those inside the solid torus. -/
theorem mem_coreSet_iff {z : A.carrier} :
    z ∈ T'.coreSet ↔ (∃ y ≠ i, ∃ q : Circle × ℂ, q.2 = 0 ∧ T.tube y q = z) ∨
      z ∈ T.tube i '' ⋃ j, P.plugMap j '' {q | q.2 = 0} := by
  constructor
  · intro h
    obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 h
    rw [S.tube_eq]
    rcases S.equiv x with y | j
    · exact Or.inl ⟨y, y.2, q, hq, rfl⟩
    · exact Or.inr ⟨_, mem_iUnion.2 ⟨j, q, hq, rfl⟩, rfl⟩
  · rintro (⟨y, hy, q, hq, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact mem_iUnion.2 ⟨S.equiv.symm (Sum.inl ⟨y, hy⟩), q, hq, by simp [S.tube_eq]⟩
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hw
      exact mem_iUnion.2 ⟨S.equiv.symm (Sum.inr j), q, hq, by simp [S.tube_eq]⟩

/-- The old drilled piece, its end at the torus compressed, in the manifold. -/
def compressed (i : Fin n) : C(E.carrier, A.carrier) :=
  d.incl.comp (E.shrinkEnd (d.endEquiv (Sum.inl i)) ρ)

/-- A point of the old piece over the solid torus lies on its end. -/
theorem exists_torusEnd_eq {y : E.carrier} {q : Circle × ℂ} (h : d.incl y = T.tube i q) :
    ∃ p, E.torusEnd (d.endEquiv (Sum.inl i)) p = y ∧ coreCoordinates p = q := by
  obtain ⟨p, hp⟩ := range_coreCoordinates.ge (show q.2 ≠ 0 from fun h0 =>
    d.range_incl.le (mem_range_self y) (by rw [h]; exact (T.tube_mem_coreSet_iff i q).2 h0))
  refine ⟨p, d.isOpenEmbedding_incl.injective ?_, hp⟩
  rw [d.incl_torusEnd, h, ← hp]
  rfl

include S in
/-- The compressed old piece misses the new cores. -/
theorem compressed_notMem (y : E.carrier) : compressed ρ d i y ∉ T'.coreSet := fun h => by
  rcases S.mem_coreSet_iff.1 h with ⟨x, -, q, hq, e⟩ | ⟨q, hq, e⟩
  · exact d.range_incl.le (mem_range_self _) (mem_iUnion.2 ⟨x, q, hq, e⟩)
  · obtain ⟨p, hp, rfl⟩ := exists_torusEnd_eq d e.symm
    obtain ⟨j, w, -, hw⟩ := mem_iUnion.1 hq
    refine (E.range_shrinkEnd _ ρ).le (mem_range_self y) ⟨p, ?_, hp⟩
    have h₁ : ‖(coreCoordinates p).2‖ < 1 / 2 := hw ▸ P.norm_lt j w.2
    rw [norm_snd_coreCoordinates,
      show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num,
      Real.exp_lt_exp, neg_lt_neg_iff] at h₁
    exact ρ.bound_le.trans h₁.le

include S in
/-- The cable space misses the new cores. -/
theorem cableIncl_notMem (u : (T.cableSpace i ρ P).carrier) :
    T.cableIncl i ρ P u ∉ T'.coreSet := fun h => by
  obtain ⟨q, hq, e⟩ := (T.range_cableIncl i ρ P).le (mem_range_self u)
  rcases S.mem_coreSet_iff.1 h with ⟨x, hx, q', -, e'⟩ | ⟨q', hq', e'⟩
  · exact disjoint_left.1 (T.disjoint_tube hx) ⟨q', rfl⟩ ⟨q, e.trans e'.symm⟩
  · rw [(T.isOpenEmbedding_tube i).injective (e'.trans e.symm)] at hq'
    exact hq hq'

/-- The first inclusion. -/
def incl₁ : C(E.carrier, N.carrier) :=
  liftThrough d'.isOpenEmbedding_incl.isEmbedding (compressed ρ d i)
    fun y => d'.range_incl.ge (S.compressed_notMem ρ d y)

/-- The second inclusion. -/
def incl₂ : C((T.cableSpace i ρ P).carrier, N.carrier) :=
  liftThrough d'.isOpenEmbedding_incl.isEmbedding (T.cableIncl i ρ P)
    fun u => d'.range_incl.ge (S.cableIncl_notMem ρ u)

/-- The first inclusion lies over the compressed old piece. -/
theorem incl_comp_incl₁ : d'.incl.comp (S.incl₁ ρ d d') = compressed ρ d i :=
  comp_liftThrough _ _ _

/-- The second inclusion lies over the cable space. -/
theorem incl_comp_incl₂ : d'.incl.comp (S.incl₂ ρ d') = T.cableIncl i ρ P :=
  comp_liftThrough _ _ _

/-- The first inclusion, in the manifold. -/
theorem incl_incl₁ (y : E.carrier) : d'.incl (S.incl₁ ρ d d' y) = compressed ρ d i y :=
  congrArg (fun f : C(E.carrier, A.carrier) => f y) (S.incl_comp_incl₁ ρ d d')

/-- The second inclusion, in the manifold. -/
theorem incl_incl₂ (u : (T.cableSpace i ρ P).carrier) :
    d'.incl (S.incl₂ ρ d' u) = T.cableIncl i ρ P u :=
  congrArg (fun f : C((T.cableSpace i ρ P).carrier, A.carrier) => f u) (S.incl_comp_incl₂ ρ d')

/-- The compressed old piece is smoothly embedded. -/
theorem isLocalDiffeomorph_compressed :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (compressed ρ d i) := fun y =>
  IsLocalDiffeomorphAt.comp (𝓡 3) A.carrier (E.isLocalDiffeomorph_shrinkEnd _ ρ y)
    (d.isLocalDiffeomorph_incl _)

/-- The glued end of the old piece. -/
def slot₁ : Fin 1 ↪ Fin E.numEnds :=
  ⟨fun _ => d.endEquiv (Sum.inl i), Function.injective_of_subsingleton _⟩

/-- The glued end of the cable space. -/
def slot₂ : Fin 1 ↪ Fin (T.cableSpace i ρ P).numEnds :=
  ⟨fun _ => T.outerEnd i ρ P, Function.injective_of_subsingleton _⟩

/-- The end of a factor over an end of the new piece. -/
def oldEnd : Fin m ⊕ Fin A.numEnds →
    {e // e ∉ range (slot₁ (i := i) d)} ⊕
      {e // e ∉ range (slot₂ (T := T) (i := i) (P := P) ρ)}
  | Sum.inl x => Sum.elim
      (fun y : {y // y ≠ i} => Sum.inl ⟨d.endEquiv (Sum.inl y), fun ⟨_, h⟩ =>
        y.2 (Sum.inl_injective (d.endEquiv.injective h)).symm⟩)
      (fun j => Sum.inr ⟨finSumFinEquiv (Sum.inl j), fun ⟨_, h⟩ =>
        Sum.inr_ne_inl (finSumFinEquiv.injective h)⟩)
      (S.equiv x)
  | Sum.inr a => Sum.inl ⟨d.endEquiv (Sum.inr a), fun ⟨_, h⟩ =>
      Sum.inr_ne_inl (d.endEquiv.injective h).symm⟩

/-- The ends of the new piece are the ends which are not glued. -/
theorem bijective_oldEnd : Function.Bijective (S.oldEnd ρ d) := by
  constructor
  · have hl : ∀ x a, S.oldEnd ρ d (Sum.inl x) ≠ S.oldEnd ρ d (Sum.inr a) := fun x a h => by
      simp only [oldEnd] at h
      rcases hx : S.equiv x with y | j
      · rw [hx] at h
        exact Sum.inl_ne_inr (d.endEquiv.injective (congrArg Subtype.val (Sum.inl_injective h)))
      · rw [hx] at h
        exact Sum.inr_ne_inl h
    rintro (x | a) (x' | a') h
    · refine congrArg Sum.inl (S.equiv.injective ?_)
      simp only [oldEnd] at h
      rcases hx : S.equiv x with y | j <;> rcases hx' : S.equiv x' with y' | j' <;>
        rw [hx, hx'] at h
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective (d.endEquiv.injective
          (congrArg Subtype.val (Sum.inl_injective h)))))
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · exact congrArg Sum.inr (Sum.inl_injective (finSumFinEquiv.injective
          (congrArg Subtype.val (Sum.inr_injective h))))
    · exact absurd h (hl x a')
    · exact absurd h.symm (hl x' a)
    · exact congrArg Sum.inr (Sum.inr_injective (d.endEquiv.injective
        (congrArg Subtype.val (Sum.inl_injective h))))
  · rintro (⟨e, he⟩ | ⟨e, he⟩)
    · obtain ⟨y | a, rfl⟩ := d.endEquiv.surjective e
      · refine ⟨Sum.inl (S.equiv.symm (Sum.inl ⟨y, fun h => he ⟨0, ?_⟩⟩)), by simp [oldEnd]⟩
        subst h
        rfl
      · exact ⟨Sum.inr a, rfl⟩
    · obtain ⟨j | b, hb⟩ := finSumFinEquiv.surjective e
      · subst hb
        exact ⟨Sum.inl (S.equiv.symm (Sum.inr j)), by simp [oldEnd]⟩
      · refine absurd ⟨0, ?_⟩ he
        rw [← hb]
        exact congrArg (fun b => finSumFinEquiv (Sum.inr b))
          (Subsingleton.elim (α := Fin 1) _ b)

/-- **The exterior with one solid torus replaced by parallel ones is glued from the old exterior
and a cable space.** -/
def gluing : TorusGluing E (T.cableSpace i ρ P) N where
  incl₁ := S.incl₁ ρ d d'
  incl₂ := S.incl₂ ρ d'
  isOpenEmbedding_incl₁ := .of_comp _ d'.isOpenEmbedding_incl (by
    rw [← ContinuousMap.coe_comp, S.incl_comp_incl₁]
    exact d.isOpenEmbedding_incl.comp (E.isOpenEmbedding_shrinkEnd _ ρ))
  isOpenEmbedding_incl₂ := .of_comp _ d'.isOpenEmbedding_incl (by
    rw [← ContinuousMap.coe_comp, S.incl_comp_incl₂]
    exact T.isOpenEmbedding_cableIncl i ρ P)
  isLocalDiffeomorph_incl₁ := isLocalDiffeomorph_of_comp_left (S.incl₁ ρ d d').continuous
    d'.isLocalDiffeomorph_incl
    (by rw [← ContinuousMap.coe_comp, S.incl_comp_incl₁]
        exact isLocalDiffeomorph_compressed (i := i) ρ d)
  isLocalDiffeomorph_incl₂ := isLocalDiffeomorph_of_comp_left (S.incl₂ ρ d').continuous
    d'.isLocalDiffeomorph_incl
    (by rw [← ContinuousMap.coe_comp, S.incl_comp_incl₂]
        exact T.isLocalDiffeomorph_cableIncl i ρ P)
  preserves_incl₁ := preserves_of_comp_left
    (isLocalDiffeomorph_of_comp_left (S.incl₁ ρ d d').continuous d'.isLocalDiffeomorph_incl
      (by rw [← ContinuousMap.coe_comp, S.incl_comp_incl₁]
          exact isLocalDiffeomorph_compressed (i := i) ρ d))
    d'.isLocalDiffeomorph_incl d'.preserves_incl
    (by rw [← ContinuousMap.coe_comp, S.incl_comp_incl₁]
        exact d.preserves_incl.comp (E.preserves_shrinkEnd _ ρ)
          (d.isLocalDiffeomorph_incl.contMDiff.mdifferentiable (by simp))
          ((E.isLocalDiffeomorph_shrinkEnd _ ρ).contMDiff.mdifferentiable (by simp)))
  preserves_incl₂ := preserves_of_comp_left
    (isLocalDiffeomorph_of_comp_left (S.incl₂ ρ d').continuous d'.isLocalDiffeomorph_incl
      (by rw [← ContinuousMap.coe_comp, S.incl_comp_incl₂]
          exact T.isLocalDiffeomorph_cableIncl i ρ P))
    d'.isLocalDiffeomorph_incl d'.preserves_incl
    (by rw [← ContinuousMap.coe_comp, S.incl_comp_incl₂]; exact T.preserves_cableIncl i ρ P)
  numSeams := 1
  slot₁ := slot₁ d
  slot₂ := slot₂ ρ
  seamMap _ := Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) Torus ∞
  incl_seam _ q t := by
    apply d'.isOpenEmbedding_incl.injective
    rw [S.incl_incl₁, S.incl_incl₂]
    show d.incl (E.shrinkEnd _ ρ (E.torusEnd (d.endEquiv (Sum.inl i)) (q, t))) =
      T.cableIncl i ρ P ((T.cableSpace i ρ P).torusEnd (T.outerEnd i ρ P) (q, -t))
    rw [TorusManifold.shrinkEnd_torusEnd, d.incl_torusEnd, T.cableIncl_outerEnd,
      outerCoordinates_apply, neg_neg]
    rfl
  range_union := eq_univ_of_forall fun x => by
    by_cases h : d'.incl x ∈ range (T.tube i)
    · obtain ⟨q, hq⟩ := h
      obtain ⟨u, hu⟩ := (T.range_cableIncl i ρ P).ge ⟨q, fun hc =>
        d'.range_incl.le (mem_range_self x) (S.mem_coreSet_iff.2 (Or.inr ⟨q, hc, hq⟩)), hq⟩
      exact Or.inr ⟨u, d'.isOpenEmbedding_incl.injective ((S.incl_incl₂ ρ d' u).trans hu)⟩
    · obtain ⟨y, hy⟩ := d.range_incl.ge fun hc => by
        obtain ⟨l, q, hq, e⟩ := mem_iUnion.1 hc
        by_cases hl : l = i
        · exact h ⟨q, hl ▸ e⟩
        · exact d'.range_incl.le (mem_range_self x)
            (S.mem_coreSet_iff.2 (Or.inl ⟨l, hl, q, hq, e⟩))
      obtain ⟨z, hz⟩ := (E.range_shrinkEnd (d.endEquiv (Sum.inl i)) ρ).ge
        (show y ∈ (E.torusEnd (d.endEquiv (Sum.inl i)) '' {p | ρ.bound ≤ p.2})ᶜ from
          fun ⟨p, _, hp⟩ => h ⟨coreCoordinates p, by rw [← hy, ← hp, d.incl_torusEnd]; rfl⟩)
      refine Or.inl ⟨z, d'.isOpenEmbedding_incl.injective ((S.incl_incl₁ ρ d d' z).trans ?_)⟩
      rw [← hy, ← hz]
      rfl
  range_inter := by
    show range (S.incl₁ ρ d d') ∩ range (S.incl₂ ρ d') =
      ⋃ _ : Fin 1, S.incl₁ ρ d d' '' range (E.torusEnd (d.endEquiv (Sum.inl i)))
    rw [iUnion_const]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨y, rfl⟩, u, hu⟩
      obtain ⟨q, -, hq⟩ := (T.range_cableIncl i ρ P).le (mem_range_self u)
      have h : compressed ρ d i y = T.tube i q := by
        rw [← S.incl_incl₁ ρ d d', ← hu, S.incl_incl₂, hq]
      obtain ⟨p, hp, -⟩ := exists_torusEnd_eq d h
      refine mem_image_of_mem _ ?_
      by_contra hy
      rw [E.shrinkEnd_of_notMem _ ρ fun h' => hy (image_subset_range _ _ h')] at hp
      exact hy ⟨p, hp⟩
    · rintro _ ⟨_, ⟨⟨q, t⟩, rfl⟩, rfl⟩
      refine ⟨mem_range_self _,
        (T.cableSpace i ρ P).torusEnd (T.outerEnd i ρ P) (q, -t), ?_⟩
      apply d'.isOpenEmbedding_incl.injective
      rw [S.incl_incl₁, S.incl_incl₂, T.cableIncl_outerEnd, outerCoordinates_apply, neg_neg]
      show _ = d.incl (E.shrinkEnd _ ρ _)
      rw [TorusManifold.shrinkEnd_torusEnd, d.incl_torusEnd]
      rfl
  endEquiv := (Equiv.ofBijective _ (S.bijective_oldEnd ρ d)).symm.trans d'.endEquiv
  incl₁_torusEnd e p := by
    obtain ⟨x, hx⟩ := (S.bijective_oldEnd ρ d).surjective (Sum.inl e)
    rw [Equiv.trans_apply, ← hx, Equiv.ofBijective_symm_apply_apply]
    apply d'.isOpenEmbedding_incl.injective
    rw [S.incl_incl₁, d'.incl_torusEnd]
    show d.incl (E.shrinkEnd _ ρ (E.torusEnd e.1 p)) = _
    rw [E.shrinkEnd_torusEnd_of_ne _ ρ
      (show e.1 ≠ d.endEquiv (Sum.inl i) from fun h => e.2 ⟨0, h.symm⟩)]
    rcases x with x | a
    · simp only [oldEnd] at hx
      rcases hy : S.equiv x with y | j <;> rw [hy] at hx
      · rw [← congrArg Subtype.val (Sum.inl_injective hx), d.incl_torusEnd]
        show T.tube y (coreCoordinates p) = T'.tube x (coreCoordinates p)
        rw [S.tube_eq, hy]
        rfl
      · exact absurd hx Sum.inr_ne_inl
    · rw [← congrArg Subtype.val (Sum.inl_injective hx), d.incl_torusEnd]
      rfl
  incl₂_torusEnd e p := by
    obtain ⟨x, hx⟩ := (S.bijective_oldEnd ρ d).surjective (Sum.inr e)
    rw [Equiv.trans_apply, ← hx, Equiv.ofBijective_symm_apply_apply]
    apply d'.isOpenEmbedding_incl.injective
    rw [S.incl_incl₂, d'.incl_torusEnd]
    rcases x with x | a
    · simp only [oldEnd] at hx
      rcases hy : S.equiv x with y | j <;> rw [hy] at hx
      · exact absurd hx Sum.inl_ne_inr
      · rw [← congrArg Subtype.val (Sum.inr_injective hx), T.cableIncl_innerEnd]
        show _ = T'.tube x (coreCoordinates p)
        rw [S.tube_eq, hy]
        rfl
    · exact absurd hx Sum.inl_ne_inr

/-- Into the manifold, the first inclusion is the old one on homology. -/
theorem mapH_comp_inclH₁ :
    (TorusManifold.mapH d'.incl).comp (S.gluing ρ d d').inclH₁ = TorusManifold.mapH d.incl := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨c, rfl⟩ := E.surjective_classMap x
  show TorusManifold.mapH d'.incl (TorusManifold.mapH (S.incl₁ ρ d d') (E.classMap c)) = _
  rw [TorusManifold.mapH_classMap, TorusManifold.mapH_classMap, ← integralH1.map_comp_apply,
    S.incl_comp_incl₁, compressed, integralH1.map_comp_apply, ← TorusManifold.mapH_classMap,
    ← TorusManifold.mapH_classMap, E.mapH_shrinkEnd, AddMonoidHom.id_apply]

/-- Into the manifold, the second inclusion is that of the cable space. -/
theorem mapH_comp_inclH₂ :
    (TorusManifold.mapH d'.incl).comp (S.gluing ρ d d').inclH₂ =
      TorusManifold.mapH (T.cableIncl i ρ P) := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨c, rfl⟩ := (T.cableSpace i ρ P).surjective_classMap x
  show TorusManifold.mapH d'.incl (TorusManifold.mapH (S.incl₂ ρ d')
    ((T.cableSpace i ρ P).classMap c)) = _
  rw [TorusManifold.mapH_classMap, TorusManifold.mapH_classMap, TorusManifold.mapH_classMap,
    ← integralH1.map_comp_apply, S.incl_comp_incl₂]

end Splitting

end SeibergWitten.TorsionSide

end
