/-
The varieties `Y_n` are smooth and projective.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.SmoothVariety
import Canon.Lemmas.StatementNotions.EquivariantSheaf.ChartCover.Ratios

/-!
# The varieties `Y_n` are smooth and projective

The cover of `Y_n` by the stack charts and their intersections is that of a smooth projective
variety.  A point is a smooth variety, and so are products.
-/

open AlgebraicGeometry CautisKamnitzer TensorProduct

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {P Q : Type} [Preorder P] [Preorder Q]

instance : IsSmoothVariety GradedRingDiagram.point where
  finite := inferInstance
  nonempty := inferInstance
  exists_isLUB _ _ := ⟨PUnit.unit, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  smooth _ := show Algebra.Smooth ℂ ℂ from {}
  exists_function _ := ⟨(1 : ℂ), fun _ _ _ => by
    show IsLocalization.Away (1 : ℂ) ℂ
    exact IsLocalization.away_of_isUnit_of_bijective ℂ isUnit_one Function.bijective_id⟩
  separated _ _ _ := eq_top_iff.2 fun x _ =>
    le_sup_left (α := Subalgebra ℂ ℂ) (a := AlgHom.range (AlgHom.id ℂ ℂ)) ⟨x, rfl⟩

/-- A product of smooth varieties is a smooth variety. -/
instance (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) [hX : IsSmoothVariety X]
    [hY : IsSmoothVariety Y] : IsSmoothVariety (X.prod Y) where
  finite := have := hX.finite; have := hY.finite; inferInstance
  nonempty := have := hX.nonempty; have := hY.nonempty; inferInstance
  exists_isLUB U V := by
    obtain ⟨W, hW⟩ := hX.exists_isLUB U.1 V.1
    obtain ⟨W', hW'⟩ := hY.exists_isLUB U.2 V.2
    exact ⟨(W, W'), isLUB_prod.2 ⟨by simpa [Set.image_pair] using hW,
      by simpa [Set.image_pair] using hW'⟩⟩
  smooth U := by
    have := hX.smooth U.1
    have := hY.smooth U.2
    exact Algebra.Smooth.comp ℂ (X.ring U.1) (X.ring U.1 ⊗[ℂ] Y.ring U.2)
  exists_function {U V} h := by
    obtain ⟨g, hg⟩ := hX.exists_function h.1
    obtain ⟨k, hk⟩ := hY.exists_function h.2
    refine ⟨g ⊗ₜ k, fun {W T} hW hT hlub => ?_⟩
    have h1 := isLUB_prod.1 hlub
    rw [Set.image_pair, Set.image_pair] at h1
    exact Algebra.TensorProduct.isLocalizationAway_map (X.res hT.1) (Y.res hT.2) _ _
      (hg hW.1 hT.1 h1.1) (hk hW.2 hT.2 h1.2)
  separated {U V W} hU hV hlub := by
    have h1 := isLUB_prod.1 hlub
    rw [Set.image_pair, Set.image_pair] at h1
    have hx := hX.separated hU.1 hV.1 h1.1
    have hy := hY.separated hU.2 hV.2 h1.2
    let S : Subalgebra ℂ (X.ring W.1 ⊗[ℂ] Y.ring W.2) :=
      (Algebra.TensorProduct.map (X.res hU.1) (Y.res hU.2)).range ⊔
        (Algebra.TensorProduct.map (X.res hV.1) (Y.res hV.2)).range
    have hl : S.comap Algebra.TensorProduct.includeLeft = ⊤ := by
      refine top_unique (hx ▸ sup_le ?_ ?_)
      · rintro _ ⟨a, rfl⟩
        exact le_sup_left (α := Subalgebra ℂ (X.ring W.1 ⊗[ℂ] Y.ring W.2))
          ⟨a ⊗ₜ 1, by simp⟩
      · rintro _ ⟨a, rfl⟩
        exact le_sup_right (α := Subalgebra ℂ (X.ring W.1 ⊗[ℂ] Y.ring W.2))
          ⟨a ⊗ₜ 1, by simp⟩
    have hr : S.comap Algebra.TensorProduct.includeRight = ⊤ := by
      refine top_unique (hy ▸ sup_le ?_ ?_)
      · rintro _ ⟨a, rfl⟩
        exact le_sup_left (α := Subalgebra ℂ (X.ring W.1 ⊗[ℂ] Y.ring W.2))
          ⟨1 ⊗ₜ a, by simp⟩
      · rintro _ ⟨a, rfl⟩
        exact le_sup_right (α := Subalgebra ℂ (X.ring W.1 ⊗[ℂ] Y.ring W.2))
          ⟨1 ⊗ₜ a, by simp⟩
    show S = ⊤
    refine eq_top_iff.2 fun x _ => ?_
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem S
    | tmul a b =>
      have ha : a ⊗ₜ[ℂ] (1 : Y.ring W.2) ∈ S := hl.ge (Algebra.mem_top (x := a))
      have hb : (1 : X.ring W.1) ⊗ₜ[ℂ] b ∈ S := hr.ge (Algebra.mem_top (x := b))
      simpa using mul_mem ha hb
    | add s t hs ht => exact add_mem (hs trivial) (ht trivial)

/-- The intersection of two opens is the one whose charts are those of either. -/
theorem isLUB_pair_iff {n : ℕ} {U V W : ChartSet n} : IsLUB {U, V} W ↔ W.1 = U.1 ∪ V.1 := by
  let J : ChartSet n := ⟨U.1 ∪ V.1, U.2.mono Finset.subset_union_left⟩
  have hJ : IsLUB {U, V} J :=
    ⟨by rintro _ (rfl | rfl); exacts [Finset.subset_union_left, Finset.subset_union_right],
      fun T hT => Finset.union_subset (hT (Set.mem_insert U {V}))
        (hT (Set.mem_insert_of_mem U (Set.mem_singleton V)))⟩
  exact ⟨fun h => congrArg Subtype.val (h.unique hJ), fun h => (Subtype.ext h : W = J) ▸ hJ⟩

variable {N n : ℕ} (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

instance : IsSmoothVariety (chartDiagram hn d w) where
  finite := inferInstance
  nonempty := ⟨⟨Finset.univ, Finset.univ_nonempty⟩⟩
  exists_isLUB U V :=
    ⟨⟨U.1 ∪ V.1, U.2.mono Finset.subset_union_left⟩, isLUB_pair_iff.2 rfl⟩
  smooth U := smooth_chartOverlap hn U
  exists_function {U V} h := by
    obtain ⟨v, hv⟩ := U.2
    refine ⟨∏ u ∈ V.1, wordRatio hn hv u, fun {W T} hW hT hlub => ?_⟩
    have h1 := isLocalizationAway_wordRatio_of_eq_union hn hT (hW hv) (isLUB_pair_iff.1 hlub)
    have h2 : chartRes hn hW (∏ u ∈ V.1, wordRatio hn hv u) =
        ∏ u ∈ V.1, wordRatio hn (hW hv) u :=
      (map_prod _ _ _).trans (Finset.prod_congr rfl fun u _ => chartRes_wordRatio hn hW hv u)
    rwa [← h2] at h1
  separated {U V W} hU hV hlub :=
    range_chartRes_sup_range_chartRes hn hU hV (isLUB_pair_iff.1 hlub)

instance : IsSmoothProjective (chartDiagram hn d w) where
  exists_ratio := ⟨fun v => wordRatio hn (Finset.mem_singleton_self v),
    fun v => wordRatio_self hn (Finset.mem_singleton_self v),
    fun u v t S hu hv => by
      refine (congrArg₂ (· * ·) (chartRes_wordRatio hn hu (Finset.mem_singleton_self u) v)
        (chartRes_wordRatio hn hv (Finset.mem_singleton_self v) t)).trans
        ((wordRatio_mul hn _ _ t).trans
          (chartRes_wordRatio hn hu (Finset.mem_singleton_self u) t).symm),
    fun v S hv => isLocalizationAway_wordRatio hn hv (Finset.mem_singleton_self v),
    fun v => finite_adjoin_wordRatio hn v⟩

end FurtherTheory.EquivariantSheaf

end
