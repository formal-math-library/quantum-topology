/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Lemmas.Skein.Wall.ArcSqueeze
import Canon.Lemmas.Skein.Wall.LoopOff

/-!
# The trivial arc relation off the wall

Let `W` be a wall curve of the oriented surface `S`.

* `Skein.IsOrientedHalfDisc.mem_connectedComponentIn_boundary`: a chart at a boundary point
  sends the boundary line into one component of the boundary of the surface.
* `Skein.StatedTangle.exists_isTrivialArcUnionOff_of`: **Trivial arcs off the wall.**  A stated
  tangle and its union with a trivial arc at the boundary are isotopic to such a pair whose
  half-ball does not meet the wall and whose members are transverse to the wall.

The three inputs of the theorem are hypotheses of its statement, as in
`Skein.StatedTangle.exists_isTrivialLoopUnionOff_of`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [FiniteDimensional ℝ E] in
/-- An orientation-preserving chart at a boundary point sends the points of the boundary line
of the half-plane into one connected component of the boundary of the surface. -/
theorem IsOrientedHalfDisc.mem_connectedComponentIn_boundary {o : Manifold.Orientation I S}
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ) {x : EuclideanHalfSpace 2}
    (hx : x.val 0 = 0) : ψ x ∈ connectedComponentIn (I.boundary S) (ψ 0) := by
  have hB : ∀ y ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2), ψ y ∈ I.boundary S := fun y hy =>
    (hψ.2.2.2 y).2 ((Manifold.mem_boundary_euclideanHalfSpace_iff y).1 hy)
  have hpre : IsPreconnected (ψ '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :=
    isPreconnected_boundary_halfPlane.image _ hψ.1.continuous.continuousOn
  have hzero : (0 : EuclideanHalfSpace 2) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    (Manifold.mem_boundary_euclideanHalfSpace_iff 0).2 rfl
  exact hpre.subset_connectedComponentIn (mem_image_of_mem _ hzero)
    (by rintro _ ⟨y, hy, rfl⟩; exact hB y hy)
    (mem_image_of_mem _ ((Manifold.mem_boundary_euclideanHalfSpace_iff x).2 hx))

namespace StatedTangle

open KRel

/-- **Trivial arcs off the wall, from three inputs.**  Let `W` be a wall curve of the oriented
surface `S`.  Suppose that isotopy of stated tangles is an equivalence relation, that every germ
of a tangle is carried to good position by the end of a smooth family of diffeomorphisms of the
thickened surface which fix the points over a given closed set off the wall and over the
boundary, and that germs in good position have vertical realisations.  Then a
stated tangle and its union with a trivial arc at the boundary are isotopic to such a pair whose
half-ball does not meet `W × ℝ` and whose members are transverse to `W`.

The chart of the arc is first squeezed towards the boundary, which the wall does not meet; the
arc follows by an isotopy which does not move its ends.  Then the tangle is put in transverse
position by isotopies which touch neither the small half-ball nor the heights of the two ends
of the arc over their component of the boundary
(`Skein.KRel.exists_isWallTransverse_rel_of`). -/
theorem exists_isTrivialArcUnionOff_of [T2Space S] (o : Manifold.Orientation I S) {W : Set S}
    (hW : IsWallCurve I W)
    (heqv : Equivalence (IsotopicB (I := I) (X := I.boundary S) (L := ℤˣ)))
    (hjunc : ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → ∀ {Q : Set S}, IsClosed Q → Disjoint Q W →
      ∃ Ψ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
        ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun q : ℝ × S × ℝ => Ψ q.1 q.2) ∧
        (∀ x, Ψ 0 x = x) ∧ (∀ v x, x.1 ∈ Q ∪ I.boundary S → Ψ v x = x) ∧
        IsCoreGood o W (fun i q => Ψ 1 (c i q)) (fun j q => Ψ 1 (a j q)))
    (hfrm : ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T : StatedSurfaceTangle I S, IsVerticalRealisation I W c a σ T)
    {μ ν : ℤˣ} {T T' : StatedSurfaceTangle I S} (h : IsTrivialArcUnion o μ ν T T') :
    ∃ T₁ T₁' : StatedSurfaceTangle I S, IsTrivialArcUnionOff o W μ ν T₁ T₁' ∧
      T.IsotopicB T₁ ∧ T'.IsotopicB T₁' ∧ T₁.IsWallTransverse W ∧ T₁'.IsWallTransverse W := by
  -- the chart of the arc, squeezed off the wall
  obtain ⟨ψ, f, T'', hψ, hf, hψW, hdisj, hnb, hB'', he'', e₀⟩ :=
    h.exists_isotopicB_off hW.isClosed hW.disjoint_boundary
  have hfmono : StrictMono f := strictMono_of_deriv_pos hf.2
  -- the half-ball of the arc, and the heights of its ends over their component of the boundary
  set C : Set S := connectedComponentIn (I.boundary S) (ψ 0) with hC
  set K : Set (S × ℝ) :=
    Prod.map ψ f '' standardHalfBall ∪ C ×ˢ Icc (f (-1 / 4)) (f (5 / 4)) with hK
  have hψ0 : ψ 0 ∈ I.boundary S := (hψ.2.2.2 0).2 rfl
  have hCsub : C ⊆ I.boundary S := connectedComponentIn_subset _ _
  have hCcl : IsClosed C := by
    have hbd : IsClosed (I.boundary S) := ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
    rw [hC, connectedComponentIn_eq_image hψ0]
    exact hbd.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hKcl : IsClosed K :=
    ((TwoPunctures.isCompact_standardHalfDisc.prod isCompact_Icc).image
      (hψ.1.continuous.prodMap hf.1.continuous)).isClosed.union (hCcl.prod isClosed_Icc)
  have hQc : IsCompact (ψ '' standardHalfDisc) :=
    TwoPunctures.isCompact_standardHalfDisc.image hψ.1.continuous
  have hlow : ∀ q ∈ Prod.map ψ f '' lowerEnd, f (-1 / 4) ≤ q.2 := by
    rintro _ ⟨p, ⟨-, -, hp⟩, rfl⟩
    exact hfmono.monotone (by linarith [(abs_le.1 hp).1])
  have hupp : ∀ q ∈ Prod.map ψ f '' upperEnd, q.2 ≤ f (5 / 4) := by
    rintro _ ⟨p, ⟨-, -, hp⟩, rfl⟩
    exact hfmono.monotone (by linarith [(abs_le.1 hp).2])
  have hlow0 : Prod.map ψ f (HalfPlaneBoundary.bpt 1, (-1 / 4 : ℝ)) ∈ Prod.map ψ f '' lowerEnd :=
    mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero 1, HalfPlaneBoundary.bpt_val_one 1,
      by norm_num [abs_le]⟩
  have hupp0 : Prod.map ψ f (HalfPlaneBoundary.bpt (-1), (5 / 4 : ℝ)) ∈
      Prod.map ψ f '' upperEnd :=
    mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero (-1), HalfPlaneBoundary.bpt_val_one (-1),
      by norm_num [abs_le]⟩
  have hTK : Disjoint T.1.1 K := by
    refine hdisj.symm.union_right (disjoint_left.2 ?_)
    rintro p hp ⟨hpC, hpI⟩
    exact hnb p hp (hCsub hpC) (connectedComponentIn_eq hpC).symm _ hlow0 _ hupp0 hpI
  have hKQ : ∀ x ∈ K, x.1 ∈ ψ '' standardHalfDisc ∪ I.boundary S := by
    rintro x (⟨p, hp, rfl⟩ | hx)
    · exact Or.inl (mem_image_of_mem _ hp.1)
    · exact Or.inr (hCsub hx.1)
  -- the tangle in transverse position, off the half-ball and the heights of the ends
  obtain ⟨T₁, hT₁W, e₁, hT₁K, hspec⟩ := exists_isWallTransverse_rel_of o hW.disjoint_boundary
    heqv hjunc hfrm hKcl hTK hQc.isClosed hψW hKQ
  -- the arc stands by
  have hsys := bandSystemSet_returnBand ψ f
  have hadd : ∀ e : ℤˣ → Set (S × ℝ),
      addEnds e (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν = fun l => e l ∪
        bandEnds (fun _ : Fin 1 => returnBand ψ f) (fun _ b => bif b then ν else μ) l := by
    intro e
    rw [bandEnds_returnBand ψ f μ ν]
    funext l
    simp only [addEnds, empty_union, union_assoc]
  obtain ⟨T₁', hT₁', e₂, hT₁'W⟩ := hspec (fun i : Fin 0 => i.elim0)
    (fun _ : Fin 1 => returnBand ψ f) (fun _ b => bif b then ν else μ)
    (isTangleParam_returnBand hψ hf)
    (by
      rw [hsys]
      exact (image_mono returnArc_subset_standardHalfBall).trans subset_union_left)
    (by
      rw [hsys]
      rintro _ ⟨⟨x, t⟩, hxt, rfl⟩ hqb p hpb hcomp hh
      have hxC : ψ x ∈ C := hψ.mem_connectedComponentIn_boundary ((hψ.2.2.2 x).1 hqb)
      have hcomp' : connectedComponentIn (I.boundary S) p.1 =
          connectedComponentIn (I.boundary S) (ψ x) := hcomp
      have hpC : p.1 ∈ C := by
        have := mem_connectedComponentIn hpb
        rwa [hcomp', ← connectedComponentIn_eq hxC] at this
      have ht : t ∈ Icc (-1 / 4 : ℝ) (5 / 4) := (abs_le_of_mem_returnArc hxt).2
      refine Or.inr ⟨hpC, ?_⟩
      rw [hh]
      exact ⟨hfmono.monotone ht.1, hfmono.monotone ht.2⟩)
    T'' (by rw [hsys]; exact Prod.ext hB'' (he''.trans (hadd _)))
  refine ⟨T₁, T₁', ⟨ψ, f, hψ, hf, ?_, ?_, ?_, ?_, ?_⟩, e₁, heqv.trans e₀ e₂, hT₁W, hT₁'W⟩
  · rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hpW
    exact disjoint_left.1 hψW (mem_image_of_mem ψ hp.1) hpW
  · exact (hT₁K.mono_right subset_union_left).symm
  · intro p hp hpb hcomp q hq q' hq' hpI
    have hpC : p.1 ∈ C := by
      rw [hC, ← hcomp]
      exact mem_connectedComponentIn hpb
    exact disjoint_left.1 hT₁K hp
      (Or.inr ⟨hpC, (hlow q hq).trans hpI.1, hpI.2.trans (hupp q' hq')⟩)
  · rw [hT₁', hsys]
  · rw [hT₁', hadd]

end StatedTangle

end Skein
