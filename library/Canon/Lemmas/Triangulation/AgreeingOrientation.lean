import Canon.Bordism.FundamentalChain
import Canon.Lemmas.SharedLemmasB.LocalOrientation
import Canon.Lemmas.Checks.FundamentalOrientation
import Canon.Lemmas.Links3.Manifold.LocalCycleClass
import Canon.Lemmas.Triangulation.ClosedManifoldOrientation

/-!
# The orientation of a triangulation that agrees with the manifold

Let `T` be a triangulation of a closed manifold `M`, any homeomorphism from the realisation of a
finite complex onto `M`.  An orientation of `M` gives a sign to each top simplex of `T`: with this
sign the simplex represents the orientation at its inner points.  These signs are an orientation of
`T`, so an orientation of a triangulated closed manifold is the same in the two senses.

## Main results

* `TriangulationB.existsUnique_isFundamental`: there is exactly one orientation of the
  triangulation that agrees with the orientation of the manifold.
-/

open AlgebraicTopology Module
open scoped Manifold

namespace TriangulationB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M] {T : TriangulationB M} {d : ℕ}
  {o : Manifold.Orientation I M}

/-- In positive dimension the signs by which the top simplices represent the orientation of the
manifold are an orientation of the triangulation. -/
private theorem exists_isFundamental_succ [T2Space M] (T : TriangulationB M)
    (o : Manifold.Orientation I M) (hd : finrank ℝ E = d + 1) :
    ∃ oT : T.Orientation (d + 1), oT.IsFundamental o := by
  have hc : CompactSpace M :=
    have : CompactSpace T.complex.stdRealization := inferInstance
    T.toHomeomorph.compactSpace
  have hM : TopManifold.IsClosedManifold (d + 1) M := hd ▸
    TopManifold.isClosedManifold_of_compactSpace fun x =>
      SharedLemmasB.exists_euclideanChart (I := I) x
  obtain ⟨μ, hμ⟩ : ∃ μ : TopManifold.ROrientation ℤ (d + 1) M, ∀ x, ∃ z : singularChain M (d + 1),
      Manifold.IsLocalCycleAt o z x ∧ relChainClass {x}ᶜ (d + 1) z = (μ.toFun x).val := by
    have h0 : finrank ℝ E ≠ 0 := by omega
    rw [← hd]
    obtain ⟨μ, hμ, -⟩ := SharedLemmasB.existsUnique_isHomologicalForm h0 o
    exact ⟨μ, fun x => Published3.exists_isLocalCycleAt_of_hasSimplexClass (hμ x)⟩
  obtain ⟨e, he⟩ := Orientation.exists_equiv_rOrientation hM T
  refine ⟨e.symm μ, hd, fun s b hb => ?_⟩
  have hb' : ∀ i, b i ≠ 0 := fun i => (hb i).ne'
  obtain ⟨z, hz, hzμ⟩ := hμ (s.toSingular b)
  have h := he (e.symm μ) s b hb'
  rw [e.apply_symm_apply, ← hzμ] at h
  generalize e.symm μ = oT at h ⊢
  have h0 : singularChainBoundary M (d + 1) oT.singularChain ∈
      singularChainsIn M {s.toSingular b}ᶜ d := by
    rw [oT.singularChainBoundary_singularChain]
    exact Submodule.zero_mem _
  have h1 := oT.homologousRel_singularChain_single_of_ne_zero s hb'
  have h2 := relChainClass_eq_of_homologousRel (n := d + 1) h0 h1
  exact (hz.of_homologousRel (Checks.FundamentalOrientation.homologousRel_of_relChainClass_eq
    (Published3.singularChainBoundary_mem_of_isLocalCycleAt hd hz) h0
      (h.trans h2.symm))).of_homologousRel h1

/-- In dimension zero the signs of the points are an orientation of the triangulation. -/
private theorem exists_isFundamental_zero (T : TriangulationB M) (o : Manifold.Orientation I M)
    (hd : finrank ℝ E = 0) : ∃ oT : T.Orientation 0, oT.IsFundamental o := by
  classical
  have h : ∀ s : T.Simplex 0, ∃ c : ℤˣ, ∀ b : stdSimplex ℝ (Fin 1),
      Manifold.IsLocalCycleAt o (Finsupp.single s.toSSet (c : ℤ)) (s.toSingular b) := by
    intro s
    let b₀ : stdSimplex ℝ (Fin 1) := stdSimplex.barycenter
    let x := s.toSingular b₀
    let v : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := finBasis ℝ E
    obtain ⟨c, hc⟩ : ∃ c : ℤˣ, v.orientation = o.toFun x ∧ (c : ℤ) = 1 ∨
        v.orientation = -o.toFun x ∧ (c : ℤ) = -1 := by
      have hf : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
      rcases v.orientation.eq_or_eq_neg (o.toFun x) (Fintype.card_fin _) with h | h
      · exact ⟨1, .inl ⟨h, rfl⟩⟩
      · exact ⟨-1, .inr ⟨h, rfl⟩⟩
    have hsum : ∀ t : stdSimplex ℝ (Fin 1), ∑ k, t.1 k • extChartAt I x x = extChartAt I x x :=
      fun t => by rw [← Finset.sum_smul, t.2.2, one_smul]
    refine ⟨c, fun b => ?_⟩
    rw [Subsingleton.elim b b₀]
    refine ⟨fun _ => extChartAt I x x, v, b₀, s.toSSet, 0, 0, c, fun i => ?_, hc, ?_, ?_, ?_,
      Submodule.zero_mem _, ?_⟩
    · exact (Fin.cast hd i).elim0
    · exact fun i => inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    · exact hsum b₀
    · intro t
      rw [hsum t]
      refine ⟨mem_extChartAt_target x, ?_⟩
      rw [extChartAt_to_inv x, Subsingleton.elim t b₀]
      exact DFunLike.congr_fun (s.toMap_toSSet) b₀
    · simp
  choose c hc using h
  refine ⟨⟨c, fun t ht => ?_⟩, hd, fun s b _ => hc s b⟩
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => if_neg fun h => ?_
  have h1 := Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s.1 s.2.2 i)
  have h2 : t.card = 0 := by rw [← h]; exact h1.trans (by rw [s.2.2])
  exact (Finset.card_pos.2 (T.nonempty_of_mem t ht)).ne' h2

/-- Two orientations of a triangulation that agree with the same orientation of the manifold are
equal. -/
theorem Orientation.IsFundamental.eq [T2Space M] {oT oT' : T.Orientation d}
    (h : oT.IsFundamental o) (h' : oT'.IsFundamental o) : oT = oT' := by
  have hz := oT.isFundamentalCycle_singularChain_iff.2 h
  have hz' := oT'.isFundamentalCycle_singularChain_iff.2 h'
  have hs : oT.sign = oT'.sign := funext fun s => by
    by_contra hne
    let b : stdSimplex ℝ (Fin (d + 1)) := stdSimplex.barycenter
    have hb : ∀ i, 0 < b i := fun i => inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    have hl := h.2 s b hb
    have hl' := h'.2 s b hb
    have hm := Published3.singularChainBoundary_mem_of_isLocalCycleAt h.1 hl
    have h1 := Published3.relChainClass_eq_of_isLocalCycleAt h.1
      BoundarylessManifold.isInteriorPoint hl hl'
    have h2 := Published3.relChainClass_eq_of_isLocalCycleAt h.1
      BoundarylessManifold.isInteriorPoint (hz.2.2 _ BoundarylessManifold.isInteriorPoint) hl
    rw [Int.units_ne_iff_eq_neg.1 (Ne.symm hne), Units.val_neg, Finsupp.single_neg,
      ← neg_one_zsmul (Finsupp.single _ _), relChainClass_zsmul hm, neg_one_zsmul, ← h2] at h1
    exact (Checks.FundamentalOrientation.eq_or_eq_neg I h.1
      (Checks.FundamentalOrientation.span_relChainClass hz _)
      (Checks.FundamentalOrientation.span_relChainClass hz _)).2 h1.symm
  cases oT
  cases oT'
  cases hs
  rfl

/-- **The orientation of a triangulated closed manifold.**  Let `T` be a triangulation of a manifold
`M` without boundary and of dimension `d`.  For every orientation `o` of `M` there is exactly one
orientation of `T` that agrees with it: every top simplex, with its sign, represents `o` at its
inner points. -/
theorem existsUnique_isFundamental [T2Space M] (T : TriangulationB M)
    (o : Manifold.Orientation I M) (hd : finrank ℝ E = d) :
    ∃! oT : T.Orientation d, oT.IsFundamental o := by
  have h : ∃ oT : T.Orientation d, oT.IsFundamental o := by
    cases d with
    | zero => exact exists_isFundamental_zero T o hd
    | succ d => exact exists_isFundamental_succ T o hd
  exact h.imp fun oT h => ⟨h, fun oT' h' => h'.eq h⟩

end TriangulationB
