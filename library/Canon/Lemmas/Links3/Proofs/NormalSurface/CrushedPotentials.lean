import Canon.NormalSurfaces.Crushing.Proofs.Step

/-!
# Coverings of a crushed triangulation

Crushing a triangulation of a closed 3-manifold along a normal sphere amounts to surgeries along
spheres, after which some components are left out. So if the manifold has no connected coverings
with a group of order two or three, then neither has the result.

## Main results

* `hasPotentials_crush`
-/

open Set Metric Topology Canon NormalSurface TetrahedralGluing NormalSurfaces

namespace Published3.Links.CrushedPotentials

/-- **Crushing creates no coverings** with a group of order two or three. -/
theorem hasPotentials_crush {n : ℕ} {g : TetrahedralGluing (Fin n)} {x : Fin n × Fin 10 → ℕ}
    (h : IsCrushingSphere g x) (hM : TopManifold.IsClosedManifold 3 g.space)
    {μ : Fin n → ZMod 2} (hμ : IsSigning g μ) (hchk : HasExactSmallCocycles g) :
    HasPotentials (Multiplicative (ZMod 2)) (crush g (squareTypes x)).space ∧
      HasPotentials (Multiplicative (ZMod 3)) (crush g (squareTypes x)).space := by
  rcases isEmpty_or_nonempty (Survivor (squareTypes x)) with hS | ⟨⟨s₀⟩⟩
  · have : IsEmpty (crush g (squareTypes x)).space := ⟨Quot.ind fun p => hS.false p.1⟩
    exact ⟨fun _ _ => ⟨fun _ => 1, isEmptyElim⟩, fun _ _ => ⟨fun _ => 1, isEmptyElim⟩⟩
  have : Nonempty g.space := ⟨Quot.mk _ ⟨s₀, stdSimplex.vertex 0⟩⟩
  have : Nonempty (crush g (squareTypes x)).space := ⟨Quot.mk _ ⟨s₀, stdSimplex.vertex 0⟩⟩
  have := g.t2Space_space
  have := (crush g (squareTypes x)).t2Space_space
  set q := squareTypes x
  have hx := h.isFlatCoordinates
  have hc : IsSquareChoice (withLinks x) q := isSquareChoice_squareTypes x
  obtain ⟨η, hη, hη'⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 / 2 := ⟨1 / 4, by norm_num, by norm_num⟩
  obtain ⟨ε, hε, hm⟩ := exists_isMargin (withLinks x) hη hη'
  have hlo := bandMargin_isMargin hm hε (show (-1 : ℝ) ∈ Icc (-2) 2 by norm_num)
  have hhi := bandMargin_isMargin hm hε (show (1 : ℝ) ∈ Icc (-2) 2 by norm_num)
  set C₀ := outerSet g x η \ openBands hμ x q η ε with hC₀
  set C := centralRegion (withLinks x) η (bandMargin ε 1) g q
  set P := (crushFibres hx hc hlo).bundle
  have hCP : C₀ = C ∪ P := hx.outerSet_diff_openBands hc hm hε
  have hdCP : Disjoint C P :=
    hx.disjoint_central_bundle hc hlo
      (not_le.1 ((bandMargin_le_iff hε).not.2 (by norm_num)))
  -- the result of the surgeries
  obtain ⟨_, _, V, _, _, _, _, -, h2, h3, F, j, hreg, hjc, hji, hcore, hhor, hstrip, -⟩ :=
    h.exists_stepFilling hM hμ hchk hε hm hC₀
  have H : IsCentralData g q (withLinks x) η (bandMargin ε 1) := ⟨hx.addLinks, hhi, hc⟩
  set R := survivorRegion g q (withLinks x) η (bandMargin ε 1)
  obtain ⟨N, Z, -, hRZ, hRc, hZc, hU, -⟩ := H.exists_chains hμ
  -- the part of the tetrahedra that remain, and the rest
  let K : Bool → Set g.space := fun b => cond b R (P ∪ ⋃ i, Z i)
  have hKc : ∀ b, IsCompact (K b) := by
    rintro (_ | _)
    exacts [(crushFibres hx hc hlo).isCompact_bundle.union (isCompact_iUnion hZc), hRc]
  have hRC : R ⊆ C := subset_union_left.trans hU.subset
  have hRP : Disjoint R (P ∪ ⋃ i, Z i) :=
    (hdCP.mono_left hRC).union_right (disjoint_iUnion_right.2 fun i => (hRZ i).symm)
  have hKd : Pairwise fun b b' => Disjoint (K b) (K b') := by
    rintro (_ | _) (_ | _) hb
    exacts [absurd rfl hb, hRP.symm, hRP, absurd rfl hb]
  have hKU : ⋃ b, K b = C₀ := by
    rw [hCP, show C = R ∪ ⋃ i, Z i from hU.symm, union_assoc, union_comm (⋃ i, Z i),
      union_eq_iUnion]
  have hK := F.coreSplit_image hKc hKd hKU hjc hji hcore
  have hRC₀ : R ⊆ C₀ := hKU ▸ subset_iUnion K true
  have : CompactSpace (hK.partSet true) :=
    isCompact_iff_compactSpace.1 (hK.isClopen_partSet _).isClosed.isCompact
  -- the part is homeomorphic to the space of the crushed triangulation
  obtain ⟨f, hf, hfb, hfh, hfs⟩ := H.exists_coreMap
  rw [← horizontal_crushedFilling (hμ := isSigning_crush (q := q) hμ),
    ← hx.centralRegion_inter_outerBoundary hc hm.eta_pos hm.eta_lt, ← inter_assoc,
    show R ∩ C = R from inter_eq_left.2 hRC] at hfh
  rw [← iUnion_strip_crushedFilling (hμ := isSigning_crush (q := q) hμ),
    ← hx.centralRegion_inter_bundle hc hhi, ← inter_assoc,
    show R ∩ C = R from inter_eq_left.2 hRC] at hfs
  obtain ⟨f', hf', hfb', hfs', hfh'⟩ := hK.exists_map_part hjc hji (hKU ▸ isCompact_iUnion hKc)
    (m := true) hRC₀ rfl hhor
    (hx.iUnion_strip_inter_image hc hm hε F hji hstrip hRC) inter_subset_left hf hfb
  obtain ⟨e⟩ := (hK.piece true).nonempty_homeomorph_of_cores
    (crushedFilling (isSigning_crush hμ)) (fun k => hK.isBallPair_piece_region true k (hreg k.1))
    (isConeOn_crushedFilling (hμ := isSigning_crush hμ)) hf' hfb' (hfs'.trans hfs) (hfh'.trans hfh)
  exact ⟨(hK.hasPotentials_partSet true h2).of_homeomorph e.symm,
    (hK.hasPotentials_partSet true h3).of_homeomorph e.symm⟩

end Published3.Links.CrushedPotentials
