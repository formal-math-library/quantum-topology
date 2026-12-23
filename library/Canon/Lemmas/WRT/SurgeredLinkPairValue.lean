/-
Every framed link in a surgered 3-manifold has a value of the invariant of pairs.
-/
import Canon.Lemmas.Knot.CurveGeneralPosition
import Canon.Lemmas.Knot.SolidTorusWinding
import Canon.Lemmas.Knot.TubeAppend
import Canon.Lemmas.Knot.TubeSnoc
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.WRT.PairTransport
import Canon.Lemmas.WRT.SphereLinkPairValue

/-!
# Values of the pairs of a surgered manifold and a framed link

Let `M` be the result of an oriented Dehn surgery on a framed link in the 3-sphere.  The cores of
the new solid tori form a link in `M` with the same complement.  A framed link in `M` is moved
off them by a diffeomorphism and made thin; then it is the family of strips of tubes in the
complement, and these lie in the sphere beside thin tubes of the surgery link.  A diagram of both
links together presents the pair, so the pair has a value.

## Main results

* `Manifold3.IsSurgeryMap.isSurgeryOnTori`: a surgery map is one in the sense of the presentations
  of pairs.
* `WRT.exists_isPairValue_of_isOrientedDehnSurgery`: every framed link in the result of an
  oriented surgery has a value of the pair.
-/

open scoped Manifold ContDiff
open Set Metric Skein

noncomputable section

variable {k : ℕ} {F : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
  {T : Knot.Tube F} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- A surgery map with coefficients `0 / 1` is the map of a surgery along the solid tori. -/
theorem Manifold3.IsSurgeryMap.isSurgeryOnTori {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T (fun _ => 0) (fun _ => 1) oM g) :
    WRT.IsSurgeryOnTori (fun i => T i) M oM g := by
  obtain ⟨hM, -, h, r, s, he, hes, ⟨oU, hoU, hoe⟩, hhs, hho, hcov, hdet, hglue, -, -⟩ := hg
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨K, T', hT'⟩ := SurgeryData.exists_tube he.isEmbedding hhs hbh hdet hglue
  obtain ⟨E, hE⟩ := Kirby.Trace.exists_homeomorph_boundary_tube T
    (SurgeryData.isDehnSurgeryVia T' hT' he.isEmbedding hhs hbh hcov hdet hglue)
  have hcompl : ∀ x, x ∉ T.closedTube → x ∈ F.complement := fun x hx =>
    SurgeryData.exterior_subset_complement T fun h' =>
      hx (by rw [Knot.Tube.closedTube_eq]; exact Or.inl h')
  refine ⟨E, fun x hx => hE ⟨x, hx⟩, fun x hx => ?_, fun x hx => ?_⟩
  · exact (Manifold.contMDiffAt_of_eq_on_opens hes (fun _ => rfl)
      ⟨x, hcompl x hx⟩).contMDiffWithinAt
  · exact Manifold.Orientation.preservesAt_of_eq_on_opens hoU hoe (hes.of_le (by simp))
      (fun _ => rfl) ⟨x, hcompl x hx⟩

namespace WRT

/-- **Every framed link in the result of an oriented surgery on the 3-sphere has a value of the
invariant of pairs.** -/
theorem exists_isPairValue_of_isOrientedDehnSurgery (p : ℕ) (A : ℂˣ)
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0)
      (fun _ => 1) oM) (Λ : FramedLink (𝓡 3) M) : ∃ z, IsPairValue p A M oM Λ z := by
  have : T2Space M := hs.1
  obtain ⟨g, hg⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ T _ _ oM).1 hs
  -- the link of the new cores and the inverse of the surgery map on its complement
  obtain ⟨K, TK, e, hec, hes, hei, hed, heF⟩ : ∃ (K : Knot.Link (𝓡 3) M k) (_ : Knot.Tube K)
      (e : K.complement → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Continuous e ∧
      ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧ Function.Injective e ∧
      (∀ y, Function.Injective (mfderiv (𝓡 3) (𝓡 3) e y)) ∧
      ∀ y, e y ∈ F.complement ∧ g (e y) = y := by
    obtain ⟨-, -, h, r, s, he, hes, hor, hhs, hho, hcov, hdet, hglue, -, -⟩ := hg
    obtain ⟨K, TK, e, hTK, heo, hes', ⟨oU, -, hoe⟩, -, hge, -⟩ :=
      Manifold3.SurgeryData.exists_dual he hes hor hhs
        (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet
        hglue
    have hr := Manifold3.SurgeryData.range_eq_complement he.isInducing
      (fun i => (hhs i).continuous) hcov hglue (K := K) fun i t => by rw [← TK.core, hTK]
    refine ⟨K, TK, e, heo.continuous, hes', heo.injective, fun y =>
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hoe y)).1, fun y => ?_⟩
    obtain ⟨x, hx⟩ := hr.ge y.2
    rw [hge y x hx.symm]
    exact ⟨x.2, hx⟩
  -- the cores of the bands are moved off the new cores
  obtain ⟨n, b, hb, hΛ⟩ := Λ.exists_bands
  have hcore : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => b i (s, 0) := fun i =>
    (hb.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hper : ∀ i, Function.Periodic (fun s : ℝ => b i (s, 0)) 1 := fun i s => hb.2.1 i s 0
  obtain ⟨Ψ, hΨ, hoff⟩ := TK.exists_diffeomorph_forall_mem_complement hcore
    (isClosed_iUnion_of_finite fun i =>
      ((hper i).compact_of_continuous one_ne_zero (hcore i).continuous).isClosed) oM
  have hb' : IsBandFamily (𝓡 3) fun i q => Ψ (b i q) :=
    hb.comp_of_preserves Ψ.contMDiff Ψ.injective hΨ
  -- thin tubes of the surgery link miss them in the sphere
  have hclosed : IsClosed (⋃ i, range fun s : ℝ => e ⟨Ψ (b i (s, 0)), hoff i s⟩) := by
    refine isClosed_iUnion_of_finite fun i => (Function.Periodic.compact_of_continuous
      (f := fun s : ℝ => e ⟨Ψ (b i (s, 0)), hoff i s⟩) (c := 1) (fun s => ?_) one_ne_zero
      (hec.comp ((Ψ.continuous.comp (hcore i).continuous).subtype_mk _))).isClosed
    exact congrArg e (Subtype.ext (congrArg Ψ (hper i s)))
  choose ρ hρ hρC using fun i => T.exists_pos_forall_mem_of_isOpen i hclosed.isOpen_compl
    fun t ht => by
      obtain ⟨j, s, hjs⟩ := mem_iUnion.1 ht
      exact (F.mem_complement _).1 (hjs ▸ (heF ⟨Ψ (b j (s, 0)), hoff j s⟩).1) i t rfl
  have hV : IsOpen (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) (ρ i)))ᶜ :=
    (isClosed_iUnion_of_finite fun i =>
      (T.isCompact_image_closedBall i (ρ i)).isClosed).isOpen_compl
  -- the thin bands are strips of tubes, which lie in the sphere beside the tubes of the link
  obtain ⟨L₁, S, δ, hδ, hSV, hS⟩ := exists_tube_bandSet_thin oM hb'
    (K.complement.isOpen.isOpenMap_subtype_val _ (hV.preimage hec)) fun j s =>
      ⟨⟨Ψ (b j (s, 0)), hoff j s⟩, fun h => by
        obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, h⟩ := mem_iUnion.1 h
        exact hρC i t w (mem_closedBall_zero_iff.1 hw) (mem_iUnion.2 ⟨j, s, h.symm⟩), rfl⟩
  have hSK : ∀ j q, S j q ∈ K.complement := fun j q => by
    obtain ⟨y, -, hy⟩ := hSV j q
    exact hy ▸ y.2
  let U := (S.restrict K.complement (fun j t => by rw [← S.core]; exact hSK j _) hSK).map e hes
    hei hed
  have hU : ∀ j q, U j q = e ⟨S j q, hSK j q⟩ := fun _ _ => rfl
  obtain ⟨T₁, -, hT₁⟩ := T.exists_univBall hs.2.1 hρ
  obtain ⟨L, T₂, hT₂, hU₂⟩ := T₁.exists_append U fun i j x y h => by
    obtain ⟨z, hz, hzy⟩ := hSV j y
    refine hz (mem_iUnion.2 ⟨i, (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) (ρ i) x.2),
      ⟨mem_univ _, ball_subset_closedBall ?_⟩, ?_⟩)
    · rw [← OpenPartialHomeomorph.univBall_target _ (hρ i)]
      exact (OpenPartialHomeomorph.univBall (0 : ℂ) (ρ i)).map_source (by simp)
    · rw [← hT₁, h, hU]
      exact congrArg e (Subtype.ext hzy.symm)
  -- a diagram of both links
  let G : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + n) :=
    ⟨L, fun i => (T₂.corePair i).sphereLinkingNumber 0 1⟩
  obtain ⟨D, o, f, K₁, P, comp, par, ε, h1, h2, h3, h4, h5⟩ := exists_isFramedDiagramOfSphere G
  obtain ⟨Λ₁, Λ₂, hΛ₁, hΛ₂, hiso⟩ := exists_bandIsotopic_thin hb' hδ
  obtain ⟨ψ, hψ, hψ0, -, hψ1⟩ :=
    (hiso.ambientIsotopic finrank_euclideanSpace_fin).exists_diffeomorph_family
  have hD : IsPairDiagram D o f (fun a => decide ((ε a : ℕ) < k)) M oM Λ₂ := by
    refine ⟨k, n, G, T₂, ε, g, fun i => rfl,
      ⟨ε.bijective, K₁, P, comp, par, h1, h2, h3, h4, h5⟩, fun a => ?_, ?_, ?_⟩
    · rw [decide_eq_true_iff]
      exact ⟨fun h => ⟨⟨_, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
    · simp only [hT₂]
      exact (hg.of_univBall hρ hT₁).isSurgeryOnTori
    · rw [hΛ₂, ← hS]
      ext x
      constructor
      · rintro ⟨j, s, t, ht, rfl⟩
        exact ⟨U j (s, (t : ℂ)), ⟨j, s, t, ht, congrFun (hU₂ j) _⟩, (heF _).2⟩
      · rintro ⟨_, ⟨j, s, t, ht, rfl⟩, rfl⟩
        exact ⟨j, s, t, ht, ((congrArg g (congrFun (hU₂ j) _)).trans (heF _).2).symm⟩
  -- the bands are carried back
  refine ⟨_, D, o, f, _, (hD.of_homeomorph (Λ' := Λ₁) (ψ 1).toHomeomorph (ψ 1).contMDiff
    (oM.preserves_of_diffeomorph_family ψ hψ hψ0 1) hψ1.symm).of_homeomorph
    Ψ.symm.toHomeomorph Ψ.symm.contMDiff hΨ.diffeomorph_symm ?_, rfl⟩
  rw [hΛ₁]
  refine hΛ.trans (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨_, ⟨i, s, t, ht, rfl⟩, Ψ.symm_apply_apply _⟩
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, s, t, ht, (Ψ.symm_apply_apply _).symm⟩

end WRT

end
