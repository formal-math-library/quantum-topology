import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Regluing.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Regluing.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistWords.Marking

/-!
# The marking carried by a gluing along the boundary tube

Two handlebodies reglued in the result of surgery on the boundary of a thick surface follow the
gluing map off the tube. The base point of an adapted marking lies there, so the marking goes
over, with the right words twisted. So surgery with coefficient `±1` on the boundary of a thick
surface twists the right words of a marking adapted to it.

## Main results

* `Canon.CassonHeegaard.exists_marking_of_gluing`
* `Canon.CassonHeegaard.exists_marking_of_isReciprocalSurgery`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff Real

namespace Canon.CassonHeegaard

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {K : Set M} {e : (Circle × Circle) × ℝ → M}

/-- The point opposite the puncture is off the tube about the boundary. -/
theorem IsThickSurface.torusCorner_notMem_tube (he : IsThickSurface o K e) :
    e (torusCorner, 0) ∉ range (boundaryTube e) := by
  rintro ⟨⟨z, w⟩, hw⟩
  have hs : ‖BorromeanTubes.squeeze (1 / 2) w‖ < 1 / 2 :=
    BorromeanTubes.norm_squeeze_lt (by norm_num) w
  have hx := abs_re_lt_one hs
  have hz : |(z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z)
  exact exp_pi_ne_exp_mul (by linarith) (by linarith [Real.pi_gt_three]) hz
    (congrArg (fun p => p.1.1) (he.injOn (tubePoint_mem hx) torusCorner.2 hw)).symm

variable [T2Space M] {g : ℕ} {U V : Set M} {U' V' : Set N} {S : Circle × ℂ → N} {ψ : M → N}

/-- **The marking of a regluing**: maps of the two handlebodies that follow the gluing off the
tube and differ by the twist on the surface carry a marking, its right words twisted. -/
theorem exists_marking_of_gluing {m : HeegaardMarking o g U V} {φ : ℝ → ℝ} {k : ℤ}
    (hk : k = 1 ∨ k = -1) (he : IsThickSurface o K e) (hs : SplitsAlong U V e)
    (hA : IsAdapted m e) (hO : IsOuterMarking m e) (hg : 0 < g)
    (h : IsReciprocalGluing o o' K k (boundaryTube e) S ψ)
    (hsplit : IsHeegaardSplitting g U' V') (jU : ↥U ≃ₜ ↥U') (jV : ↥V ≃ₜ ↥V')
    (hinterU : ∀ x, (jU x : N) ∈ V' ↔ (x : M) ∈ V) (hinterV : ∀ x, (jV x : N) ∈ U' ↔ (x : M) ∈ U)
    (htw : IsTwistPair e φ k (fun x : ↥(U ∩ V) => (jU ⟨x, x.2.1⟩ : N))
      fun x => (jV ⟨x, x.2.2⟩ : N))
    (hjU : ∀ x : ↥U, (x : M) ∉ boundaryTube e '' (univ ×ˢ Metric.closedBall 0 1) →
      (jU x : N) = ψ x)
    (hjV : ∀ x : ↥V, (x : M) ∉ boundaryTube e '' (univ ×ˢ Metric.closedBall 0 1) →
      (jV x : N) = ψ x)
    (hψU : ∀ x ∉ K, ψ x ∈ U' ↔ x ∈ U) (hψV : ∀ x ∉ K, ψ x ∈ V' ↔ x ∈ V) :
    ∃ m' : HeegaardMarking o' g U' V',
      m'.leftWord = m.leftWord ∧ m'.rightWord = twistRight k m.rightWord := by
  obtain ⟨hτ, -⟩ := id h.tube
  have : Nonempty M := ⟨m.base⟩
  set T := boundaryTube e '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1)
  have hT : IsClosed T := ((isCompact_univ.prod (isCompact_closedBall _ _)).image
    hτ.isOpenEmbedding.continuous).isClosed
  have hKT : K ⊆ T := by
    rw [← hτ.range_core]
    rintro _ ⟨z, rfl⟩
    exact ⟨(z, 0), ⟨mem_univ _, Metric.mem_closedBall_self zero_le_one⟩, rfl⟩
  have hsub : Tᶜ ⊆ Kᶜ := compl_subset_compl.2 hKT
  have hopen : IsOpenMap (Tᶜ.domRestrict ψ) := isOpenMap_iff_nhds_le.2 fun x => by
    obtain ⟨Φ, hxΦ, heq⟩ := h.isLocalDiffeomorphAt (hsub x.2)
    have hn : Filter.map ψ (𝓝 (x : M)) = 𝓝 (ψ x) := by
      rw [Filter.map_congr (heq.eventuallyEq_of_mem (Φ.open_source.mem_nhds hxΦ)), heq hxΦ]
      exact Φ.toOpenPartialHomeomorph.map_nhds_eq hxΦ
    rw [show Tᶜ.domRestrict ψ = ψ ∘ Subtype.val from rfl, ← Filter.map_map,
      map_nhds_subtype_coe_eq_nhds x.2 (hT.isOpen_compl.mem_nhds x.2), hn]
    exact le_rfl
  let j : OpenPartialHomeomorph M N := OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((h.injOn.mono hsub).toPartialEquiv ψ Tᶜ) (h.contMDiffOn.continuousOn.mono hsub) hopen
    hT.isOpen_compl
  obtain ⟨p, q, -, -, hp, -⟩ := hA ⟨0, hg⟩ rfl
  have hb : (m.base : M) = e (torusCorner, 0) := by simpa [torusCorner] using hp 0
  have hbT : (m.base : M) ∈ Tᶜ :=
    hb ▸ fun hmem => he.torusCorner_notMem_tube (image_subset_range _ _ hmem)
  exact exists_marking_twistRight hk he hs hA hO hg hsplit jU jV hinterU hinterV htw j hbT
    (isTopologicallyOrientationPreservingAt_of_preservesOrientation hT.isOpen_compl hbT
      (h.contMDiffOn.continuousOn.mono hsub) (h.injOn.mono hsub)
      ((h.isLocalDiffeomorphAt (hsub hbT)).mdifferentiableAt (by simp))
      (h.orientation _ (hsub hbT)))
    hjU hjV (fun x hx => hψU x (hsub hx)) fun x hx => hψV x (hsub hx)

omit [T2Space M] in
/-- **Surgery is regluing**: surgery with coefficient `ε` on the boundary of a thick surface along
which a marked splitting runs has a marked splitting of the same genus, with the same left words
and the right words twisted by `ε`. -/
theorem exists_marking_of_isReciprocalSurgery {M N : OrientedHomologySphere} {K : Set M.carrier}
    {e : (Circle × Circle) × ℝ → M.carrier} {g : ℕ} {U V : Set M.carrier} {ε : ℤˣ}
    {m : HeegaardMarking M.orientation g U V} (he : IsThickSurface M.orientation K e)
    (hs : SplitsAlong U V e) (hA : IsAdapted m e) (hO : IsOuterMarking m e) (hg : 0 < g)
    (h : IsReciprocalSurgery M.orientation N.orientation K ε) :
    ∃ (U' V' : Set N.carrier) (m' : HeegaardMarking N.orientation g U' V'),
      m'.leftWord = m.leftWord ∧ m'.rightWord = twistRight ε m.rightWord := by
  obtain ⟨S, ψ, hψ⟩ := he.exists_isReciprocalGluing h
  obtain ⟨U', V', jU, jV, φ, hsplit, h₁, h₂, htw, h₃, h₄, h₅, h₆⟩ :=
    exists_reglued he hs m.splitting hψ
  exact ⟨U', V', exists_marking_of_gluing (by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp)
    he hs hA hO hg hψ hsplit jU jV h₁ h₂ htw h₃ h₄ h₅ h₆⟩

end Canon.CassonHeegaard

end
