/-
The topological effect of surgery on an irreducible three-manifold.
-/
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Loop
import Canon.Lemmas.Riemannian.Elliptisation.Proofs.PieceSurgery
import Canon.Lemmas.Schoenflies.BallSeparates
import Canon.Manifold3.Irreducible

/-!
# An irreducible manifold cut by spheres into punctured models

In an irreducible three-manifold every bicollared sphere separates and one of its two sides is an
open ball.  So a manifold before surgery, covered by punctured models as in
`NecksCaps.isSphericalSpaceForm_of_isPieceFamily`, is homeomorphic to one of the models: at a
piece with one end, either the piece is a ball, and fills in an end of its neighbour, or the rest
of the manifold is a ball, and the manifold is that model.  So, along a flow with surgery,
some component stays diffeomorphic to an irreducible initial manifold unless that manifold is
diffeomorphic to a discarded component.

* `NecksCaps.isBallWith_or_of_boundsBall`: a sphere which bounds a ball bounds one on one of its
  sides.
* `NecksCaps.exists_homeomorph_model_of_isIrreducible`: the manifold is one of the models.
* `NecksCaps.exists_diffeomorph_model_of_isIrreducible`: the same in the smooth category.
* `Manifold3.IsIrreducible.not_isPreconnected_compl_bicollar`: bicollared spheres separate in it.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- In an irreducible three-manifold a bicollared sphere separates. -/
theorem Manifold3.IsIrreducible.not_isPreconnected_compl_bicollar (hM : Manifold3.IsIrreducible M)
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c) :
    ¬IsPreconnected (range fun v => c (v, 0))ᶜ := by
  obtain ⟨f, hf, ho, hS⟩ := hM c hc
  exact Schoenflies.not_isPreconnected_compl_of_ball
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) c hc f hf ho hS

omit [T2Space M] in
/-- A homeomorphism carries irreducibility along. -/
theorem Manifold3.IsIrreducible.transfer_homeomorph {N : Type*} [TopologicalSpace N]
    (hM : Manifold3.IsIrreducible M) (h : M ≃ₜ N) : Manifold3.IsIrreducible N := fun c hc => by
  obtain ⟨f, hf, ho, hS⟩ := hM (h.symm ∘ c) (h.symm.isOpenEmbedding.comp hc)
  refine ⟨h ∘ f, h.isEmbedding.comp hf, ?_, ?_⟩
  · rw [Set.image_comp]
    exact h.isOpenMap _ ho
  · rw [Set.image_comp, hS]
    ext y
    simp

namespace NecksCaps

/-- A sphere which bounds a ball and has two connected sides bounds a ball on one of them. -/
theorem isBallWith_or_of_boundsBall {A P N : Set M} (hA : Manifold3.BoundsBall A) (hP : IsOpen P)
    (hN : IsOpen N) (hd : Disjoint P N) (hPN : P ∪ N = Aᶜ) (hPc : IsPreconnected P)
    (hNc : IsPreconnected N) :
    IsBallWith (EuclideanSpace ℝ (Fin 3)) (P ∪ A) A ∨
      IsBallWith (EuclideanSpace ℝ (Fin 3)) (N ∪ A) A := by
  obtain ⟨f, hf, ho, hA⟩ := hA
  have hmem : ∀ x, f x ∈ A ↔ ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := fun x => by
    rw [← hA]; exact hf.injective.mem_set_image
  generalize hV : f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} = V at ho
  have hVA : V ⊆ Aᶜ := by
    rw [← hV]
    rintro _ ⟨x, hx, rfl⟩ hxA
    exact (ne_of_lt hx) ((hmem x).1 hxA)
  have hVc : IsPreconnected V := by
    rw [← hV]
    refine IsPreconnected.image ?_ f hf.continuous.continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    have himg : Subtype.val '' {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} = ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      subset_antisymm (fun v ⟨x, hx, hxv⟩ => hxv ▸ mem_ball_zero_iff.2 hx)
        fun v hv => ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩
    rw [himg]
    exact (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected
  have hVne : V.Nonempty := by
    rw [← hV]
    exact ⟨f ⟨0, mem_closedBall_self zero_le_one⟩, _, by simp, rfl⟩
  have hrange : range f = V ∪ A := by
    refine subset_antisymm ?_ (union_subset (hV ▸ image_subset_range _ _)
      (hA ▸ image_subset_range _ _))
    rintro _ ⟨x, rfl⟩
    exact (mem_closedBall_zero_iff.1 x.2).lt_or_eq.imp (fun h => hV ▸ mem_image_of_mem f h)
      (hmem x).2
  -- a side which contains the open ball is the open ball
  have side : ∀ S : Set M, IsPreconnected S → V ⊆ S → S ⊆ Aᶜ →
      IsBallWith (EuclideanSpace ℝ (Fin 3)) (S ∪ A) A := by
    intro S hSc hVS hSA
    have hSV : S ⊆ V := by
      refine hSc.subset_left_of_subset_union ho
        (isCompact_range hf.continuous).isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (hrange.symm ▸ subset_union_left)) (fun x hx => ?_)
        (hVne.mono fun x hx => ⟨hVS hx, hx⟩)
      exact (em (x ∈ range f)).imp (fun hxf => (hrange.subset hxf).resolve_right (hSA hx)) id
    refine ⟨f, hf, hrange.trans (by rw [subset_antisymm hSV hVS]), subset_antisymm ?_ ?_⟩
    · rintro _ ⟨θ, rfl⟩
      exact (hmem _).2 (mem_sphere_zero_iff_norm.1 θ.2)
    · rw [← hA]
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩
  exact (hVc.subset_or_subset hP hN hd (hVA.trans hPN.symm.subset)).imp
    (fun h => side P hPc h (subset_union_left.trans hPN.subset))
    (fun h => side N hNc h (subset_union_right.trans hPN.subset))

variable [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : Type*} {Q : ι → Type*} [∀ k, TopologicalSpace (Q k)] [∀ k, T2Space (Q k)]
  [∀ k, PathConnectedSpace (Q k)] [∀ k, CompactSpace (Q k)]
  {t : Finset ι} {body : ι → Set M} {ends : ι → Set (Set M)}

/-- **An irreducible manifold cut by spheres into punctured models is one of the models.** -/
theorem exists_homeomorph_model_of_isIrreducible
    (h : IsPieceFamily (fun k => IsPuncturedAt (Q k) (EuclideanSpace ℝ (Fin 3))) t body ends)
    (hM : Manifold3.IsIrreducible M) : ∃ k ∈ t, Nonempty (M ≃ₜ Q k) := by
  classical
  have hsep : ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c →
      ¬IsPreconnected (range fun v => c (v, 0))ᶜ :=
    fun c hc => hM.not_isPreconnected_compl_bicollar hc
  induction hn : t.card using Nat.strong_induction_on generalizing t body ends with
  | _ n ih =>
    subst hn
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    have hclosed : ∀ j ∈ t, IsClosed (body j) := fun j hj => (h.kind j hj).isCompact.isClosed
    obtain ⟨m⟩ := ‹ConnectedSpace M›.toNonempty
    obtain ⟨k, hk, hmk⟩ := h.cover m
    by_cases hE : ends k = ∅
    · have hu : body k ∪ body k = univ := h.union_eq_univ hclosed ⟨m, hmk⟩ hk hk
        fun j _ _ _ => by simp [hE]
      obtain ⟨e⟩ := (hE ▸ h.kind k hk).nonempty_homeomorph ((union_self _).symm.trans hu)
      exact ⟨k, hk, ⟨e.symm⟩⟩
    obtain ⟨A, hA⟩ := nonempty_iff_ne_empty.2 hE
    obtain ⟨l, ⟨hl, hlk, hAl⟩, -⟩ := h.mate k hk A hA
    obtain ⟨-, P₀, N₀, -, -, hP₀, hN₀, hd₀, hPN₀, -, -, -, -, -, hlN₀⟩ :=
      exists_sides_of_end h hsep hk hl hlk hA hAl
    obtain ⟨j, hj, B, hjB, -⟩ := exists_leaf h hsep hl hAl hP₀ hN₀ hd₀ hPN₀ hlN₀
    have hB : B ∈ ends j := hjB ▸ mem_singleton B
    obtain ⟨j', ⟨hj', hj'j, hBj'⟩, -⟩ := h.mate j hj B hB
    obtain ⟨c, P, N, hc, hcB, hP, hN, hd, hPN, hPc, hNc, -, -, hjP, hj'N⟩ :=
      exists_sides_of_end h hsep hj hj' hj'j hB hBj'
    -- the piece with one end is the side where it lies
    have hother : ∀ r ∈ t, r ≠ j → body j ∩ body r ⊆ B := fun r hr hrj x hx => by
      obtain ⟨Z, ⟨hZ, -⟩, hxZ⟩ := (h.inter j hj r hr hrj.symm).subset hx
      rw [hjB, mem_singleton_iff] at hZ
      exact hZ ▸ hxZ
    set R := ⋃ r ∈ t.erase j, body r
    have hRc : IsClosed R :=
      isClosed_biUnion_finset fun r hr => hclosed r (Finset.mem_of_mem_erase hr)
    have hjR : body j ∩ R ⊆ B := fun x hx => by
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 hx.2
      exact hother r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr) ⟨hx.1, hxr⟩
    obtain ⟨x₀, hx₀, hx₀B⟩ : ∃ x ∈ body j, x ∉ B := by
      obtain ⟨v₀⟩ := ‹Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)›
      obtain ⟨C, D, hC, hCK, -⟩ := (h.kind j hj).exists_collar hB
      obtain ⟨x, hx⟩ : D.Nonempty := by
        obtain ⟨b, -, -, -, rfl⟩ := hC
        exact ⟨_, v₀, rfl⟩
      exact ⟨x, hCK (hC.right_subset hx), disjoint_right.1 hC.disjoint_ends hx⟩
    have hPj : P ∪ B = body j := by
      refine subset_antisymm (union_subset (fun x hx => ?_) ((h.kind j hj).end_subset hB))
        fun x hx => (em (x ∈ B)).elim Or.inr fun hxB => Or.inl (hjP ⟨hx, hxB⟩)
      by_contra hxj
      have hcov : P ⊆ body j ∪ R := fun y _ => by
        obtain ⟨r, hr, hyr⟩ := h.cover y
        by_cases hrj : r = j
        · exact Or.inl (hrj ▸ hyr)
        · exact Or.inr (mem_iUnion₂.2 ⟨r, Finset.mem_erase.2 ⟨hrj, hr⟩, hyr⟩)
      obtain ⟨y, hy, hyjR⟩ := isPreconnected_closed_iff.1 hPc _ _ (hclosed j hj) hRc hcov
        ⟨x₀, hjP ⟨hx₀, hx₀B⟩, hx₀⟩ ⟨x, hx, (hcov hx).resolve_left hxj⟩
      exact hPN.subset (Or.inl hy) (hjR hyjR)
    have hjB' : IsPuncturedWith (Q j) (EuclideanSpace ℝ (Fin 3)) (body j) B :=
      (hjB ▸ h.kind j hj).isPuncturedWith
    rcases isBallWith_or_of_boundsBall (hcB ▸ hM c hc) hP hN hd hPN hPc hNc with hball | hball
    · -- the piece is a ball and fills in an end of its neighbour
      rw [hPj] at hball
      have hone : ends j' ∩ ends j = {B} := by
        rw [hjB]; exact inter_eq_right.2 (singleton_subset_iff.2 hBj')
      have hnew := (h.kind j' hj').union_ball hBj' hball
        (by rw [h.inter j' hj' j hj hj'j, hone, sUnion_singleton])
      have hends : (ends j' ∪ ends j) \ {B} = ends j' \ {B} := by
        rw [hjB, union_sdiff_right]
      obtain ⟨r, hr, hre⟩ := ih _ (Finset.card_erase_lt_of_mem hj)
        (h.merge hj' hj hj'j hBj' hB hone (by rw [hends]; exact hnew)) rfl
      exact ⟨r, Finset.mem_of_mem_erase hr, hre⟩
    · -- the rest of the manifold is a ball
      have hu : body j ∪ (N ∪ B) = univ := by
        refine eq_univ_of_forall fun x => (em (x ∈ B)).elim (fun hx => Or.inr (Or.inr hx)) fun hx =>
          (hPN.symm.subset hx).imp (fun hx => hPj ▸ Or.inl hx) Or.inl
      have hi : body j ∩ (N ∪ B) = B := by
        rw [← hPj, ← inter_union_distrib_right, hd.inter_eq, empty_union]
      obtain ⟨e⟩ := hjB'.nonempty_homeomorph_of_ball hball hu hi
      exact ⟨j, hj, ⟨e.symm⟩⟩

/-- An irreducible smooth manifold cut by spheres into punctured smooth models is diffeomorphic to
one of them. -/
theorem exists_diffeomorph_model_of_isIrreducible [IsManifold (𝓡 3) ∞ M]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Q k)] [∀ k, IsManifold (𝓡 3) ∞ (Q k)]
    (h : IsPieceFamily (fun k => IsPuncturedAt (Q k) (EuclideanSpace ℝ (Fin 3))) t body ends)
    (hM : Manifold3.IsIrreducible M) : ∃ k ∈ t, Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q k) := by
  have : CompactSpace M := isCompact_univ_iff.1 <| by
    rw [show (univ : Set M) = ⋃ k ∈ t, body k from
      (eq_univ_of_forall fun x => mem_iUnion₂.2 ((h.cover x).imp fun _ hk => ⟨hk.1, hk.2⟩)).symm]
    exact t.finite_toSet.isCompact_biUnion fun k hk => (h.kind k hk).isCompact
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : ∀ k, SecondCountableTopology (Q k) := fun k =>
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) (Q k)
  obtain ⟨k, hk, ⟨e⟩⟩ := exists_homeomorph_model_of_isIrreducible h hM
  exact ⟨k, hk, Manifold3.munkresWhitehead_nonempty_diffeomorph_proved e⟩

end NecksCaps

end
