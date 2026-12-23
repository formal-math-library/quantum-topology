/-
The topological effect of surgery on a three-manifold with finite fundamental group.
-/
import Canon.Bridge.Proofs.KneserMilnor.Sides
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Collar
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Decomposition
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.TwoCaps
import Canon.Lemmas.Riemannian.Elliptisation.OrbitQuotient
import Canon.Lemmas.Riemannian.Elliptisation.Proofs.Surgery
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# A manifold cut by spheres into punctured models

Surgery cuts a closed three-manifold along spheres and fills the boundary of every part by balls,
so the manifold before surgery is covered by pieces, each a closed model less finitely many
coordinate balls (where one part lies on both sides of a sphere, a collar of that sphere is
counted as a piece of its own, with the three-sphere as model).  If the fundamental group is finite, every sphere separates, so the pieces form
a tree; one leaf of it has a simply connected model, which is the sphere if the models satisfy
elliptisation; that leaf is a ball and fills a puncture of its neighbour.  So the manifold is one
of the models.

* `NecksCaps.exists_sides_of_end`: the two sides of an end.
* `NecksCaps.exists_leaf`: beyond every end lies a piece with one end.
* `NecksCaps.exists_homeomorph_model`: the manifold is one of the models.
* `NecksCaps.isSphericalSpaceForm_of_isPieceFamily`: elliptisation passes back over a surgery.

Route: a non-separating collar gives an infinite group
(`Manifold3.not_isPreconnected_compl_of_finite`); a sphere with groups that are not trivial on
both sides does too (`NecksCaps.infinite_fundamentalGroup_of_sides`); the outside of a ball in the
sphere is a ball (`KneserMilnor.exists_ball_compl`); homeomorphic smooth three-manifolds are
diffeomorphic (`Manifold3.munkresWhitehead_nonempty_diffeomorph_proved`).
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace NecksCaps

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ι : Type*} {Q : ι → Type*}
  [∀ k, TopologicalSpace (Q k)] [∀ k, T2Space (Q k)] [∀ k, PathConnectedSpace (Q k)]
  {t : Finset ι} {body : ι → Set M} {ends : ι → Set (Set M)}

/-- If bicollared spheres separate, an end of a piece has two open connected sides, one with each
of the two pieces at it. -/
theorem exists_sides_of_end
    (h : IsPieceFamily (fun k => IsPuncturedAt (Q k) (EuclideanSpace ℝ (Fin 3))) t body ends)
    (hsep : ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c →
      ¬IsPreconnected (range fun v => c (v, 0))ᶜ) {k l : ι} (hk : k ∈ t) (hl : l ∈ t) (hlk : l ≠ k)
    {A : Set M} (hA : A ∈ ends k) (hAl : A ∈ ends l) :
    ∃ (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M) (P N : Set M), IsOpenEmbedding c ∧
      range (fun v => c (v, 0)) = A ∧ IsOpen P ∧ IsOpen N ∧ Disjoint P N ∧ P ∪ N = Aᶜ ∧
      IsPreconnected P ∧ IsPreconnected N ∧ (∀ v t, 0 < t → c (v, t) ∈ P) ∧
      (∀ v t, t < 0 → c (v, t) ∈ N) ∧ body k \ A ⊆ P ∧ body l \ A ⊆ N := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  obtain ⟨C, B, hC, hCK, hCd⟩ := (h.kind k hk).exists_collar hA
  obtain ⟨D, B', hD, hDL, -⟩ := (h.kind l hl).exists_collar hAl
  have hCD : C ∩ D = A := subset_antisymm (fun x ⟨hxC, hxD⟩ => by
    obtain ⟨Z, ⟨hZk, -⟩, hxZ⟩ := (h.inter k hk l hl hlk.symm).subset ⟨hCK hxC, hDL hxD⟩
    by_contra hxA
    exact disjoint_left.1 (hCd Z hZk fun e => hxA (e ▸ hxZ)) hxC hxZ)
    fun x hx => ⟨hC.left_subset hx, hD.left_subset hx⟩
  obtain ⟨c, hc, hcA, hp, hn⟩ := exists_bicollar hCD hC Subset.rfl hD Subset.rfl
  subst hcA
  obtain ⟨v₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  set A := range fun v => c (v, 0)
  obtain ⟨P, N, hP, hN, hd, hPN, hPc, hNc, hcP, hcN⟩ := KneserMilnor.exists_sides hc (hsep c hc)
  have side : ∀ (j : ι), j ∈ t → A ∈ ends j → ∀ S T : Set M, IsOpen S → IsOpen T → Disjoint S T →
      S ∪ T = Aᶜ → (∃ x ∈ body j \ A, x ∈ S) → body j \ A ⊆ S := fun j hj hAj S T hS hT hST hu hx =>
    ((h.kind j hj).isPreconnected_sdiff hrank hAj).subset_left_of_subset_union hS hT hST
      (fun x hx => hu.symm.subset hx.2) hx
  exact ⟨c, P, N, hc, rfl, hP, hN, hd, hPN, hPc, hNc, hcP, hcN,
    side k hk hA P N hP hN hd hPN ⟨_, ⟨hCK (hp v₀ 1 one_pos).1, (hp v₀ 1 one_pos).2⟩,
      hcP v₀ 1 one_pos⟩,
    side l hl hAl N P hN hP hd.symm ((union_comm N P).trans hPN)
      ⟨_, ⟨hDL (hn v₀ (-1) (by norm_num)).1, (hn v₀ (-1) (by norm_num)).2⟩,
        hcN v₀ (-1) (by norm_num)⟩⟩

/-- Beyond every end lies a piece with one end. -/
theorem exists_leaf
    (h : IsPieceFamily (fun k => IsPuncturedAt (Q k) (EuclideanSpace ℝ (Fin 3))) t body ends)
    (hsep : ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c →
      ¬IsPreconnected (range fun v => c (v, 0))ᶜ) {l : ι} (hl : l ∈ t) {A : Set M} (hA : A ∈ ends l)
    {P N : Set M} (hP : IsOpen P) (hN : IsOpen N) (hd : Disjoint P N) (hPN : P ∪ N = Aᶜ)
    (hlN : body l \ A ⊆ N) : ∃ j ∈ t, ∃ B, ends j = {B} ∧ body j \ B ⊆ N := by
  classical
  induction hn : (t.filter fun j => (body j ∩ N).Nonempty).card using Nat.strong_induction_on
    generalizing l A P N with
  | _ n ih =>
    subst hn
    by_cases hone : ends l = {A}
    · exact ⟨l, hl, A, hone, hlN⟩
    obtain ⟨B, hB, hBA⟩ : ∃ B ∈ ends l, B ≠ A := by
      by_contra hcon
      exact hone (subset_antisymm (fun Z hZ => by_contra fun hZA => hcon ⟨Z, hZ, hZA⟩)
        (singleton_subset_iff.2 hA))
    obtain ⟨l', ⟨hl', hl'l, hBl'⟩, -⟩ := h.mate l hl B hB
    obtain ⟨c, P', N', hc, hcB, hP', hN', hd', hPN', -, hN'c, -, hcN, hlP, hl'N⟩ :=
      exists_sides_of_end h hsep hl hl' hl'l hB hBl'
    obtain ⟨v₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    have hAB : Disjoint A B := (h.kind l hl).pairwise_disjoint hA hB hBA.symm
    have hBN : B ⊆ N := fun x hx =>
      hlN ⟨(h.kind l hl).end_subset hB hx, fun hxA => disjoint_left.1 hAB hxA hx⟩
    have hAP' : A ⊆ P' := fun x hx =>
      hlP ⟨(h.kind l hl).end_subset hA hx, fun hxB => disjoint_left.1 hAB hx hxB⟩
    have hN'N : N' ⊆ N := by
      refine hN'c.subset_left_of_subset_union hN hP hd.symm (fun x hx => ?_) ?_
      · rw [union_comm, hPN]
        exact fun hxA => disjoint_left.1 hd' (hAP' hxA) hx
      · -- the collar of the second end near its middle sphere
        have h0 : c (v₀, 0) ∈ N := hBN (hcB.subset (mem_range_self v₀))
        obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1
          ((hN.preimage (hc.continuous.comp (continuous_const.prodMk continuous_id))).mem_nhds h0)
        refine ⟨c (v₀, -(ε / 2)), hcN _ _ (by linarith), hεN ?_⟩
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
    have hlt : (t.filter fun j => (body j ∩ N').Nonempty).card <
        (t.filter fun j => (body j ∩ N).Nonempty).card := by
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj => ?_).2 ⟨l, ?_, ?_⟩)
      · simp only [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.mono (inter_subset_inter_right _ hN'N)⟩
      · obtain ⟨x, hx⟩ := (h.kind l hl).end_nonempty hB
        exact Finset.mem_filter.2 ⟨hl, x, (h.kind l hl).end_subset hB hx, hBN hx⟩
      · simp only [Finset.mem_filter, not_and]
        rintro - ⟨x, hxl, hxN⟩
        by_cases hxB : x ∈ B
        · exact (hPN'.subset (Or.inr hxN)) hxB
        · exact disjoint_left.1 hd' (hlP ⟨hxl, hxB⟩) hxN
    obtain ⟨j, hj, Z, hjZ, hjN⟩ := ih _ hlt hl' hBl' hP' hN' hd' hPN' hl'N rfl
    exact ⟨j, hj, Z, hjZ, hjN.trans hN'N⟩

variable [CompactSpace M] [∀ k, CompactSpace (Q k)]

omit [T2Space M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [CompactSpace M] in
/-- A leaf whose model is a sphere is a ball. -/
theorem IsPuncturedWith.isBallWith_of_homeomorph {P : Type*} [TopologicalSpace P] [T2Space P]
    (e : P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {K A : Set M}
    (hK : IsPuncturedWith P (EuclideanSpace ℝ (Fin 3)) K A) :
    IsBallWith (EuclideanSpace ℝ (Fin 3)) K A := by
  obtain ⟨i, f, hi, hf, rfl, rfl⟩ := hK
  obtain ⟨k, hk, -, hkB, hkS⟩ := KneserMilnor.exists_ball_compl e hi
  let g : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ ((i '' ball 0 1)ᶜ : Set P) :=
    (hk.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hkB)
  refine ⟨f ∘ g, hf.comp g.isEmbedding, g.surjective.range_comp f, ?_⟩
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨θ, rfl⟩
    exact ⟨_, hkS.subset ⟨θ, θ.2, rfl⟩, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨v, hv, hvq⟩ := hkS.symm.subset hq
    exact ⟨⟨v, hv⟩, congrArg f (Subtype.ext hvq)⟩

/-- **A manifold with finite fundamental group cut by spheres into punctured models is one of the
models**, if every simply connected model is the sphere. -/
theorem exists_homeomorph_model
    (h : IsPieceFamily (fun k => IsPuncturedAt (Q k) (EuclideanSpace ℝ (Fin 3))) t body ends)
    (hQ : ∀ k ∈ t, SimplyConnectedSpace (Q k) →
      Nonempty (Q k ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {m : M} (hm : Finite (FundamentalGroup M m)) : ∃ k ∈ t, Nonempty (M ≃ₜ Q k) := by
  classical
  have hsep : ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c →
      ¬IsPreconnected (range fun v => c (v, 0))ᶜ := fun c hc =>
    Manifold3.not_isPreconnected_compl_of_finite hc m hm
  induction hn : t.card using Nat.strong_induction_on generalizing t body ends with
  | _ n ih =>
    subst hn
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    have hclosed : ∀ j ∈ t, IsClosed (body j) := fun j hj => (h.kind j hj).isCompact.isClosed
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
    obtain ⟨c, P, N, hc, hcB, hP, hN, hd, hPN, hPc, hNc, hcP, hcN, hjP, hj'N⟩ :=
      exists_sides_of_end h hsep hj hj' hj'j hB hBj'
    obtain ⟨j₂, hj₂, B₂, hj₂B, hj₂N⟩ := exists_leaf h hsep hj' hBj' hP hN hd hPN hj'N
    have hcap : ∀ i ∈ t, ∀ Z, ends i = {Z} →
        IsPuncturedWith (Q i) (EuclideanSpace ℝ (Fin 3)) (body i) Z := fun i hi Z hZ =>
      (hZ ▸ h.kind i hi).isPuncturedWith
    by_cases hsc : ∃ i ∈ t, ∃ Z, ends i = {Z} ∧ SimplyConnectedSpace (Q i)
    · obtain ⟨i, hi, Z, hiZ, hiQ⟩ := hsc
      obtain ⟨e⟩ := hQ i hi hiQ
      obtain ⟨i', ⟨hi', hi'i, hZi'⟩, -⟩ := h.mate i hi Z (hiZ ▸ mem_singleton Z)
      have hone : ends i' ∩ ends i = {Z} := by
        rw [hiZ]; exact inter_eq_right.2 (singleton_subset_iff.2 hZi')
      have hnew := (h.kind i' hi').union_ball hZi' ((hcap i hi Z hiZ).isBallWith_of_homeomorph e)
        (by rw [h.inter i' hi' i hi hi'i, hone, sUnion_singleton])
      have hends : (ends i' ∪ ends i) \ {Z} = ends i' \ {Z} := by
        rw [hiZ, union_sdiff_right]
      obtain ⟨r, hr, hre⟩ := ih _ (Finset.card_erase_lt_of_mem hi)
        (h.merge hi' hi hi'i hZi' (hiZ ▸ mem_singleton Z) hone (by rw [hends]; exact hnew))
        (fun r hr => hQ r (Finset.mem_of_mem_erase hr)) rfl
      exact ⟨r, Finset.mem_of_mem_erase hr, hre⟩
    · -- two leaves with models that are not simply connected
      refine absurd hm (not_finite_iff_infinite.2 ?_)
      have hnon : ∀ i ∈ t, ∀ Z, ends i = {Z} → ∀ q : Q i, Nontrivial (FundamentalGroup (Q i) q) := by
        intro i hi Z hZ q
        rw [← not_subsingleton_iff_nontrivial]
        intro hq
        exact hsc ⟨i, hi, Z, hZ, simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance,
          fun x γ => Path.Homotopic.Quotient.eq.1 (((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
            q x).symm.injective.subsingleton).elim _ _)⟩⟩
      have hR : ∀ i ∈ t, ∀ Z, ends i = {Z} → IsClosed (⋃ r ∈ t.erase i, body r) ∧
          body i ∪ (⋃ r ∈ t.erase i, body r) = univ ∧
          body i ∩ (⋃ r ∈ t.erase i, body r) = Z := fun i hi Z hZ => by
        refine ⟨isClosed_biUnion_finset fun r hr => hclosed r (Finset.mem_of_mem_erase hr),
          eq_univ_of_forall fun x => ?_, subset_antisymm ?_ ?_⟩
        · obtain ⟨r, hr, hxr⟩ := h.cover x
          by_cases hri : r = i
          · exact Or.inl (hri ▸ hxr)
          · exact Or.inr (mem_iUnion₂.2 ⟨r, Finset.mem_erase.2 ⟨hri, hr⟩, hxr⟩)
        · rintro x ⟨hxi, hx⟩
          obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 hx
          obtain ⟨hri, hr⟩ := Finset.mem_erase.1 hr
          obtain ⟨Y, ⟨hY, -⟩, hxY⟩ := (h.inter i hi r hr (Ne.symm hri)).subset ⟨hxi, hxr⟩
          rw [hZ, mem_singleton_iff] at hY
          exact hY ▸ hxY
        · intro x hx
          have hZi : Z ∈ ends i := hZ ▸ mem_singleton Z
          obtain ⟨r, ⟨hr, hri, hZr⟩, -⟩ := h.mate i hi Z hZi
          exact ⟨(h.kind i hi).end_subset hZi hx, mem_iUnion₂.2
            ⟨r, Finset.mem_erase.2 ⟨hri, hr⟩, (h.kind r hr).end_subset hZr hx⟩⟩
      have : NormalSpace M := inferInstance
      obtain ⟨hR₁, hu₁, hi₁⟩ := hR j hj B hjB
      obtain ⟨hR₂, hu₂, hi₂⟩ := hR j₂ hj₂ B₂ hj₂B
      exact infinite_fundamentalGroup_of_sides hc hP hN hd (hcB.symm ▸ hPN) hPc hNc hcP hcN
        ((hcap j hj B hjB).exists_nontrivial hR₁ hu₁ hi₁ (hnon j hj B hjB)
          (hjP.trans subset_union_left))
        ((hcap j₂ hj₂ B₂ hj₂B).exists_nontrivial hR₂ hu₂ hi₂ (hnon j₂ hj₂ B₂ hj₂B)
          (hj₂N.trans subset_union_left)) m

/-- **Elliptisation passes back over a surgery.**  A closed three-manifold cut by spheres into
punctured models, each a spherical space form as soon as its fundamental group is finite, is one
as soon as its own is. -/
theorem isSphericalSpaceForm_of_isPieceFamily [IsManifold (𝓡 3) ∞ M]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Q k)] [∀ k, IsManifold (𝓡 3) ∞ (Q k)]
    (h : IsPieceFamily (fun k => IsPuncturedAt (Q k) (EuclideanSpace ℝ (Fin 3))) t body ends)
    (hQ : ∀ k ∈ t, ∀ q : Q k, Finite (FundamentalGroup (Q k) q) →
      Riemannian.IsSphericalSpaceForm 3 (Q k))
    (m : M) (hm : Finite (FundamentalGroup M m)) : Riemannian.IsSphericalSpaceForm 3 M := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : ∀ k, SecondCountableTopology (Q k) := fun k =>
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) (Q k)
  obtain ⟨k, hk, ⟨e⟩⟩ := exists_homeomorph_model h (fun k hk hsc => by
    obtain ⟨q⟩ : Nonempty (Q k) := inferInstance
    obtain ⟨d⟩ := (hQ k hk q inferInstance).nonempty_diffeomorph_sphere (by norm_num)
    exact ⟨d.toHomeomorph⟩) hm
  obtain ⟨d⟩ := Manifold3.munkresWhitehead_nonempty_diffeomorph_proved e
  have : Finite (FundamentalGroup (Q k) (e m)) :=
    Finite.of_surjective _ (FundamentalGroup.map_homeomorph_bijective e m).2
  exact (hQ k hk _ this).of_diffeomorph d.symm

end NecksCaps

end
