/-
Irreducible three-manifolds covered by necks and caps.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Proofs.Covering
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.IrreducibleSurgery

/-!
# Irreducible manifolds covered by necks and caps

In an irreducible manifold the rim of a cap bounds a ball on one of its two sides.  If that is the
outside, the manifold is the model of the cap; if it is the inside for every cap, all caps are
balls, whose model is the three-sphere.  So irreducibility can take the place of finiteness of the
fundamental group.

* `NecksCaps.isSphericalSpaceForm_of_necks_of_finite_or_isIrreducible`.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace NecksCaps

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {J : Type*} [Finite J] {c : J → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M}
  {I : Type*} {Q : I → Type*} [∀ i, TopologicalSpace (Q i)]
  [∀ i, T2Space (Q i)] [∀ i, CompactSpace (Q i)] [∀ i, PathConnectedSpace (Q i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Q i)] [∀ i, IsManifold (𝓡 3) ∞ (Q i)]
  {body rim : I → Set M}

/-- **A closed three-manifold covered by necks and caps** whose models are spherical space forms is
a spherical space form, if it is irreducible or its fundamental group is finite. -/
theorem isSphericalSpaceForm_of_necks_of_finite_or_isIrreducible (hc : ∀ j, IsOpenEmbedding (c j))
    (hnear : ∀ j k, (c k '' univ ×ˢ Icc (-1) 1 ∩ c j '' univ ×ˢ Icc (-4) 4).Nonempty →
      c k '' univ ×ˢ Icc (-1) 1 ⊆ range (c j) ∧ ∀ s ∈ ({-1, 1} : Set ℝ),
        ∃ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ,
          (range fun v => c k (v, s)) = (range fun v => c j (v, u v)) ∧ ∀ v w, |u v - u w| < 1)
    (hcap : ∀ i, IsPuncturedWith (Q i) (EuclideanSpace ℝ (Fin 3)) (body i) (rim i))
    (hrim : ∀ i, ∃ j, ∃ s ∈ ({-1, 1} : Set ℝ), rim i = range fun v => c j (v, s))
    (hcover : ∀ x, (∃ j, x ∈ c j '' univ ×ˢ Ioo (-1 : ℝ) 1) ∨ ∃ i, x ∈ body i \ rim i)
    (hQ : ∀ i, Riemannian.IsSphericalSpaceForm 3 (Q i))
    (hπ : (∃ m : M, Finite (FundamentalGroup M m)) ∨ Manifold3.IsIrreducible M) :
    Riemannian.IsSphericalSpaceForm 3 M := by
  rcases hπ with ⟨m, hm⟩ | hM
  · exact isSphericalSpaceForm_of_necks hc hnear hcap hrim hcover hQ hm
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  by_cases hball : ∀ i, IsBallWith (EuclideanSpace ℝ (Fin 3)) (body i) (rim i)
  · -- all caps are balls
    have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
    obtain ⟨-, ⟨e⟩⟩ := exists_homeomorph_model_of_necks hc hnear
      (Q := fun _ : I => sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (fun i => (hball i).isPuncturedWith_sphere) hrim hcover
      (fun _ => ⟨id, isLocalHomeomorph_iff_isCoveringMap.1 (Homeomorph.refl _).isLocalHomeomorph,
        Function.surjective_id⟩)
      (fun d hd => hM.not_isPreconnected_compl_bicollar hd)
      (.inr fun _ => EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num))
    obtain ⟨d⟩ := Manifold3.munkresWhitehead_nonempty_diffeomorph_proved e
    exact (Riemannian.isSphericalSpaceForm_sphere 3).of_diffeomorph d.symm
  -- a cap which is no ball has a ball outside
  obtain ⟨i, hi⟩ := not_forall.1 hball
  obtain ⟨j, s, -, hs⟩ := hrim i
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M := fun q => c j (q.1, s + q.2)
  have he₀ : IsOpenEmbedding e₀ :=
    (hc j).comp (IsOpenEmbedding.id.prodMap (Homeomorph.addLeft s).isOpenEmbedding)
  obtain ⟨hKc, e, he, heA, -⟩ := (hcap i).exists_sides he₀
    (hs ▸ congrArg range (funext fun v => by simp [e₀])) (hM.not_isPreconnected_compl_bicollar he₀)
  set K := body i
  set A := rim i
  have hAK : A ⊆ K := (hcap i).rim_subset
  have hKo : IsOpen (K \ A) := (hcap i).exists_isOpenEmbedding_sdiff.1
  have hPN : K \ A ∪ Kᶜ = Aᶜ := ext fun y =>
    ⟨fun hy hyA => hy.elim (fun h => h.2 hyA) fun h => h (hAK hyA),
      fun hy => (em (y ∈ K)).imp (fun h => ⟨h, hy⟩) id⟩
  rcases isBallWith_or_of_boundsBall (heA ▸ hM e he) hKo (hcap i).isCompact.isClosed.isOpen_compl
    (disjoint_left.2 fun y hy hy' => hy' hy.1) hPN
    ((hcap i).isPuncturedAt.isPreconnected_sdiff hrank (mem_singleton A)) hKc with hb | hb
  · exact absurd (sdiff_union_of_subset hAK ▸ hb) hi
  · have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    have : SecondCountableTopology (Q i) :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) (Q i)
    obtain ⟨f⟩ := (hcap i).nonempty_homeomorph_of_ball hb
      (by rw [← union_assoc, union_compl_self, univ_union])
      (by rw [inter_union_distrib_left, inter_compl_self, empty_union, inter_eq_right]; exact hAK)
    obtain ⟨d⟩ := Manifold3.munkresWhitehead_nonempty_diffeomorph_proved f
    exact (hQ i).of_diffeomorph d

end NecksCaps

end
