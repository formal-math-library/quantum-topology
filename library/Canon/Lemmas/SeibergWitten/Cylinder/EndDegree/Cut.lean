/-
The degree of a field as the sum of the degrees of its pieces.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Embedding
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Horizontal

/-!
# The degree along a cut

Let finitely many framed pieces be embedded with disjoint ranges in a manifold, let the direction
of a field be horizontal near what they leave out, and let each piece carry a field whose
direction in its own frame is that direction composed with the embedding.  The pull-back of the
area form depends only on the direction, so the degree of the field against a map to the circle
is the sum of the degrees of the pieces against the composites.  The frames of the pieces need
not be the pulled back frame: a neck may be stretched.

## Main results

* `SeibergWitten.Cylinder.exists_isCompact_horizontal_preimage`: the pieces are horizontal outside
  compact sets.
* `SeibergWitten.Cylinder.degree_eq_sum_of_isOpenEmbedding`: the degree is the sum.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold MeasureTheory Module VectorField

noncomputable section

namespace SeibergWitten.Cylinder

/-- Disjoint open pieces which cover what is not eventually zero of a function meet it, under a
compact bound, in compact sets. -/
theorem exists_isCompact_horizontal_preimage {M : Type*} [TopologicalSpace M] [T2Space M]
    {ι : Type*} {P : ι → Type*} [∀ a, TopologicalSpace (P a)] {ψ : ∀ a, P a → M}
    (hψ : ∀ a, Topology.IsOpenEmbedding (ψ a))
    (hdisj : Pairwise fun a b => Disjoint (range (ψ a)) (range (ψ b))) {f : M → ℝ} {K : Set M}
    (hK : IsCompact K) (hK0 : ∀ x ∉ K, f x = 0)
    (hout : ∀ x, (∀ a, x ∉ range (ψ a)) → ∀ᶠ y in 𝓝 x, f y = 0) (a : ι) :
    ∃ L, IsCompact L ∧ ∀ z ∉ L, f (ψ a z) = 0 := by
  set S := {x | ¬ ∀ᶠ y in 𝓝 x, f y = 0}
  have hS : IsCompact S := hK.of_isClosed_subset
    isOpen_setOfPred_eventually_nhds.isClosed_compl fun x hx => by_contra fun h =>
      hx (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds h) hK0)
  have hU : IsOpen (⋃ b, ⋃ _ : b ≠ a, range (ψ b)) :=
    isOpen_iUnion fun b => isOpen_iUnion fun _ => (hψ b).isOpen_range
  have hsub : S \ (⋃ b, ⋃ _ : b ≠ a, range (ψ b)) ⊆ range (ψ a) := fun x hx => by
    by_contra h
    refine hx.1 (hout x fun b hb => ?_)
    rcases eq_or_ne b a with rfl | hba
    exacts [h hb, hx.2 (mem_iUnion₂.2 ⟨b, hba, hb⟩)]
  refine ⟨ψ a ⁻¹' (S \ ⋃ b, ⋃ _ : b ≠ a, range (ψ b)),
    (hψ a).isInducing.isCompact_preimage' (hS.diff hU) hsub, fun z hz => ?_⟩
  by_contra h
  refine hz ⟨fun h' => h h'.self_of_nhds, fun h' => ?_⟩
  obtain ⟨b, hba, hb⟩ := mem_iUnion₂.1 h'
  exact disjoint_left.1 (hdisj hba) hb (mem_range_self z)

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {P : ι → Type*} [∀ a, TopologicalSpace (P a)]
  [∀ a, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P a)] [∀ a, IsManifold (𝓡 3) ∞ (P a)]
  [∀ a, T2Space (P a)] [∀ a, SigmaCompactSpace (P a)]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {e' : ∀ a, Fin 3 → (x : P a) → TangentSpace (𝓡 3) x}

/-- **The degree is the sum of the degrees of the pieces.** -/
theorem degree_eq_sum_of_isOpenEmbedding (o : Manifold.Orientation (𝓡 3) M)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (o' : ∀ a, Manifold.Orientation (𝓡 3) (P a))
    (he' : ∀ a, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e' a) univ)
    {ψ : ∀ a, P a → M} (hψ : ∀ a, ContMDiff (𝓡 3) (𝓡 3) ∞ (ψ a))
    (hψo : ∀ a, Topology.IsOpenEmbedding (ψ a)) (hψp : ∀ a, (o' a).Preserves o (ψ a))
    (hdisj : Pairwise fun a b => Disjoint (range (ψ a)) (range (ψ b)))
    {θ : M → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ x, u x ≠ 0)
    {K : Set M} (hK : IsCompact K) (hu2 : ∀ x ∉ K, direction he u x 2 = 0)
    (hout : ∀ x, (∀ a, x ∉ range (ψ a)) → ∀ᶠ y in 𝓝 x, direction he u y 2 = 0)
    {v : ∀ a, (z : P a) → TangentSpace (𝓡 3) z}
    (hv : ∀ a, ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun z => (⟨z, v a z⟩ : TangentBundle (𝓡 3) (P a)))) (hv0 : ∀ a z, v a z ≠ 0)
    (hdir : ∀ a z, direction (he' a) (v a) z = direction he u (ψ a z)) :
    IsTuraevClass.degree o he θ u =
      ∑ a, IsTuraevClass.degree (o' a) (he' a) (θ ∘ ψ a) (v a) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let : ∀ a, MeasurableSpace (P a) := fun a => borel _
  have : ∀ a, BorelSpace (P a) := fun a => ⟨rfl⟩
  have hn := contMDiff_direction he u hu hu0
  have hbij : ∀ a z, Bijective (mfderiv (𝓡 3) (𝓡 3) (ψ a) z) := fun a z => by
    obtain ⟨A, hA, -⟩ := hψp a z
    rw [show ⇑(mfderiv (𝓡 3) (𝓡 3) (ψ a) z) = ⇑A from funext fun w => (hA w).symm]
    exact A.bijective
  have hf := fun a => isLocalFrameOn_mpullback_of_bijective he (hψ a) (hbij a)
  set n := direction he u
  set F : M → ℝ := fun x => ∑ k : Fin 3, angularForm (𝓡 3) θ x (fun _ => e k x) *
    areaComponent e n (k + 1) (k + 2) x with hF
  have hint : Integrable F (frameVolume e) :=
    integrable_sum_mul_areaComponent he (contMDiff_angularForm_frame he hθ) hn hK hu2
  rw [degree_eq_integral_of_horizontal o he ho he hθ hu hu0 hK hu2,
    integral_eq_sum_of_isOpenEmbedding (e := e) hψ hψo hbij hdisj (F := F) hint fun x hx => by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [areaComponent_eq_zero_of_horizontal ((hn x).mdifferentiableAt (by simp)) (hout x hx),
        mul_zero],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨L, hL, hL0⟩ := exists_isCompact_horizontal_preimage hψo hdisj hK hu2 hout a
  rw [degree_eq_integral_of_horizontal (o' a) (hf a)
    (fun z => orientation_mpullback_eq finrank_euclideanSpace_fin (hψp a z) (ho _)) (he' a)
    (hθ.comp (hψ a)) (hv a) (hv0 a) hL fun z hz => by rw [hdir]; exact hL0 z hz]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun z => ?_))
  have hd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : M → V},
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) g (ψ a z) → ∀ i,
      frameDeriv (fun i => mpullback (𝓡 3) (𝓡 3) (ψ a) (e i)) i (g ∘ ψ a) z =
        frameDeriv e i g (ψ a z) := fun {V} _ _ {g} hg i => by
    unfold frameDeriv
    rw [mfderiv_comp z hg ((hψ a z).mdifferentiableAt (by simp))]
    exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, V) g (ψ a z))
      (mfderiv_mpullback_of_bijective (hbij a z) (e i))
  have hda : direction (he' a) (v a) = n ∘ ψ a := funext (hdir a)
  have hang : ∀ k, angularForm (𝓡 3) (θ ∘ ψ a) z
      (fun _ => mpullback (𝓡 3) (𝓡 3) (ψ a) (e k) z) =
        angularForm (𝓡 3) θ (ψ a z) (fun _ => e k (ψ a z)) := fun k => by
    rw [angularForm_apply_frame θ k (ψ a z), ← hd (hθ.mdifferentiableAt (by simp)) k]
    exact angularForm_apply_frame (e := fun i => mpullback (𝓡 3) (𝓡 3) (ψ a) (e i))
      (θ ∘ ψ a) k z
  simp only [F, hang, areaComponent, hda, hd ((hn (ψ a z)).mdifferentiableAt (by simp)),
    comp_apply]

end

end SeibergWitten.Cylinder

end
