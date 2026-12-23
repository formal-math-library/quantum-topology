/-
The core dual to a circle stays dual to isotopic circles.
-/
import Canon.FloerAnalysis.TurnedTwoHandle
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceFlow
import Canon.Lemmas.Manifold.SmoothIsotopyRefl
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Lemmas.Manifold3.SurfaceIsotopyExtension

/-!
# Dual cores of isotopic circles

An isotopy of the frontier of a side of a three-manifold extends to the manifold and moves only a
thin collar, so it keeps a given knot away from the frontier.  Hence if the knot is a core dual to
one of some circles, it is also dual to one of any circles that one isotopy carries them to.

## Main results

* `RefinedNotions.OpenBookClass.exists_homeomorph_apply_eq`: the extension.
* `RefinedNotions.OpenBookClass.isDualCore_of_homeomorph`: homeomorphisms carry dual cores along.
* `RefinedNotions.OpenBookClass.isDualCore_of_isotopic`: isotopic circles.
-/

open Set Function Topology FloerAnalysis
open FloerAnalysis.TurnedTwoHandleTriple (IsDualCore)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {M : Canon.ClosedOrientedManifold 3} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {U K : Set M.carrier} {e : S → M.carrier}

/-- **Isotopies of the frontier of a side extend** to the manifold and keep a closed set off the
frontier. -/
theorem exists_homeomorph_apply_eq (hU : MOV.IsSide U) (hemb : IsEmbedding e)
    (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e) (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x))
    (hr : range e = frontier U) (hK : IsClosed K) (hKU : Disjoint K (frontier U))
    {f : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hf : Manifold.IsSmoothlyIsotopicRefl f) :
    ∃ Φ : M.carrier ≃ₜ M.carrier, Φ '' U = U ∧ (∀ x ∈ K, Φ x = x) ∧ ∀ y, Φ (e y) = e (f y) := by
  have := hemb.t2Space
  have : CompactSpace S :=
    (⟨hemb, hr ▸ isClosed_frontier⟩ : IsClosedEmbedding e).compactSpace
  obtain ⟨C, hC, hCi, hC0, hCU⟩ := Link.exists_collar_of_embedding hU hemb he himm hr
  obtain ⟨Ψ, hΨ, h0, h1⟩ := hf.exists_family
  -- the collar is thin enough
  obtain ⟨ε, hε, hεK⟩ : ∃ ε > 0, ∀ y t, |t| < ε → C (y, t) ∉ K := by
    have hO : IsOpen (C ⁻¹' Kᶜ) := hK.isOpen_compl.preimage hC.contMDiff.continuous
    obtain ⟨V, W, -, hW, hV, h0W, hVW⟩ := generalized_tube_lemma (isCompact_univ (X := S))
      (isCompact_singleton (x := (0 : ℝ))) hO (by
        rintro ⟨y, t⟩ ⟨-, rfl⟩
        exact fun h => disjoint_left.1 hKU h (hr ▸ hC0 y ▸ mem_range_self y))
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW 0 (h0W rfl)
    exact ⟨ε, hε, fun y t ht => hVW ⟨hV trivial, hεW (by simpa using ht)⟩⟩
  obtain ⟨Φ, hΦ, hΦ0, hΦid⟩ := Manifold3.exists_homeomorph_of_collar
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hC.contMDiff.continuous hCi hC.isOpenMap)
    (Ψ := fun p => Ψ (1 - (p.1 : ℝ)) p.2)
    (hΨ.continuous.comp (by fun_prop : Continuous fun p : unitInterval × S => (1 - (p.1 : ℝ), p.2)))
    (fun t => (Ψ (1 - (t : ℝ))).bijective) (fun y => by simp [h0]) hε
  have hmem : ∀ x, Φ x ∈ U ↔ x ∈ U := fun x => by
    by_cases hx : ∃ y t, |t| < ε ∧ C (y, t) = x
    · obtain ⟨y, t, -, rfl⟩ := hx
      obtain ⟨y', hy'⟩ := hΦ y t
      rw [hy', hCU, hCU]
    · rw [hΦid x fun y t ht h => hx ⟨y, t, ht, h⟩]
  refine ⟨Φ, Subset.antisymm (image_subset_iff.2 fun x hx => (hmem x).2 hx) fun x hx => ?_,
    fun x hx => hΦid x fun y t ht h => hεK y t ht (h ▸ hx), fun y => ?_⟩
  · obtain ⟨x', rfl⟩ := Φ.surjective x
    exact mem_image_of_mem _ ((hmem x').1 hx)
  · rw [← hC0 y, hΦ0, ← hC0 (f y)]
    simp [h1]

/-- **Homeomorphisms carry dual cores along**: the discs and the annulus move together. -/
theorem isDualCore_of_homeomorph {V : Set M.carrier} {d : ℕ} {b b' : Fin d → Circle → M.carrier}
    (hb : ∀ i, IsEmbedding (b i)) (hb' : ∀ i, IsEmbedding (b' i)) (σ : Equiv.Perm (Fin d))
    (Φ : M.carrier ≃ₜ M.carrier) (hV : Φ '' V = V) (hK : Φ '' K = K)
    (hΦ : ∀ i, Φ '' range (b i) = range (b' (σ i))) (hc : IsDualCore V b K) :
    IsDualCore V b' K := by
  obtain ⟨F, A, hF, hcore⟩ := hc
  choose D hD hDr _ hDb using fun i => Manifold3.exists_disc_of_range_eq (e := Φ ∘ b i)
    (e' := b' (σ i)) (Φ.isEmbedding.comp (hb i)) (hb' (σ i)) (by
      rw [range_comp (⇑Φ), hΦ])
    (F := Φ ∘ F i) (Φ.isEmbedding.comp (hF i).1)
    fun z u hu => congrArg Φ ((hF i).2.2 z u hu)
  have hm : ∀ W : Set M.carrier, Φ '' W = W → ∀ x, Φ x ∈ W ↔ x ∈ W := fun W hW x => by
    have h : Φ x ∈ Φ '' W ↔ x ∈ W := Φ.injective.mem_set_image
    rwa [hW] at h
  have hmV := hm V hV
  have hmK := hm K hK
  have hmf := hm (frontier V) (by rw [Φ.image_frontier, hV])
  have hmF : ∀ i x, (∃ z, D i z = Φ x) ↔ ∃ z, F i z = x := fun i x => by
    have h : Φ x ∈ range (D i) ↔ x ∈ range (F i) := by
      rw [hDr, range_comp (⇑Φ)]
      exact Φ.injective.mem_set_image
    exact h
  have hmb : ∀ i x, (∃ u, b' (σ i) u = Φ x) ↔ ∃ u, b i u = x := fun i x => by
    have h : Φ x ∈ range (b' (σ i)) ↔ x ∈ range (b i) := by
      rw [← hΦ]
      exact Φ.injective.mem_set_image
    exact h
  have hdisj : ∀ i₀ : Fin d, (∀ i : Fin d, i ≠ i₀ → Disjoint (range (F i)) (range A)) →
      ∀ i : Fin d, i ≠ σ i₀ → Disjoint (range (D (σ.symm i))) (range (Φ ∘ A)) :=
    fun i₀ hdis i hi => by
      rw [hDr, range_comp (⇑Φ), range_comp (⇑Φ)]
      exact (disjoint_image_iff Φ.injective).2
        (hdis _ fun h => hi ((σ.apply_symm_apply i).symm.trans (congrArg σ h)))
  -- charts of the frontier move along
  have hT : ∀ χ : OpenPartialHomeomorph (frontier V) ℂ,
      ∃ χ' : OpenPartialHomeomorph (frontier V) ℂ, χ'.target = χ.target ∧
        ∀ z : ℂ, (χ'.symm z : M.carrier) = Φ (χ.symm z) := fun χ =>
    ⟨(Φ.subtype fun x => (hmf x).symm : frontier V ≃ₜ frontier V).symm.transOpenPartialHomeomorph χ,
      rfl, fun _ => rfl⟩
  choose T hTt hTs using hT
  refine ⟨fun i => D (σ.symm i), Φ ∘ A, fun i => ⟨hD _, ?_, fun z u hu => ?_⟩, ?_⟩
  · rw [hDr, range_comp (⇑Φ), ← hV]
    exact image_mono (hF _).2.1
  · exact (hDb (σ.symm i) z u hu).trans (congrArg (fun j => b' j u) (σ.apply_symm_apply i))
  · -- the annulus moves with the discs, so they meet as before
    clear hD hDr hDb hF hb hb' hΦ hm hV hK
    revert hcore
    repeat' first
      | exact hdisj _
      | exact fun h => Φ.isEmbedding.comp h
      | exact fun h => Φ.isOpenEmbedding.comp h
      | exact fun h => Φ.continuous.comp h
      | exact fun h => Φ.injective.comp h
      | refine And.imp ?_ ?_
      | (intro h
         simpa only [hTt, hTs, range_subset_iff, mem_range, mem_inter_iff, mem_image,
           mem_singleton_iff,
           Function.comp_apply, σ.symm_apply_apply, Φ.injective.eq_iff, hmV, hmK, hmf, hmF, hmb]
           using h)
      | (intro h
         refine Set.ext fun x => ?_
         obtain ⟨y, rfl⟩ := Φ.surjective x
         simpa only [mem_range, mem_inter_iff, mem_image, mem_singleton_iff,
           Function.comp_apply, σ.symm_apply_apply, Φ.injective.eq_iff, hmV, hmK, hmf, hmF, hmb]
           using Set.ext_iff.1 h y)
      | (intro h
         refine Set.ext fun x => ?_
         simpa only [mem_preimage, Function.comp_apply, hmV, hmK, hmf] using Set.ext_iff.1 h x)
      | refine Exists.imp' (⇑σ) fun _ => ?_
      | refine Exists.imp' (fun G => ⇑Φ ∘ G) fun _ => ?_
      | refine Exists.imp' T fun _ => ?_
      | refine Exists.imp fun _ => ?_
      | fail "not carried along"

/-- **Isotopic circles have the same dual cores**, up to their numbering.  One isotopy has to move
all the circles, since the annulus of a dual core reaches the frontier and moves with them. -/
theorem isDualCore_of_isotopic (hU : MOV.IsSide U) (hemb : IsEmbedding e)
    (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e) (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x))
    (hr : range e = frontier U) (hK : IsClosed K) (hKU : Disjoint K (frontier U)) {d : ℕ}
    {b b' : Fin d → Circle → S} (hb : ∀ i, IsEmbedding (b i)) (hb' : ∀ i, IsEmbedding (b' i))
    (σ : Equiv.Perm (Fin d)) (h : ∃ f : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      Manifold.IsSmoothlyIsotopicRefl f ∧ ∀ i, f '' range (b i) = range (b' (σ i)))
    (hc : IsDualCore Uᶜ (fun i => e ∘ b i) K) : IsDualCore Uᶜ (fun i => e ∘ b' i) K := by
  obtain ⟨f, hf, hfb⟩ := h
  obtain ⟨Φ, hΦU, hΦK, hΦe⟩ := exists_homeomorph_apply_eq hU hemb he himm hr hK hKU hf
  have hcomp : ∀ i, Φ ∘ e ∘ b i = e ∘ f ∘ b i := fun i => funext fun u => hΦe _
  have hrange : ∀ i, Φ '' range (e ∘ b i) = range (e ∘ b' (σ i)) := fun i => by
    rw [← range_comp, hcomp, range_comp e, range_comp e, range_comp (⇑f), hfb]
  exact isDualCore_of_homeomorph (b := fun i => e ∘ b i) (b' := fun i => e ∘ b' i)
    (fun i => hemb.comp (hb i)) (fun i => hemb.comp (hb' i)) σ Φ
    (by rw [image_compl_eq Φ.bijective, hΦU]) ((image_congr hΦK).trans (image_id' K)) hrange hc

end RefinedNotions.OpenBookClass
