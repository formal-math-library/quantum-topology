/-
Two families of embeddings with the same images differ by a family of diffeomorphisms.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Carrier
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Diffeomorphisms
import Canon.Lemmas.StableMappingClass.Classifying.Embeddings
import Canon.Lemmas.Bordism.StableInvariance.MeridianSwap
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph

/-!
# Reparametrisations of families of embeddings

Two families of embeddings of a connected surface that agree with a fixed one near the non-empty
boundary and have the same images differ by a unique family of diffeomorphisms that are the identity
near the boundary, and such families act on the families of embeddings.

## Main results

* `StableMappingClass.Classifying.ReferenceEmbedding.IsEmbeddingFamily.exists_slabModel`
* `StableMappingClass.Classifying.ReferenceEmbedding.IsEmbeddingFamily.comp_diffeoFamily`
* `StableMappingClass.Classifying.ReferenceEmbedding.IsEmbeddingFamily.exists_diffeoFamily`
-/

open Set Filter Topology Function HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Classifying

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {l : ℕ} {e : ReferenceEmbedding S}

namespace ReferenceEmbedding

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A family of embeddings lies in every large enough dimension, as a family of embeddings in the
slab. -/
theorem IsEmbeddingFamily.exists_slabModel {φ : S → ExtSimplex l → (ℕ → ℝ) × ℝ}
    (h : e.IsEmbeddingFamily l φ)
    (he : ∀ b ∈ (𝓡∂ 2).boundary S, (e.toFun b).2 ∉ Ioo e.lower e.upper) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∃ g : S → ExtSimplex l → (Fin n → ℝ) × ℝ,
      IsSlabEmbedding e.lower e.upper g ∧ ∀ p s, φ p s = toInfinity (g p s) := by
  obtain ⟨n₀, g₀, hg₀, hφ, hi⟩ := h.exists_model
  refine ⟨n₀, fun n hn => ⟨fun p s => padTo n₀ n (g₀ p s),
    ⟨hg₀.comp (padTo n₀ n).contDiff, fun s p q hpq => ?_, fun s p => ?_, fun p hp s => ?_,
      fun p hp s => ?_⟩, fun p s => (hφ p s).trans (toInfinity_padTo hn _).symm⟩⟩
  · refine h.injective s ?_
    show φ p s = φ q s
    rw [hφ, hφ, ← padTo_injective hn hpq]
  · obtain ⟨G, hG, hGg⟩ := hg₀
    have hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => padTo n₀ n (g₀ q s)) p := by
      have : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) ∞ fun q => padTo n₀ n (G (q, s.1)) :=
        (padTo n₀ n).contDiff.contMDiff.comp (hG.comp (contMDiff_id.prodMk contMDiff_const))
      simpa [hGg] using (this.mdifferentiable (by simp)) p
    exact injective_mfderiv_of_eventuallyEq_comp hd (padTo n n₀).differentiableAt
      (Eventually.of_forall fun q => padTo_padTo_self hn _) (hi s p)
  · have := h.mem_Ioo p hp s
    rwa [hφ] at this
  · have := (h.near p hp s).self_of_nhds
    rw [hφ] at this
    show (g₀ p s).2 ∉ Ioo e.lower e.upper
    rw [show (g₀ p s).2 = (e.toFun p).2 from congrArg Prod.snd this]
    exact he p hp

variable [T2Space S] [CompactSpace S] {o : Manifold.Orientation (𝓡∂ 2) S}

omit [T2Space S] [CompactSpace S] in
/-- A diffeomorphism that is the identity near the boundary keeps the interior. -/
theorem notMem_boundary_of_mem_nearFixing {f : S ≃ₜ S} (hf : f ∈ nearFixing o) {p : S}
    (hp : p ∉ (𝓡∂ 2).boundary S) : f p ∉ (𝓡∂ 2).boundary S := fun hb => by
  have : f (f p) = f p := (hf.2 _ hb).self_of_nhds
  rw [f.injective this] at hb
  exact hp hb

omit [T2Space S] [CompactSpace S] in
/-- Composition with a family of diffeomorphisms keeps families of embeddings. -/
theorem IsEmbeddingFamily.comp_diffeoFamily {φ : S → ExtSimplex l → (ℕ → ℝ) × ℝ}
    (h : e.IsEmbeddingFamily l φ) {f : ExtSimplex l → nearFixing o} (hf : IsDiffeoFamily o f) :
    e.IsEmbeddingFamily l fun p s => φ ((f s : S ≃ₜ S) p) s := by
  obtain ⟨n, g, ⟨G, hG, hGg⟩, hφ, hi⟩ := h.exists_model
  refine ⟨⟨n, fun p s => g ((f s : S ≃ₜ S) p) s, ⟨fun w => G ((f (simplexPoint w.2) : S ≃ₜ S) w.1,
    w.2), hG.comp (hf.contMDiff.prodMk contMDiff_snd), fun p s => ?_⟩, fun p s => hφ _ _,
    fun s p => ?_⟩, fun s => (h.injective s).comp (f s : S ≃ₜ S).injective, fun b hb s => ?_,
    fun p hp s => h.mem_Ioo _ (notMem_boundary_of_mem_nearFixing (f s).2 hp) s⟩
  · show G ((f (simplexPoint s.1) : S ≃ₜ S) p, s.1) = _
    rw [simplexPoint_val, hGg]
  · have hm := nearFixing_le (f s).2
    have hgd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q s)
        ((f s : S ≃ₜ S) p) := by
      have : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) ∞ fun q => G (q, s.1) :=
        hG.comp (contMDiff_id.prodMk contMDiff_const)
      simpa [hGg] using (this.mdifferentiable (by simp)) _
    have hfd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (f s : S ≃ₜ S) p :=
      ((Surface.contMDiff_of_mem_diffeoGroup hm).mdifferentiable (by simp)) p
    have e' : mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g ((f s : S ≃ₜ S) q) s) p =
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q s) ((f s : S ≃ₜ S) p)).comp
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f s : S ≃ₜ S) p) :=
      mfderiv_comp p hgd hfd
    rw [e']
    exact (hi s _).comp (bijective_mfderiv_of_mem_diffeoGroup hm p).1
  · have hc : Continuous fun w : S × ExtSimplex l => ((f w.2 : S ≃ₜ S) w.1, w.2) :=
      hf.continuous.prodMk continuous_snd
    have e0 : (f s : S ≃ₜ S) b = b := (hf.near b hb s).self_of_nhds
    have h1 : ∀ᶠ w in 𝓝 (b, s), φ ((f w.2 : S ≃ₜ S) w.1) w.2 =
        toInfinity (e.toFun ((f w.2 : S ≃ₜ S) w.1)) := by
      refine (hc.continuousAt (x := (b, s))).eventually (p := fun z : S × ExtSimplex l =>
        φ z.1 z.2 = toInfinity (e.toFun z.1)) ?_
      show ∀ᶠ z in 𝓝 (((f s : S ≃ₜ S) b, s) : S × ExtSimplex l),
        φ z.1 z.2 = toInfinity (e.toFun z.1)
      rw [e0]
      exact h.near b hb s
    filter_upwards [h1, hf.near b hb s] with w hw hwf
    rw [hw, hwf]

variable {φ φ' : S → ExtSimplex l → (ℕ → ℝ) × ℝ}

omit [T2Space S] in
/-- Reading one family off another with the same images gives a smooth map that is the identity
near the boundary. -/
theorem IsEmbeddingFamily.exists_transition (h : e.IsEmbeddingFamily l φ)
    (h' : e.IsEmbeddingFamily l φ')
    (he : ∀ b ∈ (𝓡∂ 2).boundary S, (e.toFun b).2 ∉ Ioo e.lower e.upper)
    (hr : ∀ s, (range fun p => φ' p s) ⊆ range fun p => φ p s) :
    ∃ t : S → ExtSimplex l → S,
      (∀ p s, φ (t p s) s = φ' p s) ∧
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ)) (𝓡∂ 2) ∞
        (fun w : S × (Fin (l + 1) → ℝ) => t w.1 (simplexPoint w.2)) ∧
      ∀ b ∈ (𝓡∂ 2).boundary S, ∀ s, ∀ᶠ w in 𝓝 (b, s), t w.1 w.2 = w.1 := by
  choose t ht using fun p s => hr s (mem_range_self (f := fun p => φ' p s) p)
  obtain ⟨n₀, hn₀⟩ := h.exists_slabModel he
  obtain ⟨n₀', hn₀'⟩ := h'.exists_slabModel he
  obtain ⟨g, hg, hφ⟩ := hn₀ _ (le_max_left n₀ n₀')
  obtain ⟨g', hg', hφ'⟩ := hn₀' _ (le_max_right n₀ n₀')
  have htg : ∀ p s, g (t p s) s = g' p s := fun p s =>
    toInfinity_injective (by rw [← hφ, ← hφ']; exact ht p s)
  have hnear : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ s, ∀ᶠ w in 𝓝 (b, s), t w.1 w.2 = w.1 := fun b hb s => by
    filter_upwards [h.near b hb s, h'.near b hb s] with w hw hw'
    exact h.injective w.2 ((ht w.1 w.2).trans (hw'.trans hw.symm))
  have htc : Continuous fun w : S × ExtSimplex l => (t w.1 w.2, w.2) := by
    refine hg.isClosedEmbedding_slabPoint.isInducing.continuous_iff.2
      (hg'.continuous_slabPoint.congr fun w => ?_)
    show slabPoint g' w = slabPoint g (t w.1 w.2, w.2)
    simp only [slabPoint, htg]
  have hc : Continuous fun w : S × (Fin (l + 1) → ℝ) => (w.1, simplexPoint w.2) :=
    continuous_fst.prodMk (continuous_simplexPoint.comp continuous_snd)
  refine ⟨t, ht, fun ⟨p, v⟩ => ?_, hnear⟩
  by_cases hp : p ∈ (𝓡∂ 2).boundary S
  · exact contMDiffAt_fst.congr_of_eventuallyEq
      ((hc.continuousAt (x := (p, v))).eventually (hnear p hp (simplexPoint v)))
  set s := simplexPoint v with hs
  have hq : t p s ∉ (𝓡∂ 2).boundary S := fun hb => by
    refine hg.notMem_Ioo _ hb s ?_
    rw [htg]
    exact hg'.mem_Ioo p hp s
  obtain ⟨G, hG, hGg⟩ := hg.smooth
  obtain ⟨G', hG', hGg'⟩ := hg'.smooth
  have hinj : Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin (max n₀ n₀') → ℝ) × ℝ)
      (fun q => G (q, s.1)) (t p s)) := by
    rw [show (fun q => G (q, s.1)) = fun q => g q s from funext fun q => hGg q s]
    exact hg.immersion s _
  obtain ⟨R, hR, hRG⟩ := exists_local_retraction hG
    (((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right hq) s.1 hinj
  set c := extChartAt (𝓡∂ 2) (t p s) with hcdef
  have hev : ∀ᶠ w : S × (Fin (l + 1) → ℝ) in 𝓝 (p, v), t w.1 (simplexPoint w.2) ∈ c.source ∧
      R (G (t w.1 (simplexPoint w.2), (simplexPoint w.2).1), (simplexPoint w.2).1) =
        c (t w.1 (simplexPoint w.2)) := by
    have h1 : Continuous fun w : S × (Fin (l + 1) → ℝ) =>
        (t w.1 (simplexPoint w.2), (simplexPoint w.2).1) :=
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).comp (htc.comp hc)
    have h2 := (h1.continuousAt (x := (p, v))).eventually (p := fun z : S × (Fin (l + 1) → ℝ) =>
      z.1 ∈ c.source ∧ R (G z, z.2) = c z.1) ?_
    · exact h2
    · exact (continuousAt_fst.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 2) _)).and hRG
  set u : S × (Fin (l + 1) → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun w => R (G' (w.1, (simplexPoint w.2).1), (simplexPoint w.2).1) with hu
  have hsp : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ)) 𝓘(ℝ, Fin (l + 1) → ℝ) ∞
      fun w : S × (Fin (l + 1) → ℝ) => (simplexPoint w.2).1 :=
    contDiff_simplexPoint.contMDiff.comp contMDiff_snd
  have hus : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      u :=
    hR.contMDiff.comp ((hG'.comp (contMDiff_fst.prodMk hsp)).prodMk_space hsp)
  have hucev : ∀ᶠ w : S × (Fin (l + 1) → ℝ) in 𝓝 (p, v),
      t w.1 (simplexPoint w.2) = c.symm (u w) := by
    filter_upwards [hev] with w hw
    rw [show u w = c (t w.1 (simplexPoint w.2)) by rw [← hw.2, hGg, htg, hu]; simp only [hGg']]
    exact (c.left_inv hw.1).symm
  have hu0 : u (p, v) = c (t p s) := by
    have := hev.self_of_nhds
    rw [← this.2, hGg, htg, hu]
    simp only [hGg']
  have hsymm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ c.symm (u (p, v)) := by
    rw [hu0]
    exact (contMDiffOn_extChartAt_symm _).contMDiffAt (mem_interior_iff_mem_nhds.1
      (ModelWithCorners.isInteriorPoint_iff.1
        (((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right hq)))
  exact (hsymm.comp (p, v) (hus (p, v))).congr_of_eventuallyEq hucev

variable [PreconnectedSpace S]

/-- **Families of embeddings with the same images differ by a family of diffeomorphisms.** -/
theorem IsEmbeddingFamily.exists_diffeoFamily (o : Manifold.Orientation (𝓡∂ 2) S)
    (h : e.IsEmbeddingFamily l φ) (h' : e.IsEmbeddingFamily l φ')
    (he : ∀ b ∈ (𝓡∂ 2).boundary S, (e.toFun b).2 ∉ Ioo e.lower e.upper)
    (hb : ((𝓡∂ 2).boundary S).Nonempty)
    (hr : ∀ s, (range fun p => φ' p s) = range fun p => φ p s) :
    ∃ f : diffeoFamilies o l, ∀ p s, φ ((f.1 s : S ≃ₜ S) p) s = φ' p s := by
  obtain ⟨t, ht, hts, htn⟩ := h.exists_transition h' he fun s => (hr s).subset
  obtain ⟨t', ht', hts', htn'⟩ := h'.exists_transition h he fun s => (hr s).superset
  have hinv : ∀ p s, t' (t p s) s = p := fun p s => h'.injective s ((ht' _ _).trans (ht p s))
  have hinv' : ∀ p s, t (t' p s) s = p := fun p s => h.injective s ((ht _ _).trans (ht' p s))
  have hslice : ∀ s : ExtSimplex l, ∀ {u : S → ExtSimplex l → S},
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ)) (𝓡∂ 2) ∞
        (fun w : S × (Fin (l + 1) → ℝ) => u w.1 (simplexPoint w.2)) →
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun p => u p s := fun s u hu => by
    simpa [Function.comp_def, simplexPoint_val] using
      hu.comp (contMDiff_id.prodMk contMDiff_const : ContMDiff (𝓡∂ 2)
        ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ)) ∞ fun p => (p, s.1))
  have hfix : ∀ s, ∀ b ∈ (𝓡∂ 2).boundary S, ∀ᶠ p in 𝓝 b, t p s = p := fun s b hb =>
    (continuous_id.prodMk continuous_const : Continuous fun p : S => (p, s)).continuousAt.eventually
      (htn b hb s)
  let D : ExtSimplex l → (S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) := fun s =>
    { toFun := fun p => t p s
      invFun := fun p => t' p s
      left_inv := fun p => hinv p s
      right_inv := fun p => hinv' p s
      contMDiff_toFun := hslice s hts
      contMDiff_invFun := hslice s hts' }
  have hmem : ∀ s, (D s).toHomeomorph ∈ nearFixing o := by
    intro s
    obtain ⟨b, hb'⟩ := hb
    have hp : o.Preserves o (D s) := Manifold.Orientation.preserves_of_connected
      (D s).isLocalDiffeomorph (o.preservesAt_of_eventuallyEq_id (hfix s b hb'))
    exact ⟨⟨⟨⟨(D s).contMDiff_toFun, (D s).contMDiff_invFun, hp⟩,
      fun q hq => (hfix s q hq).self_of_nhds⟩, image_empty _⟩, hfix s⟩
  exact ⟨⟨fun s => ⟨(D s).toHomeomorph, hmem s⟩, hts, htn⟩, ht⟩

end ReferenceEmbedding

end StableMappingClass.Classifying
