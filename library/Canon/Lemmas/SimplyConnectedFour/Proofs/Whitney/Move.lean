import Canon.Lemmas.DiscEmbedding.Proofs.WhitneyMove

/-!
# The topological Whitney move

The Whitney move needs only a topological model about each disc: open embeddings of
neighbourhoods of the standard disc, with disjoint images, which read two given sets as the two
standard sheets. The compactly supported moves in the models then give a homeomorphism of the
ambient space after which the second set meets the first in the old points other than the corners
of the discs.

## Main results

* `SimplyConnectedFour.exists_homeomorph_implant`: a compactly supported homeomorphism of an open
  set, read through an open embedding.
* `SimplyConnectedFour.exists_homeomorph_whitneyMove`: simultaneous topological Whitney moves.
-/

open Set Function Filter Topology
open HandleCalculus.Wall (sheet sheet' whitneyDisc)

noncomputable section

namespace SimplyConnectedFour

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace E] [Nonempty E]

/-- A continuous map of an open set which is the identity outside a compact subset, read through
an open embedding of that set, is continuous. -/
private theorem continuous_implantOn {q : E → X} {N C : Set E} (hN : IsOpen N)
    (hq : IsOpenEmbedding (N.domRestrict q)) (hC : IsCompact C) (hCN : C ⊆ N) {h : E → E}
    (hh : Continuous h) (hfix : ∀ z ∉ C, h z = z) (hmaps : MapsTo h N N) :
    Continuous (Manifold.implantOn q N h) := by
  have hc : ContinuousOn q N := continuousOn_iff_continuous_domRestrict.2 hq.continuous
  have hinj : InjOn q N := injOn_iff_injective.2 hq.injective
  have hCc : IsClosed (q '' C) := (hC.image_of_continuousOn (hc.mono hCN)).isClosed
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ q '' N
  · obtain ⟨z, hz, rfl⟩ := hx
    have h1 : ContinuousAt (Manifold.implantOn q N h ∘ N.domRestrict q) ⟨z, hz⟩ := by
      have h2 : Manifold.implantOn q N h ∘ N.domRestrict q = fun w : N => q (h w) :=
        funext fun w => Manifold.implantOn_apply hinj h w.2
      rw [h2]
      exact ContinuousAt.comp (hc.continuousAt (hN.mem_nhds (hmaps hz)))
        (hh.comp continuous_subtype_val).continuousAt
    exact hq.continuousAt_iff.1 h1
  · refine continuousAt_id.congr ?_
    filter_upwards [hCc.isOpen_compl.mem_nhds fun h => hx (image_mono hCN h)] with y hy
    exact (Manifold.implantOn_of_notMem_image hinj hfix hy).symm

/-- A compactly supported homeomorphism of an open set, read through an open embedding. -/
theorem exists_homeomorph_implant {q : E → X} {N C : Set E} (hN : IsOpen N)
    (hq : IsOpenEmbedding (N.domRestrict q)) (hC : IsCompact C) (hCN : C ⊆ N) (h : E ≃ₜ E)
    (hfix : ∀ z ∉ C, h z = z) :
    ∃ φ : X ≃ₜ X, (∀ z ∈ N, φ (q z) = q (h z)) ∧ ∀ x ∉ q '' C, φ x = x := by
  have hinj : InjOn q N := injOn_iff_injective.2 hq.injective
  have hfix' : ∀ z ∉ C, h.symm z = z := fun z hz => h.symm_apply_eq.2 (hfix z hz).symm
  have hmaps : ∀ g : E ≃ₜ E, (∀ z ∉ C, g z = z) → MapsTo g N N := fun g hg z hz => by
    by_contra hc
    exact hc (by rwa [g.injective (hg _ fun h' => hc (hCN h'))])
  have hinv : ∀ g : E ≃ₜ E, (∀ z ∉ C, g z = z) →
      LeftInverse (Manifold.implantOn q N g.symm) (Manifold.implantOn q N g) := fun g hg x => by
    by_cases hx : x ∈ q '' N
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [Manifold.implantOn_apply hinj _ hz, Manifold.implantOn_apply hinj _ (hmaps g hg hz),
        g.symm_apply_apply]
    · rw [Manifold.implantOn_of_notMem _ hx, Manifold.implantOn_of_notMem _ hx]
  refine ⟨⟨⟨Manifold.implantOn q N h, Manifold.implantOn q N h.symm, hinv h hfix, hinv h.symm hfix'⟩,
    continuous_implantOn hN hq hC hCN h.continuous hfix (hmaps h hfix),
    continuous_implantOn hN hq hC hCN h.symm.continuous hfix' (hmaps h.symm hfix')⟩,
    fun z hz => Manifold.implantOn_apply hinj _ hz,
    fun x hx => Manifold.implantOn_of_notMem_image hinj hfix hx⟩

/-- **Simultaneous topological Whitney moves.** Open embeddings with disjoint images of
neighbourhoods of the standard disc which read `A` and `B` as the two sheets give a homeomorphism,
supported in a compact subset of the images, after which `B` meets `A` in the former common
points other than the corners of the discs. -/
theorem exists_homeomorph_whitneyMove {ι : Type*} [Finite ι] {A B : Set X}
    {q : ι → ℂ × ℂ → X} {N : ι → Set (ℂ × ℂ)} (hN : ∀ i, IsOpen (N i))
    (hD : ∀ i, whitneyDisc ×ˢ ({0} : Set ℂ) ⊆ N i)
    (hq : ∀ i, IsOpenEmbedding ((N i).domRestrict (q i)))
    (hA : ∀ i, ∀ z ∈ N i, (q i z ∈ A ↔ z ∈ sheet))
    (hB : ∀ i, ∀ z ∈ N i, (q i z ∈ B ↔ z ∈ sheet'))
    (hdisj : Pairwise (Disjoint on fun i => q i '' N i)) :
    ∃ φ : X ≃ₜ X, (∃ K, IsCompact K ∧ K ⊆ (⋃ i, q i '' N i) ∧ ∀ x ∉ K, φ x = x) ∧
      A ∩ φ '' B = (A ∩ B) \ ⋃ i, q i '' {((-1 : ℂ), (0 : ℂ)), ((1 : ℂ), (0 : ℂ))} := by
  classical
  choose C Θ hC hCN hΘ h0 hadd hfix hmove using
    fun i => DiscEmbedding.exists_whitneyMove (hN i) (hD i)
  let h : ι → ℂ × ℂ ≃ₜ ℂ × ℂ := fun i =>
    ⟨⟨Θ i 1, Θ i (-1), fun z => by rw [← hadd i, neg_add_cancel, h0 i],
      fun z => by rw [← hadd i, add_neg_cancel, h0 i]⟩,
      (hΘ i).continuous.comp (Continuous.prodMk_right 1),
      (hΘ i).continuous.comp (Continuous.prodMk_right (-1))⟩
  have hhmem : ∀ i, ∀ z ∈ N i, h i z ∈ N i := fun i z hz => by
    by_contra hc
    exact hc ((show h i z = z from (h i).injective (hfix i 1 _ fun h' => hc (hCN i h'))).symm ▸ hz)
  choose f hf hffix using fun i =>
    exists_homeomorph_implant (hN i) (hq i) (hC i) (hCN i) (h i) (hfix i 1)
  have hother : ∀ i j, i ≠ j → ∀ z ∈ N i, f j (q i z) = q i z := fun i j hij z hz =>
    hffix j _ fun h' => disjoint_left.1 (hdisj hij) (mem_image_of_mem _ hz)
      (image_mono (hCN j) h')
  cases nonempty_fintype ι
  obtain ⟨φ, hφ, hφfix⟩ : ∃ φ : X ≃ₜ X, (∀ i, ∀ z ∈ N i, φ (q i z) = q i (h i z)) ∧
      ∀ x, x ∉ (⋃ i, q i '' C i) → φ x = x := by
    suffices ∀ s : Finset ι, ∃ φ : X ≃ₜ X,
        (∀ i ∈ s, ∀ z ∈ N i, φ (q i z) = q i (h i z)) ∧
        (∀ i ∉ s, ∀ z ∈ N i, φ (q i z) = q i z) ∧
        ∀ x, x ∉ (⋃ i, q i '' C i) → φ x = x by
      obtain ⟨φ, h1, -, h3⟩ := this Finset.univ
      exact ⟨φ, fun i => h1 i (Finset.mem_univ i), h3⟩
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨Homeomorph.refl X, by simp, fun i _ z _ => rfl, fun x _ => rfl⟩
    | @insert j s hj ih =>
      obtain ⟨φ, h1, h2, h3⟩ := ih
      refine ⟨φ.trans (f j), fun i hi z hz => ?_, fun i hi z hz => ?_, fun x hx => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [Homeomorph.trans_apply, h2 i hj z hz, hf i z hz]
        · rw [Homeomorph.trans_apply, h1 i hi z hz,
            hother i j (fun e => hj (e ▸ hi)) _ (hhmem i z hz)]
      · rw [Homeomorph.trans_apply, h2 i (fun h' => hi (Finset.mem_insert_of_mem h')) z hz,
          hother i j (fun e => hi (e ▸ Finset.mem_insert_self j s)) z hz]
      · rw [Homeomorph.trans_apply, h3 x hx, hffix j x fun h' => hx (mem_iUnion.2 ⟨j, h'⟩)]
  refine ⟨φ, ⟨_, isCompact_iUnion fun i => (hC i).image_of_continuousOn
    ((continuousOn_iff_continuous_domRestrict.2 (hq i).continuous).mono (hCN i)),
    iUnion_mono fun i => image_mono (hCN i), hφfix⟩, ?_⟩
  have hcorner : ({((-1 : ℂ), (0 : ℂ)), ((1 : ℂ), (0 : ℂ))} : Set (ℂ × ℂ)) = sheet ∩ sheet' :=
    DiscEmbedding.sheet_inter_sheet'.symm
  have hmemN : ∀ i, ({((-1 : ℂ), (0 : ℂ)), ((1 : ℂ), (0 : ℂ))} : Set (ℂ × ℂ)) ⊆ N i := by
    rintro i z (rfl | rfl) <;> exact hD i ⟨by simp [whitneyDisc], rfl⟩
  have hfree : ∀ x, (∀ i, x ∉ q i '' N i) → φ x = x := fun x hx => hφfix x fun h' => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    exact hx i (image_mono (hCN i) hi)
  ext x
  constructor
  · rintro ⟨hxA, b, hbB, rfl⟩
    have hb : ∀ i, b ∉ q i '' N i := by
      rintro i ⟨z, hz, rfl⟩
      rw [hφ i z hz] at hxA
      exact disjoint_left.1 (hmove i) (mem_image_of_mem _ ((hB i z hz).1 hbB))
        ((hA i _ (hhmem i z hz)).1 hxA)
    rw [hfree b hb] at hxA ⊢
    refine ⟨⟨hxA, hbB⟩, fun h' => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    exact hb i (image_mono (hmemN i) hi)
  · rintro ⟨⟨hxA, hxB⟩, hx⟩
    refine ⟨hxA, x, hxB, hfree x ?_⟩
    rintro i ⟨z, hz, rfl⟩
    refine hx (mem_iUnion.2 ⟨i, z, ?_, rfl⟩)
    rw [hcorner]
    exact ⟨(hA i z hz).1 hxA, (hB i z hz).1 hxB⟩

end SimplyConnectedFour
