/-
Isotopies of one surface act on every diagram with the same surface.
-/
import Canon.Lemmas.FloerAnalysis.ISO.AmbientTransfer
import Canon.Lemmas.Sutured.AdmissibleIsotopy

/-!
# Isotopies and the diagrams of one surface

Two balanced diagrams with the same surface in the manifold differ by a diffeomorphism of their
Riemann surfaces, along which isotopies and admissibility pass.  So an isotopy of the first
surface that puts given images of the circles of the second diagram in admissible position gives
an admissible diagram isotopic to the second.

## Main results

* `Sutured.BalancedDiagram.image_reachingPoints`: an isotopy of compact support keeps the
  components that reach the boundary.
* `Sutured.BalancedDiagram.exists_isotoped_of_range_eq`: the diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open Manifold3 (circleSet IsAdmissibleDiagram IsCircleHandleslide circleSet_comp)
open HeegaardFloer.CurveFamily (Crosses)

noncomputable section

namespace Sutured

section General

variable {X : Type*} [TopologicalSpace X] {S b : Set X} {m n : ℕ}

/-- Admissibility sees the two families through their points only. -/
theorem isAdmissibleDiagram_congr {α β : Fin n → Circle → X} {α' β' : Fin m → Circle → X}
    (hA : circleSet α' = circleSet α) (hB : circleSet β' = circleSet β)
    (h : IsAdmissibleDiagram S α β b) : IsAdmissibleDiagram S α' β' b := by
  intro φ hφ h0
  rw [hA, hB] at hφ h0 ⊢
  exact h φ hφ h0

omit [TopologicalSpace X] in
/-- Renumbered families with the same circles have the same points. -/
theorem circleSet_eq_of_equiv {α : Fin n → Circle → X} {α' : Fin m → Circle → X}
    (e : Fin m ≃ Fin n) (h : ∀ i, range (α' i) = range (α (e i))) :
    circleSet α' = circleSet α := by
  simp only [circleSet, h]
  exact e.surjective.iUnion_comp fun i => range (α i)

/-- A handleslide sees the circles through their images, however they are numbered. -/
theorem isCircleHandleslide_congr {c c' : Fin n → Circle → X} {d d' : Fin m → Circle → X}
    (e : Fin m ≃ Fin n) (hd : ∀ i, range (d i) = range (c (e i)))
    (hd' : ∀ i, range (d' i) = range (c' (e i))) (h : IsCircleHandleslide S b c c') :
    IsCircleHandleslide S b d d' := by
  obtain ⟨i, j, hij, h1, P, hP, hr, hdis, he⟩ := h
  refine ⟨e.symm i, e.symm j, e.symm.injective.ne hij, fun l hl => ?_, P, hP, hr,
    fun l hli hlj => ?_, ?_⟩
  · rw [hd, hd']
    exact h1 _ fun h => hl (by simp [← h])
  · rw [hd]
    exact hdis _ (fun h => hli (by simp [← h])) fun h => hlj (by simp [← h])
  · simpa [hd, hd'] using he

/-- A homeomorphism of an embedded surface carries handleslides to handleslides. -/
theorem isCircleHandleslide_image {Y : Type*} [TopologicalSpace Y] {ι : Y → X}
    (hι : Topology.IsEmbedding ι) (ψ : Y ≃ₜ Y) {c c' : Fin n → Circle → Y}
    (h : IsCircleHandleslide (range ι) ∅ (fun i => ι ∘ c i) fun i => ι ∘ c' i) :
    IsCircleHandleslide (range ι) ∅ (fun i => ι ∘ ψ ∘ c i) fun i => ι ∘ ψ ∘ c' i := by
  obtain ⟨i, j, hij, h1, P, hP, hr, hdis, he⟩ := h
  have hPr : ∀ z, P z ∈ range ι := fun z => (hr (mem_range_self z)).1
  set P₀ : C(Manifold3.discWithHoles 2, Y) :=
    ⟨fun z => hι.toHomeomorph.symm ⟨P z, hPr z⟩,
      hι.toHomeomorph.symm.continuous.comp (P.continuous.subtype_mk hPr)⟩
  have hP₀ : ∀ z, ι (P₀ z) = P z := fun z =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨P z, hPr z⟩)
  have hPe : Topology.IsEmbedding P₀ := hι.of_comp_iff.1
    (show Topology.IsEmbedding (ι ∘ P₀) by rwa [show ι ∘ P₀ = P from funext hP₀])
  have hrng : ∀ f : Circle → Y, range (ι ∘ ψ ∘ f) = ι '' (ψ '' range f) := fun f => by
    rw [range_comp, range_comp]
  have hinj : ∀ {A : Set Y} {f : Circle → Y}, ι '' A = range (ι ∘ f) → A = range f :=
    fun {A f} h => hι.injective.image_injective (h.trans (range_comp ι f))
  refine ⟨i, j, hij, fun l hl => ?_,
    ⟨fun z => ι (ψ (P₀ z)), hι.continuous.comp (ψ.continuous.comp P₀.continuous)⟩,
    hι.comp (ψ.isEmbedding.comp hPe), ?_, fun l hli hlj => ?_, ?_⟩
  · rw [hrng, hrng, hinj ((range_comp ι (c' l)).symm.trans (h1 l hl))]
  · rintro _ ⟨z, rfl⟩
    exact ⟨mem_range_self _, notMem_empty _⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨u, hu⟩
    exact disjoint_left.1 (hdis l hli hlj) ⟨z, rfl⟩
      ⟨u, (congrArg ι (ψ.injective (hι.injective hu))).trans (hP₀ z)⟩
  · have himg : ∀ A : Set (Manifold3.discWithHoles 2),
        (fun z => ι (ψ (P₀ z))) '' A = ι '' (ψ '' (P₀ '' A)) := fun A => by
      simp only [image_image]
    have hP' : ∀ A : Set (Manifold3.discWithHoles 2), P '' A = ι '' (P₀ '' A) := fun A => by
      simp only [image_image, hP₀]
    simp only [hP', range_comp] at he
    simp only [ContinuousMap.coe_mk, himg, hrng]
    have := congrArg (Set.image fun A => ι '' (ψ '' (ι ⁻¹' A))) he
    simpa [image_insert_eq, hι.injective.preimage_image] using this

end General

/-- Crossing sees the circles through their images only. -/
theorem crosses_of_range_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [SigmaCompactSpace S] {m n : ℕ} {a b : Fin n → Circle → S} {a' b' : Fin m → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (ha' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a' i))
    (hb' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' i))
    (e : Fin m → Fin n) (hra : ∀ i, range (a' i) = range (a (e i)))
    (hrb : ∀ i, range (b' i) = range (b (e i))) (h : Crosses a b) : Crosses a' b' := by
  have hswap : ∀ x y : ℂ, ((starRingEnd ℂ) x * y).im = -((starRingEnd ℂ) y * x).im := fun x y => by
    simp [Complex.mul_im]
    ring
  intro i j s t hst
  refine FloerAnalysis.HS.transverse_of_range_eq (ha' i) (hb (e j)) (hb' j) (hrb j)
    (fun s t hst' => ?_) hst
  rw [hswap, neg_ne_zero]
  refine FloerAnalysis.HS.transverse_of_range_eq (hb (e j)) (ha (e i)) (ha' i) (hra i)
    (fun s t hst'' => ?_) hst'.symm
  rw [hswap, neg_ne_zero]
  exact h _ _ _ _ hst''.symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace BalancedDiagram

/-- An isotopy of compact support keeps the components that reach the boundary. -/
theorem image_reachingPoints (D : BalancedDiagram γ) {L : Set D.Surface} (hL : IsCompact L)
    (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) (A : Set D.Surface) :
    Φ.map 1 '' D.reachingPoints A = D.reachingPoints (Φ.map 1 '' A) := by
  have key : ∀ (Ψ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) (B : Set D.Surface),
      Ψ.map 1 '' D.reachingPoints B ⊆ D.reachingPoints (Ψ.map 1 '' B) := by
    rintro Ψ B _ ⟨z, ⟨hz, q, hq, hqb⟩, rfl⟩
    refine ⟨fun h => hz ((Ψ.map 1).injective.mem_set_image.1 h), q,
      mem_closure_iff.2 fun U hU hqU => ?_, hqb⟩
    have hqL : q ∉ D.inclusion '' L := fun ⟨x, _, hx⟩ =>
      ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1
        (hx ▸ (D.range_inclusion.subset (mem_range_self x)).1) hqb
    obtain ⟨_, ⟨hyU, hyL⟩, y, hy, rfl⟩ := mem_closure_iff.1 hq _
      (hU.inter (hL.image D.isEmbedding.continuous).isClosed.isOpen_compl) ⟨hqU, hqL⟩
    refine ⟨_, hyU, y, ?_, rfl⟩
    rw [show (Ψ.map 1 '' B)ᶜ = Ψ.map 1 '' Bᶜ from (image_compl_eq (Ψ.map 1).bijective).symm]
    exact ((Ψ.map 1).toHomeomorph.image_connectedComponentIn hz).subset
      ⟨y, hy, Ψ.map_eq_self 1 y fun h => hyL (mem_image_of_mem _ h)⟩
  refine Subset.antisymm (key Φ A) fun x hx => ⟨Φ.inv.map 1 x, ?_, (Φ.map 1).apply_symm_apply x⟩
  have h := key Φ.inv _ ⟨x, hx, rfl⟩
  rwa [image_image, image_congr (fun a _ => Φ.inv_map 1 a), image_id'] at h

/-- A homeomorphism of the surfaces over the manifold keeps the components that reach the
boundary. -/
theorem image_reachingPoints_of_inclusion {D D' : BalancedDiagram γ}
    (e : D.Surface ≃ₜ D'.Surface) (he : ∀ x, D'.inclusion (e x) = D.inclusion x)
    (A : Set D.Surface) : e '' D.reachingPoints A = D'.reachingPoints (e '' A) := by
  have hA : (e '' A)ᶜ = e '' Aᶜ := (e.image_compl A).symm
  have key : ∀ x, x ∉ A → D'.inclusion '' connectedComponentIn (e '' A)ᶜ (e x) =
      D.inclusion '' connectedComponentIn Aᶜ x := fun x hx => by
    rw [hA, ← e.image_connectedComponentIn hx, image_image]
    simp only [he]
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  refine ⟨fun ⟨hx, hr⟩ => ⟨fun h => hx (e.injective.mem_set_image.1 h), by rwa [key x hx]⟩,
    fun ⟨hx, hr⟩ => ?_⟩
  have hx' : x ∉ A := fun h => hx (mem_image_of_mem e h)
  exact ⟨hx', by rwa [key x hx'] at hr⟩

/-- **An isotopy of a surface makes the diagrams on it admissible.**  Let `D'` have the surface of
`D` and let its circles have the images of the systems `a` and `c` on it.  When an isotopy of
compact support carries `c` to circles that cross `a` and are admissible with it, there is an
admissible diagram isotopic to `D'` with the lower circles of `D'` and the moved upper ones. -/
theorem exists_isotoped_of_range_eq {D D' : BalancedDiagram γ}
    (hr : range D'.inclusion = range D.inclusion) {L : Set D.Surface} (hL : IsCompact L)
    (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) {n : ℕ} (h : D'.size = n)
    {a c : Fin n → Circle → D.Surface}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hla : ∀ i, range (D'.lowerInM i) = D.inclusion '' range (a (Fin.cast h i)))
    (hlc : ∀ i, range (D'.upperInM i) = D.inclusion '' range (c (Fin.cast h i)))
    (hcr : Crosses a fun i => Φ.map 1 ∘ c i)
    (hadm : IsAdmissibleDiagram univ a (fun i => Φ.map 1 ∘ c i)
      (D.reachingPoints (circleSet a ∪ circleSet fun i => Φ.map 1 ∘ c i))) :
    ∃ E : BalancedDiagram γ, E.IsAdmissible ∧ IsIsotopy D' E ∧
      ∃ hE : E.size = n, range E.inclusion = range D.inclusion ∧
        (∀ i, range (E.lowerInM i) = D.inclusion '' range (a (Fin.cast hE i))) ∧
        ∀ i, range (E.upperInM i) =
          D.inclusion '' (Φ.map 1 '' range (c (Fin.cast hE i))) := by
  have : T2Space D'.Surface := D'.t2Space_surface
  have : SecondCountableTopology D'.Surface := D'.secondCountableTopology_surface
  have : LocallyCompactSpace D'.Surface := ChartedSpace.locallyCompactSpace ℂ D'.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D'.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_of_range_eq D.contMDiff D'.contMDiff
    D.isEmbedding D'.isEmbedding D.injective_mfderiv D'.injective_mfderiv hr.symm
  obtain ⟨L', hL', -, Φ', hΦ'⟩ := Φ.exists_transfer D.contMDiff D'.contMDiff D.isEmbedding
    D'.isEmbedding D.injective_mfderiv D'.injective_mfderiv isOpen_univ (by rw [hr]) hL
    (subset_univ _)
  have hcomm : ∀ x, Φ'.map 1 (e x) = e (Φ.map 1 x) := fun x =>
    D'.isEmbedding.injective ((hΦ' 1 x (e x) (he x)).trans (he _).symm)
  have hl : ∀ i, range (D'.lower i) = e '' range (a (Fin.cast h i)) := fun i =>
    D'.isEmbedding.injective.image_injective (by
      rw [← range_comp, image_image, funext he]
      exact hla i)
  have hu : ∀ i, range (D'.upper i) = e '' range (c (Fin.cast h i)) := fun i =>
    D'.isEmbedding.injective.image_injective (by
      rw [← range_comp, image_image, funext he]
      exact hlc i)
  set c' := fun i => Φ.map 1 ∘ c i
  have hu' : ∀ i, range (Φ'.map 1 ∘ D'.upper i) = range (e ∘ c' (Fin.cast h i)) := fun i => by
    rw [range_comp, hu, image_image, range_comp e, show range (c' (Fin.cast h i)) =
      Φ.map 1 '' range (c (Fin.cast h i)) from range_comp _ _, image_image]
    simp only [hcomm]
  have hce : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' i) := fun i =>
    (hc i).diffeomorph_comp (Φ.map 1)
  have hcr' : Crosses D'.lower fun i => Φ'.map 1 ∘ D'.upper i :=
    crosses_of_range_eq (fun i => (ha i).diffeomorph_comp e) (fun i => (hce i).diffeomorph_comp e)
      D'.lower_isSmoothEmbedding (fun i => (D'.upper_isSmoothEmbedding i).diffeomorph_comp _)
      (Fin.cast h) (fun i => (hl i).trans (range_comp _ _).symm) hu'
      (FloerAnalysis.MOV.crosses_comp e (fun i => (ha i).contMDiff) (fun i => (hce i).contMDiff)
        hcr)
  obtain ⟨E, hiso, hE, hrE, hEl, hEu, hEadm⟩ := D'.exists_isotoped_upper hL' Φ' hcr'
  refine ⟨E, hEadm ?_, hiso, hE.trans h, hrE.trans hr, fun i => ?_, fun i => ?_⟩
  · have h1 : circleSet D'.lower = circleSet fun i => e ∘ a i :=
      circleSet_eq_of_equiv (finCongr h) fun i => (hl i).trans (range_comp _ _).symm
    have h2 : circleSet (fun i => Φ'.map 1 ∘ D'.upper i) = circleSet fun i => e ∘ c' i :=
      circleSet_eq_of_equiv (finCongr h) hu'
    refine isAdmissibleDiagram_congr h1 h2 ?_
    have h3 := hadm.image e.toHomeomorph.isEmbedding
    have hb : D'.reachingPoints (circleSet D'.lower ∪ circleSet fun i => Φ'.map 1 ∘ D'.upper i) =
        e '' D.reachingPoints (circleSet a ∪ circleSet c') := by
      rw [h1, h2, circleSet_comp, circleSet_comp, ← image_union]
      exact (image_reachingPoints_of_inclusion e.toHomeomorph he _).symm
    show IsAdmissibleDiagram univ _ _
      (D'.reachingPoints (circleSet D'.lower ∪ circleSet fun i => Φ'.map 1 ∘ D'.upper i))
    rw [hb]
    simpa [image_univ, e.surjective.range_eq] using h3
  · exact (hEl i).trans (hla (Fin.cast hE i))
  · rw [hEu, hu, image_image, image_image, image_image]
    simp only [hcomm, he]
    rfl

end BalancedDiagram

end Sutured
