/-
A gradient-like field with one height of the saddles on each side gives an admissible diagram.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition
import Canon.Lemmas.Sutured.AdmissibleIsotopy
import Canon.Lemmas.Sutured.DiagramOfField.Assembly
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram

/-!
# Admissible diagrams from gradient-like fields

A gradient-like field whose saddles of index one are at one negative height and those of index
two at one positive height gives a balanced diagram once the upper circles are translated into
general position, and then, after a further isotopy, an admissible one.

## Main results

* `Sutured.exists_transversalIsotopy_of_disjoint`: circles are made transversal to others off a
  closed set.
* `Sutured.exists_transversalIsotopy`: circles are made transversal to others by an isotopy.
* `Sutured.BalancedDiagram.range_zeros`: a diagram has the zeros of its field.
* `Sutured.IsGradientLike.exists_balancedDiagram_of_heights`: the diagram, keeping given lower
  circles off given upper ones.
* `Sutured.IsGradientLike.exists_admissibleDiagram`: the admissible diagram.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function
open FloerAnalysis FloerAnalysis.Isotopy

noncomputable section

namespace Sutured

/-- Disjoint circles on a surface that miss a closed set with relatively compact complement are
carried by an isotopy that fixes the set to circles that cross finitely many given ones
transversally. -/
theorem exists_transversalIsotopy_of_disjoint {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [SigmaCompactSpace S] {κ : Type*} [Finite κ] {m : ℕ}
    {A : Fin m → Circle → S} {B : κ → Circle → S}
    (hA : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A i))
    (hB : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B j))
    (hBd : Pairwise fun i j => Disjoint (range (B i)) (range (B j)))
    {K L : Set S} (hK : IsClosed K) (hL : IsCompact L) (hKL : Kᶜ ⊆ L)
    (hBK : ∀ j, Disjoint (range (B j)) K) :
    ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) K, ∀ i j s t,
      A i s = (Φ.map 1 ∘ B j) t →
        (conj (HeegaardFloer.velocity (A i) s) *
          HeegaardFloer.velocity (Φ.map 1 ∘ B j) t).im ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨c', -, hc', -, -, hiso, htr, -, -, -, -⟩ :=
    MOV.exists_transverse_translate (c := B ∘ e.symm) (fun k => hB _)
      (fun k l hkl => hBd (e.symm.injective.ne hkl)) hK (fun k => hBK _) (b := A)
      fun i => (hA i).contMDiff
  obtain ⟨D, hD, hD', hD0, hDfix, hDrange⟩ :=
    BP.exists_diffeotopy_of_isSmoothCircleIsotopy (avoid := K) hK hL hKL hiso
  refine ⟨⟨D, hD, hD', hD0, hDfix⟩, fun i j s t hst => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, range (c' k) = range (D 1 ∘ B j) := by
    obtain ⟨k, hk⟩ := hDrange.subset (mem_range_self (e j))
    exact ⟨k, hk.trans (by simp [range_comp])⟩
  have hswap : ∀ x y : ℂ, (conj x * y).im = -(conj y * x).im := fun x y => by
    simp [Complex.mul_im]
    ring
  exact HS.transverse_of_range_eq (hA i) (hc' k) ((hB j).diffeomorph_comp (D 1)) hk.symm
    (fun s t h => by
      rw [hswap]
      exact neg_ne_zero.2 (htr k i t s h.symm)) hst

/-- Disjoint circles on a surface are carried by an isotopy of compact support to circles that
cross finitely many given ones transversally, and the circles outside a set `Q` still miss the
given circles of a set `P` if they missed them before: they are moved by an isotopy that fixes
those.  A given closed set off the circles is fixed. -/
theorem exists_transversalIsotopy {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [SigmaCompactSpace S] {n m : ℕ} {A : Fin m → Circle → S}
    {B : Fin n → Circle → S}
    (hA : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A i))
    (hB : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B j))
    (hBd : Pairwise fun i j => Disjoint (range (B i)) (range (B j)))
    (P : Set (Fin m)) (Q : Set (Fin n))
    (hPQ : ∀ i ∈ P, ∀ j ∉ Q, Disjoint (range (A i)) (range (B j)))
    {K : Set S} (hK : IsClosed K) (hBK : ∀ j, Disjoint (range (B j)) K) :
    ∃ L : Set S, IsCompact L ∧ ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (K ∪ Lᶜ), (∀ i j s t,
      A i s = (Φ.map 1 ∘ B j) t →
        (conj (HeegaardFloer.velocity (A i) s) *
          HeegaardFloer.velocity (Φ.map 1 ∘ B j) t).im ≠ 0) ∧
      (∀ i ∈ P, ∀ j ∉ Q, Disjoint (range (A i)) (range (Φ.map 1 ∘ B j))) ∧
      ∃ Φ₁ : AmbientIsotopy 𝓘(ℝ, ℂ) (K ∪ Lᶜ), (∀ i ∈ P, ∀ x ∈ range (A i), Φ₁.map 1 x = x) ∧
        ∀ j ∉ Q, Φ.map 1 ∘ B j = Φ₁.map 1 ∘ B j := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨L, hL, hBL⟩ := exists_compact_superset
    (isCompact_iUnion fun j => isCompact_range (hB j).isEmbedding.continuous)
  have hBL' : ∀ j, range (B j) ⊆ interior L := fun j => (subset_iUnion _ j).trans hBL
  have hcA : ∀ i, IsClosed (range (A i)) := fun i =>
    (isCompact_range (hA i).isEmbedding.continuous).isClosed
  have hcB : ∀ {C : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ C →
      IsClosed (range C) := fun hC => (isCompact_range hC.isEmbedding.continuous).isClosed
  -- the circles outside `Q`, off the circles of `P` and those of `Q`
  set K₁ : Set S := (K ∪ (interior L)ᶜ) ∪ ((⋃ i ∈ P, range (A i)) ∪ ⋃ j ∈ Q, range (B j))
  have hK₁ : IsClosed K₁ := (hK.union isOpen_interior.isClosed_compl).union
    ((P.toFinite.isClosed_biUnion fun i _ => hcA i).union
      (Q.toFinite.isClosed_biUnion fun j _ => hcB (hB j)))
  obtain ⟨Φ₁, hΦ₁⟩ := exists_transversalIsotopy_of_disjoint (B := fun j : ↥Qᶜ => B j) hA
    (fun j => hB _) (fun i j hij => hBd (Subtype.val_injective.ne hij)) hK₁ hL
    (fun x hx => interior_subset (not_not.1 fun h => hx (Or.inl (Or.inr h)))) fun j => by
      refine disjoint_left.2 fun x hx hxK => ?_
      rcases hxK with (h | h) | h | h
      · exact disjoint_left.1 (hBK _) hx h
      · exact h (hBL' _ hx)
      · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hPQ i hi _ j.2) h hx
      · obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hBd fun e => j.2 (by rwa [← e])) h hx
  have hfix₁ : ∀ j ∈ Q, ∀ x ∈ range (B j), Φ₁.map 1 x = x := fun j hj x hx =>
    Φ₁.map_eq_self 1 x (Or.inr (Or.inr (mem_biUnion hj hx)))
  -- then those of `Q`, off the moved ones
  set K₂ : Set S := (K ∪ (interior L)ᶜ) ∪ ⋃ j ∈ Qᶜ, range (Φ₁.map 1 ∘ B j)
  have hK₂ : IsClosed K₂ := (hK.union isOpen_interior.isClosed_compl).union
    (Qᶜ.toFinite.isClosed_biUnion fun j _ => hcB ((hB j).diffeomorph_comp (Φ₁.map 1)))
  obtain ⟨Φ₂, hΦ₂⟩ := exists_transversalIsotopy_of_disjoint (B := fun j : ↥Q => B j) hA
    (fun j => hB _) (fun i j hij => hBd (Subtype.val_injective.ne hij)) hK₂ hL
    (fun x hx => interior_subset (not_not.1 fun h => hx (Or.inl (Or.inr h)))) fun j => by
      refine disjoint_left.2 fun x hx hxK => ?_
      rcases hxK with (h | h) | h
      · exact disjoint_left.1 (hBK _) hx h
      · exact h (hBL' _ hx)
      · obtain ⟨k, hk, t, ht⟩ := mem_iUnion₂.1 h
        have := (Φ₁.map 1).injective (ht.trans (hfix₁ j j.2 x hx).symm)
        exact disjoint_left.1 (hBd fun e => hk (by rw [e]; exact j.2)) ⟨t, this⟩ hx
  have hKL : ∀ C, K ∪ Lᶜ ⊆ (K ∪ (interior L)ᶜ) ∪ C := fun C =>
    (union_subset_union_right _ (compl_subset_compl.2 interior_subset)).trans subset_union_left
  obtain ⟨Φ, hΦ⟩ := AmbientIsotopy.exists_trans (P := K ∪ Lᶜ) (hKL _)
    (Φ₁.restrict (hKL _)) Φ₂
  have hmap : ∀ x, Φ.map 1 x = Φ₂.map 1 (Φ₁.map 1 x) := fun x => (hΦ x).1
  have hout : ∀ j ∉ Q, Φ.map 1 ∘ B j = Φ₁.map 1 ∘ B j := fun j hj => funext fun t => by
    rw [comp_apply, hmap]
    exact Φ₂.map_eq_self 1 _ (Or.inr (mem_biUnion (show j ∈ Qᶜ from hj) (mem_range_self t)))
  have hin : ∀ j ∈ Q, Φ.map 1 ∘ B j = Φ₂.map 1 ∘ B j := fun j hj => funext fun t => by
    rw [comp_apply, hmap, hfix₁ j hj _ (mem_range_self t), comp_apply]
  refine ⟨L, hL, Φ, fun i j s t hst => ?_, fun i hi j hj => ?_, Φ₁.restrict (hKL _),
    fun i hi x hx => Φ₁.map_eq_self 1 x (Or.inr (Or.inl (mem_biUnion hi hx))), hout⟩
  · by_cases hj : j ∈ Q
    · rw [hin j hj] at hst ⊢
      exact hΦ₂ i ⟨j, hj⟩ s t hst
    · rw [hout j hj] at hst ⊢
      exact hΦ₁ i ⟨j, hj⟩ s t hst
  · rw [hout j hj]
    refine disjoint_left.2 fun x hxA hxB => ?_
    obtain ⟨t, rfl⟩ := hxB
    refine disjoint_left.1 (hPQ i hi j hj) hxA ⟨t, (Φ₁.map 1).injective ?_⟩
    exact (Φ₁.map_eq_self 1 _ (Or.inr (Or.inl (mem_biUnion hi hxA)))).symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ}
  {a b : Fin d → M}

/-- A diagram with the field and height of a gradient-like field has its zeros. -/
theorem BalancedDiagram.range_zeros (D : BalancedDiagram γ)
    (hgl : IsGradientLike γ w f a b) (hw : D.field = w) (hf : D.height = f) :
    range D.lowerZero = range a ∧ range D.upperZero = range b := by
  obtain ⟨-, -, -, hzero, hlz, huz, -, -, -⟩ := hgl
  obtain ⟨-, -, -, hzero', hlz', huz', -, -, -⟩ := D.isGradientLike
  rw [hw] at hzero'
  rw [hf] at hlz' huz'
  have hun : range D.lowerZero ∪ range D.upperZero = range a ∪ range b :=
    Set.ext fun q => (hzero' q).symm.trans (hzero q)
  constructor <;> refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨i, rfl⟩
  · refine (hun.subset (Or.inl (mem_range_self i))).resolve_right ?_
    rintro ⟨j, hj⟩
    exact (lt_asymm (hlz' i).2) (hj ▸ (huz j).2)
  · refine (hun.superset (Or.inl (mem_range_self i))).resolve_right ?_
    rintro ⟨j, hj⟩
    exact (lt_asymm (hlz i).2) (hj ▸ (huz' j).2)
  · refine (hun.subset (Or.inr (mem_range_self i))).resolve_left ?_
    rintro ⟨j, hj⟩
    exact (lt_asymm (hlz j).2) (hj ▸ (huz' i).2)
  · refine (hun.superset (Or.inr (mem_range_self i))).resolve_left ?_
    rintro ⟨j, hj⟩
    exact (lt_asymm (hlz' j).2) (hj ▸ (huz i).2)

/-- **A gradient-like field with one height of the saddles on each side gives a diagram.**  If the
lower traces of the zeros in a set miss the upper traces of the zeros outside it, the circles of
the diagram do the same. -/
theorem IsGradientLike.exists_balancedDiagram_of_heights (hgl : IsGradientLike γ w f a b)
    (hT : γ.tori = ∅)
    (hγ : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    {α β : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 0) (hβ : β ∈ Ioo (0 : ℝ) 1) (hlow : ∀ i, f (a i) = α)
    (hup : ∀ j, f (b j) = β) (Z : Set M)
    (hZ : ∀ i j, a i ∈ Z → b j ∉ Z → Disjoint (ascendingTrace w f (a i))
      (ascendingTrace (fun q => -w q) (fun q => -f q) (b j))) :
    ∃ D : BalancedDiagram γ, D.size = d ∧ D.height = f ∧
      range D.lowerZero = range a ∧ range D.upperZero = range b ∧
      ∀ i j, D.lowerZero i ∈ Z → D.upperZero j ∉ Z →
        Disjoint (range (D.lower i)) (range (D.upper j)) := by
  obtain ⟨cs, hR, hι, hdι, hfr, hπ, hA, hB⟩ := hgl.exists_levelCircles hT hα hβ hlow hup
  choose A hAe hAr using hA
  choose B hBe hBr using hB
  let S : Type := {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0}
  let ι : S → M := Subtype.val
  have hιe : Topology.IsEmbedding ι := Topology.IsEmbedding.subtypeVal
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : SecondCountableTopology S :=
    Topology.IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  obtain ⟨v, Θ, h, -, -, -, htB⟩ := hgl.exists_saddleFlow hT hα hβ hlow hup
  have hBd : Pairwise fun i j => Disjoint (range (B i)) (range (B j)) := fun i j hij =>
    disjoint_left.2 fun x hi hj => hij <| hgl.2.2.1.2.1 <| tendsto_nhds_unique
      ((htB i).subset ((hBr i).subset (range_comp ι (B i) ▸ mem_image_of_mem ι hi))).2.2
      ((htB j).subset ((hBr j).subset (range_comp ι (B j) ▸ mem_image_of_mem ι hj))).2.2
  have hABd : ∀ i ∈ a ⁻¹' Z, ∀ j ∉ b ⁻¹' Z, Disjoint (range (A i)) (range (B j)) :=
    fun i hi j hj => disjoint_left.2 fun x hA hB => disjoint_left.1 (hZ i j hi hj)
      ((hAr i).subset (range_comp ι (A i) ▸ mem_image_of_mem ι hA))
      ((hBr j).subset (range_comp ι (B j) ▸ mem_image_of_mem ι hB))
  obtain ⟨L, hL, Φ', hcr, hsep, -⟩ := exists_transversalIsotopy hAe hBe hBd (a ⁻¹' Z) (b ⁻¹' Z)
    hABd isClosed_empty fun _ => disjoint_empty _
  let Φ : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ := Φ'.restrict subset_union_right
  obtain ⟨w', hgl', hbelow, hAw, hBw⟩ := hgl.exists_push hT
    (fun _ hq => hgl.abs_lt_one_of_zero hq) hι hιe Subtype.range_coe hπ hL Φ
  obtain ⟨D, hD, hDw, hDf⟩ := hgl'.exists_balancedDiagram_of_circles hT hγ hα hβ hlow hup hιe hι hdι
    Subtype.range_coe (fun z => by rw [hbelow _ z.2.2.le]; exact hfr z) hAe
    (fun j => (hBe j).diffeomorph_comp (Φ.map 1)) (fun i => (hAr i).trans (hAw i).symm)
    (fun j => by
      rw [hBw j, ← hBr j, range_comp, range_comp ι, preimage_image_eq _ hιe.injective,
        range_comp (Φ.map 1)])
    hcr
  obtain ⟨hla, hub⟩ := D.range_zeros hgl' hDw hDf
  refine ⟨D, hD, hDf, hla, hub, fun i j hi hj => disjoint_left.2 fun x hxi hxj => ?_⟩
  obtain ⟨k, hk⟩ : D.lowerZero i ∈ range a := hla ▸ mem_range_self i
  obtain ⟨l, hl⟩ : D.upperZero j ∈ range b := hub ▸ mem_range_self j
  have h1 : D.inclusion x ∈ ascendingTrace w' f (a k) := by
    obtain ⟨hx, c, hc⟩ := (D.range_lower i).subset (mem_image_of_mem _ hxi)
    rw [D.range_inclusion, hDf] at hx
    rw [hk]
    exact ⟨hx.1, hx.2, c, hDw ▸ hc⟩
  have h2 : D.inclusion x ∈ ascendingTrace (fun q => -w' q) (fun q => -f q) (b l) := by
    obtain ⟨hx, c, hc⟩ := (D.range_upper j).subset (mem_image_of_mem _ hxj)
    rw [D.range_inclusion, hDf] at hx
    rw [hl]
    exact mem_ascendingTrace_neg.2 ⟨hx.1, hx.2, c, hDw ▸ hc⟩
  rw [hAw k, ← hAr k] at h1
  rw [hBw l, ← hBr l, range_comp ι (B l), preimage_image_eq _ hιe.injective,
    ← range_comp (Φ.map 1)] at h2
  obtain ⟨s, hs⟩ := h1
  obtain ⟨y, hy, hyx⟩ := h2
  exact disjoint_left.1 (hsep k (show a k ∈ Z from hk ▸ hi) l (show b l ∉ Z from hl ▸ hj))
    (⟨s, hιe.injective (hs.trans hyx.symm)⟩ : y ∈ range (A k)) hy

/-- **A gradient-like field with one height of the saddles on each side gives an admissible
diagram.** -/
theorem IsGradientLike.exists_admissibleDiagram (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅)
    (hγ : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    {α β : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 0) (hβ : β ∈ Ioo (0 : ℝ) 1) (hlow : ∀ i, f (a i) = α)
    (hup : ∀ j, f (b j) = β) :
    ∃ D : BalancedDiagram γ, D.size = d ∧ D.IsAdmissible := by
  obtain ⟨D, hD, -⟩ := hgl.exists_balancedDiagram_of_heights hT hγ hα hβ hlow hup ∅
    fun _ _ h => h.elim
  obtain ⟨L, hL, Φ, hcr, -, hadm⟩ := D.exists_admissible_isotopy
  obtain ⟨E, -, hE, -, -, -, hEa⟩ := D.exists_isotoped_upper hL Φ hcr
  exact ⟨E, hE.trans hD, hEa hadm⟩

end Sutured
