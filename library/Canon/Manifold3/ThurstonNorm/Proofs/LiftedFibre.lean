/-
The lifted fibres of a class of non-zero norm are not compact.
-/
import Canon.Bridge.Proofs.Surface.DegreeOne
import Canon.Bridge.Proofs.Surface.UniversalCoverExtensor
import Canon.Manifold3.ThurstonNorm.Proofs.FibreEuler
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.LiftedLevel

/-!
# Lifted fibres

If a map turns forward along a field in a class of non-zero norm, the pieces of its fibres are
surfaces with infinite fundamental group, so their simply connected covers, the levels of the
lifted map, are not compact.

## Main result

* `Manifold3.not_isCompact_liftedLevel`
-/

open Set Topology
open scoped Manifold ContDiff Real

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}

/-- **The lifted fibres of a class of non-zero norm are not compact.** -/
theorem not_isCompact_liftedLevel (o : Manifold.Orientation (𝓡∂ 3) N) {f : C(N, Circle)}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
    {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) f x (v x))
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : ∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    (hne : thurstonNormOfHom φ ≠ 0) {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {π' : X → N} (hπ : IsCoveringMap π') (u : C(X, ℝ))
    (hu : ∀ x, Circle.exp (2 * π * u x) = f (π' x)) (k : ℤ) :
    ¬ IsCompact (u ⁻¹' {(k : ℝ)}) := by
  intro hK
  obtain ⟨d, G, n, C₀, hCo, -, hCu, hCt, -, hnorm⟩ := exists_fibre_pieces o hf hv htan hpos hφ
  obtain ⟨j⟩ := Circle.nonempty_homeomorph_fibre_of_angularSpeed_pos hf hv htan hpos (f x₀) 1
  have hGn : 2 < 2 * G + n := by
    by_contra h
    refine hne ?_
    rw [hnorm, show Surface.chiMinusOfType G n = 0 by simp [Surface.chiMinusOfType]; omega]
    simp
  -- the lifted fibre over the fibre
  set K := u ⁻¹' {(k : ℝ)}
  have hK1 : K ⊆ π' ⁻¹' (f ⁻¹' {1}) := fun x (hx : u x = k) => by
    show f (π' x) = 1
    rw [← hu x, hx]
    exact Circle.exp_eq_one.2 ⟨k, by ring⟩
  let ι : K → π' ⁻¹' (f ⁻¹' {1}) := inclusion hK1
  have hι : IsOpenEmbedding ι := ⟨IsEmbedding.inclusion hK1, by
    rw [range_inclusion]
    refine isOpen_induced_iff.2
      ⟨u ⁻¹' Ioo (k - 1) (k + 1), isOpen_Ioo.preimage u.continuous, ?_⟩
    ext ⟨x, hx⟩
    refine ⟨fun (h : u x ∈ Ioo _ _) => ?_, fun (h : u x = k) => ?_⟩
    · obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 ((hu x).trans hx)
      have hum : u x = m := by
        have := Real.pi_pos
        nlinarith
      rw [hum, mem_Ioo] at h
      have h1 : k - 1 < m := by exact_mod_cast h.1
      have h2 : m < k + 1 := by exact_mod_cast h.2
      show u x = k
      rw [hum, show m = k by omega]
    · show u x ∈ Ioo _ _
      rw [h]
      constructor <;> linarith⟩
  have : SimplyConnectedSpace K :=
    (Circle.isSimplyConnected_liftedLevel hf hv htan hpos hπ u hu k).simplyConnectedSpace
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : T2Space X := Canon.t2Space_of_isCoveringMap hπ
  let q : K → ↥(f ⁻¹' {1}) := (f ⁻¹' {1}).restrictPreimage π' ∘ ι
  have hq : IsLocalHomeomorph q :=
    (hπ.restrictPreimage _).isLocalHomeomorph.comp hι.isLocalHomeomorph
  -- it lies over one piece
  obtain ⟨y⟩ : Nonempty K := inferInstance
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hCu.ge (mem_univ (j.symm (q y))))
  set T := j '' C₀ i
  have hT : Surface.IsOfType T G n 0 := (hCt i).of_homeomorph (j.image (C₀ i))
  have hTo : IsOpen T := j.isOpenMap _ (hCo i)
  have := hT.compactSpace
  have hqT : ∀ x, q x ∈ T := fun x =>
    ((isPreconnected_range hq.continuous).subset_isClopen
      ⟨(isCompact_iff_compactSpace.2 ‹CompactSpace T›).isClosed, hTo⟩
      ⟨q y, ⟨y, rfl⟩, _, hi, j.apply_symm_apply _⟩) ⟨x, rfl⟩
  let q' : K → T := fun x => ⟨q x, hqT x⟩
  have hq' : IsLocalHomeomorph q' := IsLocalHomeomorph.of_comp
    (show IsLocalHomeomorph (Subtype.val ∘ q') from hq)
    hTo.isOpenEmbedding_subtypeVal.isLocalHomeomorph (hq.continuous.subtype_mk _)
  have := hT.t2Space
  -- a piece has infinite group
  have : Infinite (FundamentalGroup T (q' y)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hT.infinite_fundamentalGroup_of_closed (by omega) _
    · obtain ⟨e⟩ := hT.nonempty_mulEquiv_freeGroup hn (q' y)
      have : Nonempty (Fin (2 * G + n - 1)) := ⟨⟨0, by omega⟩⟩
      exact Infinite.of_injective e.symm e.symm.injective
  exact (isLocalHomeomorph_iff_isCoveringMap.1 hq').not_compactSpace_of_infinite y inferInstance

end Manifold3
