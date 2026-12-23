/-
The index along a component of a decomposing surface of a field homotopic to a non-opposite one.
-/
import Canon.Lemmas.SingularHomology.OppositeIndex
import Canon.Lemmas.Sutured.Decomposition.Outer.Coordinates
import Canon.Lemmas.Sutured.Decomposition.Outer.AdaptedTrajectory
import Canon.Lemmas.Sutured.Decomposition.Outer.SurfaceCoordinates

/-!
# Fields homotopic to a non-opposite one

Along a component of a decomposing surface let a field be joined, through fields without zeros
with the boundary condition, to one that is nowhere opposite to a positive normal.  Then its
opposite points on the component form a compact set of interior points of index zero: by the
boundary condition no opposite point of the homotopy reaches the boundary.

## Main definitions and results

* `Sutured.DecomposingSurface.normalReading`: the normal read at the foot of a point.
* `Sutured.DecomposingSurface.oppositeIndex_eq_zero_of_homotopy`: the index is zero.
-/

open Module Set Filter Bundle Manifold AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.DecomposingSurface

private abbrev firstCoord : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (S : DecomposingSurface γ)

/-- A normal along the surface read in coordinates at the foot of a point. -/
def normalReading (L : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] Fin 3 → ℝ) (ρ : M → S.Surface × ℝ)
    (ν : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))) (q : M) : Fin 3 → ℝ :=
  L (S.tube ((ρ q).1, 0)) (ν (ρ q).1)

variable {S} {x₀ : S.Surface} {NS : Set M} {ρ : M → S.Surface × ℝ}
  {L : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] Fin 3 → ℝ}
  {ν : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))}

/-- The reading of a normal is continuous, with positive first entry, when the first coordinate
along the component is the normal part. -/
theorem continuousOn_normalReading
    (hL : Manifold.IsPositiveCoordinates finrank_euclideanSpace_fin o NS L)
    (hρc : ContinuousOn ρ NS) (hρ : ∀ q ∈ NS, S.tube (ρ q) = q ∧ (ρ q).1 ∈ connectedComponent x₀)
    (hLn : ∀ x ∈ connectedComponent x₀,
      S.tube (x, 0) ∈ NS ∧ ∀ v, L (S.tube (x, 0)) v 0 = S.normalPart x v)
    (hν : S.IsPositiveNormal ν) :
    ContinuousOn (S.normalReading L ρ ν) NS ∧ ∀ q ∈ NS, 0 < S.normalReading L ρ ν q 0 :=
  ⟨hL.2.1.comp (hν.1.comp_continuousOn (continuous_fst.comp_continuousOn hρc))
    fun q hq => (hLn _ (hρ q hq).2).1, fun q hq => by
    rw [normalReading, (hLn _ (hρ q hq).2).2]
    exact hν.normalPart_pos _⟩

/-- **Homotopy invariance.**  Let `F` join, on an open set `Z` containing the component, a field
`v` that is nowhere opposite to `ν` to a field `u`, through fields without zeros with the boundary
condition.  Then the opposite points of `u` on the component form a compact set of interior points
of index zero. -/
theorem oppositeIndex_eq_zero_of_homotopy (hT : γ.tori = ∅)
    (hL : Manifold.IsPositiveCoordinates finrank_euclideanSpace_fin o NS L)
    (hρc : ContinuousOn ρ NS)
    (hρ : ∀ q ∈ NS, S.tube (ρ q) = q ∧ (ρ q).1 ∈ connectedComponent x₀)
    (hLn : ∀ x ∈ connectedComponent x₀,
      S.tube (x, 0) ∈ NS ∧ ∀ v, L (S.tube (x, 0)) v 0 = S.normalPart x v)
    (hν : S.IsPositiveNormal ν) {v u : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hv : ∀ q, γ.IsBoundaryVector q (v q))
    (hopp : ∀ x : S.Surface, ¬ SuturedManifold.IsPositiveMultiple (v (S.tube (x, 0))) (-ν x))
    {Z : Set M} (hZ : IsOpen Z) (hsurf : ∀ x ∈ connectedComponent x₀, S.tube (x, 0) ∈ Z)
    {F : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y}
    (hFc : ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
      (Icc 0 1 ×ˢ Z))
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Z, F t y ≠ 0 ∧ γ.IsBoundaryVector y (F t y))
    (hF01 : ∀ y ∈ Z, F 0 y = v y ∧ F 1 y = u y) :
    HasCompactOpposite (𝓡∂ 3) (NS ∩ (𝓡∂ 3).interior M ∩ Z) (fun q => (ρ q).2)
        (S.normalReading L ρ ν) (Outer.readField L u) (fun _ => firstCoord) ∧
      oppositeIndex finrank_euclideanSpace_fin o (NS ∩ (𝓡∂ 3).interior M ∩ Z) (fun q => (ρ q).2)
        (S.normalReading L ρ ν) (Outer.readField L u) (fun _ => firstCoord) = 0 := by
  set W := NS ∩ (𝓡∂ 3).interior M ∩ Z
  have hW : IsOpen W :=
    (hL.1.inter
      (ModelWithCorners.isOpen_interior (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp))).inter hZ
  have hWN : W ⊆ NS := fun q hq => hq.1.1
  obtain ⟨hNc, hN0⟩ := continuousOn_normalReading hL hρc hρ hLn hν
  let P : ℝ → ℝ := fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
  have hP : ∀ s, P s ∈ Icc (0 : ℝ) 1 := fun s => (projIcc 0 1 zero_le_one s).2
  have hPe : ∀ s ∈ Icc (0 : ℝ) 1, P s = s := fun s hs =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one hs)
  let U : ℝ × M → Fin 3 → ℝ := fun p => L p.2 (F (P p.1) p.2)
  have hU : ContinuousOn U (univ ×ˢ W) :=
    hL.2.1.comp (hFc.comp ((((continuous_subtype_val.comp
      (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))).comp
      continuous_fst).prodMk continuous_snd)).continuousOn fun p hp => ⟨hP _, hp.2.2⟩)
      fun p hp => hWN hp.2
  -- the points where the homotopy is a non-positive multiple of the normal
  set A : Set (ℝ × S.Surface) := Icc (0 : ℝ) 1 ×ˢ connectedComponent x₀
  let a : ℝ × S.Surface → Fin 3 → ℝ := fun z => L (S.tube (z.2, 0)) (F z.1 (S.tube (z.2, 0)))
  let n : ℝ × S.Surface → Fin 3 → ℝ := fun z => L (S.tube (z.2, 0)) (ν z.2)
  have hA : IsCompact A := isCompact_Icc.prod isClosed_connectedComponent.isCompact
  have : T2Space S.Surface :=
    (S.isDecomposingTube.2.1.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).t2Space
  have hq : Continuous fun z : ℝ × S.Surface => S.tube (z.2, 0) :=
    S.isDecomposingTube.2.1.continuous.comp (continuous_snd.prodMk continuous_const)
  have ha : ContinuousOn a A :=
    hL.2.1.comp (hFc.comp (continuous_fst.prodMk hq).continuousOn
      fun z hz => ⟨hz.1, hsurf _ hz.2⟩) fun z hz => (hLn _ hz.2).1
  have hn : ContinuousOn n A :=
    hL.2.1.comp (hν.1.comp continuous_snd).continuousOn fun z hz => (hLn _ hz.2).1
  have hn0 : ∀ z ∈ A, 0 < n z 0 := fun z hz => by
    show 0 < L _ _ 0
    rw [(hLn _ hz.2).2]
    exact hν.normalPart_pos _
  let B : Set (ℝ × S.Surface) := A ∩ (fun z => (a z 0, a z - (a z 0 / n z 0) • n z)) ⁻¹'
    (Iic 0 ×ˢ {0})
  have hB : IsCompact B := by
    refine hA.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed ?_ hA.isClosed
      (isClosed_Iic.prod isClosed_singleton)) inter_subset_left
    have ha0 := (continuous_apply (0 : Fin 3)).comp_continuousOn ha
    exact ha0.prodMk (ha.sub ((ha0.div ((continuous_apply (0 : Fin 3)).comp_continuousOn hn)
      fun z hz => (hn0 z hz).ne').smul hn))
  set K : Set M := (fun z : ℝ × S.Surface => S.tube (z.2, 0)) '' B
  have hK : IsCompact K := hB.image hq
  have hinj : ∀ q ∈ NS, Function.Injective (L q) := fun q hq => by
    obtain ⟨φ, hφ⟩ := (hL.2.2 q hq).isInvertible
    rw [← hφ]
    exact φ.injective
  have hKW : K ⊆ W := by
    rintro _ ⟨⟨t, x⟩, ⟨⟨ht, hx⟩, h1, h2⟩, rfl⟩
    have hxN := (hLn x hx).1
    refine ⟨⟨hxN, (S.tube_mem_interior_iff x).2 ?_⟩, hsurf x hx⟩
    by_contra hb
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, not_not] at hb
    obtain ⟨hF0, hFb⟩ := hF t ht _ (hsurf x hx)
    set d := a (t, x) 0 / n (t, x) 0
    have h2' : a (t, x) = d • n (t, x) := sub_eq_zero.1 h2
    have he : F t (S.tube (x, 0)) = d • ν x := hinj _ hxN (by rw [map_smul]; exact h2')
    have hd : d < 0 := (div_nonpos_of_nonpos_of_nonneg h1 (hn0 _ ⟨ht, hx⟩).le).lt_of_ne
      fun h0 => hF0 (by rw [he, show d = 0 from h0, zero_smul])
    refine not_isPositiveMultiple_of_boundary hT hν hb (hv _) hFb (hopp x)
      ⟨-d, neg_pos.2 hd, ?_⟩
    rw [he, neg_smul, smul_neg, neg_neg]
  have hfoot : ∀ q ∈ W, (ρ q).2 = 0 →
      (ρ q).1 ∈ connectedComponent x₀ ∧ S.tube ((ρ q).1, 0) = q := fun q hq h0 => by
    obtain ⟨h1, h2⟩ := hρ q (hWN hq)
    exact ⟨h2, by rwa [← h0]⟩
  have hsub : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ W, (ρ q).2 = 0 →
      ∀ c : ℝ, c < 0 → U (s, q) = c • S.normalReading L ρ ν q → q ∈ K := by
    intro s hs q hq h0 c hc he
    obtain ⟨hx, hxq⟩ := hfoot q hq h0
    refine ⟨(s, (ρ q).1), ⟨⟨hs, hx⟩, ?_⟩, hxq⟩
    have key : a (s, (ρ q).1) = c • n (s, (ρ q).1) := by
      show L _ (F s _) = _
      rw [← hPe s hs]
      conv_lhs => rw [hxq]
      exact he
    have hpos := hn0 (s, (ρ q).1) ⟨hs, hx⟩
    refine ⟨?_, ?_⟩
    · show a _ 0 ≤ 0
      rw [key]
      exact (mul_neg_of_neg_of_pos hc hpos).le
    · show a _ - (a _ 0 / n _ 0) • n _ = 0
      rw [key, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hpos.ne', mul_one, sub_self]
  have hU0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ K, (ρ q).2 = 0 → U (s, q) ≠ 0 := fun s _ q hq _ h =>
    (hF _ (hP s) q (hKW hq).2).1 (hinj q (hWN (hKW hq)) (h.trans (map_zero _).symm))
  have hKi : ∀ q ∈ K, (𝓡∂ 3).IsInteriorPoint q := fun q hq => (hKW hq).1.2
  have hψ : ContinuousOn (fun q => (ρ q).2) W :=
    (continuous_snd.comp_continuousOn hρc).mono hWN
  have e0 : EqOn (fun q => U (0, q)) (Outer.readField L v) W := fun q hq => by
    show L q (F (P 0) q) = L q (v q)
    rw [hPe 0 (by simp), (hF01 q hq.2).1]
  have e1 : EqOn (fun q => U (1, q)) (Outer.readField L u) W := fun q hq => by
    show L q (F (P 1) q) = L q (u q)
    rw [hPe 1 (by simp), (hF01 q hq.2).2]
  have hdata : IsOppositeData W (fun q => (ρ q).2) (S.normalReading L ρ ν) (Outer.readField L u)
      (fun _ => firstCoord) :=
    ⟨hW, hψ, hNc.mono hWN, (hU.comp (continuous_const.prodMk continuous_id).continuousOn
      fun q hq => ⟨mem_univ _, hq⟩).congr fun q hq => (e1 hq).symm, continuousOn_const,
      fun q hq => hN0 q (hWN hq)⟩
  have hsub1 : oppositeSet W (fun q => (ρ q).2) (S.normalReading L ρ ν) (Outer.readField L u) ⊆
      K := fun q hq => by
    obtain ⟨hqW, h0, c, hc, he⟩ := hq
    exact hsub 1 (by simp) q hqW h0 c hc ((e1 hqW).trans he)
  refine ⟨⟨hdata, hdata.isCompact_oppositeSet hK hKW (fun q hq h0 => ?_) hsub1,
    fun q hq => hKi q (hsub1 hq)⟩, ?_⟩
  · rw [← e1 (hKW hq)]
    exact hU0 1 (by simp) q hq h0
  have h := oppositeIndex_eq_of_homotopy_subset finrank_euclideanSpace_fin o
    (Ψ := fun p => (ρ p.2).2) (N := fun p => S.normalReading L ρ ν p.2) (U := U)
    (L := fun _ => firstCoord) hW (hψ.comp continuousOn_snd fun p hp => hp.2)
    ((hNc.mono hWN).comp continuousOn_snd fun p hp => hp.2) hU continuousOn_const
    (fun s _ q hq => hN0 q (hWN hq)) hK hKW hKi hU0 hsub
  rw [oppositeIndex_congr _ o (eqOn_refl _ _) (eqOn_refl _ _) e1.symm (eqOn_refl _ _), ← h,
    oppositeIndex_congr _ o (eqOn_refl _ _) (eqOn_refl _ _) e0 (eqOn_refl _ _)]
  refine oppositeIndex_eq_zero _ o (fun q hq => hN0 q (hWN hq)) (eq_empty_of_forall_notMem ?_)
  rintro q ⟨hqW, h0, c, hc, he⟩
  obtain ⟨-, hxq⟩ := hfoot q hqW h0
  refine hopp (ρ q).1 ⟨-c, neg_pos.2 hc, hinj _ (hLn _ (hρ q (hWN hqW)).2).1 ?_⟩
  rw [neg_smul, smul_neg, neg_neg, map_smul]
  conv_lhs => rw [hxq]
  exact he

end Sutured.DecomposingSurface
