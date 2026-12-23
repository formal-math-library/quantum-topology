/-
Half-edges at a vertex that pass over each other.
-/
import Canon.Lemmas.Skein.SLnWeb.OrderedWeb
import Canon.Lemmas.Skein.SLnWeb.SinkCrossing

/-!
# Half-edges at a vertex that pass over each other

When half-edges at a vertex may leave in the same direction, seen along the framing, they can pass
over each other, whatever their cyclic order is.  So a crossing in front of a sink is taken away by
an isotopy, although it changes the value of the web.

## Main results

* `Skein.WebPicture.exists_isotopic_sunkCrossing`: two strands that cross in front of a sink are
  deformed into parallel ones.
* `Skein.WebPicture.exists_isotopic_not_isotopic`: this is no isotopy of webs of the library.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.WebPicture

/-- A family of curves in the thickened half-plane given by smooth coordinates is smooth, and its
vertical framing is continuous. -/
theorem contMDiffOn_halfPoint {x y h : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} (hx : ContDiffOn ℝ ∞ x s)
    (hy : ContDiffOn ℝ ∞ y s) (hh : ContDiffOn ℝ ∞ h s) (h0 : ∀ p ∈ s, 0 ≤ x p) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p => (halfPoint (x p) (y p), h p)) s ∧
      ContinuousOn (fun p => (⟨(halfPoint (x p) (y p), h p), (0 : EuclideanSpace ℝ (Fin 2)), 1⟩ :
        TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))) s := by
  have hp : ContDiffOn ℝ ∞ (fun p => (!₂[x p, y p] : EuclideanSpace ℝ (Fin 2))) s :=
    contDiffOn_euclidean.2 fun i => by fin_cases i; exacts [hx, hy]
  have hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p => (halfPoint (x p) (y p), h p)) s := by
    refine ContMDiffOn.prodMk (((contMDiffOn_extChartAt_symm (I := 𝓡∂ 2) (n := ∞)
      (halfPoint 0 0)).congr ?_).comp hp.contMDiffOn
        (t := (extChartAt (𝓡∂ 2) (halfPoint 0 0)).target) fun t ht => ?_) hh.contMDiffOn
    · intro u _
      simp [chartAt_self_eq]
    · simpa [chartAt_self_eq] using ⟨halfPoint (x t) (y t), coe_halfPoint (h0 t ht) _⟩
  refine ⟨hb, fun p hp => ?_⟩
  rw [FiberBundle.continuousWithinAt_totalSpace]
  exact ⟨hb.continuousOn p hp, (continuousWithinAt_const
    (b := ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)))).congr
      (fun u _ => trivialization_halfPlane _ _) (trivialization_halfPlane _ _)⟩

/-- The heights of the two strands, moved apart by `w` times the distance from the sink. -/
def apartZ (w : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun t => wallPairZ 0 t - w * (6 - t), fun t => wallPairZ 1 t + w * (6 - t)]

/-- Strands at different heights form a loose web, whatever their directions. -/
theorem isLooseSinkPair_apart (b : ℝ) {w : ℝ} (hw : 0 < w) :
    IsLooseSinkPair 0 (wallPairY b) (apartZ w) := by
  have h := isSinkPair_wall (Or.inl (rfl : (-1 / 2 : ℝ) = -1 / 2))
  have hz {t : ℝ} (ht : t < 6) : apartZ w 0 t < apartZ w 1 t := by
    have h₁ := smoothTransition.nonneg (5 / 2 - t)
    have h₂ := mul_pos hw (sub_pos.2 ht)
    simp only [apartZ, wallPairZ, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  refine ⟨⟨le_rfl, by norm_num⟩, fun i => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩,
    fun t ht => Or.inr (hz ht.2).ne, Or.inl ⟨rfl, (hz (by norm_num)).ne⟩⟩
  · fin_cases i <;> exact contDiff_sunkStrand _ _
  · have h₁ : ContDiff ℝ ∞ fun t : ℝ => w * (6 - t) := by fun_prop
    fin_cases i
    exacts [(h.smooth 0).2.sub h₁, (h.smooth 1).2.add h₁]
  · fin_cases i <;> simp [wallPairY, sunkStrand, fan_zero']
  · have h₁ := (h.sink i).2
    fin_cases i <;> simpa [apartZ] using h₁

/-- Two half-edges have only one cyclic order, so they leave in it. -/
theorem isCounterclockwise_of_isCyclicOrder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {nC nE : ℕ}
    {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : IsWebParam 2 c e)
    {τ : Equiv.Perm (Fin nE × Bool)} (hτ : IsCyclicOrder e τ) : IsCounterclockwise o e τ := by
  refine (h.isCounterclockwise_iff hE hτ).2 fun x y hxy hyx hyτ => ?_
  have h1 := (h.2.2.2.2.2.2.2 x ((isWebParam_iff_isLooseWebParam.1 h).1.mem_interior hxy hyx)).1
  refine absurd h1.le (not_le.2 ((two_lt_ncard_iff (toFinite _)).2 ⟨x, y, τ x, ?_⟩))
  exact ⟨rfl, hxy, hτ.endFrame_apply x, hyx.symm, (hτ.apply_ne hxy hyx).symm, hyτ⟩

/-- **Half-edges at a vertex that pass over each other take away a crossing.** The strands of
`sunkCrossing s`, which cross in front of a sink, are moved apart in height, led to the other sides,
and moved back. On the way they arrive at the sink in the same direction, seen along the framing. -/
theorem exists_isotopic_sunkCrossing (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2))
    (s : Fin 2 → Fin 2) :
    ∃ P P' : {P : OrderedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2 // P.IsCounterclockwise o},
      P.1.Isotopic univ P'.1 ∧ OrderedWeb.toFramedWeb P = sunkCrossing s ∧
        OrderedWeb.toFramedWeb P' = sunkParallel s := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // _})
  let e (u : ℝ) (i : Fin 2) := halfEdge 0 (wallPairY (1 / 2 - u) i) (apartZ (u * (1 - u)) i)
  have hz : apartZ 0 = wallPairZ := by
    funext i
    fin_cases i <;> simp [apartZ]
  have h₀ : e 0 = fun i => halfEdge 0 (wallPairY (1 / 2) i) (wallPairZ i) := by
    simp only [e, sub_zero, zero_mul, hz]
  have h₁ : e 1 = fun i => halfEdge 0 (wallPairY (-1 / 2) i) (wallPairZ i) := by
    simp only [e, sub_self, mul_zero, hz]
    norm_num
  have he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (e p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
        ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1) := fun j => by
    have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ => affineTime 0 6 p.2 := by
      unfold affineTime
      fun_prop
    have hy (a : ℝ) {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
        ContDiff ℝ ∞ fun p => sunkStrand a (b p) (affineTime 0 6 p.2) :=
      (contDiff_const.add ((hb.sub contDiff_const).mul (smoothTransition.contDiff.comp
        (hT.sub contDiff_const)))).mul (contDiff_fan'.comp (contDiff_const.sub hT))
    have hz (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => wallPairZ i (affineTime 0 6 p.2) :=
      ((isSinkPair_wall (Or.inl rfl)).smooth i).2.comp hT
    have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * (1 - p.1) * (6 - affineTime 0 6 p.2) :=
      (contDiff_fst.mul (contDiff_const.sub contDiff_fst)).mul (contDiff_const.sub hT)
    have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 / 2 - p.1 := contDiff_const.sub contDiff_fst
    refine contMDiffOn_halfPoint (x := fun p => affineTime 0 6 p.2)
      (y := fun p => wallPairY (1 / 2 - p.1) j (affineTime 0 6 p.2))
      (h := fun p => apartZ (p.1 * (1 - p.1)) j (affineTime 0 6 p.2)) hT.contDiffOn ?_ ?_
      fun p hp => (affineTime_mem (by norm_num) hp.2).1
    · fin_cases j
      exacts [(hy _ hb).contDiffOn, (hy _ hb.neg).contDiffOn]
    · fin_cases j
      exacts [((hz 0).sub hw).contDiffOn, ((hz 1).add hw).contDiffOn]
  have hw₀ : IsWebParam 2 _ (e 0) := h₀ ▸ isWebParam_halfEdges (isSinkPair_wall (Or.inr rfl))
  have hw₁ : IsWebParam 2 _ (e 1) := h₁ ▸ isWebParam_halfEdges (isSinkPair_wall (Or.inl rfl))
  have hl : ∀ u ∈ Icc (0 : ℝ) 1, IsLooseWebParam 2 Fin.elim0 (e u) := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | hu₀
    · exact (isWebParam_iff_isLooseWebParam.1 hw₀).1
    rcases hu.2.eq_or_lt with rfl | hu₁
    · exact (isWebParam_iff_isLooseWebParam.1 hw₁).1
    · exact isLooseWebParam_halfEdges (isLooseSinkPair_apart _ (mul_pos hu₀ (sub_pos.2 hu₁)))
  obtain ⟨τ, hτ⟩ := hw₀.exists_isCounterclockwise finrank_euclideanSpace_fin o
  have hτu : ∀ u ∈ Icc (0 : ℝ) 1, IsCyclicOrder (e u) τ := fun u hu x y =>
    (hτ.1 x y).trans (endFrame_proj_eq_iff (c := fun _ => Fin.elim0) (fun j => (he j).2) hl hu).symm
  obtain ⟨P, hP, hP₀⟩ := OrderedWeb.exists_toFramedWeb_eq (s := fun i _ => s i)
    (W := sunkCrossing s) hw₀ hτ (by rw [h₀]; rfl) (by rw [h₀]; rfl) (by rw [h₀]; rfl)
  obtain ⟨P', hP', hP₁⟩ := OrderedWeb.exists_toFramedWeb_eq (s := fun i _ => s i)
    (W := sunkParallel s) hw₁ (isCounterclockwise_of_isCyclicOrder finrank_euclideanSpace_fin o hw₁
      (hτu 1 (right_mem_Icc.2 zero_le_one))) (by rw [h₁]; rfl) (by rw [h₁]; rfl) (by rw [h₁]; rfl)
  refine ⟨P, P', .rel _ _ ⟨0, 2, fun _ => Fin.elim0, e, fun i _ => s i, τ, fun i => i.elim0, he,
    fun u hu => ?_, hP₀, hP₁⟩, hP, hP'⟩
  obtain ⟨Q, hQ⟩ := OrderedWeb.exists_isParam (hl u hu) (fun i _ => s i) (hτu u hu)
  exact ⟨Q, trivial, hQ⟩

/-- **Isotopies in which half-edges pass over each other identify too many webs**: they take away a
crossing in front of a sink, which isotopies of webs of the library do not. -/
theorem exists_isotopic_not_isotopic (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    ∃ P P' : {P : OrderedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2 // P.IsCounterclockwise o},
      P.1.Isotopic univ P'.1 ∧
        ¬ (OrderedWeb.toFramedWeb P).Isotopic (OrderedWeb.toFramedWeb P') := by
  obtain ⟨P, P', h, hP, hP'⟩ := exists_isotopic_sunkCrossing o ![0, 1]
  exact ⟨P, P', h, by rw [hP, hP']; exact not_isotopic_sunkCrossing⟩

end Skein.WebPicture

end
