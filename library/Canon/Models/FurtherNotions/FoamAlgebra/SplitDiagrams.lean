/-
Monoidality of algebras of foam homology on split diagrams.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Models.FurtherNotions.FoamAlgebra.NeckCutting
import Canon.Models.FurtherNotions.FoamAlgebra.SplitParts

/-!
# Split diagrams of foam homology

In a lasagna algebra read as foam homology over a field, the multiplication of a split diagram is
an isomorphism from the tensor product of the modules of the two inner links: an isotopy carries
the diagram to a straight one between drawn links, and there it is the Künneth theorem.

## Main results

* `KhRTwo.bijective_totalEvaluate_of_lift`: a tensor product gives a bijective multiplication.
* `KhRTwo.bijective_totalEvaluate_of_isSplit`: the case of foam homology.
-/

open Set Function Filter Metric Knot FoamCat Lasagna FurtherTheory.TreeChart Manifold
open FurtherNotions.FoamAlgebra FurtherProofs.SplitProduct
open scoped ContDiff DirectSum Manifold TensorProduct Topology

noncomputable section

namespace KhRTwo

variable {k : Type} [CommRing k] {N : ℕ} (A : Theory.{0} k N) {L : Bool → SphereLink}
  {T : SphereLink}

/-- Two bidegrees, as a family over the two balls. -/
private def pairDeg (p q : ℤ × ℤ) : Bool → ℤ × ℤ
  | false => p
  | true => q

/-- Two labels, as a family over the two balls. -/
private def pairLabel {d : Bool → ℤ × ℤ} (x : A.space (L false) (d false))
    (y : A.space (L true) (d true)) : ∀ b, A.space (L b) (d b)
  | false => x
  | true => y

variable (L) in
/-- The tensor of two homogeneous labels. -/
private def pairTensor (d : Bool → ℤ × ℤ) :
    A.space (L false) (d false) →ₗ[k] A.space (L true) (d true) →ₗ[k]
      ⨁ d : Bool → ℤ × ℤ, ⨂[k] b, A.space (L b) (d b) := by
  refine (LinearMap.mk₂ k (fun x y => PiTensorProduct.tprod k (pairLabel A (L := L) (d := d) x y))
    ?_ ?_ ?_ ?_).compr₂ (DirectSum.lof k _
      (fun d : Bool → ℤ × ℤ => ⨂[k] b, A.space (L b) (d b)) d)
  all_goals
    have hx : ∀ (x : A.space (L false) (d false)) (y : A.space (L true) (d true)),
        pairLabel A x y = Function.update (pairLabel A 0 y) false x := fun x y =>
      funext fun b => by cases b <;> rfl
    have hy : ∀ (x : A.space (L false) (d false)) (y : A.space (L true) (d true)),
        pairLabel A x y = Function.update (pairLabel A x 0) true y := fun x y =>
      funext fun b => by cases b <;> rfl
  · intro x x' y
    rw [hx (x + x'), hx x, hx x', MultilinearMap.map_update_add]
  · intro c x y
    rw [hx (c • x), hx x, MultilinearMap.map_update_smul]
  · intro x y y'
    rw [hy x (y + y'), hy x y, hy x y', MultilinearMap.map_update_add]
  · intro c x y
    rw [hy x (c • y), hy x y, MultilinearMap.map_update_smul]

private theorem pairTensor_apply (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)) :
    pairTensor A L d (v false) (v true) = DirectSum.lof k _
      (fun d : Bool → ℤ × ℤ => ⨂[k] b, A.space (L b) (d b)) d (PiTensorProduct.tprod k v) := by
  have h : pairLabel A (v false) (v true) = v := funext fun b => by cases b <;> rfl
  conv_rhs => rw [← h]
  rfl

variable (L) in
/-- The tensor of two labels. -/
private def gather : (⨁ p : ℤ × ℤ, A.space (L false) p) →ₗ[k]
    (⨁ p : ℤ × ℤ, A.space (L true) p) →ₗ[k] ⨁ d : Bool → ℤ × ℤ, ⨂[k] b, A.space (L b) (d b) :=
  DirectSum.toModule k _ _ fun p => LinearMap.flip
    (DirectSum.toModule k _ _ fun q => LinearMap.flip (pairTensor A L (pairDeg p q)))

private theorem gather_lof (p q : ℤ × ℤ) (x : A.space (L false) p) (y : A.space (L true) q) :
    gather A L (DirectSum.lof k _ (fun p => A.space (L false) p) p x)
      (DirectSum.lof k _ (fun p => A.space (L true) p) q y) =
      pairTensor A L (pairDeg p q) x y := by
  rw [gather, DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

variable {A}

/-- **The multiplication of a two-ball diagram is bijective if it is a tensor product.** -/
theorem bijective_totalEvaluate_of_lift {E : Diagram L T}
    {M : (⨁ p : ℤ × ℤ, A.space (L false) p) →ₗ[k] (⨁ p : ℤ × ℤ, A.space (L true) p) →ₗ[k]
      ⨁ p : ℤ × ℤ, A.space T p} (hM : Function.Bijective (TensorProduct.lift M))
    (hE : ∀ (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)),
      M (DirectSum.of (fun p => A.space (L false) p) (d false) (v false))
          (DirectSum.of (fun p => A.space (L true) p) (d true) (v true)) =
        DirectSum.of (fun p => A.space T p) (E.surface.degree N d) (A.evaluate E d v)) :
    Function.Bijective (A.totalEvaluate E) := by
  have hR : ∀ (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)),
      gather A L (DirectSum.lof k _ (fun p => A.space (L false) p) (d false) (v false))
          (DirectSum.lof k _ (fun p => A.space (L true) p) (d true) (v true)) =
        DirectSum.lof k _ (fun d : Bool → ℤ × ℤ => ⨂[k] b, A.space (L b) (d b)) d
          (PiTensorProduct.tprod k v) := fun d v => by
    obtain ⟨p, q, rfl⟩ : ∃ p q, d = pairDeg p q :=
      ⟨d false, d true, funext fun b => by cases b <;> rfl⟩
    exact (gather_lof A p q (v false) (v true)).trans (pairTensor_apply A _ v)
  have hF : A.totalEvaluate E ∘ₗ TensorProduct.lift (gather A L) = TensorProduct.lift M := by
    refine TensorProduct.ext (DirectSum.linearMap_ext k fun p => LinearMap.ext fun x =>
      DirectSum.linearMap_ext k fun q => LinearMap.ext fun y => ?_)
    refine (congrArg (A.totalEvaluate E) (hR (pairDeg p q) (pairLabel A x y))).trans
      (.trans ?_ (hE (pairDeg p q) (pairLabel A x y)).symm)
    rw [Theory.totalEvaluate, DirectSum.toModule_lof, LinearMap.comp_apply,
      PiTensorProduct.lift.tprod]
    rfl
  have hs : Function.Surjective (TensorProduct.lift (gather A L)) := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro z _
    induction z using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add z w hz hw => exact add_mem (hz trivial) (hw trivial)
    | of d t =>
      induction t using PiTensorProduct.induction_on with
      | smul_tprod r v =>
        rw [← DirectSum.lof_eq_of k, map_smul, ← hR]
        exact Submodule.smul_mem _ r ⟨_, TensorProduct.lift.tmul _ _⟩
      | add t t' ht ht' => rw [map_add]; exact add_mem (ht trivial) (ht' trivial)
  have hi : Function.Injective (TensorProduct.lift (gather A L)) :=
    Function.Injective.of_comp (f := A.totalEvaluate E)
      (by rw [← LinearMap.coe_comp, hF]; exact hM.1)
  rw [← Function.Bijective.of_comp_iff _ ⟨hi, hs⟩, ← LinearMap.coe_comp, hF]
  exact hM

/-- The sign of a side. -/
private def sideSign (b : Bool) : ℝ := if b then 1 else -1

/-- **Split diagrams of foam homology** multiply the two links as the tensor product does, over a
field. -/
theorem bijective_totalEvaluate_of_isSplit {k : Type} [Field k] {A : Theory.{0} k N}
    (hA : IsFoamKhRAlgebra A) {E : Lasagna.Diagram L T} (hE : E.IsSplit) :
    Function.Bijective (A.totalEvaluate E) := by
  obtain ⟨e, h₁, h₂, h₃⟩ := hA
  have hA : IsReading A e := ⟨h₁, h₂, h₃⟩
  choose h hi hh using fun b => exists_centreShift (c := splitCentre b)
    (by rw [norm_splitCentre]; norm_num)
  obtain ⟨Θ, hΘ, hfix, hparts⟩ := exists_split_parts hE hh
  obtain ⟨-, θ, -, hθi, hθ⟩ := (hΘ.mono (subset_univ _)).exists_sphereEnd
  obtain ⟨P, hP, hPh, hTt, hTf⟩ := hparts θ hθ
  choose n M hM using fun b => exists_isSphereImage_of_notMem (K := P b) fun hp =>
    not_inSplitHemisphere_spherePole b (hPh b _ hp)
  have hMσ : ∀ b i t, (M b).toFun i t ∈ halfSpace (sideSign b) := fun b i t => by
    obtain ⟨h0, hs⟩ := side_of_inSplitHemisphere (x := (M b).toFun i t) (hPh b _ <| by
      rw [OrientedFramedLink.carrier, (hM b).1]
      exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩)
    cases b
    · simpa [halfSpace, sideSign] using lt_of_le_of_ne (not_lt.1 (of_decide_eq_false hs)) h0
    · simpa [halfSpace, sideSign] using of_decide_eq_true hs
  choose X G hG hX hXd hXm using fun b =>
    exists_drawnSide (by cases b <;> norm_num [sideSign]) (M b) (hMσ b)
  have hneg : ∀ x ∈ halfSpace (sideSign false), x 0 < 0 := fun x hx => by
    simpa [halfSpace, sideSign] using hx
  have hpos : ∀ x ∈ halfSpace (sideSign true), 0 < x 0 := fun x hx => by
    simpa [halfSpace, sideSign] using hx
  have hne : ∀ b, halfSpace (sideSign b) ⊆ {x | x 0 ≠ 0} := fun b x hx h0 => by
    simp [halfSpace, h0] at hx
  -- the two drawn links side by side
  obtain ⟨a, ha⟩ := exists_isBeside (X := X false) (Y := X true)
    ⟨0, Or.inl ⟨fun x hx => hneg x (hX false hx), fun x hx => hpos x (hX true hx)⟩⟩
    (fun i j s t h => lt_asymm (hneg _ (hX false (Link.mem_carrier.2 ⟨i, s, rfl⟩)))
      (h ▸ hpos _ (hX true (Link.mem_carrier.2 ⟨j, t, rfl⟩))))
    (fun j => by simpa [sideSign] using hXd false j) fun j => by simpa [sideSign] using hXd true j
  choose V hV using fun b => exists_isVerticalLink (X b)
  obtain ⟨T', hT'⟩ := exists_isVerticalLink a.toDrawnLink
  have hU := IsPair.tangents_framing ⟨ha.carrier_eq,
    ⟨⟨0, ha.sideBySide.1, ha.sideBySide.2.1⟩, ha.sideBySide.2.2⟩, ha.chart_left, ha.chart_right⟩
    (hV false) (hV true) hT'
  -- the isotopy
  have hGG := ((hG false).mono (hne _)).comp ((hG true).mono (hne _))
  obtain ⟨-, g, -, hgi, hg⟩ := (hGG.mono (subset_univ _)).exists_sphereEnd
  have hgM : ∀ b, (P b).IsMappedTo g (V b) := fun b =>
    hXm b (fun i t => by
      filter_upwards [(isOpen_halfSpace _).mem_nhds (hMσ b i t)] with x hx
      rw [hg]
      cases b
      · rw [(hG true).eq_of_notMem 1 fun h => lt_asymm (hpos x h) (hneg x hx)]
      · rw [(hG false).eq_of_notMem 1 fun h =>
          lt_asymm (hneg _ h) (hpos _ ((hG true).mapsTo 1 hx))]) (hM b) (hV b)
  choose K hKc hKx hzK hXK hK using fun b => exists_convex (X b).link.isCompact_carrier (hX b)
    (z := EuclideanSpace.single 0 (sideSign b)) (by cases b <;> norm_num [sideSign])
  obtain ⟨E', hE', e₁, e₂, hs⟩ := exists_straightened A hE (T' := T') hKc hKx
    (fun b => ⟨_, hzK b⟩) (fun x hx => hneg x (hK _ x hx)) (fun x hx => hpos x (hK _ x hx))
    (fun b p hp => by
      obtain ⟨v, hv, rfl⟩ := hp
      rw [(hV b).1] at hv
      obtain ⟨i, t, c, -, rfl⟩ := hv
      exact ⟨(X b).link i t, hXK b (Link.mem_carrier.2 ⟨i, t, rfl⟩), rfl⟩)
    hi hh hΘ hGG hfix hθi hθ hgi hg
    ⟨by rw [hTt, image_union, (hgM false).1, (hgM true).1, hU.1],
      by rw [hTf, image_union, (hgM false).2, (hgM true).2, hU.2]⟩
    fun b => (isMappedTo_trans (hP b) (hgM b) :)
  obtain ⟨m, hm, hval⟩ := exists_bijective_of_isStraightSplit hA (hV false) (hV true) hT'
    ⟨fun x hx => hneg x (hX false hx), fun x hx => hpos x (hX true hx), ha.carrier_eq,
      ha.sideBySide, ha.chart_left, ha.chart_right⟩ hE'
  let F : ∀ b, (⨁ p : ℤ × ℤ, A.space (L b) p) ≃ₗ[k] ⨁ p : ℤ × ℤ, A.space (V b) p := fun b =>
    DFinsupp.mapRange.linearEquiv (e₁ b)
  let F' : (⨁ p : ℤ × ℤ, A.space T p) ≃ₗ[k] ⨁ p : ℤ × ℤ, A.space T' p :=
    DFinsupp.mapRange.linearEquiv e₂
  refine bijective_totalEvaluate_of_lift
    (M := (m.compl₁₂ (F false).toLinearMap (F true).toLinearMap).compr₂ F'.symm.toLinearMap) ?_
    fun d v => ?_
  · rw [show TensorProduct.lift _ = F'.symm.toLinearMap ∘ₗ TensorProduct.lift m ∘ₗ
      (TensorProduct.congr (F false) (F true)).toLinearMap from TensorProduct.ext' fun x y => rfl]
    exact F'.symm.bijective.comp (hm.comp (TensorProduct.congr (F false) (F true)).bijective)
  · have hF : ∀ b p x, F b (DirectSum.of (fun p => A.space (L b) p) p x) =
        DirectSum.of (fun p => A.space (V b) p) p (e₁ b p x) := fun b p x =>
      DFinsupp.mapRange_single (f := fun i => e₁ b i) (hf := fun i => map_zero _)
    have hF' : ∀ p x, F' (DirectSum.of (fun p => A.space T p) p x) =
        DirectSum.of (fun p => A.space T' p) p (e₂ p x) := fun p x =>
      DFinsupp.mapRange_single (f := fun i => e₂ i) (hf := fun i => map_zero _)
    show F'.symm (m (F false _) (F true _)) = _
    rw [LinearEquiv.symm_apply_eq, hF, hF, hF', ← hs]
    exact hval d fun b => e₁ b (d b) (v b)

end KhRTwo

end
