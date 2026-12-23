/-
A sub-box which a plugged tangle avoids is again free for plugging.
-/
import Canon.Lemmas.Skein.SLnCut.PlugMove
import Canon.Lemmas.Skein.SLnCut.Vertical

/-!
# Plugging into a sub-box that a tangle avoids

If a plugged tangle avoids a sub-box and has no ends on the wall at its heights, a further tangle
without legs can be plugged in there.  The result is the web with the union of the two tangles.

## Main results

* `Skein.WallTangle.IsBase.isBase_avoid`: the sub-box is free.
* `Skein.WallTangle.IsBase.plug_avoid`: the web with both tangles.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {n k m m' m'' nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Without windows the whole web is outside them. -/
theorem outerFrames_eq_webFrames (loc : Fin 0 → Fin nE × Bool) (δ : Fin 0 → ℝ) :
    outerFrames c e loc δ = webFrames c e := by
  simp [outerFrames, webFrames, IsOuterTime, framedPoints_eq_iUnion]

/-- Everything holds of all elements of the empty index type. -/
theorem fin_zero_forall {P : Fin 0 → Prop} : ∀ i, P i := fun i => i.elim0

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Without windows the outer vertices are all vertices. -/
theorem outerVertices_eq_webVertices (loc : Fin 0 → Fin nE × Bool) :
    outerVertices e loc = webVertices e := by
  ext p
  exact ⟨fun ⟨hp, y, _, hy⟩ => ⟨hp, y, hy⟩, fun ⟨hp, y, hy⟩ => ⟨hp, y, fin_zero_forall, hy⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Without windows the outer states are all states. -/
theorem outerStates_eq_webStates (s : Fin nE → Bool → Fin n) (loc : Fin 0 → Fin nE × Bool)
    (l : Fin n) : outerStates e s loc l = webStates e s l := by
  ext p
  exact ⟨fun ⟨hp, y, _, hy⟩ => ⟨hp, y, hy⟩, fun ⟨hp, y, hy⟩ => ⟨hp, y, fin_zero_forall, hy⟩⟩

/-- Two tangles without pieces are equal. -/
theorem Data.eq_of_empty (T T' : Data n 0 0) : T = T' := by
  cases T
  cases T'
  congr 1 <;> funext a <;> rcases a with i | i <;> exact i.elim0

variable {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {loc : Fin k → Fin nE × Bool} {δ : Fin k → ℝ} {line : Fin k → ℝ} {T : Data n k m}

/-- A sub-box which the tangle avoids, with no end of it on the wall at the heights of the
sub-box, is free for plugging. -/
theorem IsBase.isBase_avoid (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) (Λ : SubBox)
    (havoid : ∀ a, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ box, T.pos a τ ≠ Λ.toModel x)
    (hwall : ∀ z, InnerEnd (fun i => (loc i).2) z → (T.endPos z).1 0 = 0 →
      (T.endPos z).2 ∉ Λ.toHeight '' Icc (-3) 3)
    (loc' : Fin 0 → Fin (nE + m) × Bool) (δ' line' : Fin 0 → ℝ) :
    IsBase o (ψ ∘ Λ.toHalf) (f ∘ Λ.toHeight) n c (plugEdge ψ f e loc δ T) loc' δ' line' where
  param := hB.isWebParam_plug hT
  halfDisc := Λ.isOrientedHalfDisc hB.halfDisc
  height := Λ.isHeightChange hB.height
  loc_injective i := i.elim0
  pos i := i.elim0
  lt_half i := i.elim0
  germ i := i.elim0
  edge_mem_box J t ht x hx he := by
    obtain ⟨hxb, hx3⟩ := Λ.toModel_mem_box hx
    rw [show Prod.map (ψ ∘ Λ.toHalf) (f ∘ Λ.toHeight) (modelPoint x) =
        Prod.map ψ f (modelPoint (Λ.toModel x)) from
      congrArg (Prod.map ψ f) (Λ.map_modelPoint hx.1)] at he
    rcases hB.plug_time_cases J ht with ⟨j, rfl, ho⟩ | ⟨a, τ, hc, rfl, rfl⟩
    · rw [IsBase.plugEdge_castAdd, hB.windowEdge_of_outer hT ht ho] at he
      exact absurd (hB.eq_three_of_mem_outerPoints hT hxb (.inr ⟨j, t, ht, ho, he⟩)) hx3.ne
    · rw [hB.plugEdge_pieceEdge a (IsBase.isCore_mem hc)] at he
      exact absurd (wallChart_injOn hB.halfDisc hB.height (IsBase.pos_mem_box hT hc) hxb he)
        (havoid a τ (IsBase.isCore_mem hc) x hx)
  window_mem_box i := i.elim0
  circle_notMem_box j t x hx := by
    rw [show Prod.map (ψ ∘ Λ.toHalf) (f ∘ Λ.toHeight) (modelPoint x) =
        Prod.map ψ f (modelPoint (Λ.toModel x)) from
      congrArg (Prod.map ψ f) (Λ.map_modelPoint hx.1)]
    exact hB.circle_notMem_box j t _ (Λ.toModel_mem_box hx).1
  height_notMem x hx hbd hc := by
    rcases IsBase.plug_end_cases loc x with ⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [hB.endFrame_plug_outer hT hy] at hbd hc ⊢
      rintro ⟨u, hu, hfu⟩
      refine hB.height_notMem y hy hbd (hc.trans ?_)
        ⟨Λ.toHeight u, abs_le.1 ((abs_add_le _ _).trans ?_), hfu⟩
      · rw [Function.comp_apply, show Λ.toHalf 0 = (modelPoint (!₂[0, Λ.y₀], (0 : ℝ))).1 from ?_]
        · exact connectedComponentIn_wallChart hB.halfDisc rfl
        · refine Subtype.ext ?_
          rw [show (modelPoint (!₂[0, Λ.y₀], (0 : ℝ))).1.1 = !₂[0, Λ.y₀] from
            congrArg Prod.fst (coe_modelPoint (x := (!₂[0, Λ.y₀], (0 : ℝ))) le_rfl)]
          show Λ.toPlane 0 = _
          simp [SubBox.toPlane]
      · rw [abs_mul, abs_of_pos Λ.nu_pos]
        have := mul_le_mul_of_nonneg_left (abs_le.2 hu : |u| ≤ 3) Λ.nu_pos.le
        linarith [Λ.nu_le]
    · rw [hB.endFrame_plug_inner hz] at hbd ⊢
      rintro ⟨u, hu, hfu⟩
      exact hwall z hz
        ((wallChart_mem_boundary_iff hB.halfDisc (hT.zero_le _ (endTime_mem z.2))).1 hbd)
        ⟨u, hu, (strictMono_of_deriv_pos hB.height.2).injective hfu⟩

/-- Plugging a tangle without legs into a sub-box which the first tangle avoids gives the web with
a tangle that records both. -/
theorem IsBase.plug_avoid (hB : IsBase o ψ f n c e loc δ line) (s : Fin nE → Bool → Fin n)
    (hT : IsTangle (fun i => (loc i).2) line T) {Λ : SubBox}
    {loc' : Fin 0 → Fin (nE + m) × Bool} {δ' line' : Fin 0 → ℝ}
    (hB' : IsBase o (ψ ∘ Λ.toHalf) (f ∘ Λ.toHeight) n c (plugEdge ψ f e loc δ T) loc' δ' line')
    {T' : Data n 0 m'} (hT' : IsTangle (fun i => (loc' i).2) line' T') {T'' : Data n k m''}
    (hT'' : IsTangle (fun i => (loc i).2) line T'')
    (hf : frames T'' = frames T ∪ tangentPairMap Λ.map '' frames T')
    (hv : vertices (fun i => (loc i).2) T'' =
      vertices (fun i => (loc i).2) T ∪ Λ.map '' vertices (fun i => (loc' i).2) T')
    (hs : ∀ l, states (fun i => (loc i).2) T'' l =
      states (fun i => (loc i).2) T l ∪ Λ.map '' states (fun i => (loc' i).2) T' l) :
    hB'.plug (plugState s loc T) hT' = hB.plug s hT'' := by
  have hmap : Prod.map (ψ ∘ Λ.toHalf) (f ∘ Λ.toHeight) = Prod.map ψ f ∘ Λ.map :=
    (Prod.map_comp_map _ _ _ _).symm
  have hchain : ∀ Q : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)),
      tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (Prod.map ψ f ∘ Λ.map) '' Q =
        tangentPairMap (Prod.map ψ f) '' (tangentPairMap Λ.map '' Q) := fun Q => by
    rw [image_image]
    refine image_congr fun x _ => tangentPair_ext rfl ?_ ?_ <;>
    · rw [mfderiv_comp _ ((contMDiff_wallChart hB.halfDisc hB.height).mdifferentiableAt (by simp))
        (Λ.contMDiff_map.mdifferentiableAt (by simp))]
      rfl
  refine FramedWeb.ext ?_ ?_ (funext fun l => ?_)
  · show webFrames c _ = webFrames c _
    rw [hB'.webFrames_plug hT', hB.webFrames_plug hT'', outerFrames_eq_webFrames,
      hB.webFrames_plug hT, hmap, hchain, hf, image_union, union_assoc]
  · show webVertices _ = webVertices _
    rw [hB'.webVertices_plug hT', hB.webVertices_plug hT'', outerVertices_eq_webVertices,
      hB.webVertices_plug hT, hmap, image_comp, hv, image_union, union_assoc]
  · show webStates _ _ l = webStates _ _ l
    rw [hB'.webStates_plug hT', hB.webStates_plug hT'', outerStates_eq_webStates,
      hB.webStates_plug hT, hmap, image_comp, hs, image_union, union_assoc]

end WallTangle

end Skein
