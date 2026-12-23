import Canon.Other.Proofs.Knot.Tangle.Basic
import Canon.Other.Proofs.Lemmas.Analysis.SquareIsotopy.Basic
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy

/-!
# Ribbon graphs with changed parameters

New parameters on the strands and coupons of a closed ribbon graph, and new framings scaled only
at the ends, give a closed ribbon graph. Smooth families of pieces of closed graphs give
isotopies, whatever the numbering.

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.exists_hasPieces_reparameter`;
* `Canon.ClosedEmbeddedRibbonGraph.isIsotopic_of_pieceFamily`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The marked points of the square of a coupon are at its places. -/
lemma CouponLabel.mem_side_portPoint (a : CouponLabel κ Coupon) :
    ∀ p ∈ range a.portPoint, p.1 ∈ Ioo (0 : ℝ) 1 ∧ (p.2 = 0 ∨ p.2 = 1) := by
  have key : ∀ {n : ℕ} (j : Fin n), ((j : ℕ) + 1 : ℝ) / (n + 1) ∈ Ioo (0 : ℝ) 1 := fun {n} j =>
    ⟨by positivity, (div_lt_one (by positivity)).2 (add_lt_add_left (by exact_mod_cast j.2) 1)⟩
  rintro _ ⟨j | j, rfl⟩
  exacts [⟨key j, .inl rfl⟩, ⟨key j, .inr rfl⟩]

namespace EmbeddedRibbonGraph

variable (T : EmbeddedRibbonGraph κ Coupon I M)

/-- The velocity of a strand with a new parameter. -/
lemma velocity_reparameter (e : T.Strand) {γ : ℝ → M} {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hm : MapsTo h (T.domain e) (T.domain e)) (hγ : ∀ u ∈ T.domain e, γ u = T.curve e (h u))
    {t : ℝ} (ht : t ∈ T.domain e) :
    (mfderivWithin 𝓘(ℝ) I γ (T.domain e) t (1 : ℝ) : E) = deriv h t • T.velocity e (h t) := by
  have hu : UniqueDiffWithinAt ℝ (T.domain e) t := by
    rcases e with i | i
    · exact uniqueDiffWithinAt_univ
    · exact uniqueDiffOn_Icc zero_lt_one t ht
  have hd : MDifferentiableWithinAt 𝓘(ℝ) I (T.curve e) (T.domain e) (h t) := by
    rcases e with i | i
    · exact ((T.isFramedLinkBand.contMDiff_proj i).mdifferentiable
        (by simp) _).mdifferentiableWithinAt
    · exact T.mdifferentiableWithinAt_edge i (hm ht)
  have e₁ := mfderivWithin_curve_reparam hd (hh t).differentiableWithinAt hm hu
  rw [(hh t).derivWithin hu] at e₁
  exact (DFunLike.congr_fun (mfderivWithin_congr (I := 𝓘(ℝ)) (I' := I) (f := T.curve e ∘ h)
    (f₁ := γ) hγ (hγ t ht)) (1 : ℝ)).trans e₁

/-- The differential of a coupon with a new parameter. -/
lemma differential_coupon_comp (c : Fin T.numCoupons) {ρ : ℝ × ℝ → ℝ × ℝ}
    (hρ : Differentiable ℝ ρ) (p w : ℝ × ℝ) :
    (differential 𝓘(ℝ, ℝ × ℝ) I (T.coupon c ∘ ρ) p w : E) =
      differential 𝓘(ℝ, ℝ × ℝ) I (T.coupon c) (ρ p) (fderiv ℝ ρ p w) := by
  rw [differential, mfderiv_comp p ((T.smooth_coupon c).mdifferentiable (by simp) _)
    (mdifferentiableAt_iff_differentiableAt.2 (hρ p)), mfderiv_eq_fderiv]
  rfl

end EmbeddedRibbonGraph

namespace ClosedEmbeddedRibbonGraph

variable (T : ClosedEmbeddedRibbonGraph κ Coupon I M)

/-- New parameters, and framings that are scaled only at the ends, give a closed ribbon graph. -/
theorem exists_hasPieces_reparameter (h : Fin T.1.numLoops → CircleReparam)
    (k : Fin T.1.numEdges → IntervalReparam) {R : Fin T.1.numCoupons → ℝ × ℝ → ℝ × ℝ}
    (hR : ∀ c, IsSquareDiffeo (range (T.1.label c).portPoint) (R c))
    {l : Fin T.1.numLoops → ℝ → TangentBundle I M}
    {e : Fin T.1.numEdges → ℝ → TangentBundle I M}
    (hl : ∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞ (l i)) (hper : ∀ i, Periodic (l i) 1)
    (hlp : ∀ i t, (l i t).proj = T.1.curve (.inl i) ((h i).toFun t))
    (hli : ∀ i t, LinearIndependent ℝ
      ![T.1.velocity (.inl i) ((h i).toFun t), ((l i t).2 : E)])
    (he : ∀ i, ContMDiffOn 𝓘(ℝ) I.tangent ∞ (e i) (Icc 0 1))
    (hep : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (e i t).proj = T.1.curve (.inr i) ((k i).toFun t))
    (hei : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![T.1.velocity (.inr i) ((k i).toFun t), ((e i t).2 : E)])
    (hend : ∀ i (b : Fin 2), ∃ a : ℝ, 0 < a ∧
      ((e i ((b : ℕ) : ℝ)).2 : E) = a • ((T.1.edge i ((b : ℕ) : ℝ)).2 : E)) :
    ∃ S : ClosedEmbeddedRibbonGraph κ Coupon I M,
      S.1.HasPieces T.1 l e fun c => T.1.coupon c ∘ R c := by
  let P : RibbonPieces κ Coupon I M :=
    { numLoops := T.1.numLoops, numEdges := T.1.numEdges, numCoupons := T.1.numCoupons
      loop := l, edge := e, coupon := fun c => T.1.coupon c ∘ R c
      loopColour := T.1.loopColour, edgeColour := T.1.edgeColour, label := T.1.label }
  have hsc : ∀ {a : ℝ} {v w : E}, a ≠ 0 → LinearIndependent ℝ ![v, w] →
      LinearIndependent ℝ ![a • v, w] := fun {a v w} ha hi =>
    LinearIndependent.pair_iff.2 fun x y hxy => by
      obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 hi (x * a) y (by rwa [mul_smul])
      exact ⟨(mul_eq_zero.1 hx).resolve_right ha, hy⟩
  have hmI : ∀ i, MapsTo (k i).toFun (T.1.domain (.inr i)) (T.1.domain (.inr i)) :=
    fun i t ht => (k i).mem_Icc ht
  have hkb : ∀ i (b : Fin 2), (k i).toFun ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := fun i b => by
    fin_cases b <;> simp [(k i).map_zero, (k i).map_one]
  have hport : ∀ c (p : (T.1.label c).Port),
      R c ((T.1.label c).portPoint p) = (T.1.label c).portPoint p :=
    fun c p => (hR c).fixed (.inr ⟨p, rfl⟩)
  have hend' : ∀ i (b : Fin 2), (e i ((b : ℕ) : ℝ)).proj = (T.1.edge i ((b : ℕ) : ℝ)).proj :=
    fun i b => (hep i _ (arcEnd_mem_Icc b)).trans (congrArg (T.1.curve (.inr i)) (hkb i b))
  have him : ∀ c, P.coupon c '' Icc (0 : ℝ × ℝ) 1 = T.1.coupon c '' Icc (0 : ℝ × ℝ) 1 :=
    fun c => (image_comp (T.1.coupon c) (R c) _).trans (congrArg _ (hR c).bijOn.image_eq)
  have hall : ∀ q, P.IsAttached q := fun q => by
    obtain ⟨⟨c, p⟩, hx⟩ := T.1.exists_endpoint_eq_inl T.2 q
    exact ⟨⟨c, p⟩, (hend' q.1 q.2).trans ((T.1.attached q.1 q.2 c p hx).2.2.1.trans
      (congrArg (T.1.coupon c) (hport c p).symm))⟩
  have hP : P.IsValid :=
    { isFramedLinkBand :=
        { smooth := hl
          periodic := hper
          injective := fun i j s t hst => by
            obtain ⟨rfl, m, hm⟩ := T.1.isFramedLinkBand.injective i j ((h i).toFun s)
              ((h j).toFun t) ((hlp i s).symm.trans (hst.trans (hlp j t)))
            exact ⟨rfl, m, (h i).strictMono.injective (hm.trans ((h i).map_add_int s m).symm)⟩
          independent := fun i t => by
            have e₁ := T.1.velocity_reparameter (.inl i) (h i).differentiable (mapsTo_univ _ _)
              (fun u _ => hlp i u) (mem_univ t)
            rw [show T.1.domain (.inl i) = univ from rfl] at e₁
            simp only [mfderivWithin_univ] at e₁
            show LinearIndependent ℝ ![(curveVelocity I (fun u => (l i u).proj) t : E), (l i t).2]
            rw [show (curveVelocity I (fun u => (l i u).proj) t : E) = _ from e₁]
            exact hsc ((h i).deriv_pos t).ne' (hli i t) }
      smooth_edge := he
      independent_edge := fun i t ht => by
        show LinearIndependent ℝ
          ![(mfderivWithin 𝓘(ℝ) I (fun u => (e i u).proj) (T.1.domain (.inr i)) t (1 : ℝ) : E),
            (e i t).2]
        rw [show (mfderivWithin 𝓘(ℝ) I (fun u => (e i u).proj) (T.1.domain (.inr i)) t (1 : ℝ) : E)
          = _ from T.1.velocity_reparameter (.inr i) (k i).differentiable (hmI i) (hep i) ht]
        exact hsc ((k i).deriv_pos t).ne' (hei i t ht)
      smooth_coupon := fun c =>
        (T.1.smooth_coupon c).comp (contMDiff_iff_contDiff.2 (hR c).smooth)
      immersed_coupon := fun c p hp v w hvw => by
        have hd := (hR c).smooth.differentiable (by simp)
        exact (hR c).injective_fderiv p hp (T.1.immersed_coupon c _ ((hR c).bijOn.mapsTo hp)
          ((T.1.differential_coupon_comp c hd p v).symm.trans
            (hvw.trans (T.1.differential_coupon_comp c hd p w))))
      injOn_edge := fun x hx y hy hxy => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (T.1.injOn_edge (x₁ := (x.1, (k x.1).toFun x.2))
          (x₂ := (y.1, (k y.1).toFun y.2)) ((k x.1).mem_Icc hx) ((k y.1).mem_Icc hy)
          ((hep _ _ hx).symm.trans (hxy.trans (hep _ _ hy))))
        obtain ⟨i, s⟩ := x
        obtain ⟨j, t⟩ := y
        obtain rfl : i = j := h1
        exact Prod.ext rfl ((k i).strictMono.injective h2)
      injOn_coupon := fun x hx y hy hxy => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (T.1.injOn_coupon (x₁ := (x.1, R x.1 x.2))
          (x₂ := (y.1, R y.1 y.2)) ((hR x.1).bijOn.mapsTo hx) ((hR y.1).bijOn.mapsTo hy) hxy)
        obtain ⟨c, p⟩ := x
        obtain ⟨c', q⟩ := y
        obtain rfl : c = c' := h1
        exact Prod.ext rfl ((hR c).bijOn.injOn hx hy h2)
      loop_ne_edge := fun i j s t ht hne =>
        T.1.loop_ne_edge i j ((h i).toFun s) _ ((k j).mem_Icc ht)
          ((hlp i s).symm.trans (hne.trans (hep j t ht)))
      loop_notMem_coupon := fun i s c => by
        rw [him]
        exact (hlp i s).symm ▸ T.1.loop_notMem_coupon i ((h i).toFun s) c
      edge_notMem_coupon := fun i t ht c => by
        rw [him, hep i t (Ioo_subset_Icc_self ht)]
        refine T.1.edge_notMem_coupon i _ ⟨?_, ?_⟩ c
        · simpa [(k i).map_zero] using (k i).strictMono ht.1
        · simpa [(k i).map_one] using (k i).strictMono ht.2
      free_notMem := fun q hq => absurd (hall q) hq
      port_used := fun ⟨c, p⟩ => by
        obtain ⟨⟨i, b⟩, hq⟩ := T.1.endpoint.surjective (Sum.inl ⟨c, p⟩)
        exact ⟨(i, b), (hend' i b).trans ((T.1.attached i b c p hq).2.2.1.trans
          (congrArg (T.1.coupon c) (hport c p).symm))⟩
      attached := fun i b c p hpt => by
        change (e i _).proj = T.1.coupon c (R c ((T.1.label c).portPoint p)) at hpt
        rw [hend', hport] at hpt
        obtain ⟨⟨c', q⟩, hx⟩ := T.1.exists_endpoint_eq_inl T.2 (i, b)
        obtain ⟨h1, h2, hat, a, d, ha, had, hv, hn⟩ := T.1.attached i b c' q hx
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (T.1.injOn_coupon
          (x₁ := (c', (T.1.label c').portPoint q)) (x₂ := (c, (T.1.label c).portPoint p))
          ((T.1.label c').portPoint_mem q) ((T.1.label c).portPoint_mem p) (hat.symm.trans hpt))
        dsimp only at e₁
        subst e₁
        obtain rfl := (T.1.label c').portPoint_injective e₂
        obtain ⟨δ, hδ, hδe⟩ := (hR c').axis _ ⟨q, rfl⟩
        obtain ⟨α, hα, hαe⟩ := (hR c').horizontal_axis ⟨q, rfl⟩
        obtain ⟨f, hf, hfe⟩ := hend i b
        set m := deriv (k i).toFun ((b : ℕ) : ℝ)
        have hm : 0 < m := (k i).deriv_pos _
        have hd := fun w => T.1.differential_coupon_comp c'
          ((hR c').smooth.differentiable (by simp))
          ((T.1.label c').portPoint q) w
        rw [hport] at hd
        let D : ℝ × ℝ →L[ℝ] E :=
          differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon c') ((T.1.label c').portPoint q)
        refine ⟨h1, h2, m * a / δ, f * d / α, ?_, ?_, ?_, ?_⟩
        · show 0 < if ((T.1.label c').portEnd q).2 then m * a / δ else -(m * a / δ)
          exact (mul_pos (div_pos hm hδ) ha).trans_eq (by split <;> ring)
        · calc m * a / δ * (f * d / α) = m / δ * (f / α) * (a * d) := by ring
            _ < 0 := mul_neg_of_pos_of_neg (mul_pos (div_pos hm hδ) (div_pos hf hα)) had
        · refine (T.1.velocity_reparameter (.inr i) (k i).differentiable (hmI i) (hep i)
            (arcEnd_mem_Icc b)).trans ?_
          rw [hkb, hd, hδe, show ((0, δ) : ℝ × ℝ) = δ • ((0 : ℝ), (1 : ℝ)) by simp]
          refine Eq.trans (congrArg (fun x : E => m • x) hv) ?_
          show m • a • D (0, 1) = (m * a / δ) • D (δ • ((0 : ℝ), (1 : ℝ)))
          rw [map_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hδ.ne']
        · rw [hd, hαe, show ((α, 0) : ℝ × ℝ) = α • ((1 : ℝ), (0 : ℝ)) by simp]
          refine hfe.trans (Eq.trans (congrArg (fun x : E => f • x) hn) ?_)
          show f • d • D (1, 0) = (f * d / α) • D (α • ((1 : ℝ), (0 : ℝ)))
          rw [map_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hα.ne'] }
  exact ⟨hP.toClosed hall, Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- A smooth family of pieces of closed graphs, numbered as those of `T`, joins by isotopy any
closed graphs with its first and its last pieces. -/
theorem isIsotopic_of_pieceFamily {A B : ClosedEmbeddedRibbonGraph κ Coupon I M}
    {l : Fin T.1.numLoops → ℝ × ℝ → TangentBundle I M}
    {e : Fin T.1.numEdges → ℝ × ℝ → TangentBundle I M}
    {c : Fin T.1.numCoupons → ℝ × (ℝ × ℝ) → M}
    (hl : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (l i))
    (he : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (e i) (univ ×ˢ Icc (0 : ℝ) 1))
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) I ∞ (c i))
    (hS : ∀ s, ∃ S : ClosedEmbeddedRibbonGraph κ Coupon I M,
      S.1.HasPieces T.1 (fun i t => l i (s, t)) (fun i t => e i (s, t)) fun i p => c i (s, p))
    (hA : A.1.HasPieces T.1 (fun i t => l i (0, t)) (fun i t => e i (0, t)) fun i p => c i (0, p))
    (hB : B.1.HasPieces T.1 (fun i t => l i (1, t)) (fun i t => e i (1, t)) fun i p => c i (1, p)) :
    A.IsIsotopic B := by
  obtain ⟨fL, fE, fC, hcl, hce, hlab, hAl, hAe, hAc⟩ := hA
  have key : ∀ {s : ℝ} {S : ClosedEmbeddedRibbonGraph κ Coupon I M},
      S.1.HasPieces T.1 (fun i t => l i (s, t)) (fun i t => e i (s, t)) (fun i p => c i (s, p)) →
      S.1.HasPieces A.1 (fun i t => l (fL.symm i) (s, t)) (fun i t => e (fE.symm i) (s, t))
        fun i p => c (fC.symm i) (s, p) := by
    rintro s S ⟨gL, gE, gC, h1, h2, h3, h4, h5, h6⟩
    refine ⟨fL.symm.trans gL, fE.symm.trans gE, fC.symm.trans gC, fun i => ?_, fun i => ?_,
      fun i => ?_, fun i t => h4 _ t, fun i t ht => h5 _ t ht, fun i p hp => h6 _ p hp⟩
    · simpa using (h1 (fL.symm i)).trans (hcl (fL.symm i)).symm
    · simpa using (h2 (fE.symm i)).trans (hce (fE.symm i)).symm
    · simpa using (h3 (fC.symm i)).trans (hlab (fC.symm i)).symm
  refine .rel _ _ ⟨fun i => l (fL.symm i), fun i => e (fE.symm i), fun i => c (fC.symm i),
    fun i => hl _, fun i => he _, fun i => hc _, fun s => ?_, fun i t => ?_, fun i t ht => ?_,
    fun i p hp => ?_, key hB⟩
  · obtain ⟨S, h⟩ := hS s
    exact ⟨S, key h⟩
  · simpa using (hAl (fL.symm i) t).symm
  · simpa using (hAe (fE.symm i) t ht).symm
  · simpa using (hAc (fC.symm i) p hp).symm

end ClosedEmbeddedRibbonGraph

end Canon

end
