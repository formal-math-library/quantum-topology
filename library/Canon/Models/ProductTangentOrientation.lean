import Canon.Models.ProductOrientation
import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

open Set Topology Manifold Module Bundle
open scoped Manifold ContDiff

noncomputable section

namespace ProductOrientation

variable {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N] {a b : ℕ}

/-- Sign bookkeeping, agreeing case. -/
theorem iff_logic_pos {X Y Z W : Prop} (h : Y ↔ W) : ((X ↔ Y) ↔ (Z ↔ W)) ↔ (X ↔ Z) := by
  tauto

/-- Sign bookkeeping, disagreeing case. -/
theorem iff_logic_neg {X Y Z W : Prop} (h : ¬(Y ↔ W)) : ¬((X ↔ Y) ↔ (Z ↔ W)) ↔ (X ↔ Z) := by
  tauto

open Classical in
/-- The orientation of `T_p(M × N) = T_x M × T_y N` given by orientations of the factors, against
reference bases `eM`, `eN`: `(eM, eN)` is positive iff `eM` and `eN` agree with them together. -/
def prodOr (eM : Basis (Fin a) ℝ E) (eN : Basis (Fin b) ℝ E') (σ : Orientation ℝ E (Fin a))
    (τ : Orientation ℝ E' (Fin b)) : Orientation ℝ (E × E') (Fin (a + b)) :=
  if (eM.orientation = σ ↔ eN.orientation = τ) then (prodB eM eN).orientation
  else -(prodB eM eN).orientation

/-- `prodOr` when the reference bases agree with the two orientations together. -/
theorem prodOr_of (eM : Basis (Fin a) ℝ E) (eN : Basis (Fin b) ℝ E') {σ τ}
    (h : eM.orientation = σ ↔ eN.orientation = τ) : prodOr eM eN σ τ = (prodB eM eN).orientation :=
  if_pos h

/-- `prodOr` when the reference bases do not agree with the two orientations together. -/
theorem prodOr_of_not (eM : Basis (Fin a) ℝ E) (eN : Basis (Fin b) ℝ E') {σ τ}
    (h : ¬(eM.orientation = σ ↔ eN.orientation = τ)) :
    prodOr eM eN σ τ = -(prodB eM eN).orientation :=
  if_neg h

/-- The product orientation of `M × N`: at `(x, y)`, a product `(b, c)` of bases is positive iff
`b` and `c` are both positive or both negative. -/
def prodOrientation (eM : Basis (Fin a) ℝ E) (eN : Basis (Fin b) ℝ E')
    (o : TangentOrientation I M a) (o' : TangentOrientation I' N b) :
    TangentOrientation (I.prod I') (M × N) (a + b) where
  toFun p := prodOr eM eN (o.toFun p.1) (o'.toFun p.2)
  exists_frame p₀ := by
    obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame p₀.1
    obtain ⟨U', hU', v', hv', s', h'⟩ := o'.exists_frame p₀.2
    let z : M → TangentBundle I M := zeroSection E (TangentSpace I)
    let z' : N → TangentBundle I' N := zeroSection E' (TangentSpace I')
    have cz : Continuous z := Bundle.Trivialization.continuous_zeroSection ℝ
    have cz' : Continuous z' := Bundle.Trivialization.continuous_zeroSection ℝ
    let F : Fin (a + b) → M × N → TangentBundle I M × TangentBundle I' N :=
      fun i p => Sum.elim (fun j => (v j p.1, z' p.2)) (fun j => (z p.1, v' j p.2))
        (finSumFinEquiv.symm i)
    have cF : ∀ i, ContinuousOn (F i) (U ×ˢ U') := by
      intro i
      simp only [F]
      rcases finSumFinEquiv.symm i with j | j
      · exact ((hv j).comp continuousOn_fst fun p hp => hp.1).prodMk
          (cz'.comp continuous_snd).continuousOn
      · exact (cz.comp continuous_fst).continuousOn.prodMk
          ((hv' j).comp continuousOn_snd fun p hp => hp.2)
    have cE := (contMDiff_equivTangentBundleProd_symm (I := I) (M := M) (I' := I') (M' := N)
      (n := 0)).continuous
    refine ⟨U ×ˢ U', prod_mem_nhds hU hU',
      fun i p => (equivTangentBundleProd I M I' N).symm (F i p),
      fun i => cE.comp_continuousOn (cF i), decide (s = s'), fun p hp => ?_⟩
    obtain ⟨bM, hbM, hoM⟩ := h p.1 hp.1
    obtain ⟨bN, hbN, hoN⟩ := h' p.2 hp.2
    refine ⟨prodB bM bN, fun i => ?_, ?_⟩
    · obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective i
      have hB : prodB bM bN (finSumFinEquiv t) = (bM.prod bN) t := by
        rw [prodB, Basis.reindex_apply, Equiv.symm_apply_apply]
      have hF : F (finSumFinEquiv t) p =
          Sum.elim (fun j => (v j p.1, z' p.2)) (fun j => (z p.1, v' j p.2)) t := by
        simp only [F, Equiv.symm_apply_apply]
      refine ⟨?_, ?_⟩
      · change ((F (finSumFinEquiv t) p).1.proj, (F (finSumFinEquiv t) p).2.proj) = p
        rw [hF]
        rcases t with j | j
        · exact Prod.ext (hbM j).1 rfl
        · exact Prod.ext rfl (hbN j).1
      · have e : (prodB bM bN (finSumFinEquiv t) : E × E') =
            ((F (finSumFinEquiv t) p).1.2, (F (finSumFinEquiv t) p).2.2) := by
          rw [hB, hF]
          rcases t with j | j
          · exact Prod.ext (by rw [Basis.prod_apply_inl_fst]; exact (hbM j).2)
              (by rw [Basis.prod_apply_inl_snd]; rfl)
          · exact Prod.ext (by rw [Basis.prod_apply_inr_fst]; rfl)
              (by rw [Basis.prod_apply_inr_snd]; exact (hbN j).2)
        exact e
    · have key := orientation_prodB_eq_iff (V := TangentSpace I p.1) (W := TangentSpace I' p.2)
        eM bM eN bN
      have tM := eq_iff_eq_iff_eq bM bM.orientation eM.orientation (o.toFun p.1)
      have tN := eq_iff_eq_iff_eq bN bN.orientation eN.orientation (o'.toFun p.2)
      rw [decide_eq_true_iff, Bool.eq_iff_iff, ← hoM, ← hoN]
      change (prodB bM bN).orientation = prodOr eM eN (o.toFun p.1) (o'.toFun p.2) ↔ _
      by_cases hc : (eM.orientation = o.toFun p.1 ↔ eN.orientation = o'.toFun p.2)
      · rw [prodOr_of eM eN hc]
        exact key.trans ((iff_congr tM tN).trans (iff_logic_pos hc))
      · rw [prodOr_of_not eM eN hc]
        exact (eq_neg_iff_ne (prodB bM bN) _ _).trans ((not_congr key).trans
          ((not_congr (iff_congr tM tN)).trans (iff_logic_neg hc)))

end ProductOrientation
