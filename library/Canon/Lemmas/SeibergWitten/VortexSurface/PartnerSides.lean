/-
A holomorphic curve and its partner as the sides of an exchange.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedSides
import Canon.Lemmas.SeibergWitten.VortexSurface.StripsOfCopies

/-!
# The sides of a curve and its partner

A holomorphic curve and its partner can be exchanged in the cores of two copies of a manifold. So
the complex structure which exchanges the fields over both copies, and the functions on both strips,
exists for all data with opposite frames.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.HasPartner.areSides`: **the sides of the exchange fit.**
-/

open FloerAnalysis Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {D : DataPath Y V} {D' : DataPath Y V'} {t : V} {t' : V'} {g m : ℕ}
  {B : Bool → Matrix (Fin g) (Fin g) ℝ} {Z : StripSize g} {f : ℂ → ℝ} {θ : ℝ → Y → ℝ}
  {G : Fin m → ℝ → ℝ → Y → SpinorPair} {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {Q : Partner Y g}
  {X : WideCurve Y g} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {η : Fin g → ℝ → ℝ}

omit [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] in
/-- The functions of one copy. -/
private theorem CurveCopy.IsExchangeable.isSmooth {P : CurveCopy Y g} (h : P.IsExchangeable Z f G) :
    P.toExchangeSide.IsSmooth where
  contMDiff_sine := h.contMDiff_sine
  contMDiff_unitField := h.contMDiff_unitField
  sq_add_sq := h.sq_add_sq
  dotProduct_self hy := (h.dotProduct_self hy 0).1

/-- **A curve and its partner** are the sides of an exchange. -/
theorem WideCurve.HasPartner.areSides (h : X.HasPartner he u w Z f θ G A φ Q)
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hη : IsEdgeCutoff Z.p₁ Z.q η) (hB : Q.first.Mixes B)
    (hD : AreOpposite e (D.datum t).frame u (D.datum t).field 0 0)
    (hD' : AreOpposite Q.frame (D'.datum t').frame Q.field (D'.datum t').field 0 0) :
    ExchangeSide.AreSides (D.datum t) (D'.datum t') Z B Q.first Q.toExchangeSide where
  exists_isStripExchange := ⟨_, h.isExchangeable.isStripExchange hB⟩
  lt := by linarith
  sine₁_eq_zero j := by
    have h1 := hX.hasBarriers.left j
    have h2 := hX.hasBarriers.right j
    have h3 {x : ℝ} (hx : x ∈ Icc (Z.p₁ j false) (Z.p₁ j true)) :
        x ∈ Ioo (Z.q j false) (Z.q j true) := by
      by_contra h3
      exact zero_ne_one ((hη.eq_zero h3).symm.trans (hη.eq_one hx))
    have h4 := Z.le j
    have h5 := h3 (left_mem_Icc.2 (by linarith))
    have h6 := h3 (right_mem_Icc.2 (by linarith))
    have h7 := Z.r_pos
    exact ⟨h.isExchangeable.sine₁_eq_zero (j := j) fun h => by linarith [h.1, h5.1],
      h.isExchangeable.sine₁_eq_zero (j := j) fun h => by linarith [h.2, h6.2]⟩
  areCores := by
    have h1 {i k : Fin g × Bool} (hik : Matrix.blockDiagonal (fun s => (B s)ᵀ) k i ≠ 0) :
        k.2 = i.2 ∧ Q.first.mixed i.2 i.1 k.1 := by
      rw [Matrix.blockDiagonal_apply] at hik
      obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hik
      exact ⟨h1, hB.mixed (h1 ▸ h2)⟩
    refine ⟨fun k i => h.areExchanged.source_eq i.1 k.1 i.2 k.2, h.isExchangeable.disjoint,
      h.isExchangeable'.disjoint, fun {k i} hik => ?_, h.isExchangeable.contMDiff_cosine,
      h.isExchangeable'.contMDiff_cosine.neg, ?_, ?_, fun {k i} hik p hp => ?_⟩
    · obtain ⟨k, s⟩ := k
      obtain ⟨rfl, h2⟩ := h1 hik
      have h3 := h.areExchanged.isFrameIdentification h2
      refine ⟨h3.contMDiffOn, h3.contMDiffOn_symm, fun x hx n => ?_⟩
      rw [hD.frame, hD'.frame]
      exact (map_neg _ _).trans (congrArg Neg.neg (h3.mfderiv_eq x hx n))
    · exact h.isExchangeable.tsupport_subset.trans (iUnion_subset fun i => iUnion_subset fun s =>
        subset_iUnion (fun i : Fin g × Bool => (Q.first.handle i.1 i.2).target) (i, s))
    · have h2 : tsupport (-Q.cosine) = tsupport Q.cosine := by
        rw [tsupport, Function.support_neg, tsupport]
      exact h2.le.trans (h.isExchangeable'.tsupport_subset.trans (iUnion_subset fun i =>
        iUnion_subset fun s =>
          subset_iUnion (fun i : Fin g × Bool => (Q.handle i.1 i.2).target) (i, s)))
    · obtain ⟨k, s⟩ := k
      obtain ⟨rfl, h2⟩ := h1 hik
      exact neg_eq_iff_eq_neg.2 (h.areExchanged.eq h2 hp).2.1
  isSmooth := h.isExchangeable.isSmooth
  isSmooth' := h.isExchangeable'.isSmooth
  eq hij x hx _ := by
    obtain ⟨h1, -, h2, h3, -⟩ := h.areExchanged.eq (hB.mixed hij) hx
    exact ⟨h2, h3, (congrFun (hD'.direction Q.isFrame _) _).trans
      (h1.trans (congrFun (hD.direction he _) _).symm)⟩

end SeibergWitten.VortexSurface
