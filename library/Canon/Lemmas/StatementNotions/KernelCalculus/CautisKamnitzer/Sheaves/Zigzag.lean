/-
The zigzags of the sheaves of caps and cups.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapPiece
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CompositeTor
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Zigzag
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.ZigzagPairing
import Canon.Lemmas.StatementNotions.KernelCalculus.Abstract.FunctorValue
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.KernelConvolution
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.ConvolutionCyclic

/-!
# The zigzags of the sheaves of caps and cups

The sheaves of a cap and of a cup at different places are Tor-independent on the triple product.
When the composed correspondence is the diagonal with a determined middle chain, and the two line
bundles are paired by a natural map of coordinates of weight `m`, their convolution is the structure
sheaf of the diagonal up to the twist `{m}`.  The two zigzags pair the bundles by the identity and
by moving coordinates up.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_cupData_conv_capData`: the convolution for a pairing of
  weight `m`.
* `KernelCalculus.CautisKamnitzer.nonempty_zigzag_succ`,
  `KernelCalculus.CautisKamnitzer.nonempty_zigzag_castSucc`: the two zigzags for the sheaves.
* `KernelCalculus.CautisKamnitzer.nonempty_cupKernel_conv_capKernel`: Reidemeister's move of type
  zero. -/

noncomputable section

open KernelCalculus.StatementNotions CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram Matrix MonoidalCategory

open scoped TensorProduct

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open Chain

variable {N n : ℕ} (hn : n ≤ N) (hN : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (p q : Fin (n + 1))

/-- **The convolution of a cup with a cap at another place whose composite is the diagonal** is the
diagonal, twisted by the weight of the pairing of the bundles. -/
theorem nonempty_cupData_conv_capData (hpq : (q : ℕ) ≠ p) (m : ℤ)
    (f : ∀ (A : Type) [CommRing A], (Fin 2 × Fin N → A) →ₗ[A] (Fin 2 × Fin N → A))
    (hf : ∀ (A B : Type) [CommRing A] [CommRing B] (g : A →+* B) (v : Fin 2 × Fin N → A),
      g ∘ f A v = f B (g ∘ v))
    (hweight : ∀ (U : ChartSet (n + 2) × ChartSet n × ChartSet n) (v : Fin 2 × Fin N →
      ((chartDiagram hN d w).prod ((chartDiagram hn d w).prod (chartDiagram hn d w))).ring U)
      (k : ℤ),
      (∀ x, v x ∈ ((chartDiagram hN d w).prod
        ((chartDiagram hn d w).prod (chartDiagram hn d w))).piece U (k - torusWeight d w x)) →
      ∀ x, f _ v x ∈ ((chartDiagram hN d w).prod
        ((chartDiagram hn d w).prod (chartDiagram hn d w))).piece U
          (k + m + -torusWeight d w x))
    (hmem : ∀ (C : Type) [CommRing C] (M M' : Chain C N n) (L : Chain C N (n + 2)),
      CapRel p M L → CapRel q M' L → ∀ r ≤ 1, ∀ x ∈ L.member ((p : ℕ) + r),
        f C x ∈ L.member ((q : ℕ) + 1 + r))
    (hunit : ∀ (C : Type) [CommRing C] (M M' : Chain C N n) (L : Chain C N (n + 2)),
      CapRel p M L → CapRel q M' L → ∀ c e c' e', IsStepBasis L p c e →
        IsStepBasis L ((q : ℕ) + 1) c' e' → IsUnit (c' ⬝ᵥ f C e))
    (hcomp : ∀ (A : Type) [CommRing A] (M M' : Chain A N n) (L : Chain A N (n + 2)),
      CapRel p M L → CapRel q M' L → M = M')
    (huniq : ∀ (A : Type) [CommRing A] (M M' : Chain A N n) (L L' : Chain A N (n + 2)),
      CapRel p M L → CapRel q M' L → CapRel p M L' → CapRel q M' L' → L = L')
    (hlift : ∀ (A : Type) [CommRing A] (M : Chain A N n) (v : ℕ → Fin 2),
      M.IsFramedBy (stackFrame v hn) → ∃ L : Chain A N (n + 2),
        CapRel p M L ∧ CapRel q M L ∧ ∃ s, L.IsFramedBy s) :
    Nonempty (((((chartDiagram hn d w).prod (chartDiagram hn d w)).derivedTwist m).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj (cupSheaf hn d w hN q))
      ((DerivedCategory.singleFunctor _ 0).obj (capSheaf hn d w hN p)))) ≅
      (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn d w)) := by
  let := wordOrder (n + 2)
  let X := chartDiagram hn d w
  let Y := chartDiagram hN d w
  choose g hspan hg using exists_compositeCover hn hN hn d w (isClosedRelation_cap p hN)
    (isClosedRelation_cup q hN)
    (Rel₃ := fun _ _ M M' => M = M') exists_ideal_eq
    (fun _ _ _ _ f _ _ h => CapRel.map h hN f) (fun _ _ _ _ f _ _ h => CapRel.map h hN f)
    (fun A _ M L M' h h' => hcomp A M M' L h h')
    (fun A _ M L L' M' h h' k k' => huniq A M M' L L' h h' k k')
    (fun A _ M M' v _ hM _ h => by
      subst h
      exact hlift A M _ hM)
  rw [kernelComp_eq]
  simp only [← functorValue_eq]
  refine Eq.mp ?_ <| Subquotient.nonempty_twist_convolution_iso (X := X) (Y := Y) (Z := X) (m := m)
    (capData hn hN d w p) (cupData hn hN d w q) (diagonalUnitData hn d w)
    (Subquotient.nonempty_convolution_iso_pushforward _ _ fun U => ?_)
    (nonempty_twist_capCup_iso hn hN d w p q _ m rfl f hf hweight hmem
      (fun U => (hg U.2 U.1).1) hunit)
    (hasComponents_compositeIdeal (hasComponents_capIdeal hn hN d w p)
      (hasComponents_cupIdeal hn hN d w q))
    fun V => ⟨_, _, _, _, (Subquotient.isTrivialisedBy_unit V).isCyclicBy_restrictTo _
      (fun h x hx => res_mem_locusIdeal hn hn _ h x hx) (hasComponents_diagonalIdeal hn d w V),
      g V, hspan V, fun s hs => ?_⟩
  · simp only [← functorValue_eq]
    rfl
  · -- the two sheaves are Tor-independent
    obtain ⟨v, hv⟩ := U.1.2
    obtain ⟨c, e, η, hb, he, hc⟩ := exists_isStepBasis_homogeneous hN d w U.1
      (show (p : ℕ) < n + 2 by omega)
    obtain ⟨c', e', η', hb', he', hc'⟩ := exists_isStepBasis_homogeneous hN d w U.1
      (show (q : ℕ) + 1 < n + 2 by omega)
    refine ⟨_, _, _, _, ((isTrivialisedBy_lineData hN d w (k := p.castSucc) hb he hc).pullback
      (Map.snd X Y) (V := (U.2.1, U.1))).isCyclicBy_restrictTo _
        (fun h x hx => res_mem_locusIdeal hn hN _ h x hx)
        (hasComponents_capIdeal hn hN d w p _), _, _, _, _,
      ((isTrivialisedBy_dualLineData hN d w (k := q.succ) hb' he' hc').pullback
        (Map.fst Y X) (V := (U.1, U.2.2))).isCyclicBy_restrictTo _
          (fun h x hx => res_mem_locusIdeal hN hn _ h x hx)
          (hasComponents_cupIdeal hn hN d w q _), ?_⟩
    have hV := isUniversalFor_chartChain hN U.1
    obtain ⟨δ, hδ⟩ := exists_capDivisor hN (show (q : ℕ) + 2 ≤ n + 2 by omega) hV
      (Finset.mem_image_of_mem _ hv)
    obtain ⟨h, hh⟩ := exists_isAwayPiece_capRel (j := (q : ℕ)) (by omega) hN
      (isUniversalFor_chartChain hn U.2.2) hV (Finset.mem_image_of_mem _ hv) hδ
      (I := locusIdeal hN hn (fun _ _ L M => InCapCorrespondence q M L) (U.1, U.2.2))
      fun A _ _ φ => forall_mem_locusIdeal_iff (ha := hN) (hb := hn)
        (Rel := fun _ _ L M => InCapCorrespondence q M L) (isClosedRelation_cup q hN) (U.1, U.2.2) φ
    exact exists_resolution_exactAt_tensorRight
      (R := chartOverlap hn U.2.1) (P := chartOverlap hN U.1) (Q := chartOverlap hn U.2.2)
      (isSMulRegular_iff_right_eq_zero_of_smul.2 fun x hx =>
        capDivisor_eq_zero hN hV (Finset.mem_image_of_mem _ hv) (by omega) hδ hx)
      (isSMulRegular_quotient_capRel (j := (p : ℕ)) (by omega) hN
        (isUniversalFor_chartChain hn U.2.1) hV (Finset.mem_image_of_mem _ hv) (by omega) hpq hδ
        (I := locusIdeal hn hN (fun _ _ M L => InCapCorrespondence p M L) (U.2.1, U.1))
        fun A _ _ φ => forall_mem_locusIdeal_iff (ha := hn) (hb := hN)
          (Rel := fun _ _ M L => InCapCorrespondence p M L) (isClosedRelation_cap p hN)
          (U.2.1, U.1) φ)
      hh
  · rw [GradedRingDiagram.chartPos_of_nonempty hs]
    exact hg V ⟨s, hs⟩

variable {i : ℕ} (hi : i < n)

/-- **The zigzag of a cup and the cap at its right**: the bundles are the same. -/
theorem nonempty_zigzag_succ :
    Nonempty (((((chartDiagram hn d w).prod (chartDiagram hn d w)).derivedTwist 0).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
            (cupSheaf hn d w hN ⟨i, by omega⟩ :))
      ((DerivedCategory.singleFunctor _ 0).obj
            (capSheaf hn d w hN ⟨i + 1, by omega⟩ :)))) ≅
      (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn d w)) := by
  refine nonempty_cupData_conv_capData hn hN d w ⟨i + 1, by omega⟩ ⟨i, by omega⟩
    (by simp) 0 (fun A _ => LinearMap.id) (fun _ _ _ _ _ _ => rfl)
    (fun U v k hv x => by simpa [sub_eq_add_neg] using hv x)
    (fun C _ M M' L _ _ r _ x hx => hx) (fun C _ M M' L _ _ c e c' e' hb hb' => ?_)
    (fun A _ M M' L h h' => ((exists_capRel_capRel_succ_iff hi hN).1 ⟨L, h', h⟩).symm)
    (fun A _ M M' L L' h h' k k' => h'.right_unique k'
      ((h.1 (i + 1) le_rfl).trans (k.1 (i + 1) le_rfl).symm))
    fun A _ M v hM => ?_
  · have h := hb.2.2.1 _ (hb'.2.2.2 e hb.1)
    rw [dotProduct_sub, dotProduct_smul, hb.2.1, smul_eq_mul, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one _ h.symm
  · obtain ⟨L, h, h'⟩ := (exists_capRel_capRel_succ_iff hi hN).2 (rfl : M = M)
    exact ⟨L, h', h, h.exists_frame_right (by omega) hN hM
      ⟨_, h'.1 (i + 1) le_rfl ▸ (M.member_eq_space (k := i + 1) (by omega)).symm ▸
        hM ⟨i + 1, by omega⟩⟩⟩

/-- **The zigzag of a cup and the cap at its left**: `z` matches the bundles, with its weight. -/
theorem nonempty_zigzag_castSucc :
    Nonempty (((((chartDiagram hn d w).prod (chartDiagram hn d w)).derivedTwist d).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
            (cupSheaf hn d w hN ⟨i + 1, by omega⟩ :))
      ((DerivedCategory.singleFunctor _ 0).obj
            (capSheaf hn d w hN ⟨i, by omega⟩ :)))) ≅
      (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn d w)) := by
  refine nonempty_cupData_conv_capData hn hN d w ⟨i, by omega⟩ ⟨i + 1, by omega⟩
    (by simp) d (fun A _ => shiftUp A N) (fun A B _ _ g v => comp_shiftUp g v)
    (fun U v k hv => fun ⟨b, j⟩ => ?_)
    (fun C _ M M' L h h' r hr x hx => ?_) (fun C _ M M' L h h' c e c' e' hb hb' => ?_)
    (fun A _ M M' L h h' => (exists_capRel_capRel_succ_iff hi hN).1 ⟨L, h, h'⟩)
    (fun A _ M M' L L' h h' k k' => h.right_unique k
      ((h'.1 (i + 1) le_rfl).trans (k'.1 (i + 1) le_rfl).symm))
    fun A _ M v hM => ?_
  · rw [shiftUp_apply]
    split_ifs with hj
    · exact zero_mem _
    · convert hv (b, ⟨(j : ℕ) - 1, by omega⟩) using 2
      simp only [torusWeight]
      push_cast [show 1 ≤ (j : ℕ) by omega]
      ring
  · refine L.shiftUp_mem_member (show i + r ≤ n + 2 by omega) (by omega) ?_ hx
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    exacts [h.mem (by omega), h'.mem (by omega)]
  · exact hb.isUnit_shiftUp hb' (by omega) (by omega) (h.mem (by omega)) (h'.mem (by omega))
  · obtain ⟨L, h, h'⟩ := (exists_capRel_capRel_succ_iff hi hN).2 (rfl : M = M)
    exact ⟨L, h, h', h.exists_frame_right (by omega) hN hM
      ⟨_, h'.1 (i + 1) le_rfl ▸ (M.member_eq_space (k := i + 1) (by omega)).symm ▸
        hM ⟨i + 1, by omega⟩⟩⟩

omit d in
/-- **The move of Reidemeister type zero for the kernels**: a cup after the cap next to it, on
either side, is the identity. -/
theorem nonempty_cupKernel_conv_capKernel :
    Nonempty (kernelComp (cupKernel w hN hn ⟨i, by omega⟩)
        (capKernel w hn hN ⟨i + 1, by omega⟩) ≅
      (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn 2 w)) ∧
    Nonempty (kernelComp (cupKernel w hN hn ⟨i + 1, by omega⟩)
        (capKernel w hn hN ⟨i, by omega⟩) ≅
      (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn 2 w)) := by
  let _ := wordOrder (n + 2)
  have key {m a b : ℤ} (h : a + b = m)
      (U : DerivedCategory ((chartDiagram hN 2 w).prod (chartDiagram hn 2 w)).Modules)
      (C : DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hN 2 w)).Modules) :
      kernelComp (((_ : GradedRingDiagram _).derivedTwist b).obj U)
      (((_ : GradedRingDiagram _).derivedTwist a).obj C) ≅
        (((chartDiagram hn 2 w).prod (chartDiagram hn 2 w)).derivedTwist m).obj (kernelComp U C) :=
    ((convolutionTwistLeftIso _ _ _ b).app U).app _ ≪≫
      (GradedRingDiagram.derivedTwist _ b).mapIso (((convolutionTwistRightIso _ _ _ a).app U).app C)
      ≪≫ (derivedTwistAddIso _ h).app _
  exact ⟨(nonempty_zigzag_succ hn hN 2 w hi).map fun e => key (by simp) _ _ ≪≫ e,
    (nonempty_zigzag_castSucc hn hN 2 w hi).map fun e => key (by simp; ring) _ _ ≪≫ e⟩

end KernelCalculus.CautisKamnitzer

end
