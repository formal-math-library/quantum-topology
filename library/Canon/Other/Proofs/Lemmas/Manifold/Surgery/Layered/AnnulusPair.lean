import Canon.Other.Proofs.Lemmas.Knot.Linking.LoopReparam
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.MovedComponent
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Annulus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.LevelCore

/-!
# Sliding the lowest band across an annulus below

If the cores of the two lowest bands cobound an annulus below and both bands are positive, the
lowest component of the layered link moves onto the second band at the lowest level, and keeps
the sense of its framing.

## Main results

* `LayerCollar.isIsotopicUnoriented_layeredLink_cons_cons`.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff
open Canon.GaussIntegral

namespace Canon

namespace LayerCollar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (c : LayerCollar F)

/-- Two positive bands of opposite signs whose cores cobound an annulus below form the same
unoriented framed link at the lowest levels as the second band and its inverse. -/
theorem isIsotopicUnoriented_layeredLink_cons_cons [PreconnectedSpace F]
    {o : ManifoldOrientation (𝓡 2) F} {x y : SignedBand F} (hx : x.IsPositive o)
    (hy : y.IsPositive o) (hs : x.sign = -y.sign) (h : c.CoboundAnnulusBelow x.core y.core)
    (v : List (SignedBand F)) :
    (c.layeredLink (x :: y :: v)).IsIsotopicUnoriented
      (c.layeredLink (y.inverse :: y :: v)) := by
  obtain ⟨hxy, hmov⟩ := h
  -- the cores met by the moving component lie in a compact set of levels
  set K : Set (EuclideanSpace ℝ (Fin 3)) := (range (c.levelCore x 1) ∪ range (c.levelCore y 1)) ∪
    ⋃ i : Fin (y :: v).length, range (c.levelCore (y :: v)[i] ((i : ℕ) + 1 : ℕ)) with hKdef
  have hKc : IsCompact K := by
    have hc : ∀ b z, IsCompact (range (c.levelCore b z)) := fun b z =>
      (c.periodic_levelCore b z).compact_of_continuous one_ne_zero
        ((c.contDiff_levelCore b).continuous.comp (continuous_const.prodMk continuous_id))
    exact ((hc x 1).union (hc y 1)).union (isCompact_iUnion fun i => hc _ _)
  have hKs : K ⊆ c.toFun '' (univ ×ˢ Ioi 0) := by
    have hs' : ∀ (b : SignedBand F) (z : ℝ), 0 < z →
        range (c.levelCore b z) ⊆ c.toFun '' (univ ×ˢ Ioi 0) := fun b z hz => by
      rintro _ ⟨t, rfl⟩
      exact ⟨(b.core t, z), ⟨mem_univ _, hz⟩, (c.levelCore_apply b z t).symm⟩
    exact union_subset (union_subset (hs' x 1 one_pos) (hs' y 1 one_pos))
      (iUnion_subset fun i => hs' _ _ (Nat.cast_pos.2 (Nat.succ_pos _)))
  obtain ⟨a, ha, hap, hfam, ha0, ha1⟩ := hmov K hKc hKs
  have himage : ∀ b : SignedBand F,
      (fun p => c.toFun (p, (0 : ℝ))) '' b.core.range = range (c.levelCore b 0) := fun b => by
    rw [SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext fun t => (c.levelCore_apply b 0 t).symm)
  rw [himage] at ha0 ha1
  have hcs : ∀ b z, ContDiff ℝ ∞ (c.levelCore b z) := fun b z =>
    (c.contDiff_levelCore b).comp (contDiff_const.prodMk contDiff_id)
  -- the family starts with the parameter of the first core
  obtain ⟨A, hA, hAp, hAsub, hAf, hA0⟩ := exists_family_with_start ha hap
    (fun u hu => ⟨(hfam u hu).1, (hfam u hu).2.1⟩) (hcs x 0) (c.periodic_levelCore x 0)
    (c.deriv_thickBand_ne_zero x 0) (fun s t => c.exists_int_of_levelCore_eq x 0) ha0.ge
  have hAne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (b : SignedBand F) (z : ℝ), range (c.levelCore b z) ⊆ K →
      ∀ s t, A u s ≠ c.levelCore b z t := fun u hu b z hz s t e =>
    disjoint_left.1 (hfam u hu).2.2 (hAsub u ▸ ⟨s, rfl⟩) (hz ⟨t, e.symm⟩)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨r, g, hg⟩ := exists_circleReparam (hA.comp (contDiff_const.prodMk contDiff_id))
    (hcs y 0) (hAp 1) (c.periodic_levelCore y 0) (hAf 1 h1).1 (c.deriv_thickBand_ne_zero y 0)
    (hAf 1 h1).2 (fun s t => c.exists_int_of_levelCore_eq y 0) (((hAsub 1).trans ha1).le)
  -- the two framings along the levels have one framing number
  have hlink : loopLinking (c.levelCore x 0) (c.levelCore x 1) =
      loopLinking (c.levelCore y 0) (c.levelCore y 1) := by
    have hdisj : ∀ {b b' : SignedBand F} {z z' : ℝ},
        z ≠ z' ∨ Disjoint b.core.range b'.core.range →
        AreDisjointLoops (c.levelCore b z) (c.levelCore b' z') := fun {b b' z z'} hne =>
      ⟨(hcs b z).of_le (by simp), (hcs b' z').of_le (by simp), c.periodic_levelCore b z,
        c.periodic_levelCore b' z', c.levelCore_ne b z hne⟩
    have hbK : ∀ b : SignedBand F, b = x ∨ b = y → range (c.levelCore b 1) ⊆ K := by
      rintro b (rfl | rfl)
      exacts [fun p hp => .inl (.inl hp), fun p hp => .inl (.inr hp)]
    have hmove : ∀ b : SignedBand F, b = x ∨ b = y → loopLinking (c.levelCore x 0)
      (c.levelCore b 1) =
        (if r then -1 else 1) * loopLinking (c.levelCore y 0) (c.levelCore b 1) := fun b hb => by
      rw [← loopLinking_eq_sign_mul (hdisj (Or.inl zero_ne_one)) r g hg, ← hA0]
      exact loopLinking_eq_of_homotopy (Γ := A) (Δ := fun _ => c.levelCore b 1) hA.continuous
        ((hcs b 1).continuous.comp continuous_snd) hAp (fun _ => c.periodic_levelCore b 1)
        fun u hu => hAne u hu b 1 (hbK b hb)
    have hswap : loopLinking (c.levelCore y 0) (c.levelCore x 1) =
        loopLinking (c.levelCore x 0) (c.levelCore y 1) := by
      rw [← (hdisj (b := x) (b' := y) (z := 0) (z' := 1) (Or.inr hxy)).loopLinking_comm]
      have := loopLinking_eq_of_homotopy (Γ := fun u t => c.levelCore y u t)
        (Δ := fun u t => c.levelCore x (1 - u) t) (c.contDiff_levelCore y).continuous
        ((c.contDiff_levelCore x).continuous.comp
          (g := fun p : ℝ × ℝ => c.levelCore x p.1 p.2) (f := fun p : ℝ × ℝ => (1 - p.1, p.2))
          ((continuous_const.sub continuous_fst).prodMk continuous_snd))
        (fun u => c.periodic_levelCore y u) (fun u => c.periodic_levelCore x _)
        fun u _ => c.levelCore_ne y u (Or.inr hxy.symm)
      simpa using this
    rw [hmove x (.inl rfl), hswap, hmove y (.inr rfl), ← mul_assoc]
    cases r <;> simp
  obtain ⟨σ, hσ⟩ := c.exists_hand o
  have hcurve : ∀ (b : SignedBand F) (w : List (SignedBand F)),
      (c.layeredLink (b :: w)).curve ⟨0, Nat.succ_pos _⟩ = c.levelCore b 0 := fun b w =>
    funext fun t => by simp [layeredLink, levelCore]
  have hframe : ∀ (b : SignedBand F) (w : List (SignedBand F)),
      (c.layeredLink (b :: w)).framing ⟨0, Nat.succ_pos _⟩ =
        fun t => fderiv ℝ (c.thickBand b 0) ((t, 0), 0) (turn b.sign t) := fun b w =>
    funext fun t => by simp [layeredLink]
  let i₀ : Fin (c.layeredLink (x :: y :: v)).numComponents := ⟨0, Nat.succ_pos _⟩
  have hk : -((x.sign * σ : ℤˣ) : ℤ) = -((y.inverse.sign * σ : ℤˣ) : ℤ) := by
    rw [hs]
    rfl
  refine SpatialFramedLink.isIsotopicUnoriented_of_moved
    (P := c.layeredLink (x :: y :: v)) (Q := c.layeredLink (y.inverse :: y :: v))
    (Equiv.refl _) i₀ (fun i hi => ?_) hA hAp
    (fun u hu => ⟨(hAf u hu).1, (hAf u hu).2, fun i hi s t => ?_⟩) ?_ ?_
    (v := c.rise x 0) (w := c.rise y.inverse 0)
    (n := loopLinking (c.levelCore x 0) (c.levelCore x 1)) (k := -((x.sign * σ : ℤˣ) : ℤ))
    ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨_ | i, hlt⟩ := i
    · exact absurd rfl hi
    · exact ⟨rfl, rfl⟩
  · obtain ⟨_ | i, hlt⟩ := i
    · exact absurd rfl hi
    · exact hAne u hu _ _
        (fun p hp => Or.inr (mem_iUnion.2 ⟨⟨i, Nat.lt_of_succ_lt_succ hlt⟩, hp⟩)) s t
  · exact hA0.trans (hcurve x _).symm
  · refine (((hAsub 1).trans ha1).le).trans (le_of_eq (congrArg range ?_))
    exact (hcurve y.inverse _).symm
  · exact (hcurve x _).symm ▸ c.isFraming_rise x 0
  · exact (hcurve y.inverse _).symm ▸ c.isFraming_rise y.inverse 0
  · refine (hcurve x _).symm ▸ ?_
    simpa using c.hasPushOffLinking_rise x 0
  · refine (hcurve y.inverse _).symm ▸ ?_
    have := c.hasPushOffLinking_rise y.inverse 0
    rwa [show loopLinking (c.levelCore y.inverse 0) (c.levelCore y.inverse (0 + 1)) =
      loopLinking (c.levelCore x 0) (c.levelCore x 1) by rw [hlink, zero_add]; rfl] at this
  · exact (hcurve x _).symm ▸ (hframe x _).symm ▸
      c.isTurnedBy_turn (b := x) (z := 0) fun t => hσ x hx 0 _
  · rw [hk]
    exact (hcurve y.inverse _).symm ▸ (hframe y.inverse _).symm ▸
      c.isTurnedBy_turn (b := y.inverse) (z := 0) fun t => hσ y.inverse hy 0 _

end LayerCollar

end Canon

end
