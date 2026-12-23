/-
Zero surgery on a component of a link fills its end longitudinally.
-/
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.ImageTube
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LinkFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.PieceClass
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.SlopeFilling
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Zero surgery as a filling

A map of three-manifolds which off a circle is an orientation preserving diffeomorphism onto the
complement of a knot and exchanges the two angles of a punctured tube of the circle carries the
other components of a link through that tube to a link and fills the end at the circle
longitudinally: the parallel bounds in the new solid torus and the meridian runs once round its
core.  Zero surgery gives such maps.

## Main results

* `SeibergWitten.TorsionSide.exists_longitudinalFilling`: the filling.
* `SeibergWitten.TorsionSide.exists_longitudinalMap`: the maps exist.
-/

open scoped Manifold ContDiff Topology
open Set Knot SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}

/-- **A longitudinal map fills the end at the last component longitudinally.** -/
theorem exists_longitudinalFilling {n : ℕ} {L : Link (𝓡 3) M (n + 1)} (T : Tube L)
    (hT : T.PreservesOrientation o) {G : M → Y} {K : Link (𝓡 3) Y 1} (τ : Tube K) (s₁ s₂ : ℤˣ)
    (hs : s₁ * s₂ = -1) (hinj : InjOn G (range (L (Fin.last n)))ᶜ)
    (hloc : ∀ x ∉ range (L (Fin.last n)), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x)
    (hor : ∀ x ∉ range (L (Fin.last n)), o.PreservesAt oY G x)
    (hGC : G '' (range (L (Fin.last n)))ᶜ = (K.complement : Set Y))
    (hformula : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → G (T (Fin.last n) (t, w)) =
      τ 0 (((s₁ : ℤ) : ℝ) * Complex.arg w,
        ‖w‖ • Complex.exp ((((s₂ : ℤ) : ℝ) * t : ℝ) * Complex.I))) :
    ∃ (L' : Link (𝓡 3) Y n) (T' : Tube L') (f : TorusFilling (linkPiece T o) (linkPiece T' oY))
      (g : C(Torus, Circle × ℂ)),
      (∀ i t, L' i t = G (L i.castSucc t)) ∧ (∀ i p, T' i p = G (T i.castSucc p)) ∧
        T'.PreservesOrientation oY ∧ f.slot = Fin.last n ∧
        (∀ x : L.complement, (f.incl x).1 = G x) ∧ f.IsSlopeStandard ∧
        f.solidTorus.comp g = f.incl.comp ((linkPiece T o).torus f.slot) ∧
        integralH1.map (ContinuousMap.fst.comp g)
            (integralH1.map meridianCurve integralH1.circleGenerator) =
          (s₁ : ℤ) • integralH1.circleGenerator ∧
        integralH1.map (ContinuousMap.fst.comp g)
            (integralH1.map parallelCurve integralH1.circleGenerator) = 0 := by
  have hother : ∀ (i : Fin n) p, T i.castSucc p ∉ range (L (Fin.last n)) := by
    rintro i p ⟨t, e⟩
    rw [← T.core] at e
    exact (Fin.castSucc_lt_last i).ne' (T.injective e).1
  have hpunct : ∀ (t : ℝ) {w : ℂ}, w ≠ 0 → T (Fin.last n) (t, w) ∉ range (L (Fin.last n)) := by
    rintro t w hw ⟨a, e⟩
    rw [← T.core] at e
    exact hw (T.injective e).2.1.symm
  have hcomp : ∀ x ∈ L.complement, x ∉ range (L (Fin.last n)) := fun x hx ⟨t, e⟩ =>
    (L.mem_complement x).1 hx _ t e
  -- the two angles are exchanged
  have hG : ∀ (a b : ℝ) (r : ℝ), 0 < r → G (T (Fin.last n) (a, r • (Circle.exp b : ℂ))) =
      τ 0 (((s₁ : ℤ) : ℝ) * b, r • (Circle.exp (((s₂ : ℤ) : ℝ) * a) : ℂ)) := fun a b r hr => by
    rw [hformula _ _ (smul_ne_zero hr.ne' (Circle.coe_ne_zero _))]
    have harg : Circle.exp (Complex.arg (r • (Circle.exp b : ℂ))) = Circle.exp b := by
      rw [Complex.real_smul, Complex.arg_real_mul _ hr, Circle.exp_arg]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 harg
    refine τ.apply_eq_iff.2 ⟨rfl, ?_, (s₁ : ℤ) * m, ?_⟩
    · rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hr, Circle.coe_exp]
    · rw [hm]
      push_cast
      ring
  have hslot : G '' (T (Fin.last n) '' {p | p.2 ≠ 0}) = τ 0 '' {p | p.2 ≠ 0} := by
    ext x
    constructor
    · rintro ⟨_, ⟨⟨a, w⟩, hw, rfl⟩, rfl⟩
      exact ⟨_, smul_ne_zero (norm_ne_zero_iff.2 hw) (Complex.exp_ne_zero _),
        (hformula a w hw).symm⟩
    · rintro ⟨⟨t, w⟩, hw, rfl⟩
      refine ⟨_, ⟨(((s₂ : ℤ) : ℝ) * Complex.arg w,
        ‖w‖ • (Circle.exp (((s₁ : ℤ) : ℝ) * t) : ℂ)),
        smul_ne_zero (norm_ne_zero_iff.2 hw) (Circle.coe_ne_zero _), rfl⟩, ?_⟩
      have h1 : ∀ (u : ℤˣ) (a : ℝ), ((u : ℤ) : ℝ) * (((u : ℤ) : ℝ) * a) = a := fun u a => by
        rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          Int.cast_one, one_mul]
      rw [hG _ _ _ (norm_pos_iff.2 hw), h1, h1, Circle.coe_exp, Complex.real_smul,
        Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨L', T', hL', hT', hT'o⟩ := exists_imageTube T hT hinj hloc hor
  have himg : G '' L.complement = (L'.complement : Set Y) \ K.carrier := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(L'.mem_complement _).2 fun i t e => ?_, hGC.le ⟨x, hcomp x hx, rfl⟩⟩
      rw [hL'] at e
      exact (L.mem_complement x).1 hx i.castSucc t
        ((T.core _ _).symm.trans (hinj (hother i _) (hcomp x hx)
          ((congrArg G (T.core _ t)).trans e)))
    · rintro ⟨hy, hyK⟩
      obtain ⟨x, hx, rfl⟩ := hGC.ge hyK
      refine ⟨x, (L.mem_complement x).2 fun i t e => ?_, rfl⟩
      cases i using Fin.lastCases with
      | last => exact hx ⟨t, e⟩
      | cast i => exact (L'.mem_complement _).1 hy i t ((hL' i t).trans (congrArg G e))
  have hτ : range (τ 0) ⊆ L'.complement := by
    rintro _ ⟨⟨t, w⟩, rfl⟩
    refine (L'.mem_complement _).2 fun i a e => ?_
    have e' : G (T i.castSucc (a, 0)) = τ 0 (t, w) :=
      (congrArg G (T.core _ a)).trans ((hL' i a).symm.trans e)
    by_cases hw : w = 0
    · rw [hw, τ.core] at e'
      exact hGC.le ⟨_, hother i _, rfl⟩ (mem_iUnion.2 ⟨0, t, e'.symm⟩)
    · obtain ⟨_, ⟨⟨a', w'⟩, hw', rfl⟩, hx⟩ := hslot.ge ⟨(t, w), hw, rfl⟩
      exact (Fin.castSucc_lt_last i).ne
        (T.injective (hinj (hother i _) (hpunct a' hw') (e'.trans hx.symm))).1
  refine ⟨L', T',
    linkFilling T o T' oY τ G (Fin.last n) (finSuccAboveEquiv (Fin.last n)).symm
      (hinj.mono hcomp) (fun x hx => hloc x (hcomp x hx)) (fun x hx => hor x (hcomp x hx))
      himg hτ (fun i p _ => ?_) hslot,
    ⟨fun z => (Circle.zpowMap s₁ z.2, (Circle.zpowMap s₂ z.1 : ℂ)),
      ((Circle.zpowMap s₁).continuous.comp continuous_snd).prodMk
        (continuous_subtype_val.comp ((Circle.zpowMap s₂).continuous.comp continuous_fst))⟩,
    hL', hT', hT'o, rfl, fun _ => rfl,
    ⟨0, (s₂ : ℤ), (s₁ : ℤ), 0, ?_, fun x => Subtype.ext ?_⟩, ContinuousMap.ext ?_, ?_, ?_⟩
  · rw [hT']
    show G (T i.1 p) = G (T (Fin.castSucc _) p)
    rw [finSuccAboveEquiv_symm_apply_last, Fin.castSucc_castLT]
  · rw [zero_mul, zero_sub, mul_comm, ← Units.val_mul, hs]
    rfl
  · obtain ⟨⟨z, z'⟩, σ⟩ := x
    obtain ⟨a, rfl⟩ := (⟨Complex.arg z, Circle.exp_arg z⟩ : ∃ a, Circle.exp a = z)
    obtain ⟨b, rfl⟩ := (⟨Complex.arg z', Circle.exp_arg z'⟩ : ∃ b, Circle.exp b = z')
    rw [slopeDiffeomorph_exp]
    show G (T (Fin.last n) (Complex.arg (Circle.exp (_ + _) : ℂ),
        Real.exp (-σ) • (Circle.exp (_ + _) : ℂ))) =
      solidMap τ 0 (Circle.exp a, Real.exp (-σ) • (Circle.exp b : ℂ))
    rw [T.apply_arg_exp, solidMap_exp, hG _ _ _ (Real.exp_pos _)]
    simp only [Int.cast_zero, zero_mul, add_zero, zero_add]
    rw [← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
      ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul,
      one_mul]
  · rintro ⟨z, z'⟩
    obtain ⟨a, rfl⟩ := (⟨Complex.arg z, Circle.exp_arg z⟩ : ∃ a, Circle.exp a = z)
    obtain ⟨b, rfl⟩ := (⟨Complex.arg z', Circle.exp_arg z'⟩ : ∃ b, Circle.exp b = z')
    refine Subtype.ext ?_
    show solidMap τ 0 (Circle.exp b ^ (s₁ : ℤ), ((Circle.exp a ^ (s₂ : ℤ) : Circle) : ℂ)) =
      G (T (Fin.last n) (Complex.arg (Circle.exp a : ℂ), Real.exp (-0) • (Circle.exp b : ℂ)))
    rw [T.apply_arg_exp, hG _ _ _ (Real.exp_pos _), neg_zero, Real.exp_zero, one_smul,
      ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, solidMap_exp]
  · rw [← integralH1.map_comp_apply, ← integralH1.map_zpowMap_circleGenerator]
    rfl
  · rw [← integralH1.map_comp_apply]
    refine Eq.trans ?_ (zero_zsmul integralH1.circleGenerator)
    rw [← integralH1.map_zpowMap_circleGenerator]
    exact congrArg (fun γ : C(Circle, Circle) => integralH1.map γ integralH1.circleGenerator)
      (ContinuousMap.ext fun z => show (1 : Circle) ^ (s₁ : ℤ) = z ^ (0 : ℤ) from
        (one_zpow _).trans (zpow_zero z).symm)

omit [SecondCountableTopology M] in
/-- **Longitudinal maps exist**: zero surgery on a knot of a closed oriented three-manifold. -/
theorem exists_longitudinalMap {L : Link (𝓡 3) M 1} (T : Tube L)
    (hT : T.PreservesOrientation o) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : SecondCountableTopology Y)
      (_ : CompactSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (oY : Manifold.Orientation (𝓡 3) Y) (G : M → Y)
      (K : Link (𝓡 3) Y 1) (τ : Tube K) (s₁ s₂ : ℤˣ),
      s₁ * s₂ = -1 ∧ InjOn G (range (L 0))ᶜ ∧
        (∀ x ∉ range (L 0), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x) ∧
        (∀ x ∉ range (L 0), o.PreservesAt oY G x) ∧
        G '' (range (L 0))ᶜ = (K.complement : Set Y) ∧
        ∀ (t : ℝ) (w : ℂ), w ≠ 0 → G (T 0 (t, w)) =
          τ 0 (((s₁ : ℤ) : ℝ) * Complex.arg w,
            ‖w‖ • Complex.exp ((((s₂ : ℤ) : ℝ) * t : ℝ) * Complex.I)) := by
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery ⟨M, o⟩ T hT
    (p := 0) (q := 1) fun _ => isCoprime_one_right
  obtain ⟨G, hG⟩ :=
    (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap o T 0 1 N.orientation).1 hN
  have hcompl : ((range (L 0))ᶜ : Set M) = L.complement := by
    ext x
    rw [mem_compl_iff, SetLike.mem_coe, L.mem_complement]
    exact ⟨fun h i t e => h ⟨t, Subsingleton.elim i 0 ▸ e⟩, fun h ⟨t, e⟩ => h 0 t e⟩
  have hinj := hG.injOn
  obtain ⟨-, -, h, r, s, he, hes, ⟨oU, hoU, hoe⟩, hhs, hho, hcov, hdet, hglue, -, -⟩ := hG
  have hr : r 0 = -1 := by
    have := hdet 0
    simp only [Pi.zero_apply, Pi.one_apply, mul_zero, one_mul] at this
    omega
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨K, τ, hτh⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hhs hbh hdet hglue
  have hrange := Manifold3.SurgeryData.range_eq_complement he.isInducing
    (fun i => (hhs i).continuous) hcov hglue
    (fun i t => show K i t = h i (t, 0) by rw [← τ.core, hτh])
  have hlocS : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun y : L.complement => G y := fun y =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun _ => hes.contMDiffAt)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hoe y))
  refine ⟨N.carrier, N.topologicalSpace, N.t2Space,
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.carrier,
    N.compactSpace, N.chartedSpace, N.isManifold, N.orientation, G, K, τ.twist fun i => -s i,
    -1, 1, by simp, hcompl ▸ hinj, fun x hx => ?_, fun x hx => ?_, ?_, fun t w hw => ?_⟩
  · exact Manifold.isLocalDiffeomorphAt_of_comp_right (j := Subtype.val)
      (w := (⟨x, hcompl.le hx⟩ : L.complement))
      (Manifold.isLocalDiffeomorph_subtype_val _ _) (hlocS ⟨x, hcompl.le hx⟩)
  · have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ G x :=
      contMDiffAt_subtype_iff.1 (hes (⟨x, hcompl.le hx⟩ : L.complement))
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
      (hoU ⟨x, hcompl.le hx⟩) (hoe ⟨x, hcompl.le hx⟩) (h1.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  · rw [hcompl, ← hrange, image_eq_range]
    rfl
  · obtain ⟨u, hu⟩ : ∃ u : ℝ, Real.exp u = ‖w‖ := ⟨_, Real.exp_log (norm_pos_iff.2 hw)⟩
    have hy : T 0 (t, w) ∈ L.complement := T.mem_complement 0 t hw
    refine (hglue 0 ⟨_, hy⟩ (-Complex.arg w) u (t + s 0 * Complex.arg w) ?_).trans ?_
    · show T 0 (t, w) = _
      refine congrArg (T 0) (Prod.ext ?_ ?_)
      · simp
      · rw [Complex.exp_add, ← Complex.ofReal_exp, hu]
        simp [hr, Complex.norm_mul_exp_arg_mul_I]
    · rw [← hτh, Knot.Tube.twist_apply, Complex.exp_add, ← Complex.ofReal_exp, hu]
      push_cast
      simp only [neg_mul, one_mul, Complex.real_smul]
      rw [mul_left_comm, ← Complex.exp_add]
      ring_nf

end SeibergWitten.TorsionSide

end
