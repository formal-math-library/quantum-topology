/-
The classes of the exterior of a crossing and of its fillings along a turn of the circle.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.MappedFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.PieceClass
import Mathlib.Algebra.BigOperators.Fin

/-!
# Classes of the exterior of a crossing

The last component of the link is the circle of a crossing, the one before it the auxiliary knot.
When the circle has framing zero, links the rest of the link zero times in all and the auxiliary
knot `σ` times, filling it by a turn of its tube `q` times takes its plane of classes to `ℤ` by
the slope `(x, y) ↦ y - q σ x`, and the core to `σ`.

## Main definitions

* `SeibergWitten.TorsionSide.crossingValue`, `SeibergWitten.TorsionSide.filledValue`

## Main results

* `SeibergWitten.TorsionSide.TubeTurn.preservesOrientation_tube`
* `SeibergWitten.TorsionSide.TubeTurn.exists_slopeHom`: the classes of the filled piece.
-/

open scoped Manifold ContDiff Topology
open Set Knot SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

/-- A curve on the filled torus which runs in the solid torus as `g` has the class of the core
times the turns of `g`. -/
theorem TorusFilling.inclH_torusCurve {E M : TorusManifold} (f : TorusFilling E M)
    (γ : C(Circle, Torus)) (g : C(Circle, Circle × ℂ))
    (hg : (f.incl.comp (E.torus f.slot)).comp γ = f.solidTorus.comp g) :
    f.inclH (E.classMap (integralH1.map (E.torus f.slot)
      (integralH1.map γ integralH1.circleGenerator))) =
      M.classMap (integralH1.map (f.solidTorus.comp (zeroSection Circle ℂ))
        (integralH1.map (ContinuousMap.fst.comp g) integralH1.circleGenerator)) := by
  rw [TorusFilling.inclH, TorusManifold.mapH_classMap, ← integralH1.map_comp_apply,
    ← integralH1.map_comp_apply, hg, integralH1.map_eq_of_homotopic
      ((ContinuousMap.Homotopic.refl f.solidTorus).comp (homotopic_zeroSection g)),
    ← ContinuousMap.comp_assoc, integralH1.map_comp_apply]

section Classes

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] {n : ℕ}
  {L : Link (𝓡 3) M (n + 1)} {T : Tube L} {o : Manifold.Orientation (𝓡 3) M} {q : ℤ} {F : M → M}
  (h : TubeTurn T o q F)

theorem TubeTurn.inclH_linkMeridian_last :
    h.filling.inclH (linkMeridian T o (Fin.last n)) = (-q) • h.filling.core := by
  let g : C(Circle, Circle × ℂ) :=
    ⟨fun z => (Circle.zpowMap (-q) z, (z : ℂ)), by fun_prop⟩
  refine (h.filling.inclH_torusCurve meridianCurve g
    (ContinuousMap.ext fun z => Subtype.ext ?_)).trans ?_
  · show F (punctMap T (Fin.last n) (((1 : Circle), z), 0)) =
      solidMap (T.componentTube (Fin.last n)) 0 (Circle.zpowMap (-q) z, (z : ℂ))
    rw [punctMap, neg_zero, Real.exp_zero, one_smul, h.apply_tube _ _ (Circle.coe_ne_zero z)]
    have hz : Circle.zpowMap (-q) z = Circle.exp (-q * Complex.arg z) := by
      conv_lhs => rw [← Circle.exp_arg z]
      show Circle.exp (Complex.arg z) ^ (-q) = _
      rw [← Circle.exp_zsmul, zsmul_eq_mul]
      push_cast
      rfl
    rw [hz, solidMap_exp]
    simp only [Circle.coe_one, Complex.arg_one, zero_sub, neg_mul]
    rfl
  · rw [show ContinuousMap.fst.comp g = Circle.zpowMap (-q) from rfl,
      integralH1.map_zpowMap_circleGenerator, map_zsmul, map_zsmul]
    rfl

theorem TubeTurn.inclH_linkParallel_last :
    h.filling.inclH (linkParallel T o (Fin.last n)) = h.filling.core := by
  let g : C(Circle, Circle × ℂ) := ⟨fun z => (z, 1), by fun_prop⟩
  refine (h.filling.inclH_torusCurve parallelCurve g
    (ContinuousMap.ext fun z => Subtype.ext ?_)).trans ?_
  · show F (punctMap T (Fin.last n) ((z, (1 : Circle)), 0)) =
      solidMap (T.componentTube (Fin.last n)) 0 (z, 1)
    rw [punctMap, neg_zero, Real.exp_zero, one_smul, Circle.coe_one,
      h.apply_tube _ _ one_ne_zero, Complex.arg_one, mul_zero, sub_zero]
    rfl
  · rw [show ContinuousMap.fst.comp g = ContinuousMap.id Circle from rfl, integralH1.map_id]
    rfl

theorem TubeTurn.inclH_linkMeridian_castSucc (i : Fin n) :
    h.filling.inclH (linkMeridian T o i.castSucc) = linkMeridian h.tube o i := by
  have hi : (finSuccAboveEquiv (Fin.last n)).symm
      ⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩ = i := by
    rw [finSuccAboveEquiv_symm_apply_last, Fin.castLT_castSucc]
  rw [linkMeridian, TorusFilling.inclH, TorusManifold.mapH_classMap, linkMeridian,
    ← integralH1.map_comp_apply]
  refine congrArg (fun u => TorusManifold.classMap _ (integralH1.map u _)) ?_
  exact (h.filling.inclH_torus ⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩).trans
    (congrArg (linkPiece h.tube o).torus hi)

end Classes


/-- The values on the meridians of the link, the auxiliary knot and the circle. -/
def crossingValue (n : ℕ) : Fin (n + 2) → ℤ × (ℤ × ℤ) :=
  Fin.snoc (Fin.snoc (fun _ => (1, (0, 0))) (0, (0, 1))) (0, (1, 0))

/-- The values on the meridians of the link and the auxiliary knot. -/
def filledValue (n : ℕ) : Fin (n + 1) → ℤ × ℤ :=
  Fin.snoc (fun _ => (1, 0)) (0, 1)

variable {n : ℕ} {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 2)} {T :
  Tube L}
  {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The value on the parallel of a circle of framing zero. -/
theorem sum_linkingMatrix_last {G : Type} [AddCommGroup G] (a : Fin n → G) (b c x : G) (σ : ℤ)
    (hzero : (T.corePair (Fin.last (n + 1))).sphereLinkingNumber 0 1 = 0)
    (hσ : L.sphereLinkingNumber (Fin.last (n + 1)) (Fin.last n).castSucc = σ)
    (ha : ∀ i, a i = c)
    (hsum : ∑ i : Fin n, L.sphereLinkingNumber (Fin.last (n + 1)) i.castSucc.castSucc = 0) :
    ∑ i, L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) (Fin.last (n + 1)) i •
      (Fin.snoc (α := fun _ => G) (Fin.snoc (α := fun _ => G) a b) x) i = σ • b := by
  have hoff : ∀ j : Fin (n + 1),
      L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) (Fin.last (n + 1))
        j.castSucc = L.sphereLinkingNumber (Fin.last (n + 1)) j.castSucc := fun j =>
    if_neg (Fin.castSucc_lt_last j).ne'
  have hdiag : L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1)
      (Fin.last (n + 1)) (Fin.last (n + 1)) = 0 := (if_pos rfl).trans hzero
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [hoff, hdiag, Fin.snoc_castSucc, Fin.snoc_last, ha, hσ, ← Finset.sum_smul, hsum,
    zero_smul, zero_add, add_zero]

variable {q : ℤ} {F : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → (Metric.sphere (0 :
  EuclideanSpace ℝ (Fin 4)) 1)}

/-- A turn carries orientation preserving tubes to orientation preserving tubes. -/
theorem TubeTurn.preservesOrientation_tube {m : ℕ} {L : Link (𝓡 3) (Metric.sphere (0 :
  EuclideanSpace ℝ (Fin 4)) 1) (m + 1)} {T : Tube L}
    (h : TubeTurn T (Manifold.sphereOrientation 3) q F)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    h.tube.PreservesOrientation (Manifold.sphereOrientation 3) := fun i p => by
  have hx : T i.castSucc p ∉ range (L (Fin.last m)) := by
    rintro ⟨t, ht⟩
    rw [← T.core] at ht
    exact (Fin.castSucc_lt_last i).ne (T.injective ht).1.symm
  refine Manifold.Orientation.PreservesAt.comp (g := F) (h.preservesAt _ hx) (hT i.castSucc p) ?_ ?_
  · exact (h.isLocalDiffeomorphAt _ hx).mdifferentiableAt (by simp)
  · exact (T.contMDiff_self _ p).mdifferentiableAt (by simp)

/-- **The classes of a filling by a turn of the circle.** -/
theorem TubeTurn.exists_slopeHom (h : TubeTurn T (Manifold.sphereOrientation 3) q F)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hzero : (T.corePair (Fin.last (n + 1))).sphereLinkingNumber 0 1 = 0)
    (hsum : ∑ i : Fin n, L.sphereLinkingNumber (Fin.last (n + 1)) i.castSucc.castSucc = 0)
    {σ : ℤ} (hσ : L.sphereLinkingNumber (Fin.last (n + 1)) (Fin.last n).castSucc = σ)
    {π : (linkPiece T (Manifold.sphereOrientation 3)).H →+ ℤ × (ℤ × ℤ)}
    (hπ : ∀ i, π (linkMeridian T (Manifold.sphereOrientation 3) i) = crossingValue n i) :
    ∃ p : (linkPiece h.tube (Manifold.sphereOrientation 3)).H →+ ℤ × ℤ,
      (∀ i, p (linkMeridian h.tube (Manifold.sphereOrientation 3) i) = filledValue n i) ∧
      p.comp h.filling.inclH = ((AddMonoidHom.id ℤ).prodMap
        (AddMonoidHom.snd ℤ ℤ - (q * σ) • AddMonoidHom.fst ℤ ℤ)).comp π ∧
      p h.filling.core = (0, σ) := by
  set o := Manifold.sphereOrientation 3
  obtain ⟨p, hp, -⟩ := exists_linkPiece_hom h.tube (o := o) (h.preservesOrientation_tube hT)
    (filledValue n)
  have hcoreM := h.inclH_linkMeridian_last
  have hcoreP := h.inclH_linkParallel_last
  have hother : ∀ i : Fin (n + 1), p (h.filling.inclH (linkMeridian T o i.castSucc)) =
      filledValue n i := fun i => by rw [h.inclH_linkMeridian_castSucc, hp]
  -- the value of the core
  obtain ⟨ψ, hψm, hψp⟩ := exists_linkPiece_hom T (o := o) hT
    (Fin.snoc (α := fun _ => ℤ × ℤ) (filledValue n) ((-q) • p h.filling.core))
  have hψ : p.comp h.filling.inclH = ψ := linkPiece_hom_ext T fun i => by
    rw [hψm, AddMonoidHom.comp_apply]
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last, hcoreM, map_zsmul]
    | cast i => rw [Fin.snoc_castSucc, hother]
  have hcore : p h.filling.core = (0, σ) := by
    rw [← hcoreP]
    refine (DFunLike.congr_fun hψ _).trans ((hψp _).trans ?_)
    rw [filledValue, sum_linkingMatrix_last _ _ (1, 0) _ σ hzero hσ (fun _ => rfl) hsum]
    simp
  refine ⟨p, hp, linkPiece_hom_ext T fun i => ?_, hcore⟩
  rw [DFunLike.congr_fun hψ, hψm, AddMonoidHom.comp_apply, hπ, hcore]
  cases i using Fin.lastCases with
  | last => simp [crossingValue]
  | cast i =>
    cases i using Fin.lastCases <;> simp [crossingValue, filledValue]

end SeibergWitten.TorsionSide

end
