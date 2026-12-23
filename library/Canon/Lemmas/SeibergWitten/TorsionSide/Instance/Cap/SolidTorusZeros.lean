/-
The monopoles of the datum of the solid torus of a filling.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SolidTorusCentre

/-!
# The monopoles of the datum of a solid torus

The scale carries the monopoles of the model in the cover to those of the datum of a solid torus,
so these are numbered by the degrees, the one of degree `k` with the degree `δ (2 k + 1) / 2`
against the core, where `δ` is the sign of the turn about the core.  So the classes below each
level of the class are finitely many, and with one weight on all of them the core less one kills
their series to `-δ` times the weight, in every basis.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.exists_capZeros`: the numbering.
* `SeibergWitten.TorsionSide.TorusFilling.exists_seriesAction_mapSeries_capData`: the series.
* `SeibergWitten.TorsionSide.TorusFilling.finite_relClass_le_capData`: the levels.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold AlgebraicTopology AddMonoidAlgebra GroupRing
  SeibergWitten.SolidTorus SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.TorsionSide.TorusFilling

attribute [local instance] finrank_real_complex_fact'

variable {E N : TorusManifold} (f : TorusFilling E N) {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
  (hA : IsCapCoordinates A) (hpos : f.IsPositiveCoordinates A) {r : ℝ} (hr : 0 < r)

/-- **The monopoles of the datum are numbered by the degrees.** -/
theorem exists_capZeros (b : Basis (Fin 1) ℤ f.solidPiece.H) (hb : b 0 = f.solidPieceCore) :
    ∃ (δ : ℤˣ) (v u : ℕ → ℝ → ℝ)
      (p : ℕ → EndSolution (f.capData hA hpos hr b hb).isFrame
        (f.capData hA hpos hr b hb).endField (f.capData hA hpos hr b hb).form
        (f.capData hA hpos hr b hb).reference),
      0 < ((δ : ℤ) : ℝ) * A (Pi.single 0 1) 0 ∧ (∀ k, IsTorusMonopole contDiff_cigar cigar_pos (capTwist A) (capLength A)
          (r / capScale A ^ 2)
          (endPerturbation contDiff_cigar cigar_pos (capTwist A) (r / capScale A ^ 2))
          (vortexSpinor (r / capScale A ^ 2) k (v k))
          (vortexGauge cigar (capTwist A) k (u k)) ∧
        (p k).1.2 = capScale A • coverMap (f.capCover A) (endDegreeMonopole contDiff_cigar
          cigar_pos (capTwist A) (r / capScale A ^ 2) k (v k) (u k)) ∧
        (∀ y, direction (f.isLocalFrameOn_capFrame hA) (p k).1.1 (f.capCover A y) =
          endDegreeDirection contDiff_cigar cigar_pos (capTwist A) k y) ∧
        (f.capData hA hpos hr b hb).degree
            ((f.capData hA hpos hr b hb).zeroField (Quot.mk _ (p k))) 0 =
          (2 * k + 1) * ((δ : ℤ) : ℝ) / 2) ∧
      Bijective fun k => (Quot.mk _ (p k) : (f.capData hA hpos hr b hb).Zero) := by
  have hκ := hA.capScale_pos
  obtain ⟨L, hL⟩ := exists_cigar_le
  have hr₀ : 0 < r / capScale A ^ 2 := div_pos hr (pow_pos hκ 2)
  obtain ⟨v, u, p, hp, hbij⟩ := (f.isSolidTorusCover_capCover hA).exists_endZero_equiv
    contDiff_cigar cigar_pos hA.irrational_capTwist hr₀ cigar_eq_inv
    (fun σ hσ => by linarith [gaussCurvature_cigar_nonneg σ hσ]) hL tendsto_integral_cigar
    (he := f.isLocalFrameOn_capModelFrame hA)
  obtain ⟨δ, hδa, hδ⟩ := f.exists_capDegree hA
  set d := f.capData hA hpos hr b hb
  let S : EndSolution (f.isLocalFrameOn_capModelFrame hA) (f.capField A)
      (fun _ => f.capForm hA r) (pieceReference (f.capCover A) contDiff_cigar cigar_pos
        (capTwist A) (r / capScale A ^ 2)) ≃
      EndSolution d.isFrame d.endField d.form d.reference := endSolutionScale hκ
  have hdir : ∀ k y, direction (f.isLocalFrameOn_capFrame hA) (p k).1.1 (f.capCover A y) =
      endDegreeDirection contDiff_cigar cigar_pos (capTwist A) k y := fun k y =>
    (congrFun (direction_scaledFrame (he := f.isLocalFrameOn_capModelFrame hA) hκ) _).trans
      ((hp k).2.2.2 y)
  refine ⟨δ, v, u, fun k => S (p k), hδa, fun k => ⟨(hp k).1, ?_, hdir k, ?_⟩,
    (endZeroScale (he := f.isLocalFrameOn_capModelFrame hA)
      (he' := f.isLocalFrameOn_capFrame hA) hκ).bijective.comp hbij⟩
  · show capScale A • (p k).1.2 = _
    rw [(hp k).2.2.1]
  · have hw := (S (p k)).2.1
    rw [d.degree_zeroField]
    exact hδ b hb contDiff_cigar cigar_pos cigar_eq_inv (f.isLocalFrameOn_capModelFrame hA)
      (f.orientation_capModelFrame hA hpos) (f.isLocalFrameOn_capFrame hA)
      (d.contMDiff_circleMap 0) (d.isWindingHom_circleMap 0) k hw.contMDiff hw.ne_zero (hdir k)

section

variable (b₀ : Basis (Fin 1) ℤ f.solidPiece.H) (hb₀ : b₀ 0 = f.solidPieceCore) {n : ℕ}
  (b : Basis (Fin n) ℤ f.solidPiece.H)

/-- **The series of the monopoles of the datum**, in every basis: with one weight the core less
one kills it to the weight times minus the sign of the turn about the core. -/
theorem exists_seriesAction_mapSeries_capData :
    ∃ δ : ℤˣ, 0 < ((δ : ℤ) : ℝ) * A (Pi.single 0 1) 0 ∧
      ∀ {G : Type*} [AddCommGroup G] (φ : f.solidPiece.H →+ G),
      (∀ m : ℕ, m • φ f.solidPieceCore = 0 → m = 0) →
      ∀ {sg : ((f.capData hA hpos hr b₀ hb₀).changeBasis b).Zero → ℤ} {σ : ℤ},
      (∀ z, sg z = σ) →
      seriesAction (single (φ f.solidPieceCore) 1 - 1)
          (mapSeries (fun z => φ (((f.capData hA hpos hr b₀ hb₀).changeBasis b).relClass
            f.solidPieceCore z)) sg) =
        ⇑(single (0 : G) (-(δ : ℤ) * σ)).coeff := by
  obtain ⟨δ, v, u, p, hδ, hp, hbij⟩ := f.exists_capZeros hA hpos hr b₀ hb₀
  refine ⟨δ, hδ, fun {G} _ φ hφ {sg σ} hsg => ?_⟩
  rw [← f.seriesAction_mapSeries_capClasses φ hφ hb₀
    (f.capData hA hpos hr b₀ hb₀) hbij (fun k => (hp k).2.2.2) hsg]
  congr 2
  exact funext fun z => congrArg φ
    ((f.capData hA hpos hr b₀ hb₀).relClass_changeBasis b f.isCentre_solidPieceCore z)

/-- **Below each level of the class there are finitely many classes of monopoles.** -/
theorem finite_relClass_le_capData (k₀ : ℝ) :
    {z : ((f.capData hA hpos hr b₀ hb₀).changeBasis b).Zero | b.constr ℤ
      ((f.capData hA hpos hr b₀ hb₀).changeBasis b).periods
      (((f.capData hA hpos hr b₀ hb₀).changeBasis b).relClass f.solidPieceCore z) ≤ k₀}.Finite := by
  obtain ⟨δ, v, u, p, hδ, hp, hbij⟩ := f.exists_capZeros hA hpos hr b₀ hb₀
  let d := f.capData hA hpos hr b₀ hb₀
  let q : ℕ → d.Zero := fun m => Quot.mk _ (p m)
  set a := A (Pi.single 0 1) 0
  have ha : a ≠ 0 := hA.coreTurn_ne_zero
  have hval : ∀ m, b.constr ℤ (d.changeBasis b).periods
      ((d.changeBasis b).relClass f.solidPieceCore (q m)) =
        ((((δ : ℤ) : ℝ) * a)⁻¹) * ((2 * m + 1) / 2 - ((δ : ℤ) : ℝ) / 2) := fun m => by
    refine (congrArg (b.constr ℤ (d.changeBasis b).periods)
      (d.relClass_changeBasis b f.isCentre_solidPieceCore (q m))).trans ?_
    rw [Basis.constr_apply_fintype]
    have hc := TorusManifold.IsCentre.coord_fieldClass f.isCentre_solidPieceCore d (d.isEndField_zeroField (q m)) 0
    rw [show d.degree (d.zeroField (q m)) 0 = _ from (hp m).2.2.2, ← hb₀, Basis.coord_apply, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_same, Int.cast_one, hb₀] at hc
    set g := d.relClass f.solidPieceCore (q m)
    simp only [zsmul_eq_mul, Basis.equivFun_apply]
    show ∑ l, ((b.repr g l : ℤ) : ℝ) * ∑ j, a⁻¹ * (b₀.coord j (b l) : ℝ) = _
    simp only [Fin.sum_univ_one]
    rw [Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _, ← Finset.mul_sum]
    have hg : ∑ l, ((b.repr g l : ℤ) : ℝ) * (b₀.coord 0 (b l) : ℝ) = (b₀.coord 0 g : ℝ) := by
      conv_rhs => rw [← b.sum_repr g, map_sum, Int.cast_sum]
      exact Finset.sum_congr rfl fun l _ => by simp
    rw [hg, show (b₀.coord 0 g : ℝ) = (2 * m + 1) * ((δ : ℤ) : ℝ) / 2 - 1 / 2 from hc]
    rcases Int.units_eq_one_or δ with rfl | rfl <;> push_cast <;> field_simp
    ring
  obtain ⟨M, hM⟩ := exists_nat_gt (((δ : ℤ) : ℝ) * a * k₀ + 1)
  refine ((Finset.range (M + 1)).finite_toSet.image q).subset fun z hz => ?_
  obtain ⟨m, rfl⟩ := hbij.2 z
  refine ⟨m, Finset.mem_range.2 ?_, rfl⟩
  have h : _ ≤ k₀ := hz
  rw [hval m] at h
  rw [inv_mul_le_iff₀ hδ] at h
  have hδ1 : ((δ : ℤ) : ℝ) ≤ 1 := by
    rcases Int.units_eq_one_or δ with rfl | rfl <;> norm_num
  have : (m : ℝ) < M + 1 := by linarith
  exact_mod_cast this

end

end SeibergWitten.TorsionSide.TorusFilling

end
