import Canon.Other.Proofs.Lemmas.Topology.PolarDisc
import Mathlib.Topology.Connected.PathConnected

/-!
# Null circles under a marking

When two maps of a path connected space agree on loops up to conjugation by a path, a circle is
null-homotopic after one exactly when it is after the other; and a null-homotopic circle in a set
extends to a map of the plane which sends the disc into the set.

## Main results

* `Canon.nullhomotopic_iff_of_conjugate`
* `Canon.exists_planeDisc_of_nullhomotopic`
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval Real

namespace Canon

open Path.Homotopic.Quotient (mk mk_trans trans_assoc trans_symm symm_trans refl_trans
  trans_refl)

variable {S X Y : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]

/-- A loop conjugate to a null one is null. -/
theorem homotopic_refl_iff_of_trans {x y : Y} {a : Path x x} {b : Path y y} (q : Path x y)
    (h : (a.trans q).Homotopic (q.trans b)) :
    a.Homotopic (Path.refl x) ↔ b.Homotopic (Path.refl y) := by
  simp only [← Path.Homotopic.Quotient.eq, mk_trans, Path.Homotopic.Quotient.mk_refl] at h ⊢
  constructor
  · intro ha
    rw [ha, refl_trans] at h
    calc mk b = ((mk q).symm.trans (mk q)).trans (mk b) := by rw [symm_trans, refl_trans]
      _ = .refl y := by rw [trans_assoc, ← h, symm_trans]
  · intro hb
    rw [hb, trans_refl] at h
    calc mk a = (mk a).trans ((mk q).trans (mk q).symm) := by rw [trans_symm, trans_refl]
      _ = .refl x := by rw [← trans_assoc, h, trans_symm]

/-- If two maps agree on loops up to conjugation by a path, a circle is null-homotopic after one
and any further map exactly when it is after the other. -/
theorem nullhomotopic_iff_of_conjugate [PathConnectedSpace S] {p p' : C(S, X)} {x : S}
    (q : Path (p x) (p' x))
    (h : ∀ a : Path x x, ((a.map p.continuous).trans q).Homotopic
      (q.trans (a.map p'.continuous)))
    (k : C(X, Y)) (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, S)) :
    (k.comp (p.comp R)).Nullhomotopic ↔ (k.comp (p'.comp R)).Nullhomotopic := by
  set l := rimLoop.map R.continuous
  let r := PathConnectedSpace.somePath x (R ⟨turnPolar (0, 1), turnPolar_one_mem_sphere 0⟩)
  set a := (r.trans l).trans r.symm
  have hconj : ∀ f : C(S, Y), (f.comp R).Nullhomotopic ↔
      (a.map f.continuous).Homotopic (Path.refl (f x)) := fun f => by
    have hl : (f.comp R).Nullhomotopic ↔ (l.map f.continuous).Homotopic (Path.refl _) :=
      ⟨fun hn => homotopic_refl_of_rim_nullhomotopic hn fun θ => rfl,
        fun hn => nullhomotopic_of_rim_homotopic_refl hn⟩
    rw [hl]
    refine (homotopic_refl_iff_of_trans (r.map f.continuous) ?_).symm
    rw [← Path.Homotopic.Quotient.eq]
    simp only [a, Path.map_trans, mk_trans]
    rw [trans_assoc, show mk (r.symm.map f.continuous) = (mk (r.map f.continuous)).symm from rfl,
      symm_trans, trans_refl]
  refine ((hconj (k.comp p)).trans ?_).trans (hconj (k.comp p')).symm
  refine homotopic_refl_iff_of_trans (q.map k.continuous) ?_
  have h2 := (h a).map k
  rw [Path.map_trans (a.map p.continuous) q k.continuous,
    Path.map_trans q (a.map p'.continuous) k.continuous] at h2
  exact h2

/-- A null-homotopic circle in a set extends to a map of the plane sending the disc into it. -/
theorem exists_planeDisc_of_nullhomotopic {K : Set Y}
    {R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, K)} (hR : R.Nullhomotopic) :
    ∃ F : ℂ → Y, ContinuousOn F (closedBall 0 1) ∧ MapsTo F (closedBall 0 1) K ∧
      ∀ x : ℝ, F (Complex.exp ((2 * π * x : ℝ) * Complex.I)) =
        R ⟨turnPolar (x, 1), turnPolar_one_mem_sphere x⟩ := by
  classical
  obtain ⟨y, ⟨H⟩⟩ := hR
  let G : C(I × I, K) := ⟨fun q => H (unitInterval.symm q.1,
      ⟨turnPolar ((q.2 : ℝ), 1), turnPolar_one_mem_sphere q.2⟩),
    H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((contDiff_turnPolar.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)).subtype_mk _))⟩
  obtain ⟨D, hD⟩ := exists_disc_lift G
    (fun θ => by simp [G]) fun ρ => congrArg (fun z => H (unitInterval.symm ρ, z))
      (Subtype.ext (by simp [turnPolar, Complex.exp_two_pi_mul_I]))
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let F : ℂ → Y := fun z =>
    if hz : ι z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then (D ⟨ι z, hz⟩ : Y) else y
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, ι z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z hz => by simpa using hz
  refine ⟨F, ?_, fun z hz => ?_, fun x => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (D.continuous.comp ((ι.continuous.comp
      continuous_subtype_val).subtype_mk fun z : closedBall (0 : ℂ) 1 => hmem z z.2))).congr
      fun z => ?_
    change _ = F z
    simp only [F, dif_pos (hmem z z.2)]
    rfl
  · simp only [F, dif_pos (hmem z hz)]
    exact (D _).2
  · have hx : (ι (Complex.exp ((2 * π * x : ℝ) * Complex.I))) = turnPolar (x, 1) := by
      simp [ι, turnPolar]
    have hmem' : ι (Complex.exp ((2 * π * x : ℝ) * Complex.I)) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := hx ▸ sphere_subset_closedBall
          (turnPolar_one_mem_sphere x)
    simp only [F, dif_pos hmem']
    set θ : I := ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hθ : turnPolar ((θ : ℝ), 1) = turnPolar (x, 1) := by
      simp only [turnPolar, θ]
      congr 2
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-⌊x⌋, ?_⟩
      rw [Int.fract]
      push_cast
      ring
    have he : (⟨_, hmem'⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = discPolar (1, θ) :=
      Subtype.ext (hx.trans hθ.symm)
    rw [he, hD]
    simp only [G, ContinuousMap.coe_mk, unitInterval.symm_one, H.apply_zero]
    exact congrArg (fun z => (R z : Y)) (Subtype.ext hθ)

end Canon
