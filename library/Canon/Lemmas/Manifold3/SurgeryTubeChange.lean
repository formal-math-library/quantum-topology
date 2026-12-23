/-
Oriented Dehn surgery under a change of tube, and gluing data with prescribed matrices.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.OrientedSurgeryExists
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.SurgeryMap
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Surgery depends on the tube only near the link

If an orientation-preserving diffeomorphism of `Y` carries the closed solid tori of radius `1` of
a tube `T` onto those of a tube `T'`, as parametrized, then a result of surgery along `T'` is a
result of the surgery with the same coefficients along `T`.  Moreover the gluing data of a result
of surgery can be given with any matrices of determinant one which have the coefficients as a
column.

## Main results

* `Manifold3.IsOrientedDehnSurgery.of_eqOn_closedBall`: the change of tube.
* `Manifold3.IsOrientedDehnSurgery.exists_data_of_det`: the data with prescribed matrices.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L L' : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {T' : Knot.Tube L'} {p q : Fin n → ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The points of the curves of the surgery slope, in the notation of the gluing rule. -/
theorem apply_expCoord_angleChange_eq (T : Knot.Tube L) (a b c d : ℤ) (i : Fin n) (t u θ : ℝ) :
    T i (expCoord (angleChange a b c d (t, (u : ℂ) + (θ : ℂ) * Complex.I))) =
      T i ((b : ℝ) * θ + (a : ℝ) * t,
        Complex.exp ((u : ℂ) + (((d : ℝ) * θ + (c : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
  rw [angleChange_apply, expCoord]
  simp [add_comm]

/-- **Change of tube.**  If a diffeomorphism preserving orientation carries the solid tori of
radius `1` of `T` to those of `T'`, as parametrized, then every result of surgery along `T'` is a
result of the surgery with the same coefficients along `T`. -/
theorem IsOrientedDehnSurgery.of_eqOn_closedBall (h : IsOrientedDehnSurgery oY T' p q oM)
    (hT : T.PreservesOrientation oY) (Φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y) (hΦ : oY.Preserves oY Φ)
    (hTT : ∀ (i : Fin n) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Φ (T i (t, w)) = T' i (t, w)) :
    IsOrientedDehnSurgery oY T p q oM := by
  classical
  obtain ⟨g, hM2, -, k, r, s, hemb, hgs, ⟨oU, hUY, hUM⟩, hks, hko, hcov, hdet, hglue, -, -⟩ :=
    (isOrientedDehnSurgery_iff_exists_isSurgeryMap oY T' p q oM).1 h
  have hcore : ∀ i t, Φ (L i t) = L' i t := fun i t => by
    rw [← T.core, hTT i t 0 (by simp), T'.core]
  have hmem : ∀ y, y ∈ L.complement ↔ Φ y ∈ L'.complement := by
    intro y
    simp only [Knot.Link.mem_complement]
    exact forall₂_congr fun i t => by rw [← hcore]; exact Φ.injective.ne_iff.symm
  let κ : L.complement ≃ₜ L'.complement := Φ.toHomeomorph.subtype hmem
  -- the surgery map of `T`, followed by the old parametrizations
  set σ : Y → Y := surgeryMap T s q r p with hσ
  have hσmem : ∀ i (z : ℝ × ℂ), z.2 ≠ 0 → σ (T i z) ∈ L.complement ∧
      (‖z.2‖ < 1 → k i z = g (Φ (σ (T i z)))) := by
    intro i z hz
    obtain ⟨u, θ, hw⟩ := SurgeryData.exists_exp_eq hz
    have hz' : z = expCoord (z.1, (u : ℂ) + (θ : ℂ) * Complex.I) := Prod.ext rfl hw.symm
    rw [hz', hσ, surgeryMap_apply, apply_expCoord_angleChange_eq]
    refine ⟨T.mem_complement i _ (Complex.exp_ne_zero _), fun hlt => ?_⟩
    have hn : ∀ a : ℝ, ‖Complex.exp ((u : ℂ) + (a : ℂ) * Complex.I)‖ = Real.exp u := fun a => by
      simp [Complex.norm_exp]
    have hu : Real.exp u ≤ 1 := by
      rw [← hn θ]
      simpa [expCoord] using hlt.le
    rw [hTT i _ _ ((hn _).trans_le hu)]
    exact (hglue i ⟨_, T'.mem_complement i _ (Complex.exp_ne_zero _)⟩ z.1 u θ rfl).symm
  set k' : Fin n → ℝ × ℂ → M := fun i z => if ‖z.2‖ < 1 then k i z else g (Φ (σ (T i z)))
  have hk1 : ∀ i (z : ℝ × ℂ), ‖z.2‖ < 1 → k' i =ᶠ[𝓝 z] k i := by
    intro i z hz
    filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd)
      continuous_const).mem_nhds (show ‖z.2‖ < 1 from hz)] with y hy using if_pos hy
  have hk2 : ∀ i (z : ℝ × ℂ), z.2 ≠ 0 → k' i z = g (Φ (σ (T i z))) := by
    intro i z hz
    by_cases hlt : ‖z.2‖ < 1
    · exact (if_pos hlt).trans ((hσmem i z hz).2 hlt)
    · exact if_neg hlt
  have hk2' : ∀ i (z : ℝ × ℂ), z.2 ≠ 0 → k' i =ᶠ[𝓝 z] fun y => g (Φ (σ (T i y))) := by
    intro i z hz
    filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hz] with y hy
      using hk2 i y hy
  have hgd : ∀ y ∈ L'.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g y := fun y hy =>
    contMDiffAt_subtype_iff.1 (hgs ⟨y, hy⟩)
  have hgo : ∀ y ∈ L'.complement, oY.PreservesAt oM g y := fun y hy =>
    Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val) (ψ := g)
      (w := (⟨y, hy⟩ : L'.complement)) (hUY _) (hUM _)
      ((hgd y hy).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
  have hΦd : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) Φ y := fun y =>
    Φ.contMDiff.mdifferentiableAt (by simp)
  have hσd : ∀ i (z : ℝ × ℂ), z.2 ≠ 0 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ σ (T i z) ∧
      oY.PreservesAt oY σ (T i z) := by
    intro i z hz
    obtain ⟨u, θ, hw⟩ := SurgeryData.exists_exp_eq hz
    have hz' : z = expCoord (z.1, (u : ℂ) + (θ : ℂ) * Complex.I) := Prod.ext rfl hw.symm
    rw [hz']
    exact ⟨contMDiffAt_surgeryMap T _ _ _ _ i _,
      preservesAt_surgeryMap T hT (fun j => by rw [hdet j]; exact one_pos) i _⟩
  refine ⟨hM2, hT, fun y : L.complement => g (Φ y), k', r, s, ?_, ?_,
    ⟨oY.restrictOpens L.complement, oY.restrictOpens_preserves L.complement, fun y => ?_⟩,
    fun i z => ?_, fun i z => ?_, ?_, hdet, fun i y t u θ hy => ?_⟩
  · exact hemb.comp κ.isOpenEmbedding
  · exact fun y => (hgd _ ((hmem y).1 y.2)).comp y
      ((Φ.contMDiff _).comp y (contMDiff_subtype_val y))
  · have hgΦ : oY.PreservesAt oM (g ∘ Φ) (y : Y) := Manifold.Orientation.PreservesAt.comp
      (hgo _ ((hmem y).1 y.2)) (hΦ _) ((hgd _ ((hmem y).1 y.2)).mdifferentiableAt (by simp))
      (hΦd _)
    exact Manifold.Orientation.PreservesAt.comp (f := (Subtype.val : L.complement → Y)) hgΦ
      (oY.restrictOpens_preserves L.complement y)
      (((hgd _ ((hmem y).1 y.2)).mdifferentiableAt (by simp)).comp (y : Y) (hΦd _))
      (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
  · by_cases hz : ‖z.2‖ < 1
    · exact (hks i z).congr_of_eventuallyEq (hk1 i z hz)
    · have hz0 : z.2 ≠ 0 := fun h0 => hz (by simp [h0])
      refine ContMDiffAt.congr_of_eventuallyEq ?_ (hk2' i z hz0)
      exact (hgd _ ((hmem _).1 (hσmem i z hz0).1)).comp z
        ((Φ.contMDiff _).comp z ((hσd i z hz0).1.comp z (T.contMDiff_self i z)))
  · by_cases hz : ‖z.2‖ < 1
    · exact (hko i z).congr_of_eventuallyEq (hk1 i z hz).symm
    · have hz0 : z.2 ≠ 0 := fun h0 => hz (by simp [h0])
      have d1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) z :=
        (T.contMDiff_self i z).mdifferentiableAt (by simp)
      have d2 : MDifferentiableAt (𝓡 3) (𝓡 3) σ (T i z) :=
        (hσd i z hz0).1.mdifferentiableAt (by simp)
      have hσi := (hmem _).1 (hσmem i z hz0).1
      have p1 := Manifold.Orientation.PreservesAt.comp (hσd i z hz0).2 (hT i z) d2 d1
      have p2 := Manifold.Orientation.PreservesAt.comp (hΦ _) p1 (hΦd _) (d2.comp z d1)
      have p3 := Manifold.Orientation.PreservesAt.comp (f := Φ ∘ (σ ∘ T i)) (hgo _ hσi) p2
        ((hgd _ hσi).mdifferentiableAt (by simp)) ((hΦd _).comp z (d2.comp z d1))
      exact p3.congr_of_eventuallyEq (hk2' i z hz0).symm
  · refine eq_univ_of_forall fun m => ?_
    have hrange : ∀ y ∈ L'.complement, g y ∈ range fun y : L.complement => g (Φ y) :=
      fun y hy => ⟨κ.symm ⟨y, hy⟩, congrArg g (Φ.apply_symm_apply y)⟩
    rcases (hcov ▸ mem_univ m : m ∈ _ ∪ _) with ⟨y, rfl⟩ | hm
    · exact Or.inl (hrange y y.2)
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hm
      by_cases hlt : ‖w‖ < 1
      · exact Or.inr (mem_iUnion.2 ⟨i, (t, w), if_pos hlt⟩)
      · have hw : w ≠ 0 := fun h0 => hlt (by simp [h0])
        obtain ⟨u, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
        rw [← hglue i ⟨_, T'.mem_complement i _ (Complex.exp_ne_zero _)⟩ t u θ rfl]
        exact Or.inl (hrange _ (T'.mem_complement i _ (Complex.exp_ne_zero _)))
  · rw [hk2 i _ (Complex.exp_ne_zero _), hσ,
      show ((t : ℝ), Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
        expCoord (t, (u : ℂ) + (θ : ℂ) * Complex.I) from rfl,
      surgeryMap_apply, apply_expCoord_angleChange_eq]
    exact congrArg (fun z => g (Φ z)) hy

/-- **Data with prescribed matrices.**  A result of surgery is covered by the image of the
complement of the link and embedded solid tori glued by any given matrices of determinant one
with the coefficients as a column. -/
theorem IsOrientedDehnSurgery.exists_data_of_det (h : IsOrientedDehnSurgery oY T p q oM)
    {r s : Fin n → ℤ} (hdet : ∀ i, s i * p i - q i * r i = 1) :
    ∃ (g : Y → M) (k : Fin n → ℝ × ℂ → M),
      (∀ y ∈ L.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g y ∧ oY.PreservesAt oM g y) ∧
      InjOn g (L.complement : Set Y) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (k i)) ∧
      (∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
        oM (k i)) ∧
      (∀ x, (∃ y ∈ L.complement, g y = x) ∨ ∃ i t, k i (t, 0) = x) ∧
      (∀ (i : Fin n) (t u θ : ℝ), g (T i ((q i : ℝ) * θ + (s i : ℝ) * t,
          Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I))) =
        k i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) ∧
      (∀ (i j : Fin n) (t t' : ℝ) (w w' : ℂ), k i (t, w) = k j (t', w') →
        i = j ∧ w = w' ∧ ∃ m : ℤ, t - t' = m * (2 * Real.pi)) ∧
      ∀ i t, ∀ y ∈ L.complement, g y ≠ k i (t, 0) := by
  classical
  obtain ⟨oN, e, f, he, hes, heo, hfs, hfo, hcov, hglue⟩ :=
    exists_surgery_data T p q r s hdet oY h.2.1
  obtain ⟨φ, hφ⟩ := IsOrientedDehnSurgery.exists_diffeomorph
    (⟨inferInstance, h.2.1, e, f, r, s, he, hes, heo, hfs, hfo, hcov, hdet, hglue⟩ :
      IsOrientedDehnSurgery oY T p q oN) h
  obtain ⟨g₀, -⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap oY T p q oM).1 h
  obtain ⟨oU, hUY, hUN⟩ := heo
  set g : Y → M := fun y => if hy : y ∈ L.complement then φ (e ⟨y, hy⟩) else g₀ y
  have hge : (g ∘ Subtype.val : L.complement → M) = φ ∘ e := by
    funext y
    exact dif_pos y.2
  have hes' : ContMDiff (𝓡 3) (𝓡 3) ∞ (φ ∘ e) := φ.contMDiff.comp hes
  have hgs : ∀ y ∈ L.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g y := fun y hy => by
    refine (contMDiffAt_subtype_iff (U := L.complement) (x := ⟨y, hy⟩)).1 ?_
    rw [show (fun z : L.complement => g z) = φ ∘ e from hge]
    exact hes' _
  have hfd : ∀ i z, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (f i) z := fun i z =>
    (hfs i z).mdifferentiableAt (by simp)
  refine ⟨g, fun i => φ ∘ f i, fun y hy => ⟨hgs y hy, ?_⟩, fun y hy y' hy' hyy => ?_,
    fun i => φ.contMDiff.comp (hfs i), fun i z => (hφ _).comp (hfo i z)
      (φ.contMDiff.mdifferentiableAt (by simp)) (hfd i z), fun x => ?_, fun i t u θ => ?_,
    fun i j t t' w w' hx => ?_, fun i t y hy hx => ?_⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val) (ψ := g)
      (w := (⟨y, hy⟩ : L.complement)) (hUY _) ?_ ((hgs y hy).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
    rw [hge]
    exact (hφ _).comp (hUN _) (φ.contMDiff.mdifferentiableAt (by simp))
      (hes.mdifferentiableAt (by simp))
  · simp only [g, dif_pos (show y ∈ L.complement from hy),
      dif_pos (show y' ∈ L.complement from hy')] at hyy
    exact congrArg Subtype.val (he.injective (φ.injective hyy))
  · rcases (hcov ▸ mem_univ (φ.symm x) : φ.symm x ∈ _ ∪ _) with ⟨y, hy⟩ | hm
    · exact Or.inl ⟨y, y.2, by simp only [g, dif_pos y.2]; rw [hy, φ.apply_symm_apply]⟩
    · obtain ⟨i, ⟨t, w⟩, hw⟩ := mem_iUnion.1 hm
      rcases eq_or_ne w 0 with rfl | hw0
      · exact Or.inr ⟨i, t, by simp [hw]⟩
      · obtain ⟨u, θ, rfl⟩ := SurgeryData.exists_exp_eq hw0
        refine Or.inl ⟨T i ((q i : ℝ) * θ + (s i : ℝ) * t,
          Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)),
          T.mem_complement i _ (Complex.exp_ne_zero _), ?_⟩
        simp only [g, dif_pos (T.mem_complement i _ (Complex.exp_ne_zero _))]
        rw [hglue i ⟨_, T.mem_complement i _ (Complex.exp_ne_zero _)⟩ t u θ rfl, hw,
          φ.apply_symm_apply]
  · simp only [g, dif_pos (T.mem_complement i _ (Complex.exp_ne_zero _))]
    exact congrArg φ (hglue i ⟨_, T.mem_complement i _ (Complex.exp_ne_zero _)⟩ t u θ rfl)
  · exact SurgeryData.eq_of_apply_eq he.isEmbedding hfs
      (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hfo i x)) hdet hglue
      (φ.injective hx)
  · simp only [g, dif_pos hy, Function.comp_apply] at hx
    exact SurgeryData.core_notMem_range he.isInducing (fun i => (hfs i).continuous) hglue i t
      ⟨_, φ.injective hx⟩

end Manifold3
