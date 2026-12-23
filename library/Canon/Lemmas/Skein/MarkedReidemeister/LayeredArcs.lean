/-
Diagrams which differ on layered arcs in a disc are marked shadows of isotopic core systems.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.LayeredLift
import Canon.Lemmas.Skein.MarkedReidemeister.DiscShear

/-!
# Diagrams which differ on layered arcs in a disc

Let `D` and `D'` be marked diagrams which agree outside finitely many arcs of the circles, and
let `χ` be a fibre chart over a chart `e₁` of the surface in which a round closed disc meets both
diagrams exactly in these arcs.  Suppose that heights `A κ + B κ * u` on the arcs are compatible
with the marks of both diagrams.  If `D` is a marked shadow of the cores of a family of bands,
an ambient isotopy carries these cores to curves of which `D'` is a marked shadow.

The isotopy has two parts: the cores are first lifted to the layered heights over the arcs
(`Diagram.MarkedDiagram.exists_diffeomorph_layered_lift`), and then every layer is moved
horizontally, the arc of `D` onto the arc of `D'`
(`Diagram.MarkedDiagram.exists_diffeomorph_layered_shear`).

## Main results

* `Diagram.MarkedDiagram.exists_diffeomorph_layered_shear`: the horizontal move.
* `Diagram.MarkedDiagram.exists_diffeomorph_isMarkedShadow`: the cores of `D` are carried to
  cores of `D'`.
-/

open scoped ContDiff Manifold Topology

open Set

noncomputable section

namespace Diagram.MarkedDiagram

open Skein Skein.Fibred Skein.DiscShear Reidemeister

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {D D' : MarkedDiagram J F n} {o : Manifold.Orientation I M} {p : M → F} {sec : F → M}
  {e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- In a fibre chart, the point over `x` at any height lies over the point of the surface with
the coordinates `x`. -/
theorem proj_planeLift_add_heightLift (hχ : IsFibreChart o p e₁ χ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : p (χ (planeLift x + heightLift z)) = e₁.symm x := by
  rw [hχ.proj, shadow_planeLift_add_heightLift]

variable [T2Space M]

/-- **The horizontal move of the layers.**  Let `χ` be a fibre chart over the chart `e₁` of the
surface, and let the marked diagrams `D` and `D'` map the arcs `[lo κ, hi κ]` of the circles
into the round closed disc of radius `ρ` of the chart and agree on the collars of the arcs.
Let `A κ + B κ * u` be heights on the arcs, with `B κ ≠ 0`, which take different values on
different arcs, extended by `1` at both ends.  Then for every `ρ' > ρ` there is a
diffeomorphism `Θ`, the end of an ambient isotopy, which moves the point over the point of
parameter `u` of the `κ`-th arc of `D` at the height `A κ + B κ * u` to the point over the point
of `D'` of the same parameter at the same height, fixes the points at the heights of the
parameters of the collars, the points over the complement of the disc of radius `ρ'`, and the
points outside the chart. -/
theorem exists_diffeomorph_layered_shear (hps : IsSectioned I J p sec)
    (hχ : IsFibreChart o p e₁ χ) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : ρ < ρ') {m : ℕ}
    (comp : Fin m → Fin n) (lo hi A B : Fin m → ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hsrc : ∀ κ, ∀ u ∈ Icc (lo κ - η) (hi κ + η), D (comp κ) u ∈ e₁.source)
    (hsrc' : ∀ κ, ∀ u ∈ Icc (lo κ - η) (hi κ + η), D' (comp κ) u ∈ e₁.source)
    (hoff : ∀ κ, ∀ u ∈ Icc (lo κ - η) (hi κ + η), u ∉ Ioo (lo κ) (hi κ) →
      D' (comp κ) u = D (comp κ) u)
    (hball : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ), ‖e₁ (D (comp κ) u)‖ ≤ ρ)
    (hball' : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ), ‖e₁ (D' (comp κ) u)‖ ≤ ρ)
    (hB : ∀ κ, B κ ≠ 0)
    (hlayer : ∀ κ μ, κ ≠ μ → ∀ u ∈ Icc (lo κ - 1) (hi κ + 1), ∀ v ∈ Icc (lo μ - 1) (hi μ + 1),
      A κ + B κ * u ≠ A μ + B μ * v) :
    ∃ Θ : M ≃ₘ⟮I, I⟯ M, IsotopyCarries I univ (id : M → M) Θ ∧
      (∀ κ, ∀ u ∈ Icc (lo κ) (hi κ),
        Θ (χ (planeLift (e₁ (D (comp κ) u)) + heightLift (A κ + B κ * u))) =
          χ (planeLift (e₁ (D' (comp κ) u)) + heightLift (A κ + B κ * u))) ∧
      (∀ κ, ∀ u ∈ Icc (lo κ - η) (hi κ + η), u ∉ Ioo (lo κ) (hi κ) → ∀ x,
        Θ (χ (planeLift x + heightLift (A κ + B κ * u))) =
          χ (planeLift x + heightLift (A κ + B κ * u))) ∧
      (∀ x z, ρ' ≤ ‖x‖ → Θ (χ (planeLift x + heightLift z)) = χ (planeLift x + heightLift z)) ∧
      ∀ x, x ∉ range χ → Θ x = x := by
  have he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e₁ e₁.source :=
    hχ.contMDiffOn_chart hps
  -- the difference of the two diagrams along the arcs
  set Δ : Fin m → ℝ → EuclideanSpace ℝ (Fin 2) := fun κ u =>
    open Classical in
    if u ∈ Ioo (lo κ - η) (hi κ + η) then e₁ (D' (comp κ) u) - e₁ (D (comp κ) u) else 0
    with hΔ
  have hΔ0 : ∀ κ u, u ∉ Ioo (lo κ) (hi κ) → Δ κ u = 0 := by
    intro κ u hu
    simp only [hΔ]
    split_ifs with h
    · rw [hoff κ u ⟨h.1.le, h.2.le⟩ hu, sub_self]
    · rfl
  have hΔarc : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ),
      Δ κ u = e₁ (D' (comp κ) u) - e₁ (D (comp κ) u) := by
    intro κ u hu
    simp only [hΔ]
    rw [if_pos ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  have hΔsm : ∀ κ, ContDiff ℝ ∞ (Δ κ) := by
    intro κ
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ Ioo (lo κ - η) (hi κ + η)
    · have h1 : ContDiffAt ℝ ∞
          (fun u => e₁ (D' (comp κ) u) - e₁ (D (comp κ) u)) u :=
        (D'.contDiffAt_chart he (comp κ) (hsrc' κ u ⟨hu.1.le, hu.2.le⟩)).sub
          (D.contDiffAt_chart he (comp κ) (hsrc κ u ⟨hu.1.le, hu.2.le⟩))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw
      simp only [hΔ]
      rw [if_pos hw]
    · have hmem : u ∈ (Icc (lo κ) (hi κ))ᶜ := fun h =>
        hu ⟨by linarith [h.1], by linarith [h.2]⟩
      refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 2)))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hmem] with w hw
      exact hΔ0 κ w fun h => hw ⟨h.1.le, h.2.le⟩
  -- the profile of the shear
  set v : ℝ → EuclideanSpace ℝ (Fin 2) := fun z => ∑ κ, Δ κ ((z - A κ) / B κ) with hv
  have hvsm : ContDiff ℝ ∞ v :=
    ContDiff.sum fun κ _ => (hΔsm κ).comp ((contDiff_id.sub contDiff_const).div_const _)
  have hvc : HasCompactSupport v := by
    have hK : IsCompact (⋃ κ, (fun w : ℝ => A κ + B κ * w) '' Icc (lo κ) (hi κ)) :=
      isCompact_iUnion fun κ => isCompact_Icc.image (by fun_prop)
    refine HasCompactSupport.intro hK fun z hz => Finset.sum_eq_zero fun κ _ => hΔ0 κ _ fun h => ?_
    refine hz (mem_iUnion.2 ⟨κ, (z - A κ) / B κ, ⟨h.1.le, h.2.le⟩, ?_⟩)
    show A κ + B κ * ((z - A κ) / B κ) = z
    field_simp [hB κ]
    ring
  -- the value of the profile at the heights of an arc and of its collar
  have hvval : ∀ κ, ∀ u ∈ Icc (lo κ - η) (hi κ + η), v (A κ + B κ * u) = Δ κ u := by
    intro κ u hu
    simp only [hv]
    rw [Finset.sum_eq_single κ]
    · congr 1
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hB κ)]
    · intro μ _ hμ
      refine hΔ0 μ _ fun h => ?_
      refine hlayer μ κ hμ ((A κ + B κ * u - A μ) / B μ) ⟨by linarith [h.1], by linarith [h.2]⟩ u
        ⟨by linarith [hu.1], by linarith [hu.2]⟩ ?_
      field_simp [hB μ]
      ring
    · intro h
      exact absurd (Finset.mem_univ κ) h
  -- the cut-off
  set f : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨ρ, ρ', hρ, hρ'⟩ with hf
  obtain ⟨Θ, hΘ, hΘ1, hΘ2, hΘ3, -, hΘ5⟩ := exists_diffeomorph_shear (I := I) hχ.injective
    hχ.isLocalDiffeomorph (β := fun x => f x) (v := v) f.contDiff hvsm f.hasCompactSupport hvc
  refine ⟨Θ, hΘ, fun κ u hu => ?_, fun κ u hu hnot x => ?_, fun x z hx => ?_, hΘ5⟩
  · have hval : v (A κ + B κ * u) = e₁ (D' (comp κ) u) - e₁ (D (comp κ) u) := by
      rw [hvval κ u ⟨by linarith [hu.1], by linarith [hu.2]⟩, hΔarc κ u hu]
    have h1 := hΘ1 (e₁ (D (comp κ) u)) (A κ + B κ * u) (fun t ht => by
      refine f.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, hval]
      have e : e₁ (D (comp κ) u) + t • (e₁ (D' (comp κ) u) - e₁ (D (comp κ) u)) =
          (1 - t) • e₁ (D (comp κ) u) + t • e₁ (D' (comp κ) u) := by
        module
      rw [e]
      calc ‖(1 - t) • e₁ (D (comp κ) u) + t • e₁ (D' (comp κ) u)‖
          ≤ ‖(1 - t) • e₁ (D (comp κ) u)‖ + ‖t • e₁ (D' (comp κ) u)‖ := norm_add_le _ _
        _ = (1 - t) * ‖e₁ (D (comp κ) u)‖ + t * ‖e₁ (D' (comp κ) u)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
              Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * ρ + t * ρ :=
            add_le_add (mul_le_mul_of_nonneg_left (hball κ u hu) (by linarith [ht.2]))
              (mul_le_mul_of_nonneg_left (hball' κ u hu) ht.1)
        _ = ρ := by ring)
    rw [h1, hval, add_sub_cancel]
  · refine hΘ2 _ ?_
    rw [planeLift_add_heightLift_two, hvval κ u hu]
    exact hΔ0 κ u hnot
  · refine hΘ3 _ ?_
    rw [planeCoordinates_planeLift_add_heightLift]
    exact f.zero_of_le_dist (by rw [dist_zero_right]; exact hx)

variable [T2Space F]

/-- **Diagrams which differ on layered arcs in a disc.**  Let `M` be a Hausdorff oriented
three-manifold with a fibred smooth map `p` with a smooth section to a Hausdorff surface, and
let the marked diagram `D` be a marked shadow of the cores of the family of bands `g`.  Let `χ`
be a fibre chart over the chart `e₁` of the surface, and let `[lo κ, hi κ]` be arcs of the
circles, the `κ`-th on the circle `comp κ`, shorter than `2π` and pairwise disjoint as arcs of
the circles, such that the round closed disc of radius `ρ` of the chart meets `D` and the marked
diagram `D'` exactly in these arcs, and `D'` agrees with `D`, with the same marks, outside the
open arcs.  Let `A κ + B κ * u` be heights on the arcs, with `B κ ≠ 0`, which take different
values on different arcs (extended by `1` at both ends), such that at every vertex of `D` and
at every vertex of `D'` on the arcs the determinant of the marked directions in the chart has
the sign of the difference of the heights of the two branches.  Then a diffeomorphism of `M`,
the end of an ambient isotopy, carries the cores of `g` to curves of which `D'` is a marked
shadow. -/
theorem exists_diffeomorph_isMarkedShadow (hE : Module.finrank ℝ E = 3)
    (hps : IsSectioned I J p sec) (hfib : IsFibred o p) {g : Fin n → ℝ × ℝ → M}
    (hg : IsTwistedBandFamily I g) (hsh : D.IsMarkedShadow o p (fun i s => g i (s, 0)))
    (hχ : IsFibreChart o p e₁ χ) {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (comp : Fin m → Fin n)
    (lo hi A B : Fin m → ℝ) (hlo : ∀ κ, lo κ ≤ hi κ) (hlen : ∀ κ, hi κ - lo κ < 2 * Real.pi)
    (hdisj : ∀ κ μ, κ ≠ μ → comp κ = comp μ → ∀ u ∈ Icc (lo κ) (hi κ), ∀ k : ℤ,
      u + k * (2 * Real.pi) ∉ Icc (lo μ) (hi μ))
    (hoff : ∀ l u, (∀ κ, comp κ = l → ∀ k : ℤ, u + k * (2 * Real.pi) ∉ Ioo (lo κ) (hi κ)) →
      D' l u = D l u ∧ (D'.IsAhead l u ↔ D.IsAhead l u))
    (hD : ∀ l u, (D l u ∈ e₁.source ∧ ‖e₁ (D l u)‖ ≤ ρ) ↔
      ∃ κ, comp κ = l ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc (lo κ) (hi κ))
    (hD' : ∀ l u, (D' l u ∈ e₁.source ∧ ‖e₁ (D' l u)‖ ≤ ρ) ↔
      ∃ κ, comp κ = l ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc (lo κ) (hi κ))
    (hB : ∀ κ, B κ ≠ 0)
    (hlayer : ∀ κ μ, κ ≠ μ → ∀ u ∈ Icc (lo κ - 1) (hi κ + 1), ∀ v ∈ Icc (lo μ - 1) (hi μ + 1),
      A κ + B κ * u ≠ A μ + B μ * v)
    (hmarks : ∀ κ μ, ∀ u ∈ Icc (lo κ) (hi κ), ∀ v ∈ Icc (lo μ) (hi μ),
      D (comp κ) u = D (comp μ) v → ¬ SameParam (comp κ) (comp μ) u v →
      0 < planeDet (D.markedDir e₁ (comp κ) u) (D.markedDir e₁ (comp μ) v) *
        (A κ + B κ * u - (A μ + B μ * v)))
    (hmarks' : ∀ κ μ, ∀ u ∈ Icc (lo κ) (hi κ), ∀ v ∈ Icc (lo μ) (hi μ),
      D' (comp κ) u = D' (comp μ) v → ¬ SameParam (comp κ) (comp μ) u v →
      0 < planeDet (D'.markedDir e₁ (comp κ) u) (D'.markedDir e₁ (comp μ) v) *
        (A κ + B κ * u - (A μ + B μ * v))) :
    ∃ Θ : M ≃ₘ⟮I, I⟯ M, IsotopyCarries I univ (id : M → M) Θ ∧
      D'.IsMarkedShadow o p (fun i s => Θ (g i (s, 0))) := by
  have hcs := isCoreSystem_of_isTwistedBandFamily hg
  have hcper : ∀ i (s : ℝ) (k : ℤ), g i (s + k * (2 * Real.pi), 0) = g i (s, 0) := fun i s k =>
    (hcs.periodic_of_two_pi (c := fun i s => g i (s, 0)) i).int_mul k s
  have hint : ∀ i s, I.IsInteriorPoint (g i (s, 0)) := fun i s =>
    hcs.isInteriorPoint_of_two_pi (c := fun i s => g i (s, 0)) i s
  have hinj : ∀ k l u v, g k (u, 0) = g l (v, 0) → SameParam k l u v := fun k l u v h =>
    hcs.sameParam_of_eq (c := fun i s => g i (s, 0)) h
  have hpc : ∀ i s, p (g i (s, 0)) = D i s := hsh.1
  have hDper : ∀ i (s : ℝ) (k : ℤ), D i (s + k * (2 * Real.pi)) = D i s := fun i s k =>
    (D.periodic i).int_mul k s
  have hD'per : ∀ i (s : ℝ) (k : ℤ), D' i (s + k * (2 * Real.pi)) = D' i s := fun i s k =>
    (D'.periodic i).int_mul k s
  -- the arcs lie in the disc
  have harcD : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ),
      D (comp κ) u ∈ e₁.source ∧ ‖e₁ (D (comp κ) u)‖ ≤ ρ := fun κ u hu =>
    (hD _ u).2 ⟨κ, rfl, 0, by simpa using hu⟩
  have harcD' : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ),
      D' (comp κ) u ∈ e₁.source ∧ ‖e₁ (D' (comp κ) u)‖ ≤ ρ := fun κ u hu =>
    (hD' _ u).2 ⟨κ, rfl, 0, by simpa using hu⟩
  -- collars
  obtain ⟨η, hη, hη1, hlenη, hdisjη, hsrcη, hcolη⟩ := ArcCollar.exists_collar D comp lo hi hlo
    hlen hdisj (fun κ u hu => (harcD κ u hu).1)
  have hself : ∀ κ, ∀ u ∈ Icc (lo κ - η) (hi κ + η), ∀ μ, comp μ = comp κ → ∀ k : ℤ,
      u + k * (2 * Real.pi) ∈ Icc (lo μ - η) (hi μ + η) → μ = κ ∧ k = 0 := by
    intro κ u hu μ hμ k hk
    by_cases hκμ : μ = κ
    · subst hκμ
      exact ⟨rfl, ArcCollar.eq_zero_of_mem_Icc (a := lo μ - η) (b := hi μ + η)
        (by linarith [hlenη μ]) hu hk⟩
    · exact absurd hk (hdisjη κ μ (Ne.symm hκμ) hμ.symm u hu k)
  have hoffη : ∀ κ, ∀ u ∈ Icc (lo κ - η) (hi κ + η), u ∉ Ioo (lo κ) (hi κ) →
      D' (comp κ) u = D (comp κ) u := by
    intro κ u hu hnot
    refine (hoff _ u fun μ hμ k hk => ?_).1
    obtain ⟨rfl, rfl⟩ := hself κ u hu μ hμ k ⟨by linarith [hk.1], by linarith [hk.2]⟩
    simp only [Int.cast_zero, zero_mul, add_zero] at hk
    exact hnot hk
  have hsrcη' : ∀ κ, ∀ u ∈ Icc (lo κ - η) (hi κ + η), D' (comp κ) u ∈ e₁.source := by
    intro κ u hu
    by_cases h : u ∈ Ioo (lo κ) (hi κ)
    · exact (harcD' κ u ⟨h.1.le, h.2.le⟩).1
    · rw [hoffη κ u hu h]
      exact hsrcη κ u hu
  -- a larger disc
  obtain ⟨ρ', hρ', hrad⟩ := ArcCollar.exists_radius D hχ.target_eq comp
    (fun κ => lo κ - η / 2) (fun κ => hi κ + η / 2) (fun l u hs hn => by
      obtain ⟨κ, hκ, k, hk⟩ := (hD l u).1 ⟨hs, hn⟩
      exact ⟨κ, hκ, k, by linarith [hk.1], by linarith [hk.2]⟩)
  -- the two moves
  obtain ⟨Θ₁, hΘ₁, h1arc, h1col, h1off⟩ := exists_diffeomorph_layered_lift hE hps hg hsh hχ comp
    lo hi A B hη hlo hlenη hdisjη hsrcη hcolη
    (fun κ u hu j t hjt => (hD j t).1 (by rw [← hjt]; exact harcD κ u hu)) hmarks
  obtain ⟨Θ₂, hΘ₂, h2arc, h2col, h2far, h2out⟩ := exists_diffeomorph_layered_shear (I := I)
    (D := D) (D' := D') hps hχ hρ hρ' comp lo hi A B hη hη1 hsrcη hsrcη' hoffη
    (fun κ u hu => (harcD κ u hu).2) (fun κ u hu => (harcD' κ u hu).2) hB hlayer
  -- the images of the cores
  set c' : Fin n → ℝ → M := fun i s => Θ₂ (Θ₁ (g i (s, 0))) with hc'
  have hc'per : ∀ i (s : ℝ) (k : ℤ), c' i (s + k * (2 * Real.pi)) = c' i s := fun i s k => by
    simp only [hc', hcper]
  have harc : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ),
      c' (comp κ) u = χ (planeLift (e₁ (D' (comp κ) u)) + heightLift (A κ + B κ * u)) := by
    intro κ u hu
    show Θ₂ (Θ₁ (g (comp κ) (u, 0))) = _
    rw [h1arc κ u ⟨by linarith [hu.1], by linarith [hu.2]⟩, h2arc κ u hu]
  have hcol : ∀ κ, ∀ u ∈ Icc (lo κ - η) (hi κ + η), u ∉ Icc (lo κ) (hi κ) →
      ∃ z, c' (comp κ) u = χ (planeLift (e₁ (D (comp κ) u)) + heightLift z) := by
    intro κ u hu hnot
    have hnot' : u ∉ Ioo (lo κ) (hi κ) := fun h => hnot ⟨h.1.le, h.2.le⟩
    by_cases hin : u ∈ Icc (lo κ - η / 2) (hi κ + η / 2)
    · refine ⟨A κ + B κ * u, ?_⟩
      show Θ₂ (Θ₁ (g (comp κ) (u, 0))) = _
      rw [h1arc κ u hin, h2col κ u hu hnot']
    · obtain ⟨z, hz⟩ := h1col κ u hu
      refine ⟨z, ?_⟩
      show Θ₂ (Θ₁ (g (comp κ) (u, 0))) = _
      rw [hz]
      refine h2far _ z ?_
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨μ, hμ, k, hk⟩ := hrad (comp κ) u (hsrcη κ u hu) hlt.le
      obtain ⟨rfl, rfl⟩ := hself κ u hu μ hμ k ⟨by linarith [hk.1], by linarith [hk.2]⟩
      simp only [Int.cast_zero, zero_mul, add_zero] at hk
      exact hin ⟨hk.1.le, hk.2.le⟩
  have hoffc : ∀ l s,
      (∀ κ, comp κ = l → ∀ k : ℤ, s + k * (2 * Real.pi) ∉ Icc (lo κ - η) (hi κ + η)) →
      c' l s = g l (s, 0) := by
    intro l s h
    show Θ₂ (Θ₁ (g l (s, 0))) = _
    rw [h1off l s h]
    by_cases hr : g l (s, 0) ∈ range χ
    · have hs : D l s ∈ e₁.source := by
        rw [← hpc]
        exact (hχ.mem_range_iff (hint l s)).1 hr
      have hpt : χ (planeLift (e₁ (D l s)) + heightLift (fibreInv χ (g l (s, 0)) 2)) =
          g l (s, 0) := by
        have h1 := hχ.chart_proj_fibreInv hr
        rw [hpc] at h1
        rw [h1]
        have h2 : planeLift (shadowL (fibreInv χ (g l (s, 0)))) +
            heightLift (fibreInv χ (g l (s, 0)) 2) = fibreInv χ (g l (s, 0)) :=
          planeLift_add_heightLift _
        rw [h2, hχ.apply_fibreInv hr]
      rw [← hpt]
      refine h2far _ _ ?_
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨μ, hμ, k, hk⟩ := hrad l s hs hlt.le
      exact h μ hμ k ⟨by linarith [hk.1], by linarith [hk.2]⟩
    · exact h2out _ hr
  -- the curves lie over the curves of `D'`
  have hpc' : ∀ l s, p (c' l s) = D' l s := by
    intro l s
    by_cases h : ∃ κ, comp κ = l ∧ ∃ k : ℤ, s + k * (2 * Real.pi) ∈ Icc (lo κ - η) (hi κ + η)
    · obtain ⟨κ, rfl, k, hk⟩ := h
      rw [← hc'per _ s k, ← hD'per _ s k]
      by_cases hu : s + k * (2 * Real.pi) ∈ Icc (lo κ) (hi κ)
      · rw [harc κ _ hu, proj_planeLift_add_heightLift hχ, e₁.left_inv (harcD' κ _ hu).1]
      · obtain ⟨z, hz⟩ := hcol κ _ hk hu
        rw [hz, proj_planeLift_add_heightLift hχ, e₁.left_inv (hsrcη κ _ hk),
          hoffη κ _ hk (fun h => hu ⟨h.1.le, h.2.le⟩)]
    · simp only [not_exists, not_and] at h
      rw [hoffc l s h, hpc]
      exact ((hoff l s fun κ hκ k hk => h κ hκ k ⟨by linarith [hk.1], by linarith [hk.2]⟩).1).symm
  -- the disc is closed
  have hclosed : IsClosed {y | y ∈ e₁.source ∧ ‖e₁ y‖ ≤ ρ} := by
    have h1 : {y | y ∈ e₁.source ∧ ‖e₁ y‖ ≤ ρ} = e₁.symm '' Metric.closedBall 0 ρ := by
      ext y
      rw [hχ.mem_symm_image_iff, mem_closedBall_zero_iff]
      rfl
    rw [h1]
    exact (hχ.isCompact_symm_image (isCompact_closedBall 0 ρ)).isClosed
  -- the moved bands
  have hg' : IsTwistedBandFamily I fun i q => Θ₂ (Θ₁ (g i q)) :=
    (hg.comp_diffeomorph Θ₁).comp_diffeomorph Θ₂
  have hcs' := isCoreSystem_of_isTwistedBandFamily hg'
  have hΘ : IsotopyCarries I univ (id : M → M) (⇑Θ₂ ∘ ⇑Θ₁) := isotopyCarries_id_comp hΘ₁ hΘ₂
  refine ⟨Θ₁.trans Θ₂, hΘ, ?_⟩
  show D'.IsMarkedShadow o p c'
  refine isMarkedShadow_of_forall_exists_chart
    (fun k => hcs'.contMDiff_of_two_pi (c := c') k)
    (fun k u => hcs'.isInteriorPoint_of_two_pi (c := c') k u) hpc' fun i j s t hst hns => ?_
  by_cases hA : ∃ κ, comp κ = i ∧ ∃ k : ℤ, s + k * (2 * Real.pi) ∈ Icc (lo κ) (hi κ)
  · -- a vertex in the disc
    have hdi := (hD' i s).2 hA
    obtain ⟨κ, rfl, k, hk⟩ := hA
    obtain ⟨μ, rfl, k', hk'⟩ := (hD' j t).1 (by rw [← hst]; exact hdi)
    refine ⟨e₁, χ, hχ, hdi.1, ?_⟩
    have hm := hmarks' κ μ _ hk _ hk' (by rw [hD'per, hD'per]; exact hst)
      (by rw [sameParam_add_left, sameParam_add_right]; exact hns)
    rw [markedDir_add_int_mul, markedDir_add_int_mul] at hm
    have e1 : chartHeight χ (c' (comp κ) s) = A κ + B κ * (s + k * (2 * Real.pi)) := by
      rw [← hc'per _ s k, harc κ _ hk, hχ.chartHeight_eq (mem_range_self _), hχ.fibreInv_apply,
        planeLift_add_heightLift_two]
    have e2 : chartHeight χ (c' (comp μ) t) = A μ + B μ * (t + k' * (2 * Real.pi)) := by
      rw [← hc'per _ t k', harc μ _ hk', hχ.chartHeight_eq (mem_range_self _),
        hχ.fibreInv_apply, planeLift_add_heightLift_two]
    rw [e1, e2]
    exact hm
  · -- a vertex outside the disc
    have hB' : ¬ ∃ μ, comp μ = j ∧ ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Icc (lo μ) (hi μ) := fun h =>
      hA ((hD' i s).1 (by rw [hst]; exact (hD' j t).2 h))
    simp only [not_exists, not_and] at hA hB'
    have hoi := hoff i s fun κ hκ k hk => hA κ hκ k ⟨hk.1.le, hk.2.le⟩
    have hoj := hoff j t fun κ hκ k hk => hB' κ hκ k ⟨hk.1.le, hk.2.le⟩
    have hstD : D i s = D j t := by
      rw [← hoi.1, ← hoj.1]
      exact hst
    have hni : ∀ κ, comp κ = i → ∀ k : ℤ,
        s + k * (2 * Real.pi) ∉ Icc (lo κ - η) (hi κ + η) := by
      intro κ hκ k hk
      subst hκ
      exact hns ((sameParam_add_left k).1
        (hcolη κ _ hk (hA κ rfl k) j t (by rw [hDper]; exact hstD)))
    have hnj : ∀ κ, comp κ = j → ∀ k : ℤ,
        t + k * (2 * Real.pi) ∉ Icc (lo κ - η) (hi κ + η) := by
      intro κ hκ k hk
      subst hκ
      exact hns (SameParam.symm ((sameParam_add_left k).1
        (hcolη κ _ hk (hB' κ rfl k) i s (by rw [hDper]; exact hstD.symm))))
    obtain ⟨e₂, ψ₂, hfc, hsrc₂⟩ := hfib (g i (s, 0)) (hint i s)
    rw [hpc] at hsrc₂
    refine ⟨e₂, ψ₂, hfc, by rw [hoi.1]; exact hsrc₂, ?_⟩
    have hP := hsh.planeDet_mul_chartHeight_sub_pos hint hinj hfc hstD hns hsrc₂
    beta_reduce at hP
    rw [hoffc i s hni, hoffc j t hnj]
    -- the marked directions of `D'` and `D` agree outside the disc
    have hdir : ∀ l u,
        (∀ κ, comp κ = l → ∀ k : ℤ, u + k * (2 * Real.pi) ∉ Icc (lo κ) (hi κ)) →
        D'.markedDir e₂ l u = D.markedDir e₂ l u := by
      intro l u hu
      have hopen : IsOpen {w | D' l w ∉ {y | y ∈ e₁.source ∧ ‖e₁ y‖ ≤ ρ}} :=
        hclosed.isOpen_compl.preimage (D'.contMDiff l).continuous
      have hmem : u ∈ {w | D' l w ∉ {y | y ∈ e₁.source ∧ ‖e₁ y‖ ≤ ρ}} := fun h => by
        obtain ⟨κ, hκ, k, hk⟩ := (hD' l u).1 h
        exact hu κ hκ k hk
      have hev : (fun w => e₂ (D' l w)) =ᶠ[𝓝 u] fun w => e₂ (D l w) := by
        filter_upwards [hopen.mem_nhds hmem] with w hw
        rw [(hoff l w fun κ hκ k hk => hw ((hD' l w).2 ⟨κ, hκ, k, hk.1.le, hk.2.le⟩)).1]
      have hiff := (hoff l u fun κ hκ k hk => hu κ hκ k ⟨hk.1.le, hk.2.le⟩).2
      have hsign : D'.aheadSign l u = D.aheadSign l u := by
        unfold aheadSign
        by_cases h1 : D.IsAhead l u
        · rw [if_pos h1, if_pos (hiff.2 h1)]
        · rw [if_neg h1, if_neg fun h2 => h1 (hiff.1 h2)]
      unfold markedDir
      rw [hev.deriv_eq, hsign]
    rw [hdir i s hA, hdir j t hB']
    exact hP

end Diagram.MarkedDiagram
