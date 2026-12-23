/-
The forms of a family in the coordinates of a piece are smooth and closed.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.FamilyBound

/-!
# A family of propagators in the coordinates of a piece

At the configurations of a piece that are distinct inside the clusters the points are distinct
and away from infinity, so there the forms of a family in the coordinates of the piece are smooth
and have vanishing cyclic derivative, which is what Stokes' formula on one product of coordinates
asks.

## Main results

* `Manifold3.KKT.contDiffAt_pieceForms`
* `Manifold3.KKT.pieceForms_closed`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Reading alternating maps of two vectors as bilinear maps is bounded and linear. -/
theorem isBoundedLinearMap_twoFormBilin :
    IsBoundedLinearMap ℝ (twoFormBilin : (X [⋀^Fin 2]→L[ℝ] ℝ) → X →L[ℝ] X →L[ℝ] ℝ) :=
  IsLinearMap.with_bound
    ⟨fun α β => by ext u v; simp [twoFormBilin_apply],
      fun c α => by ext u v; simp [twoFormBilin_apply]⟩ 1 fun α => by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg α) (abs_twoFormBilin_le α)

/-- A closed two-form on a normed space has vanishing cyclic derivative. -/
theorem cyclic_fderiv_twoFormBilin {θ : X → X [⋀^Fin 2]→L[ℝ] ℝ} {x : X}
    (hθ : DifferentiableAt ℝ θ x) (hd : _root_.extDeriv θ x = 0) (a u v : X) :
    fderiv ℝ (fun w => twoFormBilin (θ w)) x a u v + fderiv ℝ (fun w => twoFormBilin (θ w)) x u v a +
      fderiv ℝ (fun w => twoFormBilin (θ w)) x v a u = 0 := by
  have hβ : DifferentiableAt ℝ (fun w => twoFormBilin (θ w)) x := by
    have hlin := isBoundedLinearMap_twoFormBilin (X := X)
    exact (IsBoundedLinearMap.differentiableAt (𝕜 := ℝ) (E := X [⋀^Fin 2]→L[ℝ] ℝ)
      (F := X →L[ℝ] X →L[ℝ] ℝ) hlin).comp x hθ
  have hval : ∀ p q c : X, fderiv ℝ (fun w => θ w ![p, q]) x c =
      fderiv ℝ (fun w => twoFormBilin (θ w)) x c p q := by
    intro p q c
    rw [show (fun w => θ w ![p, q]) = fun w => twoFormBilin (θ w) p q from
      funext fun w => (twoFormBilin_apply _ p q).symm]
    rw [fderiv_clm_apply (hβ.clm_apply (differentiableAt_const p)) (differentiableAt_const q),
      fderiv_clm_apply hβ (differentiableAt_const p)]
    simp
  have h := congrArg (fun α : X [⋀^Fin 3]→L[ℝ] ℝ => α ![a, u, v]) hd
  simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h
  rw [extDeriv_apply hθ, Fin.sum_univ_three,
    show (0 : Fin 3).removeNth ![a, u, v] = ![u, v] from funext fun i => by fin_cases i <;> rfl,
    show (1 : Fin 3).removeNth ![a, u, v] = ![a, v] from funext fun i => by fin_cases i <;> rfl,
    show (2 : Fin 3).removeNth ![a, u, v] = ![a, u] from funext fun i => by fin_cases i <;> rfl]
    at h
  simp only [hval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  have hanti : fderiv ℝ (fun w => twoFormBilin (θ w)) x u a v =
      -fderiv ℝ (fun w => twoFormBilin (θ w)) x u v a := by
    rw [← hval, ← hval, show (fun w => θ w ![a, v]) = fun w => -θ w ![v, a] from funext fun w => ?_,
      fderiv_fun_neg]
    · rfl
    · rw [show (![a, v] : Fin 2 → X) = ![v, a] ∘ ⇑(Equiv.swap 0 1) from
        funext fun i => by fin_cases i <;> rfl]
      exact (θ w).toAlternatingMap.map_swap _ (by decide)
  rw [hanti] at h
  simpa using h

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r ε : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {z : Fin m → M} {ι : Type*} {cl : Option (Fin m) → ι}

section

variable (he : IsEndParametrisation o e) (hr : r ≤ 1) (hε : IsRadius e r z ε)
  (hcl : ∀ a b, cl a = cl b ↔ place e z a = place e z b) {x : Fin m → E3}
  (hx : ∀ v, x v ∈ Metric.closedBall (placeCentre e (z v)) ε) (hsep : x ∈ separatedSet cl)
include he hr hε hcl hx hsep

/-- The points of a configuration distinct inside the clusters are distinct and away from
infinity. -/
theorem pieceMap_ne_of_separated {a b : Fin m} (hab : a ≠ b) :
    pieceMap e z x a ≠ pieceMap e z x b ∧ pieceMap e z x a ≠ e 0 := by
  have hmem : ∀ c : Option (Fin m),
      c.elim 0 x ∈ Metric.closedBall (placeCentre e (place e z c)) ε := by
    rintro (_ | v)
    · rw [show place e z none = e 0 from rfl, placeCentre_infinity]
      exact Metric.mem_closedBall_self hε.pos.le
    · exact hx v
  have key : ∀ c d : Option (Fin m), c ≠ d →
      placeMap e (place e z c) (c.elim 0 x) ≠ placeMap e (place e z d) (d.elim 0 x) := by
    intro c d hcd
    by_cases h : place e z c = place e z d
    · rw [← h]
      exact fun heq => hsep c d hcd ((hcl c d).2 h)
        (placeMap_injective he hr hε (hmem c) (h ▸ hmem d) heq)
    · exact hε.ne_of_place_ne c d h _ (hmem c) _ (hmem d)
  refine ⟨key (some a) (some b) fun h => hab (Option.some_injective _ h), ?_⟩
  have h := key (some a) none (by simp)
  rwa [show place e z none = e 0 from rfl, placeMap_infinity] at h

end

variable [T2Space M] (hΩ : IsFamily o e r τ B Ω) (hε : IsRadius e r z ε)
  (hcl : ∀ a b, cl a = cl b ↔ place e z a = place e z b) {D : Diagram (Fin m) Empty}
  (hD : D.HasNoLoop) {x : Fin m → E3}
  (hx : ∀ v, x v ∈ Metric.closedBall (placeCentre e (z v)) ε) (hsep : x ∈ separatedSet cl) (t : ℝ)
include hΩ hε hcl hD hx hsep

omit [T2Space M] in
/-- The pair of an edge is smooth near the configuration and at it in the domain of the family. -/
theorem eventually_contMDiffAt_edge (h : Fin m × Fin 3) :
    (∀ᶠ w in 𝓝 (t, x), ContMDiffAt 𝓘(ℝ, ℝ × (Fin m → E3)) familyModel ∞
      (fun w : ℝ × (Fin m → E3) =>
        (w.1, pieceMap e z w.2 h.1, pieceMap e z w.2 (D.slotPair h).1)) w) ∧
      (t, pieceMap e z x h.1, pieceMap e z x (D.slotPair h).1) ∈
        {q : ℝ × (M × M) | q.2.1 ≠ q.2.2 ∧ q.2.1 ≠ e 0 ∧ q.2.2 ≠ e 0} := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  have hA : ∀ v, ∀ᶠ w in 𝓝 (t, x), ContMDiffAt 𝓘(ℝ, ℝ × (Fin m → E3)) (𝓡 3) ∞
      (fun w : ℝ × (Fin m → E3) => pieceMap e z w.2 v) w := fun v => by
    have h1 : ∀ᶠ w in 𝓝 (t, x),
        ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ (placeMap e (z v)) (w.2 v) :=
      ((continuous_apply v).comp continuous_snd).continuousAt.eventually
        (eventually_contMDiffAt_placeMap he hr hε (a := some v) (hx v))
    refine h1.mono fun w hw => ?_
    exact hw.comp w ((contDiff_apply ℝ E3 v).comp contDiff_snd).contMDiff.contMDiffAt
  refine ⟨((hA h.1).and (hA (D.slotPair h).1)).mono fun w hw =>
    contDiff_fst.contMDiff.contMDiffAt.prodMk (hw.1.prodMk hw.2), ?_⟩
  exact ⟨(pieceMap_ne_of_separated he hr hε hcl hx hsep (slot_ends_ne hD h)).1,
    (pieceMap_ne_of_separated he hr hε hcl hx hsep (slot_ends_ne hD h)).2,
    (pieceMap_ne_of_separated he hr hε hcl hx hsep (slot_ends_ne hD h).symm).2⟩

/-- The forms pulled back to a piece are smooth at separated configurations. -/
theorem contDiffAt_familyPull_piece (h : Fin m × Fin 3) :
    ContDiffAt ℝ ∞ (familyPull Ω (fun x => pieceMap e z x h.1)
      (fun x => pieceMap e z x (D.slotPair h).1)) (t, x) := by
  obtain ⟨hev, hmem⟩ := eventually_contMDiffAt_edge hΩ hε hcl hD hx hsep t h
  exact contDiffAt_pullback
    ((isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).inter
      ((isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const).inter
        (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)))
    hΩ.smooth hev hmem

/-- **The forms of a piece are smooth at separated configurations.** -/
theorem contDiffAt_pieceForms (h : Fin m × Fin 3) :
    ContDiffAt ℝ ∞ (pieceForms Ω e z D h) (t, x) :=
  (IsBoundedLinearMap.contDiff (𝕜 := ℝ) (E := (ℝ × (Fin m → E3)) [⋀^Fin 2]→L[ℝ] ℝ)
    (F := (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ)
    isBoundedLinearMap_twoFormBilin).contDiffAt.comp (t, x)
    (contDiffAt_familyPull_piece hΩ hε hcl hD hx hsep t h)

/-- **The forms of a piece are closed.** -/
theorem pieceForms_closed (h : Fin m × Fin 3) (a u v : ℝ × (Fin m → E3)) :
    fderiv ℝ (pieceForms Ω e z D h) (t, x) a u v + fderiv ℝ (pieceForms Ω e z D h) (t, x) u v a +
      fderiv ℝ (pieceForms Ω e z D h) (t, x) v a u = 0 := by
  obtain ⟨hev, hmem⟩ := eventually_contMDiffAt_edge hΩ hε hcl hD hx hsep t h
  refine cyclic_fderiv_twoFormBilin
    ((contDiffAt_familyPull_piece hΩ hε hcl hD hx hsep t h).differentiableAt (by simp)) ?_ a u v
  set p₀ := (t, pieceMap e z x h.1, pieceMap e z x (D.slotPair h).1) with hp₀
  have hs : IsOpen {q : ℝ × (M × M) | q.2.1 ≠ q.2.2 ∧ q.2.1 ≠ e 0 ∧ q.2.2 ≠ e 0} :=
    (isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).inter
      ((isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const).inter
        (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const))
  have ht : (extChartAt familyModel p₀).target ∩ (extChartAt familyModel p₀).symm ⁻¹'
      {q | q.2.1 ≠ q.2.2 ∧ q.2.1 ≠ e 0 ∧ q.2.2 ≠ e 0} ∈ 𝓝 (extChartAt familyModel p₀ p₀) :=
    inter_mem ((isOpen_extChartAt_target p₀).mem_nhds (mem_extChartAt_target p₀))
      ((continuousAt_extChartAt_symm (I := familyModel) p₀).preimage_mem_nhds
        (hs.mem_nhds (by rw [extChartAt_to_inv]; exact hmem)))
  have hpull := extDeriv_pullback_apply (η := Ω) hev
    ((((hΩ.smooth p₀).contDiffAt ht).differentiableAt (by simp)).differentiableWithinAt)
  have hzero : Manifold.pullback 𝓘(ℝ, ℝ × (Fin m → E3)) familyModel
      (fun w : ℝ × (Fin m → E3) =>
        (w.1, pieceMap e z w.2 h.1, pieceMap e z w.2 (D.slotPair h).1))
      (Manifold.extDeriv familyModel Ω) (t, x) = 0 := by
    unfold Manifold.pullback
    rw [hΩ.closed _ hmem.1 hmem.2.1 hmem.2.2]
    ext w
    rfl
  rw [hzero] at hpull
  rw [← Manifold.extDeriv_self]
  exact hpull

end Manifold3.KKT

end
