import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FirstOrder
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group

/-!
# Defects of multiplicative cochains

Values on base edges give a matrix on every edge by spreading and the inverse chart, hence one on
every word in the edges. The defect is the trace-free part of the matrix of a triangle. To first
order in the defect the Bianchi identity says that the defect is closed, and a word in the normal
closure of some triangles gives the sum over it of any primitive of the defect on these triangles.

## Main results

* `Canon.CoreCover.isFirstOrder_edgeHom`
* `Canon.CoreCover.coboundary_defect_isLittleO`
* `Canon.CoreCover.exists_isFirstOrder_of_mem_normalClosure`
-/

noncomputable section

open Set Filter Asymptotics
open scoped MatrixGroups Matrix.Norms.Operator Topology

namespace Canon.CoreCover

open UpperHalfSpace3

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ}

variable (Γ V) in
/-- The ordered pairs of indices. -/
abbrev Edge : Type _ := (Γ × V) × (Γ × V)

/-- The translate of a word in the edges. -/
def translateWord (γ : Γ) : FreeGroup (Edge V Γ) →* FreeGroup (Edge V Γ) :=
  FreeGroup.map fun e => ((γ * e.1.1, e.1.2), (γ * e.2.1, e.2.2))

/-- The boundary of a triangle as a word in the edges. -/
def triangleWord (s : Fin 3 → Γ × V) : FreeGroup (Edge V Γ) :=
  FreeGroup.of (s 0, s 1) * FreeGroup.of (s 1, s 2) * (FreeGroup.of (s 0, s 2))⁻¹

/-- The matrix that values on base edges give to a word in the edges. -/
def edgeHom (u : baseTuples Γ g h c r 1 → Sl2) : FreeGroup (Edge V Γ) →* SL(2, ℂ) :=
  FreeGroup.lift fun e => Sl2.toSL (spread u ![e.1, e.2])

/-- The sum of a cochain over a word in the edges. -/
def edgeSum (x : (Fin 2 → Γ × V) → Sl2) (w : FreeGroup (Edge V Γ)) : Sl2 :=
  (FreeGroup.lift (fun e => Multiplicative.ofAdd (x ![e.1, e.2])) w).toAdd

/-- The matrix of an edge. -/
theorem edgeHom_of (u : baseTuples Γ g h c r 1 → Sl2) (e : Edge V Γ) :
    edgeHom u (FreeGroup.of e) = Sl2.toSL (spread u ![e.1, e.2]) :=
  FreeGroup.lift_apply_of

/-- The sum over an edge. -/
theorem edgeSum_of (x : (Fin 2 → Γ × V) → Sl2) (e : Edge V Γ) :
    edgeSum x (FreeGroup.of e) = x ![e.1, e.2] := by
  simp [edgeSum]

/-- The sum over the empty word. -/
theorem edgeSum_one (x : (Fin 2 → Γ × V) → Sl2) : edgeSum x 1 = 0 := by
  simp [edgeSum]

/-- The sum over a product of words. -/
theorem edgeSum_mul (x : (Fin 2 → Γ × V) → Sl2) (v w : FreeGroup (Edge V Γ)) :
    edgeSum x (v * w) = edgeSum x v + edgeSum x w := by
  simp [edgeSum]

/-- The sum over an inverse word. -/
theorem edgeSum_inv (x : (Fin 2 → Γ × V) → Sl2) (w : FreeGroup (Edge V Γ)) :
    edgeSum x w⁻¹ = -edgeSum x w := by
  simp [edgeSum]

/-- The sum over a triangle is the coboundary. -/
theorem edgeSum_triangleWord (x : (Fin 2 → Γ × V) → Sl2) {s : Fin 3 → Γ × V}
    (hs : Meets g h c r s) : edgeSum x (triangleWord s) = coboundary g h c r 1 x s := by
  have e0 : s ∘ Fin.succ = ![s 1, s 2] := by funext j; fin_cases j <;> rfl
  have e1 : s ∘ (1 : Fin 3).succAbove = ![s 0, s 2] := by funext j; fin_cases j <;> rfl
  have e2 : s ∘ (2 : Fin 3).succAbove = ![s 0, s 1] := by funext j; fin_cases j <;> rfl
  simp [triangleWord, edgeSum_mul, edgeSum_inv, edgeSum_of, coboundary, hs, Fin.sum_univ_three,
    e0, e1, e2]
  abel

/-- The coboundary in degree two. -/
theorem coboundary_two_apply (x : (Fin 3 → Γ × V) → Sl2) {s : Fin 4 → Γ × V}
    (hs : Meets g h c r s) : coboundary g h c r 2 x s =
      x ![s 1, s 2, s 3] - x ![s 0, s 2, s 3] + x ![s 0, s 1, s 3] - x ![s 0, s 1, s 2] := by
  have e : ∀ j : Fin 4, ∀ i k l : Fin 4, (j.succAbove 0 = i ∧ j.succAbove 1 = k ∧
      j.succAbove 2 = l) → s ∘ j.succAbove = ![s i, s k, s l] := fun j i k l hj => by
    funext a
    fin_cases a <;> simp [hj.1, hj.2.1, hj.2.2]
  classical
  simp only [coboundary, LinearMap.coe_mk, AddHom.coe_mk, if_pos hs]
  show ∑ j : Fin 4, (-1 : ℝ) ^ (j : ℕ) • x (s ∘ j.succAbove) = _
  rw [Fin.sum_univ_four, e 0 1 2 3 (by decide), e 1 0 2 3 (by decide),
    e 2 0 1 3 (by decide), e 3 0 1 2 (by decide)]
  simp [pow_succ]
  abel

/-- The values on base edges avoid the branch cut of the inverse chart. -/
def IsSmall (u : baseTuples Γ g h c r 1 → Sl2) : Prop :=
  ∀ s, Sl2.disc (u s) ∈ Complex.slitPlane

/-- The four triangles of a tetrahedron satisfy the Bianchi identity. -/
theorem triangleWord_bianchi (w x y z : Γ × V) :
    triangleWord ![w, x, y] * triangleWord ![w, y, z] =
      FreeGroup.of (w, x) * triangleWord ![x, y, z] * (FreeGroup.of (w, x))⁻¹ *
        triangleWord ![w, x, z] := by
  simp only [triangleWord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  group

/-- A spread cochain of small values avoids the branch cut. -/
theorem IsSmall.spread {u : baseTuples Γ g h c r 1 → Sl2} (hu : IsSmall u)
    (s : Fin 2 → Γ × V) : Sl2.disc (CoreCover.spread u s) ∈ Complex.slitPlane := by
  by_cases hs : Meets g h c r s
  · rw [spread_of_meets u hs]
    exact Sl2.disc_adjoint_mem_slitPlane _ (hu _)
  · rw [spread_of_not_meets u hs]
    simp [Sl2.disc]

/-- Translation twists the matrix of a word. -/
theorem edgeHom_translateWord {u : baseTuples Γ g h c r 1 → Sl2} (hu : IsSmall u) (γ : Γ)
    (w : FreeGroup (Edge V Γ)) : edgeHom u (translateWord γ w) = twist γ.1 (edgeHom u w) := by
  refine DFunLike.congr_fun (f := (edgeHom u).comp (translateWord γ))
    (g := (twist γ.1).comp (edgeHom u)) (FreeGroup.ext_hom _ _ fun e => ?_) w
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, translateWord, FreeGroup.map.of, edgeHom_of,
    edgeHom_of, ← Sl2.toSL_adjoint _ (hu.spread _), ← spread_translate]
  congr 2
  funext j
  fin_cases j <;> rfl

/-- The trace-free parts of the matrices of the base triangles. -/
def defect (u : baseTuples Γ g h c r 1 → Sl2) (s : baseTuples Γ g h c r 2) : Sl2 :=
  Sl2.ofMatrix (edgeHom u (triangleWord s.1)).1

/-- The spread defect is the trace-free part of the matrix of each meeting triangle. -/
theorem spread_defect {u : baseTuples Γ g h c r 1 → Sl2} (hu : IsSmall u) {s : Fin 3 → Γ × V}
    (hs : Meets g h c r s) :
    spread (defect u) s = Sl2.ofMatrix (edgeHom u (triangleWord s)).1 := by
  rw [spread_of_meets _ hs, defect, ← Sl2.ofMatrix_twist, ← edgeHom_translateWord hu]
  have h1 : ∀ j, ((s 0).1 * ((baseOf hs).1 j).1, ((baseOf hs).1 j).2) = s j := fun j =>
    Prod.ext (mul_inv_cancel_left _ _) rfl
  simp only [triangleWord, translateWord, map_mul, map_inv, FreeGroup.map.of, h1]

variable [Fintype (baseTuples Γ g h c r 1)]

omit [Fintype (baseTuples Γ g h c r 1)] in
/-- Spreading is bounded on each tuple. -/
theorem spread_isBigO {n : ℕ} [Fintype (baseTuples Γ g h c r n)] {α : Type*} (l : Filter α)
    (u : α → baseTuples Γ g h c r n → Sl2) (s : Fin (n + 1) → Γ × V) :
    (fun a => spread (u a) s) =O[l] u := by
  by_cases hs : Meets g h c r s
  · refine IsBigO.congr_left ?_ fun a => (spread_of_meets (u a) hs).symm
    exact ((Sl2.adjoint (s 0).1.1).isBigO_comp _ l).trans
      (isBigO_of_le l fun a => norm_le_pi_norm (u a) (baseOf hs))
  · exact (isBigO_zero u l).congr_left fun a => (spread_of_not_meets (u a) hs).symm

/-- The matrix of a word is to first order the sum over the word. -/
theorem isFirstOrder_edgeHom (w : FreeGroup (Edge V Γ)) :
    Sl2.IsFirstOrder (𝓝 0) id (fun u : baseTuples Γ g h c r 1 → Sl2 => edgeHom u w)
      fun u => edgeSum (spread u) w := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    simp only [map_one, edgeSum_one]
    exact .one _ _
  | of e =>
    simp only [edgeHom_of, edgeSum_of]
    exact .toSL (spread_isBigO _ _ _) tendsto_id
  | inv_of e ih =>
    simp only [map_inv, edgeSum_inv]
    exact ih.inv
  | mul v w hv hw =>
    simp only [map_mul, edgeSum_mul]
    exact hv.mul hw tendsto_id

/-- The matrix of a word is continuous at zero. -/
theorem tendsto_edgeHom (w : FreeGroup (Edge V Γ)) :
    Tendsto (fun u : baseTuples Γ g h c r 1 → Sl2 => (edgeHom u w).1) (𝓝 0) (𝓝 1) :=
  (isFirstOrder_edgeHom w).tendsto tendsto_id

/-- Values near zero are small. -/
theorem eventually_isSmall :
    ∀ᶠ u : baseTuples Γ g h c r 1 → Sl2 in 𝓝 0, IsSmall u :=
  eventually_all.2 fun s => ((Sl2.continuous_disc.comp (continuous_apply s)).tendsto 0).eventually
    (Complex.isOpen_slitPlane.eventually_mem (by simp [Sl2.disc]))

/-- The defect tends to zero at zero. -/
theorem tendsto_defect :
    Tendsto (defect : (baseTuples Γ g h c r 1 → Sl2) → baseTuples Γ g h c r 2 → Sl2) (𝓝 0)
      (𝓝 0) :=
  tendsto_pi_nhds.2 fun _ =>
    (Sl2.ofMatrixL.continuous.tendsto' 1 0 Sl2.ofMatrix_one).comp (tendsto_edgeHom _)

variable [Fintype (baseTuples Γ g h c r 2)]

/-- Near zero the matrix of each meeting triangle is the inverse chart of the spread defect. -/
theorem eventually_edgeHom_triangleWord :
    ∀ᶠ u : baseTuples Γ g h c r 1 → Sl2 in 𝓝 0, IsSmall u ∧ ∀ s, Meets g h c r s →
      edgeHom u (triangleWord s) = Sl2.toSL (spread (defect u) s) := by
  have hpos : ∀ᶠ u : baseTuples Γ g h c r 1 → Sl2 in 𝓝 0, ∀ t : baseTuples Γ g h c r 2,
      0 < (edgeHom u (triangleWord t.1)).1.trace.re :=
    eventually_all.2 fun t => by
      refine (((Complex.continuous_re.comp continuous_id.matrix_trace).tendsto 1).comp
        (tendsto_edgeHom _)).eventually (isOpen_Ioi.eventually_mem ?_)
      simp [Matrix.trace_fin_two]
  filter_upwards [eventually_isSmall, hpos] with u hu hp
  refine ⟨hu, fun s hs => ?_⟩
  have hw : triangleWord s = translateWord (s 0).1 (triangleWord (baseOf hs).1) := by
    have h1 : ∀ j, ((s 0).1 * ((baseOf hs).1 j).1, ((baseOf hs).1 j).2) = s j := fun j =>
      Prod.ext (mul_inv_cancel_left _ _) rfl
    simp only [triangleWord, translateWord, map_mul, map_inv, FreeGroup.map.of, h1]
  rw [spread_defect hu hs, Sl2.toSL_ofMatrix]
  rw [hw, edgeHom_translateWord hu, Sl2.re_trace_twist]
  exact hp _

/-- The matrix of a meeting triangle is to first order its defect. -/
theorem isFirstOrder_triangleWord {s : Fin 3 → Γ × V} (hs : Meets g h c r s) :
    Sl2.IsFirstOrder (𝓝 0) (defect : (baseTuples Γ g h c r 1 → Sl2) → _)
      (fun u => edgeHom u (triangleWord s)) fun u => spread (defect u) s :=
  (Sl2.IsFirstOrder.toSL (spread_isBigO _ _ _) tendsto_defect).congr_family <| by
    filter_upwards [eventually_edgeHom_triangleWord] with u hu
    exact (hu.2 s hs).symm

/-- The Bianchi identity: the defect is closed to first order in itself. -/
theorem coboundary_defect_isLittleO (s : Fin 4 → Γ × V) :
    (fun u : baseTuples Γ g h c r 1 → Sl2 => coboundary g h c r 2 (spread (defect u)) s)
      =o[𝓝 0] defect := by
  by_cases hs : Meets g h c r s
  swap
  · exact (isLittleO_zero _ _).congr_left fun u => by simp [coboundary, hs]
  have hT : ∀ i j k : Fin 4, Sl2.IsFirstOrder (𝓝 0)
      (defect : (baseTuples Γ g h c r 1 → Sl2) → _)
      (fun u => edgeHom u (triangleWord ![s i, s j, s k]))
      fun u => spread (defect u) ![s i, s j, s k] := fun i j k =>
    isFirstOrder_triangleWord <| by
      convert hs.comp ![i, j, k] using 1
      funext a
      fin_cases a <;> rfl
  have hid := triangleWord_bianchi (s 0) (s 1) (s 2) (s 3)
  have hU : Tendsto (fun u : baseTuples Γ g h c r 1 → Sl2 =>
      (edgeHom u (FreeGroup.of (s 0, s 1))).1) (𝓝 0) (𝓝 (1 : SL(2, ℂ)).1) :=
    tendsto_edgeHom _
  have h1 := (hT 0 1 2).mul (hT 0 2 3) tendsto_defect
  have h2 := (((hT 1 2 3).conj hU).mul (hT 0 1 3) tendsto_defect).congr_family
    (g := fun u => edgeHom u (triangleWord ![s 0, s 1, s 2]) *
      edgeHom u (triangleWord ![s 0, s 2, s 3]))
    (.of_forall fun u => by
      simp only [← map_inv, ← map_mul]
      rw [hid])
  refine (h2.ofMatrix_sub.sub h1.ofMatrix_sub).neg_left.congr_left fun u => ?_
  rw [coboundary_two_apply _ hs, map_one, Sl2.adjoint_one]
  abel

/-- A word in the normal closure of meeting triangles is to first order in the defect a linear
function of it, equal to the sum over the word of any primitive on these triangles. -/
theorem exists_isFirstOrder_of_mem_normalClosure {T : Set (Fin 3 → Γ × V)}
    (hT : ∀ s ∈ T, Meets g h c r s) {w : FreeGroup (Edge V Γ)}
    (hw : w ∈ Subgroup.normalClosure (triangleWord '' T)) :
    ∃ X : (baseTuples Γ g h c r 2 → Sl2) →L[ℝ] Sl2,
      Sl2.IsFirstOrder (𝓝 0) (defect : (baseTuples Γ g h c r 1 → Sl2) → _)
        (fun u => edgeHom u w) (fun u => X (defect u)) ∧
      ∀ y e, (∀ s ∈ T, coboundary g h c r 1 e s = spread y s) → edgeSum e w = X y := by
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨t, ⟨s, hs, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.1 hw
    obtain ⟨v, rfl⟩ := isConj_iff.1 hconj
    refine ⟨(Sl2.adjoint (s 0).1.1).comp (ContinuousLinearMap.proj (baseOf (hT s hs))), ?_,
      fun y e he => ?_⟩
    · refine (((isFirstOrder_triangleWord (hT s hs)).conj (U₀ := 1)
        (U := fun u => edgeHom u v) (tendsto_edgeHom v)).congr_family
          (.of_forall fun u => by rw [map_mul, map_mul, map_inv])).congr_term fun u => ?_
      rw [map_one, Sl2.adjoint_one, spread_of_meets _ (hT s hs)]
      rfl
    · rw [edgeSum_mul, edgeSum_mul, edgeSum_inv, add_neg_cancel_comm,
        edgeSum_triangleWord e (hT s hs), he s hs, spread_of_meets _ (hT s hs)]
      rfl
  | one =>
    exact ⟨0, (Sl2.IsFirstOrder.one _ _).congr_family (.of_forall fun u => (map_one _).symm),
      fun y e _ => by rw [edgeSum_one, zero_apply]⟩
  | mul v w _ _ hv hw =>
    obtain ⟨X, hX, hXe⟩ := hv
    obtain ⟨Y, hY, hYe⟩ := hw
    exact ⟨X + Y, ((hX.mul hY tendsto_defect).congr_family
      (.of_forall fun u => (map_mul _ _ _).symm)).congr_term fun u => rfl,
      fun y e he => by rw [edgeSum_mul, hXe y e he, hYe y e he, add_apply]⟩
  | inv w _ hw =>
    obtain ⟨X, hX, hXe⟩ := hw
    exact ⟨-X, (hX.inv.congr_family (.of_forall fun u => (map_inv _ _).symm)).congr_term
      fun u => rfl, fun y e he => by rw [edgeSum_inv, hXe y e he, neg_apply]⟩

end Canon.CoreCover

end
