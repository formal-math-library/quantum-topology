/-
Line bundles on the projective line are coherent; the functions on its open orbit are not.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProjectiveLine

/-!
# Coherent modules on the projective line

The projective line is not affine, so its coherent modules are more than the finite graded modules
over one ring.  Its line bundles are coherent.  The functions on the open orbit form a module
compatible with restriction that is not coherent, as it is not finite near the fixed points.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.isCoherent_lineBundle`
* `FurtherTheory.EquivariantSheaf.orbitSheaf`, `not_isCoherent_orbitSheaf`
-/

open CategoryTheory TensorProduct LaurentCoaction LaurentPolynomial
open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram
  AlgebraicGeometry.GradedRingDiagram.ProjectiveLine

noncomputable section

namespace FurtherTheory.EquivariantSheaf

/-- A homogeneous function on a chart vanishes if it does at the point `1`. -/
theorem eq_zero_of_lift_eq_zero {M : AddSubmonoid ℤ} {d : ℤ} {g : AddMonoidAlgebra ℂ M}
    (hg : g ∈ piece (coneCoaction M) d) (h : AddMonoidAlgebra.lift ℂ ℂ M 1 g = 0) : g = 0 := by
  by_cases hd : d ∈ M
  · have key : ∀ p : AddMonoidAlgebra ℂ M, (coneCoaction M p).coeff d = AddMonoidAlgebra.single
        ⟨d, hd⟩ (AddMonoidAlgebra.lift ℂ ℂ M 1 ((coneCoaction M p).coeff d)) := fun p => by
      induction p using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq =>
        rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add,
          AddMonoidAlgebra.single_add]
        exact congrArg₂ (· + ·) hp hq
      | single n c =>
        rw [coneCoaction_single, coeff_C_mul_T]
        split_ifs with h
        · obtain ⟨n, hn⟩ := n
          obtain rfl : d = n := h
          simp
        · simp
    have h1 := key g
    rw [(mem_piece _).1 hg, coeff_C_mul_T, if_pos rfl, h, AddMonoidAlgebra.single_zero] at h1
    exact h1
  · exact eq_zero_of_notMem hd hg

/-- A function on a chart of the line, as one on the line times a point and back. -/
theorem lift_app_fst_app (U : {s : Finset (Fin 2) // s.Nonempty} × PUnit)
    (g : projectiveLine.ring U.1) :
    (Map.lift (Map.id projectiveLine) (toPoint projectiveLine)).app U.1
      ((Map.fst projectiveLine point).app U g) = g := by
  have h := Algebra.TensorProduct.lift_tmul (R := ℂ) (S := ℂ)
    ((Map.id projectiveLine).app U.1) ((toPoint projectiveLine).app U.1)
    (fun _ _ => Commute.all _ _) g 1
  exact h.trans ((congrArg (g * ·) (map_one ((toPoint projectiveLine).app U.1))).trans (mul_one g))

/-- A function on the line times a point, as one on the line and back. -/
theorem fst_app_lift_app (U : {s : Finset (Fin 2) // s.Nonempty} × PUnit)
    (g : (projectiveLine.prod point).ring U) :
    (Map.fst projectiveLine point).app U
      ((Map.lift (Map.id projectiveLine) (toPoint projectiveLine)).app U.1 g) = g := by
  induction g using TensorProduct.induction_on with
  | zero => exact (congrArg _ (map_zero _)).trans (map_zero _)
  | tmul a b =>
    let c : ℂ := b
    have h : (show (projectiveLine.prod point).ring U from a ⊗ₜ[ℂ] b) =
        c • (Map.fst projectiveLine point).app U a := by
      show a ⊗ₜ[ℂ] b = c • a ⊗ₜ[ℂ] (1 : ℂ)
      rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
      rfl
    refine Eq.trans ?_ h.symm
    refine (congrArg (fun t => (Map.fst projectiveLine point).app U
      ((Map.lift (Map.id projectiveLine) (toPoint projectiveLine)).app U.1 t)) h).trans ?_
    refine (congrArg _ (map_smul _ c _)).trans ((map_smul _ c _).trans ?_)
    exact congrArg (fun t => c • (Map.fst projectiveLine point).app U t) (lift_app_fst_app U a)
  | add g g' hg hg' =>
    exact (congrArg _ (map_add _ g g')).trans ((map_add _ _ _).trans
      (congrArg₂ (· + ·) hg hg'))

/-- A homogeneous function on the line times a point vanishes if it does at the point `1`. -/
theorem eq_zero_of_evalOne_eq_zero {U : {s : Finset (Fin 2) // s.Nonempty} × PUnit} {d : ℤ}
    {f : (projectiveLine.prod point).ring U} (hf : f ∈ (projectiveLine.prod point).piece U d)
    (h : evalOne U f = 0) : f = 0 :=
  (fst_app_lift_app U f).symm.trans ((congrArg _ (eq_zero_of_lift_eq_zero
    ((Map.lift (Map.id projectiveLine) (toPoint projectiveLine)).app_mem_piece (U := U.1) hf)
    h)).trans (map_zero _))

/-- There is a function of each weight of the chart with the value `1`. -/
theorem exists_evalOne_eq_one {U : {s : Finset (Fin 2) // s.Nonempty} × PUnit} {d : ℤ}
    (hd : d ∈ lineWeights U.1) :
    ∃ f ∈ (projectiveLine.prod point).piece U d, evalOne U f = 1 := by
  have h1 : (show projectiveLine.ring U.1 from AddMonoidAlgebra.single ⟨d, hd⟩ 1) ∈
      projectiveLine.piece U.1 d := (mem_piece _).2 (coneCoaction_single _ ⟨d, hd⟩ 1)
  refine ⟨_, (Map.fst projectiveLine point).app_mem_piece (U := U) h1, ?_⟩
  refine (congrArg (AddMonoidAlgebra.lift ℂ ℂ (lineWeights U.1) 1) (lift_app_fst_app U _)).trans ?_
  exact (AddMonoidAlgebra.lift_single _ _ _).trans (by simp)

/-- **The line bundles `O(k)` on the projective line are coherent.** -/
theorem isCoherent_lineBundle (k : ℤ) : IsCoherent (lineBundle k) := by
  classical
  intro U
  let w : ℤ := if (0 : Fin 2) ∈ U.1.1 then 0 else k
  have hU : (0 : Fin 2) ∉ U.1.1 → (1 : Fin 2) ∈ U.1.1 := fun h0 => by
    obtain ⟨i, hi⟩ := U.1.2
    match i, hi with
    | 0, hi => exact absurd hi h0
    | 1, hi => exact hi
  have hw₀ : (0 : Fin 2) ∈ U.1.1 → w = 0 := fun h => if_pos h
  have hw₁ : (0 : Fin 2) ∉ U.1.1 → w = k := fun h => if_neg h
  have hw : HasSection k ⟨U, w⟩ :=
    ⟨fun h => (hw₀ (not_not.1 fun h' => h (hU h'))).ge, fun h => (hw₁ h).le⟩
  have hd : ∀ A : (projectiveLine.prod point).Site, U ≤ A.pos → HasSection k A →
      A.wt - w ∈ lineWeights A.pos.1 := fun A hA h =>
    ⟨fun h' => by
      rw [hw₀ (not_not.1 fun h₀ => h' (hA.1 (hU h₀))), sub_zero]
      exact h.1 h', fun h' => by
      rw [hw₁ fun h₀ => h' (hA.1 h₀)]
      exact sub_nonpos.2 (h.2 h')⟩
  refine ⟨1, 0, fun _ => w, Fin.elim0, fun _ => (⟨1, fun h => absurd hw h⟩ : lineSections k ⟨U, w⟩),
    fun _ j => j.elim0, fun A hA => ⟨fun y => ?_, fun f =>
      ⟨fun h => ⟨fun j => j.elim0, fun i => ?_⟩, ?_⟩⟩⟩
  · change lineSections k A at y
    by_cases hy : HasSection k A
    · obtain ⟨f, hf, hf'⟩ := exists_evalOne_eq_one (hd A hA hy)
      refine ⟨fun _ => Site.homMk hA (Submodule.smul_mem _ y.1 hf), ?_⟩
      rw [Fin.sum_univ_one]
      refine Subtype.ext ?_
      show 1 * evalOne A.pos (y.1 • f) = y.1
      rw [map_smul, hf', smul_eq_mul, mul_one, one_mul]
    · refine ⟨0, ?_⟩
      rw [Fin.sum_univ_one]
      refine Subtype.ext ?_
      show 1 * evalOne A.pos 0 = y.1
      rw [map_zero, mul_zero, y.2 hy]
  · obtain rfl := Subsingleton.elim i 0
    rw [Fin.sum_univ_one] at h
    have h' : 1 * evalOne A.pos (f 0).1 = 0 := congrArg Subtype.val h
    rw [one_mul] at h'
    exact Subtype.ext (eq_zero_of_evalOne_eq_zero (f 0).2.1 h')
  · rintro ⟨g, hg⟩
    rw [Fin.sum_univ_one, hg 0]
    exact Subtype.ext ((one_mul _).trans (map_zero (evalOne A.pos)))

/-- The functions on the open orbit: scalars in every weight on every open. -/
def orbitSheaf : (projectiveLine.prod point).Modules where
  obj :=
    { obj := fun _ => ModuleCat.of ℂ ℂ
      map := fun {_ B} f => ModuleCat.ofHom (LinearMap.mulRight ℂ (evalOne B.pos f.1))
      map_id := fun A => ModuleCat.hom_ext (LinearMap.ext fun (r : ℂ) => by
        show r * evalOne A.pos 1 = r
        rw [map_one, mul_one])
      map_comp := fun {A B D} f g => ModuleCat.hom_ext (LinearMap.ext fun (r : ℂ) => by
        show r * evalOne D.pos (f ≫ g).1 = r * evalOne B.pos f.1 * evalOne D.pos g.1
        rw [mul_assoc]
        congr 1
        by_cases h : B.pos ≤ D.pos
        · rw [Site.comp_coe, Site.compVal_eq f.2.2 _ h, map_mul, evalOne_res]
        · rw [Site.comp_coe, Site.compVal_of_not_le _ g h, g.2.2 h]
          simp) }
  property A B c f g := ModuleCat.hom_ext (LinearMap.ext fun (r : ℂ) => by
    show r * evalOne B.pos (c • f.1 + g.1) = c * (r * evalOne B.pos f.1) + r * evalOne B.pos g.1
    rw [map_add, map_smul, smul_eq_mul]
    ring)

/-- **The functions on the open orbit are not coherent**: near a fixed point finitely many sections
generate none of low weight. -/
theorem not_isCoherent_orbitSheaf : ¬IsCoherent orbitSheaf := fun h => by
  let U : {s : Finset (Fin 2) // s.Nonempty} × PUnit := (⟨{0}, Finset.singleton_nonempty 0⟩, ⟨⟩)
  obtain ⟨a, b, w, v, x, c, hx⟩ := h U
  obtain ⟨m, hm⟩ := (Set.finite_range w).bddBelow
  obtain ⟨f, hf⟩ := (hx ⟨U, m - 1⟩ le_rfl).1 (1 : ℂ)
  refine one_ne_zero (α := ℂ) (hf.symm.trans (Finset.sum_eq_zero fun i _ => ?_))
  have hi : m - 1 - w i ∉ lineWeights U.1 := fun h' => by
    have h₁ : 0 ≤ m - 1 - w i := h'.1 (by decide)
    have h₂ : m ≤ w i := hm ⟨i, rfl⟩
    omega
  have h0 : evalOne U (f i).1 = 0 := (congrArg (AddMonoidAlgebra.lift ℂ ℂ (lineWeights U.1) 1)
    (eq_zero_of_notMem hi ((Map.lift (Map.id projectiveLine) (toPoint projectiveLine)).app_mem_piece
      (U := U.1) (f i).2.1))).trans (map_zero _)
  exact (congrArg ((show ℂ from x i) * ·) h0).trans (mul_zero _)

end FurtherTheory.EquivariantSheaf

end
