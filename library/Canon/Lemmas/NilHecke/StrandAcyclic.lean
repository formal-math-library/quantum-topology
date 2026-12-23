import Canon.Lemmas.NilHecke.BlockStaircase
import Canon.Lemmas.NilHecke.StrandPDG
import Canon.Lemmas.PDG.Homotopy

/-!
# The p-DG nilHecke algebra on at least `p` strands is acyclic

For `p ≤ n` the algebra `NH_n` has an element `b` of degree `-2` with `∂ b = 1`
(`NilHecke.exists_derivation_eq_one`), so multiplication by it contracts every module. This
categorifies `E ^ p = 0`.
-/

noncomputable section

open MvPolynomial

namespace NilHecke

variable (k : Type*) [CommRing k] (m : ℕ)

/-- The equivalence with `NilHeckeAlgebra k m` matches the two gradings by words. -/
theorem map_strandGrading (d : ℤ) :
    (strandGrading k (m + 1) d).map (strandEquiv k m).toLinearMap =
      (NilAffineHecke.gradedPart k m d).map
        (RingQuot.mkAlgHom k (NilHeckeAlgebra.Rel k m)).toLinearMap := by
  rw [strandGrading, NilAffineHecke.gradedPart, Submodule.map_span, Submodule.map_span]
  refine congrArg _ (Set.ext fun a => ⟨?_, ?_⟩)
  all_goals
    rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    refine ⟨_, ⟨l, hl, rfl⟩, ?_⟩
    simp only [AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun g _ => ?_)
    rcases g with i | j <;>
      simp [strandEquiv_dot, strandEquiv_crossing, NilHeckeAlgebra.x, NilHeckeAlgebra.u]

variable {k}

/-- For `p ≤ n` some element of degree `-2` has derivative `1`. -/
theorem exists_derivation_eq_one [IsDomain k] {p : ℕ} (hp : 1 ≤ p) (hp0 : (p : k) = 0) {n : ℕ}
    (hn : p ≤ n) {D : StrandAlgebra k n →ₗ[k] StrandAlgebra k n} (hD : PDG.IsLeibniz D)
    (hx : ∀ i, D (dot k i) = dot k i ^ 2)
    (hu : ∀ j, D (crossing k j) =
      -(dot k (leftStrand j) * crossing k j) - crossing k j * dot k (rightStrand j)) :
    ∃ b ∈ strandGrading k n (-2), D b = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let E := mkDerivation k fun i : Fin (m + 1) => (X i ^ 2 : MvPolynomial (Fin (m + 1)) k)
  have hE : ∀ i, E (X i) = X i ^ 2 := fun i => mkDerivation_X k _ i
  obtain ⟨b, hb, hb1, hbdeg⟩ :=
    exists_commutator_staircaseDifferential_eq_one (D := E) hE hp hn hp0
  rw [← range_polynomialRep] at hb
  obtain ⟨b, rfl⟩ := hb
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hb1 hbdeg
  let e := strandEquiv k m
  let DA : NilHeckeAlgebra k m →ₗ[k] NilHeckeAlgebra k m :=
    e.toLinearMap ∘ₗ D ∘ₗ e.symm.toLinearMap
  have hA : ∀ a b, DA (a * b) = DA a * b + a * DA b := fun a b => by simp [DA, e, hD _ _]
  have hAx : ∀ i, DA (NilHeckeAlgebra.x k i) = NilHeckeAlgebra.x k i ^ 2 := fun i => by
    rw [← strandEquiv_dot]
    simp [DA, e, hx]
  have hAu : ∀ j, DA (NilHeckeAlgebra.u k j) =
      -(NilHeckeAlgebra.x k j.castSucc * NilHeckeAlgebra.u k j) -
        NilHeckeAlgebra.u k j * NilHeckeAlgebra.x k j.succ := fun j => by
    rw [← strandEquiv_crossing k m j, ← strandEquiv_dot k m, ← strandEquiv_dot k m]
    simp only [DA, e, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply,
      hu, map_sub, map_neg, map_mul]
    rfl
  have hDA : DA b = 1 := NilHeckeAlgebra.polynomialRep_injective k m (by
    rw [← NilHeckeAlgebra.commutator_staircaseDifferential_polynomialRep hE hA hAx hAu, hb1,
      map_one])
  refine ⟨e.symm b, ?_, e.injective (by simpa [DA] using hDA.trans (map_one e).symm)⟩
  have h := (NilHeckeAlgebra.mem_gradedPart_iff k m (-2) b).mpr fun c P hP => by
    rw [← sub_eq_add_neg]
    exact hbdeg 2 c P hP
  rw [← map_strandGrading] at h
  obtain ⟨a, ha, rfl⟩ := h
  simpa [e] using ha

end NilHecke
