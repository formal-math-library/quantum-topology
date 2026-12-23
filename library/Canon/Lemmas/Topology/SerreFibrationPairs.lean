import Canon.Lemmas.ComplementaryLemmas.CWExtension
import Canon.Lemmas.CWComplex.Circle
import Canon.Lemmas.CWComplex.Prod
import Canon.Lemmas.Topology.CubeGauge
import Canon.Topology.Category.DeltaGenerated.Quillen.Fibre
import Canon.Topology.Homotopy.SerreFibration
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Serre fibrations and CW pairs

A Serre fibration lifts homotopies of discs.  Equivalently, a homotopy of a CW complex `X` lifts,
with given lifts at the start and over a subcomplex `A`: a Serre fibration has the right lifting
property with respect to `A × I ∪ X × {0} → X × I`.

## Main results

* `ContinuousMap.isSerreFibration_iff_disc`: the discs.
* `ContinuousMap.IsSerreFibration.exists_lift_cwPair`, `ContinuousMap.isSerreFibration_iff_cwPair`:
  the CW pairs.
-/

open Metric Set Topology unitInterval

namespace ContinuousMap

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-- **A Serre fibration is a map that lifts homotopies of discs** with a given lift of the start. -/
theorem isSerreFibration_iff_disc : p.IsSerreFibration ↔
    ∀ (n : ℕ) (g : C(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, E))
      (H : C(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × I, B)), (∀ x, H (x, 0) = p (g x)) →
        ∃ G : C(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × I, E),
          (∀ x, G (x, 0) = g x) ∧ p.comp G = H := by
  have e (n : ℕ) : (I^(Fin n)) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (Cube.exists_homeomorph_closedBall (EuclideanSpace.equiv (Fin n) ℝ).symm).choose
  constructor
  · intro hp n g H hH
    obtain ⟨G, h0, hG⟩ := hp n (g.comp (e n)) (H.comp ⟨fun z => (e n z.1, z.2), by fun_prop⟩)
      fun c => hH _
    refine ⟨G.comp ⟨fun z => ((e n).symm z.1, z.2), by fun_prop⟩, fun x => ?_,
      ContinuousMap.ext fun z => ?_⟩
    · exact (h0 _).trans (congrArg g ((e n).apply_symm_apply x))
    · refine (DFunLike.congr_fun hG ((e n).symm z.1, z.2)).trans ?_
      exact congrArg H (Prod.ext ((e n).apply_symm_apply z.1) rfl)
  · intro hp n g H hH
    obtain ⟨G, h0, hG⟩ := hp n (g.comp (e n).symm)
      (H.comp ⟨fun z => ((e n).symm z.1, z.2), by fun_prop⟩) fun c => hH _
    refine ⟨G.comp ⟨fun z => (e n z.1, z.2), by fun_prop⟩, fun x => ?_,
      ContinuousMap.ext fun z => ?_⟩
    · exact (h0 _).trans (congrArg g ((e n).symm_apply_apply x))
    · refine (DFunLike.congr_fun hG (e n z.1, z.2)).trans ?_
      exact congrArg H (Prod.ext ((e n).symm_apply_apply z.1) rfl)

/-- A Serre fibration lifts homotopies of a ball with given lifts of the start and over the
sphere. -/
theorem IsSerreFibration.exists_lift_ball (hp : p.IsSerreFibration) {n : ℕ}
    {g : (Fin n → ℝ) → E} (hg : ContinuousOn g (closedBall 0 1)) {H : (Fin n → ℝ) → C(I, B)}
    (hH : ContinuousOn H (closedBall 0 1)) {k : (Fin n → ℝ) → C(I, E)}
    (hk : ContinuousOn k (sphere 0 1)) (h0 : ∀ v ∈ closedBall (0 : Fin n → ℝ) 1, H v 0 = p (g v))
    (hkg : ∀ v ∈ sphere (0 : Fin n → ℝ) 1, k v 0 = g v)
    (hkH : ∀ v ∈ sphere (0 : Fin n → ℝ) 1, ∀ t, p (k v t) = H v t) :
    ∃ K : (Fin n → ℝ) → C(I, E), ContinuousOn K (closedBall 0 1) ∧ EqOn K k (sphere 0 1) ∧
      ∀ v ∈ closedBall (0 : Fin n → ℝ) 1, K v 0 = g v ∧ ∀ t, p (K v t) = H v t := by
  classical
  obtain ⟨e, he⟩ := Cube.exists_homeomorph_closedBall (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ))
  have hs : ∀ b : Cube.boundary (Fin n), (e b : Fin n → ℝ) ∈ sphere (0 : Fin n → ℝ) 1 :=
    fun b => mem_sphere_zero_iff_norm.2 ((he b).1 b.2)
  have hHc : Continuous fun z : (I^(Fin n)) × I => H (e z.1) z.2 :=
    continuous_uncurry_of_continuous ⟨fun v => H (e v),
      hH.comp_continuous (by fun_prop) fun v => (e v).2⟩
  have hkc : Continuous fun z : Cube.boundary (Fin n) × I => k (e z.1) z.2 :=
    continuous_uncurry_of_continuous ⟨fun b : Cube.boundary (Fin n) => k (e b),
      hk.comp_continuous (by fun_prop) hs⟩
  obtain ⟨G, hG0, hGk, hGH⟩ := DeltaGeneratedQuillen.exists_lift_rel hp n
    ⟨fun v => g (e v), hg.comp_continuous (by fun_prop) fun v => (e v).2⟩ ⟨_, hkc⟩ ⟨_, hHc⟩
    (fun b => hkg _ (hs b)) (fun c => h0 _ (e c).2) fun b t => (hkH _ (hs b) t).symm
  let K (v : Fin n → ℝ) : C(I, E) := if hv : v ∈ closedBall 0 1 then G.curry (e.symm ⟨v, hv⟩)
    else k v
  have hK {v : Fin n → ℝ} (hv : v ∈ closedBall (0 : Fin n → ℝ) 1) :
      K v = G.curry (e.symm ⟨v, hv⟩) := dif_pos hv
  refine ⟨K, ?_, fun v hv => ?_, fun v hv => ⟨?_, fun t => ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (G.curry.continuous.comp e.symm.continuous).congr fun v => (hK v.2).symm
  · have hb : e.symm ⟨v, sphere_subset_closedBall hv⟩ ∈ Cube.boundary (Fin n) :=
      (he _).2 (by rw [e.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 hv)
    refine (hK (sphere_subset_closedBall hv)).trans (ContinuousMap.ext fun t => ?_)
    refine (hGk ⟨_, hb⟩ t).trans ?_
    change k (e (e.symm _)) t = k v t
    rw [e.apply_symm_apply]
  · rw [hK hv]
    refine (hG0 _).trans ?_
    change g (e (e.symm _)) = g v
    rw [e.apply_symm_apply]
  · rw [hK hv]
    refine (DFunLike.congr_fun hGH _).trans ?_
    change H (e (e.symm _)) t = H v t
    rw [e.apply_symm_apply]

/-- **A Serre fibration lifts homotopies of CW complexes**: it has the right lifting property with
respect to `A × I ∪ X × {0} → X × I` for every CW complex `X` and every subcomplex `A`. -/
theorem IsSerreFibration.exists_lift_cwPair (hp : p.IsSerreFibration) {X : Type*}
    [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    (A : RelCWComplex.Subcomplex (univ : Set X)) (u : C({z : X × I // z.1 ∈ A ∨ z.2 = 0}, E))
    (H : C(X × I, B)) (h : ∀ z, p (u z) = H z) :
    ∃ G : C(X × I, E), (∀ z : {z : X × I // z.1 ∈ A ∨ z.2 = 0}, G z = u z) ∧ p.comp G = H := by
  classical
  let g : C(X, E) := u.comp ⟨fun x => ⟨(x, 0), Or.inr rfl⟩, by fun_prop⟩
  let k : C(A, C(I, E)) :=
    (u.comp ⟨fun z : A × I => ⟨(z.1, z.2), Or.inl z.1.2⟩, by fun_prop⟩).curry
  let k' (x : X) : C(I, E) := if hx : x ∈ (A : Set X) then k ⟨x, hx⟩ else const I (g x)
  have hk' (x : A) : k' x = k x := dif_pos x.2
  obtain ⟨G, hGA, hG⟩ := ComplementaryLemmas.exists_extension_of_cells
    (fun x (γ : C(I, E)) => γ 0 = g x ∧ ∀ t, p (γ t) = H (x, t)) A k'
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      exact k.continuous.congr fun x => (hk' x).symm)
    (fun x hx => by
      rw [show k' x = k ⟨x, hx⟩ from hk' ⟨x, hx⟩]
      exact ⟨rfl, fun t => h _⟩)
    fun n i _ w hw hR => by
      have hc := RelCWComplex.continuousOn (C := (univ : Set X)) n i
      exact hp.exists_lift_ball (g.continuous.comp_continuousOn hc)
        (H := fun v => H.curry (RelCWComplex.map n i v)) (H.curry.continuous.comp_continuousOn hc)
        hw (fun v _ => (h ⟨(_, 0), Or.inr rfl⟩).symm) (fun v hv => (hR v hv).1)
        fun v hv => (hR v hv).2
  refine ⟨⟨fun z => G z.1 z.2, continuous_uncurry_of_continuous G⟩, fun z => ?_,
    ContinuousMap.ext fun z => (hG z.1).2 z.2⟩
  rcases z.2 with hz | hz
  · exact congrArg (fun γ : C(I, E) => γ z.1.2) ((hGA hz).trans (hk' ⟨z.1.1, hz⟩))
  · refine (congrArg (G z.1.1) hz).trans ((hG z.1.1).1.trans (congrArg u (Subtype.ext ?_)))
    exact Prod.ext rfl hz.symm

/-- Every cube is a retract of a finite CW complex, a torus. -/
theorem exists_cwComplex_retract (n : ℕ) : ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
    (_ : CWComplex (univ : Set X)) (_ : CWComplex.Finite (univ : Set X)) (i : C(I^(Fin n), X))
    (r : C(X, I^(Fin n))), ∀ v, r (i v) = v := by
  let _ := UnitAddCircle.cwComplex
  have hf : CWComplex.Finite (univ : Set UnitAddCircle) := UnitAddCircle.finite_cwComplex
  induction n with
  | zero => exact ⟨UnitAddCircle, inferInstance, inferInstance, inferInstance, hf, const _ 0,
      const _ default, fun v => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨X, _, _, _, _, i, r, h⟩ := ih
    refine ⟨UnitAddCircle × X, inferInstance, inferInstance, CWComplex.prod UnitAddCircle X,
      CWComplex.finite_prod, ⟨fun v => (((v 0 : ℝ) / 2 : ℝ), i fun j => v j.succ), by fun_prop⟩,
      ⟨fun z => Fin.cons (projIcc 0 1 zero_le_one (2 * ‖z.1‖)) (r z.2), ?_⟩, fun v => ?_⟩
    · exact (continuous_projIcc.comp (by fun_prop)).finCons (by fun_prop)
    · have h0 : ‖(((v 0 : ℝ) / 2 : ℝ) : UnitAddCircle)‖ = (v 0 : ℝ) / 2 := by
        rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2, abs_of_nonneg]
        · linarith [(v 0).2.1]
        · rw [abs_of_nonneg (by linarith [(v 0).2.1]), abs_one]
          linarith [(v 0).2.2]
      refine funext fun j => Fin.cases ?_ (fun j => ?_) j
      · change projIcc 0 1 zero_le_one (2 * ‖(((v 0 : ℝ) / 2 : ℝ) : UnitAddCircle)‖) = v 0
        rw [h0, mul_div_cancel₀ _ two_ne_zero]
        exact projIcc_val zero_le_one _
      · exact congrFun (h _) j

/-- **Serre fibrations are the maps with the right lifting property with respect to CW pairs**: to
`A × I ∪ X × {0} → X × I` for every CW complex `X` and every subcomplex `A`. -/
theorem isSerreFibration_iff_cwPair : p.IsSerreFibration ↔
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
      (A : RelCWComplex.Subcomplex (univ : Set X)) (u : C({z : X × I // z.1 ∈ A ∨ z.2 = 0}, E))
      (H : C(X × I, B)), (∀ z, p (u z) = H z) → ∃ G : C(X × I, E),
        (∀ z : {z : X × I // z.1 ∈ A ∨ z.2 = 0}, G z = u z) ∧ p.comp G = H := by
  refine ⟨fun hp X _ _ _ => hp.exists_lift_cwPair, fun h n g H hH => ?_⟩
  obtain ⟨X, _, _, _, _, i, r, hr⟩ := exists_cwComplex_retract n
  obtain ⟨G, h0, hG⟩ := h X ⟨∅, fun _ => ∅, isClosed_empty, by simp⟩
    (g.comp (r.comp ⟨fun z => z.1.1, by fun_prop⟩)) (H.comp ⟨fun z => (r z.1, z.2), by fun_prop⟩)
    fun z => by
      rcases z.2 with hz | hz
      · exact hz.elim
      · refine (hH _).symm.trans (congrArg H (Prod.ext rfl hz.symm))
  refine ⟨G.comp ⟨fun z => (i z.1, z.2), by fun_prop⟩, fun c => ?_, ContinuousMap.ext fun z => ?_⟩
  · exact (h0 ⟨(i c, 0), Or.inr rfl⟩).trans (congrArg g (hr c))
  · exact (DFunLike.congr_fun hG (i z.1, z.2)).trans (congrArg H (Prod.ext (hr z.1) rfl))

end ContinuousMap
