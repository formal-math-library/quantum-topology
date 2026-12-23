import Canon.Other.Proofs.Lemmas.Knot.PlaneDiagram
import Canon.Other.Proofs.Lemmas.Knot.Move
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Plane isotopy and the links presented

An ambient isotopy of the plane preserves orientation, hence keeps crossing numbers and signs of
diagrams, and it lifts to space, so that isotopic diagrams present the same links.
-/

noncomputable section

open Set

namespace Canon

/-- The cross product of the images of two vectors under a linear map is a multiple of theirs. -/
lemma planeCross_map (f : ℝ × ℝ →L[ℝ] ℝ × ℝ) (u v : ℝ × ℝ) :
    Link.planeCross (f u) (f v) = Link.planeCross (f (1, 0)) (f (0, 1)) * Link.planeCross u v := by
  have h : ∀ w : ℝ × ℝ, f w = w.1 • f (1, 0) + w.2 • f (0, 1) := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  rw [h u, h v]
  simp only [Link.planeCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

namespace PlaneIsotopy

variable (ψ : PlaneIsotopy)

lemma smooth_at (t : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ.toFun t) :=
  ψ.smooth.comp (contDiff_const.prodMk contDiff_id)

lemma smooth_inv_at (t : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ.invFun t) :=
  ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)

lemma injective_at (t : ℝ) : Function.Injective (ψ.toFun t) :=
  Function.LeftInverse.injective (ψ.left_inv t)

/-- The Jacobian determinant of a stage of an isotopy. -/
def jacobian (t : ℝ) (x : ℝ × ℝ) : ℝ :=
  Link.planeCross (fderiv ℝ (ψ.toFun t) x (1, 0)) (fderiv ℝ (ψ.toFun t) x (0, 1))

lemma jacobian_ne_zero (t : ℝ) (x : ℝ × ℝ) : ψ.jacobian t x ≠ 0 := by
  intro h0
  have hd := ((ψ.smooth_inv_at t).differentiable (by simp)
    (ψ.toFun t x)).hasFDerivAt.comp x ((ψ.smooth_at t).differentiable (by simp) x).hasFDerivAt
  rw [show ψ.invFun t ∘ ψ.toFun t = id from funext (ψ.left_inv t)] at hd
  have heq := hd.unique (hasFDerivAt_id x)
  have key := planeCross_map (fderiv ℝ (ψ.invFun t) (ψ.toFun t x))
    (fderiv ℝ (ψ.toFun t) x (1, 0)) (fderiv ℝ (ψ.toFun t) x (0, 1))
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, heq,
    show Link.planeCross (fderiv ℝ (ψ.toFun t) x (1, 0)) (fderiv ℝ (ψ.toFun t) x (0, 1)) = 0
      from h0] at key
  simp [Link.planeCross] at key

/-- The stages of an isotopy preserve the orientation of the plane. -/
theorem jacobian_pos (t : ℝ) (x : ℝ × ℝ) : 0 < ψ.jacobian t x := by
  have hd : ContDiff ℝ 1 fun s => fderiv ℝ (ψ.toFun s) x :=
    ContDiff.fderiv (f := ψ.toFun) (g := fun _ : ℝ => x)
      ψ.smooth contDiff_const (WithTop.coe_le_coe.2 le_top)
  have hc : ∀ v : ℝ × ℝ, Continuous fun s => fderiv ℝ (ψ.toFun s) x v := fun v =>
    hd.continuous.clm_apply continuous_const
  have hcont : Continuous fun s => ψ.jacobian s x :=
    ((hc (1, 0)).fst.mul (hc (0, 1)).snd).sub ((hc (1, 0)).snd.mul (hc (0, 1)).fst)
  have h0 : ψ.jacobian 0 x = 1 := by
    rw [jacobian, show ψ.toFun 0 = id from funext ψ.map_zero]
    simp [Link.planeCross]
  by_contra hn
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := t) hcont.continuousOn
    (show (0 : ℝ) ∈ uIcc (ψ.jacobian 0 x) (ψ.jacobian t x) by
      rw [mem_uIcc, h0]
      exact Or.inr ⟨not_lt.1 hn, zero_le_one⟩)
  exact ψ.jacobian_ne_zero s x hs

/-- The isotopy of space that moves horizontal planes by a plane isotopy. -/
def lift : AmbientIsotopy where
  toFun t v := !₂[(ψ.toFun t (v 0, v 1)).1, (ψ.toFun t (v 0, v 1)).2, v 2]
  invFun t v := !₂[(ψ.invFun t (v 0, v 1)).1, (ψ.invFun t (v 0, v 1)).2, v 2]
  smooth := by
    have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
        ψ.toFun q.1 (q.2 0, q.2 1) := ψ.smooth.comp (contDiff_fst.prodMk
      ((by fun_prop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 0).prodMk (by fun_prop)))
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    · simpa [Function.uncurry_def] using h.fst
    · simpa [Function.uncurry_def] using h.snd
    · simpa [Function.uncurry_def] using (by fun_prop :
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 2)
  smooth_inv := by
    have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
        ψ.invFun q.1 (q.2 0, q.2 1) := ψ.smooth_inv.comp (contDiff_fst.prodMk
      ((by fun_prop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 0).prodMk (by fun_prop)))
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    · simpa [Function.uncurry_def] using h.fst
    · simpa [Function.uncurry_def] using h.snd
    · simpa [Function.uncurry_def] using (by fun_prop :
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 2)
  left_inv t v := by
    ext j; fin_cases j <;> simp [ψ.left_inv]
  right_inv t v := by
    ext j; fin_cases j <;> simp [ψ.right_inv]
  map_zero v := by
    ext j; fin_cases j <;> simp [ψ.map_zero]

end PlaneIsotopy

lemma CircleReparam.sameParam_iff {n m : ℕ} (e : Fin n ≃ Fin m) (h : Fin n → CircleReparam)
    (p q : Fin n × ℝ) :
    SameParam (e p.1, (h p.1).toFun p.2) (e q.1, (h q.1).toFun q.2) ↔ SameParam p q := by
  constructor
  · rintro ⟨h₁, k, hk⟩
    have hpq : p.1 = q.1 := e.injective h₁
    simp only [← hpq, ← CircleReparam.map_add_int] at hk
    exact ⟨hpq, k, (h p.1).strictMono.injective hk⟩
  · rintro ⟨h₁, k, hk⟩
    exact ⟨congrArg e h₁, k, by simp only [← h₁, hk, CircleReparam.map_add_int]⟩

namespace PlaneDiagram

variable {D D' : PlaneDiagram}

/-- The velocity of a component after an isotopy and a reparametrisation. -/
lemma fderiv_deriv_curve {e : Fin D.numComponents ≃ Fin D'.numComponents} {ψ : PlaneIsotopy}
    {h : Fin D.numComponents → CircleReparam}
    (H : ∀ i t, ψ.toFun 1 (D.curve i t) = D'.curve (e i) ((h i).toFun t))
    (i : Fin D.numComponents) (t : ℝ) :
    fderiv ℝ (ψ.toFun 1) (D.curve i t) (deriv (D.curve i) t) =
      deriv (h i).toFun t • deriv (D'.curve (e i)) ((h i).toFun t) := by
  have h1 := ((ψ.smooth_at 1).differentiable (by simp) (D.curve i t)).hasFDerivAt.comp_hasDerivAt t
    (D.differentiable_curve i t).hasDerivAt
  have h2 := (D'.differentiable_curve (e i) ((h i).toFun t)).hasDerivAt.scomp t
    ((h i).differentiable t).hasDerivAt
  rw [show ψ.toFun 1 ∘ D.curve i = D'.curve (e i) ∘ (h i).toFun from funext (H i)] at h1
  exact h1.unique h2

/-- An isotopy of diagrams keeps the sign of every crossing. -/
theorem isPositiveCrossing_iff_of_isotopy {e : Fin D.numComponents ≃ Fin D'.numComponents}
    {ψ : PlaneIsotopy} {h : Fin D.numComponents → CircleReparam}
    (H : ∀ i t, ψ.toFun 1 (D.curve i t) = D'.curve (e i) ((h i).toFun t))
    {p q : Fin D.numComponents × ℝ} (hpq : D.curve p.1 p.2 = D.curve q.1 q.2) :
    D'.IsPositiveCrossing (e p.1, (h p.1).toFun p.2) (e q.1, (h q.1).toFun q.2) ↔
      D.IsPositiveCrossing p q := by
  have e1 := fderiv_deriv_curve H p.1 p.2
  have e2 := fderiv_deriv_curve H q.1 q.2
  rw [← hpq] at e2
  have key := planeCross_map (fderiv ℝ (ψ.toFun 1) (D.curve p.1 p.2))
    (deriv (D.curve p.1) p.2) (deriv (D.curve q.1) q.2)
  rw [e1, e2] at key
  have hpos : 0 < Link.planeCross (fderiv ℝ (ψ.toFun 1) (D.curve p.1 p.2) (1, 0))
      (fderiv ℝ (ψ.toFun 1) (D.curve p.1 p.2) (0, 1)) := ψ.jacobian_pos 1 _
  have hl : ∀ (a b : ℝ) (u v : ℝ × ℝ),
      Link.planeCross (a • u) (b • v) = a * b * Link.planeCross u v := fun a b u v => by
    simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hl] at key
  simp only [IsPositiveCrossing]
  rw [← mul_pos_iff_of_pos_left (mul_pos ((h p.1).deriv_pos p.2) ((h q.1).deriv_pos q.2)), key,
    mul_pos_iff_of_pos_left hpos]

/-- An isotopy carries crossings to crossings. -/
lemma image_crossings_subset {e : Fin D.numComponents ≃ Fin D'.numComponents} {ψ : PlaneIsotopy}
    {h : Fin D.numComponents → CircleReparam}
    (H : ∀ i t, ψ.toFun 1 (D.curve i t) = D'.curve (e i) ((h i).toFun t)) :
    ψ.toFun 1 '' D.crossings ⊆ D'.crossings := by
  rintro _ ⟨x, ⟨p, q, rfl, hq, hne⟩, rfl⟩
  exact ⟨(e p.1, (h p.1).toFun p.2), (e q.1, (h q.1).toFun q.2), (H _ _).symm,
    by rw [← H, hq], by rwa [CircleReparam.sameParam_iff]⟩

lemma IsIsotopic.numCrossings_le (hD : D.IsIsotopic D') : D.numCrossings ≤ D'.numCrossings := by
  obtain ⟨e, ψ, h, H⟩ := hD
  rw [numCrossings, ← Set.ncard_image_of_injective _ (ψ.injective_at 1)]
  exact Set.ncard_le_ncard (image_crossings_subset fun i t => (H i t).1) D'.finite_crossings

/-- Isotopic diagrams have equally many crossings. -/
theorem IsIsotopic.numCrossings_eq (hD : D.IsIsotopic D') : D.numCrossings = D'.numCrossings :=
  hD.numCrossings_le.antisymm hD.symm.numCrossings_le

/-- Isotopic diagrams have equally many components. -/
theorem IsIsotopic.numComponents_eq (hD : D.IsIsotopic D') :
    D.numComponents = D'.numComponents := by
  obtain ⟨e, -⟩ := hD
  simpa using Fintype.card_congr e

lemma IsIsotopic.isConnected (hD : D.IsIsotopic D') (hc : D.IsConnected) : D'.IsConnected := by
  obtain ⟨e, ψ, h, H⟩ := hD
  have him : ψ.toFun 1 '' D.image = D'.image := by
    ext y
    simp only [image, mem_image, mem_iUnion, mem_range]
    constructor
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨e i, _, ((H i t).1).symm⟩
    · rintro ⟨j, s, rfl⟩
      refine ⟨_, ⟨e.symm j, (h (e.symm j)).symm.toFun s, rfl⟩, ?_⟩
      rw [(H _ _).1, Equiv.apply_symm_apply]
      exact congrArg _ ((h (e.symm j)).toFun_symm s)
  rw [IsConnected, ← him]
  exact hc.image _ (ψ.smooth_at 1).continuous.continuousOn

/-- Isotopic diagrams present the same links. -/
theorem Presents.of_isIsotopic {L : Link} (hD : D.IsIsotopic D') (hL : D.Presents L) :
    D'.Presents L := by
  obtain ⟨L', hLL', e₀, h₀, hs, ho⟩ := hL
  obtain ⟨e, ψ, h, H⟩ := hD
  refine ⟨L'.move ψ.lift, hLL'.trans (L'.isIsotopic_move _), e.symm.trans e₀,
    fun j => (h (e.symm j)).symm.trans (h₀ (e.symm j)), fun j t => ?_, fun p q hpq hne => ?_⟩
  · have hsh : (L'.move ψ.lift).shadow (e₀ (e.symm j)) =
        fun u => ψ.toFun 1 (L'.shadow (e₀ (e.symm j)) u) := by
      funext u; simp [Link.shadow, Link.move, PlaneIsotopy.lift]
    have hH := (H (e.symm j) ((h (e.symm j)).symm.toFun t)).1
    rw [Equiv.apply_symm_apply,
      show (h (e.symm j)).toFun ((h (e.symm j)).symm.toFun t) = t from
        (h (e.symm j)).toFun_symm t] at hH
    show (L'.move ψ.lift).shadow (e₀ (e.symm j))
      ((h₀ (e.symm j)).toFun ((h (e.symm j)).symm.toFun t)) = _
    rw [hsh]
    exact (congrArg _ (hs _ _)).trans hH
  · have hback : ∀ r : Fin D'.numComponents × ℝ,
        ψ.toFun 1 (D.curve (e.symm r.1) ((h (e.symm r.1)).symm.toFun r.2)) = D'.curve r.1 r.2 ∧
        (D.IsOver (e.symm r.1) ((h (e.symm r.1)).symm.toFun r.2) ↔ D'.IsOver r.1 r.2) := by
      intro r
      have hH := H (e.symm r.1) ((h (e.symm r.1)).symm.toFun r.2)
      rwa [Equiv.apply_symm_apply,
        show (h (e.symm r.1)).toFun ((h (e.symm r.1)).symm.toFun r.2) = r.2 from
          (h (e.symm r.1)).toFun_symm r.2] at hH
    have hpq' : D.curve (e.symm p.1) ((h (e.symm p.1)).symm.toFun p.2) =
        D.curve (e.symm q.1) ((h (e.symm q.1)).symm.toFun q.2) :=
      ψ.injective_at 1 (by rw [(hback p).1, (hback q).1, hpq])
    have := ho (e.symm p.1, (h (e.symm p.1)).symm.toFun p.2)
      (e.symm q.1, (h (e.symm q.1)).symm.toFun q.2) hpq'
      (fun hs' => hne ((CircleReparam.sameParam_iff e.symm (fun j => (h (e.symm j)).symm) p q).1
        hs'))
    rw [(hback p).2] at this
    exact this

end PlaneDiagram

end Canon
