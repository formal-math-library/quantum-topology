import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CommutingTriple
import Canon.Other.Proofs.Lemmas.Topology.CircleDegree
import Canon.Other.Proofs.Manifold.FirstHomology
import Mathlib.Topology.Homotopy.Product

/-!
# A product of a planar piece with the circle

A space into which a product with the circle maps so that two collapses tell apart two of its
tori is not hyperbolic: it has three independent elements, one of which commutes with the others.

## Main results

* `Canon.not_isHyperbolicThreeManifold_of_product`
-/

noncomputable section

open FundamentalGroup

namespace Canon

/-- A constant map kills the fundamental group. -/
theorem fundamentalGroup_map_const {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (y : Y)
    {x : X} (g : FundamentalGroup X x) :
    FundamentalGroup.map (ContinuousMap.const X y) x g = 1 := by
  induction g using Quotient.inductionOn with | _ q
  rfl

/-- An element killed by a map is killed by every homotopic map. -/
theorem fundamentalGroup_map_eq_one_of_homotopic {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (h : f.Homotopic g) {x : X} {a : FundamentalGroup X x}
    (ha : FundamentalGroup.map g x a = 1) : FundamentalGroup.map f x a = 1 := by
  obtain ⟨F⟩ := h
  induction a using Path.Homotopic.Quotient.ind with | mk γ =>
  have h := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F γ)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_map] at h
  replace h := h.trans (congrArg (Path.Homotopic.Quotient.trans _) ha)
  rw [FundamentalGroup.one_def, Path.Homotopic.Quotient.trans_refl] at h
  show (Path.Homotopic.Quotient.mk γ).map f = .refl (f x)
  rw [← Path.Homotopic.Quotient.trans_refl ((Path.Homotopic.Quotient.mk γ).map f),
    ← Path.Homotopic.Quotient.trans_symm (.mk (F.evalAt x)),
    ← Path.Homotopic.Quotient.trans_assoc, h]

/-- In a product an element killed by one projection commutes with one killed by the other. -/
theorem commute_of_map_fst_snd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X × Y}
    {a b : FundamentalGroup (X × Y) p}
      (ha : FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ p a = 1)
    (hb : FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ p b = 1) : Commute a b := by
  have hext : ∀ g h : FundamentalGroup (X × Y) p,
      FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ p g =
        FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ p h →
      FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ p g =
        FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ p h → g = h := fun g h h1 h2 =>
    (Path.Homotopic.prod_projLeft_projRight (a₁ := p.1) (b₁ := p.2) g).symm.trans
      ((congrArg₂ Path.Homotopic.prod h1 h2).trans
        (Path.Homotopic.prod_projLeft_projRight (a₁ := p.1) (b₁ := p.2) h))
  exact hext _ _ (by rw [map_mul, map_mul, ha, one_mul, mul_one])
    (by rw [map_mul, map_mul, hb, one_mul, mul_one])

/-- The class of the circle in its first factor. -/
def firstTurn : FundamentalGroup (Circle × Circle) (1, 1) :=
  curveClass (⟨fun z => (z, 1), by fun_prop⟩ : C(Circle, Circle × Circle))

/-- The class of the circle in its second factor. -/
def secondTurn : FundamentalGroup (Circle × Circle) (1, 1) :=
  curveClass (⟨fun w => (1, w), by fun_prop⟩ : C(Circle, Circle × Circle))

theorem curveClass_id_zpow_eq_one {n : ℤ}
    (h : curveClass (ContinuousMap.id Circle) ^ n = 1) : n = 0 := by
  have key : ∀ g : FundamentalGroup Circle 1, Circle.degreeEquiv g = Multiplicative.ofAdd 1 →
      g ^ n = 1 → n = 0 := fun g hd hg => by
    have : Circle.degreeEquiv g ^ n = 1 :=
      (map_zpow Circle.degreeEquiv g n).symm.trans
        ((congrArg Circle.degreeEquiv hg).trans (map_one _))
    rw [hd] at this
    simpa using congrArg Multiplicative.toAdd this
  refine key (curveClass (ContinuousMap.id Circle)) ?_ h
  show Circle.degreeEquiv (FundamentalGroup.map (ContinuousMap.id Circle) 1 _) = _
  rw [fundamentalGroup_map_id]
  exact Circle.degreeEquiv_of_lift ⟨fun t => 2 * Real.pi * (t : ℝ), by fun_prop⟩ (fun _ => rfl)
    (by simp)

theorem map_fst_secondTurn :
    FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ ((1, 1) : Circle × Circle) secondTurn = 1 := by
  exact (fundamentalGroup_map_comp (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle))
    ⟨fun w => (1, w), by fun_prop⟩ _).symm.trans (fundamentalGroup_map_const (1 : Circle) _)

theorem map_snd_firstTurn :
    FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ ((1, 1) : Circle × Circle) firstTurn = 1 := by
  exact (fundamentalGroup_map_comp (⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle))
    ⟨fun z => (z, 1), by fun_prop⟩ _).symm.trans (fundamentalGroup_map_const (1 : Circle) _)

/-- The two turns are independent. -/
theorem eq_zero_of_turns {m n : ℤ} (h : firstTurn ^ m * secondTurn ^ n = 1) : m = 0 ∧ n = 0 := by
  have h1 := congrArg (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ ((1, 1) : Circle × Circle)) h
  have h2 := congrArg (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ ((1, 1) : Circle × Circle)) h
  rw [map_mul, map_zpow, map_zpow, map_one, map_fst_secondTurn, one_zpow, mul_one] at h1
  rw [map_mul, map_zpow, map_zpow, map_one, map_snd_firstTurn, one_zpow, one_mul] at h2
  refine ⟨curveClass_id_zpow_eq_one ?_, curveClass_id_zpow_eq_one ?_⟩
  · refine Eq.trans (congrArg (· ^ m) ?_) h1
    exact fundamentalGroup_map_comp (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle))
      ⟨fun z => (z, 1), by fun_prop⟩ _
  · refine Eq.trans (congrArg (· ^ n) ?_) h2
    exact fundamentalGroup_map_comp (⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle))
      ⟨fun w => (1, w), by fun_prop⟩ _

variable {B Q Y₁ Y₂ : Type*} [TopologicalSpace B] [TopologicalSpace Q] [TopologicalSpace Y₁]
  [TopologicalSpace Y₂]

/-- The torus over a curve of the base. -/
def torusOver (c : C(Circle, B)) : C(Circle × Circle, B × Circle) :=
  ⟨fun p => (c p.1, p.2), by fun_prop⟩

/-- A space is not hyperbolic if a product of a path connected space with the circle maps to it so
that the tori over two curves are π₁-injective in two collapses and the second curve dies in the
first. -/
theorem not_isHyperbolicThreeManifold_of_product [PathConnectedSpace B] (g : C(B × Circle, Q))
    (r₁ : C(Q, Y₁)) (r₂ : C(Q, Y₂)) (c₁ c₂ : C(Circle, B))
    (h₁ : Function.Injective
      (FundamentalGroup.map (r₁.comp (g.comp (torusOver c₁))) (1, 1)))
    (h₂ : Function.Injective
      (FundamentalGroup.map (r₂.comp (g.comp (torusOver c₂))) (1, 1)))
    (hk : FundamentalGroup.map (r₁.comp (g.comp (torusOver c₂))) (1, 1) firstTurn = 1) :
    ¬IsHyperbolicThreeManifold Q := by
  let δ : Path (torusOver c₂ (1, 1)) (torusOver c₁ (1, 1)) :=
    (PathConnectedSpace.somePath (c₂ 1) (c₁ 1)).prod (Path.refl (1 : Circle))
  let a := FundamentalGroup.map (torusOver c₁) (1, 1) secondTurn
  let c := FundamentalGroup.map (torusOver c₁) (1, 1) firstTurn
  let b := fundamentalGroupMulEquivOfPath δ
    (FundamentalGroup.map (torusOver c₂) (1, 1) firstTurn)
  have ha : FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ _ a = 1 := by
    refine (fundamentalGroup_map_comp _ _ _).symm.trans ?_
    show FundamentalGroup.map (c₁.comp (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)))
      (1, 1) secondTurn = 1
    rw [fundamentalGroup_map_comp, map_fst_secondTurn, map_one]
  have hb : FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ _ b = 1 := by
    rw [map_equivOfPath]
    refine (congrArg _ ?_).trans (map_one _)
    refine (fundamentalGroup_map_comp _ _ _).symm.trans ?_
    exact map_snd_firstTurn
  have hac : Commute a c := (commute_of_map_fst_snd map_fst_secondTurn map_snd_firstTurn).map _
  refine not_isHyperbolicThreeManifold_of_loops
    ((FundamentalGroup.map r₁ (g (torusOver c₁ (1, 1)))).prod
      (FundamentalGroup.map r₂ (g (torusOver c₁ (1, 1)))))
    ((commute_of_map_fst_snd ha hb).map (FundamentalGroup.map g _))
    (hac.map (FundamentalGroup.map g _)) fun i j k h => ?_
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
  simp only [MonoidHom.prod_apply, Prod.fst_mul, Prod.snd_mul, Prod.pow_fst, Prod.pow_snd,
    Prod.fst_one, Prod.snd_one] at e1 e2
  have hb₁ : FundamentalGroup.map r₁ _ (FundamentalGroup.map g _ b) = 1 := by
    rw [← fundamentalGroup_map_comp, map_equivOfPath]
    refine (congrArg _ ?_).trans (map_one _)
    exact (fundamentalGroup_map_comp _ _ _).symm.trans hk
  rw [hb₁, one_zpow, mul_one] at e1
  obtain ⟨hk0, hi0⟩ : k = 0 ∧ i = 0 := by
    refine eq_zero_of_turns (h₁ ?_)
    rw [map_one, map_mul, map_zpow, map_zpow]
    refine Eq.trans ?_ e1
    refine Eq.trans ?_ (((hac.map (FundamentalGroup.map g _)).map
      (FundamentalGroup.map r₁ _)).zpow_zpow i k).eq.symm
    simp only [a, c, fundamentalGroup_map_comp]
    rfl
  refine ⟨hi0, ?_, hk0⟩
  rw [hi0, hk0, zpow_zero, zpow_zero, one_mul, mul_one] at e2
  have : fundamentalGroupMulEquivOfPath (δ.map (r₂.comp g).continuous)
      (FundamentalGroup.map (r₂.comp (g.comp (torusOver c₂))) (1, 1) (firstTurn ^ j)) = 1 := by
    rw [map_zpow, map_zpow]
    refine Eq.trans (congrArg (· ^ j) ?_) e2
    rw [← fundamentalGroup_map_comp r₂ g b]
    exact (congrArg _ (fundamentalGroup_map_comp (r₂.comp g) (torusOver c₂) firstTurn)).trans
      (map_equivOfPath (r₂.comp g) δ _).symm
  rw [MulEquiv.map_eq_one_iff, ← map_one (FundamentalGroup.map
    (r₂.comp (g.comp (torusOver c₂))) (1, 1))] at this
  exact (eq_zero_of_turns (m := j) (n := 0) (by rw [zpow_zero, mul_one]; exact h₂ this)).1

end Canon

end
