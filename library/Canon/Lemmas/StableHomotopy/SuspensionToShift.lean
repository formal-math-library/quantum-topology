import Canon.Lemmas.StableHomotopy.LevelwiseEquivalence
import Canon.Lemmas.StableHomotopy.LineSweep

/-!
# The circle as a new coordinate of a Thom spectrum is a weak equivalence

A map `f : X ∧ S¹ → X[1]` that in every level is homotopic, relative to the base point, to the map
`[x, t] ↦ s (t, x)` of the structure map `s` or to that map with the circle reversed is a weak
equivalence: what it kills is killed by the suspension, and it reaches every suspended class. The
map that makes the circle a new coordinate of a Thom spectrum is such a map, by the sweep of
`Canon.Lemmas.StableHomotopy.LineSweep`.

## Main statements

* `SequentialSpectrum.weakEquivalences_of_homotopicRel_suspensionCollapse`.
* `StiefelThom.weakEquivalences_suspensionToShift`.
-/

open CategoryTheory Matrix
open scoped unitInterval Topology

noncomputable section

namespace GenLoop

variable {N A B : Type} [TopologicalSpace A] [TopologicalSpace B] {a₀ : A} {b₀ : B}

/-- The image of a cube under a map that keeps the base point. -/
def pushLoop (f : C(A, B)) (hf : f a₀ = b₀) (γ : GenLoop N A a₀) : GenLoop N B b₀ :=
  ⟨f.comp γ.1, fun y hy => (congrArg f (γ.2 y hy)).trans hf⟩

/-- Maps homotopic relative to the base point give homotopic images of a cube. -/
theorem pushLoop_homotopicRel {f g : C(A, B)} (hf : f a₀ = b₀) (hg : g a₀ = b₀)
    (h : f.HomotopicRel g {a₀}) (γ : GenLoop N A a₀) :
    Homotopic (pushLoop f hf γ) (pushLoop g hg γ) := by
  obtain ⟨K⟩ := h
  exact ⟨{
    toFun := fun ty => K (ty.1, γ ty.2)
    continuous_toFun := K.continuous.comp (continuous_fst.prodMk
      (γ.1.continuous.comp continuous_snd))
    map_zero_left := fun y => ContinuousMap.HomotopyWith.apply_zero K _
    map_one_left := fun y => ContinuousMap.HomotopyWith.apply_one K _
    prop' := fun t y hy => K.eq_fst t (γ.2 y hy) }⟩

/-- Homotopic cubes have homotopic images. -/
theorem pushLoop_homotopic (f : C(A, B)) (hf : f a₀ = b₀) {γ γ' : GenLoop N A a₀}
    (h : Homotopic γ γ') : Homotopic (pushLoop f hf γ) (pushLoop f hf γ') :=
  ContinuousMap.HomotopicRel.comp_continuousMap h f

/-- The image of the constant cube is constant. -/
theorem pushLoop_const (f : C(A, B)) (hf : f a₀ = b₀) :
    pushLoop f hf (GenLoop.const : GenLoop N A a₀) = GenLoop.const :=
  GenLoop.ext _ _ fun _ => hf

end GenLoop

namespace SequentialSpectrum

open GenLoop

variable (X : SequentialSpectrum.{0}) {Y : SequentialSpectrum.{0}}

/-- The circle coordinate of `X_q ∧ S¹` reversed. -/
def suspensionReverse (q : ℕ) : C(X.suspension.space q, X.suspension.space q) :=
  ⟨Quot.map (fun p : X.space q × I => (p.1, σ p.2)) fun _ _ h =>
      have key (r : X.space q × I) (hr : X.IsCollapsed I {0, 1} q r) :
          X.IsCollapsed I {0, 1} q (r.1, σ r.2) :=
        hr.imp id fun h => by rcases h with h | h <;> simp_all
      ⟨key _ h.1, key _ h.2⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))⟩

theorem suspensionReverse_base (q : ℕ) :
    X.suspensionReverse q (X.suspension.base q) = X.suspension.base q :=
  X.suspensionMk_eq_base (Or.inl rfl)

theorem suspensionReverse_reverse (q : ℕ) (z : X.suspension.space q) :
    X.suspensionReverse q (X.suspensionReverse q z) = z := by
  induction z using Quot.ind with
  | _ p => exact congrArg (Quot.mk _) (Prod.ext rfl (unitInterval.symm_symm p.2))

theorem suspensionReverse_structMap (q : ℕ) (t : I) (z : X.suspension.space q) :
    X.suspension.structMap q (t, X.suspensionReverse q z) =
      X.suspensionReverse (q + 1) (X.suspension.structMap q (t, z)) := by
  induction z using Quot.ind with
  | _ p => rfl

/-- The map `(s, w) ↦ [w, 1 - s]` of the cylinder on `X_{k+1}` to `X_{k+1} ∧ S¹`. -/
def coneEnd (k : ℕ) : C(I × X.space k, X.suspension.space k) :=
  (X.suspensionMk k).comp ⟨fun p => (p.2, σ p.1),
    continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst)⟩

theorem coneEnd_collar (k : ℕ) : ∀ p ∈ collar (X.base k), X.coneEnd k p = X.suspension.base k := by
  rintro ⟨s, w⟩ (rfl | rfl | rfl)
  · exact X.suspensionMk_eq_base (Or.inr (Or.inr unitInterval.symm_zero))
  · exact X.suspensionMk_eq_base (Or.inr (Or.inl unitInterval.symm_one))
  · exact X.suspensionMk_eq_base (Or.inl rfl)

/-- A cube of `X ∧ S¹` that the collapse to `X` one level up makes null-homotopic has a
null-homotopic suspension: rotate the circle of the suspension into that of `X ∧ S¹`. -/
theorem suspendLoop_homotopic_const_of_collapse (k m : ℕ)
    (γ : GenLoop (Fin m) (X.suspension.space k) (X.suspension.base k))
    (h : Homotopic (pushLoop (X.suspensionCollapse k) (X.suspensionCollapse_base k) γ) const) :
    Homotopic (X.suspension.suspendLoop k m γ) const := by
  let R : C(I × X.suspension.space k, X.suspension.space (k + 1)) :=
    (X.coneEnd (k + 1)).comp ((ContinuousMap.id I).prodMap (X.suspensionCollapse k))
  have hR : ∀ p ∈ collar (X.suspension.base k), R p = X.suspension.base (k + 1) := fun p hp =>
    X.coneEnd_collar (k + 1) _ (hp.imp id (Or.imp id fun h =>
      (congrArg (X.suspensionCollapse k) h).trans (X.suspensionCollapse_base k)))
  refine (graphLoop_homotopicRel (X.suspension.structMap_collar k) hR ?_ γ).trans ?_
  · refine ⟨{
      toFun := fun p => X.rotStructMap k ((p.1, p.2.1), p.2.2)
      continuous_toFun := (X.rotStructMap k).continuous.comp
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))
      map_zero_left := fun p => X.rotStructMap_zero k p.1 p.2
      map_one_left := fun p => X.rotStructMap_one k p.1 p.2
      prop' := ?_ }⟩
    rintro r ⟨s, z⟩ hp
    refine Eq.trans ?_ (X.suspension.structMap_collar k _ hp).symm
    rcases hp with h | h | h
    · exact X.rotStructMap_of_mem k r (Or.inl h) z
    · exact X.rotStructMap_of_mem k r (Or.inr h) z
    · obtain rfl : z = X.suspension.base k := h
      exact X.rotStructMap_base k _
  · exact (Homotopic.refl (graphLoop (X.coneEnd (k + 1)) (X.coneEnd_collar (k + 1))
      (pushLoop (X.suspensionCollapse k) (X.suspensionCollapse_base k) γ))).trans
        ((graphLoop_homotopic _ _ h).trans (by rw [graphLoop_const]))

/-- A map `X ∧ S¹ → X[1]` that in every level is homotopic, relative to the base point, to the
structure map of `X` or to the structure map with the circle reversed is a weak equivalence. -/
theorem weakEquivalences_of_homotopicRel_suspensionCollapse {X : SequentialSpectrum.{0}}
    (f : X.suspension ⟶ X.shiftOne)
    (h : ∀ q, (Hom.app f q : C(X.suspension.space q, X.space (q + 1))).HomotopicRel
          (X.suspensionCollapse q) {X.suspension.base q} ∨
        (Hom.app f q : C(X.suspension.space q, X.space (q + 1))).HomotopicRel
          ((X.suspensionCollapse q).comp (X.suspensionReverse q)) {X.suspension.base q}) :
    weakEquivalences f := by
  refine weakEquivalences_of_levelwise (fun k m _ x hx => ?_) fun k m _ y => ?_
  · induction x using Quotient.inductionOn with
    | _ γ =>
      refine Quotient.sound (?_ : Homotopic (X.suspension.suspendLoop k m γ) GenLoop.const)
      have h0 : Homotopic (f.mapLoop k γ) GenLoop.const := Quotient.exact hx
      have hc := X.suspensionCollapse_base k
      rcases h k with hk | hk
      · exact X.suspendLoop_homotopic_const_of_collapse k m γ
          ((pushLoop_homotopicRel (f.app_base k) hc hk γ).symm.trans h0)
      · have hb := (congrArg (X.suspensionCollapse k) (X.suspensionReverse_base k)).trans hc
        have h1 : Homotopic (pushLoop (X.suspensionCollapse k) hc
            (pushLoop (X.suspensionReverse k) (X.suspensionReverse_base k) γ)) GenLoop.const :=
          (pushLoop_homotopicRel (f.app_base k) hb hk γ).symm.trans h0
        have h2 := pushLoop_homotopic (X.suspensionReverse (k + 1))
          (X.suspensionReverse_base (k + 1))
          (X.suspendLoop_homotopic_const_of_collapse k m _ h1)
        rw [pushLoop_const] at h2
        refine Eq.subst (motive := fun l => Homotopic l GenLoop.const) ?_ h2
        refine GenLoop.ext _ _ fun y => ?_
        show X.suspensionReverse (k + 1) (X.suspension.structMap k (_, X.suspensionReverse k _)) = _
        rw [X.suspensionReverse_structMap, X.suspensionReverse_reverse]
        rfl
  · induction y using Quotient.inductionOn with
    | _ δ =>
      obtain ⟨e, he, Φ, hΦ, hb, hfe⟩ : ∃ e : C(X.suspension.space (k + 1), X.space (k + 1 + 1)),
          e (X.suspension.base (k + 1)) = X.base (k + 1 + 1) ∧
          ∃ Φ : C(I × X.space (k + 1), X.suspension.space (k + 1)),
            (∀ p ∈ collar (X.base (k + 1)), Φ p = X.suspension.base (k + 1)) ∧
            (∀ s w, e (Φ (s, w)) = X.structMap (k + 1) (s, w)) ∧
            (Hom.app f (k + 1) : C(X.suspension.space (k + 1), X.space (k + 1 + 1))).HomotopicRel e
              {X.suspension.base (k + 1)} := by
        have hc := X.suspensionCollapse_base (k + 1)
        rcases h (k + 1) with hk | hk
        · refine ⟨_, hc, (X.suspensionMk (k + 1)).comp
            ⟨fun p => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩, ?_,
            fun s w => rfl, hk⟩
          rintro ⟨s, w⟩ (rfl | rfl | rfl)
          exacts [X.suspensionMk_eq_base (Or.inr (Or.inl rfl)),
            X.suspensionMk_eq_base (Or.inr (Or.inr rfl)), X.suspensionMk_eq_base (Or.inl rfl)]
        · refine ⟨_, (congrArg (X.suspensionCollapse (k + 1))
            (X.suspensionReverse_base (k + 1))).trans hc, X.coneEnd (k + 1),
            X.coneEnd_collar (k + 1), fun s w => ?_, hk⟩
          show X.structMap (k + 1) (σ (σ s), w) = _
          rw [unitInterval.symm_symm]
      refine ⟨⟦graphLoop Φ hΦ δ⟧, Quotient.sound ?_⟩
      refine (pushLoop_homotopicRel (f.app_base (k + 1)) he hfe (graphLoop Φ hΦ δ)).trans ?_
      exact Eq.subst (motive := fun l => Homotopic _ l)
        (GenLoop.ext _ _ fun y => hb _ _) (Homotopic.refl _)

end SequentialSpectrum

namespace StiefelThom

open SequentialSpectrum

variable {Γ P : Type} [Group Γ] [MulAction Γ P] [TopologicalSpace P] {c : Bool} {n : ℕ}

/-- On the Thom spectrum of a representation the circle as a new coordinate is a weak
equivalence. -/
theorem weakEquivalences_suspensionToShift (ρ : Γ →* orthogonalGroup (Fin n) ℝ) :
    SequentialSpectrum.weakEquivalences (suspensionToShift P c ρ) := by
  refine weakEquivalences_of_homotopicRel_suspensionCollapse _ fun q => ?_
  obtain ⟨M, hM, h0, h1⟩ := exists_sweepPath q
  let K : C(I × (spectrum ρ P c n).suspension.space q, Space ρ P c n (q + 1)) :=
    ⟨fun p => Quot.lift (fun zt : Space ρ P c n q × I => Space.sweep M hM ρ ((p.1, zt.2), zt.1))
        (fun _ _ h => (Space.sweep_eq_base M hM ρ p.1 _ _ h.1).trans
          (Space.sweep_eq_base M hM ρ p.1 _ _ h.2).symm) p.2,
      isQuotientMap_quot_mk.continuous_lift_prod_right ((Space.continuous_sweep M hM ρ).comp
        ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
          (continuous_fst.comp continuous_snd)))⟩
  have start : ∀ z, K (0, z) = Hom.app (suspensionToShift P c ρ) q z := Quot.ind fun ⟨z, t⟩ => by
    induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact congrArg (Space.mk ρ) (Disc.sweep_zero (hM 0) (h0 _) t x)
      · rfl
  rcases h1 with h1 | h1
  · refine Or.inl ⟨{
      toFun := K
      continuous_toFun := K.continuous
      map_zero_left := start
      map_one_left := Quot.ind fun ⟨z, t⟩ => ?_
      prop' := fun r _ hz => ?_ }⟩
    · induction z using Quotient.inductionOn with
      | _ a =>
        rcases a with x | u
        · exact congrArg (Space.mk ρ) (Disc.sweep_one (hM 1) (ε := 1) (t := t) (u := t)
            (fun f a => by rw [h1, one_mul]) (one_mul _).symm (one_mul 1) x)
        · rfl
    · obtain rfl := hz
      exact (Space.sweep_eq_base M hM ρ r _ _ (Or.inl rfl)).trans
        ((suspensionToShift P c ρ).app_base q).symm
  · refine Or.inr ⟨{
      toFun := K
      continuous_toFun := K.continuous
      map_zero_left := start
      map_one_left := Quot.ind fun ⟨z, t⟩ => ?_
      prop' := fun r _ hz => ?_ }⟩
    · induction z using Quotient.inductionOn with
      | _ a =>
        rcases a with x | u
        · exact congrArg (Space.mk ρ) (Disc.sweep_one (hM 1) (ε := -1) (t := t) (u := σ t)
            (fun f a => by rw [h1, neg_one_mul]) (by rw [unitInterval.coe_symm_eq]; ring)
            (by norm_num) x)
        · rfl
    · obtain rfl := hz
      exact (Space.sweep_eq_base M hM ρ r _ _ (Or.inl rfl)).trans
        ((suspensionToShift P c ρ).app_base q).symm

end StiefelThom
