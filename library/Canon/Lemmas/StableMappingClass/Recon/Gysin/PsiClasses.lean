/-
The cohomology of the base of a torus quotient from classes of one coordinate.
-/
import Canon.Lemmas.StableMappingClass.Recon.Gysin.LineClass
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Transport
import Mathlib.Topology.Instances.Shrink

/-!
# Polynomials in the classes of the marks

Let every coordinate of a torus quotient map to a torus quotient of one coordinate, and let a
class of degree two there be non-zero and vanish on the total space, the base having only scalars
in degree zero.  If classes generate the cohomology of the total space freely up to a degree, then
with the pull-backs of that class they generate that of the base freely up to the same degree.
For the smooth curves with tangent vectors at the marks these are the classes `ψ`.

## Main results

* `StableMappingClass.Recon.isFreelyGeneratedAt_sum_of_pullback`.
-/

universe u

open Set Topology AlgebraicTopology

noncomputable section

namespace StableMappingClass.Recon

namespace IsTorusQuotient

/-- The case of spaces in `Type`. -/
theorem isFreelyGeneratedAt_sum_of_pullback₀ {ι ι₁ : Type} [Fintype ι] [Fintype ι₁] [Unique ι₁]
    {P X P₁ X₁ : Type} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace P₁]
    [TopologicalSpace X₁] [MulAction (ι → ℂˣ) P] [ContinuousSMul (ι → ℂˣ) P]
    [MulAction (ι₁ → ℂˣ) P₁] [ContinuousSMul (ι₁ → ℂˣ) P₁] {p : C(P, X)}
    (hp : IsTorusQuotient (ι := ι) p) {p₁ : C(P₁, X₁)} (hp₁ : IsTorusQuotient (ι := ι₁) p₁)
    (Φ : ι → C(P, P₁)) (φ : ι → C(X, X₁))
    (hΦ : ∀ i (t : ι → ℂˣ) a, Φ i (t • a) = (fun _ : ι₁ => t i) • Φ i a)
    (hφ : ∀ i a, φ i (p a) = p₁ (Φ i a))
    (hone : ∀ a : singularCohomologyB ℂ X₁ ℂ 0, ∃ c : ℂ, a = c • GradedMonoid.GOne.one)
    {ψ : singularCohomologyB ℂ X₁ ℂ 2} (hψ0 : singularCohomologyB.map ℂ ℂ 2 p₁ ψ = 0) (hψ : ψ ≠ 0)
    {σ : Type} {wt : σ → ℕ} {hwt : ∀ a, Even (wt a)}
    {v : ∀ a, singularCohomologyB ℂ X ℂ (wt a)} {K : ℕ}
    (h : ∀ n ≤ K, IsFreelyGeneratedAt ℂ wt hwt
      (fun a => singularCohomologyB.map ℂ ℂ (wt a) p (v a)) n) :
    ∀ n ≤ K, IsFreelyGeneratedAt ℂ (sumWeight ι wt) (even_sumWeight (hwt := hwt) ι)
      (sumClasses v fun i => singularCohomologyB.map ℂ ℂ 2 (φ i) ψ) n := by
  intro n hn
  obtain ⟨c, rfl⟩ := hp₁.exists_eq_smul_lineClass hone hψ0
  have hc : c ≠ 0 := fun h0 => hψ (by rw [h0, zero_smul])
  let w : σ ⊕ ι → ℂˣ := Sum.elim (fun _ => 1) fun _ => Units.mk0 c hc
  have key := (hp.isFreelyGeneratedAt_sum_lineClass h n hn).smul w
  have e : ∀ a, (w a : ℂ) • sumClasses v hp.lineClass a =
      sumClasses v (fun i => singularCohomologyB.map ℂ ℂ 2 (φ i) (c • hp₁.lineClass default)) a :=
    fun a => by
    rcases a with a | i
    · exact one_smul ℂ _
    · have hi : singularCohomologyB.map ℂ ℂ 2 (φ i) (hp₁.lineClass default) = hp.lineClass i :=
        hp.map_lineClass hp₁ (fun _ => i) (Φ i) (hΦ i) (φ i) (hφ i) default
      exact ((map_smul _ _ _).trans (congrArg (c • ·) hi)).symm
  exact funext e ▸ key

/-- A torus quotient moved along homeomorphisms. -/
theorem of_homeomorph {ι : Type} {P X P' X' : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace P'] [TopologicalSpace X'] [MulAction (ι → ℂˣ) P] [MulAction (ι → ℂˣ) P']
    {p : C(P, X)} (hp : IsTorusQuotient (ι := ι) p) (eP : P ≃ₜ P') (eX : X ≃ₜ X')
    (heP : ∀ (t : ι → ℂˣ) a, eP (t • a) = t • eP a) :
    IsTorusQuotient (ι := ι) ((eX : C(X, X')).comp (p.comp (eP.symm : C(P', P)))) where
  isOpenMap := (eX.isOpenMap.comp hp.isOpenMap).comp eP.symm.isOpenMap
  surjective := (eX.surjective.comp hp.surjective).comp eP.symm.surjective
  eq_iff a b := by
    refine eX.injective.eq_iff.trans ((hp.eq_iff _ _).trans (exists_congr fun t => ?_))
    exact eP.injective.eq_iff.symm.trans (by simp [heP])
  exists_slice x := by
    obtain ⟨d, Γ, hΓ, hf, act, χ, B, hB, hact, s, ⟨b, hb⟩, hopen, hfib⟩ :=
      hp.exists_slice (eX.symm x)
    refine ⟨d, Γ, hΓ, hf, act, χ, B, hB, hact, (eP : C(P, P')).comp s, ⟨b, ?_⟩, ?_,
      fun t b b' => ?_⟩
    · change eX (p (eP.symm (eP (s b)))) = x
      rw [eP.symm_apply_apply, show p (s b) = eX.symm x from hb, eX.apply_symm_apply]
    · have e : (fun a : (ι → ℂˣ) × ↥B => a.1 • ((eP : C(P, P')).comp s) a.2) =
          eP ∘ fun a => a.1 • s a.2 := funext fun a => (heP a.1 (s a.2)).symm
      rw [e]
      exact eP.isOpenMap.comp hopen
    · refine Iff.trans ?_ (hfib t b b')
      change t • eP (s b) = eP (s b') ↔ _
      rw [← heP]
      exact eP.injective.eq_iff

end IsTorusQuotient

/-- The action carried to a small copy. -/
@[reducible] def shrinkAction {ι : Type} {P : Type u} [MulAction (ι → ℂˣ) P] [Small.{0} P] :
    MulAction (ι → ℂˣ) (Shrink.{0} P) where
  smul t a := equivShrink P (t • (equivShrink P).symm a)
  one_smul a := by
    change equivShrink P ((1 : ι → ℂˣ) • (equivShrink P).symm a) = a
    rw [one_smul, Equiv.apply_symm_apply]
  mul_smul t t' a := by
    change equivShrink P ((t * t') • (equivShrink P).symm a) =
      equivShrink P (t • (equivShrink P).symm (equivShrink P (t' • (equivShrink P).symm a)))
    rw [Equiv.symm_apply_apply, mul_smul]

attribute [local instance] shrinkAction

/-- The action on the small copy is continuous. -/
theorem continuousSMul_shrinkAction {ι : Type} {P : Type u} [TopologicalSpace P]
    [MulAction (ι → ℂˣ) P] [ContinuousSMul (ι → ℂˣ) P] [Small.{0} P] :
    ContinuousSMul (ι → ℂˣ) (Shrink.{0} P) :=
  ⟨(Shrink.homeomorph P).continuous.comp (continuous_fst.smul
    ((Shrink.homeomorph P).symm.continuous.comp continuous_snd))⟩

attribute [local instance] continuousSMul_shrinkAction

/-- **Polynomials in the classes of the marks.**  With classes that generate the cohomology of
the total space freely up to a degree, the pull-backs of a non-zero class of the one-coordinate
quotient that vanishes on its total space generate that of the base freely up to the same
degree. -/
theorem isFreelyGeneratedAt_sum_of_pullback {ι ι₁ : Type} [Fintype ι] [Fintype ι₁] [Unique ι₁]
    {P X P₁ X₁ : Type u} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace P₁]
    [TopologicalSpace X₁] [MulAction (ι → ℂˣ) P] [ContinuousSMul (ι → ℂˣ) P]
    [MulAction (ι₁ → ℂˣ) P₁] [ContinuousSMul (ι₁ → ℂˣ) P₁] [Small.{0} P] [Small.{0} P₁]
    {p : C(P, X)} (hp : IsTorusQuotient (ι := ι) p) {p₁ : C(P₁, X₁)}
    (hp₁ : IsTorusQuotient (ι := ι₁) p₁)
    (Φ : ι → C(P, P₁)) (φ : ι → C(X, X₁))
    (hΦ : ∀ i (t : ι → ℂˣ) a, Φ i (t • a) = (fun _ : ι₁ => t i) • Φ i a)
    (hφ : ∀ i a, φ i (p a) = p₁ (Φ i a))
    (hone : ∀ a : singularCohomologyB ℂ X₁ ℂ 0, ∃ c : ℂ, a = c • GradedMonoid.GOne.one)
    {ψ : singularCohomologyB ℂ X₁ ℂ 2} (hψ0 : singularCohomologyB.map ℂ ℂ 2 p₁ ψ = 0) (hψ : ψ ≠ 0)
    {σ : Type} {wt : σ → ℕ} {hwt : ∀ a, Even (wt a)}
    {v : ∀ a, singularCohomologyB ℂ X ℂ (wt a)} {K : ℕ}
    (h : ∀ n ≤ K, IsFreelyGeneratedAt ℂ wt hwt
      (fun a => singularCohomologyB.map ℂ ℂ (wt a) p (v a)) n) :
    ∀ n ≤ K, IsFreelyGeneratedAt ℂ (sumWeight ι wt) (even_sumWeight (hwt := hwt) ι)
      (sumClasses v fun i => singularCohomologyB.map ℂ ℂ 2 (φ i) ψ) n := by
  have : Small.{0} X := small_of_surjective hp.surjective
  have : Small.{0} X₁ := small_of_surjective hp₁.surjective
  let eP : P ≃ₜ Shrink.{0} P := Shrink.homeomorph P
  let eX : X ≃ₜ Shrink.{0} X := Shrink.homeomorph X
  let eP₁ : P₁ ≃ₜ Shrink.{0} P₁ := Shrink.homeomorph P₁
  let eX₁ : X₁ ≃ₜ Shrink.{0} X₁ := Shrink.homeomorph X₁
  let P' : C(Shrink.{0} P, P) := eP.symm
  let X' : C(Shrink.{0} X, X) := eX.symm
  let P₁' : C(Shrink.{0} P₁, P₁) := eP₁.symm
  let X₁' : C(Shrink.{0} X₁, X₁) := eX₁.symm
  have heP : ∀ (t : ι → ℂˣ) a, eP (t • a) = t • eP a := fun t a => by
    change eP (t • a) = eP (t • eP.symm (eP a))
    rw [eP.symm_apply_apply]
  have heP₁ : ∀ (t : ι₁ → ℂˣ) a, eP₁ (t • a) = t • eP₁ a := fun t a => by
    change eP₁ (t • a) = eP₁ (t • eP₁.symm (eP₁ a))
    rw [eP₁.symm_apply_apply]
  have hq := hp.of_homeomorph eP eX heP
  have hq₁ := hp₁.of_homeomorph eP₁ eX₁ heP₁
  set q : C(Shrink.{0} P, Shrink.{0} X) := (eX : C(X, Shrink.{0} X)).comp (p.comp P') with hqdef
  set q₁ : C(Shrink.{0} P₁, Shrink.{0} X₁) :=
    (eX₁ : C(X₁, Shrink.{0} X₁)).comp (p₁.comp P₁') with hq₁def
  have hXq : X'.comp q = p.comp P' := ContinuousMap.ext fun a => eX.symm_apply_apply _
  have hX₁q : X₁'.comp q₁ = p₁.comp P₁' := ContinuousMap.ext fun a => eX₁.symm_apply_apply _
  let φ' : ι → C(Shrink.{0} X, Shrink.{0} X₁) := fun i =>
    (eX₁ : C(X₁, Shrink.{0} X₁)).comp ((φ i).comp X')
  have h₀ := IsTorusQuotient.isFreelyGeneratedAt_sum_of_pullback₀ hq hq₁
    (fun i => (eP₁ : C(P₁, Shrink.{0} P₁)).comp ((Φ i).comp P')) φ'
    (fun i t a => ?_) (fun i a => ?_) (fun a => ?_)
    (ψ := cohomologyTransport ℂ X₁' 2 ψ) ?_ ?_
    (σ := σ) (wt := wt) (hwt := hwt) (v := fun a => cohomologyTransport ℂ X' (wt a) (v a))
    (K := K) (fun n hn => ?_)
  · intro n hn
    refine (isFreelyGeneratedAt_transport (f := X')
      (bijective_cohomologyTransport eX.symm n)).1 ?_
    convert h₀ n hn using 1
    funext a
    rcases a with a | i
    · rfl
    · change cohomologyTransport ℂ X' 2 (singularCohomologyB.map ℂ ℂ 2 (φ i) ψ) =
        singularCohomologyB.map ℂ ℂ 2 (φ' i) (cohomologyTransport ℂ X₁' 2 ψ)
      rw [← cohomologyTransport_eq_map, ← cohomologyTransport_eq_map,
        cohomologyTransport_cohomologyTransport, cohomologyTransport_cohomologyTransport]
      exact congrArg (fun F => cohomologyTransport ℂ F 2 ψ)
        (ContinuousMap.ext fun x => (eX₁.symm_apply_apply _).symm)
  · change eP₁ (Φ i (eP.symm (t • a))) = (fun _ : ι₁ => t i) • eP₁ (Φ i (eP.symm a))
    rw [← heP₁, ← hΦ, ← eP.apply_symm_apply a, ← heP, eP.symm_apply_apply, eP.symm_apply_apply]
  · change eX₁ (φ i (eX.symm (eX (p (eP.symm a))))) = eX₁ (p₁ (eP₁.symm (eP₁ (Φ i (eP.symm a)))))
    rw [eX.symm_apply_apply, eP₁.symm_apply_apply, hφ]
  · obtain ⟨b, rfl⟩ := (bijective_cohomologyTransport eX₁.symm 0).2 a
    obtain ⟨c, rfl⟩ := hone b
    refine ⟨c, (map_smul _ _ _).trans (congrArg (c • ·) (DirectSum.of_injective
      (β := fun k => singularCohomologyB ℂ (Shrink.{0} X₁) ℂ k) 0 ?_))⟩
    refine (cohomologyRingTransport_of X₁' 0 _).symm.trans ?_
    exact map_one (cohomologyRingTransport ℂ X₁')
  · rw [← cohomologyTransport_eq_map, cohomologyTransport_cohomologyTransport, hX₁q,
      ← cohomologyTransport_cohomologyTransport, cohomologyTransport_eq_map p₁, hψ0, map_zero]
  · exact fun h0 => hψ ((bijective_cohomologyTransport eX₁.symm 2).1 (h0.trans (map_zero _).symm))
  · have e : (fun a => singularCohomologyB.map ℂ ℂ (wt a) q
        (cohomologyTransport ℂ X' (wt a) (v a))) =
        fun a => cohomologyTransport ℂ P' (wt a) (singularCohomologyB.map ℂ ℂ (wt a) p (v a)) :=
      funext fun a => by
        rw [← cohomologyTransport_eq_map, ← cohomologyTransport_eq_map,
          cohomologyTransport_cohomologyTransport, cohomologyTransport_cohomologyTransport, hXq]
    rw [e]
    exact (isFreelyGeneratedAt_transport (f := P')
      (bijective_cohomologyTransport eP.symm n)).2 (h n hn)

end StableMappingClass.Recon
