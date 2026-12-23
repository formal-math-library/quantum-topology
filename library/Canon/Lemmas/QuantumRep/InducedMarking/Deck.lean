/-
Deck transformations of the loops of a punctured surface, from different points and coverings.
-/
import Canon.Lemmas.FurtherProofs.LaszloTransport.PuncturedDeck

/-!
# Deck transformations under a change of base point and of the covering

The deck transformations of the loops in a space less a point are conjugated when the point over
their base point changes, and a homeomorphism homotopic to the identity does not change them.

## Main results

* `LaszloTransport.exists_lift_puncturedDeck`: the lift of a loop.
* `LaszloTransport.exists_puncturedDeck_conj`: another point over the base point.
* `LaszloTransport.exists_puncturedDeck_eq`: a map homotopic to the identity.
-/

open MulOpposite Surface

noncomputable section

namespace LaszloTransport

variable {S E G : Type*} [TopologicalSpace S] {p : S} {q : ({p}ᶜ : Set S)} [TopologicalSpace E]
  [Group G] [MulAction G E] {π π' : E → S}

/-- The class of a loop in the extension. -/
def loopInExtension (γ : Path q q) : PuncturedExtension p q :=
  QuotientGroup.mk (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))

/-- Every element of the extension is the class of a loop. -/
theorem surjective_loopInExtension :
    Function.Surjective (loopInExtension : Path q q → PuncturedExtension p q) := fun y => by
  induction y using QuotientGroup.induction_on with
  | H y =>
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
    exact ⟨γ, congrArg (fun c => QuotientGroup.mk (op (FundamentalGroup.fromPath c))) hγ⟩

/-- A loop lifts to a path that ends at the image under its deck transformation. -/
theorem exists_lift_puncturedDeck (hπ : IsQuotientCoveringMap π G) (e : π ⁻¹' {(q : S)})
    (γ : Path q q) :
    ∃ L : Path e.1 (puncturedDeck hπ e (loopInExtension γ) • e.1), ∀ t, π (L t) = γ t := by
  have hcov := hπ.isCoveringMap
  let γ' : C(unitInterval, S) := (γ.map continuous_subtype_val).toContinuousMap
  have h0 : γ' 0 = π e.1 := (γ.map continuous_subtype_val).source.trans e.2.symm
  set L := hcov.liftPath γ' e.1 h0
  have hL0 : L 0 = e.1 := hcov.liftPath_zero _ _ h0
  have hL : ∀ t, π (L t) = γ t := fun t => congrFun (hcov.liftPath_lifts _ _ h0) t
  obtain ⟨a, ha⟩ := hπ.apply_eq_iff_mem_orbit.1
    (show π (L 1) = π e.1 by rw [hL, γ.target, e.2])
  let L' : Path e.1 (a • e.1) := ⟨L, hL0, ha.symm⟩
  have h := puncturedDeck_mk (hπ := hπ) γ L' hL
  exact ⟨L'.cast rfl (congrArg (· • e.1) h), hL⟩

/-- Another point over the base point conjugates the deck transformations. -/
theorem exists_puncturedDeck_conj (hπ : IsQuotientCoveringMap π G) (e e' : π ⁻¹' {(q : S)}) :
    ∃ a : G, a • e.1 = e'.1 ∧
      ∀ y, puncturedDeck hπ e' y = a * puncturedDeck hπ e y * a⁻¹ := by
  obtain ⟨a, ha⟩ := hπ.apply_eq_iff_mem_orbit.1 (show π e'.1 = π e.1 from e'.2.trans e.2.symm)
  have ha' : a • e.1 = e'.1 := ha
  refine ⟨a, ha', fun y => ?_⟩
  obtain ⟨γ, rfl⟩ := surjective_loopInExtension y
  obtain ⟨L, hL⟩ := exists_lift_puncturedDeck hπ e γ
  have := hπ.toContinuousConstSMul
  refine puncturedDeck_mk (hπ := hπ) γ ((L.map (continuous_const_smul a)).cast ha'.symm ?_)
    fun t => (hπ.map_smul a).trans (hL t)
  rw [← ha', smul_smul, inv_mul_cancel_right, ← smul_smul]

/-- A map homotopic to the identity does not change the deck transformations. -/
theorem exists_puncturedDeck_eq (hπ : IsQuotientCoveringMap π G)
    (hπ' : IsQuotientCoveringMap π' G) {φ : C(S, S)} (hφ : (ContinuousMap.id S).Homotopic φ)
    (h : ∀ z, π' z = φ (π z)) (e' : π' ⁻¹' {(q : S)}) :
    ∃ e : π ⁻¹' {(q : S)}, ∀ y, puncturedDeck hπ e y = puncturedDeck hπ' e' y := by
  obtain ⟨H⟩ := hφ
  have hcov := hπ.isCoveringMap
  have := hπ.toContinuousConstSMul
  let K : C(unitInterval × E, S) :=
    ⟨fun x => H (x.1, π x.2), H.continuous.comp
      (continuous_fst.prodMk (hπ.continuous.comp continuous_snd))⟩
  have hK0 : ∀ a, K (0, a) = π (ContinuousMap.id E a) := fun a => H.apply_zero _
  set Φ := hcov.liftHomotopy K (.id E) hK0 with hΦdef
  have hΦ0 : ∀ a, Φ (0, a) = a := fun a => hcov.liftHomotopy_zero K (.id E) hK0 a
  have hΦ : ∀ t a, π (Φ (t, a)) = H (t, π a) := fun t a =>
    congrFun (hcov.liftHomotopy_lifts K (.id E) hK0) (t, a)
  have hsmul : ∀ (g : G) t a, Φ (t, g • a) = g • Φ (t, a) := fun g t a => by
    refine congrFun (hcov.eq_of_comp_eq (g₁ := fun t => Φ (t, g • a))
      (g₂ := fun t => g • Φ (t, a)) (by fun_prop) (by fun_prop) (funext fun t => ?_) 0 ?_) t
    · simp only [Function.comp_apply, hΦ, hπ.map_smul]
    · rw [hΦ0, hΦ0]
  have h1 : ∀ a, π (Φ (1, a)) = π' a := fun a => by
    rw [hΦ, h]
    exact H.apply_one _
  refine ⟨⟨Φ (1, e'.1), (h1 _).trans e'.2⟩, fun y => ?_⟩
  obtain ⟨γ, rfl⟩ := surjective_loopInExtension y
  obtain ⟨L, hL⟩ := exists_lift_puncturedDeck hπ' e' γ
  refine puncturedDeck_mk (hπ := hπ) γ ((L.map (f := fun a => Φ (1, a)) (by fun_prop)).cast rfl
    (hsmul _ _ _).symm) fun t => (h1 _).trans (hL t)

end LaszloTransport
