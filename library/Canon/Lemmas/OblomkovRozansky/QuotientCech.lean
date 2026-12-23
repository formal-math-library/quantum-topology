import Canon.Lemmas.OblomkovRozansky.HyperQuasiIso
import Canon.Lemmas.OblomkovRozansky.InvariantCech
import Canon.Lemmas.OblomkovRozansky.TripleCohomologyFinite.Invariant

/-!
# Hypercohomology on the quotient of the stable triples by the Borel subgroup

`B` acts freely on the stable triples, so an equivariant complex is the pullback of one on the
quotient, whose sections over the image of an intersection of charts are the sections over the
intersection that `B` fixes.  The Čech complex of these on the charts of the quotient, with the
differential of the complex, has the hypercohomology of the complex
(`bijective_ofQuotientHypercohomology`): the forms and the torus take no further part.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky.PeriodicComplex

open FreeTriple

variable {n : ℕ} (P : PeriodicComplex n)

/-- The sections over the image of an intersection of charts in the quotient by `B`: the sections
over the intersection that `B` fixes. -/
def quotientSections (J : Finset (ChartIndex n)) : Submodule ℂ (P.Local J) where
  carrier := {x | ∀ b, P.localRep J (borelElement b) x = x}
  add_mem' {x y} (hx : ∀ _, _ = _) (hy : ∀ _, _ = _) b := by rw [map_add, hx b, hy b]
  zero_mem' _ := map_zero _
  smul_mem' c x (hx : ∀ _, _ = _) b := by rw [map_smul, hx b]

/-- The Čech cochains of the complex on the quotient, of degree `q^q t^t` and parity `ε`. -/
def quotientCochains (q t : ℤ) (ε : ZMod 2) : Submodule ℂ (∀ J, P.Local J) where
  carrier := {x | x ∅ = 0 ∧ ∀ J, x J ∈ P.quotientSections J ∧
    P.localMap J P.sign (x J) = (-1 : ℂ) ^ (ε.val + J.card + 1) • x J ∧
    ∀ s : ℂˣ × ℂˣ, P.localRep J ((), 1, s) (x J) =
      ((s.1 : ℂ) ^ (-q) * (s.2 : ℂ) ^ ((J.card : ℤ) - 1 - t)) • x J}
  add_mem' {x y} hx hy := by
    refine ⟨by rw [Pi.add_apply, hx.1, hy.1, add_zero], fun J => ⟨add_mem (hx.2 J).1 (hy.2 J).1,
      ?_, fun s => ?_⟩⟩
    · rw [Pi.add_apply, map_add, (hx.2 J).2.1, (hy.2 J).2.1, smul_add]
    · rw [Pi.add_apply, map_add, (hx.2 J).2.2, (hy.2 J).2.2, smul_add]
  zero_mem' := ⟨rfl, fun J => ⟨zero_mem _, by simp, fun s => by simp⟩⟩
  smul_mem' c x hx := by
    refine ⟨by rw [Pi.smul_apply, hx.1, smul_zero], fun J => ⟨Submodule.smul_mem _ c (hx.2 J).1,
      ?_, fun s => ?_⟩⟩
    · rw [Pi.smul_apply, LinearMap.map_smul_of_tower, (hx.2 J).2.1, smul_comm]
    · rw [Pi.smul_apply, map_smul, (hx.2 J).2.2, smul_comm]

/-- The total differential on the quotient: the Čech differential and that of the complex. -/
def quotientDifferential : Module.End ℂ (∀ J, P.Local J) :=
  LinearMap.pi fun J =>
    (-1 : ℂ) ^ J.card •
        ((P.localMap J P.differential).restrictScalars ℂ ∘ₗ LinearMap.proj J) +
      ∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card •
        (P.restriction (J.erase i) J ∘ₗ LinearMap.proj (J.erase i))

/-- The cycles of degree `q^q t^t` and parity `ε` on the quotient. -/
def quotientCycles (q t : ℤ) (ε : ZMod 2) : Submodule ℂ (∀ J, P.Local J) :=
  P.quotientCochains q t ε ⊓ LinearMap.ker P.quotientDifferential

/-- The boundaries of degree `q^q t^t` and parity `ε` on the quotient. -/
def quotientBoundaries (q t : ℤ) (ε : ZMod 2) : Submodule ℂ (∀ J, P.Local J) :=
  (P.quotientCochains q (t - 1) (ε + 1)).map P.quotientDifferential

/-- The hypercohomology of the complex on the quotient of the stable triples by `B`, by the charts
of the quotient. -/
abbrev QuotientHypercohomology (q t : ℤ) (ε : ZMod 2) : Type :=
  P.quotientCycles q t ε ⧸ (P.quotientBoundaries q t ε).submoduleOf (P.quotientCycles q t ε)

/-- A cochain of the quotient as a cochain without forms. -/
def ofQuotient : (∀ J, P.Local J) →ₗ[ℂ] P.Cochain :=
  LinearMap.pi fun J => LinearMap.single ℂ (fun _ => P.Local J) ∅ ∘ₗ LinearMap.proj J

variable {P} {q t : ℤ} {ε : ZMod 2} {x : ∀ J, P.Local J}

theorem ofQuotient_apply (J : Finset (ChartIndex n)) :
    P.ofQuotient x J = Pi.single ∅ (x J) :=
  rfl

theorem injective_ofQuotient : Function.Injective P.ofQuotient := fun x y h => funext fun J => by
  simpa [ofQuotient_apply] using congrFun (congrFun h J) ∅

/-- The cochains of the quotient are the homogeneous cochains without forms and with values closed
under the differential of forms. -/
theorem mem_quotientCochains_iff : x ∈ P.quotientCochains q t ε ↔
    P.ofQuotient x ∈ P.gradedCochains q t ε ∧
      ∀ J, ceMap (P.isRationalRep_localRep J) (P.ofQuotient x J) = 0 := by
  have hw : ∀ s : StrongGroup Unit n 1, (monomialWeight Unit (∅ : Finset (Root n 1)) s : ℂ) = 1 :=
    fun s => by rw [monomialWeight, Finset.prod_empty, MonoidHom.one_apply, Units.val_one]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨fun J T => ?_, fun J => ?_⟩
    · by_cases hT : T = ∅
      swap
      · rw [ofQuotient_apply, Pi.single_eq_of_ne hT]
        exact ⟨fun _ => rfl, by simp, fun s => by simp⟩
      subst hT
      rw [ofQuotient_apply, Pi.single_eq_same]
      refine ⟨by rintro rfl; exact h0, by rw [(h J).2.1, Finset.card_empty, add_zero], fun s => ?_⟩
      rw [hw, one_smul, ← (h J).2.2]
      have e : strongIncl Unit n 1 s = ((), 1, s.2.2) * borelElement (borelDiag (s.2.1 0)) :=
        Prod.ext rfl (Prod.ext (funext fun k => by
          obtain rfl : k = 0 := Subsingleton.elim _ _
          simp [strongIncl, borelElement]) (by simp [strongIncl, borelElement]))
      rw [e, map_mul, Module.End.mul_apply, (h J).1]
    · rw [ofQuotient_apply, ceMap_single_eq_zero_iff]
      exact rootLie_eq_zero_of_borel_semifixed _ (η := 1) (fun _ _ _ _ => rfl) fun b => by
        rw [(h J).1, MonoidHom.one_apply, Units.val_one, one_smul]
  · rintro ⟨h, hce⟩
    have h' : ∀ J, _ := fun J => h J ∅
    simp only [ofQuotient_apply, Pi.single_eq_same, hw, one_smul, Finset.card_empty,
      add_zero] at h'
    refine ⟨(h' ∅).1 rfl, fun J => ⟨fun b => ?_, (h' J).2.1, fun s => ?_⟩⟩
    · have hb := borel_semifixed_of_rootLie_eq_zero (P.isRationalRep_localRep J) (η := 1)
        (fun _ _ _ _ => rfl) ((ceMap_single_eq_zero_iff _ _).1 (hce J)) (fun c => ?_) b
      · rwa [MonoidHom.one_apply, Units.val_one, one_smul] at hb
      · have e := (h' J).2.2 ((), fun _ => c, 1)
        simp only [Prod.fst_one, Prod.snd_one, Units.val_one, one_zpow, mul_one] at e
        exact e
    · rw [← (h' J).2.2 ((), 1, s)]
      congr 1

/-- The differentials agree on the cochains of the quotient. -/
theorem hyperDifferential_ofQuotient (hx : x ∈ P.quotientCochains q t ε) :
    P.hyperDifferential (P.ofQuotient x) = P.ofQuotient (P.quotientDifferential x) := by
  funext J T
  rw [hyperDifferential_apply, (mem_quotientCochains_iff.1 hx).2, Pi.zero_apply, smul_zero,
    add_zero]
  simp only [ofQuotient_apply]
  by_cases hT : T = ∅
  · subst hT
    simp [quotientDifferential]
  · simp [Pi.single_eq_of_ne hT]

/-- The cycles of the quotient are the cycles without forms and with values closed under the
differential of forms. -/
theorem mem_quotientCycles_iff : x ∈ P.quotientCycles q t ε ↔
    P.ofQuotient x ∈ P.hyperCycles q t ε ∧
      ∀ J, ceMap (P.isRationalRep_localRep J) (P.ofQuotient x J) = 0 := by
  rw [quotientCycles, hyperCycles, Submodule.mem_inf, Submodule.mem_inf, mem_quotientCochains_iff,
    and_right_comm]
  refine and_congr_left fun hce => and_congr_right fun hx => ?_
  rw [LinearMap.mem_ker, LinearMap.mem_ker, Module.End.mul_apply,
    coverProjection_hyperDifferential fun T => (hx ∅ T).1 rfl,
    hyperDifferential_ofQuotient (mem_quotientCochains_iff.2 ⟨hx, hce⟩),
    map_eq_zero_iff _ injective_ofQuotient]

variable (P q t ε) in
/-- The map from the hypercohomology of the complex on the quotient. -/
def ofQuotientHypercohomology : P.QuotientHypercohomology q t ε →ₗ[ℂ] P.Hypercohomology q t ε :=
  Submodule.mapQ _ _ (P.ofQuotient.restrict fun _ hx => (mem_quotientCycles_iff.1 hx).1) <| by
    rintro x ⟨y, hy, hyx⟩
    refine ⟨P.ofQuotient y, (mem_quotientCochains_iff.1 hy).1, ?_⟩
    rw [Module.End.mul_apply,
      coverProjection_hyperDifferential fun T => ((mem_quotientCochains_iff.1 hy).1 ∅ T).1 rfl,
      hyperDifferential_ofQuotient hy, hyx]
    rfl

/-- A cochain without forms comes from the quotient. -/
theorem exists_ofQuotient_eq {w : P.Cochain} (hw : P.formsPart 0 w = w) :
    ∃ x, P.ofQuotient x = w :=
  ⟨fun J => w J ∅, funext fun J => funext fun T => by
    by_cases hT : T = ∅
    · rw [hT, ofQuotient_apply, Pi.single_eq_same]
    · rw [ofQuotient_apply, Pi.single_eq_of_ne hT, ← hw, formsPart_apply,
        if_neg (by simpa using hT)]⟩

/-- **The hypercohomology is that of the complex on the quotient of the stable triples by `B`.** -/
theorem bijective_ofQuotientHypercohomology :
    Function.Bijective (P.ofQuotientHypercohomology q t ε) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨y, hy, hyx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
    rw [Module.End.mul_apply, coverProjection_hyperDifferential fun T => (hy ∅ T).1 rfl] at hyx
    replace hyx : P.hyperDifferential y = P.ofQuotient x := hyx
    obtain ⟨y', hy', hw, hce, hD⟩ := exists_invariant_primitive (q := q) (t := t) (ε := ε) hy (by
      rw [hyx]
      funext J T
      rw [formsPart_apply]
      split_ifs with hT
      · rfl
      · rw [ofQuotient_apply, Pi.single_eq_of_ne (by simpa using hT)])
    obtain ⟨z, rfl⟩ := exists_ofQuotient_eq hw
    have hz := mem_quotientCochains_iff.2 ⟨hy', hce⟩
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨z, hz, injective_ofQuotient ?_⟩
    rw [← hyperDifferential_ofQuotient hz, hD, hyx]
    rfl
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hx₀ : P.hyperDifferential (x : P.Cochain) = 0 :=
      (coverProjection_hyperDifferential fun T => (x.2.1 ∅ T).1 rfl).symm.trans x.2.2
    obtain ⟨y, hy, hw, hce⟩ := exists_invariant_cycle x.2.1 hx₀
    obtain ⟨v, hv⟩ := exists_ofQuotient_eq hw
    have hb : P.hyperDifferential y ∈ P.hyperBoundaries q t ε :=
      ⟨y, hy, coverProjection_hyperDifferential fun T => (hy ∅ T).1 rfl⟩
    have hvc : v ∈ P.quotientCycles q t ε := mem_quotientCycles_iff.2
      ⟨hv ▸ sub_mem x.2 (P.hyperBoundaries_le_hyperCycles q t ε hb), hv ▸ hce⟩
    refine ⟨Submodule.Quotient.mk ⟨v, hvc⟩, (Submodule.Quotient.eq _).2 ?_⟩
    show P.ofQuotient v - (x : P.Cochain) ∈ P.hyperBoundaries q t ε
    rw [hv, sub_sub_cancel_left]
    exact neg_mem hb

end OblomkovRozansky.PeriodicComplex
