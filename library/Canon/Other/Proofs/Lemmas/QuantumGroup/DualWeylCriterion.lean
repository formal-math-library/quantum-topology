import Canon.Other.Proofs.Lemmas.QuantumGroup.ExtensionLifting

/-!
# A criterion for dual Weyl filtrations

A finite-dimensional module of type 1 has a dual Weyl filtration as soon as all extensions of Weyl
modules by it split: a maximal weight `λ` gives a map to the dual Weyl module of highest weight
`λ`, whose kernel inherits the condition, and the map is onto because extensions lift.

## Main statements

* `Canon.LusztigSpecialisation.hasDualWeylFiltration_of_splitsExtensions`
-/

noncomputable section

open Finsupp Module CategoryTheory

namespace Canon.LusztigSpecialisation

open lusztigForm

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}

section DualWeyl

variable (hD : D.IsFiniteType) {l m : I → ℕ} {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
  (hw : w ∈ D.weightLattice.weylGroup)
  (hwm : w (-fun i => (l i : ℤ)) = fun i => (m i : ℤ)) {η : WeylModule D ζ m}
  (hη : η ≠ 0) (hηw : η ∈ weightSpace D ζ (WeylModule D ζ m) (-fun i => (l i : ℤ)))
  (hηspan : weightSpace D ζ (WeylModule D ζ m) (-fun i => (l i : ℤ)) = k ∙ η)
  (hηF : ∀ i r, r ≠ 0 → ofForm D ζ (dividedF D i r) • η = 0)
  {Q : Type u} [AddCommGroup Q] [Module k Q] [Module (LusztigSpecialisation D ζ) Q]
  [IsScalarTower k (LusztigSpecialisation D ζ) Q]
  {d : Q ≃ₗ[k] Module.Dual k (WeylModule D ζ m)}
  (hd : ∀ (h : LusztigSpecialisation D ζ) (x : Q) (v : WeylModule D ζ m),
    d (h • x) v = d x (HopfAlgebra.antipode k h • v))
include hηspan hd

/-- A vector of weight `l` of the dual Weyl module is determined by its value at `η`. -/
lemma eq_zero_of_apply_lowest {y : Q} (hy : y ∈ weightSpace D ζ Q fun i => (l i : ℤ))
    (h0 : d y η = 0) : y = 0 := by
  refine d.map_eq_zero_iff.1 (LinearMap.ext fun v => ?_)
  have hv : v ∈ ⨆ ρ, weightSpace D ζ (WeylModule D ζ m) ρ := by
    rw [show ⨆ ρ, weightSpace D ζ (WeylModule D ζ m) ρ = ⊤ from isTypeOne_weylModule D ζ m]
    trivial
  induction hv using Submodule.iSup_induction' with
  | mem ρ v hv =>
    rcases eq_or_ne ρ (-fun i => (l i : ℤ)) with rfl | hρ
    · rw [hηspan] at hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [map_smul, h0, smul_zero, LinearMap.zero_apply]
    · exact apply_eq_zero_of_weight_ne hd hρ hy hv
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]

include hD hw hwm hη hηw hηF in
/-- The weights of the dual Weyl module are below `l`. -/
lemma exists_of_weightSpace_dualWeyl_ne_bot {ν : I → ℤ} (hν : weightSpace D ζ Q ν ≠ ⊥) :
    ∃ x : I →₀ ℤ, 0 ≤ x ∧ (fun i => (l i : ℤ)) = ν + D.weightLattice.rootHom x := by
  cases @nonempty_fintype I hD.1
  have := finiteDimensional_weylModule (ζ := ζ) (n := m) hD
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1
    (weightSpace_neg_ne_bot hd (isTypeOne_weylModule D ζ m) hν)
  obtain ⟨x, hx, e⟩ := exists_of_weightSpace_span_ne_bot hηw hηF (μ := -ν)
    ((Submodule.ne_bot_iff _).2 ⟨⟨y, (span_lowest_eq_top hD hw hwm hηspan hη).ge trivial⟩,
      (mem_weightSpace_submodule _).2 hy, fun h => hy0 (congrArg Subtype.val h)⟩)
  exact ⟨x, hx, by linear_combination (norm := module) e⟩

include hD hw hwm hη in
/-- A non-zero map from a Weyl module `W(n)` to the dual Weyl module has `l` at most `n`. -/
lemma exists_of_weylModuleHom_ne_zero {n : I → ℕ}
    {σ : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] Q} (hσ : σ ≠ 0) :
    ∃ x : I →₀ ℤ, 0 ≤ x ∧
      (fun i => (n i : ℤ)) = (fun i => (l i : ℤ)) + D.weightLattice.rootHom x := by
  cases @nonempty_fintype I hD.1
  have := finiteDimensional_weylModule (ζ := ζ) (n := m) hD
  have hgen : ∀ v, ∃ a : LusztigSpecialisation D ζ, v = a • η := fun v => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      ((span_lowest_eq_top hD hw hwm hηspan hη).ge (Submodule.mem_top (x := v)))
    exact ⟨a, ha.symm⟩
  refine (isGreatestWeight_weylModule (ζ := ζ) (n := n) hD).2.2 _ fun hbot => hσ ?_
  refine weylModule_hom_ext (eq_zero_of_apply_generator hd
    (antipode_surjective_of_pivotal (isPivotalElement_pivotalElement hD)) hgen fun a => ?_)
  rw [← map_smul]
  generalize a • weylVector D ζ n = z
  have hz : z ∈ ⨆ ρ, weightSpace D ζ (WeylModule D ζ n) ρ := by
    rw [show ⨆ ρ, weightSpace D ζ (WeylModule D ζ n) ρ = ⊤ from isTypeOne_weylModule D ζ n]
    trivial
  induction hz using Submodule.iSup_induction' with
  | mem ρ z hz =>
    rcases eq_or_ne ρ (fun i => (l i : ℤ)) with rfl | hρ
    · rw [hbot, Submodule.mem_bot] at hz
      simp [hz]
    · exact apply_eq_zero_of_weight_ne hd (fun h => hρ (neg_injective h).symm)
        (map_mem_weightSpace σ hz) (hηspan.ge (Submodule.mem_span_singleton_self η))
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]

end DualWeyl

/-- A finite-dimensional module of type 1 by which all extensions of Weyl modules split has a dual
Weyl filtration. -/
theorem hasDualWeylFiltration_of_splitsExtensions (hD : D.IsFiniteType) {V : Type u}
    [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
    [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]
    (hV : IsTypeOne D ζ V) (hS : ∀ n, SplitsExtensions D ζ n V) :
    HasDualWeylFiltration D ζ V := by
  cases @nonempty_fintype I hD.1
  suffices key : ∀ (d : ℕ) (V : Type u) [AddCommGroup V] [Module k V]
      [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
      [FiniteDimensional k V], finrank k V = d → IsTypeOne D ζ V →
      (∀ n, SplitsExtensions D ζ n V) → HasDualWeylFiltration D ζ V from key _ V rfl hV hS
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ _ _ _ hd hV hS
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact ⟨0, fun _ => ⊥, rfl, Subsingleton.elim _ _, fun j => j.elim0⟩
  -- a maximal weight, a functional on its weight space
  obtain ⟨μ, hμ⟩ := hV.exists_weight_ne_bot
  obtain ⟨l', hl, -⟩ := exists_isMaximalWeight hD hμ
  obtain ⟨l, rfl⟩ := hl.exists_natCast
  obtain ⟨m, ⟨w, hw, hwm⟩, η, hη, hηw, hηspan, hηF⟩ := exists_lowest_weight (ζ := ζ) hD l
  have := finiteDimensional_weylModule (ζ := ζ) (n := m) hD
  let X := FinDimModule.of k (LusztigSpecialisation D ζ) V
  let Z := FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ m)
  let Q : FinDimModule k (LusztigSpecialisation D ζ) := Zᘁ
  let dQ : Q ≃ₗ[k] Module.Dual k (WeylModule D ζ m) := LinearEquiv.refl k _
  have hdQ : ∀ (h : LusztigSpecialisation D ζ) (x : Q) (v : WeylModule D ζ m),
      dQ (h • x) v = dQ x (HopfAlgebra.antipode k h • v) := fun _ _ _ => rfl
  have hpiv := isPivotalElement_pivotalElement (ζ := ζ) hD
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hl.1
  obtain ⟨u, hu, huzero, hufix⟩ := hV.exists_projection fun i => (l i : ℤ)
  obtain ⟨f₀, hf₀⟩ := Module.Projective.exists_dual_eq_one k hv0
  let φ : Module.Dual k X := f₀ ∘ₗ Algebra.lsmul k k V u
  have hφv : φ v = 1 := (congrArg f₀ (hufix V v hv)).trans hf₀
  have hφw := mem_weightSpace_rightDual (X := X) hV (μ := fun i => (l i : ℤ)) (φ := φ)
    fun ρ hρ x hx => (congrArg f₀ (huzero ρ hρ x hx)).trans (map_zero f₀)
  let P : FinDimModule k (LusztigSpecialisation D ζ) := Xᘁ
  have hφF : ∀ i r, r ≠ 0 → ofForm D ζ (dividedF D i r) • (show P from φ) = 0 := fun i r hr => by
    by_contra hne0
    obtain ⟨e, he⟩ := isContragredientOf_rightDual X
    have hwt := weightSpace_neg_ne_bot he hV ((Submodule.ne_bot_iff _).2
      ⟨_, dividedF_smul_mem_weightSpace_sub i hφw r, hne0⟩)
    refine hwt ?_
    rw [show (-fun j => (-fun i => (l i : ℤ)) j - (r : ℤ) * D.a j i) =
      (fun j => (l j : ℤ)) + D.weightLattice.rootHom (single i (r : ℤ)) by
        funext j; simp [CartanDatum.weightLattice]; ring]
    exact hl.2 (single i (r : ℤ)) (single_nonneg.2 (Int.natCast_nonneg _))
      (single_ne_zero.2 (by exact_mod_cast hr))
  obtain ⟨f, hf⟩ := exists_weylModuleHom_of_lowest hD hw hwm hηspan (V := P) hφw hφF
  let B : WeylModule D ζ m →ₗ[k] Module.Dual k V := f.restrictScalars k
  have hB : ∀ (a : LusztigSpecialisation D ζ) y (x : V),
      B (a • y) x = B y (HopfAlgebra.antipode k a • x) := fun a y x => by
    show (show Module.Dual k V from f (a • y)) x = _
    rw [map_smul]
    rfl
  let ψ₀ : V →ₗ[k] Q := B.flip ∘ₗ Algebra.lsmul k k V (pivotalElement D ζ)
  have hψ₀ : ∀ (a : LusztigSpecialisation D ζ) x, ψ₀ (a • x) = a • ψ₀ x := fun a x => by
    refine LinearMap.ext fun y => ?_
    show B y (pivotalElement D ζ • a • x) =
      B (HopfAlgebra.antipode k a • y) (pivotalElement D ζ • x)
    refine Eq.trans ?_ (hB (HopfAlgebra.antipode k a) y (pivotalElement D ζ • x)).symm
    rw [← mul_smul, ← mul_smul, hpiv.mul_eq]
  let ψ : V →ₗ[LusztigSpecialisation D ζ] Q := { ψ₀ with map_smul' := hψ₀ }
  have hψv : dQ (ψ v) η ≠ 0 := by
    show B η (pivotalElement D ζ • v) ≠ 0
    rw [show B η = φ from hf, pivotalElement_smul_mem hv]
    intro h
    exact Units.ne_zero _ ((mul_one _).symm.trans
      ((congrArg _ hφv.symm).trans ((map_smul φ _ v).symm.trans h)))
  -- the kernel inherits the condition
  set K := LinearMap.ker ψ with hK
  have : FiniteDimensional k K :=
    Module.Finite.of_injective (K.subtype.restrictScalars k) K.injective_subtype
  have hKS : ∀ n, SplitsExtensions D ζ n K := by
    intro n E _ _ _ _ _ hE q hq he
    obtain ⟨e⟩ := he
    let j : LinearMap.ker q →ₗ[LusztigSpecialisation D ζ] V := K.subtype ∘ₗ e.toLinearMap
    let R := LinearMap.range (j.prod (-(LinearMap.ker q).subtype))
    let q' : ((V × E) ⧸ R) →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n :=
      R.liftQ (q ∘ₗ LinearMap.snd _ V E) (by
        rintro _ ⟨x, rfl⟩
        show q (-x.1) = 0
        rw [map_neg, show q x.1 = 0 from x.2, neg_zero])
    let ι : V →ₗ[LusztigSpecialisation D ζ] LinearMap.ker q' :=
      LinearMap.codRestrict _ (R.mkQ ∘ₗ LinearMap.inl _ V E) fun x => by
        show q (0 : E) = 0
        rw [map_zero]
    have hι : Function.Bijective ι := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
      · obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero R).1 (congrArg Subtype.val hx)
        obtain ⟨h1, h2⟩ := Prod.mk.inj (show (j z, -z.1) = (x, (0 : E)) from hz)
        rw [neg_eq_zero] at h2
        rw [← h1, show z = 0 from Subtype.ext h2, map_zero]
      · obtain ⟨⟨x, z⟩, hxz⟩ := R.mkQ_surjective y.1
        have hz : z ∈ LinearMap.ker q := by
          have := y.2
          rw [LinearMap.mem_ker, ← hxz] at this
          exact this
        refine ⟨x + j ⟨z, hz⟩, Subtype.ext ?_⟩
        show R.mkQ (x + j ⟨z, hz⟩, 0) = y.1
        rw [← hxz]
        exact (Submodule.Quotient.eq R).2 ⟨⟨z, hz⟩, by simp⟩
    have : FiniteDimensional k ((V × E) ⧸ R) :=
      Module.Finite.of_surjective (R.mkQ.restrictScalars k) R.mkQ_surjective
    obtain ⟨s, hs⟩ := hS n _ ((hV.prod hE).of_surjective R.mkQ_surjective) q'
      (fun y => by obtain ⟨x, rfl⟩ := hq y; exact ⟨R.mkQ (0, x), rfl⟩)
      ⟨(LinearEquiv.ofBijective ι hι).symm⟩
    let χ : ((V × E) ⧸ R) →ₗ[LusztigSpecialisation D ζ] Q :=
      R.liftQ (ψ ∘ₗ LinearMap.fst _ V E) (by
        rintro _ ⟨x, rfl⟩
        exact (e x).2)
    -- the composite lifts to `V`
    obtain ⟨τ, hτ⟩ : ∃ τ : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] V,
        ψ ∘ₗ τ = χ ∘ₗ s := by
      by_cases hσ : χ ∘ₗ s = 0
      · exact ⟨0, by rw [hσ, LinearMap.comp_zero]⟩
      obtain ⟨x, hx, ex⟩ := exists_of_weylModuleHom_ne_zero hD hw hwm hη hηspan hdQ hσ
      have hmem : (χ ∘ₗ s) (weylVector D ζ n) ∈ LinearMap.range ψ := by
        obtain ⟨⟨a, b⟩, hab⟩ := R.mkQ_surjective (s (weylVector D ζ n))
        exact ⟨a, by rw [LinearMap.comp_apply, ← hab]; rfl⟩
      have : FiniteDimensional k (LinearMap.range ψ) :=
        Module.Finite.of_injective ((LinearMap.range ψ).subtype.restrictScalars k)
          Subtype.val_injective
      obtain ⟨y, hy, hψy⟩ := hV.exists_preimage ψ.rangeRestrict ψ.surjective_rangeRestrict
        (w := ⟨_, hmem⟩) ((mem_weightSpace_submodule (LinearMap.range ψ)).2
          (map_mem_weightSpace (χ ∘ₗ s) (weylVector_mem_weightSpace (n := n))))
      have hψy' : ψ y = (χ ∘ₗ s) (weylVector D ζ n) := congrArg Subtype.val hψy
      have hy0 : y ≠ 0 := fun h => hσ (weylModule_hom_ext
        (by rw [← hψy', h, map_zero, LinearMap.zero_apply]))
      have hx0 : x = 0 := by
        by_contra hne
        rw [ex, hl.2 x hx hne, Submodule.mem_bot] at hy
        exact hy0 hy
      rw [hx0, map_zero, add_zero] at ex
      obtain ⟨τ, hτ⟩ := exists_weylModuleHom_of_highest hy
        (hl.dividedE_smul_eq_zero (ex ▸ hy))
      exact ⟨τ, weylModule_hom_ext (by rw [LinearMap.comp_apply, hτ, hψy'])⟩
    -- the difference lands in `E`
    let ΦE : E →ₗ[LusztigSpecialisation D ζ] (V × E) ⧸ R := R.mkQ ∘ₗ LinearMap.inr _ V E
    have hΦ : Function.Injective ΦE := (injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero R).1 hx
      obtain ⟨h1, h2⟩ := Prod.mk.inj (show (j z, -z.1) = ((0 : V), x) from hz)
      have hz0 : z = 0 := e.map_eq_zero_iff.1 (Subtype.ext h1)
      rw [← h2, hz0]
      simp
    let s' : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] (V × E) ⧸ R :=
      s - (R.mkQ ∘ₗ LinearMap.inl _ V E) ∘ₗ τ
    have hs' : ∀ y, s' y ∈ LinearMap.range ΦE := fun y => by
      obtain ⟨⟨a, b⟩, hab⟩ := R.mkQ_surjective (s' y)
      have ha : ψ a = 0 := by
        have h0 : χ (s' y) = 0 := by
          show χ (s y - R.mkQ (τ y, 0)) = 0
          rw [map_sub, sub_eq_zero]
          exact (LinearMap.congr_fun hτ y).symm
        rw [← hab] at h0
        exact h0
      refine ⟨b + (e.symm ⟨a, ha⟩).1, ?_⟩
      rw [← hab]
      refine (Submodule.Quotient.eq R).2 ⟨-e.symm ⟨a, ha⟩, ?_⟩
      simp [j]
    refine ⟨(LinearEquiv.ofInjective ΦE hΦ).symm.toLinearMap ∘ₗ s'.codRestrict _ hs',
      LinearMap.ext fun y => ?_⟩
    have e1 : ΦE ((LinearEquiv.ofInjective ΦE hΦ).symm ⟨s' y, hs' y⟩) = s' y :=
      congrArg Subtype.val ((LinearEquiv.ofInjective ΦE hΦ).apply_symm_apply ⟨s' y, hs' y⟩)
    have e2 := congrArg q' e1
    have e3 : q' (s' y) = y := by
      show q' (s y - R.mkQ (τ y, 0)) = y
      rw [map_sub, show q' (R.mkQ (τ y, 0)) = q 0 from rfl, map_zero, sub_zero]
      exact LinearMap.congr_fun hs y
    exact e2.trans e3
  have hlt : finrank k K < d := by
    have h1 : finrank k (V ⧸ K) + finrank k K = finrank k V :=
      (K.restrictScalars k).finrank_quotient_add_finrank
    have : FiniteDimensional k (V ⧸ K) :=
      Module.Finite.of_surjective (K.mkQ.restrictScalars k) K.mkQ_surjective
    have : Nontrivial (V ⧸ K) := nontrivial_of_ne (Submodule.Quotient.mk v) 0 fun h => hψv (by
      rw [show ψ v = 0 from (Submodule.Quotient.mk_eq_zero K).1 h, map_zero, LinearMap.zero_apply])
    have h2 : 0 < finrank k (V ⧸ K) := finrank_pos
    omega
  have hKd : HasDualWeylFiltration D ζ K := ih _ hlt K rfl (hV.submodule K) hKS
  -- the map is onto
  have hsurj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    set R := LinearMap.range ψ
    have : FiniteDimensional k R :=
      Module.Finite.of_injective (R.subtype.restrictScalars k) R.injective_subtype
    have : FiniteDimensional k (Q ⧸ R) :=
      Module.Finite.of_surjective (R.mkQ.restrictScalars k) R.mkQ_surjective
    have hQ1 : IsTypeOne D ζ Q := isTypeOne_rightDual (X := Z) (isTypeOne_weylModule D ζ m)
    have hC : IsTypeOne D ζ (Q ⧸ R) := hQ1.of_surjective R.mkQ_surjective
    have : Nontrivial (Q ⧸ R) := Submodule.Quotient.nontrivial_iff.2 hne
    obtain ⟨ν, hν⟩ := hC.exists_weight_ne_bot
    obtain ⟨n', hn, -⟩ := exists_isMaximalWeight hD hν
    obtain ⟨n, rfl⟩ := hn.exists_natCast
    obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hn.1
    obtain ⟨fC, hfC⟩ := exists_weylModuleHom_of_highest hc (hn.dividedE_smul_eq_zero hc)
    -- the pullback, a lift of the map to `Q`
    let E := LinearMap.ker (R.mkQ ∘ₗ LinearMap.fst _ Q (WeylModule D ζ n) -
      fC ∘ₗ LinearMap.snd _ Q (WeylModule D ζ n))
    have hEmem : ∀ x, x ∈ E ↔ R.mkQ x.1 = fC x.2 := fun x => by
      simp [E, LinearMap.mem_ker, sub_eq_zero]
    have := finiteDimensional_weylModule (ζ := ζ) (n := n) hD
    have : FiniteDimensional k E :=
      Module.Finite.of_injective (E.subtype.restrictScalars k) E.injective_subtype
    let g : E →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n := LinearMap.snd _ _ _ ∘ₗ E.subtype
    have hg : Function.Surjective g := fun y => by
      obtain ⟨x, hx⟩ := R.mkQ_surjective (fC y)
      exact ⟨⟨(x, y), (hEmem _).2 hx⟩, rfl⟩
    let κ : LinearMap.ker g →ₗ[LusztigSpecialisation D ζ] R :=
      LinearMap.codRestrict R (LinearMap.fst _ _ _ ∘ₗ E.subtype ∘ₗ (LinearMap.ker g).subtype)
        fun x => by
          have := (hEmem _).1 x.1.2
          rw [show x.1.1.2 = 0 from x.2, map_zero] at this
          exact (Submodule.Quotient.mk_eq_zero R).1 this
    have hκ : Function.Bijective κ := by
      refine ⟨fun x y hxy => Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val hxy)
        ((show x.1.1.2 = 0 from x.2).trans (show y.1.1.2 = 0 from y.2).symm))), fun y => ?_⟩
      exact ⟨⟨⟨(y.1, 0), (hEmem _).2 ((congrArg _ rfl).trans
        (((Submodule.Quotient.mk_eq_zero R).2 y.2).trans (map_zero fC).symm))⟩, rfl⟩, rfl⟩
    obtain ⟨s, hs⟩ := SplitsExtensions.of_surjective hD hV ψ.surjective_rangeRestrict
      (hKd.of_linearEquiv (LinearEquiv.ofEq _ _ (LinearMap.ker_rangeRestrict ψ).symm)) (hS n) E
      ((hQ1.prod (isTypeOne_weylModule D ζ n)).submodule E) g hg ⟨LinearEquiv.ofBijective κ hκ⟩
    let σ : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] Q :=
      LinearMap.fst _ _ _ ∘ₗ E.subtype ∘ₗ s
    have hσ : R.mkQ (σ (weylVector D ζ n)) = c := by
      have := (hEmem _).1 (s (weylVector D ζ n)).2
      rwa [show (s (weylVector D ζ n)).1.2 = weylVector D ζ n from LinearMap.congr_fun hs _,
        hfC] at this
    have hσ0 : σ ≠ 0 := fun h => hc0 (by rw [← hσ, h, LinearMap.zero_apply, map_zero])
    have hσw := map_mem_weightSpace σ (weylVector_mem_weightSpace (D := D) (ζ := ζ) (n := n))
    obtain ⟨x, hx, ex⟩ := exists_of_weylModuleHom_ne_zero hD hw hwm hη hηspan hdQ hσ0
    obtain ⟨x', hx', ex'⟩ := exists_of_weightSpace_dualWeyl_ne_bot hD hw hwm hη hηw hηspan hηF hdQ
      ((Submodule.ne_bot_iff _).2 ⟨_, hσw, fun h => hc0 (by rw [← hσ, h, map_zero])⟩)
    rw [ex, add_assoc, left_eq_add, ← map_add] at ex'
    have hx0 := ((add_eq_zero_iff_of_nonneg hx hx').1
      (hD.rootHom_injective (ex'.trans (map_zero _).symm))).1
    rw [hx0, map_zero, add_zero] at ex
    rw [ex] at hσw
    -- the weight space of `l` lies in the range
    refine hc0 ?_
    set y := σ (weylVector D ζ n)
    have hyv : y - (dQ y η / dQ (ψ v) η) • ψ v = 0 :=
      eq_zero_of_apply_lowest hηspan hdQ
        (sub_mem hσw (Submodule.smul_mem _ _ (map_mem_weightSpace ψ hv))) (by
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          div_mul_cancel₀ _ hψv, sub_self])
    rw [← hσ, sub_eq_zero.1 hyv]
    exact (Submodule.Quotient.mk_eq_zero R).2 (Submodule.smul_of_tower_mem _ _ ⟨v, rfl⟩)
  exact HasDualWeylFiltration.of_exact K.injective_subtype hsurj
    (LinearMap.exact_subtype_ker_map ψ) hKd
    ((hasWeylFiltration_weylModule m).hasDualWeylFiltration (isContragredientOf_rightDual Z))

end Canon.LusztigSpecialisation
