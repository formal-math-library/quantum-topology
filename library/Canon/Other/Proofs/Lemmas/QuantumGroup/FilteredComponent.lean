import Canon.Other.Proofs.Lemmas.HopfAlgebra.IndecomposableNegligible
import Canon.Other.Proofs.Lemmas.LinearAlgebra.ChainTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumDimensionFormula
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylFiltrationOrder
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylLayer

/-!
# Indecomposable components of modules with Weyl filtrations

A non-zero composite passes through an indecomposable direct summand. A non-zero map from a module
with a Weyl filtration to an indecomposable one links a layer of the first with every layer of the
second. An indecomposable module whose layers are all on walls is negligible.

## Main statements

* `Canon.exists_indecomposable_summand_of_addMonoidHom`
* `Canon.exists_indecomposable_component`
* `Canon.LusztigSpecialisation.exists_affineWeyl_of_hom_ne_zero`
* `Canon.LusztigSpecialisation.isNegligibleModule_of_layers_singular`
* `Canon.LusztigSpecialisation.exists_retraction_of_two_layers`
-/

noncomputable section

open Finsupp Module

namespace Canon

/-- If an additive function of the endomorphisms of a module does not vanish at the identity, it
does not vanish at the projection to some indecomposable direct summand. -/
theorem exists_indecomposable_summand_of_addMonoidHom (k : Type*) [Field k] {R V X : Type*}
    [Ring R] [Algebra k R] [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [FiniteDimensional k V] [AddCommGroup X] (φ : Module.End R V →+ X) (h : φ 1 ≠ 0) :
    ∃ (p q : Submodule R V) (hpq : IsCompl p q), IsIndecomposableModule R p ∧
      φ (p.subtype ∘ₗ p.projectionOnto q hpq) ≠ 0 := by
  have : IsArtinian R V := isArtinian_of_tower k inferInstance
  obtain ⟨p, ⟨q, hpq, hne⟩, hmin⟩ := IsArtinian.set_has_minimal
    {p : Submodule R V | ∃ (q : Submodule R V) (hpq : IsCompl p q),
      φ (p.subtype ∘ₗ p.projectionOnto q hpq) ≠ 0}
    ⟨⊤, ⊥, isCompl_top_bot, by
      rwa [show (⊤ : Submodule R V).subtype ∘ₗ
          (⊤ : Submodule R V).projectionOnto ⊥ isCompl_top_bot = 1 from
        LinearMap.ext fun x => congrArg Subtype.val
          (Submodule.projectionOnto_apply_left isCompl_top_bot ⟨x, trivial⟩)]⟩
  refine ⟨p, q, hpq, ⟨?_, fun a b hab => ?_⟩, hne⟩
  · by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    refine hne ?_
    rw [show p.subtype ∘ₗ p.projectionOnto q hpq = 0 from LinearMap.ext fun x => by
      simp [Subsingleton.elim (p.projectionOnto q hpq x) 0], map_zero]
  by_contra! hab0
  -- a piece of `p` with its projection gives a smaller summand
  have step : ∀ a b : Submodule R p, ∀ hab : IsCompl a b, b ≠ ⊥ →
      φ (p.subtype ∘ₗ a.subtype ∘ₗ a.projectionOnto b hab ∘ₗ p.projectionOnto q hpq) = 0 := by
    intro a b hab hb
    by_contra hne'
    have hle : a.map p.subtype < p := by
      refine lt_of_le_of_ne (Submodule.map_subtype_le p a) fun e => hb ?_
      rw [← hab.symm.inf_eq_bot, inf_eq_left.2]
      intro x _
      obtain ⟨y, hy, hyx⟩ := e.ge x.2
      rwa [← Subtype.ext hyx]
    have hc : IsCompl (a.map p.subtype) (b.map p.subtype ⊔ q) := by
      constructor
      · refine (Submodule.disjoint_map p.injective_subtype
          hab.disjoint).disjoint_sup_right_of_disjoint_sup_left ?_
        rw [← Submodule.map_sup, hab.sup_eq_top, Submodule.map_subtype_top]
        exact hpq.disjoint
      · rw [codisjoint_iff, ← sup_assoc, ← Submodule.map_sup, hab.sup_eq_top,
          Submodule.map_subtype_top, hpq.sup_eq_top]
    refine hmin (a.map p.subtype) ⟨_, hc, fun e => hne' (Eq.trans (congrArg φ ?_) e)⟩ hle
    refine LinearMap.ext fun v => ?_
    obtain ⟨y, z, hyz, -⟩ := Submodule.existsUnique_add_of_isCompl hpq v
    obtain ⟨c, d, hcd, -⟩ := Submodule.existsUnique_add_of_isCompl hab y
    have hv : v = ((c : p) : V) + (((d : p) : V) + (z : V)) := by
      rw [← add_assoc, ← Submodule.coe_add, hcd, hyz]
    have hproj : p.projectionOnto q hpq v = y := by
      rw [← hyz, map_add, Submodule.projectionOnto_apply_left,
        Submodule.projectionOnto_apply_right, add_zero]
    show ((a.projectionOnto b hab (p.projectionOnto q hpq v) : p) : V) = _
    rw [hproj, ← hcd, map_add, Submodule.projectionOnto_apply_left,
      Submodule.projectionOnto_apply_right, add_zero]
    show _ = (((a.map p.subtype).projectionOnto _ hc v) : V)
    have hdz : ((d : p) : V) + (z : V) ∈ b.map p.subtype ⊔ q :=
      Submodule.add_mem_sup ⟨d, d.2, rfl⟩ z.2
    rw [hv, map_add, Submodule.projectionOnto_apply_of_mem_right hc hdz, add_zero]
    exact (congrArg Subtype.val
      (Submodule.projectionOnto_apply_left hc ⟨((c : p) : V), Submodule.mem_map_of_mem c.2⟩)).symm
  refine hne ?_
  have hsum : p.subtype ∘ₗ p.projectionOnto q hpq =
      p.subtype ∘ₗ a.subtype ∘ₗ a.projectionOnto b hab ∘ₗ p.projectionOnto q hpq +
        p.subtype ∘ₗ b.subtype ∘ₗ b.projectionOnto a hab.symm ∘ₗ p.projectionOnto q hpq := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨c, d, hcd, -⟩ := Submodule.existsUnique_add_of_isCompl hab (p.projectionOnto q hpq v)
    simp only [LinearMap.add_apply, LinearMap.comp_apply]
    rw [← hcd]
    simp
  rw [hsum, map_add, step a b hab hab0.2, step b a hab.symm hab0.1, add_zero]

/-- A non-zero composite passes through an indecomposable direct summand of the middle module. -/
theorem exists_indecomposable_component (k : Type*) [Field k] {R U V W : Type*} [Ring R]
    [Algebra k R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module k V] [Module R V]
    [IsScalarTower k R V] [FiniteDimensional k V] [AddCommGroup W] [Module R W]
    {f : U →ₗ[R] V} {g : V →ₗ[R] W} (h : g ∘ₗ f ≠ 0) :
    ∃ (p q : Submodule R V) (hpq : IsCompl p q), IsIndecomposableModule R p ∧
      g ∘ₗ p.subtype ∘ₗ p.projectionOnto q hpq ∘ₗ f ≠ 0 :=
  exists_indecomposable_summand_of_addMonoidHom k
    (AddMonoidHom.mk' (fun e => g ∘ₗ e ∘ₗ f) fun e e' => by
      rw [LinearMap.add_comp, LinearMap.comp_add])
    h

namespace LusztigSpecialisation

universe u

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ s : kˣ}
  {word : List I} {V M : Type u} [AddCommGroup V] [Module k V]
  [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
  [FiniteDimensional k V] [AddCommGroup M] [Module k M] [Module (LusztigSpecialisation D ζ) M]
  [IsScalarTower k (LusztigSpecialisation D ζ) M] [FiniteDimensional k M]

omit [Fintype I] [FiniteDimensional k M] [Module k M]
  [IsScalarTower k (LusztigSpecialisation D ζ) M] in
/-- A non-zero map out of a module with a Weyl filtration gives a non-zero map out of one of its
layers. -/
theorem exists_weylModuleHom_of_hom_ne_zero (hD : D.IsFiniteType) (hV : IsTypeOne D ζ V)
    (hW : HasWeylFiltration D ζ V) {g : V →ₗ[LusztigSpecialisation D ζ] M} (hg : g ≠ 0) :
    ∃ a : I → ℕ, weylMultiplicity D ζ V (fun i => (a i : ℤ)) ≠ 0 ∧
      ∃ h : WeylModule D ζ a →ₗ[LusztigSpecialisation D ζ] M, h ≠ 0 := by
  obtain ⟨m, S, h0, hm, hS⟩ := hW
  choose hle n hn using hS
  by_contra hc
  have hmult : ∀ j : Fin m, weylMultiplicity D ζ V (fun i => (n j i : ℤ)) ≠ 0 := fun j => by
    rw [weylMultiplicity_eq_card hD hV h0 hm n fun j => ⟨hle j, hn j⟩, Nat.cast_ne_zero,
      Nat.card_ne_zero]
    exact ⟨⟨⟨j, rfl⟩⟩, inferInstance⟩
  have hker : ∀ j : Fin (m + 1), ∀ x ∈ S j, g x = 0 := by
    intro j
    induction j using Fin.induction with
    | zero => intro x hx; rw [h0, Submodule.mem_bot] at hx; rw [hx, map_zero]
    | succ j ih =>
      obtain ⟨e⟩ := hn j
      intro x hx
      let g' : (↥(S j.succ) ⧸ (S j.castSucc).submoduleOf (S j.succ))
          →ₗ[LusztigSpecialisation D ζ] M :=
        Submodule.liftQ _ (g ∘ₗ (S j.succ).subtype) fun y hy => ih _ hy
      have h' : g' ∘ₗ e.symm.toLinearMap = 0 := by
        by_contra hne
        exact hc ⟨n j, hmult j, _, hne⟩
      have := LinearMap.congr_fun h' (e (Submodule.Quotient.mk ⟨x, hx⟩))
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at this
      exact this
  exact hg (LinearMap.ext fun x => hker (Fin.last m) x (hm ▸ trivial))

omit [Fintype I] [FiniteDimensional k M] in
/-- The highest weight of a Weyl module mapped non-trivially is maximal in its image. -/
theorem isTopOfSubquotient_range (hD : D.IsFiniteType) {a : I → ℕ}
    {h : WeylModule D ζ a →ₗ[LusztigSpecialisation D ζ] M} (hne : h ≠ 0) :
    IsTopOfSubquotient D ζ M ⊥ (LinearMap.range h) fun i => (a i : ℤ) := by
  have := hD.1
  have := finiteDimensional_weylModule (ζ := ζ) (n := a) hD
  refine ⟨⟨h (weylVector D ζ a), map_mem_weightSpace h weylVector_mem_weightSpace, ⟨_, rfl⟩,
    fun h0 => hne (weylModule_hom_ext (by simpa using h0))⟩, fun δ hδ hδ0 x hx hxr => ?_⟩
  obtain ⟨w, hw⟩ := hxr
  have hx' : (⟨x, w, hw⟩ : LinearMap.range h) ∈
      weightSpace D ζ (LinearMap.range h) ((fun i => (a i : ℤ)) + D.weightLattice.rootHom δ) :=
    (mem_weightSpace_submodule _).2 hx
  obtain ⟨y, hy, hyx⟩ := (isTypeOne_weylModule D ζ a).exists_preimage h.rangeRestrict
    h.surjective_rangeRestrict hx'
  have hy0 : y = 0 := by
    by_contra hy0
    obtain ⟨e', he, hee⟩ := (isGreatestWeight_weylModule (ζ := ζ) (n := a) hD).2.2 _
      ((Submodule.ne_bot_iff _).2 ⟨y, hy, hy0⟩)
    rw [add_assoc, left_eq_add, ← map_add] at hee
    exact hδ0 ((add_eq_zero_iff_of_nonneg hδ he).1
      (hD.rootHom_injective (hee.trans (map_zero _).symm))).1
  rw [Submodule.mem_bot, show x = h y from (congrArg Subtype.val hyx).symm, hy0, map_zero]

/-- A non-zero map into an indecomposable module with a Weyl filtration links one of the layers of
the source with each layer of the target. -/
theorem exists_affineWeyl_of_hom_ne_zero (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) (hV : IsTypeOne D ζ V) (hW : HasWeylFiltration D ζ V)
    (hM : IsTypeOne D ζ M) (hMW : HasWeylFiltration D ζ M)
    (hind : IsIndecomposableModule (LusztigSpecialisation D ζ) M)
    (hmono : HasCommutingMonodromy D ζ s M word)
    {g : V →ₗ[LusztigSpecialisation D ζ] M} (hg : g ≠ 0) {κ : I → ℤ}
    (hκ : weylMultiplicity D ζ M κ ≠ 0) :
    ∃ a : I → ℤ, weylMultiplicity D ζ V a ≠ 0 ∧
      ∃ b ∈ D.affineWeylGroup (orderOf (ζ ^ D.symmetriserGcd)),
        b (κ + D.weylVector) = a + D.weylVector := by
  obtain ⟨a, ha, h, hh⟩ := exists_weylModuleHom_of_hom_ne_zero hD hV hW hg
  obtain ⟨N, N', hN⟩ := exists_isTopOfSubquotient_of_weylMultiplicity_ne_zero hD hM hMW hκ
  exact ⟨_, ha, exists_affineWeyl_of_isIndecomposableModule hD hs hM hind hmono hN
    (isTopOfSubquotient_range hD hh)⟩

/-- Two layers of an indecomposable module are in one orbit of the affine Weyl group. -/
theorem exists_affineWeyl_of_weylMultiplicity_ne_zero (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) (hV : IsTypeOne D ζ V) (hW : HasWeylFiltration D ζ V)
    (hind : IsIndecomposableModule (LusztigSpecialisation D ζ) V)
    (hmono : HasCommutingMonodromy D ζ s V word) {κ κ' : I → ℤ}
    (hκ : weylMultiplicity D ζ V κ ≠ 0) (hκ' : weylMultiplicity D ζ V κ' ≠ 0) :
    ∃ b ∈ D.affineWeylGroup (orderOf (ζ ^ D.symmetriserGcd)),
      b (κ + D.weylVector) = κ' + D.weylVector := by
  obtain ⟨N, N', hN⟩ := exists_isTopOfSubquotient_of_weylMultiplicity_ne_zero hD hV hW hκ
  obtain ⟨P, P', hP⟩ := exists_isTopOfSubquotient_of_weylMultiplicity_ne_zero hD hV hW hκ'
  exact exists_affineWeyl_of_isIndecomposableModule hD hs hV hind hmono hN hP

omit [Fintype I] in
/-- When every layer of an indecomposable module is on a wall, the module is negligible. -/
theorem isNegligibleModule_of_layers_singular [IsAlgClosed k] (hD : D.IsFiniteType)
    (hρ : D.weylProduct ζ D.weylVector ≠ 0) (hV : IsTypeOne D ζ V) (hW : HasWeylFiltration D ζ V)
    (hind : IsIndecomposableModule (LusztigSpecialisation D ζ) V)
    (hwall : ∀ κ, weylMultiplicity D ζ V κ ≠ 0 → D.weylProduct ζ (κ + D.weylVector) = 0) :
    IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) V := by
  obtain ⟨m, S, h0, hm, hS⟩ := hW
  choose hle n hn using hS
  set K := Algebra.lsmul k k V (pivotalElement D ζ) with hK
  have hdim : LinearMap.trace k V K = 0 := by
    rw [hK, Submodule.trace_lsmul_eq_sum_of_chain _ S h0 hm hle]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨e⟩ := hn j
    have := hD.1
    have := finiteDimensional_weylModule (ζ := ζ) (n := n j) hD
    rw [← LinearMap.trace_conj' (Algebra.lsmul k k _ (pivotalElement D ζ)) (e.restrictScalars k),
      show (e.restrictScalars k).conj (Algebra.lsmul k k _ (pivotalElement D ζ)) =
          Algebra.lsmul k k (WeylModule D ζ (n j)) (pivotalElement D ζ) from
        LinearMap.ext fun x => by
          show e (pivotalElement D ζ • e.symm x) = pivotalElement D ζ • x
          rw [map_smul, LinearEquiv.apply_symm_apply]]
    refine (mul_eq_zero.1 ((trace_pivotalElement_mul_weylProduct ζ hD (n j)).trans
      (hwall _ ?_))).resolve_right hρ
    rw [weylMultiplicity_eq_card hD hV h0 hm n fun j => ⟨hle j, hn j⟩, Nat.cast_ne_zero,
      Nat.card_ne_zero]
    exact ⟨⟨⟨j, rfl⟩⟩, inferInstance⟩
  exact hind.isNegligibleModule_of_quantumDim_eq_zero _ hdim

omit [Fintype I] [FiniteDimensional k M] in
/-- If a map from `W(a)` into a module with layers `a` and a higher weight `σ` composes to a
non-zero map into a module without the weight `σ`, then it splits. -/
theorem exists_retraction_of_two_layers (hD : D.IsFiniteType) {a σ : I → ℕ} {η : I →₀ ℤ}
    (hη : 0 ≤ η) (hη0 : η ≠ 0)
    (hσ : (fun i => (σ i : ℤ)) = (fun i => (a i : ℤ)) + D.weightLattice.rootHom η)
    (hV : IsTypeOne D ζ V) (hW : HasWeylFiltration D ζ V)
    (hlayer : ∀ κ, weylMultiplicity D ζ V κ ≠ 0 →
      κ = (fun i => (σ i : ℤ)) ∨ κ = fun i => (a i : ℤ))
    (hMσ : weightSpace D ζ M (fun i => (σ i : ℤ)) = ⊥)
    {f : WeylModule D ζ a →ₗ[LusztigSpecialisation D ζ] V}
    {h : V →ₗ[LusztigSpecialisation D ζ] M} (hne : h ∘ₗ f ≠ 0) :
    ∃ r : V →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ a, r ∘ₗ f = LinearMap.id := by
  suffices key : ∀ (d : ℕ) (V : Type u) [AddCommGroup V] [Module k V]
      [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
      [FiniteDimensional k V], finrank k V = d → IsTypeOne D ζ V → HasWeylFiltration D ζ V →
      (∀ κ, weylMultiplicity D ζ V κ ≠ 0 →
        κ = (fun i => (σ i : ℤ)) ∨ κ = fun i => (a i : ℤ)) →
      ∀ (f : WeylModule D ζ a →ₗ[LusztigSpecialisation D ζ] V)
        (h : V →ₗ[LusztigSpecialisation D ζ] M), h ∘ₗ f ≠ 0 →
        ∃ r : V →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ a, r ∘ₗ f = LinearMap.id from
    key _ V rfl hV hW hlayer f h hne
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ _ _ _ hd hV hW hlayer f h hne
  have hwt : ∀ μ, weightSpace D ζ V μ ≠ ⊥ → ∃ κ, weylMultiplicity D ζ V κ ≠ 0 ∧
      IsMaximalWeight D ζ V κ ∧ ∃ x, 0 ≤ x ∧ κ = μ + D.weightLattice.rootHom x := fun μ hμ => by
    obtain ⟨l, hl, hle⟩ := exists_isMaximalWeight hD hμ
    obtain ⟨n, rfl⟩ := hl.exists_natCast
    exact ⟨_, hl.weylMultiplicity_ne_zero hD hV hW, hl, hle⟩
  have : Nontrivial V := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hne (LinearMap.ext fun x => by simp [Subsingleton.elim (f x) 0])
  by_cases hσV : weightSpace D ζ V (fun i => (σ i : ℤ)) = ⊥
  · -- all layers are `a`
    have hall : ∀ κ, weylMultiplicity D ζ V κ ≠ 0 → κ = fun i => (a i : ℤ) := fun κ hκ =>
      (hlayer κ hκ).resolve_left fun e =>
        weightSpace_ne_bot_of_weylMultiplicity_ne_zero hD hV hW hκ (e ▸ hσV)
    obtain ⟨P, n, hP, ⟨e⟩⟩ := hW.exists_top_piece
    let π : V →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n := e.toLinearMap ∘ₗ P.mkQ
    have hπs : Function.Surjective π := e.surjective.comp P.mkQ_surjective
    have hπ0 : ∀ x, π x = 0 ↔ x ∈ P := fun x => by
      show e _ = 0 ↔ _
      rw [LinearEquiv.map_eq_zero_iff]
      exact Submodule.Quotient.mk_eq_zero _
    have : FiniteDimensional k P :=
      Module.Finite.of_injective (P.subtype.restrictScalars k) P.injective_subtype
    have hexact : Function.Exact P.subtype π := fun x =>
      (hπ0 x).trans ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩
    have hadd : ∀ κ, weylMultiplicity D ζ V κ =
        weylMultiplicity D ζ P κ + weylMultiplicity D ζ (WeylModule D ζ n) κ :=
      weylMultiplicity_of_exact hV P.injective_subtype hπs hexact
    have hn : n = a := by
      have h1 := hall (fun i => (n i : ℤ)) (by
        rw [hadd, weylMultiplicity_weylModule hD, if_pos rfl]
        have := hP.weylMultiplicity_nonneg hD (hV.submodule P) fun i => (n i : ℤ)
        omega)
      exact funext fun i => by simpa using congrFun h1 i
    subst hn
    by_cases hπf : π (f (weylVector D ζ n)) = 0
    · have hfP : ∀ w, f w ∈ P := fun w => by
        obtain ⟨u, rfl⟩ := WeylModule.mk_surjective w
        rw [← hπ0, WeylModule.mk_eq_smul, map_smul, map_smul, hπf, smul_zero]
      have hlt : finrank k P < d := by
        have : Nontrivial (V ⧸ P) := e.toEquiv.nontrivial_congr.2
          (nontrivial_of_ne _ _ (weylVector_ne_zero D ζ n))
        have : FiniteDimensional k (V ⧸ P) :=
          Module.Finite.of_surjective (P.mkQ.restrictScalars k) P.mkQ_surjective
        have h1 : 0 < finrank k (V ⧸ P) := finrank_pos
        have h2 : finrank k (V ⧸ P) + finrank k P = finrank k V :=
          (P.restrictScalars k).finrank_quotient_add_finrank
        omega
      obtain ⟨r, hr⟩ := ih _ hlt P rfl (hV.submodule P) hP (fun κ hκ => hlayer κ (by
          rw [hadd, weylMultiplicity_weylModule hD]
          have := hP.weylMultiplicity_nonneg hD (hV.submodule P) κ
          split_ifs <;> omega))
        (f.codRestrict P hfP) (h ∘ₗ P.subtype) fun e0 => hne (LinearMap.ext fun w =>
          LinearMap.congr_fun e0 w)
      obtain ⟨sec, hsec⟩ := exists_section_of_maximal hV hπs fun x hx hx0 => by
        by_contra hb
        obtain ⟨κ, hκ, -, y, hy, e'⟩ := hwt _ hb
        rw [hall κ hκ, add_assoc, left_eq_add, ← map_add] at e'
        exact hx0 ((add_eq_zero_iff_of_nonneg hx hy).1
          (hD.rootHom_injective (e'.trans (map_zero _).symm))).1
      refine ⟨r ∘ₗ (LinearMap.id - sec ∘ₗ π).codRestrict P fun x => (hπ0 _).1 (by
        show π (x - sec (π x)) = 0
        rw [map_sub, show π (sec (π x)) = π x from LinearMap.congr_fun hsec _, sub_self]),
        LinearMap.ext fun w => ?_⟩
      refine Eq.trans (congrArg r ?_) (LinearMap.congr_fun hr w)
      refine Subtype.ext ?_
      show f w - sec (π (f w)) = f w
      rw [(hπ0 _).2 (hfP w), map_zero, sub_zero]
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
        (weightSpace_weylModule_top (ζ := ζ) hD ▸
          map_mem_weightSpace π (map_mem_weightSpace f weylVector_mem_weightSpace))
      have hc0 : c ≠ 0 := fun h0 => hπf (by rw [← hc, h0, zero_smul])
      refine ⟨c⁻¹ • π, weylModule_hom_ext ?_⟩
      rw [LinearMap.comp_apply, LinearMap.smul_apply, ← hc, inv_smul_smul₀ hc0, LinearMap.id_apply]
  · -- factor through the quotient by a copy of `W(σ)`
    obtain ⟨κ, hκ, hmax, x, hx, e⟩ := hwt _ hσV
    have hκσ : κ = fun i => (σ i : ℤ) := (hlayer κ hκ).resolve_right fun e' => by
      rw [e', hσ, add_assoc, left_eq_add, ← map_add] at e
      exact hη0 ((add_eq_zero_iff_of_nonneg hη hx).1
        (hD.rootHom_injective (e.trans (map_zero _).symm))).1
    subst hκσ
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hσV
    obtain ⟨j, hj, hjinj, hQ⟩ := exists_weylModuleHom_of_isMaximalWeight hD hV hW hmax hv hv0
    set R := LinearMap.range j with hR
    have hq : Function.Surjective R.mkQ := Submodule.mkQ_surjective R
    have : FiniteDimensional k (V ⧸ R) :=
      Module.Finite.of_surjective (R.mkQ.restrictScalars k) hq
    have := hD.1
    have : FiniteDimensional k (WeylModule D ζ σ) := finiteDimensional_weylModule (ζ := ζ)
      (n := σ) hD
    have hRh : R ≤ LinearMap.ker h := by
      rintro _ ⟨w, rfl⟩
      obtain ⟨u, rfl⟩ := WeylModule.mk_surjective w
      have h0 : h (j (weylVector D ζ σ)) = 0 := (Submodule.mem_bot k).1
        (hMσ ▸ map_mem_weightSpace h (map_mem_weightSpace j weylVector_mem_weightSpace))
      rw [LinearMap.mem_ker, WeylModule.mk_eq_smul, map_smul, map_smul, h0, smul_zero]
    have hadd := weylMultiplicity_of_exact hV hjinj hq (LinearMap.exact_map_mkQ_range j)
    have hlt : finrank k (V ⧸ R) < d := by
      have h1 : finrank k (V ⧸ R) + finrank k R = finrank k V :=
        (R.restrictScalars k).finrank_quotient_add_finrank
      have : FiniteDimensional k R :=
        Module.Finite.of_injective (R.subtype.restrictScalars k) R.injective_subtype
      have : Nontrivial R := nontrivial_of_ne (⟨v, ⟨_, hj⟩⟩ : R) 0 fun e0 =>
        hv0 (congrArg Subtype.val e0)
      have h2 : 0 < finrank k R := finrank_pos
      omega
    obtain ⟨r, hr⟩ := ih _ hlt (V ⧸ R) rfl (hV.of_surjective hq) hQ (fun κ hκ => hlayer κ (by
        rw [hadd, weylMultiplicity_weylModule hD]
        have := hQ.weylMultiplicity_nonneg hD (hV.of_surjective hq) κ
        split_ifs <;> omega))
      (R.mkQ ∘ₗ f) (R.liftQ h hRh) fun e0 => hne (LinearMap.ext fun w =>
        LinearMap.congr_fun e0 w)
    exact ⟨r ∘ₗ R.mkQ, hr⟩

end LusztigSpecialisation

end Canon

end
