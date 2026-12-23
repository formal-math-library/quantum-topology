/-
The projective dimension of the diagonal bimodule.
-/
import Canon.Lemmas.RingTheory.RegularQuotientExt.Derivation
import Canon.Lemmas.StatementNotions.GenusOne.ExactTerms
import Canon.Lemmas.StatementNotions.GenusOne.LatticeEndomorphisms
import Mathlib.RingTheory.Flat.Stability

/-!
# The diagonal bimodule of an order

Let `B` be an algebra over the polynomial ring `k[z]` that is the intersection of the endomorphism
rings of projective lattices on finitely many charts, and let the terms of the complex of the charts
be exact. If `B ⊗[k] Bᵐᵒᵖ` has finite global dimension, `B` has finite projective dimension over
`B ⊗[k[z]] Bᵐᵒᵖ`, and it is smaller than over `B ⊗[k] Bᵐᵒᵖ` by the number of the coordinates.

## Main results

* `StatementNotions.GenusOne.hasProjectiveDimensionLT_end`
* `StatementNotions.GenusOne.hasProjectiveDimensionLT_diagonal`
-/

universe u

open CategoryTheory TensorProduct MvPolynomial

attribute [local instance] TensorProduct.Algebra.module

noncomputable section

namespace StatementNotions.GenusOne

variable {k : Type u} [Field k] {σ : Type} [Fintype σ] {B : Type u} [Ring B] [Algebra k B]
  [Algebra (MvPolynomial σ k) B] [IsScalarTower k (MvPolynomial σ k) B]

/-- **The endomorphisms of a bundle on one chart** have derivations along the coordinates, so their
projective dimension as a bimodule over the coordinates is no larger than over the field. -/
theorem hasProjectiveDimensionLT_end [Module.Flat (MvPolynomial σ k) B] {O P : Type u} [CommRing O]
    [Algebra k O] [Algebra (MvPolynomial σ k) O] [IsScalarTower k (MvPolynomial σ k) O]
    [Algebra.FormallySmooth (MvPolynomial σ k) O] [AddCommGroup P] [Module k P] [Module O P]
    [IsScalarTower k O P] [Module.Projective O P] (φ : B →ₐ[k] Module.End O P)
    (hφ : ∀ p : MvPolynomial σ k, φ (algebraMap _ B p) = algebraMap O _ (algebraMap _ O p))
    {X : Type u} [AddCommGroup X] [Module (B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) X] (e : X ≃+ Module.End O P)
    (he : ∀ (a : B) (b : Bᵐᵒᵖ) x, e ((a ⊗ₜ b : B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) • x) =
      φ a * e x * φ b.unop) {m : ℕ}
    (hX : HasProjectiveDimensionLT ((ModuleCat.restrictScalars
      (Algebra.TensorProduct.mapOfCompatibleSMul (MvPolynomial σ k) k k B Bᵐᵒᵖ).toRingHom).obj
        (ModuleCat.of _ X)) (m + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of (B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) X) (m + 1) := by
  classical
  choose D hD hDp using fun i : σ => exists_derivation_end (k := k) (B := O) P i
  refine CentralRegular.hasProjectiveDimensionLT_of_derivation φ
    (fun i => D i ∘ₗ φ.toLinearMap) (fun i a b => ?_) (fun i j => ?_) e he hX
  · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    exact hD i _ _
  · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hφ, hDp, pderiv_X]
    obtain rfl | hij := eq_or_ne i j
    · simp
    · simp [hij]

/-- Endomorphisms that keep a lattice restrict to the endomorphisms of the lattice. -/
theorem exists_addEquiv_end {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V]
    [Module K V] [Module R V] [IsScalarTower R K V] {O : Subalgebra R K} (P : Submodule O V)
    (hO : ∀ u : K, ∃ a ∈ O, a ≠ 0 ∧ a * u ∈ O) (hP : Submodule.span K (P : Set V) = ⊤) {E : Type*}
    [Ring E] [Module E (Module.End K V)] {N : Submodule E (Module.End K V)}
    (hN : ∀ w, w ∈ N ↔ ∀ v ∈ P, w v ∈ P) :
    ∃ r : N ≃+ Module.End O P, ∀ w v, (r w v : V) = w.1 v := by
  let f : N →+ Module.End O P :=
    { toFun := fun w => latticeEndHom P ⟨w.1, (hN w.1).1 w.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf := latticeEndHom_bijective P hO hP
  refine ⟨AddEquiv.ofBijective f ⟨fun w w' h => ?_, fun g => ?_⟩, fun _ _ => rfl⟩
  · have h' := congrArg Subtype.val (hf.1 h)
    exact Subtype.ext h'
  · obtain ⟨w, rfl⟩ := hf.2 g
    exact ⟨⟨w.1, (hN w.1).2 w.2⟩, rfl⟩

/-- **The length of the diagonal bimodule**: an order that is given by projective lattices on
finitely many charts with exact terms has, as a bimodule over `d` central coordinates, a projective
dimension that is smaller by `d` than over the field. -/
theorem hasProjectiveDimensionLT_diagonal {K V : Type u} [Field K] [Algebra (MvPolynomial σ k) K]
    [AddCommGroup V] [Module K V] [Module (MvPolynomial σ k) V]
    [IsScalarTower (MvPolynomial σ k) K V] {ρ : B →ₐ[MvPolynomial σ k] Module.End K V}
    (hρ : Function.Injective ρ) {R : Type u} [CommRing R] [Algebra R K] [Module R V]
    [IsScalarTower R K V] {κ : Type} [Fintype κ] [LinearOrder κ]
    {G : Finset κ → Submodule R (Module.End K V)} (hG : Monotone G) (hex : IsExact G)
    (h₀ : ∀ w, w ∈ G ∅ ↔ w ∈ ρ.range)
    (h : ∀ t, t.Nonempty → ∃ (O : Subalgebra R K) (P : Submodule O V)
      (_ : Algebra (MvPolynomial σ k) O) (_ : IsScalarTower (MvPolynomial σ k) O K),
      Algebra.FormallySmooth (MvPolynomial σ k) O ∧ Module.Flat (MvPolynomial σ k) O ∧
      (∀ u : K, ∃ a ∈ O, a ≠ 0 ∧ a * u ∈ O) ∧ P.FG ∧ Module.Projective O P ∧
      Submodule.span K (P : Set V) = ⊤ ∧ ∀ w, w ∈ G t ↔ ∀ v ∈ P, w v ∈ P) {m n : ℕ}
    (hB : ∀ M : ModuleCat.{u} (B ⊗[k] Bᵐᵒᵖ), HasProjectiveDimensionLT M (m + 1))
    (hn : HasProjectiveDimensionLT (ModuleCat.of (B ⊗[k] Bᵐᵒᵖ) B) (n + Fintype.card σ + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of (B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) B) (n + 1) := by
  classical
  have hsmul : ∀ (O : Subalgebra R K) [Algebra (MvPolynomial σ k) O]
      [IsScalarTower (MvPolynomial σ k) O K] (p : MvPolynomial σ k) (v : V),
      p • v = algebraMap (MvPolynomial σ k) O p • v := fun O _ _ p v => by
    rw [← algebraMap_smul K p v, IsScalarTower.algebraMap_apply (MvPolynomial σ k) O K]
    rfl
  -- the algebra is flat over the polynomial ring
  let GA : Finset κ → Submodule (MvPolynomial σ k) (Module.End K V) := fun t =>
    { (G t).toAddSubmonoid with
      smul_mem' := fun p w hw => by
        obtain rfl | ht := t.eq_empty_or_nonempty
        · obtain ⟨b, rfl⟩ := (h₀ w).1 hw
          exact (h₀ _).2 ⟨p • b, map_smul ρ p b⟩
        · obtain ⟨O, P, _, _, -, -, -, -, -, -, hGP⟩ := h t ht
          refine (hGP _).2 fun v hv => ?_
          rw [LinearMap.smul_apply, hsmul O]
          exact P.smul_mem _ ((hGP w).1 hw v hv) }
  have hflat : Module.Flat (MvPolynomial σ k) (GA ∅) :=
    IsExact.flat (G := GA) (fun _ _ h => hG h) (fun c hc h => hex c hc h) fun t ht => by
      obtain ⟨O, P, _, _, -, hf, hK, hfg, hproj, hspan, hGP⟩ := h t ht
      have := Module.Finite.iff_fg.2 hfg
      have := flat_end O P
      let : Module (MvPolynomial σ k) (Module.End O P) :=
        Module.compHom _ (algebraMap (MvPolynomial σ k) O)
      have : IsScalarTower (MvPolynomial σ k) O (Module.End O P) :=
        ⟨fun p a f => (congrArg (· • f) (Algebra.smul_def p a)).trans (mul_smul _ a f)⟩
      have := Module.Flat.trans (MvPolynomial σ k) O (Module.End O P)
      obtain ⟨r, hr⟩ := exists_addEquiv_end P hK hspan (N := GA t) hGP
      exact Module.Flat.of_linearEquiv (M := Module.End O P) (N := GA t)
        { r with
          map_smul' := fun p w => LinearMap.ext fun v => Subtype.ext
            ((hr _ v).trans ((hsmul O p (w.1 v)).trans (congrArg _ (hr w v).symm))) }
  let i : B →+ GA ∅ :=
    { toFun := fun b => ⟨ρ b, (h₀ _).2 ⟨b, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero ρ)
      map_add' := fun b c => Subtype.ext (map_add ρ b c) }
  have hi : Function.Bijective i := by
    refine ⟨fun b c h => hρ (congrArg Subtype.val h), fun w => ?_⟩
    obtain ⟨b, hb⟩ := (h₀ w.1).1 w.2
    exact ⟨b, Subtype.ext hb⟩
  have : Module.Flat (MvPolynomial σ k) B := Module.Flat.of_linearEquiv (M := GA ∅)
    { AddEquiv.ofBijective i hi with
      map_smul' := fun p b => Subtype.ext (map_smul ρ p b) }
  -- the bimodules
  let φ : B ⊗[MvPolynomial σ k] Bᵐᵒᵖ →ₐ[MvPolynomial σ k]
      Module.End (MvPolynomial σ k) (Module.End K V) :=
    (AlgHom.mulLeftRight (MvPolynomial σ k) (Module.End K V)).comp
      (Algebra.TensorProduct.map ρ (AlgHom.op ρ))
  let : Module (B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) (Module.End K V) := Module.compHom _ φ.toRingHom
  have hφ : ∀ (a : B) (b : Bᵐᵒᵖ) (w : Module.End K V),
      (a ⊗ₜ b : B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) • w = ρ a * w * ρ b.unop := fun a b w =>
    AlgHom.mulLeftRight_apply _ _ _ _ _
  have hmem : ∀ (O : Subalgebra R K) (P : Submodule O V) t,
      (∀ w, w ∈ G t ↔ ∀ v ∈ P, w v ∈ P) → ∀ b, ∀ v ∈ P, ρ b v ∈ P := fun O P t hGP b =>
    (hGP _).1 (hG (Finset.empty_subset t) ((h₀ _).2 ⟨b, rfl⟩))
  have hmul : ∀ t (a b : B), ∀ w ∈ G t, ρ a * w * ρ b ∈ G t := fun t a b w hw => by
    obtain rfl | ht := t.eq_empty_or_nonempty
    · obtain ⟨c, rfl⟩ := (h₀ w).1 hw
      exact (h₀ _).2 ⟨a * c * b, by simp⟩
    · obtain ⟨O, P, _, _, -, -, -, -, -, -, hGP⟩ := h t ht
      exact (hGP _).2 fun v hv => hmem O P t hGP a _ ((hGP w).1 hw _ (hmem O P t hGP b v hv))
  let GE : Finset κ → Submodule (B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) (Module.End K V) := fun t =>
    { (G t).toAddSubmonoid with
      smul_mem' := fun x w hw => by
        induction x with
        | zero =>
          have h0 := zero_smul (B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) w
          exact h0 ▸ (G t).zero_mem
        | add x y hx hy =>
          exact add_smul x y w ▸ (G t).add_mem hx hy
        | tmul a b =>
          rw [hφ]
          exact hmul t a b.unop w hw }
  have hpd : HasProjectiveDimensionLT (ModuleCat.of _ (GE ∅)) (m + 1) :=
    IsExact.hasProjectiveDimensionLT (G := GE) (fun _ _ h => hG h) (fun c hc h => hex c hc h)
      fun t ht => by
        obtain ⟨O, P, _, _, hs, hf, hK, hfg, hproj, hspan, hGP⟩ := h t ht
        obtain ⟨r, hr⟩ := exists_addEquiv_end P hK hspan (N := GE t) hGP
        let : Algebra k O := ((algebraMap (MvPolynomial σ k) O).comp (algebraMap k _)).toAlgebra
        have : IsScalarTower k (MvPolynomial σ k) O := IsScalarTower.of_algebraMap_eq fun _ => rfl
        let : Module k P := Module.compHom _ (algebraMap k O)
        have : IsScalarTower k O P :=
          ⟨fun p a f => (congrArg (· • f) (Algebra.smul_def p a)).trans (mul_smul _ a f)⟩
        have hcomm : ∀ p v, ρ (algebraMap _ B p) v = algebraMap (MvPolynomial σ k) O p • v :=
          fun p v => by rw [ρ.commutes, Module.algebraMap_end_apply, hsmul O]
        let φt : B →ₐ[k] Module.End O P :=
          { toFun := fun b => latticeEndHom P ⟨ρ b, hmem O P t hGP b⟩
            map_one' := LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (map_one ρ) v.1)
            map_mul' := fun b c => LinearMap.ext fun v =>
              Subtype.ext (LinearMap.congr_fun (map_mul ρ b c) v.1)
            map_zero' := LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (map_zero ρ) v.1)
            map_add' := fun b c => LinearMap.ext fun v =>
              Subtype.ext (LinearMap.congr_fun (map_add ρ b c) v.1)
            commutes' := fun c => LinearMap.ext fun v => Subtype.ext (by
              rw [coe_latticeEndHom_apply, IsScalarTower.algebraMap_apply k (MvPolynomial σ k) B,
                hcomm]
              rfl) }
        refine hasProjectiveDimensionLT_end φt (fun p => LinearMap.ext fun v =>
          Subtype.ext (hcomm p v)) r (fun a b x => LinearMap.ext fun v => Subtype.ext ?_) (hB _)
        rw [hr]
        refine (LinearMap.congr_fun (hφ a b x.1) v.1).trans ?_
        exact congrArg (ρ a) (hr x ⟨ρ b.unop v.1, hmem O P t hGP b.unop v.1 v.2⟩).symm
  have hρ' : ∀ (x : B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) (b : B), ρ (x • b) = x • ρ b := fun x b => by
    induction x with
    | zero =>
      exact (congrArg ρ (zero_smul (B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) b)).trans
        ((map_zero ρ).trans (zero_smul (B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) (ρ b)).symm)
    | add x y hx hy => rw [add_smul, map_add, hx, hy, ← add_smul]
    | tmul a c =>
      rw [hφ, TensorProduct.Algebra.smul_def, smul_eq_mul, MulOpposite.smul_eq_mul_unop, map_mul,
        map_mul, mul_assoc]
  have hE : HasProjectiveDimensionLT (ModuleCat.of (B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) B) (m + 1) :=
    hasProjectiveDimensionLT_of_iso (LinearEquiv.toModuleIso (LinearEquiv.ofBijective (M₂ := GE ∅)
      { toFun := i
        map_add' := fun b c => map_add i b c
        map_smul' := fun x b => Subtype.ext (hρ' x b) } hi)).symm _
  let g : ModuleCat.of (B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) (B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) ⟶
      ModuleCat.of (B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) B :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ 1)
  have : Epi g := (ModuleCat.epi_iff_surjective g).2 fun b => ⟨b ⊗ₜ 1, by
    refine (TensorProduct.Algebra.smul_def (R := MvPolynomial σ k) b (1 : Bᵐᵒᵖ) (1 : B)).trans ?_
    rw [one_smul, smul_eq_mul, mul_one]⟩
  let f := Algebra.TensorProduct.mapOfCompatibleSMul (MvPolynomial σ k) k k B Bᵐᵒᵖ
  have hf : ∀ (x : B ⊗[k] Bᵐᵒᵖ) (b : B), x • b = f x • b := fun x b => by
    induction x with
    | zero =>
      exact (zero_smul (B ⊗[k] Bᵐᵒᵖ) b).trans (zero_smul (B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) b).symm
    | add x y hx hy => rw [add_smul, hx, hy, map_add, add_smul]
    | tmul a c => rfl
  let r : ModuleCat.of (B ⊗[k] Bᵐᵒᵖ) B ≃ₗ[B ⊗[k] Bᵐᵒᵖ]
      (ModuleCat.restrictScalars f.toRingHom).obj (ModuleCat.of _ B) :=
    { AddEquiv.refl B with map_smul' := hf }
  have hr := hasProjectiveDimensionLT_of_iso (X := ModuleCat.of (B ⊗[k] Bᵐᵒᵖ) B) r.toModuleIso
    (n + Fintype.card σ + 1)
  exact CentralRegular.hasProjectiveDimensionLT_of_card
    (CentralRegular.isRegularFamily_diagonal k σ B) (CentralRegular.isQuotientBy_diagonal k σ B)
    g hE hr

end StatementNotions.GenusOne
