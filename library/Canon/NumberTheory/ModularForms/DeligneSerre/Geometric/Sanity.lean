import Canon.NumberTheory.ModularForms.DeligneSerre.Geometric
import Canon.AlgebraicGeometry.Group.FiniteFlat.Basic
import Canon.Lemmas.ComplementaryLemmas.Gamma1Datum.LevelTwo
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

universe u

open CategoryTheory
open scoped MonObj

namespace AlgebraicGeometry.Gamma1Datum

variable {R : Type u} [CommRing R] {N : ℕ}

/-- A form of weight `k ≥ 1` vanishes on the zero tangent vector: `f(E, α, 0 · v) = 0`.
Catalogue: nt-def-modular-form-moduli-theoretic-definition. -/
theorem apply_smul_zero_of_mem_modularForms {k : ℕ} (hk : 0 < k)
    {F : ∀ X : Gamma1Datum R N, X.A} (hF : F ∈ modularForms R N k)
    (X : Gamma1Datum R N) (hX : X.IsEllipticTest) : @Eq X.A (F (X.smul 0)) 0 := by
  obtain ⟨-, -, h⟩ := hF
  rw [h X 0 hX, zero_pow hk.ne', zero_mul]

/-- The pointwise product of forms of weights `k` and `l` is a form of weight `k + l`.
Catalogue: nt-def-modular-form-moduli-theoretic-definition. -/
theorem mul_mem_modularForms {k l : ℕ} {F G : ∀ X : Gamma1Datum R N, X.A}
    (hF : F ∈ modularForms R N k) (hG : G ∈ modularForms R N l) :
    (fun X => F X * G X) ∈ modularForms R N (k + l) := by
  obtain ⟨hF0, hF1, hF2⟩ := hF
  obtain ⟨hG0, hG1, hG2⟩ := hG
  show _ ∧ _ ∧ _
  refine ⟨fun X h => ?_, fun X Y f hX hY => ?_, fun X a h => ?_⟩
  · show F X * G X = 0
    rw [hF0 X h, zero_mul]
  · show f.ring (F Y * G Y) = F X * G X
    rw [map_mul, hF1 X Y f hX hY, hG1 X Y f hX hY]
  · show @Eq X.A (F (X.smul a) * G (X.smul a)) (a ^ (k + l) * (F X * G X))
    rw [hF2 X a h, hG2 X a h, pow_add]
    ring

/-- A form holomorphic at infinity is determined on elliptic curves by its extension: if every
rule on the generalized test objects vanishes, the form vanishes on elliptic curves.
Catalogue: nt-def-modular-form-holomorphic-at-the-cusps. -/
theorem IsHolomorphicAtInfinity.eq_zero {k : ℕ} {F : ∀ X : Gamma1Datum R N, X.A}
    (hF : IsHolomorphicAtInfinity k F)
    (h0 : ∀ G ∈ ruleSubmodule k (fun X : Gamma1Datum R N => X.IsLevel ∧ X.MeetsComponents),
      G = 0)
    (X : Gamma1Datum R N) (hX : X.IsEllipticTest) : F X = 0 := by
  obtain ⟨G, hG, hGF⟩ := hF
  rw [← hGF X hX, h0 G hG]
  rfl

/-- Rules on a predicate `P` of weights `k` and `l` multiply to a rule of weight `k + l`. -/
theorem mul_mem_ruleSubmodule {k l : ℕ} {P : Gamma1Datum R N → Prop}
    {F G : ∀ X : Gamma1Datum R N, X.A} (hF : F ∈ ruleSubmodule k P)
    (hG : G ∈ ruleSubmodule l P) : (fun X => F X * G X) ∈ ruleSubmodule (k + l) P := by
  obtain ⟨hF0, hF1, hF2⟩ := hF
  obtain ⟨hG0, hG1, hG2⟩ := hG
  refine ⟨fun X h => ?_, fun X Y f hX hY => ?_, fun X a h => ?_⟩
  · show F X * G X = 0
    rw [hF0 X h, zero_mul]
  · show f.ring (F Y * G Y) = F X * G X
    rw [map_mul, hF1 X Y f hX hY, hG1 X Y f hX hY]
  · show @Eq X.A (F (X.smul a) * G (X.smul a)) (a ^ (k + l) * (F X * G X))
    rw [hF2 X a h, hG2 X a h, pow_add]
    ring

/-- The product of forms holomorphic at infinity of weights `k` and `l` is holomorphic at infinity
of weight `k + l` (the extensions multiply).
Catalogue: nt-def-modular-form-holomorphic-at-the-cusps. -/
theorem IsHolomorphicAtInfinity.mul {k l : ℕ} {F G : ∀ X : Gamma1Datum R N, X.A}
    (hF : IsHolomorphicAtInfinity k F) (hG : IsHolomorphicAtInfinity l G) :
    IsHolomorphicAtInfinity (k + l) fun X => F X * G X := by
  obtain ⟨F', hF', hFF⟩ := hF
  obtain ⟨G', hG', hGG⟩ := hG
  exact ⟨_, mul_mem_ruleSubmodule hF' hG', fun X hX => by
    show F' X * G' X = F X * G X
    rw [hFF X hX, hGG X hX]⟩

/-- Forms holomorphic at infinity of weight `k` are closed under addition.
Catalogue: nt-def-modular-form-holomorphic-at-the-cusps. -/
theorem IsHolomorphicAtInfinity.add {k : ℕ} {F G : ∀ X : Gamma1Datum R N, X.A}
    (hF : IsHolomorphicAtInfinity k F) (hG : IsHolomorphicAtInfinity k G) :
    IsHolomorphicAtInfinity k (F + G) := by
  obtain ⟨F', hF', hFF⟩ := hF
  obtain ⟨G', hG', hGG⟩ := hG
  exact ⟨F' + G', add_mem hF' hG', fun X hX => by
    rw [Pi.add_apply, Pi.add_apply, hFF X hX, hGG X hX]⟩

/-- Forms holomorphic at infinity of weight `k` are closed under scalars from `R`.
Catalogue: nt-def-modular-form-holomorphic-at-the-cusps. -/
theorem IsHolomorphicAtInfinity.smul {k : ℕ} {F : ∀ X : Gamma1Datum R N, X.A}
    (hF : IsHolomorphicAtInfinity k F) (c : R) : IsHolomorphicAtInfinity k (c • F) := by
  obtain ⟨F', hF', hFF⟩ := hF
  exact ⟨c • F', Submodule.smul_mem _ c hF', fun X hX => by
    rw [Pi.smul_apply, Pi.smul_apply, hFF X hX]⟩

/-- Degenerate case: the zero form is holomorphic at infinity in every weight.
Catalogue: nt-def-modular-form-holomorphic-at-the-cusps. -/
theorem isHolomorphicAtInfinity_zero (k : ℕ) :
    IsHolomorphicAtInfinity (R := R) (N := N) k 0 :=
  ⟨0, zero_mem _, fun _ _ => rfl⟩

/-- A cusp form is holomorphic at infinity.
Catalogue: nt-def-cusp-form-moduli-theoretic-definition. -/
theorem IsCuspForm.isHolomorphicAtInfinity {k : ℕ} {F : ∀ X : Gamma1Datum R N, X.A}
    (hF : IsCuspForm k F) : IsHolomorphicAtInfinity k F := by
  obtain ⟨G, hG, h1, -⟩ := hF
  exact ⟨G, hG, h1⟩

/-- If the only extension rule vanishing at the degenerate geometric points is zero, every cusp
form vanishes on elliptic curves: the vanishing at the cusps is part of the notion.
Catalogue: nt-def-cusp-form-moduli-theoretic-definition. -/
theorem IsCuspForm.eq_zero {k : ℕ} {F : ∀ X : Gamma1Datum R N, X.A} (hF : IsCuspForm k F)
    (h0 : ∀ G ∈ ruleSubmodule k (fun X : Gamma1Datum R N => X.IsLevel ∧ X.MeetsComponents),
      (∀ X (h : IsField X.A), (letI := h.toField; IsAlgClosed X.A) →
        ¬ IsIso X.C.incl.left → G X = 0) → G = 0)
    (X : Gamma1Datum R N) (hX : X.IsEllipticTest) : F X = 0 := by
  obtain ⟨G, hG, hGF, hdeg⟩ := hF
  rw [← hGF X hX, h0 G hG hdeg]
  rfl

/-- A cusp form of weight `k` times a form holomorphic at infinity of weight `l` is a cusp form of
weight `k + l`.
Catalogue: nt-def-cusp-form-moduli-theoretic-definition. -/
theorem IsCuspForm.mul {k l : ℕ} {F G : ∀ X : Gamma1Datum R N, X.A}
    (hF : IsCuspForm k F) (hG : IsHolomorphicAtInfinity l G) :
    IsCuspForm (k + l) fun X => F X * G X := by
  obtain ⟨F', hF', hFF, hF0⟩ := hF
  obtain ⟨G', hG', hGG⟩ := hG
  refine ⟨_, mul_mem_ruleSubmodule hF' hG', fun X hX => ?_, fun X h hK hC => ?_⟩
  · show F' X * G' X = F X * G X
    rw [hFF X hX, hGG X hX]
  · show F' X * G' X = 0
    rw [hF0 X h hK hC, zero_mul]

/-- Cusp forms of weight `k` are closed under addition (the extensions add).
Catalogue: nt-def-cusp-form-moduli-theoretic-definition. -/
theorem IsCuspForm.add {k : ℕ} {F G : ∀ X : Gamma1Datum R N, X.A}
    (hF : IsCuspForm k F) (hG : IsCuspForm k G) : IsCuspForm k (F + G) := by
  obtain ⟨F', hF', hFF, hF0⟩ := hF
  obtain ⟨G', hG', hGG, hG0⟩ := hG
  refine ⟨F' + G', add_mem hF' hG', fun X hX => ?_, fun X h hK hC => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, hFF X hX, hGG X hX]
  · rw [Pi.add_apply, hF0 X h hK hC, hG0 X h hK hC, add_zero]

/-- Degenerate case: the zero form is a cusp form in every weight.
Catalogue: nt-def-cusp-form-moduli-theoretic-definition. -/
theorem isCuspForm_zero (k : ℕ) : IsCuspForm (R := R) (N := N) k 0 :=
  ⟨0, zero_mem _, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- `S_k^K` consists of forms of weight `k`.
Catalogue: nt-def-space-of-cusp-forms. -/
theorem cuspForms_le_modularForms (K : Type u) [Field K] (N k : ℕ) :
    cuspForms K N k ≤ modularForms K N k := fun _ hF => hF.1

/-- Every element of `S_k^K` is parabolic.
Catalogue: nt-def-space-of-cusp-forms. -/
theorem isCuspForm_of_mem_cuspForms {K : Type u} [Field K] {k : ℕ}
    {F : ∀ X : Gamma1Datum K N, X.A} (hF : F ∈ cuspForms K N k) : IsCuspForm k F := hF.2

/-- `S_k^K · M_l ⊆ S_{k+l}^K` for forms in `M_l` holomorphic at infinity.
Catalogue: nt-def-space-of-cusp-forms. -/
theorem mul_mem_cuspForms {K : Type u} [Field K] {k l : ℕ} {F G : ∀ X : Gamma1Datum K N, X.A}
    (hF : F ∈ cuspForms K N k) (hG : G ∈ modularForms K N l)
    (hG' : IsHolomorphicAtInfinity l G) :
    (fun X => F X * G X) ∈ cuspForms K N (k + l) :=
  ⟨mul_mem_ruleSubmodule hF.1 hG, hF.2.mul hG'⟩

/-- Degenerate case: a cusp form of weight `k ≥ 1` vanishes on the zero tangent vector,
`f(E, α, 0 · v) = 0`.
Catalogue: nt-def-space-of-cusp-forms. -/
theorem apply_smul_zero_of_mem_cuspForms {K : Type u} [Field K] {k : ℕ} (hk : 0 < k)
    {F : ∀ X : Gamma1Datum K N, X.A} (hF : F ∈ cuspForms K N k)
    (X : Gamma1Datum K N) (hX : X.IsEllipticTest) : @Eq X.A (F (X.smul 0)) 0 :=
  apply_smul_zero_of_mem_modularForms hk hF.1 X hX

/-- `R_1` is the identity.
Catalogue: nt-def-diamond-operator. -/
theorem diamond_one [NeZero N] (F : ∀ X : Gamma1Datum R N, X.A) : diamond 1 F = F := by
  funext X
  have hpow : (powMonoidHom ((1 : (ZMod N)ˣ) : ZMod N).val : Multiplicative (ZMod N) →* _) =
      MonoidHom.id _ := by
    refine MonoidHom.ext fun g => ?_
    rw [powMonoidHom_apply, MonoidHom.id_apply, ← ofAdd_toAdd g, ← ofAdd_nsmul, nsmul_eq_mul,
      ZMod.natCast_zmod_val, Units.val_one, one_mul]
  have hid : (Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainAlgHom X.A X.A
      (powMonoidHom ((1 : (ZMod N)ˣ) : ZMod N).val :
        Multiplicative (ZMod N) →* _)).toRingHom)).asOver (Spec (.of X.A)) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    rw [hpow, MonoidAlgebra.mapDomainAlgHom_id]
    exact Spec.map_id _
  have hX : X.twist ((1 : (ZMod N)ˣ) : ZMod N).val = X := by
    simp only [twist, hid, Category.id_comp]
  exact eq_of_heq (congr_arg_heq F hX)

/-- `[val (d e)] = [val e] ∘ [val d]` on `ℤ/N`. -/
theorem powMonoidHom_val_mul [NeZero N] (d e : (ZMod N)ˣ) :
    (powMonoidHom ((d * e : (ZMod N)ˣ) : ZMod N).val : Multiplicative (ZMod N) →* _) =
      (powMonoidHom ((e : ZMod N).val)).comp (powMonoidHom ((d : ZMod N).val)) := by
  refine MonoidHom.ext fun g => ?_
  rw [MonoidHom.comp_apply, powMonoidHom_apply, powMonoidHom_apply, powMonoidHom_apply,
    ← pow_mul, ← ofAdd_toAdd g, ← ofAdd_nsmul, ← ofAdd_nsmul, nsmul_eq_mul, nsmul_eq_mul,
    ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    Units.val_mul]

/-- `R_{de} = R_d ∘ R_e`.
Catalogue: nt-def-diamond-operator. -/
theorem diamond_mul [NeZero N] (d e : (ZMod N)ˣ) :
    diamond (R := R) (d * e) = diamond d ∘ₗ diamond e := by
  refine LinearMap.ext fun F => funext fun X => ?_
  have hcomp : (Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainAlgHom X.A X.A
      (powMonoidHom ((d * e : (ZMod N)ˣ) : ZMod N).val :
        Multiplicative (ZMod N) →* _)).toRingHom)).asOver (Spec (.of X.A)) =
      (Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainAlgHom X.A X.A
        (powMonoidHom ((e : ZMod N).val) : Multiplicative (ZMod N) →* _)).toRingHom)).asOver
          (Spec (.of X.A)) ≫
      (Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainAlgHom X.A X.A
        (powMonoidHom ((d : ZMod N).val) : Multiplicative (ZMod N) →* _)).toRingHom)).asOver
          (Spec (.of X.A)) := by
    apply Over.OverMorphism.ext
    rw [powMonoidHom_val_mul, MonoidAlgebra.mapDomainAlgHom_comp]
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    rfl
  have hX : X.twist ((d * e : (ZMod N)ˣ) : ZMod N).val =
      (X.twist (d : ZMod N).val).twist (e : ZMod N).val := by
    simp only [twist, hcomp, Category.assoc]
  exact eq_of_heq (congr_arg_heq F hX)

/-- In the convolution monoid of `A[ℤ/N]`, `id ^ n` is `g ↦ gⁿ`. -/
theorem convPow_id_eq_mapDomainAlgHom (A : Type u) [CommRing A] (n : ℕ) :
    (WithConv.toConv (AlgHom.id A (MonoidAlgebra A (Multiplicative (ZMod N))))) ^ n =
      WithConv.toConv (MonoidAlgebra.mapDomainAlgHom A A
        (powMonoidHom n : Multiplicative (ZMod N) →* _)) := by
  induction n with
  | zero =>
    refine WithConv.ofConv_injective
      (MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _))
    simp only [pow_zero, AlgHom.convOne_apply, MonoidAlgebra.isGroupLikeElem_single_one,
      IsGroupLikeElem.counit_eq_one, MonoidAlgebra.coe_algebraMap, Algebra.algebraMap_self,
      RingHom.coe_id, Function.comp_apply, id_eq, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single, powMonoidHom_apply]
  | succ n ih =>
    refine WithConv.ofConv_injective
      (MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _))
    rw [pow_succ, AlgHom.convMul_apply, ih, MonoidAlgebra.comul_single]
    simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply,
      Algebra.TensorProduct.lift_tmul, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single, powMonoidHom_apply, AlgHom.coe_id, id_eq,
      MonoidAlgebra.single_mul_single, mul_one, pow_succ]

/-- The map `[n] : μ_N → μ_N` used by `twist` is `𝟙 ^ n` in the group `Hom(μ_N, μ_N)`. -/
theorem twistHom_eq_pow (A : Type u) [CommRing A] (n : ℕ) :
    (Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainAlgHom A A
      (powMonoidHom n : Multiplicative (ZMod N) →* _)).toRingHom)).asOver (Spec (.of A)) =
      𝟙 ((Spec (.of (MonoidAlgebra A (Multiplicative (ZMod N))))).asOver (Spec (.of A))) ^ n := by
  have h1 : 𝟙 ((Spec (.of (MonoidAlgebra A (Multiplicative (ZMod N))))).asOver (Spec (.of A))) =
      Spec.mapMulEquiv (WithConv.toConv (AlgHom.id A _)) := by
    apply Over.OverMorphism.ext
    exact Spec.map_id _ |>.symm
  rw [h1, ← map_pow, convPow_id_eq_mapDomainAlgHom]
  rfl

/-- For a homomorphism `α`, `(f|R_d)(E, α) = f(E, αᵈ)`, the power in the group `Hom(μ_N, C^sm)`.
Catalogue: nt-def-diamond-operator. -/
theorem diamond_apply_of_isMonHom (d : (ZMod N)ˣ) (F : ∀ X : Gamma1Datum R N, X.A)
    (X : Gamma1Datum R N) [IsMonHom X.α] :
    diamond d F X = F { X with α := X.α ^ (d : ZMod N).val } := by
  have hX : X.twist (d : ZMod N).val = { X with α := X.α ^ (d : ZMod N).val } := by
    simp only [twist, twistHom_eq_pow, MonObj.pow_comp, Category.id_comp]
  exact eq_of_heq (congr_arg_heq F hX)

/-- A form of type `(k, ε)` satisfies `f|R_d = ε(d) f`.
Catalogue: nt-def-modular-form-with-nebentypus-moduli-theoretic-definition. -/
theorem diamond_eq_of_mem_modularFormsOfType {k : ℕ} {ε : (ZMod N)ˣ →* Rˣ}
    {F : ∀ X : Gamma1Datum R N, X.A} (hF : F ∈ modularFormsOfType k ε) (d : (ZMod N)ˣ) :
    diamond d F = (ε d : R) • F := by
  have h := (Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hF).2 d
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h
  simpa only [LinearMap.smul_apply, LinearMap.id_coe, id_eq] using h

/-- Forms of type `(k, 1)` are fixed by every diamond operator.
Catalogue: nt-def-modular-form-with-nebentypus-moduli-theoretic-definition. -/
theorem diamond_eq_self_of_mem_modularFormsOfType_one {k : ℕ} {F : ∀ X : Gamma1Datum R N, X.A}
    (hF : F ∈ modularFormsOfType k (1 : (ZMod N)ˣ →* Rˣ)) (d : (ZMod N)ˣ) :
    diamond d F = F := by
  simpa only [MonoidHom.one_apply, Units.val_one, one_smul] using
    diamond_eq_of_mem_modularFormsOfType hF d

/-- Forms of types `(k, ε)` and `(l, ε')` multiply to a form of type `(k + l, ε ε')`.
Catalogue: nt-def-modular-form-with-nebentypus-moduli-theoretic-definition. -/
theorem mul_mem_modularFormsOfType {k l : ℕ} {ε ε' : (ZMod N)ˣ →* Rˣ}
    {F G : ∀ X : Gamma1Datum R N, X.A} (hF : F ∈ modularFormsOfType k ε)
    (hG : G ∈ modularFormsOfType l ε') :
    (fun X => F X * G X) ∈ modularFormsOfType (k + l) (ε * ε') := by
  have hdF := fun d => (Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hF).2 d
  have hdG := fun d => (Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hG).2 d
  refine Submodule.mem_inf.2 ⟨mul_mem_ruleSubmodule (Submodule.mem_inf.1 hF).1
    (Submodule.mem_inf.1 hG).1, (Submodule.mem_iInf _).2 fun d => ?_⟩
  have h1 := hdF d
  have h2 := hdG d
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h1 h2 ⊢
  funext X
  have e1 := congr_fun h1 X
  have e2 := congr_fun h2 X
  change F _ = _ at e1
  change G _ = _ at e2
  change F (X.twist _) * G (X.twist _) = _
  rw [e1, e2]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, MonoidHom.mul_apply,
    Units.val_mul, smul_mul_smul_comm]

/-- Degenerate case `N = 1`: every form of level one has type `(k, ε)`.
Catalogue: nt-def-modular-form-with-nebentypus-moduli-theoretic-definition. -/
theorem modularFormsOfType_one_level (k : ℕ) (ε : (ZMod 1)ˣ →* Rˣ) :
    modularFormsOfType k ε = modularForms R 1 k := by
  refine le_antisymm inf_le_left fun F hF => Submodule.mem_inf.2 ⟨hF, ?_⟩
  refine (Submodule.mem_iInf _).2 fun d => ?_
  rw [Subsingleton.elim d 1, map_one, Units.val_one, one_smul, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  exact diamond_one F

noncomputable section Degenerate

open Limits MonoidalCategory CartesianMonoidalCategory

/-- A scheme over `Spec 0 = ∅` is empty, so any two morphisms out of it agree. -/
theorem hom_ext_of_punit {T Y : Scheme.{u}} (t : T ⟶ Spec (.of PUnit.{u + 1})) (f g : T ⟶ Y) :
    f = g := by
  have : IsEmpty T := ⟨fun x => isEmptyElim (t.base x)⟩
  exact isInitialOfIsEmpty.hom_ext _ _

/-- Over `Spec 0 = ∅` any two morphisms agree (both sources are empty). -/
theorem hom_ext_punit {X Y : Over (Spec (.of PUnit.{u + 1}))} (f g : X ⟶ Y) : f = g := by
  have : IsEmpty X.left := ⟨fun x => isEmptyElim (X.hom.base x)⟩
  exact Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)

/-- The degenerate generalized elliptic curve over the zero ring: `C = C^sm = Spec 0 = ∅`. -/
def degenerateCurve : GeneralizedEllipticCurve (.of PUnit.{u + 1}) where
  curve := 𝟙_ _
  smoothLocus := 𝟙_ _
  incl := 𝟙 _
  isProper := inferInstanceAs (IsProper (𝟙 _))
  flat := inferInstanceAs (Flat (𝟙 _))
  locallyOfFinitePresentation := inferInstanceAs (LocallyOfFinitePresentation (𝟙 _))
  isOpenImmersion := inferInstanceAs (IsOpenImmersion (𝟙 (Spec (.of PUnit.{u + 1}))))
  geometricallyConnected := ⟨fun _ _ y _ _ _ _ =>
    isEmptyElim (y.base (Nonempty.some inferInstance))⟩
  smooth := ⟨fun x => isEmptyElim (α := Spec (.of PUnit.{u + 1})) x⟩
  le_opensRange _ _ _ := fun x _ => isEmptyElim (α := Spec (.of PUnit.{u + 1})) x
  smul_incl := hom_ext_punit _ _
  fibre _ _ _ s := isEmptyElim (s.base (Nonempty.some inferInstance))

/-- The degenerate test datum: `A = 0`, the empty curve, `α` and `v` the unique maps to `∅`. -/
def degenerate : Gamma1Datum.{u} PUnit.{u + 1} 0 where
  A := PUnit
  C := degenerateCurve
  α := toUnit _
  v := toUnit _

/-- The identity morphism of the degenerate test datum. -/
def degenerateHom : Hom degenerate.{u} degenerate.{u} where
  ring := AlgHom.id _ _
  map := 𝟙 _
  smoothMap := 𝟙 _
  isPullback := by
    have : IsEmpty degenerate.{u}.C.curve.left := inferInstanceAs (IsEmpty (Spec (.of PUnit)))
    have : IsEmpty (Spec (.of degenerate.{u}.A)) := inferInstanceAs (IsEmpty (Spec (.of PUnit)))
    exact IsPullback.of_horiz_isIso ⟨isInitialOfIsEmpty.hom_ext _ _⟩
  incl_comp := rfl
  one_comp := hom_ext_of_punit (𝟙 (Spec (.of PUnit.{u + 1}))) _ _
  mul_comp {_ t _} _ _ _ _ _ _ := hom_ext_of_punit t _ _
  α_comp := hom_ext_of_punit (degenerate.α.left ≫ degenerate.C.smoothLocus.hom) _ _
  v_comp := hom_ext_of_punit (degenerate.v.left ≫ degenerate.C.smoothLocus.hom) _ _

end Degenerate

end AlgebraicGeometry.Gamma1Datum

namespace AlgebraicGeometry.Gamma1Datum

open MonoidalCategory Limits
open scoped TensorProduct

section MuAgreement

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- `S ⊗[R] R[G] → S[G]` (`MonoidAlgebra.scalarTensorEquiv`) is a map of `S`-bialgebras. -/
noncomputable def scalarTensorBialgHom (G : Type) [CommGroup G] :
    S ⊗[R] MonoidAlgebra R G →ₐc[S] MonoidAlgebra S G :=
  .ofAlgHom (MonoidAlgebra.scalarTensorEquiv R S).toAlgHom
    (by
      refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) ?_
      refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
      simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom,
        Function.comp_apply, Algebra.TensorProduct.includeRight_apply,
        MonoidAlgebra.scalarTensorEquiv_tmul, MonoidAlgebra.mapAlgHom_single, map_one,
        one_smul, Bialgebra.counitAlgHom_apply, MonoidAlgebra.isGroupLikeElem_single_one,
        IsGroupLikeElem.counit_eq_one, Bialgebra.counitAlgHom_comp_includeRight])
    (by
      refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) ?_
      refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
      simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
        Algebra.TensorProduct.includeRight_apply, Bialgebra.comulAlgHom_apply,
        TensorProduct.comul_tmul, CommSemiring.comul_apply,
        MonoidAlgebra.isGroupLikeElem_single_one, IsGroupLikeElem.comul_eq_tmul_self,
        TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
        Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
        MonoidAlgebra.scalarTensorEquiv_tmul, MonoidAlgebra.mapAlgHom_single,
        map_one, one_smul])

variable (N : ℕ)

/-- `Spec` of `S ⊗[R] R[ℤ/N] → S[ℤ/N]` is a homomorphism of monoid objects over `Spec S`. -/
theorem isMonHom_spec_scalarTensor :
    IsMonHom ((Spec.map (CommRingCat.ofHom (MonoidAlgebra.scalarTensorEquiv R S
      (M := Multiplicative (ZMod N))).toAlgHom.toRingHom)).asOver (Spec (.of S))) :=
  inferInstanceAs (IsMonHom ((bialgSpec (.of S)).map (CommBialgCat.ofHom
    (scalarTensorBialgHom (R := R) (S := S) (Multiplicative (ZMod N)))).op).hom)

/-- `Spec S[ℤ/N] ≅ Spec (S ⊗[R] R[ℤ/N])` over `Spec S`. -/
noncomputable def scalarTensorIso :
    (Spec (.of (MonoidAlgebra S (Multiplicative (ZMod N))))).asOver (Spec (.of S)) ≅
      (Spec (.of (S ⊗[R] MonoidAlgebra R (Multiplicative (ZMod N))))).asOver (Spec (.of S)) where
  hom := (Spec.map (CommRingCat.ofHom (MonoidAlgebra.scalarTensorEquiv R S
      (M := Multiplicative (ZMod N))).toAlgHom.toRingHom)).asOver (Spec (.of S))
  inv := (Spec.map (CommRingCat.ofHom (MonoidAlgebra.scalarTensorEquiv R S
      (M := Multiplicative (ZMod N))).symm.toAlgHom.toRingHom)).asOver (Spec (.of S))
  hom_inv_id := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.id_left]
    change Spec.map _ ≫ Spec.map _ = 𝟙 (Spec _)
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext
      (RingHom.ext (MonoidAlgebra.scalarTensorEquiv R S).apply_symm_apply)
  inv_hom_id := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.id_left]
    change Spec.map _ ≫ Spec.map _ = 𝟙 (Spec _)
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext
      (RingHom.ext (MonoidAlgebra.scalarTensorEquiv R S).symm_apply_apply)

/-- `scalarTensorIso` is an isomorphism of monoid objects. -/
instance isMonHom_scalarTensorIso_hom : IsMonHom (scalarTensorIso (R := R) (S := S) N).hom :=
  isMonHom_spec_scalarTensor N

/-- The pullback of `Spec R[ℤ/N]` along `Spec S → Spec R` is `Spec (S ⊗[R] R[ℤ/N])` over
`Spec S` (Mathlib's `pullbackSpecIso'`). -/
noncomputable def pullbackTensorIso :
    (pullback (Spec (.of (MonoidAlgebra R (Multiplicative (ZMod N)))) ↘ Spec (.of R))
      (Spec (.of S) ↘ Spec (.of R))).asOver (Spec (.of S)) ≅
      (Spec (.of (S ⊗[R] MonoidAlgebra R (Multiplicative (ZMod N))))).asOver (Spec (.of S)) :=
  Over.isoMk (pullbackSymmetry .. ≪≫ pullbackSpecIso' R S _)
    (comp_over (pullbackSymmetry .. ≪≫ pullbackSpecIso' R S _).hom (Spec (.of S)))

/-- `pullbackTensorIso` is an isomorphism of monoid objects. -/
instance isMonHom_pullbackTensorIso_hom : IsMonHom (pullbackTensorIso (R := R) (S := S) N).hom :=
  inferInstanceAs (IsMonHom ((pullbackSymmetry .. ≪≫ pullbackSpecIso' R S
    (MonoidAlgebra R (Multiplicative (ZMod N)))).hom.asOver (Spec (.of S))))

/-- `Spec S[ℤ/N]` is the pullback of `Spec R[ℤ/N]` along `f = Spec (R → S)`. -/
noncomputable def muPullbackIso {f : Spec (.of S) ⟶ Spec (.of R)}
    (hf : Spec (.of S) ↘ Spec (.of R) = f) :
    (Spec (.of (MonoidAlgebra S (Multiplicative (ZMod N))))).asOver (Spec (.of S)) ≅
      ((Over.pullback f).mapCommGrp.obj
        ⟨(Spec (.of (MonoidAlgebra R (Multiplicative (ZMod N))))).asOver (Spec (.of R))⟩).X :=
  scalarTensorIso N ≪≫ (pullbackTensorIso N).symm ≪≫ eqToIso (by subst hf; rfl)

/-- `muPullbackIso` is an isomorphism of group objects. -/
theorem isMonHom_muPullbackIso {f : Spec (.of S) ⟶ Spec (.of R)}
    (hf : Spec (.of S) ↘ Spec (.of R) = f) : IsMonHom (muPullbackIso N hf).hom := by
  subst hf
  exact inferInstanceAs (IsMonHom ((scalarTensorIso N).hom ≫ (pullbackTensorIso N).inv ≫ 𝟙 _))

/-- The `μ_N = Spec A[ℤ/N]` of `Gamma1Datum` is `GroupScheme.mu (Spec A) N` (its base change
along `Spec A ≅ Spec Γ(Spec A, ⊤)`); `isMonHom_muIso_hom` makes it an isomorphism of groups.
Catalogue: nt-def-modular-form-moduli-theoretic-definition. -/
noncomputable def muIso (A : Type u) [CommRing A] (N : ℕ) :
    (Spec (.of (MonoidAlgebra A (Multiplicative (ZMod N))))).asOver (Spec (.of A)) ≅
      (GroupScheme.mu (Spec (.of A)) N).X :=
  letI : Algebra Γ(Spec (.of A), ⊤) A := (Scheme.ΓSpecIso (.of A)).hom.hom.toAlgebra
  muPullbackIso (R := Γ(Spec (.of A), ⊤)) N (SpecMap_ΓSpecIso_hom (.of A))

/-- `muIso` is an isomorphism of group objects of `Over (Spec A)`.
Catalogue: nt-def-modular-form-moduli-theoretic-definition. -/
instance isMonHom_muIso_hom (A : Type u) [CommRing A] (N : ℕ) : IsMonHom (muIso A N).hom :=
  letI : Algebra Γ(Spec (.of A), ⊤) A := (Scheme.ΓSpecIso (.of A)).hom.hom.toAlgebra
  isMonHom_muPullbackIso (R := Γ(Spec (.of A), ⊤)) N (SpecMap_ΓSpecIso_hom (.of A))

end MuAgreement

end AlgebraicGeometry.Gamma1Datum

namespace AlgebraicGeometry.GeneralizedEllipticCurve

open Limits MonoidalCategory

variable {A : Type u} [CommRing A] {C C' : GeneralizedEllipticCurve (.of A)}

/-- The identity of `C^sm` is an isogeny of degree `1` (its kernel is the unit point).
Catalogue: nt-def-hecke-operator. -/
theorem isIsogenyOfDegree_one_id (C : GeneralizedEllipticCurve (.of A)) :
    IsIsogenyOfDegree 1 (𝟙 C.smoothLocus) := by
  refine ⟨inferInstance, ?_, ?_, fun K _ _ s => ?_⟩
  · rw [Over.id_left]; infer_instance
  · rw [Over.id_left]; infer_instance
  · simp only [Category.comp_id]
    exact Nat.card_unique

/-- An isogeny has one degree, over a nonzero ring. In particular the identity is not an isogeny of
degree `p ≠ 1`.
Catalogue: nt-def-hecke-operator. -/
theorem IsIsogenyOfDegree.unique [Nontrivial A] {φ : C.smoothLocus ⟶ C'.smoothLocus} {p q : ℕ}
    (hp : IsIsogenyOfDegree p φ) (hq : IsIsogenyOfDegree q φ) : p = q := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  let s : Spec (.of (AlgebraicClosure (A ⧸ m))) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (AlgebraicClosure (A ⧸ m))))
  exact (hp.2.2.2 _ s).symm.trans (hq.2.2.2 _ s)

/-- An isogeny of degree one is an isomorphism.
Catalogue: nt-def-hecke-operator. -/
theorem IsIsogenyOfDegree.isIso {φ : C.smoothLocus ⟶ C'.smoothLocus}
    (h : IsIsogenyOfDegree 1 φ) : IsIso φ := by
  obtain ⟨_, _, _, h1⟩ := h
  have hinj (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of A))
      (x y : Over.mk s ⟶ C.smoothLocus) (hxy : x ≫ φ = y ≫ φ) : x = y := by
    have := (Nat.card_eq_one_iff_unique.1 (h1 K s)).1
    have h2 : (x / y) ≫ φ = 1 := by rw [GrpObj.div_comp, hxy, div_self']
    exact div_eq_one.1 (congrArg Subtype.val (Subsingleton.elim
      (⟨x / y, h2⟩ : {x : Over.mk s ⟶ C.smoothLocus // x ≫ φ = 1}) ⟨1, MonObj.one_comp φ⟩))
  have hinj' (K : Type u) [Field K] :
      Function.Injective fun g : Spec (.of K) ⟶ C.smoothLocus.left => g ≫ φ.left := by
    intro g₁ g₂ hg
    let e : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    have : Flat e := by
      rw [Flat.SpecMap_iff]
      exact RingHom.flat_algebraMap_iff.2 inferInstance
    have : Surjective e := inferInstance
    have := Flat.epi_of_flat_of_surjective e
    rw [← cancel_epi e]
    have hs (g : Spec (.of K) ⟶ C.smoothLocus.left) :
        g ≫ C.smoothLocus.hom = (g ≫ φ.left) ≫ C'.smoothLocus.hom := by
      rw [Category.assoc, Over.w]
    have hg' : g₂ ≫ C.smoothLocus.hom = g₁ ≫ C.smoothLocus.hom :=
      (hs g₂).trans ((congrArg (· ≫ C'.smoothLocus.hom) hg.symm).trans (hs g₁).symm)
    let x : Over.mk (e ≫ g₁ ≫ C.smoothLocus.hom) ⟶ C.smoothLocus := Over.homMk (e ≫ g₁)
    let y : Over.mk (e ≫ g₁ ≫ C.smoothLocus.hom) ⟶ C.smoothLocus :=
      Over.homMk (e ≫ g₂) ((Category.assoc _ _ _).trans (congrArg (e ≫ ·) hg'))
    exact congrArg (fun f => f.left) (hinj (AlgebraicClosure K) _ x y
      (Over.OverMorphism.ext ((Category.assoc _ _ _).trans
        ((congrArg (e ≫ ·) hg).trans (Category.assoc _ _ _).symm))))
  have hu : UniversallyInjective φ.left := ((tfae_universallyInjective φ.left).out 0 1).2 hinj'
  have h3 : IsIso (pullback.diagonal φ.left) :=
    (isIso_iff_isOpenImmersion_and_surjective _).2
      ⟨inferInstance, (UniversallyInjective.iff_diagonal φ.left).1 hu⟩
  have : Mono φ.left := (pullback.isIso_diagonal_iff φ.left).1 h3
  have : IsIso φ.left := (isIso_iff_isOpenImmersion_and_surjective _).2
    ⟨IsOpenImmersion.of_flat_of_mono φ.left, inferInstance⟩
  exact Over.isoMk (asIso φ.left) |>.isIso_hom

end AlgebraicGeometry.GeneralizedEllipticCurve

namespace AlgebraicGeometry.Gamma1Datum

open Limits MonoidalCategory

variable {R : Type u} [CommRing R] {N : ℕ}

/-- `0|T_p = 0`.
Catalogue: nt-def-hecke-operator. -/
theorem isHeckeT_zero {p : ℕ} (hp : (p : R) ∈ nonZeroDivisors R) :
    IsHeckeT (R := R) (N := N) p 0 0 := by
  refine ⟨hp, fun X _ _ J _ C' φ _ _ => ?_⟩
  rw [Pi.zero_apply, mul_zero]
  exact (Finset.sum_eq_zero fun _ _ => rfl).symm

/-- `(c F)|T_p = c (F|T_p)`: the relation is compatible with scalars `c ∈ R`.
Catalogue: nt-def-hecke-operator. -/
theorem IsHeckeT.smul {p : ℕ} {F G : ∀ X : Gamma1Datum R N, X.A} (h : IsHeckeT p F G) (c : R) :
    IsHeckeT p (c • F) (c • G) := by
  refine ⟨h.1, fun X hp hX J _ C' φ hφ hJ => ?_⟩
  rw [Pi.smul_apply, mul_smul_comm, h.2 X hp hX J C' φ hφ hJ, Finset.smul_sum]
  rfl

/-- `(F + F')|T_p = F|T_p + F'|T_p`.
Catalogue: nt-def-hecke-operator. -/
theorem IsHeckeT.add {p : ℕ} {F F' G G' : ∀ X : Gamma1Datum R N, X.A} (h : IsHeckeT p F G)
    (h' : IsHeckeT p F' G') : IsHeckeT p (F + F') (G + G') := by
  refine ⟨h.1, fun X hp hX J _ C' φ hφ hJ => ?_⟩
  rw [Pi.add_apply, mul_add, h.2 X hp hX J C' φ hφ hJ, h'.2 X hp hX J C' φ hφ hJ,
    ← Finset.sum_add_distrib]
  rfl

/-- Where `p = 0`, nothing is `F|T_p`: the formula has no meaning there.
Catalogue: nt-def-hecke-operator. -/
theorem not_isHeckeT_of_natCast_eq_zero [Nontrivial R] {p : ℕ} (hp : (p : R) = 0)
    (F G : ∀ X : Gamma1Datum R N, X.A) : ¬ IsHeckeT p F G := fun h =>
  zero_notMem_nonZeroDivisors (hp ▸ h.1)

/-- `F` determines `F|T_p` on every elliptic curve that has the isogenies of degree `p`.
Catalogue: nt-def-hecke-operator. -/
theorem IsHeckeT.apply_eq {p : ℕ} {F G G' : ∀ X : Gamma1Datum R N, X.A} (h : IsHeckeT p F G)
    (h' : IsHeckeT p F G') {X : Gamma1Datum R N} (hp : IsUnit (p : X.A)) (hX : X.IsEllipticTest)
    {J : Type} [Fintype J] (C' : J → GeneralizedEllipticCurve (.of X.A))
    (φ : ∀ j, X.C.smoothLocus ⟶ (C' j).smoothLocus)
    (hφ : ∀ j, IsIso (C' j).incl.left ∧ GeneralizedEllipticCurve.IsIsogenyOfDegree p (φ j))
    (hJ : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of X.A))
      (H : Subgroup (Over.mk s ⟶ X.C.smoothLocus)), Nat.card H = p →
        ∃! j, ∀ x, x ∈ H ↔ x ≫ φ j = 1) : G X = G' X :=
  hp.mul_left_cancel ((h.2 X hp hX J C' φ hφ hJ).trans (h'.2 X hp hX J C' φ hφ hJ).symm)

/-- An isomorphism of elliptic curves is a morphism of test data. -/
noncomputable def homOfIso (X : Gamma1Datum R N) {C' : GeneralizedEllipticCurve (.of X.A)}
    (φ : X.C.smoothLocus ⟶ C'.smoothLocus) [IsMonHom φ] [IsIso φ] [IsIso X.C.incl.left]
    [IsIso C'.incl.left] : Hom X (mk X.A C' (X.α ≫ φ) (X.v ≫ φ)) :=
  have hφ : IsIso φ.left := inferInstanceAs (IsIso ((Over.forget _).map φ))
  have h0 : Spec.map (CommRingCat.ofHom ((AlgHom.id R X.A : X.A →ₐ[R] X.A) : X.A →+* X.A)) = 𝟙 _ :=
      Spec.map_id _
  { ring := AlgHom.id _ _
    map := inv X.C.incl.left ≫ φ.left ≫ C'.incl.left
    smoothMap := φ.left
    isPullback := by
      have h1 : IsIso (Spec.map (CommRingCat.ofHom
          ((AlgHom.id R X.A : X.A →ₐ[R] X.A) : X.A →+* X.A))) := h0 ▸ inferInstance
      refine @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ inferInstance h1 ⟨?_⟩
      refine Eq.trans ?_ ((congrArg (X.C.curve.hom ≫ ·) h0).trans (Category.comp_id _)).symm
      rw [Category.assoc, Category.assoc, Over.w, Over.w, IsIso.inv_comp_eq, Over.w]
    incl_comp := by rw [IsIso.hom_inv_id_assoc]
    one_comp := by
      refine Eq.trans ?_ ((congrArg (· ≫ _) h0).trans (Category.id_comp _)).symm
      exact congrArg (fun f => f.left) (IsMonHom.one_hom φ)
    mul_comp {T t t'} a b a' b' ha hb := by
      obtain rfl : t' = t := by
        have h := Over.w a'
        rw [← ha, Category.assoc, Over.w] at h
        exact h.symm.trans (Over.w a)
      rw [← Over.OverMorphism.ext (f := a ≫ φ) ha, ← Over.OverMorphism.ext (f := b ≫ φ) hb,
        ← MonObj.mul_comp]
      rfl
    α_comp := by
      have h : MonoidAlgebra.liftNCRingHom (MonoidAlgebra.singleOneRingHom.comp
          (AlgHom.id R X.A).toRingHom) (MonoidAlgebra.of X.A (Multiplicative (ZMod N)))
          (fun _ _ => Commute.all _ _) = RingHom.id _ :=
        MonoidAlgebra.ringHom_ext (fun a => by simp) (fun g => by simp)
      refine Eq.trans ?_ (congrArg (fun f => Spec.map (CommRingCat.ofHom f) ≫ _) h).symm
      refine Eq.trans ?_ (congrArg (· ≫ _) (Spec.map_id _)).symm
      exact (Category.id_comp _).symm
    v_comp := by
      have h : (DualNumber.lift ⟨(((algebraMap X.A (DualNumber X.A)).comp
          (AlgHom.id R X.A).toRingHom).toIntAlgHom, DualNumber.eps),
          DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩).toRingHom = RingHom.id _ := by
        refine RingHom.ext fun a => (DualNumber.lift_apply_apply _ a).trans ?_
        refine TrivSqZeroExt.ext ?_ ?_ <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
      refine Eq.trans ?_ (congrArg (fun f => Spec.map (CommRingCat.ofHom f) ≫ _) h).symm
      refine Eq.trans ?_ (congrArg (· ≫ _) (Spec.map_id _)).symm
      exact (Category.id_comp _).symm }

/-- An isomorphism of elliptic curves carries a test datum to a test datum. -/
theorem IsEllipticTest.comp_iso {X : Gamma1Datum R N} (hX : X.IsEllipticTest)
    {C' : GeneralizedEllipticCurve (.of X.A)} (φ : X.C.smoothLocus ⟶ C'.smoothLocus) [IsMonHom φ]
    [IsIso φ] (hC' : IsIso C'.incl.left) :
    (mk X.A C' (X.α ≫ φ) (X.v ≫ φ) : Gamma1Datum R N).IsEllipticTest := by
  obtain ⟨⟨_, _, hv⟩, _⟩ := hX
  have hφ : IsIso φ.left := inferInstanceAs (IsIso ((Over.forget _).map φ))
  refine ⟨⟨inferInstanceAs (IsMonHom (X.α ≫ φ)),
    inferInstanceAs (IsClosedImmersion (X.α.left ≫ φ.left)), ?_⟩, hC'⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.left) hv).trans ?_)
  exact congrArg (fun f => f.left) (IsMonHom.one_hom φ)

/-- `T_1` is the identity.
Catalogue: nt-def-hecke-operator. -/
theorem isHeckeT_one_iff {k : ℕ} {F G : ∀ X : Gamma1Datum R N, X.A} (hF : F ∈ modularForms R N k) :
    IsHeckeT 1 F G ↔ ∀ X : Gamma1Datum R N, X.IsEllipticTest → G X = F X := by
  refine ⟨fun h X hX => ?_, fun h => ⟨by rw [Nat.cast_one]; exact one_mem _,
    fun X _ hX J _ C' φ hφ hJ => ?_⟩⟩
  · have h1 := h.2 X (by rw [Nat.cast_one]; exact isUnit_one) hX Unit (fun _ => X.C)
      (fun _ => 𝟙 X.C.smoothLocus)
      (fun _ => ⟨hX.2, GeneralizedEllipticCurve.isIsogenyOfDegree_one_id _⟩)
      (fun K _ _ s H hH => ⟨(), fun x => by
        rw [Subgroup.card_eq_one.1 hH, Subgroup.mem_bot, Category.comp_id], fun _ _ => rfl⟩)
    rw [Nat.cast_one, one_mul, Finset.univ_unique, Finset.sum_singleton, Category.comp_id,
      Category.comp_id] at h1
    exact h1
  · rcases subsingleton_or_nontrivial X.A with h0 | h0
    · exact Subsingleton.elim _ _
    have hbij : Nonempty (Unique J) := by
      obtain ⟨m, hm⟩ := Ideal.exists_maximal X.A
      let _ : Field (X.A ⧸ m) := Ideal.Quotient.field m
      let s : Spec (.of (AlgebraicClosure (X.A ⧸ m))) ⟶ Spec (.of X.A) :=
        Spec.map (CommRingCat.ofHom (algebraMap X.A (AlgebraicClosure (X.A ⧸ m))))
      obtain ⟨j, -, hj⟩ := hJ _ s ⊥ Subgroup.card_bot
      refine ⟨⟨⟨j⟩, fun i => hj i fun x => ?_⟩⟩
      obtain ⟨_, _, _, h1⟩ := (hφ i).2
      have h2 := (Nat.card_eq_one_iff_unique.1 (h1 _ s)).1
      rw [Subgroup.mem_bot]
      refine ⟨fun hx => by rw [hx, MonObj.one_comp], fun hx => ?_⟩
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : {x : Over.mk s ⟶ X.C.smoothLocus //
        x ≫ φ i = 1}) ⟨1, MonObj.one_comp _⟩)
    obtain ⟨_⟩ := hbij
    rw [Fintype.sum_unique, Nat.cast_one, one_mul, h X hX]
    obtain ⟨hC', hj⟩ := hφ default
    have := hj.isIso
    have := hj.1
    have := hX.2
    exact (hF.2.1 X _ (homOfIso X (φ default)) hX (hX.comp_iso _ hC')).symm

end AlgebraicGeometry.Gamma1Datum

namespace WeierstrassCurve

/-- The Tate curve has `a₁ = 1` and `a₃ = 0`.
Catalogue: nt-con-tate-curve. -/
theorem tateCurve_a₁_a₃ : tateCurve.a₁ = 1 ∧ tateCurve.a₃ = 0 := ⟨rfl, rfl⟩

/-- The `q`-coefficient of `a₄ = -5 s₃` is `-5 σ₃(1) = -5`.
Catalogue: nt-con-tate-curve. -/
theorem tateCurve_a₄_coeff_one : tateCurve.a₄.coeff 1 = -5 := by
  simp only [tateCurve, Int.reduceNeg, ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow,
    neg_mul, Int.natCast_ediv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, PowerSeries.coeff_mk,
    Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, one_pow, mul_one]

/-- The `q`-coefficient of `a₆` is `-(5 + 7)/12 = -1`, and the `q²`-coefficient is
`-(5 · 9 + 7 · 33)/12 = -23`.
Catalogue: nt-con-tate-curve. -/
theorem tateCurve_a₆_coeff : tateCurve.a₆.coeff 1 = -1 ∧ tateCurve.a₆.coeff 2 = -23 := by
  have h3 : ArithmeticFunction.sigma 3 2 = 9 := by rw [ArithmeticFunction.sigma_apply]; decide
  have h5 : ArithmeticFunction.sigma 5 2 = 33 := by rw [ArithmeticFunction.sigma_apply]; decide
  exact ⟨by
    simp only [tateCurve, Int.reduceNeg, ArithmeticFunction.sigma_apply, Nat.cast_sum,
      Nat.cast_pow, neg_mul, Int.natCast_ediv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      PowerSeries.coeff_mk, Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, one_pow,
      mul_one, Int.reduceAdd, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      EuclideanDomain.div_self], by
    simp only [tateCurve, Int.reduceNeg, neg_mul, Int.natCast_ediv, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, PowerSeries.coeff_mk, h3, Int.reduceMul, h5, Int.reduceAdd,
      Int.reduceDiv]⟩

/-- The constant terms of `a₄` and `a₆` vanish (`s_k` has no constant term).
Catalogue: nt-con-tate-curve. -/
theorem tateCurve_constantCoeff : tateCurve.a₄.coeff 0 = 0 ∧ tateCurve.a₆.coeff 0 = 0 := by
  simp only [tateCurve, Int.reduceNeg, neg_mul, Int.natCast_ediv, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, PowerSeries.coeff_mk, ArithmeticFunction.map_zero, CharP.cast_eq_zero,
    mul_zero, neg_zero, add_zero, EuclideanDomain.zero_div, and_self]

end WeierstrassCurve

namespace ComplementaryLemmas.Gamma1Datum

open AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

variable {R : Type u} [CommRing R] {N : ℕ}

/-- If `N` is invertible in `A`, a level structure is a homomorphism `α : μ_N → C^sm` that is injective
on geometric points, together with a tangent vector at the origin.
Catalogue: nt-def-modular-form-moduli-theoretic-definition. -/
theorem isLevel_iff_injective (X : Gamma1Datum R N) (hN : IsUnit (N : X.A)) :
    X.IsLevel ↔ IsMonHom X.α ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of X.A)),
        Function.Injective fun x : Over.mk s ⟶ _ => x ≫ X.α) ∧
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom X.A X.A X.A).toRingHom) ≫ X.v.left =
        (η : 𝟙_ _ ⟶ X.C.smoothLocus).left := by
  refine and_congr_right fun _ => and_congr_left fun _ => ⟨fun h K _ _ s x y hxy => ?_, fun h => ?_⟩
  · exact Over.OverMorphism.ext ((cancel_mono X.α.left).1 (congrArg (·.left) hxy))
  · have := isFinite_rootsOfUnity X.A hN
    have := formallyUnramified_rootsOfUnity X.A hN
    have := X.C.isProper
    have : IsSeparated X.C.smoothLocus.hom := by
      rw [← Over.w X.C.incl]
      infer_instance
    exact isClosedImmersion_of_injective _ h

/-- The trivial homomorphism is no level structure for `N ≠ 1`: an embedding of `μ_N` is not constant,
whatever the characteristic.
Catalogue: nt-def-modular-form-moduli-theoretic-definition. -/
theorem eq_one_of_isLevel_of_trivial {X : Gamma1Datum R N} [Nontrivial X.A] (hX : X.IsLevel)
    (h : X.α = toUnit _ ≫ η) : N = 1 := by
  obtain ⟨_, _, -⟩ := hX
  have h0 : 𝟙 _ ≫ X.α = (toUnit _ ≫ η) ≫ X.α := by
    rw [Category.id_comp, Category.assoc, IsMonHom.one_hom, h]
  have h1 : 𝟙 (rootsOfUnity X.A N) = toUnit _ ≫ η :=
    Over.OverMorphism.ext ((cancel_mono X.α.left).1 (congrArg (fun f => f.left) h0))
  have h2 : WithConv.toConv (AlgHom.id X.A (MonoidAlgebra X.A (Multiplicative (ZMod N)))) = 1 := by
    refine Spec.mapMulEquiv.injective ?_
    rw [map_one, Hom.one_def]
    exact (Over.OverMorphism.ext (Spec.map_id _)).trans h1
  have h3 (g : Multiplicative (ZMod N)) : g = 1 := by
    have h4 := congrArg (fun f => f.ofConv (MonoidAlgebra.of X.A _ g)) h2
    have h5 : (1 : WithConv (MonoidAlgebra X.A (Multiplicative (ZMod N)) →ₐ[X.A]
        MonoidAlgebra X.A (Multiplicative (ZMod N)))).ofConv (MonoidAlgebra.of X.A _ g) = 1 := by
      rw [AlgHom.convOne_apply, MonoidAlgebra.of_apply,
        (MonoidAlgebra.isGroupLikeElem_single_one g).counit_eq_one, map_one]
    exact MonoidAlgebra.of_injective (h4.trans (h5.trans (map_one _).symm))
  have : Subsingleton (ZMod N) :=
    ⟨fun a b => Multiplicative.ofAdd.injective ((h3 _).trans (h3 _).symm)⟩
  exact (ZMod.subsingleton_iff).1 this

/-- The datum of level two on the elliptic curve `(y - 1)² = x³ - x`: `α` sends `-1 ∈ μ₂` to the point
`(0, 1)` of order two, and `v` is the tangent vector `(ε : 1 : 0)`. -/
noncomputable def levelTwo (K : Type u) [Field K] [NeZero (2 : K)] : Gamma1Datum K 2 where
  A := K
  C := weierstrassGeneralized (levelTwoCurve K)
  α := levelTwoMap K
  v := Over.homMk (exists_tangentVector K (levelTwoCurve K)).choose
    (exists_tangentVector K (levelTwoCurve K)).choose_spec.comp_structureMap

/-- A real example of a level structure: the square roots of unity in an elliptic curve.
Catalogue: nt-def-modular-form-moduli-theoretic-definition. -/
theorem isEllipticTest_levelTwo (K : Type u) [Field K] [NeZero (2 : K)] :
    (levelTwo K).IsEllipticTest := by
  refine ⟨⟨isMonHom_levelTwoMap K, isClosedImmersion_levelTwoMap K, ?_⟩, ?_⟩
  · have h := (exists_tangentVector K (levelTwoCurve K)).choose_spec.map (TrivSqZeroExt.fstHom K K K)
    rw [WeierstrassCurve.Projective.comp_fin3, map_zero, map_one] at h
    exact h.unique (FurtherNotions.WeierstrassScheme.hasCoord_zeroSection _)
  · exact inferInstanceAs (IsIso (𝟙 (FurtherNotions.WeierstrassScheme.scheme (levelTwoCurve K))))

end ComplementaryLemmas.Gamma1Datum
