import Canon.Lemmas.StatementNotions.WebsterWilliamson.AdicLimits
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeightPart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantStalk
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemLimits
import Canon.StatementNotions.WebsterWilliamson.Stalk
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# The stalks of Weil sheaves and their Frobenius automorphisms

## Main results

* `WebsterWilliamson.frobeniusStalk`: the stalks are functorial.
* `WebsterWilliamson.nonempty_frobeniusStalk_constantSystem_iso`: the stalks of constant sheaves.
* `WebsterWilliamson.withEigenvalue_frobeniusStalk_of_comp_eq`: the eigenvalues on the stalk of a
  direct summand.
-/

open CategoryTheory Limits TensorProduct

noncomputable section

namespace WebsterWilliamson

/-- An eigenvalue of an endomorphism is one of every endomorphism that it is a factor of, up to a
constant. -/
theorem hasEigenvalue_baseChange_of_comp_eq {O K A B : Type} [CommRing O] [Field K] [CharZero K]
    [Algebra O K] [AddCommGroup A] [Module O A] [AddCommGroup B] [Module O B] {φ : Module.End O A}
    {ψ : Module.End O B} {i : A →ₗ[O] B} {p : B →ₗ[O] A} {c : ℕ} (hc : c ≠ 0)
    (h : i ∘ₗ φ = ψ ∘ₗ i) (hip : p ∘ₗ i = c • LinearMap.id) {α : K}
    (hα : Module.End.HasEigenvalue (φ.baseChange K) α) :
    Module.End.HasEigenvalue (ψ.baseChange K) α := by
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := i.baseChange K v)
    (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h₀ ↦ hv.2 ?_⟩)
  · rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← h, LinearMap.baseChange_comp,
      LinearMap.comp_apply, hv.apply_eq_smul, map_smul]
  · have h₁ : (p ∘ₗ i).baseChange K v = 0 := by
      rw [LinearMap.baseChange_comp, LinearMap.comp_apply, h₀, map_zero]
    rw [hip, ← Nat.cast_smul_eq_nsmul O, LinearMap.baseChange_smul, LinearMap.baseChange_id,
      LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul,
      ← Nat.cast_smul_eq_nsmul K, smul_eq_zero, Nat.cast_eq_zero] at h₁
    exact h₁.resolve_left hc

/-- The image of an endomorphism under a functor. -/
def mapEndomorphism {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) :
    Endofunctor.Algebra (𝟭 C) ⥤ Endofunctor.Algebra (𝟭 D) where
  obj X := ⟨G.obj X.a, G.map X.str⟩
  map f := ⟨G.map f.f, (G.map_comp ..).symm.trans ((congrArg G.map f.h).trans (G.map_comp ..))⟩
  map_id _ := Endofunctor.Algebra.Hom.ext (G.map_id _)
  map_comp _ _ := Endofunctor.Algebra.Hom.ext (G.map_comp _ _)

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section Naturality

variable [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {V W : WeilSystem S F R} (g : V ⟶ W)

/-- The map of the stalks that a map of Weil sheaves induces. -/
def stalkHom (P : (lisseEtaleTopology S F).Point) :
    V.obj.a ⋙ P.sheafFiber ⟶ W.obj.a ⋙ P.sheafFiber :=
  Functor.whiskerRight g.hom.f P.sheafFiber

theorem stalkHom_comp_stalkFrobenius (P : (lisseEtaleTopology S F).Point) :
    stalkHom g (frobeniusPoint P) ≫ stalkFrobenius W P = stalkFrobenius V P ≫ stalkHom g P := by
  ext m : 2
  have h := (P.sheafFiberMapIso (LisseEtale.conj
    (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm) (lisseEtaleTopology S F)
      (ModuleCat.{0} R)).hom.naturality (g.hom.f.app m)
  have h' := congrArg (fun φ ↦ P.sheafFiber.map (φ.app m)) g.hom.h
  refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _) h).trans ((Category.assoc ..).trans ?_))
  exact (congrArg (_ ≫ ·) ((P.sheafFiber.map_comp ..).symm.trans
    (h'.trans (P.sheafFiber.map_comp ..)))).trans (Category.assoc ..).symm

theorem stalkHom_comp_stalkFrobeniusPow : ∀ (n : ℕ) (P : (lisseEtaleTopology S F).Point),
    stalkHom g (frobeniusPoint^[n] P) ≫ stalkFrobeniusPow W n P =
      stalkFrobeniusPow V n P ≫ stalkHom g P
  | 0, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | n + 1, P => (Category.assoc ..).symm.trans ((congrArg (· ≫ _)
      (stalkHom_comp_stalkFrobeniusPow n (frobeniusPoint P))).trans ((Category.assoc ..).trans
        ((congrArg (_ ≫ ·) (stalkHom_comp_stalkFrobenius g P)).trans (Category.assoc ..).symm)))

instance (P : (lisseEtaleTopology S F).Point) :
    (P.sheafFiber : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤ _).Additive :=
  have : PreservesFiniteLimits
    (P.sheafFiber : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤ _) := inferInstance
  Functor.additive_of_preserves_binary_products _

/-- The `ℓ`-adic stalks of Weil sheaves at a point. -/
def stalkLimit (P : (lisseEtaleTopology S F).Point) : WeilSystem S F R ⥤ ModuleCat.{0} R :=
  forgetSystem S F R ⋙ (Functor.whiskeringRight _ _ _).obj P.sheafFiber ⋙ lim

instance (P : (lisseEtaleTopology S F).Point) :
    (stalkLimit P : WeilSystem S F R ⥤ ModuleCat.{0} R).Additive :=
  have : (lim : (ℕᵒᵖ ⥤ ModuleCat.{0} R) ⥤ _).Additive := constLimAdj.right_adjoint_additive
  have : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
    (P.sheafFiber : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤ _)).Additive := inferInstance
  inferInstanceAs (_ ⋙ _ ⋙ _).Additive

/-- The stalks of the members of a Weil sheaf with the action of `F_(q ^ n)^*`. -/
def systemStalk {P : (lisseEtaleTopology S F).Point} {n : ℕ} (f : frobeniusPoint^[n] P ≅ P) :
    WeilSystem S F R ⥤ Endofunctor.Algebra (𝟭 (ℕᵒᵖ ⥤ ModuleCat.{0} R)) where
  obj V := ⟨V.obj.a ⋙ P.sheafFiber,
    Functor.whiskerLeft V.obj.a f.hom.sheafFiber ≫ stalkFrobeniusPow V n P⟩
  map {V W} g := ⟨stalkHom g P, by
    refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _) ?_).trans ((Category.assoc ..).trans
      ((congrArg (_ ≫ ·) (stalkHom_comp_stalkFrobeniusPow g n P)).trans
        (Category.assoc ..).symm)))
    ext m : 2
    exact f.hom.sheafFiber.naturality (g.hom.f.app m)⟩
  map_id V := Endofunctor.Algebra.Hom.ext
    ((forgetSystem S F R ⋙ (Functor.whiskeringRight _ _ _).obj P.sheafFiber).map_id V)
  map_comp g h := Endofunctor.Algebra.Hom.ext
    ((forgetSystem S F R ⋙ (Functor.whiskeringRight _ _ _).obj P.sheafFiber).map_comp g h)

/-- The `ℓ`-adic stalk of a Weil sheaf with the action of `F_(q ^ n)^*`. -/
def frobeniusStalk {P : (lisseEtaleTopology S F).Point} {n : ℕ} (f : frobeniusPoint^[n] P ≅ P) :
    WeilSystem S F R ⥤ Endofunctor.Algebra (𝟭 (ModuleCat.{0} R)) :=
  systemStalk f ⋙ mapEndomorphism lim

end Naturality

section

variable {O : Type} [CommRing O] {ℓ : ℕ}

/-- The stalks of the constant Weil sheaf with the fibre `M`. -/
theorem nonempty_systemStalk_constantSystem_iso [Algebra.IsAlgebraic k F] {M : ModuleCat.{0} O}
    (φ : Aut M) {P : (lisseEtaleTopology S F).Point} {n : ℕ} (f : frobeniusPoint^[n] P ≅ P) :
    Nonempty ((systemStalk f).obj (Weil.constantSystem S F ((Weil.adicSystem ℓ).mapIso φ)) ≅
      (mapEndomorphism (Weil.adicSystem ℓ)).obj ⟨M, (φ ^ n).hom⟩) := by
  let θ : Aut ((Weil.adicSystem ℓ).obj M) := (Weil.adicSystem ℓ).mapIso φ
  have hθ : (θ ^ n).hom = (Weil.adicSystem ℓ).map (φ ^ n).hom :=
    congrArg Iso.hom (map_pow ((Weil.adicSystem ℓ).mapAut M) φ n).symm
  refine ⟨(Endofunctor.Algebra.isoMk (constantSystemStalk P θ) ?_).symm⟩
  refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _)
    (constantSystemStalk_comp_sheafFiber θ f.hom)).trans
      ((constantSystemStalk_comp_stalkFrobeniusPow θ n P).trans ?_))
  rw [hθ]
  rfl

/-- The limit of the quotients of a complete module with an endomorphism. -/
theorem nonempty_lim_adicSystem_iso (X : Endofunctor.Algebra (𝟭 (ModuleCat.{0} O)))
    [IsAdicComplete (Ideal.span {(ℓ : O)}) X.a] : Nonempty
      ((mapEndomorphism lim).obj ((mapEndomorphism (Weil.adicSystem ℓ)).obj X) ≅ X) :=
  ⟨(Endofunctor.Algebra.isoMk (adicLimit ℓ X.a)
    (adicLimit_hom_comp_limMap (V := X.a) (W := X.a) X.str)).symm⟩

/-- The `ℓ`-adic stalks of the constant Weil sheaf with the fibre `M`. -/
theorem nonempty_frobeniusStalk_constantSystem_iso [Algebra.IsAlgebraic k F] {M : ModuleCat.{0} O}
    [IsAdicComplete (Ideal.span {(ℓ : O)}) M] (φ : Aut M) {P : (lisseEtaleTopology S F).Point}
    {n : ℕ} (f : frobeniusPoint^[n] P ≅ P) : Nonempty ((frobeniusStalk f).obj
      (Weil.constantSystem S F ((Weil.adicSystem ℓ).mapIso φ)) ≅ ⟨M, (φ ^ n).hom⟩) := by
  obtain ⟨e⟩ := nonempty_systemStalk_constantSystem_iso (ℓ := ℓ) φ f
  obtain ⟨e'⟩ := nonempty_lim_adicSystem_iso (ℓ := ℓ) ⟨M, (φ ^ n).hom⟩
  exact ⟨(mapEndomorphism lim).mapIso e ≪≫ e'⟩

end

section

variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

/-- The modules with an endomorphism that has the eigenvalue `α` over the field `K`. -/
def withEigenvalue (α : K) : ObjectProperty (Endofunctor.Algebra (𝟭 (ModuleCat.{0} O))) := fun X ↦
  Module.End.HasEigenvalue (LinearMap.baseChange K (M := X.a) (N := X.a) X.str.hom) α

variable [CharZero K] {α : K} {X Y : Endofunctor.Algebra (𝟭 (ModuleCat.{0} O))}

theorem withEigenvalue_of_comp_eq (i : X ⟶ Y) (p : Y ⟶ X) {c : ℕ} (hc : c ≠ 0)
    (hip : i.f ≫ p.f = c • 𝟙 X.a) (hα : withEigenvalue α X) : withEigenvalue α Y :=
  hasEigenvalue_baseChange_of_comp_eq hc (i := i.f.hom) (p := p.f.hom)
    (congrArg ModuleCat.Hom.hom i.h).symm (congrArg ModuleCat.Hom.hom hip) hα

instance : (withEigenvalue α : ObjectProperty
    (Endofunctor.Algebra (𝟭 (ModuleCat.{0} O)))).IsClosedUnderIsomorphisms :=
  ⟨fun e ↦ withEigenvalue_of_comp_eq e.hom e.inv one_ne_zero
    ((congrArg Endofunctor.Algebra.Hom.f e.hom_inv_id).trans (one_smul ..).symm)⟩

/-- The stalks of a direct summand up to a constant. -/
theorem withEigenvalue_frobeniusStalk_of_comp_eq [Algebra.IsAlgebraic k F]
    {P : (lisseEtaleTopology S F).Point} {n : ℕ} (f : frobeniusPoint^[n] P ≅ P)
    {V W : WeilSystem S F O} {i : V ⟶ W} {p : W ⟶ V} {c : ℕ} (hc : c ≠ 0) (hip : i ≫ p = c • 𝟙 V)
    (hα : withEigenvalue α ((frobeniusStalk f).obj V)) :
    withEigenvalue α ((frobeniusStalk f).obj W) := by
  refine withEigenvalue_of_comp_eq ((frobeniusStalk f).map i) ((frobeniusStalk f).map p) hc ?_ hα
  refine ((stalkLimit P).map_comp i p).symm.trans ?_
  rw [hip, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

end

open Polynomial in
theorem isWeilNumber_pow {K : Type} [Field K] [CharZero K] {q : ℕ} {u : ℤ} {α : K}
    (h : IsWeilNumber q u α) (n : ℕ) : IsWeilNumber (q ^ n) u (α ^ n) := by
  lift α to algebraicClosure ℚ K using mem_algebraicClosure_iff.2 h.1
  refine (StatementNotions.WebsterWilliamson.isWeilNumber_coe_iff (α := α ^ n)).2 fun ψ ↦ ?_
  rw [map_pow, norm_pow, StatementNotions.WebsterWilliamson.isWeilNumber_coe_iff.1 h ψ, Nat.cast_pow,
    ← Real.rpow_natCast_mul q.cast_nonneg, mul_comm, Real.rpow_mul_natCast q.cast_nonneg]

theorem hom_hom_pow {O : Type} [CommRing O] {M : ModuleCat.{0} O} (φ : Aut M) (n : ℕ) :
    (φ ^ n).hom.hom = φ.hom.hom ^ n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [pow_succ', pow_succ', ← h]
    rfl

/-- The powers of an automorphism whose eigenvalues have weights in a set. -/
theorem exists_isWeilNumber_of_hasEigenvalue_pow {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    {U : Set ℤ} {M : ModuleCat.{0} O} [Module.Finite O M] {φ : Aut M}
    {q : ℕ} (h : ∀ α : AlgebraicClosure (FractionRing O), Module.End.HasEigenvalue
      (LinearMap.baseChange (AlgebraicClosure (FractionRing O)) φ.hom.hom) α →
        ∃ u ∈ U, IsWeilNumber q u α) {n : ℕ} (hn : n ≠ 0) {α : AlgebraicClosure (FractionRing O)}
    (hα : Module.End.HasEigenvalue
      (LinearMap.baseChange (AlgebraicClosure (FractionRing O)) (φ ^ n).hom.hom) α) :
    ∃ u ∈ U, IsWeilNumber (q ^ n) u α := by
  rw [hom_hom_pow, LinearMap.baseChange_pow, Module.End.hasEigenvalue_iff_mem_spectrum,
    spectrum.map_pow_of_pos _ hn.bot_lt] at hα
  obtain ⟨β, hβ, rfl⟩ := hα
  obtain ⟨u, hu, hβ⟩ := h β (Module.End.hasEigenvalue_iff_mem_spectrum.2 hβ)
  exact ⟨u, hu, isWeilNumber_pow hβ n⟩

end WebsterWilliamson
