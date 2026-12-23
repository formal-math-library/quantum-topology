import Canon.NumberTheory.Automorphic.LGroup.Dual
import Canon.NT.Witnesses.NumberTheory.Automorphic.LGroup
import Canon.RepresentationTheory.Endoscopy.KGroup.Sanity

noncomputable section

open CategoryTheory HopfAlgebra NT.Witnesses.NumberTheory.Automorphic.LGroup
  AlgebraicGroup.KGroup.Sanity

universe u

namespace LGroupDualSanity

/-- Every representation on the line `ℂ` is irreducible. -/
theorem isIrreducible_complex {G : Type*} [Monoid G] (ρ : Representation ℂ G ℂ) :
    ρ.IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ ℂ)
    (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top a := (eq_bot_or_eq_top a.toSubmodule).imp
    (fun h => Subrepresentation.ext h) (fun h => Subrepresentation.ext h)

/-- Inversion of `𝔾_m` over `ℂ` is an involution. -/
theorem gmInv_sq : gmInv ℂ ^ 2 = 1 := by
  rw [pow_two]
  ext R g
  exact invApp_invApp ℂ R g

/-- The automorphism `b ↦ !b` of `Bool` in the category of types. -/
def notAut : Aut (Bool : Type) :=
  Equiv.toIso ⟨(!·), (!·), fun b => by cases b <;> rfl, fun b => by cases b <;> rfl⟩

/-- The sign representation of `ℤˣ = {±1}` on `ℂ`. -/
def signRep : Representation ℂ ℤˣ ℂ where
  toFun x := ((x : ℤ) : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [Module.End.mul_apply, mul_comm]

/-- The constant group functor `R ↦ M` on `ℂ`-algebras. -/
abbrev constGrp (M : Type) [Group M] : CommAlgCat.{0} ℂ ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of M)

/-- The automorphism of the constant group functor `R ↦ M` induced by `e : M ≃* M`. -/
def constAut {M : Type} [Group M] (e : M ≃* M) : Aut (constGrp M) :=
  (Functor.const _).mapIso e.toGrpIso

/-- Inversion `x ↦ x⁻¹` of the constant group functor `R ↦ ℤ` (an outer automorphism). -/
def invInt : Aut (constGrp (Multiplicative ℤ)) :=
  constAut (MulEquiv.inv _)

/-- Conjugation by the transposition `(0 1)` of the constant group functor `R ↦ S₃`. -/
def conjSwap : Aut (constGrp (Equiv.Perm (Fin 3))) :=
  constAut (MulAut.conj (Equiv.swap 0 1))

/-- An automorphism of a constant functor has the same component at both ends of a morphism. -/
theorem constGrp_app_eq_app {M : Type} [Group M] (θ : Aut (constGrp M))
    {R R' : CommAlgCat.{0} ℂ} (f : R ⟶ R') : θ.hom.app R' = θ.hom.app R := by
  simpa using θ.hom.naturality f

/-- Inversion of `R ↦ ℤ` is not the identity. -/
theorem invInt_ne_one : invInt ≠ 1 := fun h => by
  have h1 : ∀ x : Multiplicative ℤ, (invInt.hom.app (CommAlgCat.of ℂ ℂ)).hom x = x⁻¹ :=
    fun _ => rfl
  have h2 : ∀ x : Multiplicative ℤ,
      ((1 : Aut (constGrp (Multiplicative ℤ))).hom.app (CommAlgCat.of ℂ ℂ)).hom x = x :=
    fun _ => rfl
  have h3 := h1 (Multiplicative.ofAdd 1)
  rw [h, h2] at h3
  have h4 := congrArg Multiplicative.toAdd h3
  norm_num at h4

/-- Test (split case): for `ψ = id` between one `Γ`-object, `σ ↦ ψ ∘ σ(ψ)⁻¹` is trivial, so the
`Γ_k`-action on `Ψ(G)` of a split group is trivial. -/
theorem galoisCocycle_refl {C : Type*} [Category C] {A : C} {Γ : Type*} [Group Γ]
    (σA : Γ →* Aut A) (σ : Γ) : Iso.galoisCocycle σA σA (Iso.refl A) σ = 1 := by
  rw [Iso.galoisCocycle, show (Iso.refl A).conjAut (σA σ) = σA σ from
    Iso.ext (by rw [Iso.conjAut_hom, Iso.refl_conj]), mul_inv_cancel]

/-- Characterisation: `c(στ) = c(σ) · σ_B c(τ) σ_B⁻¹`, the cocycle law for `σ_B`-conjugation. -/
theorem galoisCocycle_mul {C : Type*} [Category C] {A B : C} {Γ : Type*} [Group Γ]
    (σA : Γ →* Aut A) (σB : Γ →* Aut B) (ψ : A ≅ B) (σ τ : Γ) :
    Iso.galoisCocycle σA σB ψ (σ * τ) =
      Iso.galoisCocycle σA σB ψ σ * (σB σ * Iso.galoisCocycle σA σB ψ τ * (σB σ)⁻¹) := by
  simp only [Iso.galoisCocycle, map_mul]
  group

/-- Test (concrete): `Frob^ℤ` acting trivially on `A = Bool`, by `not` on `B = Bool`, `ψ = id`:
`c(Frob) = not⁻¹`. -/
theorem galoisCocycle_bool :
    Iso.galoisCocycle (1 : Multiplicative ℤ →* Aut (Bool : Type)) (zpowersHom _ notAut)
      (Iso.refl _) (Multiplicative.ofAdd 1) = notAut⁻¹ := by
  rw [Iso.galoisCocycle, MonoidHom.one_apply, show (Iso.refl (Bool : Type)).conjAut 1 = 1 from
    Iso.ext (by rw [Iso.conjAut_hom, Iso.refl_conj]), one_mul, zpowersHom_apply, toAdd_ofAdd,
    zpow_one]

/-- Test (`Int`): conjugation by the transposition `(0 1)` on `R ↦ S₃` is inner. -/
theorem conjSwap_mem_innerAut : conjSwap ∈ (constGrp (Equiv.Perm (Fin 3))).innerAut :=
  ⟨CommAlgCat.of ℂ ℂ, inferInstance, Equiv.swap 0 1, fun _ _ _ => rfl⟩

/-- Characterisation: a constant functor in commutative groups has no nontrivial inner
automorphism. -/
theorem innerAut_constGrp_subset {M : Type} [CommGroup M] :
    (constGrp M).innerAut ⊆ {1} := by
  rintro θ ⟨R₀, _, g, hg⟩
  refine Iso.ext (NatTrans.ext (funext fun R => ?_))
  have h1 := constGrp_app_eq_app θ (R := CommAlgCat.of ℂ ℂ) (R' := R)
    (CommAlgCat.ofHom (Algebra.ofId ℂ R))
  have h2 := constGrp_app_eq_app θ (R := CommAlgCat.of ℂ ℂ) (R' := R₀)
    (CommAlgCat.ofHom (Algebra.ofId ℂ R₀))
  rw [h1, ← h2]
  ext x
  exact (by simpa using hg R₀ (𝟙 R₀) x : _ = x).trans rfl

/-- Test (`Out`): inversion of `R ↦ ℤ` is a nontrivial outer automorphism. -/
theorem outerAut_invInt_ne_one : (invInt : (constGrp (Multiplicative ℤ)).OuterAut) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff]
  intro h
  have hle : Subgroup.normalClosure (constGrp (Multiplicative ℤ)).innerAut ≤ ⊥ :=
    Subgroup.normalClosure_le_normal (by simpa using innerAut_constGrp_subset)
  exact invInt_ne_one (Subgroup.mem_bot.1 (hle h))

/-- Test (split case, every `ψ`): if `ψ₀ : A ≅ B` is `Γ`-equivariant (`G` split, `ψ₀` defined
over `k`) and `Γ` fixes the class of `ψ ∘ ψ₀⁻¹` in `Out(B)` (`Γ` acts trivially on `Out(G*_s)`),
then `σ ↦ [ψ ∘ σ(ψ)⁻¹]` is trivial: the `Γ_k`-action on `Ψ(G)` of a split group is trivial. -/
theorem outerGaloisAction_eq_one_of_split {k : Type u} [CommRing k] {Γ : Type*} [Group Γ]
    {A B : CommAlgCat.{u} k ⥤ GrpCat.{u}} (σA : Γ →* Aut A) (σB : Γ →* Aut B) (ψ₀ ψ : A ≅ B)
    (hψ₀ : ∀ σ, ψ₀.conjAut (σA σ) = σB σ)
    (hB : ∀ σ, ((σB σ * (show Aut B from ψ₀.symm ≪≫ ψ) * (σB σ)⁻¹ : Aut B) : B.OuterAut) =
      ((show Aut B from ψ₀.symm ≪≫ ψ) : B.OuterAut)) (σ : Γ) :
    Iso.outerGaloisAction σA σB ψ σ = 1 := by
  set g : Aut B := ψ₀.symm ≪≫ ψ
  have hc : Iso.galoisCocycle σA σB ψ σ = g * σB σ * g⁻¹ * (σB σ)⁻¹ := by
    have hψ : ψ = ψ₀ ≪≫ g := by simp [g]
    simp only [Iso.galoisCocycle]
    rw [hψ, Iso.trans_conjAut, hψ₀, Iso.conjAut_apply]
    rfl
  rw [Iso.outerGaloisAction, hc]
  have h := hB σ
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h ⊢
  have hgs : (g : B.OuterAut) * σB σ = σB σ * g := by
    conv_lhs => rw [← h]
    group
  rw [hgs]
  group

/-- Test (concrete): `Frob^ℤ` acting trivially on `A = (R ↦ ℤ)` and by inversion on `B = A`,
`ψ = id`: `[c(Frob)]` is the class of inversion, a nontrivial outer automorphism
(`outerAut_invInt_ne_one`). -/
theorem outerGaloisAction_invInt :
    Iso.outerGaloisAction (1 : Multiplicative ℤ →* Aut (constGrp (Multiplicative ℤ)))
      (zpowersHom _ invInt) (Iso.refl _) (Multiplicative.ofAdd 1) =
      ((invInt⁻¹ : Aut _) : (constGrp (Multiplicative ℤ)).OuterAut) := by
  rw [Iso.outerGaloisAction, Iso.galoisCocycle, MonoidHom.one_apply, map_one, one_mul,
    zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- Test (inner twist): `Frob^ℤ` acting on `R ↦ S₃` by an inner automorphism, `ψ = id`: the
cocycle is inner, so its class in `Out` is trivial. -/
theorem outerGaloisAction_conjSwap :
    Iso.outerGaloisAction (1 : Multiplicative ℤ →* Aut (constGrp (Equiv.Perm (Fin 3))))
      (zpowersHom _ conjSwap) (Iso.refl _) (Multiplicative.ofAdd 1) = 1 := by
  rw [Iso.outerGaloisAction, Iso.galoisCocycle, MonoidHom.one_apply, map_one, one_mul,
    zpowersHom_apply, toAdd_ofAdd, zpow_one, QuotientGroup.eq_one_iff]
  exact inv_mem (Subgroup.subset_normalClosure conjSwap_mem_innerAut)

/-- The trivial action of `ℤˣ` on `GL₂` over `ℂ` is an L-action (it preserves the upper
triangular pinning). -/
theorem isLAction_one_gl2 :
    SplitReductiveGroup.IsLAction Bool XG (ℤ × ℤ)
      (1 : ℤˣ →* Aut (convPointsFunctor ℂ (GL2 ℂ))) :=
  ⟨gl2Split (k := ℂ), gl2Pinning (k := ℂ), fun _ => by
    rw [MonoidHom.one_apply]; exact Subgroup.one_mem _⟩

/-- Characterisation: an L-action pulled back along `f : Γ' →* Γ` is an L-action. -/
theorem isLAction_comp {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] {Γ Γ' : Type*} [Group Γ] [Finite Γ] [Group Γ'] [Finite Γ']
    (a : Γ →* Aut (convPointsFunctor k H)) (f : Γ' →* Γ)
    (h : SplitReductiveGroup.IsLAction ι X Y a) :
    SplitReductiveGroup.IsLAction ι X Y (a.comp f) := by
  obtain ⟨G, p, hp⟩ := h
  exact ⟨G, p, fun σ => hp (f σ)⟩

/-- Test (non-identity pinned data): `ℤ/2` acting on the split torus `𝔾_m` over `ℂ` by inversion
is an L-action; inversion preserves the root-free splitting, acting on `X^*(𝔾_m) = ℤ` by `-1`. -/
theorem isLAction_inv :
    SplitReductiveGroup.IsLAction Empty ℤ ℤ
      (LanglandsDual.frobeniusAction 2 (gmInv ℂ) gmInv_sq) := by
  refine ⟨LGroupGeometricSanity.splitTorus ℂ, gmPinning ℂ, fun σ => ?_⟩
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd σ)
  rw [show σ = Multiplicative.ofAdd (k : ZMod 2) from hk.symm]
  have h : LanglandsDual.frobeniusAction 2 (gmInv ℂ) gmInv_sq (Multiplicative.ofAdd (k : ZMod 2)) =
      gmInv ℂ ^ k := by
    simp [LanglandsDual.frobeniusAction, ZMod.lift_coe]
  rw [h]
  exact zpow_mem (gmInvPinned ℂ).2 k

/-- Agreement: `Frob_v^k` acts by `θ^k`, Mathlib's `zpowersHom` read multiplicatively. -/
theorem frobeniusAction_intCast {M : Type*} [Group M] (n : ℕ) (θ : M) (hθ : θ ^ n = 1) (k : ℤ) :
    LanglandsDual.frobeniusAction n θ hθ (Multiplicative.ofAdd (k : ZMod n)) =
      AddMonoidHom.toMultiplicativeLeft (MonoidHom.toAdditiveRight (zpowersHom M θ))
        (Multiplicative.ofAdd k) := by
  simp [LanglandsDual.frobeniusAction, ZMod.lift_coe]

/-- `Frob_v = 1 ∈ ℤ/n` acts by `θ`. -/
theorem frobeniusAction_one {M : Type*} [Group M] (n : ℕ) (θ : M) (hθ : θ ^ n = 1) :
    LanglandsDual.frobeniusAction n θ hθ (Multiplicative.ofAdd 1) = θ := by
  simpa using frobeniusAction_intCast n θ hθ 1

/-- Characterisation: in `^L G_v`, `Frob_v g Frob_v⁻¹ = θ(g)` for `g ∈ Ĝ(R)`. -/
theorem frobenius_conj {E : Type u} [CommRing E] {N : CommAlgCat.{u} E ⥤ GrpCat.{u}} (n : ℕ)
    (θ : Aut N) (hθ : θ ^ n = 1) (R : CommAlgCat.{u} E) (g : N.obj R) :
    (SemidirectProduct.inr (Multiplicative.ofAdd 1) * SemidirectProduct.inl g *
        SemidirectProduct.inr (Multiplicative.ofAdd 1)⁻¹ :
        LanglandsDual.unramifiedLGroup n θ hθ R) =
      SemidirectProduct.inl ((θ.hom.app R).hom g) := by
  rw [← SemidirectProduct.inl_aut]
  congr 1
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, frobeniusAction_one]
  rfl

/-- Degenerate (`n = 1`, `G` split over `F_v`): `Frob_v` is trivial in `^L G_v = Ĝ`. -/
theorem frobenius_eq_one_of_split {E : Type u} [CommRing E] {N : CommAlgCat.{u} E ⥤ GrpCat.{u}}
    (θ : Aut N) (hθ : θ ^ 1 = 1) (R : CommAlgCat.{u} E) :
    (SemidirectProduct.inr (Multiplicative.ofAdd 1) :
      LanglandsDual.unramifiedLGroup 1 θ hθ R) = 1 :=
  (congrArg SemidirectProduct.inr (rfl : Multiplicative.ofAdd (1 : ZMod 1) = 1)).trans (map_one _)

/-- `Frob_v` has order exactly `n` in `^L G_v = Ĝ(R) ⋊ ℤ/n` (infinite order for `n = 0`). -/
theorem orderOf_frobenius {E : Type u} [CommRing E] {N : CommAlgCat.{u} E ⥤ GrpCat.{u}} (n : ℕ)
    (θ : Aut N) (hθ : θ ^ n = 1) (R : CommAlgCat.{u} E) :
    orderOf (SemidirectProduct.inr (Multiplicative.ofAdd 1) :
      LanglandsDual.unramifiedLGroup n θ hθ R) = n := by
  rw [orderOf_injective _ SemidirectProduct.inr_injective, orderOf_ofAdd_eq_addOrderOf,
    ZMod.addOrderOf_one]

/-- Degenerate (`n = 1`, `G` split over `F_v`): `Ĝ(R) → ^L G_v` is bijective, `^L G_v = Ĝ(R)`. -/
theorem inl_bijective_of_split {E : Type u} [CommRing E] {N : CommAlgCat.{u} E ⥤ GrpCat.{u}}
    (θ : Aut N) (hθ : θ ^ 1 = 1) (R : CommAlgCat.{u} E) :
    Function.Bijective
      (SemidirectProduct.inl : N.obj R →* LanglandsDual.unramifiedLGroup 1 θ hθ R) := by
  refine ⟨SemidirectProduct.inl_injective, fun x => ⟨x.left, ?_⟩⟩
  ext
  · rfl
  · exact Subsingleton.elim _ _

/-- The trivial representation on `ℂ` is unramified relative to every `K`. -/
theorem isUnramifiedFor_trivial (G : Type*) [Group G] [TopologicalSpace G] (K : Subgroup G) :
    (Representation.trivial ℂ G ℂ).IsUnramifiedFor K :=
  ⟨isIrreducible_complex _, fun _ => ⟨⊤, isOpen_univ, fun _ _ => rfl⟩,
    (Submodule.ne_bot_iff _).2 ⟨1, (Representation.mem_invariants _ _).2 fun _ => rfl, one_ne_zero⟩⟩

/-- Non-instance: the sign representation of `ℤˣ` is irreducible but has no nonzero `ℤˣ`-fixed
vector, so it is not unramified relative to `ℤˣ` (for any topology on `ℤˣ`). -/
theorem not_isUnramifiedFor_sign [TopologicalSpace ℤˣ] : ¬ signRep.IsUnramifiedFor ⊤ := by
  rintro ⟨-, -, hK⟩
  obtain ⟨v, hv', hv⟩ := (Submodule.ne_bot_iff _).1 hK
  have h := (Representation.mem_invariants _ _).1 hv' ⟨-1, Subgroup.mem_top _⟩
  simp [signRep] at h
  first | exact hv h | exact hv (by linear_combination (-1 / 2 : ℂ) * h)

/-- `2^{-λ}` at `μ` with `λ(μ) = 1` is `1/2` (`X^*(T̂) = ℤ`, `λ` the inclusion in `ℂ`). -/
theorem qPowNeg_two :
    LanglandsDual.qPowNeg 2 (Int.castAddHom ℂ) (Multiplicative.ofAdd 1) = 1 / 2 := by
  simp [LanglandsDual.qPowNeg, Complex.exp_neg, Complex.exp_log (two_ne_zero : (2 : ℂ) ≠ 0)]

/-- Degenerate: `q^{-0} = 1`, the trivial point of `T̂(ℂ)`. -/
theorem qPowNeg_zero {Xd : Type*} [AddCommGroup Xd] (q : ℕ) :
    LanglandsDual.qPowNeg q (0 : Xd →+ ℂ) = 1 := by
  ext μ; simp [LanglandsDual.qPowNeg]

/-- Characterisation: `c(π_{v,λ})` projects to `Frob_v` in `Γ_{F'_v/F_v} = ℤ/n`. -/
theorem map_rightHom_satakeParameter {ι Xd Yd : Type*} [Finite ι] [AddCommGroup Xd]
    [AddCommGroup Yd] [Module.Finite ℤ Xd] [Module.Finite ℤ Yd] {Hd : Type} [CommRing Hd]
    [HopfAlgebra ℂ Hd] (Gd : SplitReductiveGroup ℂ Hd ι Xd Yd) (n : ℕ)
    (θ : Aut (convPointsFunctor ℂ Hd)) (hθ : θ ^ n = 1) (q : ℕ) (ν : Xd →+ ℂ) :
    ConjClasses.map SemidirectProduct.rightHom (LanglandsDual.satakeParameter Gd n θ hθ q ν) =
      ConjClasses.mk (Multiplicative.ofAdd 1) := by
  change ConjClasses.mk (SemidirectProduct.rightHom (_ * _)) = _
  congr 1
  exact one_mul _

/-- Agreement (`ConjClasses.mk`): `c(π_{v,0})`, for `λ = 0`, is the class of `1 ⋊ Frob_v`. -/
theorem satakeParameter_zero {ι Xd Yd : Type*} [Finite ι] [AddCommGroup Xd] [AddCommGroup Yd]
    [Module.Finite ℤ Xd] [Module.Finite ℤ Yd] {Hd : Type} [CommRing Hd] [HopfAlgebra ℂ Hd]
    (Gd : SplitReductiveGroup ℂ Hd ι Xd Yd) (n : ℕ) (θ : Aut (convPointsFunctor ℂ Hd))
    (hθ : θ ^ n = 1) (q : ℕ) :
    LanglandsDual.satakeParameter Gd n θ hθ q 0 =
      ConjClasses.mk (SemidirectProduct.inl (show (convPointsFunctor ℂ Hd).obj (.of ℂ ℂ) from
        torusPoint (Gd.torus : Hd →ₐ[ℂ] AddMonoidAlgebra ℂ Xd) 1) *
        SemidirectProduct.inr (Multiplicative.ofAdd 1)) := by
  rw [LanglandsDual.satakeParameter, qPowNeg_zero]

/-- Test (`GL(1)`, `Ĝ = 𝔾_m` split, `n = 1`, `θ = 1`): `c(π_{v,λ})` is the class of the point
`q^{-λ}` of `𝔾_m(ℂ)` (`Frob_v` is trivial). -/
theorem satakeParameter_gm (q : ℕ) (ν : ℤ →+ ℂ) :
    LanglandsDual.satakeParameter (LGroupGeometricSanity.splitTorus ℂ) 1 1 (one_pow 1) q ν =
      ConjClasses.mk (SemidirectProduct.inl
        (show (convPointsFunctor ℂ (AddMonoidAlgebra ℂ ℤ)).obj (.of ℂ ℂ) from
          torusPoint (AlgHom.id ℂ (AddMonoidAlgebra ℂ ℤ)) (LanglandsDual.qPowNeg q ν))) := by
  rw [LanglandsDual.satakeParameter]
  congr 1
  rw [frobenius_eq_one_of_split, mul_one]
  rfl

/-- Test (`GL(1)`, `q = 2`): `λ(1) = 0` and `λ(1) = 1` give different Satake classes
(`q^{-λ}(1) = 1` against `1/2`). -/
theorem satakeParameter_gm_ne :
    LanglandsDual.satakeParameter (LGroupGeometricSanity.splitTorus ℂ) 1 1 (one_pow 1) 2 0 ≠
      LanglandsDual.satakeParameter (LGroupGeometricSanity.splitTorus ℂ) 1 1 (one_pow 1) 2
        (Int.castAddHom ℂ) := by
  rw [satakeParameter_gm, satakeParameter_gm, Ne, ConjClasses.mk_eq_mk_iff_isConj]
  intro h
  have hb := inl_bijective_of_split (1 : Aut (convPointsFunctor ℂ (AddMonoidAlgebra ℂ ℤ)))
    (one_pow 1) (.of ℂ ℂ)
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  obtain ⟨c, rfl⟩ := hb.2 c
  rw [← map_inv, ← map_mul, ← map_mul] at hc
  have h1 := isConj_iff.2 ⟨c, SemidirectProduct.inl_injective hc⟩
  have h2 := isConj_iff_eq.1 (MonoidHom.map_isConj (evalPt ℂ ℂ) h1)
  have h3 : LanglandsDual.qPowNeg 2 (0 : ℤ →+ ℂ) (Multiplicative.ofAdd 1) =
      LanglandsDual.qPowNeg 2 (Int.castAddHom ℂ) (Multiplicative.ofAdd 1) :=
    (val_evalPt_torusPoint ℂ ℂ _).symm.trans
      ((congrArg Units.val h2).trans (val_evalPt_torusPoint ℂ ℂ _))
  rw [qPowNeg_zero, qPowNeg_two, MonoidHom.one_apply] at h3
  norm_num at h3

/-- Agreement (`Filter.Germ.ofFun`): `c(π)` is the germ of `v ↦ ι_v(c_v)`. -/
theorem satakeFamily_eq_ofFun {V L : Type*} [Group L] {Lv : V → Type*} [∀ v, Group (Lv v)]
    (ι : ∀ v, Lv v →* L) (c : ∀ v, ConjClasses (Lv v)) :
    LanglandsDual.satakeFamily ι c =
      Filter.Germ.ofFun (l := Filter.cofinite) fun v => ConjClasses.map (ι v) (c v) :=
  rfl

/-- Characterisation (independence of `S`): local data agreeing off a finite set give the same
family. -/
theorem satakeFamily_congr {V L : Type*} [Group L] {Lv : V → Type*} [∀ v, Group (Lv v)]
    (ι : ∀ v, Lv v →* L) (c c' : ∀ v, ConjClasses (Lv v)) (h : {v | c v ≠ c' v}.Finite) :
    LanglandsDual.satakeFamily ι c = LanglandsDual.satakeFamily ι c' :=
  Filter.Germ.coe_eq.2 (Filter.eventually_cofinite.2
    (h.subset fun v hv hc => hv (congrArg (ConjClasses.map (ι v)) hc)))

/-- Characterisation (canonical conjugacy class of embeddings): conjugating each `ι_v` does not
change `c(π)`. -/
theorem satakeFamily_conj {V L : Type*} [Group L] {Lv : V → Type*} [∀ v, Group (Lv v)]
    (ι : ∀ v, Lv v →* L) (g : V → L) (c : ∀ v, ConjClasses (Lv v)) :
    LanglandsDual.satakeFamily (fun v => (MulAut.conj (g v)).toMonoidHom.comp (ι v)) c =
      LanglandsDual.satakeFamily ι c := by
  refine congrArg Filter.Germ.ofFun (funext fun v => ?_)
  obtain ⟨a, ha⟩ := ConjClasses.mk_surjective (c v)
  rw [← ha]
  change ConjClasses.mk _ = ConjClasses.mk _
  exact ConjClasses.mk_eq_mk_iff_isConj.2
    (isConj_iff.2 ⟨(g v)⁻¹, by simp [MulAut.conj_apply, mul_assoc]⟩)

/-- Test (non-degeneracy): on `V = ℕ`, `L = ℤ/2`, the constant local classes `1` and `Frob`
give different families. -/
theorem satakeFamily_ne :
    LanglandsDual.satakeFamily (V := ℕ) (fun _ => MonoidHom.id (Multiplicative (ZMod 2)))
        (fun _ => ConjClasses.mk 1) ≠
      LanglandsDual.satakeFamily (fun _ => MonoidHom.id (Multiplicative (ZMod 2)))
        (fun _ => ConjClasses.mk (Multiplicative.ofAdd 1)) := by
  intro h
  obtain ⟨v, hv⟩ := (Filter.Germ.coe_eq.1 h).exists
  change ConjClasses.mk 1 = ConjClasses.mk (Multiplicative.ofAdd 1) at hv
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq] at hv
  exact absurd hv (by decide)

end LGroupDualSanity
