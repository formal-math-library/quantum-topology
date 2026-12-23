import Canon.NumberTheory.Automorphic.LGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.Topology.Algebra.Constructions

noncomputable section

universe u

open CategoryTheory
open scoped TensorProduct

/-- `ℤ` with `ℤˣ = {±1}` acting by multiplication: the cocharacter module of a norm-one torus. -/
abbrev normOneSignRep : Rep ℤ ℤˣ :=
  Rep.of ((algebraMap ℤ (Module.End ℤ ℤ)).toMonoidHom.comp (Units.coeHom ℤ))

/-- `^L T` for `normOneSignRep`, with `Γ = ℤˣ` discrete (test object). -/
instance : TopologicalSpace normOneSignRep.LGroup :=
  @Rep.instTopologicalSpaceLGroup ℤˣ _ normOneSignRep ⊥

/-- `ℤ` with the trivial group acting: the cocharacter module of `𝔾_m` over a field with trivial
absolute Galois group. -/
abbrev trivRep : Rep ℤ Unit := Rep.trivial ℤ Unit ℤ

/-- The projection `^L T → T^(ℂ)`, a homomorphism since `Γ` is trivial. -/
def trivLeftHom : trivRep.LGroup →* (Multiplicative ℤ →* ℂˣ) where
  toFun x := x.left
  map_one' := rfl
  map_mul' x y := by
    show (x * y).left = x.left * y.left
    rw [SemidirectProduct.mul_left, Subsingleton.elim x.right 1, map_one]
    rfl

/-- The representation `r(t, σ) = t(1)` of `^L 𝔾_m` on `ℂ` (the standard one). -/
def stdRep : Representation ℂ trivRep.LGroup ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp
    ((Units.coeHom ℂ).comp ((MonoidHom.eval (Multiplicative.ofAdd (1 : ℤ))).comp trivLeftHom))

/-- The constant group functor with value `ℤˣ` (a test object with finite `T(K)`). -/
abbrev unitsConst : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0} := (Functor.const _).obj (CommGrpCat.of ℤˣ)

/-- The constant group functor with value `ℤ` (written multiplicatively), a test object whose
cocharacter module is `0` while its character module `Hom(ℤ, (K^s)ˣ)` is not. -/
abbrev intConst (K : Type u) [Field K] : CommAlgCat.{u} K ⥤ CommGrpCat.{u} :=
  (Functor.const _).obj (CommGrpCat.of (ULift.{u} (Multiplicative ℤ)))

/-- No `ℝ`-point of the torus split by `ℂ` with character module `ℤ` (trivial action), i.e. `𝔾_m`,
sends `1` to `1 ⊗ i`: `i` is not fixed by complex conjugation.
Catalogue: nt-def-dual-torus. -/
theorem AlgebraicGroup.ne_I_of_mem_equivariantPoints (f : Multiplicative ℤ →* (ℝ ⊗[ℝ] ℂ)ˣ)
    (hf : f ∈ AlgebraicGroup.equivariantPoints ℂ (Rep.trivial ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ)
      (CommAlgCat.of ℝ ℝ)) :
    (f (.ofAdd 1) : ℝ ⊗[ℝ] ℂ) ≠ 1 ⊗ₜ Complex.I := by
  intro h
  have h1 := congrArg (fun v : (ℝ ⊗[ℝ] ℂ)ˣ => Algebra.TensorProduct.lid ℝ ℂ (v : ℝ ⊗[ℝ] ℂ))
    (hf Complex.conjAe 1)
  change Algebra.TensorProduct.lid ℝ ℂ (f (.ofAdd 1) : ℝ ⊗[ℝ] ℂ) = Algebra.TensorProduct.lid ℝ ℂ
    (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) (Complex.conjAe : ℂ →ₐ[ℝ] ℂ)
      (f (.ofAdd 1) : ℝ ⊗[ℝ] ℂ)) at h1
  rw [h, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul,
    Algebra.TensorProduct.lid_tmul] at h1
  norm_num [Complex.ext_iff] at h1

/-- Degenerate case: the torus with character module `0` is the trivial group.
Catalogue: nt-def-dual-torus. -/
theorem AlgebraicGroup.torusOfCharacters_zero {K : Type u} [Field K] (L : Type u) [CommRing L]
    [Algebra K L] (R : CommAlgCat.{u} K)
    (x : (AlgebraicGroup.torusOfCharacters L (Rep.trivial ℤ (L ≃ₐ[K] L) PUnit.{1})).obj R) :
    x = 1 :=
  Subtype.ext <| MonoidHom.ext fun a => by rw [Subsingleton.elim a 1]; simp

/-- The identity cocharacter `𝔾_m → 𝔾_m` is fixed by every `σ ∈ Gal(K^s/K)`: the Galois action
on `X_*(𝔾_m)` is trivial, as `𝔾_m` is split over `K`.
Catalogue: nt-def-dual-torus. -/
theorem AlgebraicGroup.cocharacterModule_ρ_id {K : Type u} [Field K]
    (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K) :
    (AlgebraicGroup.cocharacterModule (AlgebraicGroup.commMultiplicativeGroup K)).ρ σ (𝟙 _) =
      𝟙 _ :=
  rfl

/-- `X_*(T) = 0` for the constant functor `T = ℤ`: a natural `η : Rˣ → ℤ` takes `u` and `1` to
`η((u, 1))` through the two projections `R × R → R`, so `η = 0`. Gives `Small.{u} X_*(T)`.
Catalogue: nt-def-dual-torus. -/
instance AlgebraicGroup.subsingleton_cocharacterModule_intConst {K : Type u} [Field K] :
    Subsingleton (AlgebraicGroup.cocharacterModule (intConst K)) := by
  have key : ∀ f : Under.forget (CommAlgCat.of K (SeparableClosure K)) ⋙
      AlgebraicGroup.commMultiplicativeGroup K ⋙ CommGrpCat.toAddCommGrp ⟶
      Under.forget (CommAlgCat.of K (SeparableClosure K)) ⋙ intConst K ⋙
        CommGrpCat.toAddCommGrp, f = 0 := by
    intro f
    ext B u
    let C : Under (CommAlgCat.of K (SeparableClosure K)) :=
      Under.mk (CommAlgCat.ofHom (B.hom.hom.prod B.hom.hom) :
        CommAlgCat.of K (SeparableClosure K) ⟶ CommAlgCat.of K (B.right × B.right))
    let p₁ : C ⟶ B := Under.homMk (CommAlgCat.ofHom (AlgHom.fst K B.right B.right)) rfl
    let p₂ : C ⟶ B := Under.homMk (CommAlgCat.ofHom (AlgHom.snd K B.right B.right)) rfl
    let v : (B.right × B.right)ˣ := MulEquiv.prodUnits.symm (u.toMul, 1)
    have e₁ : (f.app B) u = (f.app C) (Additive.ofMul v) :=
      ConcreteCategory.congr_hom (f.naturality p₁) (Additive.ofMul v)
    have e₂ : (f.app B) 0 = (f.app C) (Additive.ofMul v) :=
      ConcreteCategory.congr_hom (f.naturality p₂) (Additive.ofMul v)
    exact e₁.trans (e₂.symm.trans (map_zero _))
  exact ⟨fun f g => (key f).trans (key g).symm⟩

/-- Degenerate case: the dual of the constant functor `T = ℤ` is trivial, `T^(R) = 1`, since
`X^*(T^) = X_*(T) = 0`. With `X^*(T) = Hom(ℤ, (K^s)ˣ) ≠ 0` as character module it would not be.
Catalogue: nt-def-dual-torus. -/
theorem AlgebraicGroup.dualTorus_intConst_eq_one {K : Type u} [Field K] (R : CommAlgCat.{u} K)
    (x : (AlgebraicGroup.dualTorus (intConst K)).obj R) : x = 1 :=
  Subtype.ext <| MonoidHom.ext fun a => by
    have : Subsingleton (Shrink.{u} (AlgebraicGroup.cocharacterModule (intConst K))) :=
      (equivShrink _).symm.subsingleton
    have ha : a = 1 := @Subsingleton.elim
      (Multiplicative (Shrink.{u} (AlgebraicGroup.cocharacterModule (intConst K))))
      inferInstance a 1
    subst ha
    exact MonoidHom.map_one x.1

/-- In `^L T` for the norm-one torus (`ℤˣ` acting on `ℤ` by sign), conjugating `t ∈ T^(ℂ)` by the
nontrivial element of `Γ` inverts it.
Catalogue: nt-con-l-group-langlands-dual-group. -/
theorem Rep.LGroup.conj_inr_neg_one (t : Multiplicative normOneSignRep →* ℂˣ) :
    (SemidirectProduct.inr (-1) * SemidirectProduct.inl t * SemidirectProduct.inr (-1)⁻¹ :
      normOneSignRep.LGroup) = SemidirectProduct.inl t⁻¹ := by
  rw [← SemidirectProduct.inl_aut]
  congr 1
  ext
  simp [Rep.dualTorusAction]

/-- The projection `^L T → Γ` is continuous.
Catalogue: nt-con-l-group-langlands-dual-group. -/
theorem Rep.LGroup.continuous_rightHom {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (A : Rep ℤ Γ) : Continuous (SemidirectProduct.rightHom : A.LGroup →* Γ) := by
  have : Continuous fun x : A.LGroup => ((⇑x.left : Multiplicative A → ℂˣ), x.right) :=
    continuous_induced_dom
  exact continuous_snd.comp this

/-- Degenerate case: for the trivial torus (`A` subsingleton) `T^(ℂ) = Hom(A, ℂˣ)` is trivial, so
the projection `^L T → Γ` is bijective and `^L T ≅ Γ`.
Catalogue: nt-con-l-group-langlands-dual-group. -/
theorem Rep.LGroup.bijective_rightHom_of_subsingleton {Γ : Type*} [Group Γ] (A : Rep ℤ Γ)
    [Subsingleton A] : Function.Bijective (SemidirectProduct.rightHom : A.LGroup →* Γ) :=
  ⟨fun x y h => SemidirectProduct.ext
      (MonoidHom.ext fun a => by rw [Subsingleton.elim a 1, map_one, map_one]) h,
    SemidirectProduct.rightHom_surjective⟩

/-- The trivial parameter `w ↦ (1, π(w))` is admissible.
Catalogue: nt-def-admissible-homomorphism-l-parameter. -/
theorem Rep.LGroup.isLParameter_inr_comp {Γ W : Type*} [Group Γ] [TopologicalSpace Γ] [Group W]
    [TopologicalSpace W] (A : Rep ℤ Γ) (π : W →* Γ) (hπ : Continuous π) :
    (SemidirectProduct.rightHom : A.LGroup →* Γ).IsLParameter π
      ((SemidirectProduct.inr : Γ →* A.LGroup).comp π) :=
  ⟨continuous_induced_rng.2 ((continuous_const :
      Continuous fun _ : W => ((1 : Multiplicative A →* ℂˣ) : Multiplicative A → ℂˣ)).prodMk hπ),
    MonoidHom.ext fun w => SemidirectProduct.rightHom_inr (N := Multiplicative A →* ℂˣ)
      (φ := A.dualTorusAction) (π w)⟩

/-- The trivial homomorphism `W → ^L T` is not admissible when `π` is nontrivial.
Catalogue: nt-def-admissible-homomorphism-l-parameter. -/
theorem Rep.LGroup.not_isLParameter_one {Γ W : Type*} [Group Γ] [TopologicalSpace Γ] [Group W]
    [TopologicalSpace W] (A : Rep ℤ Γ) (π : W →* Γ) (hπ : π ≠ 1) :
    ¬ (SemidirectProduct.rightHom : A.LGroup →* Γ).IsLParameter π 1 := by
  rintro ⟨-, h⟩
  exact hπ (h.symm.trans (MonoidHom.comp_one _))

/-- `n ↦ inl(t)^n` is an admissible `ℤ → ^L T` over `π = 1`. -/
theorem isLParameter_zpowers_inl (t : Multiplicative normOneSignRep →* ℂˣ) :
    (SemidirectProduct.rightHom : normOneSignRep.LGroup →* ℤˣ).IsLParameter
      (1 : Multiplicative ℤ →* ℤˣ)
      (zpowersHom _ (SemidirectProduct.inl t)) :=
  ⟨continuous_of_discreteTopology, MonoidHom.ext fun w => by
    rw [MonoidHom.comp_apply, zpowersHom_apply, map_zpow, SemidirectProduct.rightHom_inl, one_zpow,
      MonoidHom.one_apply]⟩

section Reductive

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {P : RootDatum ι X Y}
  {μ : Γ →* P.Aut}

/-- Split case: where the `*`-action is trivial (`μ σ = 1`), the pinned action of `σ` fixes the
maximal torus `T^ ⊆ Ĝ` and every simple root homomorphism `x_α` of the pinning (so it is the
identity on the big cell of `Ĝ`, and a split `G` has `^L G = Ĝ(ℂ) × Γ`).
Catalogue: nt-con-l-group-langlands-dual-group-of-a-reductive-group. -/
theorem RootPairing.LGroupDatum.action_eq_of_eq_one (D : RootPairing.LGroupDatum P μ) (σ : Γ)
    (hσ : μ σ = 1) :
    (∀ (R : CommAlgCat.{0} ℂ) (t : Multiplicative Y →* R),
      ((D.action σ).hom.app R).hom
          (HopfAlgebra.torusPoint (D.dualGroup.torus : D.Hopf →ₐ[ℂ] AddMonoidAlgebra ℂ Y) t) =
        HopfAlgebra.torusPoint (D.dualGroup.torus : D.Hopf →ₐ[ℂ] AddMonoidAlgebra ℂ Y) t) ∧
    ∀ (i : D.pinning.base.support) (R : CommAlgCat.{0} ℂ) (x : R),
      ((D.action σ).hom.app R).hom (HopfAlgebra.rootPoint (D.pinning.rootHom i) x) =
        HopfAlgebra.rootPoint (D.pinning.rootHom i) x := by
  refine ⟨fun R t => ?_, fun i R x => ?_⟩
  · rw [(D.isPinnedAut σ).1 R t, hσ]
    congr 1
    refine MonoidHom.ext fun y => congrArg t ?_
    change Multiplicative.ofAdd ((RootPairing.Equiv.weightEquiv _ _ D.dualEquiv).symm
      ((RootPairing.Equiv.weightEquiv _ _ D.dualEquiv) y.toAdd)) = y
    rw [LinearEquiv.symm_apply_apply, ofAdd_toAdd]
  · obtain ⟨h, hx⟩ := D.action_rootPoint σ i
    have hi : (⟨_, h⟩ : D.pinning.base.support) = i := Subtype.ext <| by
      change D.dualEquiv.indexEquiv.symm ((μ σ).indexEquiv (D.dualEquiv.indexEquiv i)) = i
      rw [hσ]
      exact Equiv.symm_apply_apply _ _
    rw [hx R x, hi]

/-- In `^L G`, conjugation by `σ ∈ Γ` is the Galois action on `Ĝ(ℂ)`.
Catalogue: nt-con-l-group-langlands-dual-group-of-a-reductive-group. -/
theorem RootPairing.LGroupDatum.conj_inr (D : RootPairing.LGroupDatum P μ) (σ : Γ)
    (g : (HopfAlgebra.convPointsFunctor ℂ D.Hopf).obj (.of ℂ ℂ)) :
    (SemidirectProduct.inr σ * SemidirectProduct.inl g * SemidirectProduct.inr σ⁻¹ : D.LGroup) =
      SemidirectProduct.inl (((D.action σ).hom.app (.of ℂ ℂ)).hom g) :=
  (SemidirectProduct.inl_aut σ g).symm

/-- The projection `^L G → Γ` is continuous.
Catalogue: nt-con-l-group-langlands-dual-group-of-a-reductive-group. -/
theorem RootPairing.LGroupDatum.continuous_rightHom (D : RootPairing.LGroupDatum P μ) :
    Continuous (SemidirectProduct.rightHom : D.LGroup →* Γ) := by
  have : Continuous fun x : D.LGroup =>
      ((fun h : D.Hopf => ((show HopfAlgebra.Points ℂ D.Hopf ℂ from x.left) :
        WithConv (D.Hopf →ₐ[ℂ] ℂ)).ofConv h), x.right) :=
    continuous_induced_dom
  exact continuous_snd.comp this

end Reductive

/-- The sign character of the finite group `T(ℚ) = ℤˣ` is not unramified: `ℤˣ` is compact.
Catalogue: nt-def-unramified-character-3. -/
theorem AlgebraicGroup.not_isUnramifiedCharacter_sign :
    ¬ AlgebraicGroup.IsUnramifiedCharacter unitsConst
      (Units.map (Int.castRingHom ℂ : ℤ →* ℂ) : ℤˣ →* ℂˣ) := by
  rintro ⟨-, h⟩
  have : Finite (unitsConst.obj (.of ℚ ℚ)) := inferInstanceAs (Finite ℤˣ)
  have h1 := h ⊤ (@Set.Finite.isCompact _ (AlgebraicGroup.pointsTopology unitsConst (.of ℚ ℚ)) _
    (Set.toFinite _)) (-1 : ℤˣ) (Subgroup.mem_top _)
  have h2 : ((Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (-1 : ℤˣ) : ℂˣ) : ℂ) = -1 := by simp
  rw [h1] at h2
  norm_num at h2

/-- Degenerate case: the trivial character is unramified.
Catalogue: nt-def-unramified-character-3. -/
theorem AlgebraicGroup.isUnramifiedCharacter_one {K : Type u} [Field K] [TopologicalSpace K]
    (T : CommAlgCat.{u} K ⥤ CommGrpCat.{u}) : AlgebraicGroup.IsUnramifiedCharacter T 1 := by
  let _ := AlgebraicGroup.pointsTopology T (.of K K)
  exact ⟨(continuous_const : Continuous fun _ : T.obj (.of K K) => (1 : ℂˣ)), fun _ _ _ _ => rfl⟩

/-- A lift `χ̃` forces `χ(x) = 1` for `x ∈ T(K)` matching the zero cocharacter at `ϖ`.
Catalogue: nt-def-unramified-character-3. -/
theorem AlgebraicGroup.IsUnramifiedLift.eq_one {K : Type u} [Field K] [TopologicalSpace K]
    {T : CommAlgCat.{u} K ⥤ CommGrpCat.{u}} {χ : T.obj (.of K K) →* ℂˣ}
    {ϖ : (AlgebraicGroup.commMultiplicativeGroup K).obj (.of K K)}
    {t : Multiplicative (AlgebraicGroup.cocharacterModule T) →* ℂˣ}
    (h : AlgebraicGroup.IsUnramifiedLift T χ ϖ t) (x : T.obj (.of K K))
    (hx : Additive.ofMul ((T.map (CommAlgCat.ofHom (Algebra.ofId K (SeparableClosure K)))).hom x) =
      ((0 : AlgebraicGroup.cocharacterModule T).app (Under.mk (𝟙 _))).hom (Additive.ofMul
        (((AlgebraicGroup.commMultiplicativeGroup K).map
          (CommAlgCat.ofHom (Algebra.ofId K (SeparableClosure K)))).hom ϖ))) : χ x = 1 := by
  have := h 0 (fun σ => map_zero _) x hx
  rw [← this, ofAdd_zero, map_one]

/-- For `^L 𝔾_m` and its standard representation, `L(s,χ,r) = (1 - χ̃(1) q^{-s})⁻¹`, the
Euler factor of the Hecke L-series (`= (1 - q^{-s})⁻¹` for trivial `χ`).
Catalogue: nt-def-l-series-of-an-unramified-character-and-a-representation-of. -/
theorem Rep.unramifiedLFactor_stdRep (t : Multiplicative ℤ →* ℂˣ) (q : ℕ) (s : ℂ) :
    trivRep.unramifiedLFactor stdRep t () q s = (1 - (t (.ofAdd 1) : ℂ) * (q : ℂ) ^ (-s))⁻¹ := by
  have hl : ((SemidirectProduct.inl t * SemidirectProduct.inr ()) : trivRep.LGroup).left = t := by
    simp
  have hr : stdRep (SemidirectProduct.inl t * SemidirectProduct.inr ()) =
      (t (.ofAdd 1) : ℂ) • LinearMap.id := by
    show algebraMap ℂ (Module.End ℂ ℂ) (((SemidirectProduct.inl t * SemidirectProduct.inr ()) :
      trivRep.LGroup).left (.ofAdd 1) : ℂ) = _
    rw [hl, Module.algebraMap_end_eq_smul_id]
  have h2 : (1 : Module.End ℂ ℂ) - (q : ℂ) ^ (-s) • ((t (.ofAdd 1) : ℂ) • LinearMap.id) =
      (1 - (t (.ofAdd 1) : ℂ) * (q : ℂ) ^ (-s)) • LinearMap.id := by
    ext
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul]
    ring
  rw [Rep.unramifiedLFactor, hr, h2, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self,
    pow_one, mul_one]

/-- Degenerate case: on the zero space every local factor is `1`.
Catalogue: nt-def-l-series-of-an-unramified-character-and-a-representation-of. -/
theorem Rep.unramifiedLFactor_of_subsingleton {Γ : Type*} [Group Γ] (A : Rep ℤ Γ)
    (r : Representation ℂ A.LGroup PUnit.{1}) (t : Multiplicative A →* ℂˣ) (σ : Γ) (q : ℕ)
    (s : ℂ) : A.unramifiedLFactor r t σ q s = 1 := by
  rw [Rep.unramifiedLFactor, LinearMap.det_eq_one_of_subsingleton, inv_one]

/-- With one place and `S = ∅`, `L^S(s,χ,r)` is the single Euler factor `(1 - χ̃(1) q^{-s})⁻¹`.
Catalogue: nt-def-automorphic-l-series-l-s-s-r-of-a-torus-character. -/
theorem Rep.partialLSeries_empty (t : Multiplicative ℤ →* ℂˣ) (q : ℕ) (s : ℂ) :
    trivRep.partialLSeries stdRep (∅ : Finset Unit) (fun _ => t) (fun _ => ()) (fun _ => q) s =
      (1 - (t (.ofAdd 1) : ℂ) * (q : ℂ) ^ (-s))⁻¹ := by
  rw [Rep.partialLSeries, tprod_eq_mulSingle ⟨(), by simp⟩
    fun b hb => absurd (Subsingleton.elim b _) hb]
  exact Rep.unramifiedLFactor_stdRep t q s

/-- Degenerate case: when `S` contains every place, `L^S(s,χ,r) = 1` (the empty product).
Catalogue: nt-def-automorphic-l-series-l-s-s-r-of-a-torus-character. -/
theorem Rep.partialLSeries_univ (t : Multiplicative ℤ →* ℂˣ) (q : ℕ) (s : ℂ) :
    trivRep.partialLSeries stdRep ({()} : Finset Unit) (fun _ => t) (fun _ => ()) (fun _ => q) s =
      1 := by
  have : IsEmpty {v : Unit // v ∉ ({()} : Finset Unit)} := ⟨fun v => v.2 (by simp)⟩
  exact tprod_empty

end
