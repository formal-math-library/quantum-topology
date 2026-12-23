import Canon.Lemmas.Links3.Proofs.Skein.Tangles.CapRibbons
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Caps
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.ExchangeStates
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.ExchangeTriples
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.SkeinTripleCores
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Stacks
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.TrivialLoop
import Canon.Lemmas.Skein.StatedAlgebra

/-!
# The stated skein algebra of framed curves and of bands

The stated skein algebra of a surface is made from framed curves in the thickened surface, or from
bands.  Both are quotients of the free module on the isotopy classes, by corresponding relations, so
the two algebras are isomorphic.

## Main results

* `Published3.Links.Tangles.image_relators`: the relations agree.
* `Published3.Links.Tangles.statedSkeinEquiv`: the isomorphism.
* `Published3.Links.Tangles.statedSkeinEquiv_mk`: its values at tangles.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein (TangleClass freeClass kauffmanRelators boundaryRelators TangleModule)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R]
  (u : Rˣ) {α : Canon.Skein.StatedTangle F}
  {T : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ}

/-- The free modules on the isotopy classes of stated tangles. -/
def freeEquiv :
    TangleModule F R ≃ₗ[R] (Skein.StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ →₀ R) :=
  (MonoidAlgebra.coeffLinearEquiv R).trans (Finsupp.domLCongr (classMulEquiv o.toOther).toEquiv)

/-- The image of a multiple of an isotopy class. -/
theorem freeEquiv_single (γ : TangleClass F) (r : R) : freeEquiv o R (MonoidAlgebra.single γ r) =
    Finsupp.single (classMulEquiv o.toOther γ) r := by
  simp [freeEquiv]

variable {o R} in
/-- The image of the isotopy class of a tangle. -/
theorem freeEquiv_freeClass (h : Represents α T) :
    freeEquiv o R (freeClass R α) = Finsupp.single (Quot.mk _ T) 1 := by
  rw [freeClass, freeEquiv_single, classMulEquiv_mk _ h]
  rfl

/-- **The relations agree.** -/
theorem image_relators : freeEquiv o R '' (kauffmanRelators o.toOther (u ^ 2) ∪
    boundaryRelators o.toOther u) = Skein.statedSkeinRelators o R u := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, (⟨α, αA, αB, h, rfl⟩ | ⟨β, α, h, rfl⟩) | (⟨β, α, h, rfl⟩ | ⟨ε, β, α, h, rfl⟩) |
      ⟨α, α', β, h, rfl⟩, rfl⟩
    · obtain ⟨T, TA, TB, h1, h2, h3, h4⟩ := exists_isSkeinTriple o h
      refine .inl (.inl (.inl (.inl ⟨T, TA, TB, h4, ?_⟩)))
      simp only [map_sub, map_smul, freeEquiv_freeClass h1, freeEquiv_freeClass h2,
        freeEquiv_freeClass h3]
      rfl
    · obtain ⟨T, T', h1, h2, h3⟩ := exists_isTrivialLoopUnion o h
      refine .inl (.inl (.inl (.inr ⟨T, T', h3, ?_⟩)))
      simp only [map_add, map_smul, freeEquiv_freeClass h1, freeEquiv_freeClass h2, sq]
      rfl
    · obtain ⟨T, T', h1, h2, h3⟩ := exists_isTrivialArcUnion h
      refine .inl (.inl (.inr ⟨T, T', h3, ?_⟩))
      simp only [map_sub, map_smul, freeEquiv_freeClass h1, freeEquiv_freeClass h2]
      rfl
    · obtain ⟨T, T', h1, h2, h3⟩ := exists_isTrivialArcUnion h
      refine .inl (.inr ⟨T, T', ?_, freeEquiv_freeClass h2⟩)
      rcases Int.units_eq_one_or ε with rfl | rfl
      exacts [.inl h3, .inr h3]
    · obtain ⟨T, T', T₃, h1, h2, h3, h4⟩ := exists_isStateExchange o h
      refine .inr ⟨T, T', T₃, h4, ?_⟩
      simp only [map_sub, map_smul, freeEquiv_freeClass h1, freeEquiv_freeClass h2,
        freeEquiv_freeClass h3, Units.val_pow_eq_pow_val]
      rfl
  · rintro _ ((((⟨T, TA, TB, h, rfl⟩ | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩) |
      ⟨T, T', T₃, h, rfl⟩)
    · obtain ⟨α, αA, αB, h1, h2, h3, h4⟩ := exists_isStatedKauffmanTriple o h
      refine ⟨_, .inl (.inl ⟨α, αA, αB, h4, rfl⟩), ?_⟩
      simp only [map_sub, map_smul, freeEquiv_freeClass h1, freeEquiv_freeClass h2,
        freeEquiv_freeClass h3]
      rfl
    · obtain ⟨β, α, h1, h2, h3⟩ := exists_isStatedTrivialLoop o h
      refine ⟨_, .inl (.inr ⟨β, α, h3, rfl⟩), ?_⟩
      simp only [map_add, map_smul, freeEquiv_freeClass h1, freeEquiv_freeClass h2, sq]
      rfl
    · obtain ⟨β, α, h1, h2, h3⟩ := exists_isCapExtension h
      refine ⟨_, .inr (.inl (.inl ⟨β, α, h3, rfl⟩)), ?_⟩
      simp only [map_sub, map_smul, freeEquiv_freeClass h1, freeEquiv_freeClass h2]
      rfl
    · rcases h with h | h <;> obtain ⟨β, α, h1, h2, h3⟩ := exists_isCapExtension h <;>
        exact ⟨_, .inr (.inl (.inr ⟨_, β, α, h3, rfl⟩)), freeEquiv_freeClass h2⟩
    · obtain ⟨α, α', β, h1, h2, h3, h4⟩ := exists_isBoundaryTriple h
      refine ⟨_, .inr (.inr ⟨α, α', β, h4, rfl⟩), ?_⟩
      simp only [map_sub, map_smul, freeEquiv_freeClass h1, freeEquiv_freeClass h2,
        freeEquiv_freeClass h3, Units.val_pow_eq_pow_val]
      rfl

/-- The quotient map of the official algebra. -/
def statedQuotient : (Skein.StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ →₀ R) →ₗ[R]
    Skein.StatedSkein o R u :=
  (Skein.statedSkeinSubmodule o R u).mkQ

/-- The isotopy classes of stated tangles in the official algebra. -/
def classHom : TangleClass F →* Skein.StatedSkein o R u where
  toFun γ := statedQuotient o R u (Finsupp.single (classMulEquiv o.toOther γ) 1)
  map_one' := by
    rw [map_one]
    rfl
  map_mul' γ γ' := by
    rw [map_mul]
    obtain ⟨T, hT⟩ := Quot.exists_rep (classMulEquiv o.toOther γ)
    obtain ⟨T', hT'⟩ := Quot.exists_rep (classMulEquiv o.toOther γ')
    rw [← hT, ← hT']
    exact (Skein.StatedSkein.mk_mul_mk o R u T T').symm

/-- The homomorphism of the free module to the official algebra. -/
def freeHom : TangleModule F R →ₐ[R] Skein.StatedSkein o R u :=
  MonoidAlgebra.lift R _ _ (classHom o R u)

/-- The homomorphism is the composite of the two maps. -/
theorem freeHom_apply (x : TangleModule F R) :
    freeHom o R u x = statedQuotient o R u (freeEquiv o R x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single γ r =>
    rw [freeHom, MonoidAlgebra.lift_single, freeEquiv_single, ← mul_one r, ← smul_eq_mul,
      ← Finsupp.smul_single, map_smul, smul_eq_mul, mul_one]
    rfl

/-- The kernel is generated by the relations. -/
theorem ker_freeHom : Canon.Skein.relatorIdeal
    (Canon.Skein.isStackClosed_statedRelators o.toOther u) = RingHom.ker (freeHom o R u) := by
  ext x
  rw [RingHom.mem_ker, freeHom_apply]
  refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm
  rw [Skein.statedSkeinSubmodule, ← image_relators, ← LinearEquiv.coe_coe, Submodule.span_image,
    Submodule.mem_map_equiv, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

/-- The homomorphism is surjective. -/
theorem surjective_freeHom : Function.Surjective (freeHom o R u) := fun y => by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  exact ⟨(freeEquiv o R).symm x, (freeHom_apply o R u _).trans (by
    rw [LinearEquiv.apply_symm_apply]
    rfl)⟩

/-- **The two stated skein algebras are isomorphic.** -/
def statedSkeinEquiv :
    Canon.Skein.StatedSkeinAlgebra (R := R) o.toOther u ≃ₐ[R] Skein.StatedSkein o R u :=
  (Ideal.quotientEquivAlgOfEq R (ker_freeHom o R u)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (surjective_freeHom o R u))

variable {o R u} in
/-- **The isomorphism on tangles.** -/
theorem statedSkeinEquiv_mk (h : Represents α T) :
    statedSkeinEquiv o R u (Canon.Skein.StatedSkeinAlgebra.mk o.toOther u α) =
      Skein.StatedSkein.mk o R u T :=
  (freeHom_apply o R u (freeClass R α)).trans (congrArg _ (freeEquiv_freeClass h))

variable (o' : Canon.ManifoldOrientation (𝓡∂ 2) F)

/-- The isomorphism of the two stated skein algebras of a surface with an orientation in the sense
of the proofs. -/
def skeinEquiv : Canon.Skein.StatedSkeinAlgebra (R := R) o' u ≃ₐ[R]
    Skein.StatedSkein (.ofOther o') R u :=
  statedSkeinEquiv (.ofOther o') R u

variable {o' R u} in
/-- The isomorphism on tangles. -/
theorem skeinEquiv_mk (h : Represents α T) :
    skeinEquiv R u o' (.mk o' u α) = .mk (.ofOther o') R u T :=
  statedSkeinEquiv_mk (o := .ofOther o') h

end Published3.Links.Tangles
