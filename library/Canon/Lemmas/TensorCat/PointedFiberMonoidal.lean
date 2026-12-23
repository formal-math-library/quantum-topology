import Canon.Lemmas.TensorCat.PointedDualCoend
import Canon.Lemmas.TensorCat.StrandTwist
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# The monoidal functor from the pointed category of a bicharacter to modules

The functor `TensorCat.Pointed.fiber b` sends every object of the pointed category of a
bicharacter `b` on `G` with scalars in `R` to the module `R` and a morphism to the
multiplication by its scalar.

* `TensorCat.Pointed.fiberMonoidal b`: the functor is monoidal, the isomorphism `R ⊗ R ≅ R`
  being the multiplication.
* `TensorCat.Pointed.μ_map_δ_fiber`: the endomorphism of `R ⊗ R` induced by an endomorphism `t`
  of a tensor product is the multiplication by the scalar of `t`.
* `TensorCat.Pointed.scalar_twistLeft`, `scalar_twistRight`, `scalar_twistMid`: the scalars of
  the double braidings of one strand.
* `TensorCat.Pointed.diag c`: the endomorphism of the free module on `G` that multiplies the
  basis vector of `g` by `c g`.
-/

universe u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {G R : Type u} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- The multiplication `R ⊗ R ≅ R` as an isomorphism of modules. -/
def fiberMul : ModuleCat.of R R ⊗ ModuleCat.of R R ≅ ModuleCat.of R R :=
  (TensorProduct.lid R R).toModuleIso

variable (b) in
/-- The data that make the functor to modules monoidal: the unit is the identity of `R` and the
product `R ⊗ R ≅ R` is the multiplication. -/
def fiberCoreMonoidal : (fiber b).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := fiberMul
  μIso_hom_natural_left f X' := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro (r : R) (s : R)
    change (scalar f * r) * s = scalar (f ▷ X') * (r * s)
    rw [scalar_whiskerRight, mul_assoc]
  μIso_hom_natural_right X' f := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro (r : R) (s : R)
    change r * (scalar f * s) = scalar (X' ◁ f) * (r * s)
    rw [scalar_whiskerLeft]
    ring
  associativity X Y Z := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃'
    intro (r : R) (s : R) (t : R)
    change scalar (α_ X Y Z).hom * ((r * s) * t) = r * (s * t)
    rw [scalar_associator_hom, one_mul, mul_assoc]
  left_unitality X := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro (r : R) (s : R)
    change r * s = scalar (λ_ X).hom * (r * s)
    rw [scalar_leftUnitor_hom, one_mul]
  right_unitality X := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro (r : R) (s : R)
    change s * r = scalar (ρ_ X).hom * (r * s)
    rw [scalar_rightUnitor_hom, one_mul, mul_comm]

variable (b) in
/-- The functor from the pointed category to modules is monoidal. -/
@[instance_reducible]
def fiberMonoidal : (fiber b).Monoidal := (fiberCoreMonoidal b).toMonoidal

attribute [local instance] fiberMonoidal

theorem μ_fiber (x y : Pointed b) : μ (fiber b) x y = fiberMul.hom := rfl

theorem δ_fiber (x y : Pointed b) : δ (fiber b) x y = fiberMul.inv := rfl

/-- The functor to modules sends a morphism to the multiplication by its scalar. -/
theorem fiber_map_eq_smul {x y : Pointed b} (f : x ⟶ y) :
    (fiber b).map f = scalar f • 𝟙 (ModuleCat.of R R) := rfl

/-- The endomorphism of `R ⊗ R` that an endomorphism `t` of a tensor product induces through
the functor to modules is the multiplication by the scalar of `t`. -/
theorem μ_map_δ_fiber {x y : Pointed b} (t : x ⊗ y ⟶ x ⊗ y) :
    μ (fiber b) x y ≫ (fiber b).map t ≫ δ (fiber b) x y =
      scalar t • 𝟙 ((fiber b).obj x ⊗ (fiber b).obj y) := by
  refine ModuleCat.MonoidalCategory.tensor_ext ?_
  intro (r : R) (s : R)
  apply (TensorProduct.lid R R).injective
  change TensorProduct.lid R R ((TensorProduct.lid R R).symm (scalar t * (r * s))) =
    TensorProduct.lid R R (scalar t • (r ⊗ₜ[R] s))
  simp

/-- Two multiples of the identity of `R ⊗ R` are equal only when the scalars are. -/
theorem smul_id_tensor_injective {r s : R}
    (h : r • 𝟙 (ModuleCat.of R R ⊗ ModuleCat.of R R) =
      s • 𝟙 (ModuleCat.of R R ⊗ ModuleCat.of R R)) : r = s := by
  have h1 := congrArg (fun p : ModuleCat.of R R ⊗ ModuleCat.of R R ⟶
    ModuleCat.of R R ⊗ ModuleCat.of R R => (fiberMul (R := R)).hom.hom (p.hom (1 ⊗ₜ[R] 1))) h
  change TensorProduct.lid R R (r • ((1 : R) ⊗ₜ[R] (1 : R))) =
    TensorProduct.lid R R (s • ((1 : R) ⊗ₜ[R] (1 : R))) at h1
  simpa using h1

section Twist

attribute [local instance] Pointed.rigidCategory

/-- The double braiding of `x` with the strand `l` of `x ⊗ (l ⊗ m)` has the scalar
`b(x, l) b(l, x)`. -/
theorem scalar_twistLeft (x l m : Pointed b) :
    scalar (twistLeft x l m) = (b.toFun x.deg l.deg : R) * b.toFun l.deg x.deg := by
  simp [twistLeft]

/-- The double braiding of the strand `m` of `(l ⊗ m) ⊗ x` with `x` has the scalar
`b(m, x) b(x, m)`. -/
theorem scalar_twistRight (l m x : Pointed b) :
    scalar (twistRight l m x) = (b.toFun m.deg x.deg : R) * b.toFun x.deg m.deg := by
  simp [twistRight]

/-- The double braiding of the strands `m` and `n` of `(l ⊗ m) ⊗ (n ⊗ p)` has the scalar
`b(m, n) b(n, m)`. -/
theorem scalar_twistMid (l m n p : Pointed b) :
    scalar (twistMid l m n p) = (b.toFun m.deg n.deg : R) * b.toFun n.deg m.deg := by
  simp [twistMid, twistLeft]

end Twist

/-- The endomorphism of the free module on `G` that multiplies the basis vector of `g` by
`c g`. -/
noncomputable def diag (c : G → R) : (G →₀ R) →ₗ[R] (G →₀ R) :=
  Finsupp.lsum R fun g => c g • (Finsupp.lsingle g : R →ₗ[R] G →₀ R)

omit [AddCommGroup G] in
theorem diag_single (c : G → R) (g : G) (r : R) :
    diag c (Finsupp.single g r) = Finsupp.single g (c g * r) := by
  rw [diag, Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single,
    smul_eq_mul]

omit [AddCommGroup G] in
/-- The basis vector of `g` followed by `diag c` is `c g` times the basis vector. -/
theorem lsingle_comp_diag (c : G → R) (g : G) :
    ModuleCat.ofHom (Finsupp.lsingle (M := R) (R := R) g) ≫ ModuleCat.ofHom (diag c) =
      c g • ModuleCat.ofHom (Finsupp.lsingle (M := R) (R := R) g) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
  change diag c (Finsupp.single g r) = c g • Finsupp.single g r
  rw [diag_single, Finsupp.smul_single, smul_eq_mul]

omit [AddCommGroup G] in
/-- The basis vector of `g` is a split monomorphism: the coefficient of `g` is a
retraction. -/
theorem lsingle_comp_lapply (g : G) :
    ModuleCat.ofHom (Finsupp.lsingle (M := R) (R := R) g) ≫
      ModuleCat.ofHom (Finsupp.lapply (M := R) (R := R) g) = 𝟙 (ModuleCat.of R R) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
  change (Finsupp.single g r : G →₀ R) g = r
  rw [Finsupp.single_eq_same]

omit [AddCommGroup G] in
/-- Two multiples of `1 ⊗ e_g` in `R ⊗ R[G]` are equal only when the scalars are. -/
theorem smul_one_tmul_single_injective (g : G) {r s : R}
    (h : r • ((1 : R) ⊗ₜ[R] (Finsupp.single g 1 : G →₀ R)) =
      s • ((1 : R) ⊗ₜ[R] (Finsupp.single g 1 : G →₀ R))) : r = s := by
  have h1 := congrArg (fun v => TensorProduct.lid R R
    (TensorProduct.map LinearMap.id (Finsupp.lapply (R := R) (M := R) g) v)) h
  simpa using h1

omit [AddCommGroup G] in
/-- Two multiples of `e_g ⊗ 1` in `R[G] ⊗ R` are equal only when the scalars are. -/
theorem smul_single_tmul_one_injective (g : G) {r s : R}
    (h : r • ((Finsupp.single g 1 : G →₀ R) ⊗ₜ[R] (1 : R)) =
      s • ((Finsupp.single g 1 : G →₀ R) ⊗ₜ[R] (1 : R))) : r = s := by
  have h1 := congrArg (fun v => TensorProduct.lid R R
    (TensorProduct.map (Finsupp.lapply (R := R) (M := R) g) LinearMap.id v)) h
  simpa using h1

omit [AddCommGroup G] in
/-- Two multiples of `e_l ⊗ e_m` in `R[G] ⊗ R[G]` are equal only when the scalars are. -/
theorem smul_single_tmul_single_injective (l m : G) {r s : R}
    (h : r • ((Finsupp.single l 1 : G →₀ R) ⊗ₜ[R] (Finsupp.single m 1 : G →₀ R)) =
      s • ((Finsupp.single l 1 : G →₀ R) ⊗ₜ[R] (Finsupp.single m 1 : G →₀ R))) : r = s := by
  have h1 := congrArg (fun v => TensorProduct.lid R R
    (TensorProduct.map (Finsupp.lapply (R := R) (M := R) l)
      (Finsupp.lapply (R := R) (M := R) m) v)) h
  simpa using h1

section Coend

attribute [local instance] Pointed.rigidCategory

/-- The morphism `i_L` of the coend of the pointed category in modules: the basis vector of the
degree of `L` in the free module on `G` (`TensorCat.Pointed.isDualCoend_fiber`). -/
noncomputable abbrev coendLeg (L : Pointed b) :
    (fiber b).obj (L ⊗ (ᘁL : Pointed b)) ⟶ ModuleCat.of R (G →₀ R) :=
  ModuleCat.ofHom (Finsupp.lsingle L.deg)

/-- The endomorphism of `R ⊗ R` induced by an endomorphism `t` of a tensor product, followed
by a morphism `f`, is the scalar of `t` times `f`. -/
theorem μ_map_δ_fiber_comp {x y : Pointed b} (t : x ⊗ y ⟶ x ⊗ y) {Z : ModuleCat.{u} R}
    (f : (fiber b).obj x ⊗ (fiber b).obj y ⟶ Z) :
    (μ (fiber b) x y ≫ (fiber b).map t ≫ δ (fiber b) x y) ≫ f = scalar t • f := by
  rw [μ_map_δ_fiber, Linear.smul_comp, Category.id_comp]

theorem coendLeg_comp_diag (L : Pointed b) (c : G → R) :
    coendLeg L ≫ ModuleCat.ofHom (diag c) = c L.deg • coendLeg L :=
  lsingle_comp_diag c L.deg

/-- The coefficient of the degree of `L`: a retraction of `i_L`. -/
noncomputable abbrev coendRetraction (L : Pointed b) :
    ModuleCat.of R (G →₀ R) ⟶ (fiber b).obj (L ⊗ (ᘁL : Pointed b)) :=
  ModuleCat.ofHom (Finsupp.lapply L.deg)

theorem coendLeg_comp_coendRetraction (L : Pointed b) :
    coendLeg L ≫ coendRetraction L = 𝟙 ((fiber b).obj (L ⊗ (ᘁL : Pointed b))) :=
  lsingle_comp_lapply L.deg

theorem whiskerLeft_coendLeg_comp_diag (x L : Pointed b) (c : G → R) :
    (fiber b).obj x ◁ coendLeg L ≫ (fiber b).obj x ◁ ModuleCat.ofHom (diag c) =
      c L.deg • ((fiber b).obj x ◁ coendLeg L) := by
  rw [← MonoidalCategory.whiskerLeft_comp, coendLeg_comp_diag, MonoidalLinear.whiskerLeft_smul]

theorem coendLeg_whiskerRight_comp_diag (L x : Pointed b) (c : G → R) :
    coendLeg L ▷ (fiber b).obj x ≫ ModuleCat.ofHom (diag c) ▷ (fiber b).obj x =
      c L.deg • (coendLeg L ▷ (fiber b).obj x) := by
  rw [← MonoidalCategory.comp_whiskerRight, coendLeg_comp_diag, MonoidalLinear.smul_whiskerRight]

/-- Two multiples of `X ⊗ i_L` are equal only when the scalars are. -/
theorem smul_whiskerLeft_coendLeg_injective (x L : Pointed b) {r s : R}
    (h : r • ((fiber b).obj x ◁ coendLeg L) = s • ((fiber b).obj x ◁ coendLeg L)) : r = s := by
  have h1 := congrArg (fun p => p ≫ (fiber b).obj x ◁ coendRetraction L) h
  simp only [Linear.smul_comp, ← MonoidalCategory.whiskerLeft_comp,
    coendLeg_comp_coendRetraction, MonoidalCategory.whiskerLeft_id] at h1
  exact smul_id_tensor_injective h1

/-- Two multiples of `i_L ⊗ X` are equal only when the scalars are. -/
theorem smul_coendLeg_whiskerRight_injective (L x : Pointed b) {r s : R}
    (h : r • (coendLeg L ▷ (fiber b).obj x) = s • (coendLeg L ▷ (fiber b).obj x)) : r = s := by
  have h1 := congrArg (fun p => p ≫ coendRetraction L ▷ (fiber b).obj x) h
  simp only [Linear.smul_comp, ← MonoidalCategory.comp_whiskerRight,
    coendLeg_comp_coendRetraction, MonoidalCategory.id_whiskerRight] at h1
  exact smul_id_tensor_injective h1

/-- Two multiples of `i_L ⊗ i_M` are equal only when the scalars are. -/
theorem smul_coendLeg_tensorHom_injective (L M : Pointed b) {r s : R}
    (h : r • (coendLeg L ⊗ₘ coendLeg M) = s • (coendLeg L ⊗ₘ coendLeg M)) : r = s := by
  have h1 := congrArg (fun p => p ≫ (coendRetraction L ⊗ₘ coendRetraction M)) h
  simp only [Linear.smul_comp, tensorHom_comp_tensorHom, coendLeg_comp_coendRetraction,
    id_tensorHom_id] at h1
  exact smul_id_tensor_injective h1

/-- The morphisms `i_L` into a free module with one more basis vector, which none of them
reaches: this module is not the coend. -/
noncomputable abbrev coendLegSome (L : Pointed b) :
    (fiber b).obj (L ⊗ (ᘁL : Pointed b)) ⟶ ModuleCat.of R (Option G →₀ R) :=
  ModuleCat.ofHom (Finsupp.lsingle (some L.deg))

/-- Over a non-trivial ring the free module on `G` with one more basis vector is not the coend
of the pointed category: the morphisms `i_L` are not jointly epimorphic. -/
theorem not_isDualCoend_fiber_some [Nontrivial R] :
    ¬ IsDualCoend (fiber b) (ModuleCat.of R (Option G →₀ R)) coendLegSome := by
  intro h
  have h0 : ModuleCat.ofHom (Finsupp.lapply (R := R) (M := R) (none : Option G)) =
      ModuleCat.ofHom 0 := by
    refine h.hom_ext fun L => ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    change (Finsupp.single (some L.deg) r : Option G →₀ R) none = 0
    exact Finsupp.single_eq_of_ne (by simp)
  have h1 := congrArg (fun p : ModuleCat.of R (Option G →₀ R) ⟶ ModuleCat.of R R =>
    p.hom (Finsupp.single none 1)) h0
  change (Finsupp.single (none : Option G) (1 : R)) none = 0 at h1
  rw [Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

/-- Over a non-trivial ring the zero module, with the zero morphisms, is not the coend of the
pointed category: the basis vectors of the free module on `G` do not factor through it. -/
theorem not_isDualCoend_fiber_zero [Nontrivial R] :
    ¬ IsDualCoend (fiber b) (ModuleCat.of R PUnit.{u + 1}) fun _ => 0 := by
  intro h
  obtain ⟨d, hd, -⟩ := h.2 (coendLeg (b := b)) isDualCoend_fiber.1
  have h1 := hd (𝟙_ (Pointed b))
  rw [Limits.zero_comp] at h1
  have h2 := congrArg (fun p => p ≫ coendRetraction (𝟙_ (Pointed b))) h1
  simp only [Limits.zero_comp, coendLeg_comp_coendRetraction] at h2
  have h3 := congrArg (fun p : ModuleCat.of R R ⟶ ModuleCat.of R R => p.hom (1 : R)) h2
  change (0 : R) = 1 at h3
  exact zero_ne_one h3

end Coend

end Pointed


end TensorCat
