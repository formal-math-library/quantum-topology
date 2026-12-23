import Canon.FieldTheory.MaxCyclotomicReal.ToReal
import Canon.TensorCat.PositiveSpherical
import Canon.TensorCat.TwistPivotal
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PivotalTwistModular
import Canon.Lemmas.TensorCat.PivotalTwistSpherical
import Canon.Lemmas.TensorCat.PositiveTwistFPdim
import Canon.Lemmas.TensorCat.SemisimpleCofan
import Canon.Lemmas.TensorCat.TwistPivotalTrace

/-!
# Positive spherical structures

Lemmas on `TensorCat.IsPositiveSpherical ϕ C`, the positivity of the spherical structure of a
fusion category `C` over `k` for an embedding `ϕ` of the real cyclotomic numbers
`maxCyclotomicReal k` of `k` into the real numbers.

* `TensorCat.natIso_id_ext_of_simple`: in a semisimple category, an automorphism of the identity
  functor is determined by its components on the simple objects.
* `TensorCat.FPdim_out_eq_of_mul_eq_sum`: in a fusion category over an algebraically closed
  field, a positive real function on the classes of simple objects that is `1` on the unit and
  multiplicative for the fusion rules is the Frobenius–Perron dimension.
* `TensorCat.isPositiveSpherical_iff_forall_simple`: positivity may be tested on every simple
  object.
* `TensorCat.IsPositiveSpherical.scalarDim_eq`, `TensorCat.IsPositiveSpherical.pivotalCategory_eq`:
  over an algebraically closed field, two positive spherical structures have the same
  dimensions, the squared norm of a simple object being the square of its dimension for
  both (formula (7) of Drinfeld–Gelaki–Nikshych–Ostrik), and are equal.
* `TensorCat.IsPositiveSpherical.map_scalarDim_eq_FPdim`,
  `TensorCat.IsPositiveSpherical.map_squaredNorm_eq_FPdim_sq`: the image of the dimension of a
  simple object is its Frobenius–Perron dimension (formula (10)), and the image of its squared
  norm is the square of that dimension (formula (9)).
* `TensorCat.IsPositiveSpherical.isPositiveTwist_pivotalTwist_of_map_eq`,
  `TensorCat.IsPositiveSpherical.isPositiveTwist_pivotalTwist`: in a braided category, the twist
  of a positive spherical structure is a positive ribbon structure, in the sense of
  `TensorCat.IsPositiveTwist`, for every homomorphism from `k` to `ℂ` that restricts to the
  embedding on `maxCyclotomicReal k`; over `ℂ`, for the inclusion of the real cyclotomic
  numbers into `ℝ` and the identity of `ℂ`.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

section Semisimple

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsSemisimple C]

/-- Two automorphisms of the identity functor of a semisimple category that agree on the simple
objects are equal: a morphism out of a direct sum is determined by its restrictions to the
summands. -/
theorem natIso_id_ext_of_simple {η η' : 𝟭 C ≅ 𝟭 C}
    (h : ∀ S : C, Simple S → η.hom.app S = η'.hom.app S) : η = η' := by
  ext X
  obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ :=
    (IsSemisimple.isSemisimpleObject X).exists_cofan
  have hpt : η.hom.app c.pt = η'.hom.app c.pt := by
    refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
    have h1 := η.hom.naturality (c.inj i)
    have h2 := η'.hom.naturality (c.inj i)
    simp only [Functor.id_obj, Functor.id_map] at h1 h2
    rw [h1, h2, h (S i) (hS i)]
  have hnat : ∀ ζ : 𝟭 C ≅ 𝟭 C, ζ.hom.app X = e.hom ≫ ζ.hom.app c.pt ≫ e.inv := by
    intro ζ
    have := ζ.hom.naturality e.hom
    simp only [Functor.id_obj, Functor.id_map] at this
    rw [← Category.assoc, this, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hnat η, hnat η', hpt]

end Semisimple

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] [Fintype (SimpleClass C)]

/-- In a fusion category over an algebraically closed field, a positive real function `r` on the
classes of simple objects with `r(𝟙) = 1` and `r(x) r(y) = ∑ N_{xy}^z r(z)` is the
Frobenius–Perron dimension. -/
theorem FPdim_out_eq_of_mul_eq_sum (r : SimpleClass C → ℝ) (hr : ∀ a, 0 < r a)
    (h1 : r (SimpleClass.unit k C) = 1)
    (h2 : ∀ x y, r x * r y = ∑ z, (fusionCoeff k x.out y.out z.out : ℝ) * r z)
    (a : SimpleClass C) : FPdim a.out = r a := by
  classical
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_simpleClass k (C := C)
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  have hone : b (SimpleClass.unit k C) = 1 := by
    rw [hb, GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_unit]
  have hN : ∀ i j, b i * b j = ∑ l, (fusionCoeff k i.out j.out l.out : ℤ) • b l := by
    intro i j
    simp only [hb]
    exact GrothendieckRing.mk_out_mul_mk_out k i j
  let g : GrothendieckRing C →ₗ[ℤ] ℝ := b.constr ℤ r
  have hg : ∀ i, g (b i) = r i := fun i => b.constr_basis ℤ r i
  have hmul : ∀ x y, g (x * y) = g x * g y := by
    have : (LinearMap.mul ℤ (GrothendieckRing C)).compr₂ g = (LinearMap.mul ℤ ℝ).compl₁₂ g g := by
      refine LinearMap.ext_basis b b fun i j => ?_
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply, hg]
      rw [hN, map_sum, h2]
      exact Finset.sum_congr rfl fun l _ => by
        rw [map_zsmul, hg, zsmul_eq_mul]; norm_cast
    intro x y
    exact congrArg (fun F => F x y) this
  let f : GrothendieckRing C →+* ℝ :=
    { toFun := g, map_one' := by rw [← hone, hg, h1], map_mul' := hmul,
      map_zero' := map_zero g, map_add' := map_add g }
  have hf : ∀ i, f (GrothendieckRing.mk i.out) = r i := fun i => by
    rw [← hb]; exact hg i
  have hpos : ∀ X : C, Simple X → 0 ≤ f (GrothendieckRing.mk X) := by
    intro X hX
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
    rw [← GrothendieckRing.mk_eq_of_iso e, hf]
    exact (hr _).le
  rw [FrobeniusPerron.FPdim_eq_of_ringHom_nonneg k f hpos a.out, hf]

end Fusion

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- Positivity does not depend on the representatives: the spherical structure is positive for
the embedding `ϕ` if and only if the category is a fusion category, the pivotal structure is
spherical and the dimension of every simple object is a member of `maxCyclotomicReal k` that
`ϕ` maps to a positive number. -/
theorem isPositiveSpherical_iff_forall_simple (ϕ : maxCyclotomicReal k →+* ℝ) :
    IsPositiveSpherical ϕ C ↔ IsFusion k C ∧ IsSpherical C ∧
      ∀ X : C, Simple X → ∃ z : maxCyclotomicReal k,
        (z : k) = PivotalCategoryB.scalarDim k X ∧ 0 < ϕ z := by
  refine and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h X hX => ?_, fun h a => h a.out inferInstance⟩
  obtain ⟨z, hz, hpos⟩ := h (SimpleClass.mk X)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  exact ⟨z, by rw [hz, PivotalCategoryB.scalarDim_eq_of_iso k e], hpos⟩

/-- For a positive spherical structure, every member of `maxCyclotomicReal k` that is the
dimension of a simple object has a positive image under the embedding. -/
theorem IsPositiveSpherical.map_pos {ϕ : maxCyclotomicReal k →+* ℝ}
    (h : IsPositiveSpherical ϕ C) (X : C) [Simple X] {z : maxCyclotomicReal k}
    (hz : (z : k) = PivotalCategoryB.scalarDim k X) : 0 < ϕ z := by
  obtain ⟨w, hw, hpos⟩ := ((isPositiveSpherical_iff_forall_simple ϕ).1 h).2.2 X inferInstance
  rwa [Subtype.ext (hz.trans hw.symm)]

/-- In a pivotal fusion category the chosen representative of the unit class has dimension
`1`. -/
theorem scalarDim_unit_out [IsFusion k C] :
    PivotalCategoryB.scalarDim k (SimpleClass.unit k C).out = 1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  rw [PivotalCategoryB.scalarDim_eq_of_iso k e]
  exact PivotalCategoryB.scalarDim_unit k (IsTensor.unit_end (k := k) (C := C))

end General

section AlgClosed

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Formula (10) of Drinfeld–Gelaki–Nikshych–Ostrik.**  For a spherical structure of a fusion
category over an algebraically closed field that is positive for an embedding `ϕ` of the real
cyclotomic numbers into `ℝ`, the image under `ϕ` of the dimension of a simple object is its
Frobenius–Perron dimension. -/
theorem IsPositiveSpherical.map_scalarDim_eq_FPdim [PivotalCategoryB C]
    {ϕ : maxCyclotomicReal k →+* ℝ} (h : IsPositiveSpherical ϕ C) (a : SimpleClass C)
    {z : maxCyclotomicReal k} (hz : (z : k) = PivotalCategoryB.scalarDim k a.out) :
    ϕ z = FPdim a.out := by
  classical
  have := h.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hU : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  choose d hd hpos using h.2.2
  have h1 : ϕ (d (SimpleClass.unit k C)) = 1 := by
    have hd1 : d (SimpleClass.unit k C) = 1 :=
      Subtype.ext ((hd (SimpleClass.unit k C)).trans scalarDim_unit_out)
    rw [hd1, map_one]
  have hsum : ∀ A : C, PivotalCategoryB.scalarDim k A =
      ∑ w : SimpleClass C,
        (Module.finrank k (w.out ⟶ A) : k) * PivotalCategoryB.scalarDim k w.out := by
    intro A
    have key := cyclic_id_eq_sum_simpleClass k
      (fun (A : C) (f : A ⟶ A) => PivotalCategoryB.scalarTrace k f)
      (fun A => PivotalCategoryB.scalarTrace_zero k A)
      (fun A f g => PivotalCategoryB.scalarTrace_add k hU f g)
      (fun A B f g => PivotalCategoryB.scalarTrace_comp_comm k f g) A
    simp only [nsmul_eq_mul] at key
    exact key
  have h2 : ∀ x y, ϕ (d x) * ϕ (d y) =
      ∑ w, (fusionCoeff k x.out y.out w.out : ℝ) * ϕ (d w) := by
    intro x y
    have key : d x * d y =
        ∑ w, (fusionCoeff k x.out y.out w.out : maxCyclotomicReal k) * d w := by
      apply Subtype.ext
      rw [Subfield.coe_mul, hd, hd, ← PivotalCategoryB.scalarDim_tensor k hU x.out y.out,
        hsum (x.out ⊗ y.out)]
      push_cast
      exact Finset.sum_congr rfl fun w _ => by
        rw [hd]
        rfl
    rw [← map_mul, key, map_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [map_mul, map_natCast]
  rw [Subtype.ext (hz.trans (hd a).symm),
    FPdim_out_eq_of_mul_eq_sum k (fun a => ϕ (d a)) hpos h1 h2 a]

/-- **Formula (9) of Drinfeld–Gelaki–Nikshych–Ostrik.**  In a fusion category over an
algebraically closed field with a spherical structure that is positive for `ϕ`, the image under
`ϕ` of the squared norm of a simple object is the square of its Frobenius–Perron dimension. -/
theorem IsPositiveSpherical.map_squaredNorm_eq_FPdim_sq [PivotalCategoryB C] [IsFusion k C]
    {ϕ : maxCyclotomicReal k →+* ℝ} (h : IsPositiveSpherical ϕ C) (a : SimpleClass C)
    {z : maxCyclotomicReal k} (hz : (z : k) = squaredNorm k a.out) :
    ϕ z = FPdim a.out ^ 2 := by
  have := h.2.1
  obtain ⟨w, hw, -⟩ := h.2.2 a
  have hzw : z = w ^ 2 := by
    apply Subtype.ext
    rw [hz, squaredNorm_eq_scalarDim_sq k a.out, SubmonoidClass.coe_pow, hw]
  rw [hzw, map_pow, h.map_scalarDim_eq_FPdim a hw]

/-- **A positive spherical structure is unique, dimensions.**  Two spherical structures of a
fusion category over an algebraically closed field that are positive for the same embedding
give every simple object the same dimension: the square of either dimension is the squared norm
of the object, which does not involve a pivotal structure. -/
theorem IsPositiveSpherical.scalarDim_eq {ϕ : maxCyclotomicReal k →+* ℝ}
    (P P' : PivotalCategoryB C) (h : @IsPositiveSpherical k _ ϕ C _ _ _ _ _ P)
    (h' : @IsPositiveSpherical k _ ϕ C _ _ _ _ _ P') (X : C) [Simple X] :
    @PivotalCategoryB.scalarDim C _ _ _ k _ _ _ P X =
      @PivotalCategoryB.scalarDim C _ _ _ k _ _ _ P' X := by
  have hF := h.1
  have e1 : squaredNorm k X = (@PivotalCategoryB.scalarDim C _ _ _ k _ _ _ P X) ^ 2 := by
    let _ := P
    have := h.2.1
    exact squaredNorm_eq_scalarDim_sq k X
  have e2 : squaredNorm k X = (@PivotalCategoryB.scalarDim C _ _ _ k _ _ _ P' X) ^ 2 := by
    let _ := P'
    have := h'.2.1
    exact squaredNorm_eq_scalarDim_sq k X
  obtain ⟨z, hz, hpos⟩ :=
    ((@isPositiveSpherical_iff_forall_simple k _ C _ _ _ _ _ P ϕ).1 h).2.2 X inferInstance
  obtain ⟨z', hz', hpos'⟩ :=
    ((@isPositiveSpherical_iff_forall_simple k _ C _ _ _ _ _ P' ϕ).1 h').2.2 X inferInstance
  have hsq : z ^ 2 = z' ^ 2 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, hz, hz', ← e1, ← e2]
  have hϕ : ϕ z = ϕ z' := by
    have h2 : ϕ z ^ 2 = ϕ z' ^ 2 := by rw [← map_pow, ← map_pow, hsq]
    nlinarith [sq_nonneg (ϕ z - ϕ z'), sq_nonneg (ϕ z + ϕ z')]
  rw [← hz, ← hz', ϕ.injective hϕ]

/-- **A positive spherical structure is unique.**  Two spherical structures of a fusion
category over an algebraically closed field that are positive for the same embedding are
equal: on a simple object the two pivotal isomorphisms differ by a scalar, which is the
quotient of the two dimensions, and a pivotal structure is determined by its values on the
simple objects. -/
theorem IsPositiveSpherical.pivotalCategory_eq {ϕ : maxCyclotomicReal k →+* ℝ}
    (P P' : PivotalCategoryB C) (h : @IsPositiveSpherical k _ ϕ C _ _ _ _ _ P)
    (h' : @IsPositiveSpherical k _ ϕ C _ _ _ _ _ P') : P = P' := by
  have hF := h.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hU : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  have hsimple : ∀ S : C, Simple S →
      (@PivotalCategoryB.pivotalIso C _ _ _ P S).hom =
        (@PivotalCategoryB.pivotalIso C _ _ _ P' S).hom := by
    intro S hS
    obtain ⟨c, hc⟩ := exists_eq_smul_id_of_surjective_algebraMap
      (IsLocallyFinite.bijective_algebraMap_end k S).2
      ((@PivotalCategoryB.pivotalIso C _ _ _ P' S).hom ≫
        (@PivotalCategoryB.pivotalIso C _ _ _ P S).inv)
    have hψ : (@PivotalCategoryB.pivotalIso C _ _ _ P' S).hom =
        c • (@PivotalCategoryB.pivotalIso C _ _ _ P S).hom := by
      have h1 := congrArg (fun f => f ≫ (@PivotalCategoryB.pivotalIso C _ _ _ P S).hom) hc
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Linear.smul_comp,
        Category.id_comp] at h1
      exact h1
    have hr : @PivotalCategoryB.rightTrace C _ _ _ P' S (𝟙 S) =
        c • @PivotalCategoryB.rightTrace C _ _ _ P S (𝟙 S) := by
      unfold PivotalCategoryB.rightTrace
      rw [Category.id_comp, Category.id_comp, hψ, MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp, Linear.comp_smul]
    have hdim : @PivotalCategoryB.scalarDim C _ _ _ k _ _ _ P' S =
        c * @PivotalCategoryB.scalarDim C _ _ _ k _ _ _ P S := by
      unfold PivotalCategoryB.scalarDim PivotalCategoryB.dim
      rw [(@IsSpherical.leftTrace_eq_rightTrace C _ _ _ P' h'.2.1 S (𝟙 S)), hr,
        ← (@IsSpherical.leftTrace_eq_rightTrace C _ _ _ P h.2.1 S (𝟙 S)), endScalar_smul hU]
    have hd := IsPositiveSpherical.scalarDim_eq P P' h h' S
    obtain ⟨z, hz, hpos⟩ :=
      ((@isPositiveSpherical_iff_forall_simple k _ C _ _ _ _ _ P ϕ).1 h).2.2 S hS
    have hne : @PivotalCategoryB.scalarDim C _ _ _ k _ _ _ P S ≠ 0 := by
      intro h0
      have hz0 : z = 0 := Subtype.ext (hz.trans h0)
      rw [hz0, map_zero] at hpos
      exact lt_irrefl _ hpos
    have hc1 : c = 1 := by
      rw [← hd] at hdim
      exact (mul_right_cancel₀ hne ((one_mul _).trans hdim)).symm
    rw [hψ, hc1, one_smul]
  let τ : 𝟭 C ≅ 𝟭 C := NatIso.ofComponents
    (fun X => @PivotalCategoryB.pivotalIso C _ _ _ P X ≪≫
      (@PivotalCategoryB.pivotalIso C _ _ _ P' X).symm)
    (fun {X Y} f => by
      have h1 := @PivotalCategoryB.pivotalIso_naturality C _ _ _ P X Y f
      have h2 := @PivotalCategoryB.pivotalIso_naturality C _ _ _ P' X Y f
      have h3 : rightAdjointMate (rightAdjointMate f) ≫
          (@PivotalCategoryB.pivotalIso C _ _ _ P' Y).inv =
            (@PivotalCategoryB.pivotalIso C _ _ _ P' X).inv ≫ f := by
        rw [Iso.eq_inv_comp, ← Category.assoc, ← h2, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      simp only [Functor.id_obj, Functor.id_map, Iso.trans_hom, Iso.symm_hom]
      rw [← Category.assoc, h1, Category.assoc, h3, Category.assoc])
  have hτ : τ = Iso.refl (𝟭 C) := natIso_id_ext_of_simple fun S hS => by
    simp only [τ, NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      NatTrans.id_app, Functor.id_obj]
    rw [hsimple S hS, Iso.hom_inv_id]
  have hiso : ∀ X : C, @PivotalCategoryB.pivotalIso C _ _ _ P X =
      @PivotalCategoryB.pivotalIso C _ _ _ P' X := by
    intro X
    have h1 := congrArg (fun η : 𝟭 C ≅ 𝟭 C => η.hom.app X) hτ
    simp only [τ, NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      NatTrans.id_app, Functor.id_obj] at h1
    ext
    rw [← Category.comp_id (@PivotalCategoryB.pivotalIso C _ _ _ P X).hom,
      ← (@PivotalCategoryB.pivotalIso C _ _ _ P' X).inv_hom_id, ← Category.assoc, h1,
      Category.id_comp]
  exact pivotalCategory_ext hiso

end AlgClosed

section Braided

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- Over an algebraically closed field, the twist of a positive spherical structure on a
braided category is a positive ribbon structure for every homomorphism `φ` from the field to
`ℂ` whose restriction to the real cyclotomic numbers is the embedding `ϕ` of the structure. -/
theorem IsPositiveSpherical.isPositiveTwist_pivotalTwist_of_map_eq [IsAlgClosed k]
    [PivotalCategoryB C] {ϕ : maxCyclotomicReal k →+* ℝ} {φ : k →+* ℂ}
    (hφ : ∀ z : maxCyclotomicReal k, φ z = (ϕ z : ℂ)) (h : IsPositiveSpherical ϕ C) :
    IsPositiveTwist φ (pivotalTwist C pivotalIso pivotalIso_naturality) := by
  obtain ⟨hF, hS, hp⟩ := h
  refine ⟨⟨hF, isRibbon_pivotalTwist_of_isTwist k (isTwist_pivotalTwist C) fun X _ =>
    exists_eq_smul_id_of_surjective_algebraMap
      (IsLocallyFinite.bijective_algebraMap_end k X).2⟩, fun a => ?_⟩
  obtain ⟨z, hz, hpos⟩ := hp a
  exact ⟨ϕ z, hpos, by rw [ribbonScalarDim_pivotalTwist, ← hz, hφ]⟩

end Braided

section Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

/-- Over the complex numbers, the twist of a spherical structure on a braided category that is
positive for the inclusion of the real cyclotomic numbers into `ℝ` is a positive ribbon
structure: every simple object has a positive real dimension. -/
theorem IsPositiveSpherical.isPositiveTwist_pivotalTwist [PivotalCategoryB C]
    (h : IsPositiveSpherical maxCyclotomicReal.toReal C) :
    IsPositiveTwist (RingHom.id ℂ) (pivotalTwist C pivotalIso pivotalIso_naturality) :=
  h.isPositiveTwist_pivotalTwist_of_map_eq fun z => (RealCyclotomic.ofReal_re z.2).symm

end Complex

end TensorCat
