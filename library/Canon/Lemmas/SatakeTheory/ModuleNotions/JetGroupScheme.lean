import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.JetGroup
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# The group scheme of jets

For an affine group `G = Spec H` the maps from the spectrum of an algebra `C` to the scheme of jets
of order `m` are the points of `G` in the series over `C` truncated at `t ^ m`, so the jets form a
group scheme.

## Main definitions

* `SatakeTheory.JetGroup.jetGroup`: the jets as a group scheme.
* `SatakeTheory.JetGroup.jetFamily`: a family of jets over the spectrum of an algebra.

## Main results

* `SatakeTheory.JetGroup.jetFamily_mul`: families of jets multiply as points of `G`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory HopfAlgebra MonObj MonoidalCategory
  Opposite SatakePackage.LanglandsSatake TensorProduct WithConv

namespace SatakeTheory.JetGroup

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {m : ℕ} {C D E : Type u}
  [CommRing C] [Algebra k C] [CommRing D] [Algebra k D] [CommRing E] [Algebra k E]

variable (m) in
/-- A map of algebras on truncated series. -/
def truncatedMap (f : C →ₐ[k] D) : TruncatedSeries C m →ₐ[k] TruncatedSeries D m :=
  Ideal.quotientMapₐ _ (PowerSeries.mapAlgHom f) (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    change PowerSeries.map (f : C →+* D) _ ∈ _
    rw [map_pow, PowerSeries.map_X]
    exact Ideal.mem_span_singleton_self _)

theorem truncatedMap_mk (f : C →ₐ[k] D) (s : PowerSeries C) :
    truncatedMap m f (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (PowerSeries.map f s) :=
  rfl

theorem truncatedMap_comp (f : C →ₐ[k] D) (g : D →ₐ[k] E) :
    truncatedMap m (g.comp f) = (truncatedMap m g).comp (truncatedMap m f) := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem truncatedMap_id : truncatedMap m (AlgHom.id k C) = AlgHom.id k _ := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [truncatedMap_mk]
  exact congrArg _ (PowerSeries.ext fun n => PowerSeries.coeff_map _ _ _)

/-- The point of a family of jets is natural. -/
theorem jetHom_comp (φ : JetAlgebra k H m →ₐ[k] C) (f : C →ₐ[k] D) :
    jetHom (f.comp φ) = (truncatedMap m f).comp (jetHom φ) :=
  AlgHom.ext fun a => by
    rw [AlgHom.comp_apply, jetHom_apply, jetHom_apply, truncatedMap_mk]
    exact congrArg _ (PowerSeries.ext fun n => by simp [jetSeries])

variable (k H m) in
/-- The points of `G = Spec H` in truncated series, as a functor to groups. -/
def jetPoints : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj C := GrpCat.of (Points k H (TruncatedSeries C m))
  map f := GrpCat.ofHom (pointsMap k H (truncatedMap m f.hom))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun x => Units.ext (ofConv_injective
    (congrArg (fun f => AlgHom.comp f x.val.ofConv) truncatedMap_id)))
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun x => Units.ext (ofConv_injective
    (congrArg (fun f => AlgHom.comp f x.val.ofConv) (truncatedMap_comp f.hom g.hom))))

/-- A family of jets as a point in truncated series. -/
def jetPointEquiv : (JetAlgebra k H m →ₐ[k] C) ≃ Points k H (TruncatedSeries C m) :=
  (Equiv.ofBijective jetHom ⟨jetHom_injective, jetHom_surjective⟩).trans
    { toFun := Points.ofAlgHom k H
      invFun := fun x => x.val.ofConv
      left_inv := fun _ => rfl
      right_inv := fun _ => Units.ext rfl }

variable (k H m) in
/-- The jets represent the points in truncated series. -/
def jetRepresentable :
    ((opOpEquivalence (CommAlgCat.{u} k)).functor ⋙ jetPoints k H m ⋙ forget _).RepresentableBy
      (op (CommAlgCat.of k (JetAlgebra k H m))) where
  homEquiv := (opEquiv _ _).trans ⟨fun f => jetPointEquiv f.hom, fun x =>
    CommAlgCat.ofHom (jetPointEquiv.symm x), fun _ => congrArg CommAlgCat.ofHom
      (jetPointEquiv.symm_apply_apply _), fun _ => jetPointEquiv.apply_symm_apply _⟩
  homEquiv_comp f g := Units.ext (ofConv_injective (jetHom_comp g.unop.hom f.unop.hom))

/-- The group of jets, dually. -/
instance : GrpObj (op (CommAlgCat.of k (JetAlgebra k H m))) :=
  .ofRepresentableBy _ ((opOpEquivalence (CommAlgCat.{u} k)).functor ⋙ jetPoints k H m)
    (jetRepresentable k H m)

/-- The spectrum of a group object of algebras is a group scheme. -/
abbrev grpObjAlgSpec (R : CommRingCat.{u}) (A : (CommAlgCat.{u} R)ᵒᵖ) [GrpObj A] :
    GrpObj ((algSpec R).obj A) :=
  Functor.grpObjObj

theorem algSpec_map_mul (R : CommRingCat.{u}) {A B : (CommAlgCat.{u} R)ᵒᵖ} [GrpObj A]
    (f g : B ⟶ A) : letI := grpObjAlgSpec R A
    (algSpec R).map f * (algSpec R).map g = (algSpec R).map (f * g) :=
  (Functor.map_mul _ _ _).symm

variable (k H m) in
/-- **The group scheme of jets**: it represents the points of `G` in truncated series. -/
instance jetGroup : GrpObj (affineJetScheme k H m) :=
  grpObjAlgSpec (.of k) (op (CommAlgCat.of k (JetAlgebra k H m)))

/-- Products of families of jets are products of their points. -/
theorem op_mul_op {φ₁ φ₂ φ : JetAlgebra k H m →ₐ[k] C}
    (h : toConv (jetHom φ) = toConv (jetHom φ₁) * toConv (jetHom φ₂)) :
    (CommAlgCat.ofHom φ₁).op * (CommAlgCat.ofHom φ₂).op = (CommAlgCat.ofHom φ).op := by
  refine (jetRepresentable k H m).homEquiv.injective ?_
  refine (((yonedaMonObjIsoOfRepresentableBy (op (CommAlgCat.of k (JetAlgebra k H m)))
    (((opOpEquivalence (CommAlgCat.{u} k)).functor ⋙ jetPoints k H m) ⋙ forget₂ GrpCat MonCat)
    (jetRepresentable k H m)).hom.app (op (op (CommAlgCat.of k C)))).hom.map_mul _ _).trans ?_
  exact Units.ext h.symm

variable (k C) in
/-- The spectrum of an algebra, over the base. -/
abbrev specOver : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k C)))

/-- The map of spectra of a map of algebras. -/
def specOverMap (φ : C →ₐ[k] D) : specOver k D ⟶ specOver k C :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) φ.comp_algebraMap)

/-- A family of jets over the spectrum of an algebra. -/
abbrev jetFamily (φ : JetAlgebra k H m →ₐ[k] C) : specOver k C ⟶ affineJetScheme k H m :=
  specOverMap φ

theorem jetFamily_eq_map (φ : JetAlgebra k H m →ₐ[k] C) :
    jetFamily φ = (algSpec (.of k)).map (CommAlgCat.ofHom φ).op :=
  Over.OverMorphism.ext rfl

/-- **The product of two families of jets**: their product as points of `G`. -/
theorem jetFamily_mul {φ₁ φ₂ φ : JetAlgebra k H m →ₐ[k] C}
    (h : toConv (jetHom φ) = toConv (jetHom φ₁) * toConv (jetHom φ₂)) :
    jetFamily φ₁ * jetFamily φ₂ = jetFamily φ := by
  refine Eq.trans ?_ (jetFamily_eq_map φ).symm
  rw [← op_mul_op h]
  exact algSpec_map_mul (.of k) (CommAlgCat.ofHom φ₁).op (CommAlgCat.ofHom φ₂).op

/-- The trivial family of jets. -/
theorem jetFamily_eq_one {φ : JetAlgebra k H m →ₐ[k] C} (h : toConv (jetHom φ) = 1) :
    jetFamily φ = 1 :=
  mul_eq_left.1 (jetFamily_mul (φ₁ := φ) (φ₂ := φ) (φ := φ) (by
    rw [h]
    exact (_root_.one_mul (1 : WithConv (H →ₐ[k] TruncatedSeries C m))).symm))

/-- The pairs of points of two spectra are those of the tensor product. -/
instance isIso_lift_specOverMap (A B : Type u) [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] :
    IsIso (lift (specOverMap (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B))
      (specOverMap (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B))) := by
  let f := lift (specOverMap (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B))
    (specOverMap (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B))
  have e : f.left = (pullbackSpecIso k A B).inv := by
    apply Limits.pullback.hom_ext
    · have h : f ≫ fst _ _ = specOverMap Algebra.TensorProduct.includeLeft := lift_fst _ _
      exact (congrArg (fun g => g.left) h).trans (pullbackSpecIso_inv_fst k A B).symm
    · have h : f ≫ snd _ _ = specOverMap Algebra.TensorProduct.includeRight := lift_snd _ _
      exact (congrArg (fun g => g.left) h).trans (pullbackSpecIso_inv_snd k A B).symm
  have : IsIso ((Over.forget _).map f) := by
    change IsIso f.left
    rw [e]
    infer_instance
  exact isIso_of_reflects_iso f (Over.forget _)

end SatakeTheory.JetGroup

end
