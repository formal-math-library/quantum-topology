import Canon.Lemmas.QuantumGroup.CompactMatrix.Coefficient
import Canon.Lemmas.QuantumGroup.CompactMatrix.Isomorphism
import Canon.QuantumGroup.Corepresentation

/-!
# Isomorphic quantum groups are monoidally equivalent

An isomorphism of coefficient algebras carries a corepresentation, whose entries lie in the
coefficient algebra, to one of the other quantum group.  This is a functor which is the identity
on matrices of intertwiners and respects tensor products strictly, so it is a unitary monoidal
equivalence.  Monoidal equivalence is transitive.

## Main results

* `CompactMatrixQuantumGroup.IsIsomorphic.isMonoidallyEquivalent`
* `CompactMatrixQuantumGroup.IsMonoidallyEquivalent.trans`
-/

noncomputable section

open CategoryTheory MonoidalCategory Matrix UnitaryCorep TensorCat

universe u

namespace CompactMatrixQuantumGroup

variable {n m k : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {H : CompactMatrixQuantumGroup.{u} m}
  {K : CompactMatrixQuantumGroup.{u} k}

/-- Monoidal equivalence composes. -/
theorem IsMonoidallyEquivalent.trans (h₁ : IsMonoidallyEquivalent G H)
    (h₂ : IsMonoidallyEquivalent H K) : IsMonoidallyEquivalent G K := by
  obtain ⟨F, _, _, _, _, hd₁, hμ₁, hε₁⟩ := h₁
  obtain ⟨F', _, _, _, _, hd₂, hμ₂, hε₂⟩ := h₂
  exact ⟨F ⋙ F', inferInstance, inferInstance, inferInstance, inferInstance,
    fun X Y f => by rw [Functor.comp_map, hd₁, hd₂, Functor.comp_map],
    fun X Y => by rw [Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ,
      DaggerCategory.dagger_comp, ← hd₂, hμ₁, hμ₂],
    by rw [Functor.LaxMonoidal.comp_ε, Functor.OplaxMonoidal.comp_η,
      DaggerCategory.dagger_comp, ← hd₂, hε₁, hε₂]⟩

/-- The entries of a corepresentation, in the coefficient algebra. -/
def corepCoefficient (V : UnitaryCorep G) :
    Matrix (Fin V.dim) (Fin V.dim) G.coefficientAlgebra :=
  Matrix.of fun i j =>
    ⟨V.mat i j, mem_coefficientAlgebra_of_isCorepMat (.of_comul V.mat_mem_unitary V.comul_mat) i j⟩

@[simp]
theorem coe_corepCoefficient (V : UnitaryCorep G) (i j : Fin V.dim) :
    (corepCoefficient V i j : G.carrier) = V.mat i j := rfl

/-- The matrix in the coefficient algebra is unitary. -/
theorem corepCoefficient_conjTranspose_mul (V : UnitaryCorep G) :
    (corepCoefficient V)ᴴ * corepCoefficient V = 1 ∧
      corepCoefficient V * (corepCoefficient V)ᴴ = 1 :=
  ⟨Matrix.ext fun i j => Subtype.val_injective (by
      simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using
        congrFun (congrFun (Unitary.mem_iff.1 V.mat_mem_unitary).1 i) j),
    Matrix.ext fun i j => Subtype.val_injective (by
      simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using
        congrFun (congrFun (Unitary.mem_iff.1 V.mat_mem_unitary).2 i) j)⟩

/-- A left whiskered cast is a cast. -/
theorem isCastHom_whiskerLeft (X : UnitaryCorep G) {V W : UnitaryCorep G} {f : V ⟶ W}
    (h : IsCastHom f) : IsCastHom (X ◁ f) := by
  rw [← id_tensorHom]
  exact (isCastHom_id X).tensor h

/-- A right whiskered cast is a cast. -/
theorem isCastHom_whiskerRight (X : UnitaryCorep G) {V W : UnitaryCorep G} {f : V ⟶ W}
    (h : IsCastHom f) : IsCastHom (f ▷ X) := by
  rw [← tensorHom_id]
  exact h.tensor (isCastHom_id X)

/-- A left unitor is a cast. -/
theorem isCastHom_leftUnitor (X : UnitaryCorep G) : IsCastHom (λ_ X).hom :=
  ⟨one_mul X.dim, matrix_leftUnitor_hom X⟩

/-- A right unitor is a cast. -/
theorem isCastHom_rightUnitor (X : UnitaryCorep G) : IsCastHom (ρ_ X).hom :=
  ⟨mul_one X.dim, matrix_rightUnitor_hom X⟩

/-- A map of coefficient algebras which respects the comultiplications. -/
structure CoefficientHom (G : CompactMatrixQuantumGroup.{u} n)
    (H : CompactMatrixQuantumGroup.{u} m) where
  /-- The map of coefficient algebras. -/
  toHom : G.coefficientAlgebra →⋆ₐ[ℂ] H.coefficientAlgebra
  comul_toHom : ∀ (a : G.coefficientAlgebra) (k : ℕ) (b c : Fin k → G.coefficientAlgebra),
    G.comul a = ∑ i, CStarMinTensor.tmul (b i : G.carrier) (c i : G.carrier) →
      H.comul (toHom a) =
        ∑ i, CStarMinTensor.tmul (toHom (b i) : H.carrier) (toHom (c i) : H.carrier)

namespace CoefficientHom

variable (φ : CoefficientHom G H)

/-- The composite with the inclusion in the carrier. -/
def toCarrier : G.coefficientAlgebra →⋆ₐ[ℂ] H.carrier :=
  H.coefficientAlgebra.subtype.comp φ.toHom

/-- The image of a corepresentation. -/
def mapCorep (V : UnitaryCorep G) : UnitaryCorep H where
  dim := V.dim
  mat := (corepCoefficient V).map φ.toCarrier
  mat_mem_unitary := by
    obtain ⟨h₁, h₂⟩ := corepCoefficient_conjTranspose_mul V
    rw [Unitary.mem_iff, star_eq_conjTranspose,
      ← conjTranspose_map _ fun a => map_star φ.toCarrier a,
      ← Matrix.map_mul, ← Matrix.map_mul, h₁, h₂]
    simp
  comul_mat i j := φ.comul_toHom _ _ _ _ (V.comul_mat i j)

/-- Intertwiners stay intertwiners. -/
theorem mem_intertwiners_mapCorep {V W : UnitaryCorep G} {T : Matrix (Fin W.dim) (Fin V.dim) ℂ}
    (hT : T ∈ UnitaryCorep.intertwiners V W) :
    T ∈ UnitaryCorep.intertwiners (φ.mapCorep V) (φ.mapCorep W) := by
  have h : T.map (algebraMap ℂ G.coefficientAlgebra) * corepCoefficient V =
      corepCoefficient W * T.map (algebraMap ℂ G.coefficientAlgebra) := by
    refine Matrix.ext fun i j => Subtype.val_injective ?_
    simpa [Matrix.mul_apply, scalarMat] using congrFun (congrFun hT i) j
  have h' := congrArg (fun M => M.map φ.toCarrier) h
  simp only [Matrix.map_mul, Matrix.map_map] at h'
  have e : φ.toCarrier ∘ algebraMap ℂ G.coefficientAlgebra = algebraMap ℂ H.carrier :=
    funext fun z => AlgHomClass.commutes φ.toCarrier z
  rwa [e] at h'

/-- The functor of a map of coefficient algebras. -/
def functor : UnitaryCorep G ⥤ UnitaryCorep H where
  obj := φ.mapCorep
  map {V W} f := homMk (V := φ.mapCorep V) (W := φ.mapCorep W)
    (Hom.matrix (V := V) (W := W) f) (φ.mem_intertwiners_mapCorep f.2)

/-- The matrix of an image of an intertwiner. -/
theorem matrix_functor_map {V W : UnitaryCorep G} (f : V ⟶ W) :
    Hom.matrix (φ.functor.map f) = Hom.matrix f := rfl

/-- The tensorator: both sides have the same matrix. -/
def tensorator (V W : UnitaryCorep G) :
    φ.functor.obj V ⊗ φ.functor.obj W ≅ φ.functor.obj (V ⊗ W) :=
  castIso rfl (by
    ext p q
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective q
    refine (finKron_apply _ _ _ _ _ _).trans ?_
    refine (map_mul φ.toCarrier (corepCoefficient V i j) (corepCoefficient W k l)).symm.trans ?_
    exact congrArg φ.toCarrier (Subtype.ext (finKron_apply V.mat W.mat i k j l).symm))

/-- The unit comparison. -/
def unitor : 𝟙_ (UnitaryCorep H) ≅ φ.functor.obj (𝟙_ (UnitaryCorep G)) :=
  castIso rfl (by
    ext p q
    obtain rfl : p = q := Subsingleton.elim (α := Fin 1) p q
    exact ((congrArg φ.toCarrier (Subtype.ext (one_apply_eq p) :
      corepCoefficient (trivial G) p p = 1)).trans (map_one _)).trans (one_apply_eq p).symm |>.symm)

/-- Images of casts are casts. -/
theorem isCastHom_map {V W : UnitaryCorep G} {f : V ⟶ W} (h : IsCastHom f) :
    IsCastHom (φ.functor.map f) :=
  ⟨h.1, h.2⟩

/-- The tensorator is a cast. -/
theorem isCastHom_tensorator (V W : UnitaryCorep G) : IsCastHom (φ.tensorator V W).hom :=
  ⟨rfl, rfl⟩

/-- The unit comparison is a cast. -/
theorem isCastHom_unitor : IsCastHom φ.unitor.hom :=
  ⟨rfl, matrix_castIso_hom _ _⟩

/-- The monoidal structure of the functor. -/
def coreMonoidal : φ.functor.CoreMonoidal where
  εIso := φ.unitor
  μIso := φ.tensorator
  μIso_hom_natural_left _ _ := hom_ext (castMat_mul_eq_mul_castMat rfl rfl _ _ rfl)
  μIso_hom_natural_right _ _ := hom_ext (castMat_mul_eq_mul_castMat rfl rfl _ _ rfl)
  associativity X Y Z :=
    IsCastHom.unique
      ((isCastHom_whiskerRight _ (φ.isCastHom_tensorator X Y)).comp
        ((φ.isCastHom_tensorator (X ⊗ Y) Z).comp
          (φ.isCastHom_map (isCastHom_associator X Y Z))))
      ((isCastHom_associator _ _ _).comp
        ((isCastHom_whiskerLeft _ (φ.isCastHom_tensorator Y Z)).comp
          (φ.isCastHom_tensorator X (Y ⊗ Z))))
  left_unitality X :=
    IsCastHom.unique (isCastHom_leftUnitor (φ.functor.obj X))
      ((isCastHom_whiskerRight _ φ.isCastHom_unitor).comp
        ((φ.isCastHom_tensorator _ X).comp (φ.isCastHom_map (isCastHom_leftUnitor X))))
  right_unitality X :=
    IsCastHom.unique (isCastHom_rightUnitor (φ.functor.obj X))
      ((isCastHom_whiskerLeft _ φ.isCastHom_unitor).comp
        ((φ.isCastHom_tensorator X _).comp (φ.isCastHom_map (isCastHom_rightUnitor X))))

/-- The functor of a bijective map is an equivalence. -/
theorem functor_isEquivalence (ψ : CoefficientHom H G) (hl : ∀ a, ψ.toHom (φ.toHom a) = a)
    (hr : ∀ a, φ.toHom (ψ.toHom a) = a) : φ.functor.IsEquivalence where
  faithful := ⟨fun {V W} {f g} h => hom_ext
    (((φ.matrix_functor_map f).symm.trans (congrArg Hom.matrix h)).trans
      (φ.matrix_functor_map g))⟩
  full := ⟨fun {V W} g => by
    have e : ∀ X : UnitaryCorep G, @Eq (Matrix (Fin X.dim) (Fin X.dim) G.carrier)
        (ψ.mapCorep (φ.mapCorep X)).mat X.mat := fun X =>
      Matrix.ext fun i j => congrArg Subtype.val (hl (corepCoefficient X i j))
    let T : Matrix (Fin W.dim) (Fin V.dim) ℂ :=
      Hom.matrix (V := φ.mapCorep V) (W := φ.mapCorep W) g
    refine ⟨homMk (V := V) (W := W) T ?_, rfl⟩
    refine ((congrArg (scalarMat (G := G) T * ·) (e V)).symm.trans ?_).trans
      (congrArg (· * scalarMat (G := G) T) (e W))
    exact ψ.mem_intertwiners_mapCorep (V := φ.mapCorep V) (W := φ.mapCorep W) g.2⟩
  essSurj := ⟨fun W => ⟨ψ.mapCorep W, ⟨castIso rfl (Matrix.ext fun i j =>
    congrArg Subtype.val (hr (corepCoefficient W i j)))⟩⟩⟩

end CoefficientHom

/-- **Isomorphic quantum groups are monoidally equivalent.** -/
theorem IsIsomorphic.isMonoidallyEquivalent (h : IsIsomorphic G H) :
    IsMonoidallyEquivalent G H := by
  obtain ⟨e, he⟩ := h
  let φ : CoefficientHom G H := ⟨e.toStarAlgHom, he⟩
  let := φ.coreMonoidal.toMonoidal
  refine ⟨φ.functor, inferInstance, ⟨fun {V W} {f g} => hom_ext rfl⟩, ?_,
    φ.functor_isEquivalence ⟨e.symm.toStarAlgHom, comul_symm he⟩ e.symm_apply_apply
      e.apply_symm_apply,
    fun V W f => hom_ext rfl, fun V W => hom_ext ?_, hom_ext ?_⟩
  · exact { map_smul := fun f c => hom_ext rfl }
  · exact conjTranspose_castMat rfl
  · exact conjTranspose_castMat rfl

end CompactMatrixQuantumGroup
