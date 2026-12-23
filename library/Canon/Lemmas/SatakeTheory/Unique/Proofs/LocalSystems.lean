import Canon.Lemmas.SatakeTheory.Unique.EtaleRoots
import Canon.Lemmas.SatakeTheory.Unique.Proofs.DeRhamLocality
import Canon.Lemmas.SatakeTheory.Unique.Proofs.LineCoverings
import Canon.Lemmas.SatakeTheory.Unique.Proofs.LineStack

/-!
# Local systems of a diagonalisable group from line bundles

Let `Z` be a diagonalisable group whose characters form a product of cyclic groups.  Line bundles on
the de Rham prestack of a scheme, one for each character and multiplicative in it, come from a map
to the classifying stack of `Z`: étale locally the line bundles of the generators are trivial, and
the trivialisations of their powers have roots.

## Main definitions

* `SatakeTheory.HoldsLocally P`: every point lies in the part `P` étale locally.
* `SatakeTheory.componentPart x v`: the points that `x` carries to the component of `v`.

## Main results

* `SatakeTheory.exists_localSystem`: the map to the classifying stack.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack AlgebraicGeometry LanglandsStatement
  LanglandsSpectral.LineBundleMaps

namespace SatakeTheory

section Parts

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type u}

/-- Every point lies in the part after a faithfully flat étale extension. -/
def HoldsLocally (P : Subfunctor F) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (y : F.obj R), ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R'),
    f.hom.toRingHom.Etale ∧ f.hom.toRingHom.FaithfullyFlat ∧ F.map f y ∈ P.obj R'

/-- Finitely many parts that hold étale locally do so together. -/
theorem HoldsLocally.iInf {ι : Type} [Finite ι] {P : ι → Subfunctor F}
    (hP : ∀ i, HoldsLocally (P i)) : HoldsLocally (⨅ i, P i) := by
  classical
  have := Fintype.ofFinite ι
  intro R y
  suffices h : ∀ s : Finset ι, ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R'), f.hom.toRingHom.Etale ∧
      f.hom.toRingHom.FaithfullyFlat ∧ ∀ i ∈ s, F.map f y ∈ (P i).obj R' by
    obtain ⟨R', f, hE, hF, hf⟩ := h Finset.univ
    refine ⟨R', f, hE, hF, ?_⟩
    rw [Subfunctor.iInf_obj, Set.mem_iInter]
    exact fun i => hf i (Finset.mem_univ i)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨R, 𝟙 R, RingHom.Etale.of_bijective Function.bijective_id,
      .of_bijective Function.bijective_id, by simp⟩
  | insert i s _ ih =>
    obtain ⟨R₁, f, hE, hF, hf⟩ := ih
    obtain ⟨R₂, g, hE', hF', hg⟩ := hP i R₁ (F.map f y)
    refine ⟨R₂, f ≫ g, RingHom.Etale.stableUnderComposition _ _ hE hE',
      RingHom.FaithfullyFlat.stableUnderComposition _ _ hF hF', fun j hj => ?_⟩
    rw [Functor.map_comp_apply]
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hg
    · exact (P j).map g (hf j hj)

variable {S : Over (animatedAlgebras k : SSet.{u + 1})} [Quasicategory S.left]
  (x : (ClassicalPrestack.ofFunctor F).animatedPoints ⟶ S) (v : S.left _⦋0⦌)

/-- The points that a map carries to the component of a vertex. -/
def componentPart : Subfunctor F where
  obj R := {y | x.left.app (op ⦋0⦌) (nerveEquiv.symm (F.elementsMk R y)) ∈ componentSet S v}
  map {R R'} g := fun y ⟨a⟩ => by
    let m : F.elementsMk R y ⟶ F.elementsMk R' (F.map g y) := ⟨g, rfl⟩
    exact ⟨(InfinityCat.exists_compStruct a ((nerve.edgeMk m).map x.left)).choose⟩

end Parts

section Powers

variable {k : Type u} [Field k] {I : Type (u + 1)} [Category.{u} I] {D : I ⥤ CommAlgCat.{u} k}
  {x : ∀ ⦃a b : I⦄, (a ⟶ b) → (affineGroupFunctor k (AddMonoidAlgebra k ℤ)).obj (D.obj b)}
  {h₁ : ∀ a, x (𝟙 a) = 1} {h₂ : ∀ ⦃a b c : I⦄ (f : a ⟶ b) (g : b ⟶ c),
    x (f ≫ g) = x g * (affineGroupFunctor k _).map (D.map g) (x f)}

/-- Trivialisations of a power of a diagram of torsors change by powers. -/
theorem characterValue_component_mul {n : ℕ}
    (α : cocycleTorsors D x h₁ h₂ ⋙ torsorsAlong (charactersHom k (n • AddMonoidHom.id ℤ)) ⟶
      cocycleTorsors D x h₁ h₂ ⋙ torsorsAlong (charactersHom k (0 : ℤ →+ ℤ)))
    (hα : ∀ a, (α.app a).base = 𝟙 (D.obj a)) {a b : I} (f : a ⟶ b) :
    characterValue (1 : ℤ) (D.obj b) (α.app b).elem * characterValue (1 : ℤ) (D.obj b) (x f) ^ n =
      Units.map (D.map f).hom.toRingHom.toMonoidHom
        (characterValue (1 : ℤ) (D.obj a) (α.app a).elem) := by
  let P := fun φ : ℤ →+ ℤ => cocycleTorsors D x h₁ h₂ ⋙ torsorsAlong (charactersHom k φ)
  have hP₁ := fun φ a => congrArg ActedFunctor.QuotientPoint.Hom.elem ((P φ).map_id a)
  have hP₂ := fun φ (a b c : I) (f : a ⟶ b) (g : b ⟶ c) =>
    congrArg ActedFunctor.QuotientPoint.Hom.elem ((P φ).map_comp f g)
  have h := congrArg (characterValue (1 : ℤ) (D.obj b)) (componentElem_mul
    (x := fun _ _ f => pointsPrecomp (charactersHom k (n • AddMonoidHom.id ℤ)) _ (x f))
    (y := fun _ _ f => pointsPrecomp (charactersHom k (0 : ℤ →+ ℤ)) _ (x f))
    (h₁ := hP₁ _) (h₂ := hP₂ _) (h₁' := hP₁ _) (h₂' := hP₂ _) α hα f)
  have hl : characterValue (1 : ℤ) (D.obj b)
      (pointsPrecomp (charactersHom k (n • AddMonoidHom.id ℤ)) _ (x f)) =
        characterValue (1 : ℤ) (D.obj b) (x f) ^ n :=
    (characterValue_pointsPrecomp (n • AddMonoidHom.id ℤ) 1 _ (x f)).trans
      (characterValue_nsmul n (1 : ℤ) (x f))
  have hz : characterValue (1 : ℤ) (D.obj b)
      (pointsPrecomp (charactersHom k (0 : ℤ →+ ℤ)) _ (x f)) = 1 :=
    (characterValue_pointsPrecomp 0 1 _ (x f)).trans
      (congrArg Additive.toMul (map_zero (characterHom (x f))))
  refine (congrArg (_ * ·) hl.symm).trans ((map_mul _ _ _).symm.trans (h.trans
    ((map_mul _ _ _).trans ((congrArg₂ (· * ·) hz (characterValue_map _ _ _)).trans (one_mul _)))))

end Powers

section Roots

variable {k : Type u} [Field k] [CharZero k] {F : CommAlgCat.{u} k ⥤ Type u} {P₁ : Subfunctor F}
  {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
  {x : ι → ∀ ⦃a b : P₁.toFunctor.Elements⦄, (a ⟶ b) →
    (affineGroupFunctor k (AddMonoidAlgebra k ℤ)).obj ((CategoryOfElements.π _).obj b)}
  {h₁ : ∀ i a, x i (𝟙 a) = 1} {h₂ : ∀ i ⦃a b c : P₁.toFunctor.Elements⦄ (f : a ⟶ b) (g : b ⟶ c),
    x i (f ≫ g) = x i g * (affineGroupFunctor k _).map ((CategoryOfElements.π _).map g) (x i f)}

/-- **Torsors of the multiplicative group with trivial multiples come étale locally from torsors of
a product of cyclic groups.** -/
theorem exists_rootPart (hP₁ : HoldsLocally P₁)
    (α : ∀ i, cocycleTorsors (CategoryOfElements.π _) (x i) (h₁ i) (h₂ i) ⋙
      torsorsAlong (charactersHom k (n i • AddMonoidHom.id ℤ)) ⟶
        cocycleTorsors (CategoryOfElements.π _) (x i) (h₁ i) (h₂ i) ⋙
          torsorsAlong (charactersHom k (0 : ℤ →+ ℤ)))
    (hα : ∀ i a, ((α i).app a).base = 𝟙 a.1)
    (hα₀ : ∀ i, n i = 0 → ∀ a, characterValue (1 : ℤ) a.1 ((α i).app a).elem = 1) :
    ∃ (P : Subfunctor F) (hle : P ≤ P₁) (_ : HoldsLocally P)
      (c : P.toFunctor.Elements ⥤ TrivialTorsors k (AddMonoidAlgebra k (∀ i, ZMod (n i))))
      (_ : c ⋙ (ClassicalPrestack.classifying (affineGroupFunctor k _)).p =
        CategoryOfElements.π P.toFunctor), ∀ i,
      ∃ (γ : c ⋙ torsorsAlong (charactersHom k (zmultiplesHom _ (Pi.single i 1))) ⟶
          CategoryOfElements.map (Subfunctor.homOfLe hle) ⋙
            cocycleTorsors (CategoryOfElements.π _) (x i) (h₁ i) (h₂ i)) (h : _),
        Functor.whiskerRight γ (ClassicalPrestack.classifying (affineGroupFunctor k _)).p =
          eqToHom h := by
  let root : ι → Subfunctor P₁.toFunctor := fun i =>
    { obj R := {y | ∃ r : Rˣ, r ^ n i =
        characterValue (1 : ℤ) R ((α i).app (P₁.toFunctor.elementsMk R y)).elem}
      map {R R'} g := by
        rintro y ⟨r, hr⟩
        let φ : P₁.toFunctor.elementsMk R y ⟶ P₁.toFunctor.elementsMk R' (P₁.toFunctor.map g y) :=
          ⟨g, rfl⟩
        refine ⟨Units.map g.hom.toRingHom.toMonoidHom r * (characterValue (1 : ℤ) R' (x i φ))⁻¹, ?_⟩
        rw [mul_pow, ← map_pow, hr, inv_pow]
        exact mul_inv_eq_of_eq_mul (characterValue_component_mul (α i) (hα i) φ).symm }
  have hroot : HoldsLocally (⨅ i, root i) := .iInf fun i R y => by
    rcases eq_or_ne (n i) 0 with h0 | h0
    · refine ⟨R, 𝟙 R, RingHom.Etale.of_bijective Function.bijective_id,
        .of_bijective Function.bijective_id, 1, ?_⟩
      rw [one_pow]
      exact (hα₀ i h0 (P₁.toFunctor.elementsMk R _)).symm
    · obtain ⟨R', g, r, hE, hF, hr⟩ := exists_etale_root h0
        (characterValue (1 : ℤ) R ((α i).app (P₁.toFunctor.elementsMk R y)).elem)
      let φ : P₁.toFunctor.elementsMk R y ⟶ P₁.toFunctor.elementsMk R' (P₁.toFunctor.map g y) :=
        ⟨g, rfl⟩
      refine ⟨R', g, hE, hF, r * (characterValue (1 : ℤ) R' (x i φ))⁻¹, ?_⟩
      rw [mul_pow, hr, inv_pow]
      exact mul_inv_eq_of_eq_mul (characterValue_component_mul (α i) (hα i) φ).symm
  let P : Subfunctor F :=
    { obj R := {y | ∃ h : y ∈ P₁.obj R, (⟨y, h⟩ : P₁.toFunctor.obj R) ∈ (⨅ i, root i).obj R}
      map g := fun y ⟨h, hy⟩ => ⟨P₁.map g h, (⨅ i, root i).map g hy⟩ }
  have hle : P ≤ P₁ := fun R y h => h.1
  have hP : HoldsLocally P := fun R y => by
    obtain ⟨R₁, g, hE, hF, hy⟩ := hP₁ R y
    obtain ⟨R₂, g', hE', hF', hy'⟩ := hroot R₁ ⟨_, hy⟩
    refine ⟨R₂, g ≫ g', RingHom.Etale.stableUnderComposition _ _ hE hE',
      RingHom.FaithfullyFlat.stableUnderComposition _ _ hF hF', ?_⟩
    rw [Functor.map_comp_apply]
    exact ⟨P₁.map g' hy, hy'⟩
  let U : P.toFunctor.Elements ⥤ P₁.toFunctor.Elements :=
    CategoryOfElements.map (Subfunctor.homOfLe hle)
  obtain ⟨c, hc, hγ⟩ := exists_rootTorsors (k := k) (n := n) (D := U ⋙ CategoryOfElements.π _)
    (c := fun i => U ⋙ cocycleTorsors (CategoryOfElements.π _) (x i) (h₁ i) (h₂ i)) (fun _ => rfl)
    (fun i => Functor.whiskerLeft U (α i)) (fun i a => hα i (U.obj a)) fun i a => by
      obtain ⟨R, y, h, hy⟩ := a
      exact iInf_le root i R hy
  exact ⟨P, hle, hP, c, hc, hγ⟩

end Roots

section Main

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- The powers of a diagram of torsors of the multiplicative group correspond to the powers of the
sheaf that it gives. -/
theorem areNaturallyEquivalentOver_torsorsAlong {Z S : Prestack k}
    {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    {E : Multiplicative ℤ →* SheafClasses Z} (hE : ∀ (χ : ℤ) (M : ComoduleComplex k _),
      M.IsWeightLine χ → IsRepresentationClass η M (E (.ofAdd χ)))
    {T : (QCoh S : SSet.{u + 1}) _⦋0⦌} (hT : ∀ {Y : Prestack k} (ψ ψ' : Y ⟶ S),
      pullbackClass ψ (sheafClass T) = pullbackClass ψ' (sheafClass T) →
        AreNaturallyEquivalentOver S.proj (Hom.points ψ) (Hom.points ψ'))
    {ψ : Z ⟶ S} (hψ : pullbackClass ψ (sheafClass T) = E (.ofAdd 1)) {φ : ℤ →+ ℤ} {j : ℕ}
    (hφ : φ 1 = j) {p : S ⟶ S} (hp : pullbackClass p (sheafClass T) = sheafClass T ^ j)
    {I : Type (u + 1)} [Category.{u} I] {c : I ⥤ TrivialTorsors k (AddMonoidAlgebra k ℤ)}
    {g : nerve I ⟶ S.points}
    (h : AreNaturallyEquivalentOver S.proj (nerveMap c ≫ (η ≫ ψ.hom).left) g) :
    AreNaturallyEquivalentOver S.proj
      (nerveMap (c ⋙ torsorsAlong (charactersHom k φ)) ≫ (η ≫ ψ.hom).left)
      (g ≫ Hom.points p) := by
  have := animatedAlgebras.quasicategory k
  have := S.property.innerFibration
  have hS := leftFibrations.isCoCartesianFibration S.property
  obtain ⟨f₀, hf⟩ := SSet.IsLocalAlong.exists_comp_areNaturallyEquivalentOver
    (hη.2.2 Z.obj Z.property hη.2.1) Z.property (classifyingPointsMap (charactersHom k φ) ≫ η)
  let f : Z ⟶ Z := ObjectProperty.homMk f₀
  have hf₁ : pullbackClass f (E (.ofAdd 1)) = E (.ofAdd (φ 1)) :=
    pullbackClass_weightClass φ hη hf (hE 1) (hE (φ 1))
  have h₁ : pullbackClass (f ≫ ψ) (sheafClass T) = pullbackClass (ψ ≫ p) (sheafClass T) := by
    rw [← pullbackClass_pullbackClass, ← pullbackClass_pullbackClass, hψ, hp, map_pow, hψ,
      ← map_pow, hf₁, hφ]
    exact congrArg (fun t => E (.ofAdd t)) (nsmul_one j).symm
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap c)
    (CatTransfer.areNaturallyEquivalentOver_comp_right (r := S.proj) (Hom.points ψ)
      (Hom.points_proj ψ) hf)
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap c ≫ η.left) (hT _ _ h₁)
  have h₄ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := S.proj) (Hom.points p)
    (Hom.points_proj p) h
  exact CatTransfer.areNaturallyEquivalentOver_trans hS
    (CatTransfer.areNaturallyEquivalentOver_symm hS h₂)
    (CatTransfer.areNaturallyEquivalentOver_trans hS h₃ h₄)

/-- **Trivial line bundles of finite order are torsors with a trivial multiple.** -/
theorem exists_trivialPower {Z S Y : Prestack k}
    {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    {E : Multiplicative ℤ →* SheafClasses Z} (hE : ∀ (χ : ℤ) (M : ComoduleComplex k _),
      M.IsWeightLine χ → IsRepresentationClass η M (E (.ofAdd χ)))
    {T : (QCoh S : SSet.{u + 1}) _⦋0⦌} (hT : ∀ {Y : Prestack k} (ψ ψ' : Y ⟶ S),
      pullbackClass ψ (sheafClass T) = pullbackClass ψ' (sheafClass T) →
        AreNaturallyEquivalentOver S.proj (Hom.points ψ) (Hom.points ψ'))
    (hsurj : ∀ c : SheafClasses S, ∃ ψ : S ⟶ S, pullbackClass ψ (sheafClass T) = c)
    {ψ : Z ⟶ S} (hψ : pullbackClass ψ (sheafClass T) = E (.ofAdd 1))
    (hff : InfinityCat.IsFullyFaithful (η ≫ ψ.hom).left) {f : Y ⟶ S} {n : ℕ}
    (hf : pullbackClass f (sheafClass T) ^ n = 1) {F : CommAlgCat.{u} k ⥤ Type u}
    (x : (ClassicalPrestack.ofFunctor F).animatedPoints ⟶ Y.obj)
    (hx : ∀ y, (x ≫ f.hom).left.app (op ⦋0⦌) y ∈
      componentSet S.obj (torsorVertex (AddMonoidAlgebra k ℤ) (η ≫ ψ.hom))) :
    ∃ (z : ∀ ⦃a b : F.Elements⦄, (a ⟶ b) →
        (affineGroupFunctor k (AddMonoidAlgebra k ℤ)).obj ((CategoryOfElements.π F).obj b))
      (h₁ : _) (h₂ : _)
      (α : cocycleTorsors (CategoryOfElements.π F) z h₁ h₂ ⋙
          torsorsAlong (charactersHom k (n • AddMonoidHom.id ℤ)) ⟶
        cocycleTorsors (CategoryOfElements.π F) z h₁ h₂ ⋙
          torsorsAlong (charactersHom k (0 : ℤ →+ ℤ))),
      AreNaturallyEquivalentOver S.proj (nerveMap (cocycleTorsors _ z h₁ h₂) ≫ (η ≫ ψ.hom).left)
        (x ≫ f.hom).left ∧ (∀ a, (α.app a).base = 𝟙 a.1) ∧
        (n = 0 → ∀ a, characterValue (1 : ℤ) a.1 (α.app a).elem = 1) := by
  have := animatedAlgebras.quasicategory k
  have := S.property.innerFibration
  have hS := leftFibrations.isCoCartesianFibration S.property
  obtain ⟨c, hc, hcf⟩ := exists_torsorFunctor S.property hff (D := CategoryOfElements.π F)
    (Over.w (x ≫ f.hom)) hx
  obtain ⟨z, h₁, h₂, rfl⟩ := exists_eq_cocycleTorsors hc
  refine ⟨z, h₁, h₂, ?_⟩
  rcases eq_or_ne n 0 with rfl | h0
  · rw [zero_smul]
    exact ⟨𝟙 _, hcf, fun _ => rfl, fun _ _ => map_one _⟩
  · obtain ⟨p, hp⟩ := hsurj (sheafClass T ^ n)
    obtain ⟨q, hq⟩ := hsurj (sheafClass T ^ 0)
    have hpq : pullbackClass (f ≫ p) (sheafClass T) = pullbackClass (f ≫ q) (sheafClass T) := by
      rw [← pullbackClass_pullbackClass, ← pullbackClass_pullbackClass, hp, hq, map_pow, map_pow,
        hf, pow_zero]
    have hbase : ∀ φ : ℤ →+ ℤ, (cocycleTorsors _ z h₁ h₂ ⋙ torsorsAlong (charactersHom k φ)) ⋙
        (ClassicalPrestack.classifying (affineGroupFunctor k (AddMonoidAlgebra k ℤ))).p =
          CategoryOfElements.π F := fun _ => rfl
    have h₃ : AreNaturallyEquivalentOver S.proj ((x ≫ f.hom).left ≫ Hom.points p)
        ((x ≫ f.hom).left ≫ Hom.points q) :=
      (congrArg₂ (AreNaturallyEquivalentOver S.proj) (Category.assoc x.left f.hom.left p.hom.left)
        (Category.assoc x.left f.hom.left q.hom.left)).mpr
          (CatTransfer.areNaturallyEquivalentOver_comp_left x.left (hT _ _ hpq))
    obtain ⟨α, hα⟩ := exists_torsorFunctor_hom S.property hff (H := AddMonoidAlgebra k ℤ)
      (c := cocycleTorsors _ z h₁ h₂ ⋙ torsorsAlong (charactersHom k (n • AddMonoidHom.id ℤ)))
      (c' := cocycleTorsors _ z h₁ h₂ ⋙ torsorsAlong (charactersHom k 0))
      ((hbase _).trans (hbase _).symm)
      (CatTransfer.areNaturallyEquivalentOver_trans hS
        (areNaturallyEquivalentOver_torsorsAlong hη hE hT hψ (by simp) hp hcf)
        (CatTransfer.areNaturallyEquivalentOver_trans hS
          h₃
          (CatTransfer.areNaturallyEquivalentOver_symm hS
            (areNaturallyEquivalentOver_torsorsAlong hη hE hT hψ (by simp) hq hcf))))
    exact ⟨α, hcf, hα, fun h => absurd h h0⟩

/-- Diagrams of torsors related over the algebras are equivalent in every prestack. -/
theorem areNaturallyEquivalentOver_of_torsors {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {S : Prestack k} (κ : classifyingPoints k H ⟶ S.obj) {I : Type (u + 1)}
    [Category.{u} I] {c c' : I ⥤ TrivialTorsors k H} (γ : c ⟶ c') {h : _}
    (hγ : Functor.whiskerRight γ (ClassicalPrestack.classifying (affineGroupFunctor k H)).p =
      eqToHom h) :
    AreNaturallyEquivalentOver S.proj (nerveMap c ≫ κ.left) (nerveMap c' ≫ κ.left) := by
  have := animatedAlgebras.quasicategory k
  refine areNaturallyEquivalentOver_of_overHomotopy (Q := S.obj)
    (T := Over.mk (nerveMap c ≫ κ.left ≫ S.proj)) S.property (nerveHomotopy γ ≫ κ.left) ?_ ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ κ.left) (ι₀_nerveHomotopy γ))
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ κ.left) (ι₁_nerveHomotopy γ))
  · refine (Category.assoc _ _ _).trans ((congrArg (nerveHomotopy γ ≫ ·) (Over.w κ)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k)
      ((nerveHomotopy_comp_nerveMap_eq_whiskerRight γ _).trans ((congrArg nerveHomotopy hγ).trans
        (nerveHomotopy_eqToHom h)))).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
    exact (congrArg (nerveMap c ≫ ·) (Over.w κ)).symm

/-- **Local systems of a diagonalisable group from line bundles.** -/
theorem exists_localSystem [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] {ι : Type} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {Z : Prestack k}
    {η : classifyingPoints k (AddMonoidAlgebra k (∀ i, ZMod (n i))) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k (∀ i, ZMod (n i))) η)
    {E : Multiplicative (∀ i, ZMod (n i)) →* SheafClasses Z}
    (hE : ∀ (χ : ∀ i, ZMod (n i)) (M : ComoduleComplex k _), M.IsWeightLine χ →
      IsRepresentationClass η M (E (.ofAdd χ)))
    (m : Multiplicative (∀ i, ZMod (n i)) →* SheafClasses (schemeDeRham X))
    (hm : ∀ i, ∃ L : (QCoh (schemeDeRham X) : SSet.{u + 1}) _⦋0⦌,
      IsLineBundle (schemeDeRham X) L ∧ sheafClass L = m (.ofAdd (Pi.single i 1))) :
    ∃ τ : schemeDeRham X ⟶ Z, (pullbackClass τ).comp E = m := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨Zm, ηm, -, hηm, -⟩ := exists_classifyingStack_point k (AddMonoidAlgebra k ℤ)
    (isEquivalence_toAnimated k)
  obtain ⟨Em, hEm⟩ := exists_weightClass hηm
  obtain ⟨S, T, hS, hsurj, hiff, τ₀, ψ, hτ₀, hψ, hff, hcomp⟩ := exists_lineStack hηm (hEm 1)
  have := S.property.innerFibration
  have : Quasicategory S.points := quasicategory_of_innerFibration S.proj
  have hSq := leftFibrations.isCoCartesianFibration S.property
  have hT : ∀ {Y : Prestack k} (ψ ψ' : Y ⟶ S), pullbackClass ψ (sheafClass T) =
      pullbackClass ψ' (sheafClass T) →
        AreNaturallyEquivalentOver S.proj (Hom.points ψ) (Hom.points ψ') :=
    fun ψ ψ' => (hiff ψ ψ').1
  choose L hL hLm using hm
  choose f hf using fun i => hsurj (sheafClass (L i))
  let v := torsorVertex (AddMonoidAlgebra k ℤ) (ηm ≫ ψ.hom)
  have hv : S.proj.app (op ⦋0⦌) v = discreteVertex (CommAlgCat.of k k) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (ηm ≫ ψ.hom)) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  let P₁ : Subfunctor (deRhamPoints X) := ⨅ i, componentPart (toDeRham X ≫ (f i).hom) v
  have hP₁ : HoldsLocally P₁ := HoldsLocally.iInf fun i R y =>
    exists_etale_mem_componentSet hT hτ₀ hcomp (hf i) hS hv (hL i) (toDeRham X) y
  have hx₁ : ∀ i y, ((ClassicalPrestack.animatedPointsMap (partIncl P₁) ≫ toDeRham X) ≫
      (f i).hom).left.app (op ⦋0⦌) y ∈ componentSet S.obj v := fun i y => by
    obtain ⟨⟨R, y, hy⟩, rfl⟩ := nerveEquiv.symm.surjective y
    exact iInf_le (fun i => componentPart (toDeRham X ≫ (f i).hom) v) i R hy
  have hfn : ∀ i, pullbackClass (f i) (sheafClass T) ^ n i = 1 := fun i => by
    rw [hf, hLm, ← map_pow, ← ofAdd_nsmul, ← Pi.single_smul]
    simp
  choose z h₁ h₂ α hcf hα hα₀ using fun i => exists_trivialPower hηm hEm hT (fun c => hsurj c) hψ
    hff (hfn i) (ClassicalPrestack.animatedPointsMap (partIncl P₁) ≫ toDeRham X) (hx₁ i)
  obtain ⟨P, hle, hP, c, hc, hγ⟩ := exists_rootPart hP₁ α hα hα₀
  let C : (ClassicalPrestack.ofFunctor P.toFunctor).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.classifying (affineGroupFunctor k
        (AddMonoidAlgebra k (∀ i, ZMod (n i))))).toBasedCategory := { toFunctor := c, w := hc }
  obtain ⟨t, ht⟩ := exists_map_of_points P hP hη.2.1 (ClassicalPrestack.animatedPointsMap C ≫ η)
  refine ⟨t, ?_⟩
  suffices h : ∀ i, pullbackClass t (E (.ofAdd (Pi.single i 1))) = m (.ofAdd (Pi.single i 1)) by
    have e : ((pullbackClass t).comp E).toHomUnits = m.toHomUnits :=
      MonoidHom.toAdditiveRight.injective (hom_ext_piZMod fun i =>
        congrArg Additive.ofMul (Units.ext (h i)))
    exact MonoidHom.ext fun χ => congrArg Units.val (DFunLike.congr_fun e χ)
  intro i
  let φ := zmultiplesHom (∀ i, ZMod (n i)) (Pi.single i 1)
  obtain ⟨g₀, hg⟩ := SSet.IsLocalAlong.exists_comp_areNaturallyEquivalentOver
    (hη.2.2 Zm.obj Zm.property hηm.2.1) Zm.property (classifyingPointsMap (charactersHom k φ) ≫ ηm)
  let g : Z ⟶ Zm := ObjectProperty.homMk g₀
  have hg₁ : pullbackClass g (Em (.ofAdd 1)) = E (.ofAdd (φ 1)) :=
    pullbackClass_weightClass φ hη hg (hEm 1) (hE (φ 1))
  obtain ⟨γ, hγ₀, hγ₁⟩ := hγ i
  have key : AreNaturallyEquivalentOver S.proj
      ((ClassicalPrestack.animatedPointsMap C ≫ η) ≫ (g ≫ ψ).hom).left
      (ClassicalPrestack.animatedPointsMap (partIncl P) ≫ toDeRham X ≫ (f i).hom).left := by
    have k₁ := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap c)
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := S.proj) (Hom.points ψ)
        (Hom.points_proj ψ) hg)
    have k₂ := areNaturallyEquivalentOver_of_torsors (ηm ≫ ψ.hom) γ hγ₁
    have k₃ := CatTransfer.areNaturallyEquivalentOver_comp_left
      (nerveMap (CategoryOfElements.map (Subfunctor.homOfLe hle))) (hcf i)
    exact CatTransfer.areNaturallyEquivalentOver_trans hSq k₁
      (CatTransfer.areNaturallyEquivalentOver_trans hSq k₂ k₃)
  have h := (hiff _ _).2 (ht hS (g ≫ ψ) (f i) key)
  rw [← pullbackClass_pullbackClass, ← pullbackClass_pullbackClass, hψ, hg₁, hf, hLm] at h
  rwa [show φ 1 = Pi.single i 1 from one_zsmul _] at h

end Main

end SatakeTheory

end
