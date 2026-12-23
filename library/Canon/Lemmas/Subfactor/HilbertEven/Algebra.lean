import Canon.Lemmas.Subfactor.HilbertEven.Generated
import Canon.Lemmas.Subfactor.HilbertEven.StandardAlgebra
import Canon.Subfactor.EvenPartAlgebra

/-!
# The algebra `L²(M)` and the algebra `M`

Let `N ≤ M` be factors of type II₁ of finite index. The bounded vectors are a monoidal functor from
the bimodules of Hilbert spaces that `L²(M)` generates over `N` to algebraic bimodules. The product
of `M` makes `L²(M)` an algebra, and the functor takes it to the algebra `M`.

## Main results

* `Subfactor.exists_mapMon_iso`: the algebras in the values of a fully faithful monoidal functor.
* `Subfactor.exists_isStandardAlgebra`: the algebra `L²(M)`.
-/

universe u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace Subfactor

section Monoid

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] (L : C ⥤ D) [L.Monoidal] [L.Full] [L.Faithful]

/-- An algebra whose object is a value of a fully faithful monoidal functor is the image of an
algebra. -/
theorem exists_mapMon_iso (B : Mon D) {X : C} (j : B.X ≅ L.obj X) :
    ∃ a : MonObj X, Nonempty (L.mapMon.obj { X := X, mon := a } ≅ B) ∧
      Functor.LaxMonoidal.ε L ≫ L.map a.one = B.mon.one ≫ j.hom ∧
      Functor.LaxMonoidal.μ L X X ≫ L.map a.mul = (j.inv ⊗ₘ j.inv) ≫ B.mon.mul ≫ j.hom := by
  let _ : MonObj (L.obj X) := .ofIso j
  let hL := Functor.FullyFaithful.ofFullyFaithful L
  have h1 : Functor.LaxMonoidal.ε L ≫ L.map (hL.monObj X).one = B.mon.one ≫ j.hom :=
    (congrArg (_ ≫ ·) (hL.map_preimage _)).trans (Functor.Monoidal.ε_η_assoc L _)
  have h2 : Functor.LaxMonoidal.μ L X X ≫ L.map (hL.monObj X).mul =
      (j.inv ⊗ₘ j.inv) ≫ B.mon.mul ≫ j.hom :=
    (congrArg (_ ≫ ·) (hL.map_preimage _)).trans (Functor.Monoidal.μ_δ_assoc L _ _ _)
  refine ⟨hL.monObj X, ⟨Mon.mkIso j.symm ?_ ?_⟩, h1, h2⟩
  · exact (congrArg (· ≫ j.inv) h1).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) j.hom_inv_id).trans (Category.comp_id _)))
  · refine (congrArg (· ≫ j.inv) h2).trans ?_
    rw [Category.assoc, Category.assoc, j.hom_inv_id, Category.comp_id]
    rfl

end Monoid

open VonNeumannAlgebra VonNeumannAlgebra.Bimodule StandardForm BimoduleBicategory

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {R : Type u} [Ring R] [Algebra ℂ R] {N₀ : Subalgebra ℂ R}
  (e : N₀ ≃ₐ[ℂ] N.toStarSubalgebra) (f : R ≃ₐ[ℂ] M.toStarSubalgebra) {hNM : N ≤ M}
  {S : StandardForm N} {T : StandardForm M} (hG : IsFramed S (standardOver hNM S T))
  (m : Model e.toAlgHom e.toAlgHom S (inclusionBimodule N₀).toModuleCat (standardOver hNM S T))
  {ι : S.space →L[ℂ] T.space} (hn : ∀ v, ‖ι v‖ = ‖v‖)
  (hι : ∀ x : R, (m.vec (inclusionBimodule.equiv N₀ x)).1 = T.rep (f x) ∘L ι)
  (hQ : ∀ X, IsEvenBimodule N₀ ((generatedVec e hG).obj X))

attribute [local instance] TensorCat.SubcategoryLift.monoidal

include f m hn hι

/-- **The algebra `L²(M)`** exists if the bounded vectors of the bimodule `L²(M)` are the operators
`x ι` for the elements `x` of `M` and an isometry `ι`, and its bounded vectors are the algebra `M`.
-/
theorem exists_isStandardAlgebra : ∃ a : MonObj (HilbertEvenPart.generator hNM S T),
    IsStandardAlgebra hNM S T a ∧
      Nonempty (((IsEvenBimodule N₀).lift (generatedVec e hG) hQ).mapMon.obj
        { X := HilbertEvenPart.generator hNM S T, mon := a } ≅ EvenBimod.algebra N₀) := by
  let i : inclusionBimodule N₀ ≅ (vecFunctor S e).obj ⟨_, hG⟩ := m.isoOf (vecModel e ⟨_, hG⟩)
  let j : (EvenBimod.algebra N₀).X ≅ ((IsEvenBimodule N₀).lift (generatedVec e hG) hQ).obj
    (HilbertEvenPart.generator hNM S T) := (IsEvenBimodule N₀).isoMk i
  obtain ⟨a, h1, h2, h3⟩ := exists_mapMon_iso ((IsEvenBimodule N₀).lift (generatedVec e hG) hQ)
    (EvenBimod.algebra N₀) j
  refine ⟨a, ?_, h1⟩
  have hi (v : inclusionBimodule N₀) : toVec e ⟨_, hG⟩ (i.hom.hom v) = m.vec v :=
    Model.vec_isoOf m (vecModel e ⟨_, hG⟩) v
  have h4 : a.one.hom.toCLM = ι := by
    have h5 : (vecUnit S e).hom ≫ (vecFunctor S e).map ((toFramed hG).map a.one) =
        inclusionBimodule.unit N₀ ≫ i.hom :=
      (congrArg (· ≫ (vecFunctor S e).map ((toFramed hG).map a.one))
        (ε_generatedVec e hG)).symm.trans (congrArg (·.hom) h2)
    have h6 : a.one.hom.toCLM ∘L S.rep (e 1) = T.rep (f 1) ∘L ι :=
      (congrArg (a.one.hom.toCLM ∘L ·) (toVec_vecUnit S e 1)).symm.trans
        ((toVec_map ((toFramed hG).map a.one) _).symm.trans
          ((congrArg (fun φ => (toVec e ⟨_, hG⟩ (φ.hom (regularBimod.equiv ℂ N₀ 1))).1) h5).trans
            ((congrArg Subtype.val (hi (inclusionBimodule.equiv N₀ 1))).trans (hι 1))))
    rwa [map_one, map_one, map_one, map_one] at h6
  have h5 (x y : R) : a.mul.hom.toCLM ∘L (FieldTheoryResults.ConnesFusion.pairVector
      (BimoduleBicategory.fusion (standardOver hNM S T) (standardOver hNM S T))
        (m.vec (inclusionBimodule.equiv N₀ x)) (m.vec (inclusionBimodule.equiv N₀ y))).1 =
          T.rep (f x) ∘L (m.vec (inclusionBimodule.equiv N₀ y)).1 := by
    have h6 : (vecTensor S e ⟨_, hG⟩ ⟨_, hG⟩).hom ≫
        (vecFunctor S e).map ((toFramed hG).map a.mul) =
          (i.inv ⊗ₘ i.inv) ≫ inclusionBimodule.mul N₀ ≫ i.hom :=
      (congrArg (· ≫ (vecFunctor S e).map ((toFramed hG).map a.mul))
        (μ_generatedVec e hG _ _)).symm.trans (congrArg (·.hom) h3)
    have h7 (v : inclusionBimodule N₀) : i.inv.hom (i.hom.hom v) = v :=
      congrArg (fun φ => φ.hom v) i.hom_inv_id
    have h8 (v w : inclusionBimodule N₀) :
        (i.inv ⊗ₘ i.inv).hom (bimodTensor.tmul (i.hom.hom v) (i.hom.hom w)) =
          bimodTensor.tmul v w :=
      (bimodTensor.map_tmul _ _ _ _).trans (congrArg₂ _ (h7 v) (h7 w))
    have h9 (v w : inclusionBimodule N₀) := (toVec_vecTensor (e := e) (X := ⟨_, hG⟩)
      (Y := ⟨_, hG⟩) (i.hom.hom v) (i.hom.hom w)).trans
        (congrArg₂ (fun s t => FieldTheoryResults.ConnesFusion.pairVector _ s t) (hi v) (hi w))
    refine (congrArg (fun t => a.mul.hom.toCLM ∘L t.1) (h9 _ _)).symm.trans
      ((toVec_map ((toFramed hG).map a.mul) _).symm.trans ((congrArg (fun φ => (toVec e ⟨_, hG⟩
        (φ.hom (bimodTensor.tmul (i.hom.hom (inclusionBimodule.equiv N₀ x))
          (i.hom.hom (inclusionBimodule.equiv N₀ y))))).1) h6).trans ?_))
    refine (congrArg (fun v => (toVec e ⟨_, hG⟩ (i.hom.hom ((inclusionBimodule.mul N₀).hom v))).1)
      (h8 _ _)).trans ?_
    rw [inclusionBimodule.mul_tmul, hi, hι, hι, map_mul, map_mul]
    rfl
  refine ⟨fun v => h4 ▸ hn v, fun ξ => ?_, fun x ξ η h => ?_⟩
  · obtain ⟨v, rfl⟩ := m.vec.surjective ξ
    obtain ⟨x, rfl⟩ := (inclusionBimodule.equiv N₀).surjective v
    exact ⟨f x, (hι x).trans (congrArg (T.rep (f x) ∘L ·) h4.symm)⟩
  · obtain ⟨x, rfl⟩ := f.surjective x
    obtain rfl : m.vec (inclusionBimodule.equiv N₀ x) = ξ :=
      Subtype.ext ((hι x).trans ((congrArg (T.rep (f x) ∘L ·) h4).symm.trans h.symm))
    refine congrArg (fun F : T.space →L[ℂ] T.space => F η) (m.ext_vec (F := a.mul.hom.toCLM ∘L
      (BimoduleBicategory.fusion (standardOver hNM S T) (standardOver hNM S T)).creation
        (m.vec (inclusionBimodule.equiv N₀ x))) (G := T.rep (f x)) fun w => ?_)
    obtain ⟨y, rfl⟩ := (inclusionBimodule.equiv N₀).surjective w
    exact h5 x y

end Subfactor
