import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Extension
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.HomTensor
import Canon.Other.Proofs.Lemmas.Category.ProjectiveGenerator.Existence
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Pairs form an extension base of a Deligne product

The functor of pairs of a Deligne product whose values reach every object by an epimorphism is an
extension base, and every bifunctor that is right exact linear in each variable extends along it.
The pairs of two finite categories are read with the second factor in the monoidal opposite.
-/

open CategoryTheory Limits MonoidalOpposite

namespace Canon

universe w v u

variable {k : Type w} [Field k]
  {C : Type (w + 1)} [Category.{w} C] [Abelian C] [Linear k C]
  {D : Type (w + 1)} [Category.{w} D] [Abelian D] [Linear k D]
  {P : Type (w + 1)} [Category.{w} P] [Abelian P] [Linear k P]

/-- A bifunctor on pairs is bilinear and right exact in each variable. -/
def IsPairBilinear (k : Type w) [Field k] {C : Type (w + 1)} [Category.{w} C] [Abelian C]
    [Linear k C] {D : Type (w + 1)} [Category.{w} D] [Abelian D] [Linear k D] {A : Type u}
    [Category.{v} A] [Abelian A] [Linear k A] (F : C × Dᴹᵒᵖ ⥤ A) : Prop :=
  IsRightExactBilinear k (Functor.curry.obj ((𝟭 C).prod (mopFunctor D) ⋙ F))

variable {box : C × Dᴹᵒᵖ ⥤ P}
  (h : IsDeligneProduct k (Functor.curry.obj ((𝟭 C).prod (mopFunctor D) ⋙ box)))
include h

/-- The functor of pairs of a Deligne product, reaching every object, is an extension base. -/
theorem isExtensionBase_of_isDeligneProduct
    (hepi : ∀ Z : P, ∃ (x : C × Dᴹᵒᵖ) (π : box.obj x ⟶ Z), Epi π) : IsExtensionBase k box where
  bijective A _ _ _ G G' hG hG' := by
    refine ⟨fun η η' e ↦ (h.map_bijective A G G' hG hG').1 ?_, fun θ ↦ ?_⟩
    · ext c d
      exact congr_app e (c, mop d)
    · obtain ⟨η, hη⟩ := (h.map_bijective A G G' hG hG').2
        { app := fun c ↦
            { app := fun d ↦ θ.app (c, mop d)
              naturality := fun d d' g ↦ θ.naturality ((𝟙 c, g.mop) : (c, mop d) ⟶ (c, mop d')) }
          naturality := fun c c' f ↦ NatTrans.ext (funext fun d ↦ θ.naturality
            ((f, 𝟙 (mop d)) : (c, mop d) ⟶ (c', mop d))) }
      exact ⟨η, NatTrans.ext (funext fun x ↦ congr_app (congr_app hη x.1) x.2.unmop)⟩
  presentation Z := by
    obtain ⟨y, π, hπ⟩ := hepi Z
    obtain ⟨x, q, hq⟩ := hepi (kernel π)
    refine ⟨x, y, q ≫ kernel.ι π, π, by rw [Category.assoc, kernel.condition, comp_zero], ⟨?_⟩⟩
    exact isCokernelEpiComp (Abelian.epiIsCokernelOfKernel
      (KernelFork.ofι (kernel.ι π) (kernel.condition π)) (kernelIsKernel π)) q rfl

/-- A bilinear right exact functor of pairs extends along a Deligne product. -/
theorem exists_extension_of_isPairBilinear {A : Type (w + 1)} [Category.{w} A] [Abelian A]
    [Linear k A] {F : C × Dᴹᵒᵖ ⥤ A} (hF : IsPairBilinear k F) :
    ∃ G : P ⥤ A, IsRightExactLinear k G ∧ Nonempty (box ⋙ G ≅ F) := by
  obtain ⟨G, hG, ⟨φ⟩⟩ := h.exists_iso A _ hF
  let a : ∀ x, G.obj (box.obj x) ≅ F.obj x := fun x ↦ (φ.app x.1).app x.2.unmop
  refine ⟨G, hG, ⟨NatIso.ofComponents a fun {x y} f ↦ ?_⟩⟩
  let m : (x.1, x.2) ⟶ (y.1, x.2) := (f.1, 𝟙 x.2)
  let n : (y.1, x.2) ⟶ y := (𝟙 y.1, f.2)
  have hm : G.map (box.map m) ≫ (a (y.1, x.2)).hom = (a x).hom ≫ F.map m :=
    congr_app (φ.hom.naturality f.1) x.2.unmop
  have hn : G.map (box.map n) ≫ (a y).hom = (a (y.1, x.2)).hom ≫ F.map n :=
    (φ.hom.app y.1).naturality f.2.unmop
  have hmn : f = m ≫ n := Prod.ext (Category.comp_id f.1).symm (Category.id_comp f.2).symm
  change G.map (box.map f) ≫ (a y).hom = (a x).hom ≫ F.map f
  rw [hmn, box.map_comp, G.map_comp, F.map_comp, Category.assoc, hn, reassoc_of% hm]

omit h

section

variable {U : C} {V : D} [IsLocallyFinite k C] [IsLocallyFinite k D]

/-- Every module over the algebra of the generators is a quotient of a pair. -/
theorem exists_epi_homTensor [Projective U] [Projective V]
    (Z : FGModuleCat.{w} (PairAlgebra k U V)) :
    ∃ (X : C) (π : (homTensor k U V).obj (X, V) ⟶ Z), Epi π := by
  have := Abelian.hasFiniteBiproducts (C := C)
  obtain ⟨n, s, hs⟩ := homTensor_generates k U V Z
  let X : C := ⨁ fun _ : Fin n ↦ U
  let π : (homTensor k U V).obj (X, V) ⟶ Z := ∑ i,
    (homTensor k U V).map ((biproduct.π (fun _ : Fin n ↦ U) i, 𝟙 V) : (X, V) ⟶ (U, V)) ≫ s i
  obtain ⟨_, -, -⟩ := (isRightExactBilinear_homTensor k U V).rightExactLinear_right V
  let G := (Functor.curry.obj (homTensor k U V)).flip.obj V
  have hι : ∀ i, G.map (biproduct.ι (fun _ : Fin n ↦ U) i) ≫ π = s i := fun i ↦ by
    change _ ≫ ∑ j, G.map (biproduct.π (fun _ : Fin n ↦ U) j) ≫ s j = _
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · rw [← Category.assoc, ← G.map_comp, biproduct.ι_π_self, G.map_id, Category.id_comp]
    · intro j _ hj
      rw [← Category.assoc, ← G.map_comp, biproduct.ι_π_ne _ hj.symm, G.map_zero, zero_comp]
    · simp
  refine ⟨X, π, ⟨fun f g e ↦ hs f g fun i ↦ ?_⟩⟩
  rw [← hι i, Category.assoc, Category.assoc, e]

end

/-- The second factor read in the monoidal opposite. -/
noncomputable def pairBox (k : Type w) [Field k] {C : Type (w + 1)} [Category.{w} C] [Abelian C]
    [Linear k C] {D : Type (w + 1)} [Category.{w} D] [Abelian D] [Linear k D]
    [IsLocallyFinite k C] [IsLocallyFinite k D] (U : C) (V : D) :
    C × Dᴹᵒᵖ ⥤ FGModuleCat.{w} (PairAlgebra k U V) :=
  (𝟭 C).prod (unmopFunctor D) ⋙ homTensor k U V

end Canon
