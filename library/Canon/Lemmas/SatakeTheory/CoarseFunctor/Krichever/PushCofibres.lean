import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ColourTorsor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PushSteps

/-!
# Cofibres of coefficients as pushforwards

Colours with poles at a point are pushforwards from the space of one further point.  Let the vectors
in the fibre where this point is the fixed one be the maps from an object.  Then the coefficients of
given degrees are maps over the further point.  This file shows that their cofibre gives the cofibre
of the coefficients of the colours.

## Main results

* `SatakeTheory.CoarseFunctor.PolarColours.isCofibre_ofPush`
-/

universe v₁ v₂ w v u u₁ u₂

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory Limits Pretriangulated GradedSystem CartesianMonoidalCategory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {S : Type u₁} [Category.{v₁} S]
  {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] [∀ A, Preadditive (𝒜 A)] [∀ A, Linear k (𝒜 A)]
  [∀ A, MonoidalPreadditive (𝒜 A)] {F : TensorPullback 𝒜}
  [∀ {A B : S} (f : A ⟶ B), (F.map f).Additive] [∀ {A B : S} (f : A ⟶ B), (F.map f).Linear k]
  [CartesianMonoidalCategory S] [BraidedCategory S] {U E : S} [MonObj U] [IsCommMonObj U]
  {d : E ⟶ U} {D : Type v} [Category.{w} D] {E' : D ⥤ 𝒜 U} [E'.IsEquivalence] [HasConvolution F U]
  [HasZeroObject (𝒜 E)] [HasShift (𝒜 E) ℤ] [∀ n : ℤ, (shiftFunctor (𝒜 E) n).Additive]
  [Pretriangulated (𝒜 E)] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasFiniteBiproducts D] [Linear k D]
  [E'.Additive] [E'.Linear k] [(E' ⋙ F.map d).CommShift ℤ] [(E' ⋙ F.map d).IsTriangulated]
  [∀ M : 𝒜 E, (tensorLeft M).CommShift ℤ] [∀ M : 𝒜 E, (tensorLeft M).IsTriangulated]

attribute [local instance] Hom.monoid Hom.commMonoid

/-- **Cofibres of coefficients** of the colours for a representation are pushforwards of products
with the cofibres of the coefficients over the further point. -/
theorem PolarColours.isCofibre_ofPush (hE : ∀ c : 𝒜 E, HasPush F d c E') {p : 𝟙_ S ⟶ E}
    (w : p ≫ d = 1) (hd : d * d = d) {R : RepresentationVectors (F.map p) k H}
    {P : PoleVectors (F.map p)} {s : 𝒜 E} {u : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj s}
    {r : ℕ} {V : FDComod.{u, u} k H} (b : Module.Basis (Fin r) k V) (hu : ∀ N : D,
      Function.Bijective fun (φ : R.obj V ⊗ s ⟶ (F.map d).obj (E'.obj N)) i =>
        vectorMul (F.map p) (R.vector V (b.coord i)) u ≫ (F.map p).map φ) {n : ℕ}
    {J : Finset (Set.Ico (-n : ℤ) n)} {I : Finset (Fin r × Set.Ico (-n : ℤ) n)}
    (hI : ∀ i, i ∈ I ↔ i.2 ∈ J) {f : {j // j ∉ J} → (s ⟶ P.obj n)}
    (hf : ∀ j, u ≫ (F.map p).map (f j) = P.coef n j.1) {K : 𝒜 E} {q : P.obj n ⟶ K} {δ : _}
    (hT : Triangle.mk (biproduct.desc f) q δ ∈ distTriang (𝒜 E)) :
    letI := convolution F E'
    (ofPush hE w hd R P).IsCofibre b I ((pushFunctor hE).obj (R.obj V ⊗ K)) := by
  let := convolution F E'
  let ι (j : {j // j ∉ J}) : s ⟶ ⨁ fun _ : {j // j ∉ J} => s := biproduct.ι (fun _ => s) j
  let e (i : {i // i ∉ I}) : {j // j ∉ J} := ⟨i.1.2, fun h => i.2 ((hI _).2 h)⟩
  have hv (i : Fin r) (j) {M : 𝒜 E} (φ : R.obj V ⊗ ⨁ (fun _ : {j // j ∉ J} => s) ⟶ M) :
      vectorMul (F.map p) (R.vector V (b.coord i)) (u ≫ (F.map p).map (ι j)) ≫ (F.map p).map φ =
        vectorMul (F.map p) (R.vector V (b.coord i)) u ≫ (F.map p).map (R.obj V ◁ ι j ≫ φ) := by
    rw [Functor.map_comp, ← Category.assoc, vectorMul_whiskerLeft]
  have hl {M : 𝒜 E} (ψ : {j // j ∉ J} → (R.obj V ⊗ s ⟶ M)) (j) :
      R.obj V ◁ ι j ≫ (leftDistributor (R.obj V) fun _ => s).hom ≫ biproduct.desc ψ = ψ j := by
    rw [biproduct_ι_comp_leftDistributor_hom_assoc, biproduct.ι_desc]
  obtain ⟨ε, h⟩ := exists_distinguished_coeff hE w ((tensorLeft (R.obj V)).map_distinguished _ hT)
    (ι := {i // i ∉ I}) (u := fun i => vectorMul (F.map p) (R.vector V (b.coord i.1.1))
      (u ≫ (F.map p).map (ι (e i)))) fun N => by
    refine ⟨fun φ φ' h => leftDistributor_ext_left fun j => (hu N).1 (funext fun i => ?_),
      fun x => ?_⟩
    · exact (hv i j φ).symm.trans ((congrFun h ⟨(i, j.1), fun h => j.2 ((hI _).1 h)⟩).trans
        (hv i j φ'))
    · choose ψ hψ using fun j : {j // j ∉ J} =>
        (hu N).2 fun i => x ⟨(i, j.1), fun h => j.2 ((hI _).1 h)⟩
      exact ⟨(leftDistributor _ _).hom ≫ biproduct.desc ψ, funext fun i => (hv _ _ _).trans
        ((congrArg (fun g => _ ≫ (F.map p).map g) (hl ψ (e i))).trans (congrFun (hψ (e i)) i.1.1))⟩
  have h' := funext fun i : {i // i ∉ I} => congrArg ((hE _).coeff w) ((hv i.1.1 (e i)
    (R.obj V ◁ biproduct.desc f)).trans (?_ : _ = vectorMul (F.map p)
      (R.vector V (b.coord i.1.1)) (P.coef n i.1.2)))
  · exact ⟨_, ε, cast (congrArg (fun g => Triangle.mk (biproduct.desc g) _ ε ∈ distTriang D) h') h⟩
  · rw [← MonoidalCategory.whiskerLeft_comp, biproduct.ι_desc, vectorMul_whiskerLeft, hf]

end SatakeTheory.CoarseFunctor

end
