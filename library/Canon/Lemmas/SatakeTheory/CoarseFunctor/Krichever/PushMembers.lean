import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PushSteps

/-!
# The smallest member of a family of coordinates

Colours with poles at a point are pushforwards from the space of one further point.  The
coefficients of degrees from `-n` to `n - 1` of the sections with poles of order at most `n` form a
family of coordinates.  Without them there remain the sections with zeros of order at least `n`.  So
the smallest member of the family is the pushforward for the bound `-n` for the poles.

## Main results

* `SatakeTheory.CoarseFunctor.PolarColours.exists_iso_push_empty`
-/

universe v₁ v₂ w v u u₁ u₂

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory Limits Pretriangulated GradedSystem CartesianMonoidalCategory

/-- Cofibres of the same maps, indexed in two ways. -/
theorem exists_iso_of_distinguished_desc {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {a x y z : C}
    {ι κ : Type*} [Finite ι] [Finite κ] (e : κ ≃ ι) {f : ι → (a ⟶ x)} {q : x ⟶ y}
    {r : y ⟶ (⨁ fun _ : ι => a)⟦(1 : ℤ)⟧} (hT : Triangle.mk (biproduct.desc f) q r ∈ distTriang C)
    {q' : x ⟶ z} {r' : z ⟶ (⨁ fun _ : κ => a)⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk (biproduct.desc fun i => f (e i)) q' r' ∈ distTriang C) :
    ∃ i : y ≅ z, q ≫ i.hom = q' := by
  let g := biproduct.whiskerEquiv (f := fun _ : κ => a) (g := fun _ : ι => a) e fun _ => Iso.refl a
  have hg : biproduct.desc (fun i => f (e i)) = g.hom ≫ biproduct.desc f :=
    biproduct.hom_ext' _ _ fun i => by simp [g]
  let T := isoTriangleOfIso₁₂ _ _ hT' hT g (Iso.refl _) ((Category.comp_id _).trans hg)
  have h : q' ≫ T.hom.hom₃ = q := T.hom.comm₂.trans (Category.id_comp q)
  exact ⟨(Triangle.π₃.mapIso T).symm, (Iso.comp_inv_eq (Triangle.π₃.mapIso T)).2 h.symm⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {S : Type u₁} [Category.{v₁} S]
  {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] [∀ A, Preadditive (𝒜 A)] [∀ A, Linear k (𝒜 A)]
  [∀ A, MonoidalPreadditive (𝒜 A)] {F : TensorPullback 𝒜}
  [∀ {A B : S} (f : A ⟶ B), (F.map f).Additive] [∀ {A B : S} (f : A ⟶ B), (F.map f).Linear k]
  [CartesianMonoidalCategory S] [BraidedCategory S] {U E : S} [MonObj U] [IsCommMonObj U]
  {d : E ⟶ U} {D : Type v} [Category.{w} D] {E' : D ⥤ 𝒜 U} [E'.IsEquivalence] [HasConvolution F U]
  [HasZeroObject (𝒜 E)] [HasShift (𝒜 E) ℤ] [∀ n : ℤ, (shiftFunctor (𝒜 E) n).Additive]
  [Pretriangulated (𝒜 E)] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] [Linear k D]
  [E'.Additive] [E'.Linear k] [(E' ⋙ F.map d).CommShift ℤ] [(E' ⋙ F.map d).IsTriangulated]
  [∀ M : 𝒜 E, (tensorLeft M).CommShift ℤ] [∀ M : 𝒜 E, (tensorLeft M).IsTriangulated]

attribute [local instance] Hom.monoid Hom.commMonoid

/-- **The smallest member of the family** is the pushforward for the bound `-n` for the poles. -/
theorem PolarColours.exists_iso_push_empty (hE : ∀ c : 𝒜 E, HasPush F d c E') {p : 𝟙_ S ⟶ E}
    (w : p ≫ d = 1) (hd : d * d = d) {R : RepresentationVectors (F.map p) k H}
    {P : PoleVectors (F.map p)} {s : 𝒜 E} {u : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj s} (hP : P.HasSteps u)
    {r : ℕ} {V : FDComod.{u, u} k H} (b : Module.Basis (Fin r) k V) (hu : ∀ N : D,
      Function.Bijective fun (φ : R.obj V ⊗ s ⟶ (F.map d).obj (E'.obj N)) i =>
        vectorMul (F.map p) (R.vector V (b.coord i)) u ≫ (F.map p).map φ) {n : ℕ} {K : D} :
    letI := convolution F E'
    ∀ {q : (ofPush hE w hd R P).obj V n ⟶ K} {δ : K ⟶ (⨁ fun _ :
        {i : Fin r × Set.Ico (-n : ℤ) n // i ∉ (∅ : Finset _)} => 𝟙_ D)⟦(1 : ℤ)⟧},
      Triangle.mk (biproduct.desc fun i : {i // i ∉ (∅ : Finset _)} =>
        (ofPush hE w hd R P).coef V n i.1.2 (b.coord i.1.1)) q δ ∈ distTriang D →
    ∃ e : (pushFunctor hE).obj (R.obj V ⊗ P.obj (-n)) ≅ K, (pushFunctor hE).map
      (R.obj V ◁ P.incl (neg_le_self n.cast_nonneg)) ≫ e.hom = q := by
  let := convolution F E'
  intro q δ hT
  obtain ⟨ε, hε⟩ := exists_distinguished_poles hE w hP b hu (m := n) (n := n) (by omega)
  exact exists_iso_of_distinguished_desc (Equiv.subtypeUnivEquiv fun i =>
    Finset.notMem_empty i) hε hT

end SatakeTheory.CoarseFunctor

end
