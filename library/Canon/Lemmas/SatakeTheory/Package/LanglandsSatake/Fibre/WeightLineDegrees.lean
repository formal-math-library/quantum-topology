import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LevelClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProductFactorFibre
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightPairDegrees

/-!
# The degree of a class at the origin of a family on the line

A family read at two slices has, read at one of them, the degree of its reading at the other, when
the reading at the first is injective and so are the Gysin maps at the second. At the levels of two
objects the products of classes of two degrees, moved by a fundamental family, have the sum as
degree, and a class of cohomology whose bottom classes have degree `e` has degree `e`.

## Main results

* `LanglandsSatake.mem_degreeClasses_of_readings`: two readings of a family have the same degree.
* `LanglandsSatake.mem_cohomologyGrading_part_of_lineReading`: the degree at the origin.
* `LanglandsSatake.gradedComp_gradedMap_cohomologyProduct_mem_degreeClasses`: products add degrees.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation

open scoped TensorProduct DirectSum

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

section Graded

variable {R V W ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {U : ℕ → Type*} [∀ n, AddCommGroup (U n)] [∀ n, Module R (U n)]

/-- A linear map to families takes homogeneous elements to a submodule when it does so for those
that come from a graded module mapping onto its source. -/
theorem map_mem_of_level (f : V →ₗ[R] W) (hf : Function.Surjective f) (φ : W →ₗ[R] ∀ n, U n)
    {ψ : V → ∀ n, U n} (h : ∀ v, φ (f v) = ψ v) {p : ι → Submodule R V} {q : ι → Submodule R W}
    (hp : ⨆ i, p i = ⊤) (hq : iSupIndep q) (hpq : ∀ i, ∀ z ∈ p i, f z ∈ q i) {e : ι}
    {S : Submodule R (∀ n, U n)} (hS : ∀ z ∈ p e, ψ z ∈ S) {x : W} (hx : x ∈ q e) : φ x ∈ S := by
  obtain ⟨y, rfl⟩ := hf x
  obtain ⟨a, ha, hay⟩ := exists_mem_of_map_mem f p hp hq hpq hx
  rw [← hay, h]
  exact hS a ha

/-- A linear map that is zero unless a condition holds takes values in every submodule when the
condition fails. -/
theorem apply_mem_of_dif_neg {c : Prop} {_ : Decidable c} {t : c → (W →ₗ[R] ∀ n, U n)} (h : ¬c)
    {φ : W →ₗ[R] ∀ n, U n} (hφ : φ = if h : c then t h else 0) (S : Submodule R (∀ n, U n))
    (x : W) : φ x ∈ S := by
  rw [hφ, dif_neg h]
  exact S.zero_mem

/-- An injective linear map to families, carrying the parts of a graded module to independent ones,
detects the parts. -/
theorem mem_of_map_mem (f : V →ₗ[R] ∀ n, U n) (hf : Function.Injective f) {p : ι → Submodule R V}
    {q : ι → Submodule R (∀ n, U n)} (hp : ⨆ i, p i = ⊤) (hq : iSupIndep q)
    (hpq : ∀ i, ∀ z ∈ p i, f z ∈ q i) {e : ι} {y : V} (hy : f y ∈ q e) : y ∈ p e := by
  obtain ⟨a, ha, hay⟩ := exists_mem_of_map_mem f p hp hq hpq hy
  exact hf hay ▸ ha

end Graded

section Readings

variable {k : Type u} [Field k] [CharZero k] {Y Y' T : Over (Spec (CommRingCat.of k))}
  [Smooth Y.hom] [Smooth Y'.hom] [Smooth T.hom]
  (p : T ⟶ Y) (s : Γ(T.left, ⊤)) (p' : T ⟶ Y') (s' : Γ(T.left, ⊤))
  [SmoothOfRelativeDimension 1 p.left] [SmoothOfRelativeDimension 1 p'.left]
  [(sliceImage p s).Additive] [PreservesFiniteLimits (sliceImage p s)]
  [PreservesFiniteColimits (sliceImage p s)] [(sliceImage p' s').Additive]
  [PreservesFiniteLimits (sliceImage p' s')] [PreservesFiniteColimits (sliceImage p' s')]
  {O L : SheafOfModules.{u} (differentialOperatorSheaf T)}
  {O₁ A₁ : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {O₀ A₀ : SheafOfModules.{u} (differentialOperatorSheaf Y')}

/-- **Two readings of a family have the same degree**, when the first is injective and the Gysin
maps at the second are. -/
theorem mem_degreeClasses_of_readings (γ : Ext O ((sliceImage p s).obj O₁) 1)
    (cls : Ext L ((sliceImage p s).obj A₁) 1) (γ' : Ext O ((sliceImage p' s').obj O₀) 1)
    (cls' : Ext L ((sliceImage p' s').obj A₀) 1) {e : ℤ} {z : ∀ n, Ext O₁ A₁ n}
    {w : ∀ n, Ext O₀ A₀ n} {ξ : ∀ n, Ext O L n}
    (hz : ∀ n, gysinClass (sliceImage p s) γ (add_comm 1 n) (z n) = (ξ n).comp cls rfl)
    (hw : ∀ n, gysinClass (sliceImage p' s') γ' (add_comm 1 n) (w n) = (ξ n).comp cls' rfl)
    (hinj : ∀ n, Function.Injective fun x : Ext O L n => x.comp cls (rfl : n + 1 = n + 1))
    (hinj' : ∀ r, Function.Injective
      (gysinClass (sliceImage p' s') γ' (N := A₀) (rfl : 1 + r = 1 + r)))
    (he : z ∈ degreeClasses e O₁ A₁) : w ∈ degreeClasses e O₀ A₀ := by
  refine mem_degreeClasses_iff.2 (funext fun n => ?_)
  have hb : ∀ d (h : 1 + n = d),
      Function.Injective (gysinClass (sliceImage p' s') γ' (N := A₀) h) := by
    rintro _ rfl
    exact hinj' n
  refine hb _ (add_comm 1 n) ?_
  rw [gysinClass_degreeProjection p' s' γ' cls' hw n,
    mem_degreeClasses_iff.1 (mem_degreeClasses_of_reading p s γ cls hz hinj he), hw n]

end Readings

section Pair

variable {k : Type u} [Field k] [CharZero k] {Y Z W : Over (Spec (CommRingCat.of k))}
  [Smooth Y.hom] [Smooth Z.hom] [Smooth W.hom] [Smooth (Y ⨯ Z).hom] [CompactSpace (Y ⨯ Z).left]
  (F : SheafOfModules.{u} (differentialOperatorSheaf (Y ⨯ Z)) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf W))
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {O₂ : SheafOfModules.{u} (differentialOperatorSheaf W)}
  {A : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {B : SheafOfModules.{u} (differentialOperatorSheaf Z)}

/-- **Products of classes moved by a fundamental family add degrees.** -/
theorem gradedComp_gradedMap_productClasses_mem_degreeClasses
    (v : structureModule (Y ⨯ Z) ⟶
      ((externalProduct Y Z).obj (structureModule Y)).obj (structureModule Z))
    (G : ∀ m, Ext O₂ (F.obj (structureModule (Y ⨯ Z))) m)
    (hG : ∀ m : ℕ, gradedPost G (F.map (dimensionProjection (Y ⨯ Z) m)) ∈
      degreeClasses (-(m : ℤ)) O₂ (F.obj (structureModule (Y ⨯ Z))))
    {e e' : ℤ} {x : ∀ n, Ext (structureModule Y) A n}
    (hx : x ∈ degreeClasses e (structureModule Y) A) {y : ∀ n, Ext (structureModule Z) B n}
    (hy : y ∈ degreeClasses e' (structureModule Z) B) :
    gradedComp G (LanglandsSatake.gradedMap F (gradedPre v (productClasses.{u, u} k
        (externalProduct Y Z)
      (structureModule Y) A (structureModule Z) B x y))) ∈
        degreeClasses (e + e') O₂ (F.obj (((externalProduct Y Z).obj A).obj B)) :=
  gradedComp_gradedMap_mem_degreeClasses F G
    (fun m => by rw [clopenProjection_app_structureModule]; exact hG m)
    (externalClasses_mem_degreeClasses v hx hy)

end Pair

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

/-- **The classes on a level of cohomology of degree `e` have degree `e`.** -/
theorem cohomologyClasses_mem_degreeClasses (A : ρ.SatakeCategory P) (b : ℕ) {e : ℤ}
    {x : (ρ.cohomology P γ).obj A} (hx : x ∈ (ρ.cohomologyGrading P γ).part A e) :
    cohomologyClasses ρ γ hγ A b x ∈ degreeClasses e
      (structureModule (ρ.latticeAmbient b k)) (StableSystem.obj A.obj b) := by
  by_cases h : StableSystem.start A.obj ≤ b
  · exact map_mem_of_level (S := degreeClasses e (structureModule (ρ.latticeAmbient b k))
      (StableSystem.obj A.obj b)) (cohomologyLevel γ A h) (bijective_cohomologyLevel P ρ γ hγ A h).2
      (cohomologyClasses ρ γ hγ A b) (cohomologyClasses_cohomologyLevel ρ γ hγ A h)
      ((totalPointPushforwardGrading (ρ.latticeAmbient b k)).iSup_eq_top _)
      ((ρ.cohomologyGrading P γ).independent A)
      (fun i z hz => cohomologyLevel_mem_cohomologyGrading ρ γ A h i hz)
      (fun z hz => classesEquiv_mem_degreeClasses (ρ.latticeAmbient b k) _ hz) hx
  · exact apply_mem_of_dif_neg h rfl _ x

/-- **The products of the classes of two objects on two levels, moved by a fundamental family and
followed by a map of the fibre, add degrees**: the right side of the Künneth equivalence at a
generic fibre. -/
theorem gradedComp_gradedMap_cohomologyProduct_mem_degreeClasses {N a : ℕ}
    {W : Over (Spec (CommRingCat.of k))} [Smooth W.hom]
    [Smooth (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k).hom]
    (σ₀ : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ W)
    [PreservesFiniteLimits (pushforwardDModule σ₀)]
    [PreservesFiniteColimits (pushforwardDModule σ₀)]
    (v : structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⟶
      ((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
        (structureModule (ρ.latticeAmbient N k))).obj (structureModule (ρ.latticeAmbient a k)))
    (G : ∀ m, Ext.{u} (structureModule W)
      ((pushforwardDModule σ₀).obj
        (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))) m)
    (hG : ∀ m : ℕ, gradedPost G ((pushforwardDModule σ₀).map
        (dimensionProjection (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) m)) ∈
      degreeClasses (-(m : ℤ)) (structureModule W)
        ((pushforwardDModule σ₀).obj
          (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))))
    (A C : ρ.SatakeCategory P) {e e' : ℤ} {x : (ρ.cohomology P γ).obj A}
    (hx : x ∈ (ρ.cohomologyGrading P γ).part A e) {y : (ρ.cohomology P γ).obj C}
    (hy : y ∈ (ρ.cohomologyGrading P γ).part C e')
    {N' : SheafOfModules.{u} (differentialOperatorSheaf W)}
    (w : (pushforwardDModule σ₀).obj
      (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
        (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a)) ⟶ N') :
    gradedPost (gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule σ₀) (gradedPre v
      (productClasses.{u, u} k (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
        (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
        (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj C.obj a)
        (cohomologyClasses ρ γ hγ A N x) (cohomologyClasses ρ γ hγ C a y))))) w ∈
      degreeClasses (e + e') (structureModule W) N' := by
  have : QuasiCompact (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k).hom :=
    (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)).property.2.2
  have : CompactSpace (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k).left :=
    compactSpace_of_quasiCompact _
  have h := gradedComp_gradedMap_productClasses_mem_degreeClasses
    (Y := ρ.latticeAmbient N k) (Z := ρ.latticeAmbient a k) (pushforwardDModule σ₀) v G hG
    (cohomologyClasses_mem_degreeClasses ρ γ hγ A N hx)
    (cohomologyClasses_mem_degreeClasses ρ γ hγ C a hy)
  exact mem_degreeClasses_iff.2 ((degreeProjection_gradedPost (e := e + e') _ _).trans
    (congrArg (gradedPost · w) (mem_degreeClasses_iff.1 h)))

variable (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
    (supportedModules ρ b).ι ⋙ graphLift ρ 0 b) {b : ℕ}
  {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
  (κ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
  [IsIso κ] [ConnectedSpace (PrimeSpectrum H)] (hR : HopfAlgebra.IsReductive k H)
  (D : ρ.SatakeCategory P) (hD : StableSystem.start D.obj ≤ b)
  (hM : supportedModules ρ b (StableSystem.obj D.obj b)) {e : ℤ} {v : (ρ.cohomology P γ).obj D}

include hR hD hM in
/-- **A class whose bottom classes have degree `e` has degree `e`.** -/
theorem mem_cohomologyGrading_part_of_bottomClasses
    (hv : bottomClasses ρ θ κ γ hγ D v ∈
      degreeClasses e Z ((graphLift ρ 0 b).obj (StableSystem.obj D.obj b))) :
    v ∈ (ρ.cohomologyGrading P γ).part D e := by
  have := finite_cohomology hR P ρ γ hγ D
  exact mem_of_map_mem (bottomClasses ρ θ κ γ hγ D) (bijective_bottomClasses ρ θ κ γ hγ D hD hM).1
    ((ρ.cohomologyGrading P γ).iSup_eq_top D) iSupIndep_degreeClasses
    (fun i z hz => bottomClasses_mem_degreeClasses ρ θ κ γ hγ D hz) hv

variable {T : Over (Spec (CommRingCat.of k))} [Smooth T.hom] (p : T ⟶ ρ.latticeAmbient b k)
  (s₁ s₀ : Γ(T.left, ⊤)) [SmoothOfRelativeDimension 1 p.left]
  [(sliceImage p s₁).Additive]
  [PreservesFiniteLimits (sliceImage p s₁)] [PreservesFiniteColimits (sliceImage p s₁)]
  [(sliceImage (p ≫ inverseLattice ρ b) s₀).Additive]
  [PreservesFiniteLimits (sliceImage (p ≫ inverseLattice ρ b) s₀)]
  [PreservesFiniteColimits (sliceImage (p ≫ inverseLattice ρ b) s₀)]
  {L : SheafOfModules.{u} (differentialOperatorSheaf T)}
  {O₁ N : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  {O : SheafOfModules.{u} (differentialOperatorSheaf T)}
  (γ₁ : Ext O ((sliceImage p s₁).obj O₁) 1) (cls₁ : Ext L ((sliceImage p s₁).obj N) 1)
  (γ₀ : Ext O ((sliceImage (p ≫ inverseLattice ρ b) s₀).obj Z) 1)
  (cls₀ : Ext L ((sliceImage (p ≫ inverseLattice ρ b) s₀).obj (windowObj ρ P D 0 b)) 1)

include hR hD hM in
/-- **The degree at the origin**: a class whose bottom classes are read at the origin from a family
reading elsewhere in degree `e` has degree `e`. -/
theorem mem_cohomologyGrading_part_of_lineReading {z : ∀ n, Ext O₁ N n}
    {ξ : ∀ n, Ext O L n}
    (hz : ∀ n, gysinClass (sliceImage p s₁) γ₁ (add_comm 1 n) (z n) = (ξ n).comp cls₁ rfl)
    (hv : ∀ n, gysinClass (sliceImage (p ≫ inverseLattice ρ b) s₀) γ₀ (add_comm 1 n)
      (bottomClasses ρ θ κ γ hγ D v n) = (ξ n).comp cls₀ rfl)
    (hinj₁ : ∀ n, Function.Injective fun x : Ext O L n => x.comp cls₁ (rfl : n + 1 = n + 1))
    (hinj₀ : ∀ r, Function.Injective (gysinClass (sliceImage (p ≫ inverseLattice ρ b) s₀)
      γ₀ (N := windowObj ρ P D 0 b) (rfl : 1 + r = 1 + r)))
    (he : z ∈ degreeClasses e O₁ N) : v ∈ (ρ.cohomologyGrading P γ).part D e := by
  have := isIso_inverseLattice ρ b
  have : IsIso (inverseLattice ρ b).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (inverseLattice ρ b)))
  have : SmoothOfRelativeDimension 1 (p ≫ inverseLattice ρ b).left :=
    inferInstanceAs (SmoothOfRelativeDimension (1 + 0) (p.left ≫ (inverseLattice ρ b).left))
  exact mem_cohomologyGrading_part_of_bottomClasses ρ γ hγ θ κ hR D hD hM
    (mem_degreeClasses_of_readings p s₁ (p ≫ inverseLattice ρ b) s₀ γ₁ cls₁ γ₀ cls₀ hz hv
      hinj₁ hinj₀ he)

end SatakePackage.LanglandsSatake

end
