import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GenericGysin
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LevelClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightPairInputs

/-!
# The inputs of the weights of the family of the product of two objects

The sums of lattices at two roots carry the products of flag closures as the weights of a family
ask, and a family out of the functions on a product, read out of the product of the functions,
is one as they ask: its products of classes of two levels are those of the classes of cohomology.

## Main results

* `LanglandsSatake.flagOpen_preimage_le_slotRootSplit`: the sums off the flag closures.
* `LanglandsSatake.notMem_flagClosure_slotRootSplit`: a fibre of the sums at closures.
* `LanglandsSatake.bijective_gradedComp_gradedPost`,
  `LanglandsSatake.gradedPost_map_hom_mem_degreeClasses`: the clauses of a family read out of a
  product.
* `LanglandsSatake.gradedComp_tensorClasses_levelClasses`: its classes of two levels.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsStatement.MatrixRealisation

open scoped Polynomial TensorProduct DirectSum

open Polynomial (X)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

section Sums

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : IsReductive k H) (ρ : MatrixRealisation k H)
  {P : BorelTorus k H Λ} (F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i)) (N a : ℕ) {b : ℕ}
  {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra.Smooth k R'] {s : R'} (hs : IsUnit s)
  {r q : R'[X]} (hq : IsRootMultiplier N a s r q) (hb : N + a = b)

/-- Off the flag closures of two weights the sums at two roots avoid that of their sum. -/
theorem flagOpen_preimage_le_slotRootSplit (l m : Λ →+ ℤ) :
    (familySumAmbient ρ (slotRootSplit ρ N a b s r q)
        (fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1) ≫
          prod.fst).left ⁻¹ᵁ flagOpen hG F b (l + m) ≤
      (prod.fst : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R' ⟶
        ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k).left ⁻¹ᵁ pairFlagOpen hG F l m :=
  preimage_flagClosure_compl_le hG F _ _ hb (isRowwise_slotRootSplit s r q) l m

include hG in
/-- A fibre of the sums at two roots sends products of closures off the flag closures above. -/
theorem notMem_flagClosure_slotRootSplit (ψ : R' →ₐ[k] k)
    (σ₀ : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ ρ.latticeAmbient b k)
    (hσ₀ : rationalSlice ψ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
      familySumAmbient ρ (slotRootSplit ρ N a b s r q)
        (fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1) ≫
          prod.fst = σ₀)
    (w l m v : Λ →+ ℤ) (hlm : ¬(l + m = w ∨ w P.twoRho < (l + m) P.twoRho))
    (hv : v = w ∨ w P.twoRho < v P.twoRho)
    (z : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k).left)
    (h₁ : (prod.fst : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ _).left z ∈
      ρ.semiInfiniteClosure P N l)
    (h₂ : (prod.snd : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ _).left z ∈
      ρ.semiInfiniteClosure P a m) :
    σ₀.left z ∉ flagClosure F b v := fun hmem => by
  obtain ⟨hlm₁, hlm₂⟩ := not_or.1 hlm
  refine Set.disjoint_left.1 (disjoint_flagClosure_image_rationalSlice (v := v) hG F _
    (fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1) hb
    (isRowwise_slotRootSplit s r q) ψ (l := l) (m := m) ?_ ?_) hmem
    ⟨z, ⟨h₁, h₂⟩, by rw [hσ₀]⟩
  · rcases hv with rfl | hv
    · exact hlm₁
    · exact fun h => hlm₂ (h ▸ hv)
  · rcases hv with rfl | hv
    · exact not_lt.1 hlm₂
    · exact (not_lt.1 hlm₂).trans hv.le

end Sums

section Family

variable {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] {D : Type*}
  [Category D] [Abelian D] [HasExt.{w'} D] (J : C ⥤ D) [J.Additive] [PreservesFiniteLimits J]
  [PreservesFiniteColimits J] {O : D} {S S' M : C} (v : S ≅ S') (G : ∀ n, Ext O (J.obj S) n)

/-- Composition with a family read out of an isomorphic source. -/
theorem gradedComp_gradedPost_map (x : ∀ n, Ext S' M n) :
    gradedComp (gradedPost G (J.map v.hom)) (LanglandsSatake.gradedMap J x) =
      gradedComp G (LanglandsSatake.gradedMap J (gradedPre v.hom x)) :=
  (gradedPost_gradedComp G _ _).trans (congrArg (gradedComp G) (gradedMap_gradedPre _ _ _).symm)

/-- **Bijectivity passes to a family read out of an isomorphic source.** -/
theorem bijective_gradedComp_gradedPost
    (hG : Function.Bijective fun x : ∀ n, Ext S M n => gradedComp G
        (LanglandsSatake.gradedMap J x)) :
    Function.Bijective fun x : ∀ n, Ext S' M n =>
      gradedComp (gradedPost G (J.map v.hom)) (LanglandsSatake.gradedMap J x) := by
  have h : (fun x : ∀ n, Ext S' M n => gradedComp (gradedPost G (J.map v.hom))
      (LanglandsSatake.gradedMap J x)) =
      (fun x => gradedComp G (LanglandsSatake.gradedMap J x)) ∘ gradedPre v.hom :=
    funext (gradedComp_gradedPost_map J v G)
  have hinv : Function.Bijective (gradedPre (D := M) v.hom) :=
    Function.bijective_iff_has_inverse.2 ⟨gradedPre v.inv,
      fun x => by rw [gradedPre_gradedPre, v.inv_hom_id, gradedPre_id],
      fun x => by rw [gradedPre_gradedPre, v.hom_inv_id, gradedPre_id]⟩
  rw [h]
  exact hG.comp hinv

end Family

section Products

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {Y Z T : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [Smooth Z.hom] [Smooth (Y ⨯ Z).hom]
  [QuasiCompact (Y ⨯ Z).hom] [Smooth T.hom] (g : Y ⨯ Z ⟶ T)
  (v : structureModule (Y ⨯ Z) ≅
    ((externalProduct Y Z).obj (structureModule Y)).obj (structureModule Z))
  (G : ∀ n, Ext (structureModule T)
    ((pushforwardDModule g).obj (structureModule (Y ⨯ Z))) n)

omit [IsAlgClosed k] [Smooth Y.hom] [Smooth Z.hom] in
/-- **The degrees pass to the family read out of the product of the functions.** -/
theorem gradedPost_map_hom_mem_degreeClasses (hdeg : ∀ m : ℕ,
      gradedPost G ((pushforwardDModule g).map (dimensionProjection (Y ⨯ Z) m)) ∈
        degreeClasses (-(m : ℤ)) (structureModule T)
          ((pushforwardDModule g).obj (structureModule (Y ⨯ Z)))) (m : ℕ) :
    gradedPost (gradedPost G ((pushforwardDModule g).map v.hom)) ((pushforwardDModule g).map
        ((clopenProjection (differentialOperatorSheaf (Y ⨯ Z))
          (isClosed_dimensionLocus' (Y ⨯ Z) m)).app
            (((externalProduct Y Z).obj (structureModule Y)).obj (structureModule Z)))) ∈
      degreeClasses (-(m : ℤ)) (structureModule T) ((pushforwardDModule g).obj
        (((externalProduct Y Z).obj (structureModule Y)).obj (structureModule Z))) := by
  have : CompactSpace (Y ⨯ Z).left := (quasiCompact_iff_compactSpace _).1 ‹_›
  have hn := (clopenProjection (differentialOperatorSheaf (Y ⨯ Z))
    (isClosed_dimensionLocus' (Y ⨯ Z) m)).naturality v.hom
  simp only [Functor.id_map] at hn
  exact gradedPost_map_mem_degreeClasses (pushforwardDModule g) (hdeg m)
    (hn.trans (congrArg (· ≫ v.hom) (clopenProjection_app_structureModule m)))

end Products

section Levels

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) {N a : ℕ}
  [Smooth (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k).hom]
  {T : Over (Spec (CommRingCat.of k))} [Smooth T.hom]
  (g : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ T)
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  (v : structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≅
    ((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
      (structureModule (ρ.latticeAmbient N k))).obj (structureModule (ρ.latticeAmbient a k)))
  (G : ∀ n, Ext (structureModule T) ((pushforwardDModule g).obj
    (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))) n)

/-- **The classes of two levels in the family** are those of cohomology in the formula of the
Künneth equivalence. -/
theorem gradedComp_tensorClasses_levelClasses (A C : ρ.SatakeCategory P)
    (hA : StableSystem.start A.obj ≤ N) (hC : StableSystem.start C.obj ≤ a)
    (x : (totalPointPushforward (ρ.latticeAmbient N k)).obj (StableSystem.obj A.obj N))
    (y : (totalPointPushforward (ρ.latticeAmbient a k)).obj (StableSystem.obj C.obj a)) :
    gradedComp (gradedPost G ((pushforwardDModule g).map v.hom))
        (LanglandsSatake.gradedMap (pushforwardDModule g) (tensorClasses
          (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
          (levelClasses (ρ.latticeAmbient N k) (M := StableSystem.obj A.obj N))
          (levelClasses (ρ.latticeAmbient a k) (M := StableSystem.obj C.obj a)) (x ⊗ₜ[k] y))) =
      gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule g) (gradedPre v.hom
        (productClasses.{u, u} k (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
          (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
          (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj C.obj a)
          (cohomologyClasses ρ γ hγ A N (cohomologyLevel γ A hA x))
          (cohomologyClasses ρ γ hγ C a (cohomologyLevel γ C hC y))))) := by
  refine (gradedComp_gradedPost_map (pushforwardDModule g) v G _).trans
    (congrArg (fun t => gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule g)
        (gradedPre v.hom t))) ?_)
  refine (tensorClasses_tmul (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
    (levelClasses (ρ.latticeAmbient N k) (M := StableSystem.obj A.obj N))
    (levelClasses (ρ.latticeAmbient a k) (M := StableSystem.obj C.obj a)) x y).trans ?_
  exact congrArg₂
    (fun f f' => productClasses.{u, u} k
      (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
      (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
      (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj C.obj a) f f')
    (cohomologyClasses_cohomologyLevel ρ γ hγ A hA x).symm
    (cohomologyClasses_cohomologyLevel ρ γ hγ C hC y).symm

end Levels

end SatakePackage.LanglandsSatake

end
