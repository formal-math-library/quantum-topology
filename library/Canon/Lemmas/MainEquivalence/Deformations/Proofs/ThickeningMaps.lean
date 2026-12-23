import Canon.Lemmas.MainEquivalence.Deformations.Proofs.DeformedImages
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.FullRepresentations
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ReachedProducts
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.VacuumDerivations

/-!
# First-order deformations kill the maps from the vacuum object

A first-order deformation of a local system gives a class between the direct images of sheaves on
its two members.  The image of this class under the left adjoint of a Langlands functor kills all
maps from the vacuum object, if the dual group is semisimple.

There is a natural derivation of the representations that reaches the Lie algebra and gives an
operator on each integral of products of representations at moving points.  These operators kill
the maps from the vacuum object.  They give the class of the deformation, and the direct image is
reached from such integrals.

## Main result

* `SatakeTheory.MainEquivalence.comp_map_eq_zero_of_thickening`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral Limits Pretriangulated
  DerivedGeometry.Prestack MonoidalCategory SatakeTheory.Tori

namespace SatakeTheory.MainEquivalence

/-- A map that kills a set of maps kills their sums. -/
theorem comp_eq_zero_of_mem_closure {C : Type*} [Category* C] [Preadditive C] {Y M M' : C}
    {s : Set (Y ⟶ M)} (m : M ⟶ M') (h : ∀ b ∈ s, b ≫ m = 0) {a : Y ⟶ M}
    (ha : a ∈ AddSubgroup.closure s) : a ≫ m = 0 := by
  induction ha using AddSubgroup.closure_induction with
  | mem b hb => exact h b hb
  | zero => exact zero_comp
  | add x y _ _ hx hy => rw [Preadditive.add_comp, hx, hy, add_zero]
  | neg x _ hx => rw [Preadditive.neg_comp, hx, neg_zero]

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [LieAlgebra.IsKilling k (HopfAlgebra.PointDerivation k Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj

/-- **The class of a first-order deformation** kills the maps from the vacuum object. -/
theorem comp_map_eq_zero_of_thickening {s}
    (h : IsResolvedLift (nerveMap (localSystemAlgebras X Hd)) f.left s)
    {A A₀ : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
    [IsNoetherianRing A₀.toBunPoint.algebra] (m : A ⟶ A₀)
    (σ : A₀.toBunPoint.algebra ⟶ A.toBunPoint.algebra) (hσ : σ ≫ m.toBunHom.map = 𝟙 _)
    {ε : A.toBunPoint.algebra} (hε : ∀ a, m.toBunHom.map.hom a = 0 ↔ ∃ b, a = b * ε)
    (hε' : ∀ b, b * ε = 0 ↔ m.toBunHom.map.hom b = 0)
    {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k A.toBunPoint.algebra)) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X BG))} (adjG : h.value ⟨A, trivial⟩ ⊣ G)
    {I : Ideal A.toBunPoint.algebra} (hI : I = RingHom.ker m.toBunHom.map.hom) {d}
    (hd : Triangle.mk ((ordinaryModules A.toBunPoint.algebra).map (ModuleCat.ofHom I.subtype))
      ((ordinaryModules _).map (ModuleCat.ofHom I.mkQ)) d ∈ distTriang _) {i : ℤ}
    (a : (e.obj (hoObj (structureSheaf (localSystems X BG))))⟦i⟧ ⟶
      (G ⋙ e).obj ((ordinaryModules _).obj (.of _ (_ ⧸ I)))) : a ≫ (G ⋙ e).map d = 0 := by
  obtain ⟨V, _, _, _, hV⟩ := exists_full_representationFunctor hη
  obtain ⟨Q, w, T, T', r, t, hw, ht, h₁, h₂⟩ :=
    exists_derivation (f := f) hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hV
  obtain ⟨κ, hκ⟩ := exists_forall_comp_eq hGd hw ht h m σ hσ hε hε' adjG hI hd
  obtain ⟨κ', hκ'⟩ := h₂ h adjG (.of _ I) κ
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨G', adjG', -⟩ := exists_rightAdjoint_pointValue
    (isPerfectArtinStack_localSystems (X := X) hGd hη) (h.algebra_app ⟨A₀, trivial⟩)
  obtain ⟨W, -, hW, hW'⟩ := h.exists_pointSlice_functor (j := ⟨A₀, trivial⟩)
    (y := (localSystemPoint f A₀).pt) rfl
  obtain ⟨adjQ⟩ := hW' adjG'
  have hm : Function.Surjective m.toBunHom.map.hom := fun x => ⟨σ.hom x,
    congrArg (fun g : A₀.toBunPoint.algebra ⟶ A₀.toBunPoint.algebra => g.hom x) hσ⟩
  subst hI
  obtain ⟨j⟩ := h.nonempty_image_freeModule_iso (i := ⟨A, trivial⟩) (j := ⟨A₀, trivial⟩)
    (ObjectProperty.homMk m) adjG hm adjG'
  let j' := eqToIso (congrArg G'.obj hW) ≪≫ j
  have key := comp_eq_zero_of_mem_closure (e.map (j'.hom ≫ G.map d)) ?_
    (mem_closure_isProductColour hGd hη (isCocomplete_halfTwisted L) hc adj hV adjQ
      (a ≫ e.map j'.inv))
  · refine Eq.trans (congrArg (a ≫ ·) ?_) ((Category.assoc _ _ _).symm.trans key)
    exact (congrArg e.map (Iso.inv_hom_id_assoc j' (G.map d)).symm).trans (e.map_comp _ _)
  · rintro _ ⟨N, hN, a', b, rfl⟩
    obtain ⟨N', g, hg⟩ := hN.exists_isProductOperator fun U => withCoefficients
      (ColourProduct.pointValues X V) (w.app U) (t ≫ (colourPullback _).map r)
    obtain ⟨ψ, hψ⟩ := hκ hκ' hg (b ≫ j'.hom)
    refine (Category.assoc _ _ _).trans ((congrArg (a' ≫ ·) ((e.map_comp _ _).symm.trans
      ((congrArg e.map ((Category.assoc _ _ _).symm.trans hψ)).trans (e.map_comp _ _)))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h₁ g hg a')).trans zero_comp)

end SatakeTheory.MainEquivalence
