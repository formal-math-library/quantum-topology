import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ComposedModifications
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FamilyLoops
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LatticeMorphisms
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SourceRoots
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SourceValues
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.VersalModifications
import Canon.Lemmas.SatakeTheory.HeckeSlices.RootLifts

/-!
# Crystals with the values of a crystal on bundles, on schemes of lattices

## Main definitions and results

* `SatakeTheory.HeckeSlices.HasTypedValues`: the values on a scheme with a map to that of lattices.
* `SatakeTheory.HeckeSlices.HasTypedValues.isModified`: they describe a crystal by modifications.
* `SatakeTheory.HeckeSlices.HasSourceValues.hasTypedValues`: the values along a family of loops.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsStatement LanglandsStatement.PuncturedDiscData DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel SatakeTheory.OpenWindow SatakeTheory.Transforms
open scoped TensorProduct

namespace SatakeTheory.HeckeSlices

section Algebras

/-- An affine open part of a reduced scheme of lattices has a reduced algebra of finite type. -/
theorem finiteType_isReduced_of_openPart {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FinitePresentation k H] {ρ : MatrixRealisation k H} {N : ℕ}
    {Γ : Over (Spec (CommRingCat.of k))} (i : Γ ⟶ ρ.latticeAmbient N k) [IsClosedImmersion i.left]
    [IsReduced Γ.left] {U : Γ.left.Opens} {C : CommAlgCat.{u} k} (ε : testScheme C ≅ openPart U) :
    Algebra.FiniteType k C ∧ _root_.IsReduced C := by
  constructor
  · obtain ⟨_, -, -⟩ := smoothSeparatedFiniteType_latticeAmbient (k := k) ρ N
    have h : (testScheme C).hom = ε.hom.left ≫ U.ι ≫ i.left ≫ (ρ.latticeAmbient N k).hom := by
      rw [Over.w i]
      exact (Over.w ε.hom).symm
    have h' : LocallyOfFiniteType (testScheme C).hom := by
      rw [h]
      infer_instance
    exact RingHom.finiteType_algebraMap.1
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h')
  · have : IsReduced (openPart U).left := inferInstanceAs (IsReduced (U : Scheme))
    have : IsReduced (testScheme C).left := isReduced_of_isOpenImmersion ε.hom.left
    exact (affine_isReduced_iff (.of C)).1 this

/-- Products of smooth and reduced affine schemes are reduced. -/
theorem isReduced_prodAlgebra {k : Type u} [Field k] (R C : CommAlgCat.{u} k) [Algebra.Smooth k R]
    [_root_.IsReduced C] : _root_.IsReduced (prodAlgebra R C) := by
  have := SatakeTheory.isReduced_of_smooth C (C ⊗[k] R)
  exact isReduced_of_injective (Algebra.TensorProduct.comm k R C).toRingHom
    (Algebra.TensorProduct.comm k R C).injective

theorem finiteType_prodAlgebra {k : Type u} [Field k] (R C : CommAlgCat.{u} k)
    [Algebra.FiniteType k R] [Algebra.FiniteType k C] :
    Algebra.FiniteType k (prodAlgebra R C) :=
  show Algebra.FiniteType k (R ⊗[k] C) from .trans (S := R) ‹_› inferInstance

/-- Points of a product with an affine scheme. -/
theorem exists_hom_prodAlgebra {k : Type u} [Field k] {R C B : CommAlgCat.{u} k}
    {Y : Over (Spec (CommRingCat.of k))} (ε : testScheme C ≅ Y)
    (a : testScheme B ⟶ testScheme R ⨯ Y) : ∃ v : prodAlgebra R C ⟶ B,
      testHom v ≫ prod.lift (testHom (prodFst R C)) (testHom (prodSnd R C) ≫ ε.hom) = a := by
  let u : R ⟶ B := (algSpec.fullyFaithful.preimage (a ≫ prod.fst)).unop
  let u' : C ⟶ B := (algSpec.fullyFaithful.preimage (a ≫ prod.snd ≫ ε.inv)).unop
  have hu : testHom u = a ≫ prod.fst := algSpec.fullyFaithful.map_preimage _
  have hu' : testHom u' = a ≫ prod.snd ≫ ε.inv := algSpec.fullyFaithful.map_preimage _
  have h (x : R) (y : C) : Commute (u.hom x) (u'.hom y) := .all _ _
  let v : prodAlgebra R C ⟶ B := CommAlgCat.ofHom (Algebra.TensorProduct.lift u.hom u'.hom h)
  have hv : prodFst R C ≫ v = u :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeLeft _ _ h)
  have hv' : prodSnd R C ≫ v = u' :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeRight _ _ h)
  refine ⟨v, prod.hom_ext ?_ ?_⟩
  · rw [Category.assoc, prod.lift_fst, ← testHom_comp, hv, hu]
  · rw [Category.assoc, prod.lift_snd, ← Category.assoc, ← testHom_comp, hv', hu', Category.assoc,
      Category.assoc, ε.inv_hom_id, Category.comp_id]

end Algebras

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {ρ : MatrixRealisation k H} {N : ℕ}
  {L : StackLine (bunStack X (hopfGroup k H))} {A : Type u} [CommRing A] [Algebra k A]
  {F : Transforms.Crystals (squareRootGerbe L)} {ν : A →ₐ[k] End F}
  {Γ : Over (Spec (CommRingCat.of k))} (i : Γ ⟶ ρ.latticeAmbient N k)

section Values

variable {R : CommAlgCat.{u} k} {x : specOver R ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {E : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)} (σ : DiscFrame hV hs hx E) (ν)
  {P : Transforms.Crystals (schemePoints (testScheme R ⨯ Γ))} (π : A →ₐ[k] End P)

/-- **A crystal on a scheme over that of lattices has the values of a crystal on bundles** at the
modifications of a framed bundle. -/
def HasTypedValues : Prop :=
  ∀ ⦃Q : CommAlgCat.{u} k⦄, Algebra.FiniteType k Q → _root_.IsReduced Q →
    ∀ (M : Modification Q (oneTuple x) E) (h : IsLoopClass ρ N (modificationClass σ M))
      (y : testScheme Q ⟶ Γ), y ≫ i = classWindow h → ∀ p : PrimeSpectrum Q,
    ∃ (w : (squareRootGerbe L).obj) (m : bunPoint Q M.source ⟶ w.point),
      (BunPoint.Hom.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (BunPoint.Hom.map m).hom.toRingHom) ∧
      ActionIso (mapAction (Crystals.pull (schemeMap (S := pointSpec w)
          (testHom (BunPoint.Hom.map m) ≫ prod.lift (testHom (CommAlgCat.ofHom M.map)) y))) π)
        (mapAction (atPoint (BasedFunctor.id _) w) ν)

end Values

/-- **Crystals with the values of a crystal on bundles** are described by modifications. -/
theorem HasTypedValues.isModified [IsClosedImmersion i.left]
    [IsReduced Γ.left]
    {c : FramedPoint hV hs (BasedFunctor.id (bunStack X (hopfGroup k H)).toBasedCategory)}
    (hc : c.IsVersal (2 * N)) (hR : Algebra.Smooth k c.parameters) {U : Γ.left.Opens}
    (hU : HasLoop i U) {P : Transforms.Crystals (schemePoints (testScheme c.parameters ⨯ Γ))}
    {π : A →ₐ[k] End P} (hπ : HasTypedValues ν i c.frame π) :
    IsModified (typedRootForget c.frame i U L) (schemeMap prod.snd) (typedResult c.frame i U L)
      (𝟙_ _) ν (mapAction (Crystals.pull (typedInclusion c.parameters U)) π) := by
  refine ⟨(isFormallySmooth_typedSlice i U hc hU).squareRootGerbeMap L,
    (isDetermined_typedSlice i U c.frame).squareRootGerbeMap L, fun e _ p => ?_⟩
  obtain ⟨C, ε, g, hg, hε⟩ := hU
  obtain ⟨_, _⟩ := finiteType_isReduced_of_openPart i ε
  let Q := prodAlgebra c.parameters C
  have hQ : Algebra.FiniteType k Q := finiteType_prodAlgebra _ _
  have hQ' : _root_.IsReduced Q := isReduced_prodAlgebra _ _
  obtain ⟨M, hM, hc⟩ := exists_modificationClass_eq c.frame (A := Q) (prodFst c.parameters C).hom
    (mapLoop (prodSnd c.parameters C) g)
  let y : testScheme Q ⟶ openPart U := testHom (prodSnd c.parameters C) ≫ ε.hom
  have hc' : (torsorGrassmannian (hopfGroup k H)).map (prodSnd c.parameters C)
      (loopTorsorClass k H C g) = modificationClass c.frame M :=
    (map_loopTorsorClass (prodSnd c.parameters C) g).trans hc.symm
  have h : IsLoopClass ρ N (modificationClass c.frame M) := hc' ▸ hg.map _
  have hy : y ≫ openPartι U ≫ i = classWindow h := by
    refine Eq.trans ?_ ((map_classWindow hg _).trans ((classWindow_eq_iff _ h).2 hc'))
    show _ = testHom (prodSnd c.parameters C) ≫ _
    rw [hε, Category.assoc]
  -- The parameters and the lattices are those of the universal modification.
  obtain ⟨v, hv⟩ := exists_hom_prodAlgebra ε e.2
  have hM' : prodFst c.parameters C = CommAlgCat.ofHom M.map := CommAlgCat.hom_ext hM.symm
  rw [hM'] at hv
  obtain ⟨w₀, m₀, hm₀, hp₀, act⟩ := hπ hQ hQ' M h (y ≫ openPartι U)
    ((Category.assoc _ _ _).trans hy) (PrimeSpectrum.comap v.hom.toRingHom p)
  obtain ⟨D, f, j, hj, hf, q, rfl⟩ := exists_smooth_square v (BunPoint.Hom.map m₀) hm₀ hp₀
  obtain ⟨w, n, ε', hn⟩ := (squareRootGerbe L).exists_lift_iso w₀ j
  let m : bunPoint Q M.source ⟶ w.point := m₀ ≫ SquareRootPoint.Hom.point n
  have hm : v ≫ f ≫ ε'.hom = BunPoint.Hom.map m :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ε'.hom) hj)).trans
      ((Category.assoc _ _ _).trans (congrArg (BunPoint.Hom.map m₀ ≫ ·) hn.symm))
  refine ⟨typedRoot m hy, ⟨f ≫ ε'.hom, ?_⟩, hf.comp (.of_bijective
    (CommAlgCat.algEquivOfIso ε').bijective), ⟨PrimeSpectrum.comap ε'.inv.hom.toRingHom q, ?_⟩,
      actionIso_typedRoot m hy (ActionIso.of_hom n ?_ act)⟩
  · refine Eq.trans ?_ (typedRootForget_typedRoot m hy).symm
    show testHom (f ≫ ε'.hom) ≫ e.2 = _
    rw [← hv, ← Category.assoc, ← testHom_comp, hm]
    rfl
  · refine (PrimeSpectrum.comap_comp_apply _ _ q).symm.trans
      (congrArg (fun g => PrimeSpectrum.comap g q) ?_)
    exact congrArg (fun g => g.hom.toRingHom) ((Category.assoc f ε'.hom ε'.inv).trans
      ((congrArg (f ≫ ·) ε'.hom_inv_id).trans (Category.comp_id f)))
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (testHom_comp _ _).symm)

/-- The lattices moved by a family of loops, with the parameters of a bundle. -/
abbrev movedLattices (R : CommAlgCat.{u} k) {D : CommAlgCat.{u} k}
    {Γ Y : Over (Spec (CommRingCat.of k))} (h : testScheme D ⨯ Γ ⟶ Y) :
    testScheme (prodAlgebra R D) ⨯ Γ ⟶ testScheme R ⨯ Y :=
  prod.lift (prod.fst ≫ testHom (prodFst R D))
    (prod.lift (prod.fst ≫ testHom (prodSnd R D)) prod.snd ≫ h)

omit [IsAlgClosed k] in
/-- Inverse images of crystals under moved lattices. -/
theorem pull_movedLattices {R D Q : CommAlgCat.{u} k} {Γ Y S : Over (Spec (CommRingCat.of k))}
    (h : testScheme D ⨯ Γ ⟶ Y) (g : S ⟶ testScheme Q) {f : prodAlgebra R D ⟶ Q} {f' : R ⟶ Q}
    (hf : prodFst R D ≫ f = f') {y : testScheme Q ⟶ Γ} {z : testScheme Q ⟶ Y}
    (hz : prod.lift (testHom (prodSnd R D ≫ f)) y ≫ h = z) :
    Crystals.pull (schemeMap (movedLattices R h)) ⋙
        Crystals.pull (schemeMap (g ≫ prod.lift (testHom f) y)) =
      Crystals.pull (schemeMap (g ≫ prod.lift (testHom f') z)) := by
  have e : prod.lift (testHom f) y ≫ movedLattices R h = prod.lift (testHom f') z := by
    rw [prod.comp_lift, prod.lift_fst_assoc, ← Category.assoc, prod.comp_lift, prod.lift_fst_assoc,
      prod.lift_snd, ← testHom_comp, ← testHom_comp, hf, hz]
  rw [← Crystals.pull_comp, schemeMap_comp, Category.assoc, e]

/-- **The values along a family of loops** are values at the source of the modification by the
loops. -/
theorem HasSourceValues.hasTypedValues {M : ℕ}
    {c : FramedPoint hV hs (BasedFunctor.id (bunStack X (hopfGroup k H)).toBasedCategory)}
    {D : CommAlgCat.{u} k} {g : LoopGroup k H D} (hg : OneLabel.HasLevel ρ M g)
    {M₀ : Modification (prodAlgebra c.parameters D) (oneTuple c.position) c.point.torsor}
    (hM₀ : M₀.map = (prodFst c.parameters D).hom) {τ : discOver k _ ⟶ M₀.source.tot}
    (hτ : IsLoopFrame c.frame M₀ (mapLoop (prodSnd c.parameters D) g) τ)
    {h : testScheme D ⨯ Γ ⟶ ρ.latticeAmbient (M + N) k} (hh : ∀ ⦃A : CommAlgCat.{u} k⦄ (φ : D ⟶ A)
      (y : testScheme A ⟶ Γ) {g' : LoopGroup k H A} (hg' : OneLabel.HasLevel ρ N g')
      (hφ : OneLabel.HasLevel ρ (M + N) (mapLoop φ g * g')),
      classWindow (isLoopClass_loopTorsorClass.2 hg') = y ≫ i →
        prod.lift (testHom φ) y ≫ h = classWindow (isLoopClass_loopTorsorClass.2 hφ))
    {T : Transforms.Crystals (schemePoints (testScheme c.parameters ⨯ ρ.latticeAmbient (M + N) k))}
    {τ' : A →ₐ[k] End T}
    (hT : HasSourceValues c.frame ν τ') :
    HasTypedValues ν i (hx := le_preimage_paramTuple c.le_preimage M₀.map) ⟨τ, hτ.comp_proj⟩
      (mapAction (Crystals.pull (schemeMap (movedLattices c.parameters h))) τ') := by
  intro Q hQ hQ' M₁ h₁ y hy p
  obtain ⟨γ, hγ, hc⟩ := id h₁
  let φ : D ⟶ Q := prodSnd c.parameters D ≫ CommAlgCat.ofHom M₁.map
  obtain ⟨⟨f₂, S₂, off₂⟩, hS, hf₂, hc₂⟩ : ∃ M₂ : Modification Q (oneTuple c.position) _,
      M₂.source = M₁.source ∧ M₂.map = M₁.map.comp M₀.map ∧
        loopTorsorClass k H Q (mapLoop φ g * γ) = modificationClass c.frame M₂ :=
    ⟨M₀.comp M₁, rfl, rfl, (modificationClass_comp hτ M₁ hc.symm).symm⟩
  obtain rfl : S₂ = M₁.source := hS
  have hφ : OneLabel.HasLevel ρ (M + N) (mapLoop φ g * γ) := Nat.add_comm N M ▸ (hg.map _).mul hγ
  have h₂ : prod.lift (testHom φ) y ≫ h = classWindow ⟨_, hφ, hc₂⟩ :=
    (hh φ y hγ hφ (((classWindow_eq_iff _ h₁).2 hc).trans hy.symm)).trans
      ((classWindow_eq_iff _ _).2 hc₂)
  have h₃ : prodFst c.parameters D ≫ CommAlgCat.ofHom M₁.map = CommAlgCat.ofHom f₂ :=
    CommAlgCat.hom_ext ((congrArg M₁.map.comp hM₀).symm.trans hf₂.symm)
  obtain ⟨w, m, hm, hp, e⟩ := hT hQ hQ' _ ⟨_, hφ, hc₂⟩ p
  exact ⟨w, m, hm, hp, (actionIso_of_comp_iso τ' (eqToIso
    (pull_movedLattices (S := pointSpec w) h (testHom (BunPoint.Hom.map m)) h₃ h₂))).trans e⟩

end SatakeTheory.HeckeSlices

end
