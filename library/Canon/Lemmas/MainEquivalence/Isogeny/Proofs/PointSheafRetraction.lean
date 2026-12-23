import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.ReductionImages
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.PointSheaf
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ClosedSystems
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FramedTorsors
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OrbitSplitting
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PointImages
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RegularSummands
import Canon.Lemmas.MainEquivalence.Isogeny.TransportedTorsors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.FramedModel

/-!
# The inverse image of the sheaf of a local system along an isogeny

Let `G₁ ⟶ G₂` be an isogeny with kernel `F`, and `q` the map from the local systems of the dual of
`G₂` to those of the dual of `G₁`.  The inverse image along `q` of the sheaf of a local system that
comes from the dual of `G₂` is the direct image of the structure sheaf of the orbit of its lifts,
that is, of the local systems of a finite group.  So it is a direct summand of the sum of the
sheaves of the lifts, one for each torsor of `F`.  The complement goes through products with
representations of the dual of `G₂` none of whose weights come from the dual of `G₁`.

## Main results

* `SatakeTheory.MainEquivalence.exists_retraction_pointSheaves`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral Limits
  DerivedGeometry.Prestack SSet.ArrowRetraction HopfAlgebra _root_.MainEquivalence
  MonoidalCategory SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [Algebra.FiniteType k Hd₁] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} (hd₁ : IsReductive k Hd₁) (hd₂ : IsReductive k Hd₂)
  {f : Λ₂ →+ Λ₁} {φd : Hd₁ →ₐc[k] Hd₂}
  (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
  {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂} {r : D₂.BG ⟶ D₁.BG}
  (hr : IsInducedClassifyingMap φd D₂.η D₁.η r)
  {g₁ : Over.mk (nerveMap (localSystemAlgebras X Hd₁) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D₁.LS.obj} (hg₁ : IsLocalSystemDictionary D₁.η g₁)
  {g₂ : Over.mk (nerveMap (localSystemAlgebras X Hd₂) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D₂.LS.obj} (hg₂ : IsLocalSystemDictionary D₂.η g₂) {a : Reduction φd X}
  (ha : IsClosedPoint a.small) {N : D₁.Sheaves}
  (hN : IsPointSheaf D₁.LS (localSystemPoint g₁ a.bundle).pt N)
  {n : ℕ} {ξ : Fin n → SchemeTorsor (hopfGroup k (AddMonoidAlgebra k (Λ₁ ⧸ f.range))) X}
  (hξ : ∀ E : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k (Λ₁ ⧸ f.range))) X,
    ∃! i, Nonempty (E.Hom (ξ i)))

include hd₁ hd₂ hd hr hg₁ hg₂ ha hN hξ in
/-- **The inverse image of the sheaf of a local system along an isogeny** is a direct summand of the
sum of the sheaves of the local systems with one image.  The complement goes through products with
representations of the dual of `G₂` none of whose weights come from the dual of `G₁`. -/
theorem exists_retraction_pointSheaves (x : point k ⟶ schemeDeRham X) :
    ∃ (b : Fin n → Reduction φd X) (M : Fin n → D₂.Sheaves)
      (g : (hoPull (localSystemsMap X r)).obj N ⟶ ⨁ M)
      (ρ : ⨁ M ⟶ (hoPull (localSystemsMap X r)).obj N) (m : ℕ) (V : Fin m → FDComod.{u, u} k Hd₂)
      (v : Fin m → SheafClasses D₂.BG)
      (α : ∀ l, ⨁ M ⟶ (productWith (pullbackClass (evaluationAt x D₂.BG) (v l))).obj
        ((hoPull (localSystemsMap X r)).obj N)) (β : ∀ _, _ ⟶ ⨁ M),
      (∀ i, IsClosedPoint (b i).small ∧ Nonempty (a.bundle ⟶ (b i).bundle) ∧
        IsPointSheaf D₂.LS (localSystemPoint g₂ (b i).small).pt (M i)) ∧ a ∈ Set.range b ∧
      (∀ l, Simple (V l) ∧ IsRepresentationClass D₂.η (degreeZero (V l)) (v l) ∧
        ∀ μ : Module.Dual ℤ Λ₁, FDComod.weightSpace Pd₂.torus (V l)
          (f.toIntLinearMap.dualMap μ) = ⊥) ∧
      g ≫ ρ = 𝟙 _ ∧ ρ ≫ g + ∑ l, α l ≫ β l = 𝟙 _ := by
  have := animatedAlgebras.quasicategory k
  have := hd.finite_quotient
  have := hd₁.1
  have := hd₂.1
  let ft := f.toIntLinearMap.dualMap.toAddMonoidHom
  let q := localSystemsMap X r
  obtain ⟨ξ', hξ'⟩ := exists_torsors_of_dualMap hd.injective hξ
  -- the kernel
  obtain ⟨BK, ηK, hηK⟩ : ∃ (Z : Prestack k)
      (θ : classifyingPoints k (AddMonoidAlgebra k (Module.Dual ℤ Λ₂ ⧸ ft.range)) ⟶ Z.obj),
        IsClassifyingStack k _ θ :=
    have ⟨W, θ, h⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k _)
    ⟨⟨W, h.1⟩, θ, h⟩
  obtain ⟨ι, hι⟩ := exists_inducedMap hηK D₂.isClassifyingStack (IsIsogeny.kernelHom Pd₂ ft)
  obtain ⟨u, R, w, i, p, m, V, E, α, β, hw, hV, hip, hαβ⟩ :=
    exists_regular_summands hd₂ hd D₂.isClassifyingStack hηK hι
  obtain ⟨s, t, hs, ht⟩ := exists_framedTorsors hηK hξ' x hw
  -- the point of `a` and its orbit
  obtain ⟨z, hz⟩ : ∃ z : (point k).points _⦋0⦌, IsStronglyInitial z :=
    ⟨_, isStronglyInitial_discreteVertex (R := CommAlgCat.of k k) Function.bijective_id⟩
  obtain ⟨y, ⟨e⟩⟩ := exists_section_localSystemPoint (f := g₂) ha hz
  have hk {A : CommAlgCat.{u} k} (hA : Function.Bijective (algebraMap k A)) : IsField A :=
    (RingEquiv.ofBijective _ hA).symm.toMulEquiv.isField (Field.toIsField k)
  obtain ⟨e₁⟩ := nonempty_iso_small hd₁ D₁.isClassifyingStack hr hg₁ hg₂ a (hk ha)
  let Q := (hoFunctor.map (Hom.points q)).toFunctor
  obtain ⟨w₁, hw₁⟩ := exists_couniversal_of_isPointSheaf (y := y ≫ q) hN hz
    (e₁.symm ≪≫ Q.mapIso e)
  obtain ⟨o, ho₁, ho₂, ho₃, v, hv⟩ := exists_orbitMap X (hd.injective_hom hd₂ hd₁)
    (hd.isTorsor hd₂ hd₁) (fun R z g => Units.ext (hd.mul_comm_kernelHom hd₂ z.val.ofConv g.val))
    D₁.isClassifyingStack D₂.isClassifyingStack hηK hr hι x
    (isPerfectArtinStack_localSystems hd₁ D₁.isClassifyingStack).1.2.1 y hw₁
  -- the local systems with one image
  have key {Y Z : Prestack k} {f g : Y ⟶ Z}
      (h : AreNaturallyEquivalentOver Z.proj f.hom.left g.hom.left) (x) :
      Nonempty (hoObj ((Hom.points f).app _ x) ≅ hoObj ((Hom.points g).app _ x)) :=
    have := quasicategory_of_leftFibrations Z.property
    nonempty_hoObj_iso_of_areNaturallyEquivalent h.areNaturallyEquivalent x
  have := D₁.LS.property.innerFibration
  obtain ⟨t₀, ht₀⟩ := ho₃ y (CatTransfer.areNaturallyEquivalentOver_rfl _)
  obtain ⟨j₀, hj₀⟩ := hs t₀
  have hb (j) : ∃ b : Reduction φd X, IsClosedPoint b.small ∧ Nonempty (hoObj (localSystemPoint g₂
      b.small).pt ≅ hoObj ((Hom.points (s j ≫ o)).app _ z)) ∧ (j = j₀ → b = a) := by
    obtain rfl | hj := eq_or_ne j j₀
    · obtain ⟨i₁⟩ := key ht₀ z
      obtain ⟨i₂⟩ := key hj₀ z
      exact ⟨a, ha, ⟨e ≪≫ i₁.symm ≪≫ (hoFunctor.map (Hom.points o)).toFunctor.mapIso i₂⟩,
        fun _ => rfl⟩
    · obtain ⟨A, hA, hi⟩ := exists_localSystemPoint_iso hg₂ (s j ≫ o) hz
      obtain ⟨P, c, w, hw⟩ := exists_inducedBundle φd A.toBunPoint.torsor A.connection
      exact ⟨⟨⟨⟨A.toBunPoint.algebra, P⟩, c⟩, A.toBunPoint.torsor, A.connection, w, hw⟩, hA, hi,
        fun h => absurd h hj⟩
  choose b hb hb' hba using hb
  have hθ (j) : ∃ (M : D₂.Sheaves)
      (θ : (hoPull (s j)).obj ((hoPull o).obj M) ⟶ unitObject (point k)),
      IsPointSheaf D₂.LS (localSystemPoint g₂ (b j).small).pt M ∧
        ∀ V, Function.Bijective fun f : V ⟶ M => (hoPull (s j)).map ((hoPull o).map f) ≫ θ := by
    obtain ⟨M, hM⟩ := exists_isPointSheaf (f := g₂) hd₂ D₂ (b j).small
    have h := exists_couniversal_of_isPointSheaf hM hz (hb' j).some
    rw [show hoPull (s j ≫ o) = hoPull o ⋙ hoPull (s j) from (congrArg (StableHomotopy.map _ _)
      (Prestack.underlyingPullback_comp _ _)).trans (StableHomotopy.map_comp _ _)] at h
    obtain ⟨θ, hθ⟩ := h
    exact ⟨M, θ, hM, hθ⟩
  choose M θ hM hθ using hθ
  obtain ⟨τ, hτ⟩ := exists_couniversal_biproduct (F := hoPull o) (s := fun j => hoPull (s j)) hθ ht
  obtain ⟨g, ρ, α, β, h₁, h₂⟩ := exists_splitting_pointImages ho₂ hip hαβ
    (fun l => mem_dualisableClasses_of_isRepresentationClass D₂.isClassifyingStack (hV l).2.1) hv hτ
  refine ⟨b, M, g, ρ, m, V, fun l => sheafClass (E l), α, β, fun j => ⟨hb j, ?_, hM j⟩,
    ⟨j₀, hba j₀ rfl⟩, hV, h₁, h₂⟩
  obtain ⟨e₂⟩ := nonempty_iso_small hd₁ D₁.isClassifyingStack hr hg₁ hg₂ (b j) (hk (hb j))
  obtain ⟨e₃⟩ := key ho₁ ((Hom.points (s j)).app _ z)
  have hz' : (Hom.points (s j ≫ toPoint _)).app _ z = z := by
    rw [toPoint_ext (s j ≫ toPoint _) (𝟙 _)]
    rfl
  exact nonempty_hom_of_iso_localSystemPoint hg₁ (e₁.symm ≪≫ Q.mapIso e ≪≫
    eqToIso (congrArg (fun z => hoObj ((Hom.points (y ≫ q)).app _ z)) hz').symm ≪≫ e₃.symm ≪≫
      Q.mapIso (hb' j).some.symm ≪≫ e₂)

end SatakeTheory.MainEquivalence

end
