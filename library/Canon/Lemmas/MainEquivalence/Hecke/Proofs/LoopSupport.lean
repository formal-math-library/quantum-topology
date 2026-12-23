import Canon.Lemmas.MainEquivalence.DirectImages.LocallyClosedPoints
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.CrystalParts
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.SupportPoints
import Canon.Lemmas.MainEquivalence.Hecke.InverseSchubert
import Canon.Lemmas.MainEquivalence.Hecke.LatticeLoops
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChangedValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopValues
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.StratumProducts

/-!
# The support of a value of a Hecke functor on a chart

A crystal on pairs of a lattice and a point that is given along loops by two factors is zero at the
loops at which one of them is zero.  So a crystal given by the crystal of an orbit vanishes off the
closure of the orbit of the inverse loops.

## Main results

* `SatakeTheory.MainEquivalence.vanishesOff_of_loops`: supports are seen at loops over fields.
* `SatakeTheory.MainEquivalence.HasLoopValues.isZero`: crystals given along loops.
* `SatakeTheory.MainEquivalence.vanishesOff_of_hasLoopValues`: those given by the crystal of an orbit.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement ClassicalLanglands
  LanglandsTheory LanglandsSpectral MonoidalCategory CartesianMonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

section Crystals

variable {k : Type u} [Field k] [CharZero k]

/-- Crystals on a closed subset are zero at the points over fields outside the subset. -/
theorem isZero_schemeInverse_of_isField {T : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType T.hom] {S : Set T.left} (hS : IsClosed S) {K : CommAlgCat.{u} k}
    (hK : IsField K) {s : testScheme K ⟶ T} (h : Disjoint (Set.range s.left) S)
    {M : SchemeCrystals T} (hM : vanishesOff T S M) : IsZero ((schemeInverse s).obj M) := by
  obtain ⟨B, a, t, rfl, -, hB, ha⟩ := exists_locallyClosedPoint (v := s) isClosed_univ
    hS.isOpen_compl hK fun p hp => ⟨trivial, fun h' => h.le_bot ⟨hp, h'⟩⟩
  have : LocallyOfFiniteType (testScheme B).hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 inferInstance)
  have h₀ := isZero_schemeInverse a (Set.disjoint_left.2 fun _ h => (ha h).2) hM
  rw [schemeInverse_comp]
  exact (schemeInverse (testHom t)).map_isZero h₀

/-- **A product of crystals** is zero along a map if a factor is. -/
theorem isZero_schemeInverse_of_product {S S' : Over (Spec (CommRingCat.of k))} (f : S' ⟶ S)
    {M M' : SchemeCrystals S} {N : sheafColours ((Prestack.schemeDeRham k).obj S)}
    (i : (toSheafColours _).obj M ≅ N ⊗ (toSheafColours _).obj M')
    (h : IsZero ((colourPullback ((Prestack.schemeDeRham k).map f)).obj N) ∨
      IsZero ((schemeInverse f).obj M')) : IsZero ((schemeInverse f).obj M) := by
  obtain ⟨j⟩ := nonempty_schemeInverse_toSheafColours_iso f
  have (Y : Prestack k) : (toSheafColours Y).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor Y)
  refine IsZero.of_full_of_faithful_of_isZero (toSheafColours _) _
    (IsZero.of_iso ?_ (j.app M ≪≫ (colourPullback _).mapIso i ≪≫
      (Functor.Monoidal.μIso (colourPullback _) _ _).symm))
  rcases h with h | h
  · exact (Tori.isZero_tensor_sheafColours _ h).of_iso (β_ _ _)
  · exact Tori.isZero_tensor_sheafColours _
      ((Tori.isZero_obj_of_isEquivalence (toSheafColours _) h).of_iso (j.app M').symm)

end Crystals

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : HopfAlgebra.BorelTorus k H Λ} {ρ : MatrixRealisation k H} {N : ℕ} {l : Λ →+ ℤ}

include hG T in
/-- **Crystals on pairs of a lattice and a point are seen at loops**: such a crystal on lattices of
loops lives on a subset if it is zero at the loops over fields outside the subset. -/
theorem vanishesOff_of_loops {R : CommAlgCat.{u} k} [Algebra.FiniteType k R]
    {E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme R)}
    (hE : vanishesOff _ (loopClosed (testScheme R) ρ N) E)
    {S : Set (ρ.latticeAmbient N k ⊗ testScheme R).left}
    (h : ∀ {B : CommAlgCat.{u} k} [_root_.IsReduced B] [Algebra.FiniteType k B]
      {g : LoopGroup k H B} (hg : OneLabel.HasLevel ρ N g) (_ : OneLabel.HasLevel ρ N g⁻¹)
      {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] (t : B ⟶ .of k K) (z : R ⟶ .of k K),
      Disjoint (Set.range (lift (testHom t ≫ loopPointOver hg) (testHom z)).left) S →
        IsZero ((schemeInverse (lift (testHom t ≫ loopPointOver hg) (testHom z))).obj E)) :
    vanishesOff _ S E := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  have := ρ.smooth_latticeAmbient N k
  have hK {K : Type u} [Field K] [Algebra k K] : IsField (CommAlgCat.of k K) := Field.toIsField K
  have hZ : LocallyOfFiniteType (testScheme R).hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 inferInstance)
  have hTZ : LocallyOfFiniteType (ρ.latticeAmbient N k ⊗ testScheme R).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst (ρ.latticeAmbient N k).hom
      (testScheme R).hom ≫ (ρ.latticeAmbient N k).hom))
  refine vanishesOff_of_forall_exists fun K _ _ _ z hz =>
    ⟨.of k K, z, 𝟙 _, (congrArg (· ≫ z) ((algSpec (CommRingCat.of k)).map_id _)).trans
      (Category.id_comp z), ?_⟩
  have hp (p q : (testScheme (CommAlgCat.of k K)).left) : p = q :=
    Subsingleton.elim (α := PrimeSpectrum K) p q
  let p : (testScheme (CommAlgCat.of k K)).left := (default : PrimeSpectrum K)
  by_cases h' : (z ≫ fst _ _).left p ∈ closure (ρ.levelPoints N Set.univ)
  · obtain ⟨B, a, t, ht, hB, hBf, ha⟩ := exists_locallyClosedPoint (v := z ≫ fst _ _)
      (isClosed_closure (s := ρ.levelPoints N Set.univ)) isOpen_univ hK (by
        rintro _ ⟨q, rfl⟩
        exact ⟨hp q p ▸ h', trivial⟩)
    obtain ⟨f, hf, g, hg, e⟩ := hasLoops_closure_levelPoints hG T a
      (ha.trans Set.inter_subset_left) (PrimeSpectrum.comap t.hom.toRingHom ⊥)
    obtain ⟨t, rfl⟩ := exists_toAway_comp_eq t (f := f) (isUnit_iff_ne_zero (G₀ := K).2 hf)
    obtain ⟨z', hz'⟩ := (algSpec (CommRingCat.of k)).map_surjective (z ≫ snd _ _)
    have e' : z = lift (testHom t ≫ loopPointOver hg) (testHom z'.unop) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, e, ← ht]
        exact (testHom_comp_toAway rfl a).symm
      · rw [lift_snd]
        exact hz'.symm
    rw [e'] at hz ⊢
    exact h hg ⟨hg.2, (inv_inv g).symm ▸ hg.1⟩ t z'.unop hz
  · refine isZero_schemeInverse_of_isField (isClosed_closure.preimage (fst (ρ.latticeAmbient N k)
      (testScheme R)).left.continuous) hK (Set.disjoint_left.2 ?_) hE
    rintro _ ⟨q, rfl⟩ hq
    exact h' (hp q p ▸ hq)

variable (hl : T.IsDominant l)

include hG hl in
/-- A point at which the inverse loop lies in the closure of the orbit of `-l` is one at which the
loop lies in the closure of the orbit of `l`. -/
theorem mem_schubertVariety_of_neg {B : CommAlgCat.{u} k} {g : LoopGroup k H B}
    (hg : OneLabel.HasLevel ρ N g) (hg' : OneLabel.HasLevel ρ N g⁻¹) {p : (testScheme B).left}
    (h : (loopPointOver hg').left p ∈ ρ.schubertVariety T N (-l)) :
    (loopPointOver hg).left p ∈ ρ.schubertVariety T N l := by
  let q : PrimeSpectrum B := p
  let φ : B ⟶ CommAlgCat.of k q.asIdeal.ResidueField :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k B q.asIdeal.ResidueField)
  have h₀ (r : PrimeSpectrum q.asIdeal.ResidueField) :
      PrimeSpectrum.comap φ.hom.toRingHom r = q := by
    refine PrimeSpectrum.ext ?_
    rw [PrimeSpectrum.comap_asIdeal, (Ideal.eq_bot_or_top r.asIdeal).resolve_right r.isPrime.ne_top]
    exact Ideal.ker_algebraMap_residueField _
  have h₁ : OneLabel.HasLevel ρ N ((DiscChange.ofUnit φ 1).loops H g)⁻¹ :=
    (map_inv ((DiscChange.ofUnit φ 1).loops H) g) ▸ hg'.push φ
  have h₂ : loopPointOver h₁ = testHom φ ≫ loopPointOver hg' := by
    refine Eq.trans ?_ (map_loopPointOver hg' φ).symm
    congr 1
  have h₃ := range_subset_schubertVariety_of_neg hG hl (hg.push φ) h₁ (by
    rintro _ ⟨r, rfl⟩
    rw [h₂]
    exact (congrArg (fun p => (loopPointOver hg').left p ∈ ρ.schubertVariety T N (-l))
      (h₀ r)).mpr h)
  have h₄ := h₃ ⟨(default : PrimeSpectrum q.asIdeal.ResidueField), rfl⟩
  rw [← map_loopPointOver hg φ] at h₄
  exact (congrArg (fun p => (loopPointOver hg).left p ∈ ρ.schubertVariety T N l) (h₀ _)).mp h₄

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [Algebra.FinitePresentation k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {P : SquareRootPoint L} {x : testScheme P.point.algebra ⟶ X} {σ : PointSection P.point x}
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {J : SchemeCrystals (ρ.latticeAmbient N k)} {A : Type u} [CommRing A]
  [Algebra k A] {E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme P.point.algebra)}
  {γ : A →ₐ[k] End E} {F : StableHomotopy (isStableCategory_halfTwisted L)}
  {α : A →ₐ[k] End ((ofHalfTwisted L).obj F)}

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- A crystal given along loops is zero where one of its factors is. -/
theorem HasLoopValues.isZero (hval : HasLoopValues σ hV hs hx J γ α) {B : CommAlgCat.{u} k}
    [_root_.IsReduced B] {g : LoopGroup k H B} (hg : OneLabel.HasLevel ρ N g)
    (hg' : OneLabel.HasLevel ρ N g⁻¹) {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    (t : B ⟶ .of k K) (z : P.point.algebra ⟶ .of k K)
    (h : IsZero ((schemeInverse (testHom t ≫ loopPointOver hg')).obj J) ∨
      ∀ (w : SquareRootPoint L) (ρ' : B ⟶ w.point.algebra) (σ' : P.point.algebra ⟶ w.point.algebra)
        (e : w.point.algebra ⟶ .of k K), ρ' ≫ e = t → σ' ≫ e = z →
        (Algebra.TensorProduct.productMap ρ'.hom σ'.hom).toRingHom.Smooth →
        IsChangedBy hV hs hx σ σ' ((loopGroupPresheaf k H).map ρ' g) →
          IsZero ((schemeInverse (testHom e)).obj ((Joint.chartRestriction
            (X := squareRootGerbe L) w).obj ((ofHalfTwisted L).obj F)))) :
    IsZero ((schemeInverse (lift (testHom t ≫ loopPointOver hg) (testHom z))).obj E) := by
  obtain ⟨w, ρ', σ', e, rfl, rfl, hsm, hc, i, -⟩ := hval g hg hg' t z
  have e₁ (S : Over (Spec (CommRingCat.of k))) {A : CommAlgCat.{u} k} (φ : A ⟶ w.point.algebra)
      (a : testScheme A ⟶ S) : testHom (φ ≫ e) ≫ a = testHom e ≫ testHom φ ≫ a :=
    (congrArg (· ≫ a) ((algSpec (CommRingCat.of k)).map_comp e.op φ.op)).trans
      (Category.assoc _ _ _)
  have e₂ : lift (testHom (ρ' ≫ e) ≫ loopPointOver hg) (testHom (σ' ≫ e)) =
      testHom e ≫ lift (testHom ρ' ≫ loopPointOver hg) (testHom σ') := by
    rw [comp_lift, e₁]
    exact congrArg _ ((algSpec (CommRingCat.of k)).map_comp e.op σ'.op)
  rw [e₂, schemeInverse_comp]
  refine isZero_schemeInverse_of_product (testHom e) i (h.imp (fun h => ?_) fun h =>
    h w ρ' σ' e rfl rfl hsm hc)
  obtain ⟨j⟩ := nonempty_schemeInverse_toSheafColours_iso (testHom ρ')
  obtain ⟨j'⟩ := nonempty_schemeInverse_toSheafColours_iso (testHom e)
  have (Y : Prestack k) : (toSheafColours Y).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor Y)
  rw [e₁, schemeInverse_comp, schemeInverse_comp] at h
  exact (Tori.isZero_obj_of_isEquivalence (toSheafColours _) h).of_iso
    ((j'.app _).trans ((colourPullback _).mapIso (j.app _))).symm

include hG hl in
/-- **A crystal given along loops by the crystal of an orbit** vanishes off the closure of the orbit
of the inverse loops. -/
theorem vanishesOff_of_hasLoopValues [Algebra.FiniteType k P.point.algebra]
    (hJ : IsOrbitCrystal T (-l) J)
    (hE : vanishesOff _ (loopClosed (testScheme P.point.algebra) ρ N) E)
    (hval : HasLoopValues σ hV hs hx J γ α) :
    vanishesOff _ ((fst (ρ.latticeAmbient N k) (testScheme P.point.algebra)).left ⁻¹'
      ρ.schubertVariety T N l) E := by
  have := ρ.smooth_latticeAmbient N k
  refine vanishesOff_of_loops hG (T := T) hE fun {B} _ _ g hg hg' K _ _ _ t z h =>
    hval.isZero hg hg' t z (.inl (isZero_schemeInverse_of_isField isClosed_closure
      (Field.toIsField K) (Set.disjoint_left.2 ?_) hJ.vanishesOff))
  rintro _ ⟨p, rfl⟩ hp
  exact h.le_bot ⟨⟨p, rfl⟩, (congrArg (fun f : testScheme (.of k K) ⟶ _ => f.left p ∈
    ρ.schubertVariety T N l) (lift_fst _ _)).mpr (mem_schubertVariety_of_neg hG hl hg hg' hp)⟩

end SatakeTheory.MainEquivalence

end
