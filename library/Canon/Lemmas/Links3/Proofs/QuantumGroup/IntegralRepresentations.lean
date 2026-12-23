import Canon.Bridge.Proofs.QuantumGroup.RepQ.Braided
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.StandardExistence
import Canon.QuantumGroup.LusztigRepRibbon

/-!
# Integral representations of a reductive root datum

Over `ℤ[T, T⁻¹]` and at `q = T ^ d` the integral representations of the root datum of a connected
reductive group `G` are the objects of the official category `Rep_q(G)` that are free of finite
rank.  Their category `Canon.RepQFd` is equivalent to the official ribbon category
`QuantumGroup.RibbonDatum.laurentRibbon`, and its standard braiding is the official one.

## Main results

* `Published3.Links.IntegralRepresentations.integralRepresentations_iff`
* `Published3.Links.IntegralRepresentations.exists_isEquivalence_repQFd`
* `Published3.Links.IntegralRepresentations.isStandardBraiding_iff`
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped LaurentPolynomial

noncomputable section

namespace Published3.Links.IntegralRepresentations

open QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {J X : Type} [AddCommGroup X] (eI : J ≃ I)
  (eX : X ≃+ Λ)

/-- Two braidings that agree on the objects of the image of an essentially surjective functor are
equal. -/
theorem braidedCategory_eq_of_essSurj {C E : Type*} [Category* C] [Category* E] [MonoidalCategory E]
    (F : C ⥤ E) [F.EssSurj] (B B' : BraidedCategory E)
    (h : ∀ V W, (B.braiding (F.obj V) (F.obj W)).hom = (B'.braiding (F.obj V) (F.obj W)).hom) :
    B = B' := by
  have hhom : ∀ V W, (B.braiding V W).hom = (B'.braiding V W).hom := fun V W => by
    let e := F.objObjPreimageIso V
    let f := F.objObjPreimageIso W
    rw [← cancel_epi (e.hom ⊗ₘ f.hom)]
    exact (@BraidedCategory.braiding_naturality _ _ _ B _ _ _ _ e.hom f.hom).trans
      ((congrArg (· ≫ _) (h _ _)).trans
        (@BraidedCategory.braiding_naturality _ _ _ B' _ _ _ _ e.hom f.hom).symm)
  cases B
  cases B'
  congr 1
  funext V W
  exact Iso.ext (hhom V W)

/-- **Integral representations.** A weight representation over `ℤ[T, T⁻¹]` at `q = T ^ d` is
integral exactly when its module is an object of `Rep_q(G)` with the same weight spaces, on which
the first divided powers act as `E i` and `F i`. -/
theorem integralRepresentations_iff {d : ℕ} (hd : 0 < d)
    (W : Canon.WeightRepresentation (G.otherRootDatum eI eX) (Canon.rootVariable ^ d)) :
    Canon.WeightRepresentation.integralRepresentations (G.otherRootDatum eI eX) d W ↔
      ∃ (V : LusztigRep G ℤ[T;T⁻¹] (Canon.rootVariable ^ d)) (φ : V.V ≃ₗ[ℤ[T;T⁻¹]] W.space),
        (∀ x v, φ v ∈ W.weightSpace x ↔ v ∈ V.weight (eX x)) ∧
        (∀ i v, φ (V.ρ (RestrictedUq.E G.latticeDatum _ _ (eI i) 1) v) = W.E i (φ v)) ∧
        ∀ i v, φ (V.ρ (RestrictedUq.F G.latticeDatum _ _ (eI i) 1) v) = W.F i (φ v) := by
  constructor
  · intro hW
    have hq : Units.map (RingHom.id ℤ[T;T⁻¹] : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (Canon.rootVariable ^ d) =
        Canon.rootVariable ^ d := Units.ext rfl
    obtain ⟨V, ⟨e⟩⟩ :=
      (FreeLusztigRep.toRepQFd.essSurj (G := G) hq hd eI eX).mem_essImage ⟨W, hW⟩
    let f : V.toWeightRepresentation hq eI eX ≅ W := (ObjectProperty.ι _).mapIso e
    have hinv : ∀ v, f.inv.toLinearMap (f.hom.toLinearMap v) = v := fun v =>
      LinearMap.congr_fun (congrArg Canon.WeightRepresentation.Hom.toLinearMap f.hom_inv_id) v
    have hhom : ∀ w, f.hom.toLinearMap (f.inv.toLinearMap w) = w := fun w =>
      LinearMap.congr_fun (congrArg Canon.WeightRepresentation.Hom.toLinearMap f.inv_hom_id) w
    let g : Twisted (RingHom.id ℤ[T;T⁻¹]) V.obj.V ≃ₗ[ℤ[T;T⁻¹]] W.space :=
      { f.hom.toLinearMap with
        invFun := f.inv.toLinearMap
        left_inv := hinv
        right_inv := hhom }
    let φ : V.obj.V ≃ₗ[ℤ[T;T⁻¹]] W.space := (toTwisted (RingHom.id ℤ[T;T⁻¹]) V.obj.V).trans g
    refine ⟨V.obj, φ, fun x v => ⟨fun h => ?_, fun h => ?_⟩, fun i v => ?_, fun i v => ?_⟩
    · obtain ⟨u, hu, hv⟩ := f.inv.map_mem x _ h
      exact (toTwisted (RingHom.id _) V.obj.V).injective (hv.trans (hinv _)) ▸ hu
    · exact f.hom.map_mem x _ ⟨v, h, rfl⟩
    · exact f.hom.comm_E i _
    · exact f.hom.comm_F i _
  · rintro ⟨V, φ, -, hE, hF⟩ i
    have hpow : ∀ {a : ℕ → RestrictedUq G.latticeDatum ℤ[T;T⁻¹] (Canon.rootVariable ^ d)}
        {A : Module.End ℤ[T;T⁻¹] W.space}, (∀ v, φ (V.ρ (a 1) v) = A (φ v)) →
        (∀ n, a 1 ^ n = qFactorial ((Canon.rootVariable ^ d) ^ G.cartan.d (eI i)) n • a n) →
        Canon.WeightRepresentation.HasDividedPowers
          ((Canon.rootVariable ^ d) ^ G.cartan.d (eI i)) A := fun {a A} hA ha n => by
      obtain rfl : φ.conjRingEquiv (V.ρ (a 1)) = A := LinearMap.ext fun w => by
        obtain ⟨v, rfl⟩ := φ.surjective w
        simpa using hA v
      refine ⟨φ.conjRingEquiv (V.ρ (a n)), ?_⟩
      rw [← map_pow, ← map_pow, ha, map_smul, otherQFactorial_eq]
      exact LinearMap.ext fun w => map_smul φ _ _
    exact ⟨hpow (hE i) (RestrictedUq.E_one_pow _ _ _ _),
      hpow (hF i) (RestrictedUq.F_one_pow _ _ _ _)⟩

section Ribbon

variable {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum G ℤ[T;T⁻¹] q)
  (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)

/-- The automorphism of the scalars that makes the denominator positive is its own inverse. -/
instance : RingHomInvPair D.scalarFlip.toRingHom D.scalarFlip.toRingHom :=
  ⟨RingHom.ext D.scalarFlip_scalarFlip, RingHom.ext D.scalarFlip_scalarFlip⟩

include hD in
/-- This automorphism takes `q` to the parameter of the integral representations. -/
theorem map_scalarFlip : Units.map (D.scalarFlip.toRingHom : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) q =
    Canon.rootVariable ^ D.otherDenom :=
  D.map_scalarFlip_q hD

/-- The functor from the official ribbon category: a module goes to the representation on it by its
weight spaces and the first divided powers. -/
def comparison :
    (D.laurentRibbon hD).Obj ⥤ Canon.RepQFd (G.otherRootDatum eI eX) D.otherDenom :=
  FreeLusztigRep.toRepQFd (map_scalarFlip D hD) eI eX

/-- The comparison respects tensor products. -/
instance : (comparison eI eX D hD).Monoidal :=
  FreeLusztigRep.toRepQFd.monoidal (map_scalarFlip D hD) eI eX

/-- The comparison is an equivalence of categories. -/
instance : (comparison eI eX D hD).IsEquivalence :=
  FreeLusztigRep.toRepQFd.isEquivalence (map_scalarFlip D hD) (Int.natAbs_pos.2 D.denom_ne_zero)
    eI eX

/-- **The category of integral representations.** The category of the integral representations of
the root datum of `G` is equivalent to the official ribbon category `Rep_q^fd(G)` over `ℤ[T, T⁻¹]`,
as a monoidal category and linearly up to the automorphism of the scalars. -/
theorem exists_isEquivalence_repQFd :
    ∃ F : (D.laurentRibbon hD).Obj ⥤ Canon.RepQFd (G.otherRootDatum eI eX) D.otherDenom,
      F.IsEquivalence ∧ Nonempty F.Monoidal ∧ ∀ (V W : (D.laurentRibbon hD).Obj) (c : ℤ[T;T⁻¹])
        (f : V ⟶ W), F.map (c • f) = D.scalarFlip c • F.map f :=
  ⟨comparison eI eX D hD, inferInstance, ⟨inferInstance⟩, fun _ _ c f =>
    FreeLusztigRep.toRepQFd_map_smul (map_scalarFlip D hD) eI eX c f⟩

/-- **The standard braiding.** A braiding of the integral representations is standard exactly when
the comparison takes the official braiding to it. -/
theorem isStandardBraiding_iff
    [B : BraidedCategory (Canon.RepQFd (G.otherRootDatum eI eX) D.otherDenom)] :
    Canon.RepQFd.IsStandardBraiding (R := G.otherRootDatum eI eX) (d := D.otherDenom)
        (D.otherForm eX) ↔
      ∀ V W : (D.laurentRibbon hD).Obj,
        μ (comparison eI eX D hD) V W ≫ (comparison eI eX D hD).map (β_ V W).hom =
          (β_ ((comparison eI eX D hD).obj V) ((comparison eI eX D hD).obj W)).hom ≫
            μ (comparison eI eX D hD) W V := by
  have key : ∀ [BraidedCategory (Canon.RepQFd (G.otherRootDatum eI eX) D.otherDenom)],
      Canon.RepQFd.IsStandardBraiding (R := G.otherRootDatum eI eX) (d := D.otherDenom)
        (D.otherForm eX) → ∀ V W : (D.laurentRibbon hD).Obj,
        μ (comparison eI eX D hD) V W ≫ (comparison eI eX D hD).map (β_ V W).hom =
          (β_ ((comparison eI eX D hD).obj V) ((comparison eI eX D hD).obj W)).hom ≫
            μ (comparison eI eX D hD) W V := by
    intro _ h
    let : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
    exact FreeLusztigRep.toRepQFd.μ_map_braiding (map_scalarFlip D hD)
      (Int.natAbs_pos.2 D.denom_ne_zero) eI eX (fun x y => D.map_scalarFlip_qRoot_zpow hD _)
      (D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent hD).exists.choose_spec.1 h
  refine ⟨key, fun h => ?_⟩
  obtain ⟨B', hB', -⟩ := Canon.RepQFd.exists_braided_isStandardBraiding
    (G.isReductive_otherRootDatum eI eX) (D.isBraidingForm_otherForm eI eX)
  obtain rfl : B = B' := braidedCategory_eq_of_essSurj (comparison eI eX D hD) B B' fun V W => by
    rw [← cancel_mono (μ (comparison eI eX D hD) W V)]
    exact (h V W).symm.trans (@key B' hB' V W)
  exact hB'

end Ribbon

end Published3.Links.IntegralRepresentations
