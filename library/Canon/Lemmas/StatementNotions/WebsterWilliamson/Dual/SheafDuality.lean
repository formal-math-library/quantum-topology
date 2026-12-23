import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.IntegerRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.DualStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.OpenConstancy
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SupportedMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Strata

/-!
# The dual of a sheaf with support in a closed substack

Let `U` and `V` be open parts of the stack of a closed braid, such that the points of `V` outside
`U` are the zeros of smooth coordinates. Let `W` be a Weil sheaf without stalks on `U`. Near a
general point of `V` outside `U`, the stalks of the dual of `W` are dual to those of `W`.

## Main results

* `WebsterWilliamson.braidStack.exists_isOpen_isDualAt`
-/

open CategoryTheory Limits DerivedCategory Idempotents Opposite StatementNotions.EtaleCohomology
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {C C' : Type*} [Category* C] [Category* C'] {K : Type} [Field K] {c : K}
  {Q : C' ⥤ Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)}
  {G : C ⥤ Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)}

/-- Isomorphic contravariant functors. -/
def rightOpIso {F G : Cᵒᵖ ⥤ C'} (i : F ≅ G) : F.rightOp ≅ G.rightOp where
  hom := NatTrans.rightOp i.inv
  inv := NatTrans.rightOp i.hom
  hom_inv_id := (NatTrans.rightOp_comp _ _).symm.trans
    ((congrArg NatTrans.rightOp i.hom_inv_id).trans (NatTrans.rightOp_id))
  inv_hom_id := (NatTrans.rightOp_comp _ _).symm.trans
    ((congrArg NatTrans.rightOp i.inv_hom_id).trans (NatTrans.rightOp_id))

/-- A contravariant functor is dual to `G` at an object of a full subcategory, if it is isomorphic
on this subcategory to one that is. -/
theorem IsDualAt.of_ι_iso {A : ObjectProperty C} {M N : Cᵒᵖ ⥤ C'}
    (i : Nonempty (A.ι.op ⋙ M ⋙ Q ≅ A.ι.op ⋙ N ⋙ Q)) {X : C} (hX : A X)
    (h : IsDualAt c (N ⋙ Q).rightOp G X) : IsDualAt c (M ⋙ Q).rightOp G X := by
  obtain ⟨i⟩ := i
  have h₁ : IsDualAt c (A.ι.op ⋙ N ⋙ Q).rightOp (A.ι ⋙ G) ⟨X, hX⟩ :=
    IsDualAt.comp (F := A.ι) (X := ⟨X, hX⟩) h
  exact IsDualAt.of_comp (F := A.ι) (X := ⟨X, hX⟩) (h₁.of_iso (rightOpIso i) (Iso.refl _))

end

open QuotientStack Weil

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R] [IsNoetherianRing R] {U : OpenPart S}
  {T : Type} [CommRing T] [Algebra k T] [Algebra.FiniteType k T] {x : S.Points T}

/-- A uniform Weil sheaf without stalks at the points of an open part is zero there. -/
theorem isZero_restriction_of_memberStalk (hx : IsAtlas x) {W : WeilSystem S F R}
    (hW : uniformSystem S F R W) (h : ∀ P : GeometricPoint S F, P.point ∈ U.1 F → ∀ m,
      IsZero ((memberStalk P.toPoint m).obj W)) {G : Charts.WeilSheaf S F R}
    (i : (toSystem S F R).obj G ≅ W) : IsZero ((Charts.restriction F R U).obj G) := by
  have h₁ (P : GeometricPoint S F) (m) :
      IsZero ((memberStalk P.toPoint m).obj ((extendedPart F R U).obj W)) := by
    by_cases hP : P.point ∈ U.1 F
    · have := isIso_memberStalk_counit hP W m
      exact (h P hP m).of_iso (asIso ((memberStalk P.toPoint m).map
        ((Adjunction.ofIsRightAdjoint (Weil.restriction F U R)).counit.app W)))
    · exact isZero_sheafFiber_leftAdjoint hP _ m
  obtain ⟨N, hN⟩ := exists_smul_id_eq_zero (uniformSystem_leftAdjoint U hW) hx (ℓ := 1)
    fun P _ _ _ ↦ ⟨0, fun m ↦ (h₁ P m).eq_of_src _ _⟩
  rw [one_pow, one_smul, ← IsZero.iff_id_eq_zero] at hN
  let adj := Adjunction.ofIsRightAdjoint (Weil.restriction F U R)
  let adj' := Adjunction.ofIsLeftAdjoint (Weil.restriction F U R)
  let h₂ := (Adjunction.Triple.mk adj adj').fullyFaithfulEquiv.symm adj'.fullyFaithfulROfIsIsoCounit
  have := h₂.full
  have := h₂.faithful
  exact .of_full_of_faithful_of_isZero (openSheaves F R U ⋙ toSystem (openSubstack U) F R) _
    ((IsZero.of_full_of_faithful_of_isZero (Weil.restriction F U R).leftAdjoint _ hN).of_iso
      ((restrictionIso F R U).app G ≪≫ (Weil.restriction F U R).mapIso i))

end

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {c : K}
  {A : ObjectProperty (Charts.WeilSheaf S F O)}
  {M N N' : (Charts.WeilSheaf S F O)ᵒᵖ ⥤ Charts.WeilSheaf S F O} {V : OpenPart S}

/-- The stalks of the sheaves `M G` are dual to `Q`, if the sheaves are isomorphic on an open part
to others whose stalks are. -/
theorem IsDualAt.of_restriction_iso (i : Nonempty (A.ι.op ⋙ M ⋙ Charts.restriction F O V ≅
      A.ι.op ⋙ N ⋙ Charts.restriction F O V)) (j : Nonempty (N ≅ N')) {P : GeometricPoint S F}
    (hP : P.point ∈ V.1 F) {n : ℕ} {φ : frobeniusPoint^[n] P.toPoint ≅ P.toPoint}
    {Q : Charts.WeilSheaf S F O ⥤ Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)}
    {G : Charts.WeilSheaf S F O} (hG : A G)
    (h : IsDualAt c (N' ⋙ chartStalk K φ).rightOp Q G) :
    IsDualAt c (M ⋙ chartStalk K φ).rightOp Q G := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  obtain ⟨a⟩ := nonempty_comp_systemStalk_iso φ hP (A := A.ι.op ⋙ M) (B := A.ι.op ⋙ N') ⟨i ≪≫
    Functor.isoWhiskerLeft A.ι.op (Functor.isoWhiskerRight j (Charts.restriction F O V))⟩
  exact IsDualAt.of_ι_iso (M := M) (N := N') (Q := chartStalk K φ)
    ⟨Functor.isoWhiskerRight a (productRep O ⋙ extendRep O K _)⟩ hG h

end

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R]

/-- The locally constant functions on the zeros of `Z` vanish outside these zeros. -/
theorem vanishesOutside_locallyConstantSheaf (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)
    (Z : Set (SemiInvariant S)) (p : LisseEtale S F) :
    VanishesOutside ((p.toChart 0).locus Z) (locallyConstantSheaf F M θ Z) := fun _ q x hx ↦
  have : IsEmpty (q.locus Z) :=
    ⟨fun T ↦ hx T.1 ((Chart.comap_mem_locus Z (f := x)).2 T.2)⟩
  ⟨fun _ _ ↦ LocallyConstant.ext fun T ↦ isEmptyElim T⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {V : OpenPart S}
  {A : ObjectProperty (Charts.WeilSheaf S F (IntegerRing E))}
  {X G : Charts.WeilSheaf S F (IntegerRing E)} {m : ℤ}

/-- Let the dual of the sheaves in a class `A` be, on an open part, the sheaf of the maps to a sheaf
of rank one, in the degree `m`. Near a point where such a sheaf is constant over a closed subset,
the stalks of its dual are dual to its own. -/
theorem isDualAt_largeDual_of_mapsSheaf
    (i : Nonempty (A.ι.op ⋙ (Plus.singleFunctor _ 0).op ⋙ (sheafMaps _ (IntegerRing E)).obj
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) 1
        (∅ : Set (SemiInvariant S))))⟦m⟧) ⋙ Charts.restriction F _ V ≅ A.ι.op ⋙
      (mapsSheaf _ (IntegerRing E) (extendedRestriction _ (IntegerRing E))).obj X ⋙
        Charts.restriction F _ V)) (hG : A G) {P : GeometricPoint S F} (hV : P.point ∈ V.1 F)
    (hG' : IsNearlyAdic (ℓ : IntegerRing E) (levelSystem G ⋙ P.toPoint.sheafFiber))
    {D O : Set (PrimeSpectrum P.scheme.ring)} (hD : IsClosed D) (hO : IsOpen O)
    (hP : P.prime ∈ D ∩ O) (hGD : ∀ i, IsConstantOver (D ∩ O) (levelSheaf G i))
    (hX : VanishesOutside D X) {s : ℕ} (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint)
    {u : (IntegerRing E)ˣ} (ε : (systemStalk φ).obj ((toSystem S F _).obj X) ≅
      ⟨adicQuotients ℓ (IntegerRing E), (scalarAut _ u).hom⟩) (e : ℤ) :
    IsDualAt (algebraMap (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) u) (largeDual E φ (m - e))
      (largeCohomology φ e) ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).obj
        (((Plus.singleFunctor _ 0).obj ((toSystem S F _).obj G))⟦-e⟧)) := by
  have := flat_algebraicClosure (E := E)
  have := isAdicComplete_integerRing (ℓ := ℓ) E (IntegerRing E)
  exact isDualAt_largeDual_of_isDualAt φ (IsDualAt.of_restriction_iso
    (M := (Plus.singleFunctor (Charts.WeilSheaf S F (IntegerRing E)) 0).op ⋙
      (sheafMaps _ (IntegerRing E)).obj (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
        (adicQuotients ℓ (IntegerRing E)) 1 (∅ : Set (SemiInvariant S))))⟦m⟧))
    ⟨Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫ i.some⟩ (nonempty_mapsSheaf_iso _) hV hG
      (isDualAt_localMapsSheaf (K := AlgebraicClosure ℚ_[ℓ])
        (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero) hD hO hGD hX .id hP ε hG'))

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

namespace braidStack

/-- Let `W` be a uniform Weil sheaf without stalks on `U`. Let the points of `V` outside `U` be the
zeros of smooth coordinates. Near one of these points, the stalks of the dual of `W` are dual to
those of `W`. -/
theorem exists_isOpen_isDualAt (hx : IsSmooth (universalPoint w k))
    {W : WeilSystem (braidStack w k) F (IntegerRing E)} (hW : uniformSystem _ F _ W)
    (hW' : ∀ P : GeometricPoint (braidStack w k) F,
      IsNearlyAdic (ℓ : IntegerRing E) ((stalkSystem P.toPoint).obj W))
    {U V : OpenPart (braidStack w k)} {J : Finset (Fin w.length)} {r : ℕ}
    {c : Fin r → SemiInvariant (braidStack w k)} (hVU : ¬ V.1 ≤ U.1)
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A), x ∈ V.1 A →
      (x ∈ U.1 A ↔ Ideal.span ((fun a ↦ entry a x) '' J ∪ Set.range fun i ↦ (c i).value x) = ⊤))
    (hc : ∀ p : Chart (braidStack w k) F, p.point ∈ V.1 p.ring → ∀ i, IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal (letter w k '' J ∪ c '' Set.Iio i)) ((c i).value p.point)))
    (h₀ : ∀ P : GeometricPoint (braidStack w k) F, P.point ∈ U.1 F → ∀ m,
      IsZero ((memberStalk P.toPoint m).obj W)) :
    ∃ (O : Set (PrimeSpectrum (hx.scheme F).ring)) (x₀ : CoordinateRing w k →ₐ[k] F), IsOpen O ∧
      (atlasPoint F hx x₀).prime ∈ O ∧ (atlasPoint F hx x₀).point ∈ V.1 F ∧
      (atlasPoint F hx x₀).point ∉ U.1 F ∧
      ∀ (P : GeometricPoint (braidStack w k) F) (f : P.scheme ⟶ hx.scheme F),
        Weil.spectrumMap f P.prime ∈ O → P.point ∈ V.1 F → P.point ∉ U.1 F →
        ∀ {s : ℕ} (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint) (e : ℤ),
          IsDualAt (K := AlgebraicClosure ℚ_[ℓ]) ((Nat.card k ^ s : ℕ) ^ (J.card + r))
            (largeDual E φ (2 * (J.card + r) - e))
            (largeCohomology φ e) ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).obj
              (((Plus.singleFunctor _ 0).obj W)⟦-e⟧)) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have hx' := braidStack.isAtlas_universalPoint w k
  let Z := letter w k '' J ∪ Set.range c
  have hZ (y) (hy : y ∈ V.1 F) : y ∉ U.1 F ↔ ∀ c ∈ Z, c.value y = 0 := by
    have h₁ {I : Ideal F} : I ≠ ⊤ ↔ I = ⊥ :=
      ⟨(Ideal.eq_bot_or_top I).resolve_right, fun h ↦ h.trans_ne bot_ne_top⟩
    rw [hU F y hy, ← ne_eq, h₁, Ideal.span_eq_bot]
    simp only [Z, Set.mem_union, or_imp, forall_and, Set.forall_mem_image, Set.forall_mem_range]
    rfl
  obtain ⟨O, x₀, hO, h₁, h₂, h₃, h₄⟩ := hx'.exists_isConstantOver (F := F) hW hVU hZ
  refine ⟨O, x₀, hO, h₁, h₂, h₃, fun P f hf hV hPU s φ e ↦ ?_⟩
  let G := (toSystem (braidStack w k) F (IntegerRing E)).objPreimage W
  let i : (toSystem (braidStack w k) F (IntegerRing E)).obj G ≅ W :=
    (toSystem (braidStack w k) F (IntegerRing E)).objObjPreimageIso W
  have hG : IsZero ((Charts.restriction F _ U).obj G) :=
    isZero_restriction_of_memberStalk hx' hW h₀ i
  have hG' : IsNearlyAdic (ℓ : IntegerRing E) (levelSystem G ⋙ P.toPoint.sheafFiber) :=
    ObjectProperty.prop_of_iso (IsNearlyAdic _) ((stalkSystem P.toPoint).mapIso i.symm) (hW' P)
  have hP : P.prime ∈ (P.scheme.toChart 0).locus Z ∩ Weil.spectrumMap f ⁻¹' O :=
    ⟨fun c hc ↦ (congrArg (· = 0) (c.map_value ..)).mpr ((hZ _ hV).1 hPU c hc), hf⟩
  have hG'' (m : ℕ) : IsConstantOver ((P.scheme.toChart 0).locus Z ∩ Weil.spectrumMap f ⁻¹' O)
      (levelSheaf G m) :=
    ObjectProperty.prop_of_iso (IsConstantOver _) ((member (op m)).mapIso i.symm)
      (((h₄ (op m)).preimage f).mono fun T hT ↦ ⟨(spectrumMap_mem_locus f).2 hT.1, hT.2⟩)
  let q : (IntegerRing E)ˣ := Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom
    (isUnit_natCard k ℓ).unit
  have hq : (q : IntegerRing E) = Nat.card k := by simp [q]
  let A : ObjectProperty (Charts.WeilSheaf (braidStack w k) F (IntegerRing E)) := fun G ↦
    IsZero ((Charts.restriction F _ U).obj G)
  obtain ⟨ε⟩ := nonempty_systemStalk_locallyConstantSheaf_iso (Z := Z) (scalarAut (adicQuotients ℓ
    (IntegerRing E)) (q ^ (J.card + r))) hP.1 φ
  rw [← map_pow (scalarAut (adicQuotients ℓ (IntegerRing E))) (q ^ (J.card + r)) s] at ε
  have h := isDualAt_largeDual_of_mapsSheaf (A := A) (braidStack.nonempty_sheafMaps_constant_iso
    (ℓ := ℓ) hU hc hq A.ι fun X ↦ X.property) hG hV hG' (Chart.isClosed_locus Z _)
      (hO.preimage (Weil.spectrumMap f).continuous) hP hG''
        (vanishesOutside_locallyConstantSheaf _ _ Z _) φ ε e
  have hu : algebraMap (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
      (((q ^ (J.card + r)) ^ s : (IntegerRing E)ˣ) : IntegerRing E) =
        (Nat.card k ^ s : ℕ) ^ (J.card + r) := by
    simp [hq, pow_right_comm]
  rw [hu, Nat.cast_add] at h
  exact h.of_retract (.ofIso ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).mapIso
    ((shiftFunctor _ (-e)).mapIso ((Plus.singleFunctor _ 0).mapIso i.symm))))

end braidStack

end WebsterWilliamson
