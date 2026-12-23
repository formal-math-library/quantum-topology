import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Gluing

noncomputable section

namespace RankOneGluedTori

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonomialGluing
  AlgebraicGeometry.PositiveSpace

/-- The loci of the transitions of a positive space whose transitions into the base are monomial:
every domain is the whole torus, and the transition `H_d → H_c` is `(chart c)⁻¹ ∘ chart d`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
def monomialLoci {X : PositiveSpace.{0}} {α₀ : X.G} (M : X.MonomialTransitions α₀) :
    X.TransitionLoci α₀ where
  domain _ _ := ⊤
  map c d := (⊤ : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens).ι ≫ M.chart d ≫ inv (M.chart c)
  isOpenImmersion_map _ _ := inferInstance
  isCompatible_map c d F := by
    rw [GluedComparison.functionFieldPullback_comp_apply,
      GluedComparison.functionFieldPullback_comp_apply]
    congr 1
    apply (latticeTorus.functionFieldEquiv _).injective
    have h2 : (M.chart c).functionFieldPullback.hom
        ((inv (M.chart c)).functionFieldPullback.hom F) = F := by
      rw [← GluedComparison.functionFieldPullback_comp_apply,
        functionFieldPullback_congr_apply (IsIso.hom_inv_id (M.chart c)),
        functionFieldPullback_id_apply]
    have h := M.pullback_chart c d ((inv (M.chart c)).functionFieldPullback.hom F)
    rw [h2] at h
    rw [h, transitionFunctionField]
    exact (RingEquiv.apply_symm_apply _ _).symm
  le_domain _ _ _ _ _ _ _ := le_top

/-- The chaotic groupoid on `α`: exactly one morphism between any two objects.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
def Chaotic (α : Type) : Type := α

/-- The groupoid structure of `Chaotic α`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
instance (α : Type) : Groupoid (Chaotic α) where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv _ := ()
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- An element of `α` as an object of `Chaotic α`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
def Chaotic.of {α : Type} (a : α) : Chaotic α := a

/-- The unique morphism `a ⟶ b` of `Chaotic α`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
def Chaotic.hom {α : Type} (a b : Chaotic α) : a ⟶ b := ()

/-- A chaotic groupoid on a non-empty type is connected.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
instance (α : Type) [Nonempty α] : IsConnected (Chaotic α) :=
  IsConnected.of_induct (j₀ := Chaotic.of (Classical.arbitrary α)) fun _ h0 h j =>
    (h (Chaotic.hom _ j)).1 h0

/-- `𝔾_m = Spec ℚ[ℤ]` as a positive torus.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
abbrev gm : PositiveTorus := { Λ := ℤ }

/-- `𝔾_m` as an object of the groupoid of positive birational isomorphisms.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
abbrev gmB : PositiveTorus.Birational := gm

/-- The inversion `x ↦ x⁻¹` of `𝔾_m` (`X^v ↦ X^{-v}`).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, (13), pdf p. 8.
-/
def gmInversion : gmB ⟶ gmB :=
  PositiveTorus.monomialIso (H₁ := gm) (H₂ := gm) (AddEquiv.neg ℤ)

/-- The inversion of `𝔾_m` is an involution on function fields.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 8.
-/
theorem gmInversion_pullback_pullback (F : (torusScheme ℚ ℤ).functionField) :
    gmInversion.pullback (gmInversion.pullback F) = F := by
  change latticeTorus.monomialPullback (AddEquiv.neg ℤ)
    (latticeTorus.monomialPullback (AddEquiv.neg ℤ) F) = F
  rw [← RingEquiv.trans_apply, latticeTorus.monomialPullback,
    ← IsFractionRing.ringEquivOfRingEquiv_comp]
  have h : (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).toRingEquiv.trans
      (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).toRingEquiv = RingEquiv.refl _ := by
    ext x : 1
    exact (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).symm_apply_apply x
  rw [h, IsFractionRing.ringEquivOfRingEquiv_refl]
  rfl

/-- The transitions: `𝟙` within a chart, else the inversion.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 8.
-/
def transition : (a b : Bool) → (gmB ⟶ gmB)
  | true, true => 𝟙 gmB
  | false, false => 𝟙 gmB
  | _, _ => gmInversion

/-- The transitions compose.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 8.
-/
theorem transition_comp (a b c : Bool) :
    transition a b ≫ transition b c = transition a c := by
  refine PositiveBirationalIso.ext (RingEquiv.ext fun F => ?_)
  cases a <;> cases b <;> cases c
  all_goals
    try exact gmInversion_pullback_pullback F
  all_goals rfl

/-- The rank-one cluster X-space for `ε = 0`: two charts `𝔾_m` (the seed and its mutation)
related by `x ↦ x⁻¹`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 8.
-/
def rankOneX : PositiveSpace.{0} where
  G := Chaotic Bool
  ψ :=
    { obj := fun _ => gmB
      map := fun {a b} _ => transition a b
      map_id := by rintro (_ | _) <;> rfl
      map_comp := fun {a b c} _ _ => (transition_comp a b c).symm }

/-- The base chart `false` (the seed itself).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
def base : rankOneX.G := Chaotic.of false

/-- The chart of the mutated seed, `true`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
def trueObj : rankOneX.G := Chaotic.of true

/-- The lattice isomorphism of the chart `b`: the identity for the base, `v ↦ -v` else.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
def chartEquiv : Bool → (ℤ ≃+ ℤ)
  | false => AddEquiv.refl ℤ
  | true => AddEquiv.neg ℤ

/-- The transitions of the rank-one X-space into the base chart are monomial.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
def rankOneMonomial : rankOneX.MonomialTransitions base where
  equiv c := chartEquiv c.1
  pullback_eq c := by
    obtain ⟨b, f⟩ := c
    cases b
    · exact (MonomialGluing.monomialPullback_refl (Λ := ℤ)).symm
    · rfl

/-- The loci of the transitions of the hand model: the whole tori, with the transitions
`(chart c)⁻¹ ∘ chart d`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
def xLoci : rankOneX.TransitionLoci base := monomialLoci rankOneMonomial

/-- The base chart `(false, 𝟙)`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
abbrev cB : Σ α : rankOneX.G, α ⟶ base := ⟨base, 𝟙 base⟩

/-- The chart of the mutated seed `(true, the unique morphism)`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
abbrev cT : Σ α : rankOneX.G, α ⟶ base := ⟨trueObj, Chaotic.hom _ _⟩

/-- The torus `𝔾_m = Spec ℤ[ℤ]`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
abbrev T : Scheme.{0} := torusScheme ℤ ℤ

/-- The inversion `σ : x ↦ x⁻¹` of the torus over `ℤ`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, (13), pdf p. 8.
-/
def σ : T ⟶ T := monomialMap (AddEquiv.neg ℤ)

/-- The inversion is an isomorphism.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 8.
-/
instance isIso_σ : IsIso σ := isIso_monomialMap _

/-- The inversion is an open immersion.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 8.
-/
instance isOpenImmersion_σ : IsOpenImmersion σ := IsOpenImmersion.of_isIso σ

/-- The identity of `T` is an open immersion.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
instance isOpenImmersion_id : IsOpenImmersion (𝟙 T) := IsOpenImmersion.of_isIso _

/-- The character `X` as a function on `T = Spec ℤ[ℤ]`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
def chiZ : T.functionField :=
  algebraMap (AddMonoidAlgebra ℤ ℤ) (torusScheme ℤ ℤ).functionField (AddMonoidAlgebra.single 1 1)

/-- The character `X^v` in `ℚ(x)`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
abbrev chiQ (v : ℤ) : (torusScheme ℚ ℤ).functionField :=
  algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single v 1)

/-- `X` on `Spec ℤ[ℤ]` is `X` in `ℚ(x)`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
theorem equiv_chiZ : latticeTorus.functionFieldEquiv ℤ chiZ = chiQ 1 := by
  rw [chiZ, functionFieldEquiv_algebraMap]
  congr 1
  simp only [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
  norm_num

/-- `X ≠ X⁻¹` in `ℚ(x)`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
theorem chiQ_one_ne : chiQ 1 ≠ chiQ (-1) := by
  intro h
  have h' := IsFractionRing.injective (AddMonoidAlgebra ℚ ℤ) _ h
  have := congrArg (fun p : AddMonoidAlgebra ℚ ℤ => p.coeff 1) h'
  simp only [AddMonoidAlgebra.coeff_single] at this
  norm_num at this

/-- The transition from the mutated chart into the base chart on function fields: `X ↦ X⁻¹`
(formula (13) at `ε = 0`), read on `ℚ(x)`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, (13), pdf p. 8.
-/
theorem transitionFunctionField_cB_cT :
    latticeTorus.functionFieldEquiv ℤ (transitionFunctionField cB cT chiZ) = chiQ (-1) := by
  change latticeTorus.functionFieldEquiv ℤ ((latticeTorus.functionFieldEquiv ℤ).symm
    (latticeTorus.monomialPullback (AddEquiv.neg ℤ) (latticeTorus.functionFieldEquiv ℤ chiZ))) = _
  rw [RingEquiv.apply_symm_apply, equiv_chiZ, latticeTorus.monomialPullback_algebraMap]
  congr 1
  simp only [AddMonoidAlgebra.domCongr_single, AddEquiv.neg_apply]

/-- Compatibility at the hand model, both morphisms read as maps into `T`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
abbrev IsCompat (c d : Σ α : rankOneX.G, α ⟶ base) {W : Scheme.{0}} [IsIntegral W]
    (j g : W ⟶ T) [hj : IsOpenImmersion j] [hg : IsOpenImmersion g] : Prop :=
  @IsCompatible rankOneX base c d W _ j g hj hg

/-- An open immersion into the torus of a chart of the hand model, read as a map into `T`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
theorem toT {W : Scheme.{0}} (c : Σ α : rankOneX.G, α ⟶ base)
    (f : W ⟶ torusScheme ℤ (rankOneX.ψ.obj c.1).Λ) [h : IsOpenImmersion f] :
    @IsOpenImmersion W T f :=
  h

/-- The inversion `σ` is compatible with the transition from the mutated chart to the base chart
over the identity `𝟙 T`: `σ^* = 𝟙^* ∘ ψ^*`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
theorem isCompatible_σ : IsCompat cB cT (𝟙 T) σ := fun F => by
  refine Eq.trans ?_ (functionFieldPullback_id_apply _).symm
  apply (latticeTorus.functionFieldEquiv _).injective
  refine (monomialMap_functionFieldPullback (AddEquiv.neg ℤ) F).trans ?_
  change _ = latticeTorus.functionFieldEquiv ℤ ((latticeTorus.functionFieldEquiv ℤ).symm
    (latticeTorus.monomialPullback (AddEquiv.neg ℤ) (latticeTorus.functionFieldEquiv ℤ F)))
  rw [RingEquiv.apply_symm_apply]

/-- The whole torus of the mutated chart of the model, as an open.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
abbrev topT : (torusScheme ℤ (rankOneX.ψ.obj cT.1).Λ).Opens := ⊤

/-- The whole torus is a non-empty open.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
instance : Nonempty topT := ⟨⟨genericPoint (torusScheme ℤ ℤ), trivial⟩⟩

/-- The inversion on the whole torus of the mutated chart, into the seed's torus.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 8.
-/
abbrev σTop : topT.toScheme ⟶ torusScheme ℤ (rankOneX.ψ.obj cB.1).Λ := topT.ι ≫ σ

/-- `σTop` is an open immersion.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
instance isOpenImmersion_σTop : IsOpenImmersion σTop :=
  @IsOpenImmersion.comp _ _ _ topT.ι σ inferInstance isOpenImmersion_σ

/-- `σTop` pulls functions back by the transition from the mutated chart to the seed's chart.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
theorem isCompatible_σTop : IsCompatible cB cT topT.ι σTop := fun F =>
  (@GluedComparison.functionFieldPullback_comp_apply _ _ _ _ _ _ topT.ι σ _ isOpenImmersion_σ
    F).trans (congrArg _ ((isCompatible_σ F).trans (functionFieldPullback_id_apply _)))

end RankOneGluedTori
