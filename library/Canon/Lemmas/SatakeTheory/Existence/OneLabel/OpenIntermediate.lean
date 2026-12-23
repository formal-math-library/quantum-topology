import Canon.Lemmas.LanglandsSatake.Convolution.LiftFullFaithful
import Canon.Lemmas.SatakeTheory.IntermediateClauses

/-!
# Intermediate extensions on open subschemes

A chart of an open subscheme is a chart of the scheme, so a holonomic module is the intermediate
extension of a structure sheaf if it is one near each point.

## Main results

* `SatakeTheory.HasDeltaChart.of_restrictDModules`: charts of open subschemes.
* `SatakeTheory.isIntermediateExtensionOfStructure_of_forall_exists`: the local criterion.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry LanglandsSatake Opposite
  TopologicalSpace

namespace SatakeTheory

attribute [local instance] sectionsAlgebra operatorsRing

/-- An isomorphism of algebras carries coordinates over. -/
theorem exists_coordinateSystem_algEquiv {k A B ι : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (c : CoordinateSystem k A ι) (e : A ≃ₐ[k] B) :
    ∃ c' : CoordinateSystem k B ι, (∀ i, c'.coord i = e (c.coord i)) ∧
      ∀ i a, c'.deriv i (e a) = e (c.deriv i a) :=
  letI : Algebra A B := e.toAlgHom.toAlgebra
  haveI : IsScalarTower k A B := .of_algebraMap_eq fun a => (e.commutes a).symm
  haveI : IsLocalization (⊥ : Submonoid A) A := IsLocalization.self bot_le
  haveI : IsLocalization (⊥ : Submonoid A) B :=
    IsLocalization.isLocalization_of_algEquiv (⊥ : Submonoid A)
      ({ e with commutes' := fun _ => rfl } : A ≃ₐ[A] B)
  ⟨c.localization ⊥ B, fun _ => rfl, fun i a => c.deriv_localization ⊥ B i a⟩

variable {k : Type u} [Field k] [CharZero k] {V X : Over (Spec (CommRingCat.of k))} (j : V ⟶ X)
  [IsOpenImmersion j.left]

/-- The relations of a delta module on an open subscheme are those on the scheme. -/
theorem mem_deltaRelations_iff {W : V.left.Opens} (hW : IsAffineOpen W)
    (hW' : IsAffineOpen (j.left ''ᵁ W)) {n : ℕ} {c : CoordinateSystem k Γ(V.left, W) (Fin n)}
    {c' : CoordinateSystem k Γ(X.left, j.left ''ᵁ W) (Fin n)}
    (hc : ∀ i, sectionsAlgEquiv j (j.left.image_le_opensRange W) (eq_preimage_image j W)
      (c'.coord i) = c.coord i)
    (hd : ∀ i a, sectionsAlgEquiv j (j.left.image_le_opensRange W) (eq_preimage_image j W)
      (c'.deriv i a) = c.deriv i (sectionsAlgEquiv j (j.left.image_le_opensRange W)
        (eq_preimage_image j W) a)) (S : Set (Fin n))
    (P : differentialOperatorsOn X (j.left ''ᵁ W)) :
    openOperatorsEquiv j W P ∈ deltaRelations hW c S ↔ P ∈ deltaRelations hW' c' S := by
  let e := sectionsAlgEquiv j (j.left.image_le_opensRange W) (eq_preimage_image j W)
  let φ := openOperatorsEquiv j W
  have hφ (P) (a) : (φ P).1 ⟨W, le_rfl⟩ (e a) = e (P.1 ⟨j.left ''ᵁ W, le_rfl⟩ a) :=
    pullOperators_apply j le_rfl P le_rfl (j.left.image_le_opensRange W) ⟨W, le_rfl⟩
      (eq_preimage_image j W) a
  have h₁ (i) : φ ((differentialFrameOn X hW' c').coeff (c'.coord i)) =
      (differentialFrameOn V hW c).coeff (c.coord i) := by
    rw [coe_differentialFrameOn_coeff, coe_differentialFrameOn_coeff]
    refine evalOperators_injective V hW (Subtype.ext (LinearMap.ext fun b => ?_))
    obtain ⟨a, rfl⟩ := e.surjective b
    refine (hφ _ a).trans ?_
    change e (restrictSections X le_rfl (c'.coord i) * a) =
      restrictSections V le_rfl (c.coord i) * e a
    rw [restrictSections_self, restrictSections_self, map_mul, ← hc]
  have h₂ (i) : φ ((differentialFrameOn X hW' c').op i) = (differentialFrameOn V hW c).op i := by
    refine evalOperators_injective V hW (Subtype.ext (LinearMap.ext fun b => ?_))
    obtain ⟨a, rfl⟩ := e.surjective b
    refine (hφ _ a).trans (Eq.trans ?_ (differentialFrameOn_op_apply V hW c i (e a)).symm)
    exact (congrArg e (differentialFrameOn_op_apply X hW' c' i a)).trans (hd i a)
  have h : deltaRelations hW c S = Ideal.map φ (deltaRelations hW' c' S) := by
    rw [deltaRelations, deltaRelations]
    refine Eq.trans ?_ (Ideal.map_span φ _).symm
    rw [Set.image_union, Set.image_image, Set.image_image]
    simp only [h₁, h₂]
  rw [h]
  refine (Ideal.mem_map_of_equiv φ _).trans ?_
  constructor
  · rintro ⟨Q, hQ, e⟩
    rwa [← φ.injective e]
  · exact fun h => ⟨P, h, rfl⟩

/-- A module is the quotient by a left ideal if it has a generator with these relations. -/
private theorem nonempty_quotient_iff {D A : Type*} [Ring D] [AddCommGroup A] [Module D A]
    (I : Ideal D) : Nonempty ((D ⧸ I) ≃ₗ[D] A) ↔
      ∃ m : A, (∀ x, ∃ P : D, P • m = x) ∧ ∀ P : D, P • m = 0 ↔ P ∈ I := by
  refine ⟨fun ⟨E⟩ => ⟨E (I.mkQ 1), fun x => ?_, fun P => ?_⟩, fun ⟨m, hm, hI⟩ =>
    ⟨(Submodule.quotEquivOfEq _ _ (Submodule.ext fun P => (hI P).symm)).trans
      (LinearMap.quotKerEquivOfSurjective (LinearMap.toSpanSingleton D A m) hm)⟩⟩
  · obtain ⟨y, rfl⟩ := E.surjective x
    obtain ⟨P, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨P, by rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]⟩
  · rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- The sections are a delta module if one of them generates them and has the relations of it. -/
private theorem isDeltaOn_iff {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
    (S : Set (Fin n)) : IsDeltaOn M hU c S ↔
      ∃ m : DSections M U, (∀ x, ∃ P : differentialOperatorsOn X U, operatorSMul M P m = x) ∧
        ∀ P : differentialOperatorsOn X U, operatorSMul M P m = 0 ↔ P ∈ deltaRelations hU c S :=
  nonempty_quotient_iff (D := differentialOperatorsOn X U) (A := dSections M U)
    (deltaRelations hU c S)

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] in
/-- An operator acts on the restriction as the operator on the image acts on the module. -/
private theorem operatorSMul_restrictDModules {W : V.left.Opens} (P : differentialOperatorsOn V W)
    (m : DSections M (j.left ''ᵁ W)) : operatorSMul ((restrictDModules j).obj M) P m =
      operatorSMul M ((openOperatorsEquiv j W).symm P) m :=
  rfl

/-- **A chart of the restriction to an open subscheme is a chart of the module.** -/
theorem HasDeltaChart.of_restrictDModules {Y : Set X.left} {x : V.left}
    (h : HasDeltaChart ((restrictDModules j).obj M) (j.left ⁻¹' Y) x) :
    HasDeltaChart M Y (j.left x) := by
  obtain ⟨W, hW, n, c, S, hx, hS, h⟩ := h
  have hW' : IsAffineOpen (j.left ''ᵁ W) := hW.image_of_isOpenImmersion j.left
  let e := sectionsAlgEquiv j (j.left.image_le_opensRange W) (eq_preimage_image j W)
  obtain ⟨c', hc, hd⟩ := exists_coordinateSystem_algEquiv c e.symm
  have hmem (P) := mem_deltaRelations_iff j hW hW' (c := c) (c' := c')
    (fun i => (congrArg e (hc i)).trans (e.apply_symm_apply _))
    (fun i a => by
      obtain ⟨b, rfl⟩ := e.symm.surjective a
      refine (congrArg e (hd i b)).trans ?_
      refine (e.apply_symm_apply _).trans ?_
      exact congrArg (c.deriv i) (e.apply_symm_apply b).symm) S P
  refine ⟨j.left ''ᵁ W, hW', n, c', S, ⟨x, hx, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine (hS y hy).trans (forall₂_congr fun i _ => not_congr ?_)
    rw [show c.coord i = e (c'.coord i) from
        ((congrArg e (hc i)).trans (e.apply_symm_apply _)).symm,
      show V.left.basicOpen (e (c'.coord i)) = W ⊓ j.left ⁻¹ᵁ X.left.basicOpen (c'.coord i) from
        Scheme.basicOpen_appLE ..]
    exact and_iff_right hy
  · obtain ⟨m, hm, hker⟩ := (isDeltaOn_iff hW c S).1 h
    refine (isDeltaOn_iff hW' c' S).2 ⟨m, fun y => ?_, fun P => ?_⟩
    · obtain ⟨Q, hQ⟩ := hm y
      exact ⟨_, (operatorSMul_restrictDModules j Q m).symm.trans hQ⟩
    · rw [← hmem P, ← hker]
      refine Eq.congr_left (Eq.trans ?_ (operatorSMul_restrictDModules j _ m).symm)
      exact congrArg (operatorSMul M · m) ((openOperatorsEquiv j W).symm_apply_apply P).symm

/-- **Being an intermediate extension is local**: a holonomic module is the intermediate extension
of the structure sheaf of `Y` if it is one near each point. -/
theorem isIntermediateExtensionOfStructure_of_forall_exists {Y : Set X.left}
    (hM : IsHolonomicDModule M)
    (h : ∀ x, ∃ (V : Over (Spec (CommRingCat.of k))) (j : V ⟶ X) (_ : IsOpenImmersion j.left),
      x ∈ j.left.opensRange ∧
        IsIntermediateExtensionOfStructure V (j.left ⁻¹' Y) ((restrictDModules j).obj M)) :
    IsIntermediateExtensionOfStructure X Y M := by
  have hcl {V : Over (Spec (CommRingCat.of k))} (j : V ⟶ X) [IsOpenImmersion j.left]
      (S : Set X.left) : closure (j.left ⁻¹' S) = j.left ⁻¹' closure S :=
    (j.left.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      j.left.continuous S).symm
  replace h (x : X.left) : ∃ (V : Over (Spec (CommRingCat.of k))) (j : V ⟶ X)
      (_ : IsOpenImmersion j.left), x ∈ j.left.opensRange ∧
        IsZeroOn ((restrictDModules j).obj M)
          ⟨(closure (j.left ⁻¹' Y))ᶜ, isClosed_closure.isOpen_compl⟩ ∧
        (∀ N : SheafOfModules.{u} (differentialOperatorSheaf V), isQuasicoherentDModule V N →
          IsZeroOn N ⟨(closure (closure (j.left ⁻¹' Y) \ j.left ⁻¹' Y))ᶜ,
            isClosed_closure.isOpen_compl⟩ →
          (∀ f : N ⟶ (restrictDModules j).obj M, f = 0) ∧
            ∀ g : (restrictDModules j).obj M ⟶ N, g = 0) ∧
        ∀ y ∈ j.left ⁻¹' Y, HasDeltaChart ((restrictDModules j).obj M) (j.left ⁻¹' Y) y := by
    obtain ⟨V, j, hj, hx, hV⟩ := h x
    exact ⟨V, j, hj, hx, (isIntermediateExtensionOfStructure_iff.1 hV).2⟩
  refine isIntermediateExtensionOfStructure_iff.2 ⟨hM, fun O hO => ⟨fun s t =>
    dSections_ext_nhds fun x hx => ?_⟩, fun N hN hN0 => ?_, fun x hx => ?_⟩
  · obtain ⟨V, j, _, ⟨y, rfl⟩, hj, -⟩ := h x
    refine ⟨j.left ''ᵁ (j.left ⁻¹ᵁ O), j.left.image_preimage_le O, ⟨y, hx, rfl⟩, ?_⟩
    exact (hj (j.left ⁻¹ᵁ O) fun z hz hz' => hO hz ((hcl j Y).le hz')).elim _ _
  · have key (x : X.left) : ∃ (V : Over (Spec (CommRingCat.of k))) (j : V ⟶ X)
        (_ : IsOpenImmersion j.left), x ∈ j.left.opensRange ∧
          (∀ f : N ⟶ M, (restrictDModules j).map f = 0) ∧
            ∀ f : M ⟶ N, (restrictDModules j).map f = 0 := by
      obtain ⟨V, j, _, hxj, -, hj, -⟩ := h x
      have := hj _ (isQuasicoherentDModule_restrictDModules j hN) fun W hW =>
        hN0 (j.left ''ᵁ W) fun _ ⟨y, hy, hyx⟩ hy' => hW hy <| by
          rw [hcl, ← Set.preimage_sdiff, hcl]
          exact (congrArg (· ∈ closure (closure Y \ Y)) hyx).mpr hy'
      exact ⟨V, j, ‹_›, hxj, fun f => this.1 _, fun f => this.2 _⟩
    refine ⟨fun f => eq_of_forall_exists_restrictDModules_map_eq f 0 fun x => ?_,
      fun f => eq_of_forall_exists_restrictDModules_map_eq f 0 fun x => ?_⟩
    · obtain ⟨V, j, _, hx, h, -⟩ := key x
      exact ⟨V, j, ‹_›, hx, (h f).trans ((restrictDModules j).map_zero _ _).symm⟩
    · obtain ⟨V, j, _, hx, -, h⟩ := key x
      exact ⟨V, j, ‹_›, hx, (h f).trans ((restrictDModules j).map_zero _ _).symm⟩
  · obtain ⟨V, j, _, ⟨y, rfl⟩, -, -, hj⟩ := h x
    exact HasDeltaChart.of_restrictDModules j (hj y hx)

end SatakeTheory

end
