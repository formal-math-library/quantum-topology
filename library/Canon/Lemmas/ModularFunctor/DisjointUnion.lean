/-
Disjoint unions with an empty surface, and a rank-one functor twisted by the framing.
-/
import Canon.Lemmas.ModularFunctor.EmptySurface

/-!
# Disjoint unions with an empty surface, and the framing twist

The disjoint union of a labelled extended surface `Y` with an empty one is `Y` itself.  The
morphisms of an empty surface are the integers, by their framing, since the first homology of
the empty space is zero and Wall's index vanishes there; so a unit `q` of `ℂ` gives a
pre-modular functor `framingTwist L q` with the space `ℂ` for every surface, on which a morphism
of empty surfaces with framing `n` acts by `q ^ n` and every other morphism by the identity.
Its spaces are related by the canonical isomorphisms `ℂ ≅ ℂ ⊗ ℂ`, which are associative.
-/

open ModularFunctor.LabelSet ExtendedSurface TensorProduct CategoryTheory

namespace PreModularFunctor

/-- The first real homology of the empty space is zero. -/
theorem subsingleton_realH1_of_isEmpty (X : Type) [TopologicalSpace X] [IsEmpty X] :
    Subsingleton (realH1 X) := by
  have : TotallyDisconnectedSpace (TopCat.of X) := ⟨fun _ _ _ => Set.subsingleton_of_subsingleton⟩
  exact ModuleCat.subsingleton_of_isZero
    (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℝ) 1 (ModuleCat.of ℝ ℝ) (TopCat.of X) one_ne_zero)

/-- Wall's index of three subspaces of the zero space is zero. -/
theorem wallIndex_eq_zero_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Subsingleton V] (ω : LinearMap.BilinForm ℝ V) (A B C : Submodule ℝ V) :
    ω.wallIndex A B C = 0 := by
  unfold LinearMap.BilinForm.wallIndex
  dsimp only
  have h : ∀ Q : QuadraticForm ℝ
      ↥(C.comap (A.subtype.coprod B.subtype) : Submodule ℝ (A × B)), sigPos Q = 0 :=
    fun Q => Nat.eq_zero_of_le_zero
      ((sigPos_le_finrank Q).trans Module.finrank_zero_of_subsingleton.le)
  rw [sigNeg, h, h]
  rfl

/-- Two boundary circles of an extended surface that share a parametrised point are the same
circle. -/
theorem boundaryIndex_eq_of_param_eq {Y : ExtendedSurface} {i j : Y.boundaryIndex}
    {s t : stdPLCircle} (h : Y.param i s = Y.param j t) : i = j := by
  by_contra hij
  exact Set.disjoint_left.1 (Y.param_disjoint hij) ⟨s, rfl⟩ ⟨t, h.symm⟩

variable {L : Type} [ModularFunctor.LabelSet L]

/-- The standard piecewise linear circle has a point. -/
theorem nonempty_stdPLCircle : Nonempty stdPLCircle := by
  refine ⟨⟨Finsupp.single 0 1, ?_⟩⟩
  rw [Geometry.SimplicialComplex.mem_space_iff]
  refine ⟨{Finsupp.single 0 1}, ⟨{0}, ⟨Finset.singleton_nonempty 0, fun h => ?_⟩, ?_⟩,
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_singleton_self _))⟩
  · have h1 : (1 : Fin (2 + 1)) ∈ ({0} : Finset (Fin (2 + 1))) := h ▸ Finset.mem_univ 1
    exact absurd (Finset.mem_singleton.1 h1) (by decide)
  · simp

/-- The disjoint union of a labelled extended surface `Y` with an empty one is `Y` itself, by
the inclusion of the first summand. -/
theorem isDisjointUnionVia_of_isEmpty_right (Y E : LabeledExtendedSurface L)
    [IsEmpty E.toExtendedSurface.carrier]
    (e : Y.toExtendedSurface.carrier ≃ₜ
      Y.toExtendedSurface.carrier ⊕ E.toExtendedSurface.carrier)
    (he : ∀ x, e x = Sum.inl x) : Y.IsDisjointUnionVia E Y e := by
  have hE := subsingleton_realH1_of_isEmpty E.toExtendedSurface.carrier
  have hb := isEmpty_boundaryIndex_of_isEmpty_carrier E.toExtendedSurface
  have hmap : (⟨e, e.continuous⟩ : C(_, _)) = ⟨Sum.inl, continuous_inl⟩ := ContinuousMap.ext he
  have hsymm : ∀ x, e.symm (Sum.inl x) = x := fun x => by rw [← he x, e.symm_apply_apply]
  have hcomp : (⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp ⟨Sum.inl, continuous_inl⟩ =
      ContinuousMap.id _ := ContinuousMap.ext hsymm
  have hback : ∀ x, realH1MapHomeomorph e.symm (realH1Map ⟨Sum.inl, continuous_inl⟩ x) = x :=
    fun x => by
      show realH1Map _ (realH1Map _ x) = x
      rw [← LinearMap.comp_apply, ← realH1Map_comp, hcomp, realH1Map_id]
      rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show Submodule.map (realH1Map ⟨e, e.continuous⟩) _ = _
    rw [hmap, disjointUnionLagrangian]
    have h0 : E.toExtendedSurface.lagrangian = ⊥ := Subsingleton.elim _ _
    rw [h0, Submodule.map_bot, sup_bot_eq]
  · intro x y
    rw [hback, hback]
  · intro x y
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
    simp
  · intro x y
    rw [Subsingleton.elim y 0]
    simp
  · intro c hc
    refine ⟨c, hc, ?_⟩
    have h1 : (⟨e.symm ∘ Sum.inl, e.symm.continuous.comp continuous_inl⟩ : C(_, _)).comp c = c :=
      ContinuousMap.ext fun x => hsymm (c x)
    rw [h1]
  · intro c hc
    exact (IsEmpty.false (c ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩)).elim
  · intro j
    exact Or.inl ⟨j, fun t => he _⟩
  · intro i
    exact ⟨i, fun t => he _⟩
  · intro i
    exact (hb.false i).elim
  · intro j i h
    obtain ⟨t⟩ := nonempty_stdPLCircle
    exact congrArg Y.label (boundaryIndex_eq_of_param_eq (Sum.inl.inj ((he _).symm.trans (h t))))
  · intro j i
    exact (hb.false i).elim

/-- The morphism of a labelled extended surface to itself with the class of the identity and
framing `n`. -/
def shift (Y : LabeledExtendedSurface L) (n : ℤ) : Y.Hom Y where
  toExtendedMorphism := ⟨Quot.mk _ (Homeo.refl _), n⟩
  exists_preservesLabels := ⟨Homeo.refl _, rfl, fun i => ⟨i, fun _ => rfl, rfl⟩⟩

/-- The morphism `shift Y n` has framing `n`. -/
@[simp]
theorem shift_framing (Y : LabeledExtendedSurface L) (n : ℤ) :
    (shift Y n).toExtendedMorphism.framing = n :=
  rfl

/-- The mapping class of the morphism `shift Y n` is the class of the identity homeomorphism. -/
theorem shift_mappingClass (Y : LabeledExtendedSurface L) (n : ℤ) :
    (shift Y n).toExtendedMorphism.mappingClass = Quot.mk _ (Homeo.refl _) :=
  rfl

/-- A morphism of labelled extended surfaces has a homeomorphism of the carriers beneath it. -/
theorem nonempty_homeomorph_of_hom {Y₁ Y₂ : LabeledExtendedSurface L} (f : Y₁.Hom Y₂) :
    Nonempty (Y₁.toExtendedSurface.carrier ≃ₜ Y₂.toExtendedSurface.carrier) :=
  let ⟨h, _⟩ := f.exists_preservesLabels
  ⟨h.toHomeomorph⟩

variable [Finite L]

open Classical in
/-- The rank-one pre-modular functor twisted by the framing: the space of every labelled
extended surface is `ℂ`, a morphism of empty surfaces with framing `n` acts by `q ^ n`, and a
morphism of non-empty surfaces acts by the identity. -/
noncomputable def framingTwist (L : Type) [ModularFunctor.LabelSet L] [Finite L] (q : ℂˣ) :
    PreModularFunctor L where
  space _ := ModuleCat.of ℂ ℂ
  finiteDimensional _ := inferInstanceAs (FiniteDimensional ℂ ℂ)
  map {_ Y₂} f :=
    if IsEmpty Y₂.toExtendedSurface.carrier then
      LinearEquiv.smulOfUnit (q ^ f.toExtendedMorphism.framing)
    else LinearEquiv.refl ℂ _
  map_id f hf := by
    rw [hf]
    split_ifs
    · exact LinearEquiv.ext fun x => by
        show (q ^ (0 : ℤ) : ℂˣ) • x = x
        rw [zpow_zero, one_smul]
    · rfl
  map_comp {Y₁ Y₂ Y₃} f g h hh := by
    obtain ⟨e⟩ := nonempty_homeomorph_of_hom g
    by_cases h3 : IsEmpty Y₃.toExtendedSurface.carrier
    · have h2 : IsEmpty Y₂.toExtendedSurface.carrier := e.isEmpty
      have := subsingleton_realH1_of_isEmpty Y₃.toExtendedSurface.carrier
      rw [if_pos h3, if_pos h3, if_pos h2, hh]
      refine LinearEquiv.ext fun x => ?_
      simp only [ExtendedMorphism.comp, wallIndex_eq_zero_of_subsingleton, add_zero]
      show (q ^ (g.toExtendedMorphism.framing + f.toExtendedMorphism.framing) : ℂˣ) • x =
        (q ^ g.toExtendedMorphism.framing : ℂˣ) • ((q ^ f.toExtendedMorphism.framing : ℂˣ) • x)
      rw [zpow_add, mul_smul]
    · have h2 : ¬ IsEmpty Y₂.toExtendedSurface.carrier := fun h2 =>
        h3 (@Equiv.isEmpty _ _ e.symm.toEquiv h2)
      rw [if_neg h3, if_neg h3, if_neg h2]
      rfl

/-- On empty surfaces the framing twist acts by the power of `q` given by the framing. -/
theorem framingTwist_map_of_isEmpty (q : ℂˣ) {Y₁ Y₂ : LabeledExtendedSurface L}
    [h : IsEmpty Y₂.toExtendedSurface.carrier] (f : Y₁.Hom Y₂) :
    (framingTwist L q).map f = LinearEquiv.smulOfUnit (q ^ f.toExtendedMorphism.framing) :=
  if_pos h

/-- On non-empty surfaces the framing twist acts by the identity. -/
theorem framingTwist_map_of_nonempty (q : ℂˣ) {Y₁ Y₂ : LabeledExtendedSurface L}
    [h : Nonempty Y₂.toExtendedSurface.carrier] (f : Y₁.Hom Y₂) :
    (framingTwist L q).map f = LinearEquiv.refl ℂ _ :=
  if_neg (not_isEmpty_iff.2 h)

/-- A morphism with framing zero acts by the identity in the framing twist. -/
theorem framingTwist_map_of_framing_eq_zero (q : ℂˣ) {Y₁ Y₂ : LabeledExtendedSurface L}
    (f : Y₁.Hom Y₂) (hf : f.toExtendedMorphism.framing = 0) :
    (framingTwist L q).map f = LinearEquiv.refl ℂ _ := by
  by_cases h : IsEmpty Y₂.toExtendedSurface.carrier
  · rw [framingTwist_map_of_isEmpty, hf]
    exact LinearEquiv.ext fun x => by
      show (q ^ (0 : ℤ) : ℂˣ) • x = x
      rw [zpow_zero, one_smul]
  · exact if_neg h

/-- The canonical isomorphism `ℂ ≅ ℂ ⊗ ℂ`, `x ↦ 1 ⊗ x`, between the spaces of the framing
twist. -/
noncomputable def framingTwistIso (q : ℂˣ) (Y₁ Y₂ Z : LabeledExtendedSurface L) :
    (framingTwist L q).space Z ≃ₗ[ℂ]
      (framingTwist L q).space Y₁ ⊗[ℂ] (framingTwist L q).space Y₂ :=
  (TensorProduct.lid ℂ ℂ).symm

/-- The isomorphism `framingTwistIso q Y₁ Y₂ Z` sends `x` to `1 ⊗ x`. -/
theorem framingTwistIso_apply (q : ℂˣ) (Y₁ Y₂ Z : LabeledExtendedSurface L) (x : ℂ) :
    framingTwistIso q Y₁ Y₂ Z x = (1 : ℂ) ⊗ₜ[ℂ] x :=
  rfl

/-- The canonical isomorphisms `ℂ ≅ ℂ ⊗ ℂ` of the framing twist are associative. -/
theorem framingTwistIso_assoc (q : ℂˣ) (Y₁ Y₂ Y₃ Y₁₂ Y₂₃ W : LabeledExtendedSurface L)
    (x : (framingTwist L q).space W) :
    TensorProduct.assoc ℂ _ _ _
        (TensorProduct.map (framingTwistIso q Y₁ Y₂ Y₁₂).toLinearMap LinearMap.id
          (framingTwistIso q Y₁₂ Y₃ W x)) =
      TensorProduct.map LinearMap.id (framingTwistIso q Y₂ Y₃ Y₂₃).toLinearMap
        (framingTwistIso q Y₁ Y₂₃ W x) :=
  rfl

end PreModularFunctor
