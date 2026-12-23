/-
Free realisations in a ribbon category, written out.
-/
import Canon.Lemmas.AbelianCocycle.EilenbergMacLane
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.ModifiedTrace.BraidClosure
import Canon.Lemmas.FurtherNotions.InvertibleObject
import Canon.Lemmas.FurtherNotions.TwistTrace
import Canon.Lemmas.QuantumGroup.UnrolledPeriodic
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.Lemmas.TensorCat.PointedBraided.Classification
import Canon.RelativeModular.CentralRealization

/-!
# Free realisations in a ribbon category

The objects of a ribbon category are in its centre by the braiding.  There the notion of a free
realisation is the source's, with all its conditions written out: the isomorphisms that stand for
equalities of objects are coherent, the dimensions are `1`, the double braidings and the twists of
the ribbon category are identities, and the group acts freely.

That the isomorphisms are coherent need not be asked.  The objects are braided trivially with
themselves, since their dimensions are `1` and their twists are trivial, and an abelian 3-cocycle
with trivial diagonal is a coboundary.

## Main results

* `RelativeModular.isCentralRealization_ofBraided_iff_exists`: the conditions, for every group.
* `RelativeModular.isCentralRealization_ofBraided_iff_nonempty`: the same with any isomorphisms.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe v u

namespace RelativeModular

/-- Objects indexed by an additive monoid are the values of a monoidal functor exactly when there
are coherent isomorphisms `𝟙 ≅ σ 0` and `σ s ⊗ σ t ≅ σ (s + t)`. -/
theorem nonempty_monoidal_functor_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {Z : Type*} [AddMonoid Z] {σ : Z → C} :
    Nonempty (Discrete.functor σ).Monoidal ↔
      ∃ (e : 𝟙_ C ≅ σ 0) (m : ∀ s t, σ s ⊗ σ t ≅ σ (s + t)),
        (∀ r s t, (m r s).hom ▷ σ t ≫ (m (r + s) t).hom ≫ eqToHom (congrArg σ (add_assoc r s t)) =
          (α_ (σ r) (σ s) (σ t)).hom ≫ σ r ◁ (m s t).hom ≫ (m r (s + t)).hom) ∧
        (∀ t, (λ_ (σ t)).hom = e.hom ▷ σ t ≫ (m 0 t).hom ≫ eqToHom (congrArg σ (zero_add t))) ∧
        ∀ t, (ρ_ (σ t)).hom = σ t ◁ e.hom ≫ (m t 0).hom ≫ eqToHom (congrArg σ (add_zero t)) := by
  refine ⟨fun ⟨_⟩ => ⟨Functor.Monoidal.εIso (Discrete.functor σ),
    fun s t => Functor.Monoidal.μIso (Discrete.functor σ) ⟨s⟩ ⟨t⟩, fun r s t => ?_, fun t => ?_,
      fun t => ?_⟩, fun ⟨e, m, h1, h2, h3⟩ => Discrete.nonempty_monoidal_functor σ e m h1 h2 h3⟩
  · have h := Functor.LaxMonoidal.associativity (Discrete.functor σ) (⟨r⟩ : Discrete Z) ⟨s⟩ ⟨t⟩
    rwa [Discrete.functor_map_eq_eqToHom] at h
  · have h := Functor.LaxMonoidal.left_unitality (Discrete.functor σ) (⟨t⟩ : Discrete Z)
    rwa [Discrete.functor_map_eq_eqToHom] at h
  · have h := Functor.LaxMonoidal.right_unitality (Discrete.functor σ) (⟨t⟩ : Discrete Z)
    rwa [Discrete.functor_map_eq_eqToHom] at h

/-- **Free realisations in a ribbon category.**  The objects `ε t` of a ribbon category with the
twist `θ` are a free realisation of the group `Z`, in the centre by the braiding, exactly when there
are coherent isomorphisms `𝟙 ≅ ε 0` and `ε s ⊗ ε t ≅ ε (s + t)`, the dimension of `ε t` is `1`, the
double braidings and the twists are identities, and `ε t ⊗ V` is not isomorphic to `V` for `t ≠ 0`
and `V` not zero. -/
theorem isCentralRealization_ofBraided_iff_exists {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsRibbon θ) {Z : Type*} [AddCommGroup Z] {ε : Z → C} :
    @IsCentralRealization C _ _ _ (twistPivotal θ hθ.1) Z _
        (fun t => (Center.ofBraided C).obj (ε t)) ↔
      (∃ (e : 𝟙_ C ≅ ε 0) (m : ∀ s t, ε s ⊗ ε t ≅ ε (s + t)),
        (∀ r s t, (m r s).hom ▷ ε t ≫ (m (r + s) t).hom ≫ eqToHom (congrArg ε (add_assoc r s t)) =
          (α_ (ε r) (ε s) (ε t)).hom ≫ ε r ◁ (m s t).hom ≫ (m r (s + t)).hom) ∧
        (∀ t, (λ_ (ε t)).hom = e.hom ▷ ε t ≫ (m 0 t).hom ≫ eqToHom (congrArg ε (zero_add t))) ∧
        ∀ t, (ρ_ (ε t)).hom = ε t ◁ e.hom ≫ (m t 0).hom ≫ eqToHom (congrArg ε (add_zero t))) ∧
      (∀ t, ribbonDim θ (ε t) = 𝟙 (𝟙_ C)) ∧
      (∀ s t, (β_ (ε s) (ε t)).hom ≫ (β_ (ε t) (ε s)).hom = 𝟙 (ε s ⊗ ε t)) ∧
      (∀ t, θ.hom.app (ε t) = 𝟙 (ε t)) ∧
      ∀ t, t ≠ 0 → ∀ V : C, ¬IsZero V → IsEmpty (ε t ⊗ V ≅ V) := by
  let _ := twistPivotal θ hθ.1
  rw [← nonempty_monoidal_functor_iff]
  constructor
  · intro h
    obtain ⟨_⟩ := h.monoidal
    exact ⟨⟨.transport (F := Discrete.functor (fun t => (Center.ofBraided C).obj (ε t)) ⋙
        Center.forget C) (Discrete.natIso fun _ => Iso.refl _)⟩,
      fun t => (IsRibbon.dim_twistPivotal hθ _).symm.trans (h.dim_eq t),
      fun s t => congrArg (·.f) (h.braiding_braiding s t),
      fun t => (FurtherNotions.partialTracePlus_braiding hθ _).symm.trans (h.twist_eq t),
      h.isEmpty_iso⟩
  · rintro ⟨⟨_⟩, hdim, hβ, htw, hfree⟩
    exact {
      monoidal := ⟨.transport (F := Discrete.functor ε ⋙ Center.ofBraided C)
        (Discrete.natIso fun _ => Iso.refl _)⟩
      dim_eq := fun t => (IsRibbon.dim_twistPivotal hθ _).trans (hdim t)
      braiding_braiding := fun s t => Center.ext _ _ (hβ s t)
      twist_eq := fun t => (FurtherNotions.partialTracePlus_braiding hθ _).trans (htw t)
      isEmpty_iso := hfree }

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- An invertible object with trivial twist and dimension `1` is braided trivially with itself. -/
theorem braiding_self_eq_id {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) (htw : θ.hom.app X = 𝟙 X)
    (hdim : ribbonDim θ X = 𝟙 (𝟙_ C)) : (β_ X X).hom = 𝟙 (X ⊗ X) := by
  have := FurtherNotions.isEquivalence_tensorRight e (β_ _ _ ≪≫ e)
  obtain ⟨g, hg⟩ := (tensorRight X).map_surjective (β_ X X).hom
  change g ▷ X = _ at hg
  have h1 : η_ X (Xᘁ : C) ≫ ModifiedTrace.twistedEvaluation θ X = 𝟙 (𝟙_ C) := by
    rw [← hdim, ribbonDim, ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp]
    rfl
  have h2 := FurtherNotions.rightPartialTrace_braiding θ X
  rw [htw, ← hg, ← Category.comp_id (g ▷ _),
    ModifiedTrace.rightPartialTrace_whiskerRight_comp, ModifiedTrace.rightPartialTrace_id_eq_loop,
    h1, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id] at h2
  rw [← hg, h2, id_whiskerRight]

/-- **Coherence is automatic.**  In a linear ribbon category with finite direct sums, in which the
endomorphisms of the unit object are the scalars, objects `ε t` of dimension `1` with trivial twists
and `ε 0 ≅ 𝟙` and `ε s ⊗ ε t ≅ ε (s + t)` are the values of a monoidal functor: the isomorphisms can
be chosen to be coherent. -/
theorem nonempty_monoidal_functor_of_nonempty_iso {k : Type*} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
    (h1 : ModifiedTrace.IsSimple k (𝟙_ C)) {Z : Type*} [AddCommGroup Z] {ε : Z → C}
    (h0 : Nonempty (𝟙_ C ≅ ε 0)) (hm : ∀ s t, Nonempty (ε s ⊗ ε t ≅ ε (s + t)))
    (hdim : ∀ t, ribbonDim θ (ε t) = 𝟙 (𝟙_ C)) (htw : ∀ t, θ.hom.app (ε t) = 𝟙 (ε t)) :
    Nonempty (Discrete.functor ε).Monoidal := by
  obtain ⟨e⟩ := h0
  have hinv (t : Z) : Nonempty (ε t ⊗ ε (-t) ≅ 𝟙_ C) :=
    ⟨(hm t (-t)).some ≪≫ eqToIso (congrArg ε (add_neg_cancel t)) ≪≫ e.symm⟩
  have hs (t : Z) : ModifiedTrace.IsSimple k (ε t) :=
    (h1.tensor_of_iso k (β_ _ _ ≪≫ (hinv t).some) (hinv t).some).of_iso (ρ_ _)
  let P : PointedCenter.GroupFamily k C (Multiplicative Z) :=
    { obj := fun a => ε a.toAdd
      mulIso := fun a b => (hm a.toAdd b.toAdd).some
      unitIso := e
      exists_smul := fun a f => ((hs a.toAdd).2 f).imp fun _ h => h.symm
      id_ne_zero := fun a h => one_ne_zero ((hs a.toAdd).1 (by simp [h]) : (1 : k) = 0) }
  -- the braiding scalars
  have hc : ∀ a b, ∃ r : kˣ, (β_ (P.obj a) (P.obj b)).hom ≫ (P.mulIso b a).hom =
      (r : k) • ((P.mulIso a b).hom ≫ P.eqHom (a * b) (b * a)) := fun a b => by
    obtain ⟨r, hr⟩ := P.exists_units_smul_iso (P.eqIso (mul_comm a b))
      ((P.mulIso a b).symm ≪≫ β_ (P.obj a) (P.obj b) ≪≫ P.mulIso b a)
    refine ⟨r, ?_⟩
    have h := congrArg (fun f => (P.mulIso a b).hom ≫ f) hr
    simpa [P.eqIso_hom] using h
  choose c hc using hc
  have hζ : groupCohomology.IsAbelianMulCocycle₃ P.cocycle.1 c := by
    let B : BraidedCategory (VecG k P.cocycle) :=
      BraidedCategory.ofFaithful P.vecFunctor (VecG.braidingIso c) fun X Y =>
        P.tensorator_comp_matHom_braiding c hc X.deg Y.deg
    exact VecG.isAbelianMulCocycle₃_of_braiding c fun _ _ => rfl
  have hd (a : Multiplicative Z) : c a a = 1 := by
    have h := hc a a
    rw [braiding_self_eq_id (hinv a.toAdd).some (htw _) (hdim _), Category.id_comp, P.eqHom_self,
      Category.comp_id] at h
    have h' : (1 : k) • (P.mulIso a a).hom = (c a a : k) • (P.mulIso a a).hom := by rwa [one_smul]
    have h2 := congrArg ((P.mulIso a a).inv ≫ ·) h'
    simp only [Linear.comp_smul, Iso.inv_hom_id] at h2
    exact Units.ext (P.smul_id_injective _ h2).symm
  -- the coboundary makes the isomorphisms associative
  obtain ⟨κ, hκ, -⟩ := hζ.exists_coboundary_of_diag_eq_one hd
  let Q := P.rescale fun a b => (κ a b)⁻¹
  have hQ (a b d : Multiplicative Z) : Q.ω a b d = 1 := by
    rw [P.rescale_ω, show P.ω a b d = _ from hκ a b d]
    refine Units.ext ?_
    simp only [inv_inv, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_one]
    field_simp
  let u : kˣ := Q.unitScalar
  refine Discrete.nonempty_monoidal_functor ε
    { hom := (u : k) • e.hom
      inv := ((u⁻¹ : kˣ) : k) • e.inv
      hom_inv_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul]
      inv_hom_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul] }
    (fun s t => Q.mulIso (.ofAdd s) (.ofAdd t)) (fun r s t => ?_) (fun t => ?_) fun t => ?_
  · have h := Q.associator_comp_mulIso (.ofAdd r) (.ofAdd s) (.ofAdd t)
    rw [hQ, Units.val_one, one_smul, Q.eqHom_of_eq (mul_assoc _ _ _)] at h
    exact h.symm
  · have h := Q.unitIso_whiskerRight_comp_mulIso (.ofAdd t)
    rw [hQ, mul_one (Q.unitScalar⁻¹), Q.eqHom_of_eq (one_mul _)] at h
    have h2 := congrArg ((u : k) • ·) h
    simp only [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul, u] at h2
    refine h2.symm.trans ?_
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
    rfl
  · have h := Q.whiskerLeft_unitIso_comp_mulIso (.ofAdd t)
    rw [hQ, inv_one, mul_one (Q.unitScalar⁻¹), Q.eqHom_of_eq (mul_one _)] at h
    have h2 := congrArg ((u : k) • ·) h
    simp only [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul, u] at h2
    refine h2.symm.trans ?_
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
    rfl

/-- **Free realisations in a linear ribbon category**, by any isomorphisms.  In a linear ribbon
category with finite direct sums, in which the endomorphisms of the unit object are the scalars, the
objects `ε t` are a free realisation of the group `Z`, in the centre by the braiding, exactly when
`ε 0` is isomorphic to `𝟙` and `ε s ⊗ ε t` to `ε (s + t)`, the dimension of `ε t` is `1`, the double
braidings and the twists are identities, and `ε t ⊗ V` is not isomorphic to `V` for `t ≠ 0` and `V`
not zero.  So an equality of objects may be read as any isomorphism. -/
theorem isCentralRealization_ofBraided_iff_nonempty {k : Type*} [Field k] [Preadditive C]
    [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
    (h1 : ModifiedTrace.IsSimple k (𝟙_ C)) (hθ : IsRibbon θ) {Z : Type*} [AddCommGroup Z]
    {ε : Z → C} :
    @IsCentralRealization C _ _ _ (twistPivotal θ hθ.1) Z _
        (fun t => (Center.ofBraided C).obj (ε t)) ↔
      Nonempty (𝟙_ C ≅ ε 0) ∧ (∀ s t, Nonempty (ε s ⊗ ε t ≅ ε (s + t))) ∧
      (∀ t, ribbonDim θ (ε t) = 𝟙 (𝟙_ C)) ∧
      (∀ s t, (β_ (ε s) (ε t)).hom ≫ (β_ (ε t) (ε s)).hom = 𝟙 (ε s ⊗ ε t)) ∧
      (∀ t, θ.hom.app (ε t) = 𝟙 (ε t)) ∧
      ∀ t, t ≠ 0 → ∀ V : C, ¬IsZero V → IsEmpty (ε t ⊗ V ≅ V) := by
  rw [isCentralRealization_ofBraided_iff_exists hθ]
  refine ⟨fun ⟨⟨e, m, _⟩, h⟩ => ⟨⟨e⟩, fun s t => ⟨m s t⟩, h⟩, fun ⟨h0, hm, h⟩ => ⟨?_, h⟩⟩
  exact nonempty_monoidal_functor_iff.1
    (nonempty_monoidal_functor_of_nonempty_iso h1 h0 hm h.1 h.2.2.1)

end Coherence

end RelativeModular
