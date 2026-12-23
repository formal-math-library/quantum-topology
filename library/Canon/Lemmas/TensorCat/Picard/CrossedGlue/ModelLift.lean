/-
The lift of a model of the gluing data of a realised lift.
-/
import Canon.Lemmas.TensorCat.GCentre.FusionAnchor
import Canon.Lemmas.TensorCat.GCentre.RelativeHalfBraiding
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CentralLift
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ModelCentral
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ModelExists
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ModelTwist

/-!
# Lifted extensions from realised lifts

The exchanges given by the twist of a realisation of `L` extend to all homogeneous objects of a
model and are compatible with its central structure, so the crossed extension of the model has
associated lift `L`.

* `TensorCat.LiftRealisation.twistIso`: the exchange on homogeneous objects.
* `TensorCat.LiftRealisation.liftCompat`: its compatibility with the central structure.
* `TensorCat.LiftRealisation.nonempty_liftedExtension`: a realisation with exact associativity
  isomorphisms gives an extension with lift `L`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal GradedExtension GradedExtension.CentralStructure
  ModuleGluingData.Model Grading.Crossing

universe w t

section Move

variable {A : Type*} [Category A] [MonoidalCategory A] {U₀ U M X N Y B B' D D' D'' : A}

/-- An exchange past a tensor product with a first factor moves along isomorphisms. -/
private theorem move_left (φ : U₀ ≅ U) (e : M ≅ X) {θ₀ : M ⊗ B ⟶ D ⊗ M} {θ : X ⊗ B ⟶ D ⊗ X}
    (h : e.hom ▷ B ≫ θ = θ₀ ≫ D ◁ e.hom) {s₀ : U₀ ⊗ D ⟶ D ⊗ U₀} {s : U ⊗ D ⟶ D ⊗ U}
    (hs : φ.hom ▷ D ≫ s = s₀ ≫ D ◁ φ.hom) :
    (φ.hom ⊗ₘ e.hom) ▷ B ≫ (α_ U X B).hom ≫ U ◁ θ ≫ (α_ U D X).inv ≫ s ▷ X ≫ (α_ D U X).hom =
      ((α_ U₀ M B).hom ≫ U₀ ◁ θ₀ ≫ (α_ U₀ D M).inv ≫ s₀ ▷ M ≫ (α_ D U₀ M).hom) ≫
        D ◁ (φ.hom ⊗ₘ e.hom) := by
  calc _ = 𝟙 _ ⊗≫ (φ.hom ▷ (M ⊗ B) ≫ U ◁ (e.hom ▷ B ≫ θ)) ⊗≫ s ▷ X ⊗≫ 𝟙 _ := by
        rw [MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ U₀ ◁ θ₀ ⊗≫ ((U₀ ⊗ D) ◁ e.hom ≫ (φ.hom ▷ D ≫ s) ▷ X) ⊗≫ 𝟙 _ := by
        rw [h, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ U₀ ◁ θ₀ ⊗≫ (φ.hom ▷ D ≫ s) ▷ M ⊗≫ (D ⊗ U) ◁ e.hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [hs, MonoidalCategory.tensorHom_def]; monoidal

/-- An exchange past a tensor product with a last factor moves along isomorphisms. -/
private theorem move_right (e : M ≅ X) (φ : U₀ ≅ U) {θ₀ : M ⊗ B ⟶ D ⊗ M} {θ : X ⊗ B ⟶ D ⊗ X}
    (h : e.hom ▷ B ≫ θ = θ₀ ≫ D ◁ e.hom) {s₀ : U₀ ⊗ B ⟶ B ⊗ U₀} {s : U ⊗ B ⟶ B ⊗ U}
    (hs : φ.hom ▷ B ≫ s = s₀ ≫ B ◁ φ.hom) :
    (e.hom ⊗ₘ φ.hom) ▷ B ≫ (α_ X U B).hom ≫ X ◁ s ≫ (α_ X B U).inv ≫ θ ▷ U ≫ (α_ D X U).hom =
      ((α_ M U₀ B).hom ≫ M ◁ s₀ ≫ (α_ M B U₀).inv ≫ θ₀ ▷ U₀ ≫ (α_ D M U₀).hom) ≫
        D ◁ (e.hom ⊗ₘ φ.hom) := by
  calc _ = 𝟙 _ ⊗≫ (e.hom ▷ (U₀ ⊗ B) ≫ X ◁ (φ.hom ▷ B ≫ s)) ⊗≫ θ ▷ U ⊗≫ 𝟙 _ := by
        rw [MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ s₀ ⊗≫ ((M ⊗ B) ◁ φ.hom ≫ (e.hom ▷ B ≫ θ) ▷ U) ⊗≫ 𝟙 _ := by
        rw [hs, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ s₀ ⊗≫ θ₀ ▷ U₀ ⊗≫ D ◁ (e.hom ▷ U₀ ≫ X ◁ φ.hom) := by
        rw [h, whisker_exchange]; monoidal
    _ = _ := by rw [← MonoidalCategory.tensorHom_def]; monoidal

/-- Two exchanges in a row move along an isomorphism. -/
private theorem move_tensor (e : M ≅ X) {θ₀ : M ⊗ B ⟶ D ⊗ M} {θ : X ⊗ B ⟶ D ⊗ X}
    (h : e.hom ▷ B ≫ θ = θ₀ ≫ D ◁ e.hom) {η₀ : M ⊗ B' ⟶ D' ⊗ M} {η : X ⊗ B' ⟶ D' ⊗ X}
    (h' : e.hom ▷ B' ≫ η = η₀ ≫ D' ◁ e.hom) (K : D ⊗ D' ⟶ D'') :
    e.hom ▷ (B ⊗ B') ≫ ((α_ X B B').inv ≫ θ ▷ B' ≫ (α_ D X B').hom ≫ D ◁ η ≫
        (α_ D D' X).inv) ≫ K ▷ X =
      (((α_ M B B').inv ≫ θ₀ ▷ B' ≫ (α_ D M B').hom ≫ D ◁ η₀ ≫ (α_ D D' M).inv) ≫ K ▷ M) ≫
        D'' ◁ e.hom := by
  calc _ = 𝟙 _ ⊗≫ (e.hom ▷ B ≫ θ) ▷ B' ⊗≫ D ◁ η ⊗≫ K ▷ X := by monoidal
    _ = 𝟙 _ ⊗≫ θ₀ ▷ B' ⊗≫ D ◁ (e.hom ▷ B' ≫ η) ⊗≫ K ▷ X := by rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ θ₀ ▷ B' ⊗≫ D ◁ η₀ ⊗≫ ((D ⊗ D') ◁ e.hom ≫ K ▷ X) := by rw [h']; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Exchanges of two factors move along isomorphisms. -/
private theorem move_pair (e : M ≅ X) (e' : N ≅ Y) {θ₀ : N ⊗ B ⟶ D ⊗ N} {θ : Y ⊗ B ⟶ D ⊗ Y}
    (h : e'.hom ▷ B ≫ θ = θ₀ ≫ D ◁ e'.hom) {η₀ : M ⊗ D ⟶ D' ⊗ M} {η : X ⊗ D ⟶ D' ⊗ X}
    (h' : e.hom ▷ D ≫ η = η₀ ≫ D' ◁ e.hom) (K : D' ⟶ D'') :
    (e.hom ⊗ₘ e'.hom) ▷ B ≫ (α_ X Y B).hom ≫ X ◁ θ ≫ (α_ X D Y).inv ≫ η ▷ Y ≫
        (α_ D' X Y).hom ≫ K ▷ (X ⊗ Y) =
      ((α_ M N B).hom ≫ M ◁ θ₀ ≫ (α_ M D N).inv ≫ η₀ ▷ N ≫ (α_ D' M N).hom ≫ K ▷ (M ⊗ N)) ≫
        D'' ◁ (e.hom ⊗ₘ e'.hom) := by
  calc _ = 𝟙 _ ⊗≫ (e.hom ▷ (N ⊗ B) ≫ X ◁ (e'.hom ▷ B ≫ θ)) ⊗≫ η ▷ Y ⊗≫ K ▷ (X ⊗ Y) := by
        rw [MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ θ₀ ⊗≫ ((M ⊗ D) ◁ e'.hom ≫ (e.hom ▷ D ≫ η) ▷ Y) ⊗≫ K ▷ (X ⊗ Y) := by
        rw [h, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ θ₀ ⊗≫ η₀ ▷ N ⊗≫
          (D' ◁ (e.hom ▷ N ≫ X ◁ e'.hom) ≫ K ▷ (X ⊗ Y)) := by
        rw [h', whisker_exchange]; monoidal
    _ = _ := by rw [← MonoidalCategory.tensorHom_def, whisker_exchange]; monoidal

end Move

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G]

/-- The inverse half-braiding of an object of `C` at an object of `C` is the braiding. -/
theorem GradedExtension.CentralStructure.σ_incl_inv {E : GradedExtension C G}
    (κ : E.CentralStructure) (b c : C.carrier) :
    ((κ.σ (E.incl.obj b)).β (E.incl.obj c) (E.ι.obj c).property).inv =
      μ E.incl c b ≫ E.incl.map (β_ c b).hom ≫ δ E.incl b c := by
  rw [← cancel_epi ((κ.σ (E.incl.obj b)).β (E.incl.obj c) (E.ι.obj c).property).hom,
    Iso.hom_inv_id, κ.braiding b c]
  simp only [Category.assoc]
  rw [Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Functor.Monoidal.μ_δ]

variable [IsSemisimple C.carrier]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

namespace LiftRealisation

variable {R : LiftRealisation L}
  {a : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m),
    BimodClass.AssocIso (R.product p) (R.product p') (R.product q) (R.product q')}
  {ha : ∀ {g h l n gh hl ln ghl hln m : G} (p₁ : g * h = gh) (p₂ : h * l = hl)
    (p₃ : l * n = ln) (p₄ : gh * l = ghl) (p₅ : g * hl = ghl) (p₆ : hl * n = hln)
    (p₇ : h * ln = hln) (p₈ : ghl * n = m) (p₉ : gh * ln = m) (p₁₀ : g * hln = m)
    (b₁ : (R.module g).revBimod.carrier) (b₂ : (R.module h).revBimod.carrier)
    (b₃ : (R.module l).revBimod.carrier) (b₄ : (R.module n).revBimod.carrier),
    ((a p₄ p₃ p₈ p₉).iso (((R.product p₁).functor.functor.obj b₁).obj b₂) b₃ b₄).hom ≫
        ((a p₁ p₇ p₉ p₁₀).iso b₁ b₂ (((R.product p₃).functor.functor.obj b₃).obj b₄)).hom =
      ((R.product p₈).functor.functor.map ((a p₁ p₂ p₄ p₅).iso b₁ b₂ b₃).hom).app b₄ ≫
        ((a p₅ p₆ p₈ p₁₀).iso b₁ (((R.product p₂).functor.functor.obj b₂).obj b₃) b₄).hom ≫
          ((R.product p₁₀).functor.functor.obj b₁).map ((a p₂ p₃ p₆ p₇).iso b₂ b₃ b₄).hom}
  (P : (R.gluingData a ha).Model)

/-- The isomorphism `X ⊗ ι b ≅ ι (L_g b) ⊗ X` for an object `X` of degree `g`. -/
def twistIso (g : G) (b : C.carrier) (X : P.extension.total.carrier)
    (hX : P.extension.grading.component g X) :
    X ⊗ P.extension.incl.obj b ≅ P.extension.incl.obj ((autFunctor L g).obj b) ⊗ X :=
  whiskerRightIso (P.isCover.exists_iso g X hX).choose_spec.some.symm _ ≪≫
    twistExchange P g b (P.isCover.exists_iso g X hX).choose ≪≫
      whiskerLeftIso _ (P.isCover.exists_iso g X hX).choose_spec.some

/-- A morphism from a value of the component carries the exchange there to the isomorphism. -/
theorem whiskerRight_twistIso (g : G) (b : C.carrier) {m : (R.module g).revBimod.carrier}
    {X : P.extension.total.carrier} (hX : P.extension.grading.component g X)
    (i : (P.compFunctor g).obj m ⟶ X) :
    i ▷ P.extension.incl.obj b ≫ (twistIso P g b X hX).hom =
      (twistExchange P g b m).hom ≫
        P.extension.incl.obj ((autFunctor L g).obj b) ◁ i := by
  have : (P.compFunctor g).Full := P.comp_full g
  obtain ⟨f, hf⟩ := (P.compFunctor g).map_surjective
    (i ≫ (P.isCover.exists_iso g X hX).choose_spec.some.inv)
  simp only [twistIso, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom]
  rw [← comp_whiskerRight_assoc, ← hf]
  erw [reassoc_of% twistExchange_naturality P g b f]
  erw [← MonoidalCategory.whiskerLeft_comp]
  rw [hf, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- It is natural. -/
theorem twistIso_naturality (g : G) (b : C.carrier) {X X' : P.extension.total.carrier}
    (hX : P.extension.grading.component g X) (hX' : P.extension.grading.component g X')
    (f : X ⟶ X') :
    f ▷ P.extension.incl.obj b ≫ (twistIso P g b X' hX').hom =
      (twistIso P g b X hX).hom ≫ P.extension.incl.obj ((autFunctor L g).obj b) ◁ f := by
  obtain ⟨m, ⟨e⟩⟩ := P.isCover.exists_iso g X hX
  rw [← cancel_epi (e.hom ▷ P.extension.incl.obj b)]
  erw [reassoc_of% whiskerRight_twistIso P g b hX e.hom]
  rw [← comp_whiskerRight_assoc, whiskerRight_twistIso P g b hX' (e.hom ≫ f),
    MonoidalCategory.whiskerLeft_comp]
  rfl

/-- It is natural in the object of `C`. -/
theorem twistIso_naturality_obj (g : G) {b b' : C.carrier} (f : b ⟶ b')
    (X : P.extension.total.carrier) (hX : P.extension.grading.component g X) :
    X ◁ P.extension.incl.map f ≫ (twistIso P g b' X hX).hom =
      (twistIso P g b X hX).hom ≫ P.extension.incl.map ((autFunctor L g).map f) ▷ X := by
  obtain ⟨m, ⟨e⟩⟩ := P.isCover.exists_iso g X hX
  rw [← cancel_epi (e.hom ▷ P.extension.incl.obj b), ← whisker_exchange_assoc,
    whiskerRight_twistIso P g b' hX e.hom]
  erw [reassoc_of% whiskerRight_twistIso P g b hX e.hom,
    reassoc_of% twistExchange_naturality_obj P g f m, whisker_exchange]
  rfl

/-- At `U ⊗ X`, with `U` in the trivial component. -/
theorem twistIso_tensor_left (g : G) (b : C.carrier) (U X : P.extension.total.carrier)
    (hU : P.extension.grading.component 1 U) (hX : P.extension.grading.component g X)
    (h : P.extension.grading.component g (U ⊗ X)) :
    (twistIso P g b (U ⊗ X) h).hom =
      (α_ U X (P.extension.incl.obj b)).hom ≫ U ◁ (twistIso P g b X hX).hom ≫
        (α_ U (P.extension.incl.obj ((autFunctor L g).obj b)) X).inv ≫
          ((P.central.σ (P.extension.incl.obj ((autFunctor L g).obj b))).β U hU).inv ▷ X ≫
            (α_ (P.extension.incl.obj ((autFunctor L g).obj b)) U X).hom := by
  obtain ⟨m, ⟨e⟩⟩ := P.isCover.exists_iso g X hX
  obtain ⟨c, ⟨φ⟩⟩ : ∃ c : C.carrier, Nonempty (P.extension.incl.obj c ≅ U) :=
    ⟨_, ⟨P.preimageIso U hU⟩⟩
  let j := leftLineator (P.comp g) c m ≫ (φ.hom ⊗ₘ e.hom)
  rw [← cancel_epi (j ▷ P.extension.incl.obj b), whiskerRight_twistIso P g b h j,
    MonoidalCategory.whiskerLeft_comp]
  refine Eq.trans ((congrArg (· ≫ _) (twistExchange_left P g b c m)).trans
    (Category.assoc _ _ _)).symm ?_
  have hσ := ((P.central.σ (P.extension.incl.obj ((autFunctor L g).obj b))).inv_naturality
    (P.extension.ι.obj c).property hU φ.hom).trans
      (congrArg (· ≫ _) (P.central.σ_incl_inv ((autFunctor L g).obj b) c))
  refine Eq.trans ?_ ((congrArg (· ≫ _) (comp_whiskerRight _ _ _)).trans
    (Category.assoc _ _ _)).symm
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (move_left φ e (whiskerRight_twistIso P g b hX e.hom) hσ).symm)

/-- At `X ⊗ U`, with `U` in the trivial component. -/
theorem twistIso_tensor_right (g : G) (b : C.carrier) (X U : P.extension.total.carrier)
    (hX : P.extension.grading.component g X) (hU : P.extension.grading.component 1 U)
    (h : P.extension.grading.component g (X ⊗ U)) :
    (twistIso P g b (X ⊗ U) h).hom =
      (α_ X U (P.extension.incl.obj b)).hom ≫
        X ◁ ((P.central.σ (P.extension.incl.obj b)).β U hU).inv ≫
          (α_ X (P.extension.incl.obj b) U).inv ≫ (twistIso P g b X hX).hom ▷ U ≫
            (α_ (P.extension.incl.obj ((autFunctor L g).obj b)) X U).hom := by
  obtain ⟨m, ⟨e⟩⟩ := P.isCover.exists_iso g X hX
  obtain ⟨c, ⟨φ⟩⟩ : ∃ c : C.carrier, Nonempty (P.extension.incl.obj c ≅ U) :=
    ⟨_, ⟨P.preimageIso U hU⟩⟩
  let j := rightLineator (P.comp g) m c ≫ (e.hom ⊗ₘ φ.hom)
  rw [← cancel_epi (j ▷ P.extension.incl.obj b), whiskerRight_twistIso P g b h j,
    MonoidalCategory.whiskerLeft_comp]
  have hσ := ((P.central.σ (P.extension.incl.obj b)).inv_naturality
    (P.extension.ι.obj c).property hU φ.hom).trans
      (congrArg (· ≫ _) (P.central.σ_incl_inv b c))
  refine Eq.trans ((congrArg (· ≫ _) (twistExchange_right P g b c m)).trans
    (Category.assoc _ _ _)).symm ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _) (comp_whiskerRight _ _ _)).trans
    (Category.assoc _ _ _)).symm
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (move_right e φ (whiskerRight_twistIso P g b hX e.hom) hσ).symm)

/-- It is monoidal in the object of `C`. -/
theorem twistIso_monoidal (g : G) (b b' : C.carrier) (X : P.extension.total.carrier)
    (hX : P.extension.grading.component g X) :
    (tensorE (twistIso P g b X hX) (twistIso P g b' X hX)).hom ≫ inclAutμ L g b b' ▷ X =
      X ◁ μ P.extension.incl b b' ≫ (twistIso P g (b ⊗ b') X hX).hom := by
  obtain ⟨m, ⟨e⟩⟩ := P.isCover.exists_iso g X hX
  rw [← cancel_epi (e.hom ▷ (P.extension.incl.obj b ⊗ P.extension.incl.obj b')),
    ← whisker_exchange_assoc, whiskerRight_twistIso P g (b ⊗ b') hX e.hom]
  refine Eq.trans ?_ ((congrArg (· ≫ _) (twistExchange_monoidal P g b b' m)).trans
    (Category.assoc _ _ _))
  erw [move_tensor e (whiskerRight_twistIso P g b hX e.hom) (whiskerRight_twistIso P g b' hX e.hom)]

/-- It is multiplicative. -/
theorem twistIso_multiplicative (g h : G) (b : C.carrier) (X Y : P.extension.total.carrier)
    (hX : P.extension.grading.component g X) (hY : P.extension.grading.component h Y)
    (hXY : P.extension.grading.component (g * h) (X ⊗ Y)) :
    (α_ X Y (P.extension.incl.obj b)).hom ≫ X ◁ (twistIso P h b Y hY).hom ≫
        (α_ X (P.extension.incl.obj ((autFunctor L h).obj b)) Y).inv ≫
          (twistIso P g ((autFunctor L h).obj b) X hX).hom ▷ Y ≫
            (α_ (P.extension.incl.obj ((autFunctor L g).obj ((autFunctor L h).obj b))) X Y).hom ≫
              P.extension.incl.map (autTensorator L (rfl : g * h = g * h) b) ▷ (X ⊗ Y) =
      (twistIso P (g * h) b (X ⊗ Y) hXY).hom := by
  obtain ⟨m, ⟨e⟩⟩ := P.isCover.exists_iso g X hX
  obtain ⟨n, ⟨e'⟩⟩ := P.isCover.exists_iso h Y hY
  let j := ((P.comparison (rfl : g * h = g * h)).iso m n).hom ≫ (e.hom ⊗ₘ e'.hom)
  rw [← cancel_epi (j ▷ P.extension.incl.obj b), whiskerRight_twistIso P (g * h) b hXY j,
    MonoidalCategory.whiskerLeft_comp]
  refine Eq.trans ?_ ((congrArg (· ≫ _) (twistExchange_comparison P rfl b m n)).trans
    (Category.assoc _ _ _))
  rw [comp_whiskerRight, Category.assoc]
  erw [move_pair e e' (whiskerRight_twistIso P h b hY e'.hom)
    (whiskerRight_twistIso P g ((autFunctor L h).obj b) hX e.hom)]
  repeat erw [Category.assoc]

/-- The exchanges are compatible with the central structure. -/
def liftCompat : P.central.LiftCompat L where
  iso := twistIso P
  natural g b {_ _} hX hX' f := twistIso_naturality P g b hX hX' f
  natural_obj g {_ _} f X hX := twistIso_naturality_obj P g f X hX
  tensor_right := twistIso_tensor_right P
  tensor_left := twistIso_tensor_left P
  monoidal := twistIso_monoidal P
  multiplicative := twistIso_multiplicative P

/-- **A realisation with exact associativity isomorphisms gives an extension with lift `L`.** -/
theorem nonempty_liftedExtension [IsAlgClosed k] [Finite G] (hC : IsFusion k C.carrier)
    (R : LiftRealisation L)
    (a : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m),
      BimodClass.AssocIso (R.product p) (R.product p') (R.product q) (R.product q'))
    (ha : ∀ {g h l n gh hl ln ghl hln m : G} (p₁ : g * h = gh) (p₂ : h * l = hl)
      (p₃ : l * n = ln) (p₄ : gh * l = ghl) (p₅ : g * hl = ghl) (p₆ : hl * n = hln)
      (p₇ : h * ln = hln) (p₈ : ghl * n = m) (p₉ : gh * ln = m) (p₁₀ : g * hln = m)
      (b₁ : (R.module g).revBimod.carrier) (b₂ : (R.module h).revBimod.carrier)
      (b₃ : (R.module l).revBimod.carrier) (b₄ : (R.module n).revBimod.carrier),
      ((a p₄ p₃ p₈ p₉).iso (((R.product p₁).functor.functor.obj b₁).obj b₂) b₃ b₄).hom ≫
          ((a p₁ p₇ p₉ p₁₀).iso b₁ b₂ (((R.product p₃).functor.functor.obj b₃).obj b₄)).hom =
        ((R.product p₈).functor.functor.map ((a p₁ p₂ p₄ p₅).iso b₁ b₂ b₃).hom).app b₄ ≫
          ((a p₅ p₆ p₈ p₁₀).iso b₁ (((R.product p₂).functor.functor.obj b₂).obj b₃) b₄).hom ≫
            ((R.product p₁₀).functor.functor.obj b₁).map ((a p₂ p₃ p₆ p₇).iso b₂ b₃ b₄).hom) :
    Nonempty (LiftedExtension L) := by
  obtain ⟨P⟩ := (R.gluingData a ha).nonempty_model hC
  have := P.extension.isFusion
  obtain ⟨anchor⟩ := P.extension.grading.nonempty_anchor_of_isFaithful (k := k)
    P.extension.isFaithful
  have := IsFusion.isIdempotentComplete k (C := P.extension.total.carrier)
  exact ⟨(liftCompat P).liftedExtension anchor⟩

end LiftRealisation

end TensorCat

end
