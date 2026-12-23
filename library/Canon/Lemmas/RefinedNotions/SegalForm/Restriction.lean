/-
The restriction of a monoidal homomorphism along a Segal form of its source.
-/
import Canon.Lemmas.RefinedNotions.SegalForm.ImageTriangle
import Canon.Lemmas.RefinedNotions.SegalForm.Transport
import Canon.Lemmas.StatementNotions.SegalTricategory.Algebraic

/-!
# Monoidal homomorphisms restricted to a Segal form of the source

A Segal form of a monoidal bicategory `C` is a Segal diagram `D` with a triequivalence `E` from `D`
to `C`.  Homomorphism data `K` from `C` to `C'` restrict to `D`: each arrow of a string goes to the
value of `K` at its value under `E`, and the comparisons and cells of `K` are pasted with those of
`E`.  The axioms (HTA1) and (HTA2) of trifunctors hold for the restriction if and only if `K`
satisfies those of monoidal homomorphisms.

## Main definitions

* `RefinedNotions.SegalForm.restrictHom`, `restrictComp`, `restrictId`: the values of the arrows of a
  string and the comparisons of composites and identities.
* `RefinedNotions.SegalForm.restrictAssoc`, `restrictLeft`, `restrictRight`: the associativity and unit
  cells.

## Main results

* `RefinedNotions.SegalForm.IsEssSurjAt.hta1_iff`, `RefinedNotions.SegalForm.IsEssSurjAt.hta2_iff`: the
  axioms agree if all objects of `C` are values of `E`.
* `RefinedNotions.SegalForm.hta1_iff`, `RefinedNotions.SegalForm.hta2_iff`: the axioms agree for a Segal
  form.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ w v u u₀ uO

noncomputable section

open CategoryTheory Bicategory Opposite CobordismLurie StatementNotions
open AlgebraicTricategory hiding pasteNat idNat
open StatementNotions.Trifunctor StatementNotions.SegalTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {C : MonoidalBicategory M} {C' : MonoidalBicategory M'}
  (K : MonoidalHomomorphismData C.tensorUnit C'.tensorUnit)

section Composite

variable {A : Type u₃} [Bicategory.{w₃, v₃} A] (F G : A ⥤ᵖ M)

/-- The tensor product of two composites with `K`. -/
theorem diag_comp_prod_comp_tensor :
    (diag A).toPseudofunctor.comp (((F.comp K.toPseudofunctor).prod
        (G.comp K.toPseudofunctor)).comp C'.tensor) =
      (pairing F G).comp ((K.toPseudofunctor.prod K.toPseudofunctor).comp C'.tensor) :=
  calc
    _ = (pairing (F.comp K.toPseudofunctor) (G.comp K.toPseudofunctor)).comp C'.tensor :=
      comp_assoc _ _ _
    _ = ((pairing F G).comp (K.toPseudofunctor.prod K.toPseudofunctor)).comp C'.tensor :=
      congrArg (Pseudofunctor.comp · C'.tensor)
        (pairing_comp_prodMap F G K.toPseudofunctor K.toPseudofunctor).symm
    _ = _ := (comp_assoc _ _ _).symm

/-- The tensor product of two pseudofunctors, followed by `K`. -/
theorem pairing_comp_tensor_comp :
    (pairing F G).comp (C.tensor.comp K.toPseudofunctor) =
      ((diag A).toPseudofunctor.comp ((F.prod G).comp C.tensor)).comp K.toPseudofunctor :=
  calc
    _ = (diag A).toPseudofunctor.comp ((F.prod G).comp (C.tensor.comp K.toPseudofunctor)) :=
      (comp_assoc _ _ _).symm
    _ = (diag A).toPseudofunctor.comp (((F.prod G).comp C.tensor).comp K.toPseudofunctor) :=
      congrArg _ (comp_assoc (F.prod G) C.tensor K.toPseudofunctor)
    _ = _ := comp_assoc _ _ _

variable {F G} {H : A ⥤ᵖ M} (σ : (diag A).toPseudofunctor.comp ((F.prod G).comp C.tensor) ⟶ H)

/-- A comparison of composites followed by `K`. -/
def imageComposite :
    (diag A).toPseudofunctor.comp (((F.comp K.toPseudofunctor).prod
        (G.comp K.toPseudofunctor)).comp C'.tensor) ⟶ H.comp K.toPseudofunctor :=
  .ofEq (diag_comp_prod_comp_tensor K F G)
    (K.χ.hom.preWhisker (pairing F G) ≫ .ofEq (pairing_comp_tensor_comp K F G)
      (σ.postWhisker K.toPseudofunctor) (fun X => K.map (σ.app X))
      (fun f => (σ.postWhisker K.toPseudofunctor).naturality f) .rfl .rfl)
    (fun X => mul K (σ.app X)) _ .rfl .rfl

end Composite

section Identity

/-- The square of a 1-cell to the value of an object, at an identity. -/
def constantNat {x : M'} {X : M} (j : x ⟶ K.obj X) : 𝟙 x ≫ j ≅ j ≫ K.map (𝟙 X) :=
  λ_ j ≪≫ (ρ_ j).symm ≪≫ whiskerLeftIso j (K.mapId X).symm

theorem constantNat_naturality {x : M'} {X : M} (j : x ⟶ K.obj X) :
    𝟙 (𝟙 x) ▷ j ≫ (constantNat K j).hom = (constantNat K j).hom ≫ j ◁ K.map₂ (𝟙 (𝟙 X)) := by
  simp

theorem constantNat_id {x : M'} {X : M} (j : x ⟶ K.obj X) :
    (constantNat K j).hom ≫ j ◁ (K.map₂ (𝟙 (𝟙 X)) ≫ (K.mapId X).hom) =
      𝟙 (𝟙 x) ▷ j ≫ (λ_ j).hom ≫ (ρ_ j).inv := by
  simp [constantNat]

theorem constantNat_comp {x : M'} {X : M} (j : x ⟶ K.obj X) :
    (constantNat K j).hom ≫ j ◁ (K.map₂ (ρ_ (𝟙 X)).inv ≫ (K.mapComp (𝟙 X) (𝟙 X)).hom) =
      (ρ_ (𝟙 x)).inv ▷ j ≫ (α_ (𝟙 x) (𝟙 x) j).hom ≫ 𝟙 x ◁ (constantNat K j).hom ≫
        (α_ (𝟙 x) j (K.map (𝟙 X))).inv ≫ (constantNat K j).hom ▷ K.map (𝟙 X) ≫
        (α_ j (K.map (𝟙 X)) (K.map (𝟙 X))).hom := by
  have h : K.map₂ (ρ_ (𝟙 X)).inv ≫ (K.mapComp (𝟙 X) (𝟙 X)).hom =
      (λ_ (K.map (𝟙 X))).inv ≫ (K.mapId X).inv ▷ K.map (𝟙 X) := by
    rw [← unitors_inv_equal, Pseudofunctor.mapComp_id_left_hom, ← K.map₂_comp_assoc,
      Iso.inv_hom_id, K.map₂_id, Category.id_comp]
  rw [h]
  simp only [constantNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  bicategory

/-- A 1-cell to the value of an object, as a transformation of constant pseudofunctors. -/
def constantTrans {x : M'} {X : M} (j : x ⟶ K.obj X) :
    Pseudofunctor.constPt x ⟶ (Pseudofunctor.constPt X).comp K.toPseudofunctor where
  app _ := j
  naturality _ := constantNat K j
  naturality_naturality _ := constantNat_naturality K j
  naturality_id _ := constantNat_id K j
  naturality_comp _ _ := constantNat_comp K j

variable {A : Type u₃} [Bicategory.{w₃, v₃} A] {H : A ⥤ᵖ M}
  (R : A ⥤ᵖ LocallyDiscrete (Discrete PUnit.{1}))
  (σ : R.comp (Pseudofunctor.constPt C.tensorUnit.unit) ⟶ H)

/-- A comparison of identities followed by `K`. -/
def imageIdentity : R.comp (Pseudofunctor.constPt C'.tensorUnit.unit) ⟶ H.comp K.toPseudofunctor :=
  (constantTrans K K.ι.hom).preWhisker R ≫ .ofEq (comp_assoc _ _ _)
    (σ.postWhisker K.toPseudofunctor) (fun X => K.map (σ.app X))
    (fun f => (σ.postWhisker K.toPseudofunctor).naturality f) .rfl .rfl

end Identity

section Data

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}} {ι : Type u₀}
  (E : Trifunctor D (indiscreteTricategory ι C)) (s : LabelledSimplex O)

variable (C') in
/-- The values of objects under `E`. -/
def restrictObj (a : O) : (indiscreteTricategory ι C').Obj :=
  (E.obj a : ι)

/-- The values of the arrows of a string under `E`, followed by `K`. -/
def restrictHom {i j : Fin (s.len + 1)} (ij : i ≤ j) : D.obj (op s) ⥤ᵖ
    (indiscreteTricategory ι C').Hom (restrictObj C' E (s.vert i)) (restrictObj C' E (s.vert j)) :=
  (show D.obj (op s) ⥤ᵖ M from E.hom s ij).comp K.toPseudofunctor

/-- The comparison of composites, of `K` and of `E`. -/
def restrictComp {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    Bicategory.Equivalence (tensor (restrictHom K E s ij) (restrictHom K E s jk))
      (restrictHom K E s (ij.trans jk)) :=
  equivalenceOf (imageComposite K (E.χ s ij jk).hom)
    (Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun τ =>
      (isEquivalence_hom_app K.χ _).comp (SymBicatGeneral.isEquivalence_pseudofunctor_map _
        (isEquivalence_hom_app (E.χ s ij jk) τ)))

/-- The comparison of identities, of `K` and of `E`. -/
def restrictId (i : Fin (s.len + 1)) :
    Bicategory.Equivalence (identity _ (restrictObj C' E (s.vert i)))
      (restrictHom K E s (le_refl i)) :=
  equivalenceOf (imageIdentity K _ (E.ι s i).hom)
    (Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun τ =>
      .comp (f := K.ι.hom) ⟨K.ι.inv, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩
        (SymBicatGeneral.isEquivalence_pseudofunctor_map _ (isEquivalence_hom_app (E.ι s i) τ)))

/-- The associativity cells, of `K` and of `E`. -/
def restrictAssoc {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
    (τ : D.obj (op s)) : AssocCell ((restrictComp K E s ij jk).hom.app τ)
      ((restrictComp K E s (ij.trans jk) kl).hom.app τ) ((restrictComp K E s jk kl).hom.app τ)
      ((restrictComp K E s ij (jk.trans kl)).hom.app τ) :=
  imageAssoc K (E.ω s ij jk kl τ)

/-- (HTA1) for the restriction at a string is (HTA1) of `K` at the values of its arrows. -/
theorem hta1_restrict_iff {i j k l m : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
    (lm : l ≤ m) (τ : D.obj (op s)) :
    hta1Left (restrictAssoc K E s ij jk kl τ) (restrictAssoc K E s ij (jk.trans kl) lm τ)
          (restrictAssoc K E s jk kl lm τ) =
        hta1Right (restrictAssoc K E s ij jk (kl.trans lm) τ)
          (restrictAssoc K E s (ij.trans jk) kl lm τ) (Iso.refl _) ↔
      K.hta1Left C'.pentagonator ((E.hom s ij).obj τ) ((E.hom s jk).obj τ) ((E.hom s kl).obj τ)
          ((E.hom s lm).obj τ) =
        K.hta1Right C.pentagonator ((E.hom s ij).obj τ) ((E.hom s jk).obj τ) ((E.hom s kl).obj τ)
          ((E.hom s lm).obj τ) :=
  hta1_image_iff K (x₁ := (E.hom s ij).obj τ) (x₂ := (E.hom s jk).obj τ)
    (x₃ := (E.hom s kl).obj τ) (x₄ := (E.hom s lm).obj τ)
    (χ₀₁₂ := (E.χ s ij jk).hom.app τ) (χ₀₁₃ := (E.χ s ij (jk.trans kl)).hom.app τ)
    (χ₀₁₄ := (E.χ s ij (jk.trans (kl.trans lm))).hom.app τ)
    (χ₀₂₃ := (E.χ s (ij.trans jk) kl).hom.app τ)
    (χ₀₂₄ := (E.χ s (ij.trans jk) (kl.trans lm)).hom.app τ)
    (χ₀₃₄ := (E.χ s (ij.trans (jk.trans kl)) lm).hom.app τ)
    (χ₁₂₃ := (E.χ s jk kl).hom.app τ) (χ₁₂₄ := (E.χ s jk (kl.trans lm)).hom.app τ)
    (χ₁₃₄ := (E.χ s (jk.trans kl) lm).hom.app τ) (χ₂₃₄ := (E.χ s kl lm).hom.app τ)
    (E.ω s ij jk kl τ) (E.ω s ij jk (kl.trans lm) τ) (E.ω s ij (jk.trans kl) lm τ)
    (E.ω s (ij.trans jk) kl lm τ) (E.ω s jk kl lm τ) _ _ _ _ _ _ _ _ _ _
    (isEquivalence_hom_app (E.χ s ij _) τ) (isEquivalence_hom_app (E.χ s jk _) τ)
    (isEquivalence_hom_app (E.χ s kl lm) τ) (hta1_iff_forall.1 E.hta1 s ij jk kl lm τ)

/-- The left unit cells, of `K` and of `E`. -/
def restrictLeft {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)) :
    LeftCell ((restrictId K E s i).hom.app τ) ((restrictComp K E s (le_refl i) ij).hom.app τ) :=
  imageLeftUnit K (E.γ s ij τ)

/-- The right unit cells, of `K` and of `E`. -/
def restrictRight {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)) :
    RightCell ((restrictId K E s j).hom.app τ) ((restrictComp K E s ij (le_refl j)).hom.app τ) :=
  imageRightUnit K (E.δ s ij τ)

/-- (HTA2) for the restriction at a string is (HTA2) of `K` at the values of its arrows. -/
theorem hta2_restrict_iff {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) (τ : D.obj (op s)) :
    hta2Left ((restrictComp K E s ij jk).hom.app τ) (restrictLeft K E s jk τ) =
        hta2Right (restrictAssoc K E s ij (le_refl j) jk τ) (restrictRight K E s ij τ)
          (Iso.refl _) ↔
      K.hta2Left C'.twoUnitors ((E.hom s ij).obj τ) ((E.hom s jk).obj τ) =
        K.hta2Right C.twoUnitors ((E.hom s ij).obj τ) ((E.hom s jk).obj τ) :=
  hta2_image_iff K (x₁ := (E.hom s ij).obj τ) (x₂ := (E.hom s jk).obj τ)
    (c := (E.χ s ij jk).hom.app τ) (j := (E.ι s j).hom.app τ)
    (m := (E.χ s ij (le_refl j)).hom.app τ) (n := (E.χ s (le_refl j) jk).hom.app τ)
    (ω := E.ω s ij (le_refl j) jk τ) (γ := E.γ s jk τ) (δ := E.δ s ij τ) _ _ _ _ _ _
    (isEquivalence_hom_app (E.χ s ij jk) τ) (hta2_iff_forall.1 E.hta2 s ij jk τ)

/-- Every object of `C` is, up to equivalence, the value of an arrow with the label `o`. -/
def IsEssSurjAt (o : O) : Prop :=
  ∀ X : M, ∃ (b : D.obj (op ⟨1, fun _ => o⟩))
    (x : X ⟶ (E.hom ⟨1, fun _ => o⟩ (i := 0) (j := 1) (Fin.zero_le 1)).obj b),
      Bicategory.IsEquivalence x

theorem exists_isEssSurjAt [Nonempty ι] (hE : E.IsTriequivalence) : ∃ o, IsEssSurjAt E o := by
  obtain ⟨o, -⟩ := hE.exists_areEquivalent (Classical.arbitrary ι)
  have h : ![o, o] = fun _ => o := funext fun i => by match i with | 0 => rfl | 1 => rfl
  obtain ⟨G, ⟨σ, hσ⟩, -⟩ := hE.isEquivalence_hom o o
  refine ⟨o, fun X => ?_⟩
  rw [← h]
  exact ⟨G.obj X, σ.app X, isEquivalence_hom_app (equivalenceOf σ hσ) X⟩

variable {E} {o : O} (ho : IsEssSurjAt E o)

include ho in
/-- Any objects of `C` are the values of the arrows of a string, up to equivalence. -/
theorem IsEssSurjAt.exists_string {n : ℕ} (A : Fin n → M) :
    ∃ τ : D.obj (op ⟨n, fun _ => o⟩), ∀ i : Fin n,
      ∃ x : A i ⟶ (E.hom ⟨n, fun _ => o⟩ i.castSucc_le_succ).obj τ, Bicategory.IsEquivalence x := by
  let s : LabelledSimplex O := ⟨n, fun _ => o⟩
  choose b x hx using ho
  obtain ⟨τ, hτ⟩ := (E.segal s).2 fun i => b (A i)
  refine ⟨τ, fun i => ?_⟩
  obtain ⟨f, g, ⟨e⟩, ⟨e'⟩⟩ := hτ i
  have h := E.hom_restrict s (SimplexCategory.mkOfSucc i).toOrderHom (i := 0) (j := 1)
    (Fin.zero_le 1)
  change ∃ x : A i ⟶ (E.hom s ((SimplexCategory.mkOfSucc i).toOrderHom.monotone
    (Fin.zero_le (1 : Fin 2)))).obj τ, Bicategory.IsEquivalence x
  rw [← h]
  exact ⟨x (A i) ≫ (E.hom _ _).map g, (hx (A i)).comp
    (SymBicatGeneral.isEquivalence_pseudofunctor_map (E.hom _ _) ⟨f, ⟨e'.symm⟩, ⟨e.symm⟩⟩)⟩

include ho in
/-- **(HTA1) for a source in Segal form is (HTA1) of a monoidal homomorphism**: for a trifunctor `E`
to a monoidal bicategory `C` with all objects of `C` as values, the restriction of `K` along `E`
satisfies the axiom of a trifunctor if and only if `K` satisfies that of a monoidal homomorphism,
with the pentagonators of `C` and `C'`. -/
theorem IsEssSurjAt.hta1_iff :
    Trifunctor.HTA1 E.segal (fun s _ _ => restrictHom K E s) (fun s _ _ _ => restrictComp K E s)
        (fun s _ _ _ _ => restrictAssoc K E s) ↔ K.HTA1 C C' := by
  refine hta1_iff_forall.trans ⟨fun h A B X Y => ?_, fun h s i j k l m ij jk kl lm τ =>
    (hta1_restrict_iff K E s ij jk kl lm τ).2 (h _ _ _ _)⟩
  obtain ⟨τ, hτ⟩ := ho.exists_string ![A, B, X, Y]
  choose x hx using hτ
  exact hta1_of_isEquivalence K (hx 0) (hx 1) (hx 2) (hx 3)
    ((hta1_restrict_iff K E ⟨4, fun _ => o⟩ _ _ _ _ τ).1 (h ⟨4, fun _ => o⟩ _ _ _ _ τ))

include ho in
/-- **(HTA2) for a source in Segal form is (HTA2) of a monoidal homomorphism**: for a trifunctor `E`
to a monoidal bicategory `C` with all objects of `C` as values, the restriction of `K` along `E`
satisfies the axiom of a trifunctor if and only if `K` satisfies that of a monoidal homomorphism,
with the middle 2-unitors of `C` and `C'`. -/
theorem IsEssSurjAt.hta2_iff :
    Trifunctor.HTA2 E.segal (fun s _ _ => restrictHom K E s) (fun s _ _ _ => restrictComp K E s)
        (restrictId K E) (fun s _ _ _ _ => restrictAssoc K E s) (fun s _ _ => restrictLeft K E s)
        (fun s _ _ => restrictRight K E s) ↔ K.HTA2 C C' := by
  refine hta2_iff_forall.trans ⟨fun h A B => ?_, fun h s i j k ij jk τ =>
    (hta2_restrict_iff K E s ij jk τ).2 (h _ _)⟩
  obtain ⟨τ, hτ⟩ := ho.exists_string ![A, B]
  choose x hx using hτ
  exact hta2_of_isEquivalence K (hx 0) (hx 1)
    ((hta2_restrict_iff K E ⟨2, fun _ => o⟩ _ _ τ).1 (h ⟨2, fun _ => o⟩ _ _ τ))

variable (E) [Nonempty ι] (hE : E.IsTriequivalence)

include hE

/-- (HTA1) for a Segal form of `C`. -/
theorem hta1_iff :
    Trifunctor.HTA1 E.segal (fun s _ _ => restrictHom K E s) (fun s _ _ _ => restrictComp K E s)
        (fun s _ _ _ _ => restrictAssoc K E s) ↔ K.HTA1 C C' :=
  (exists_isEssSurjAt E hE).choose_spec.hta1_iff K

/-- (HTA2) for a Segal form of `C`. -/
theorem hta2_iff :
    Trifunctor.HTA2 E.segal (fun s _ _ => restrictHom K E s) (fun s _ _ _ => restrictComp K E s)
        (restrictId K E) (fun s _ _ _ _ => restrictAssoc K E s) (fun s _ _ => restrictLeft K E s)
        (fun s _ _ => restrictRight K E s) ↔ K.HTA2 C C' :=
  (exists_isEssSurjAt E hE).choose_spec.hta2_iff K

end Data

end RefinedNotions.SegalForm
