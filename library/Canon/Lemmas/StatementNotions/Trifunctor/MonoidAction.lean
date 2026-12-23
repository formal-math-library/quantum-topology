/-
Actions of monoids in tricategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Presentation
import Canon.Lemmas.StatementNotions.Tricategory.OrderedMonoid
import Canon.Lemmas.StatementNotions.Trifunctor.Discrete
import Canon.Lemmas.StatementNotions.Trifunctor.OfFun
import Canon.Lemmas.StatementNotions.Trifunctor.Restriction
import Canon.Lemmas.StatementNotions.Trifunctor.Segal
import Canon.Lemmas.StatementNotions.Trifunctor.UnitAxiom

/-!
# Actions of monoids in tricategories

* `StatementNotions.MonoidAction S c`: an action of a monoid `S` on an object `c` of a tricategory, in
  terms of the elements of `S`.
* `StatementNotions.MonoidActionData.hta1_iff`, `StatementNotions.MonoidActionData.hta2_iff`: the axioms
  (HTA1) and (HTA2), in terms of the elements of `S`.
* `StatementNotions.MonoidAction.toTrifunctor`: it is a trifunctor from the nerve of `S`.
* `StatementNotions.exists_monoidAction`: all trifunctors from the nerve of `S` come from actions.
-/

universe w v u u₀ t

open CategoryTheory AlgebraicTricategory Opposite CobordismLurie Simplicial
open CategoryTheory.Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

open Trifunctor

instance (X : SSet.{t}) (s : LabelledSimplex PUnit.{1}) :
    HasOnlyIdentities ((Cocycle.diagram X).obj (op s)) :=
  inferInstanceAs (HasOnlyIdentities (LocallyDiscrete (Discrete (X _⦋s.len⦌))))

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}}

/-- The data of an action of a monoid on an object of a tricategory, in terms of its elements. The
products of elements are given together with their factors. -/
structure MonoidActionData (S : Type t) [Monoid S] (c : 𝒯.Obj) where
  /-- The value of an element. -/
  F (g : S) : 𝒯.Hom c c
  /-- The comparison of products. -/
  χ {g h p : S} (e : g * h = p) : Bicategory.Equivalence (compObj 𝒯.comp (F g) (F h)) (F p)
  /-- The comparison of units. -/
  ι {i : S} (e : i = 1) : Bicategory.Equivalence (idObj 𝒯.id c) (F i)
  /-- The cells `ω`. -/
  ω {g h k gh hk p : S} (e₁ : g * h = gh) (e₂ : gh * k = p) (e₃ : h * k = hk) (e₄ : g * hk = p) :
    AssocCell (χ e₁).hom (χ e₂).hom (χ e₃).hom (χ e₄).hom
  /-- The cells `γ`. -/
  γ {i g : S} (e : i = 1) (e₁ : i * g = g) : LeftCell (ι e).hom (χ e₁).hom
  /-- The cells `δ`. -/
  δ {i g : S} (e : i = 1) (e₁ : g * i = g) : RightCell (ι e).hom (χ e₁).hom

/-- An action of a monoid on an object of a tricategory, in terms of its elements. -/
structure MonoidAction (S : Type t) [Monoid S] (c : 𝒯.Obj) extends MonoidActionData S c where
  hta1 {g h k l gh hk kl ghk hkl p : S} (e₁ : g * h = gh) (e₂ : h * k = hk) (e₃ : k * l = kl)
      (e₄ : gh * k = ghk) (e₅ : g * hk = ghk) (e₆ : hk * l = hkl) (e₇ : h * kl = hkl)
      (e₈ : ghk * l = p) (e₉ : gh * kl = p) (e₁₀ : g * hkl = p) :
    hta1Left (ω e₁ e₄ e₂ e₅) (ω e₅ e₈ e₆ e₁₀) (ω e₂ e₆ e₃ e₇) =
      hta1Right (ω e₁ e₉ e₇ e₁₀) (ω e₄ e₈ e₃ e₉) (Iso.refl _)
  hta2 {g h i p : S} (e : i = 1) (e₁ : g * i = g) (e₂ : i * h = h) (e₃ : g * h = p) :
    hta2Left (χ e₃).hom (γ e e₂) = hta2Right (ω e₁ e₃ e₂ e₃) (δ e e₁) (Iso.refl _)

namespace MonoidActionData

variable {S : Type t} [Monoid S] {c : 𝒯.Obj} (a : MonoidActionData S c)
  (s : LabelledSimplex PUnit.{1})

/-- The pseudofunctor of values on the edge from `i` to `j`. -/
def value {i j : Fin (s.len + 1)} (ij : i ≤ j) :
    (Cocycle.diagram (monoidNerve S)).obj (op s) ⥤ᵖ 𝒯.Hom c c :=
  ofFun fun x : (monoidNerve S) _⦋s.len⦌ => a.F (edge x ij)

theorem value_restrict {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) {i j : Fin (m + 1)}
    (ij : i ≤ j) :
    (restrict _ s θ).comp (a.value ⟨m, s.vert ∘ θ⟩ ij) = a.value s (θ.monotone ij) :=
  Pseudofunctor.ext_of_heq rfl (fun _ => heq_of_eq (Iso.ext (Category.id_comp _)))
    fun _ _ => heq_of_eq (Iso.ext (Category.id_comp _))

/-- The comparison of composites on the vertices `i`, `j` and `k`. -/
def valueComp {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    Bicategory.Equivalence (tensor (a.value s ij) (a.value s jk)) (a.value s (ij.trans jk)) :=
  equivalenceOfSet fun x => a.χ (edge_mul_edge x.as.as ij jk)

/-- The comparison of identities on the vertex `i`. -/
def valueId (i : Fin (s.len + 1)) :
    Bicategory.Equivalence (identity _ c) (a.value s (le_refl i)) :=
  equivalenceOfSet fun x => a.ι (edge_self x.as.as i)

theorem hta1_iff : HTA1 (isSegal_monoidNerve S) (obj := fun _ => c) (fun s _ _ ij => a.value s ij)
      (fun s _ _ _ ij jk => a.valueComp s ij jk)
      (fun _ _ _ _ _ ij jk kl x => a.ω (edge_mul_edge x.as.as ij jk)
        (edge_mul_edge x.as.as (ij.trans jk) kl) (edge_mul_edge x.as.as jk kl)
        (edge_mul_edge x.as.as ij (jk.trans kl))) ↔
    ∀ {g h k l gh hk kl ghk hkl p : S} (e₁ : g * h = gh) (e₂ : h * k = hk) (e₃ : k * l = kl)
      (e₄ : gh * k = ghk) (e₅ : g * hk = ghk) (e₆ : hk * l = hkl) (e₇ : h * kl = hkl)
      (e₈ : ghk * l = p) (e₉ : gh * kl = p) (e₁₀ : g * hkl = p),
      hta1Left (a.ω e₁ e₄ e₂ e₅) (a.ω e₅ e₈ e₆ e₁₀) (a.ω e₂ e₆ e₃ e₇) =
        hta1Right (a.ω e₁ e₉ e₇ e₁₀) (a.ω e₄ e₈ e₃ e₉) (Iso.refl _) := by
  refine hta1_iff_forall.trans
    ⟨fun H g h k l _ _ _ _ _ _ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ => ?_,
      fun H _ _ _ _ _ _ _ _ _ _ _ => H _ _ _ _ _ _ _ _ _ _⟩
  subst e₁ e₂ e₃ e₅ e₇ e₁₀
  exact H ⟨4, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (by decide) (by decide)
    (by decide) (by decide) ⟨⟨string₄ g h k l⟩⟩

theorem hta2_iff : HTA2 (isSegal_monoidNerve S) (obj := fun _ => c) (fun s _ _ ij => a.value s ij)
      (fun s _ _ _ ij jk => a.valueComp s ij jk) (fun s i => a.valueId s i)
      (fun _ _ _ _ _ ij jk kl x => a.ω (edge_mul_edge x.as.as ij jk)
        (edge_mul_edge x.as.as (ij.trans jk) kl) (edge_mul_edge x.as.as jk kl)
        (edge_mul_edge x.as.as ij (jk.trans kl)))
      (fun _ i _ ij x => a.γ (edge_self x.as.as i) (edge_mul_edge x.as.as (le_refl i) ij))
      (fun _ _ j ij x => a.δ (edge_self x.as.as j) (edge_mul_edge x.as.as ij (le_refl j))) ↔
    ∀ {g h i p : S} (e : i = 1) (e₁ : g * i = g) (e₂ : i * h = h) (e₃ : g * h = p),
      hta2Left (a.χ e₃).hom (a.γ e e₂) = hta2Right (a.ω e₁ e₃ e₂ e₃) (a.δ e e₁) (Iso.refl _) := by
  refine hta2_iff_forall.trans ⟨fun H g h i p e e₁ e₂ e₃ => ?_, fun H _ _ _ _ _ _ _ => H _ _ _ _⟩
  subst e e₃
  exact H ⟨2, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 2) (by decide) (by decide) ⟨⟨string₂ g h⟩⟩

end MonoidActionData

/-- The trifunctor of an action. -/
noncomputable def MonoidAction.toTrifunctor {S : Type t} [Monoid S] {c : 𝒯.Obj}
    (a : MonoidAction S c) : Trifunctor (Cocycle.diagram (monoidNerve S)) 𝒯 where
  segal := isSegal_monoidNerve S
  obj _ := c
  hom s _ _ ij := a.value s ij
  hom_restrict s _ θ _ _ ij := a.value_restrict s θ ij
  χ := composites (obj := fun _ => c) (hom := fun s _ _ ij => a.value s ij) a.value_restrict
    a.valueComp fun s _ θ _ _ _ ij jk => strongTrans_heq ((comp_tensor _ _ _).trans
    (congrArg₂ tensor (a.value_restrict s θ ij) (a.value_restrict s θ jk))) (a.value_restrict s θ _)
    fun _ => HEq.rfl
  χ_restrict := composites_restrict (obj := fun _ => c) (hom := fun s _ _ ij => a.value s ij)
    a.value_restrict a.valueComp _
  ι := units (obj := fun _ => c) (hom := fun s _ _ ij => a.value s ij) a.value_restrict a.valueId
    fun s _ θ _ => strongTrans_heq (comp_identity _) (a.value_restrict s θ _) fun _ => HEq.rfl
  ι_restrict := units_restrict (obj := fun _ => c) (hom := fun s _ _ ij => a.value s ij)
    a.value_restrict a.valueId _
  ω _ _ _ _ _ _ _ _ _ := a.ω _ _ _ _
  ω_naturality s _ _ _ _ ij jk kl _ _ g := assocCell_naturality (a.valueComp s ij jk).hom
    (a.valueComp s (ij.trans jk) kl).hom (a.valueComp s jk kl).hom
    (a.valueComp s ij (jk.trans kl)).hom (fun _ => a.ω _ _ _ _) g
  ω_restrict _ _ _ _ _ _ _ _ _ _ _ := HEq.rfl
  γ _ _ _ _ _ := a.γ _ _
  γ_naturality s i _ ij _ _ g := leftCell_naturality (a.valueId s i).hom
    (a.valueComp s (le_refl i) ij).hom (fun x => a.γ (edge_self x.as.as i) _) g
  γ_restrict _ _ _ _ _ _ _ := HEq.rfl
  δ _ _ _ _ _ := a.δ _ _
  δ_naturality s _ j ij _ _ g := rightCell_naturality (a.valueId s j).hom
    (a.valueComp s ij (le_refl j)).hom (fun x => a.δ (edge_self x.as.as j) _) g
  δ_restrict _ _ _ _ _ _ _ := HEq.rfl
  hta1 := hta1_iff_forall.2 fun _ _ _ _ _ _ _ _ _ _ _ => a.hta1 _ _ _ _ _ _ _ _ _ _
  hta2 := hta2_iff_forall.2 fun _ _ _ _ _ _ _ => a.hta2 _ _ _ _

variable {S : Type t} [Monoid S]

/-- The elements on the edges from `i` to `j`, as a pseudofunctor. -/
def edgeFunctor (s : LabelledSimplex PUnit.{1}) {i j : Fin (s.len + 1)} (ij : i ≤ j) :
    (Cocycle.diagram (monoidNerve S)).obj (op s) ⥤ᵖ LocallyDiscrete (Discrete S) :=
  ofFun fun x : (monoidNerve S) _⦋s.len⦌ => (⟨⟨edge x ij⟩⟩ : LocallyDiscrete (Discrete S))

theorem exists_hom_eq {c : 𝒯.Obj} {hom : ∀ (s : LabelledSimplex PUnit) {i j : Fin (s.len + 1)},
      i ≤ j → ((Cocycle.diagram (monoidNerve S)).obj (op s) ⥤ᵖ 𝒯.Hom c c)}
    (h : ∀ (s : LabelledSimplex PUnit) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
      {i j : Fin (m + 1)} (ij : i ≤ j),
        (restrict _ s θ).comp (hom ⟨m, s.vert ∘ θ⟩ ij) = hom s (θ.monotone ij)) :
    ∃ G : LocallyDiscrete (Discrete S) ⥤ᵖ 𝒯.Hom c c,
      @hom = fun s _ _ ij => (edgeFunctor s ij).comp G := by
  let K : LocallyDiscrete (Discrete S) ⥤ᵖ
      (Cocycle.diagram (monoidNerve S)).obj (op ⟨1, fun _ => ⟨⟩⟩) :=
    ofFun fun g => ⟨⟨string₁ g⟩⟩
  refine ⟨K.comp (hom ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1)), ?_⟩
  funext s i j ij
  have h' : restrict (Cocycle.diagram (monoidNerve S)) s (Cocycle.two ij) =
      (edgeFunctor s ij).comp K :=
    ext_of_isThin (C := Discrete ((monoidNerve S) _⦋1⦌)) fun x =>
      congrArg (fun y => (⟨⟨y⟩⟩ : LocallyDiscrete (Discrete _))) (face_two_eq x.as.as ij)
  rw [← Pseudofunctor.comp_assoc, ← h']
  exact (h s (Cocycle.two ij) (i := 0) (j := 1) (Fin.zero_le 1)).symm

theorem app_heq {A : Type*} [Bicategory A] {B : Type*} [Bicategory B] {F G F' G' : A ⥤ᵖ B}
    (hF : F = F') (hG : G = G') {η : Pseudofunctor.StrongTrans F G}
    {θ : Pseudofunctor.StrongTrans F' G'} (h : η ≍ θ) (x : A) : η.app x ≍ θ.app x := by
  subst hF
  subst hG
  cases h
  rfl

section Congruence

variable {a b c d e : 𝒯.Obj} {f₀₁ : 𝒯.Hom a b} {f₁₂ : 𝒯.Hom b c} {f₂₃ : 𝒯.Hom c d}
  {f₃₄ : 𝒯.Hom d e} {f₀₂ : 𝒯.Hom a c} {f₁₃ : 𝒯.Hom b d} {f₂₄ : 𝒯.Hom c e} {f₀₃ : 𝒯.Hom a d}
  {f₁₄ : 𝒯.Hom b e} {f₀₄ : 𝒯.Hom a e} {χ₀₁₂ χ₀₁₂' : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂}
  {χ₀₁₃ χ₀₁₃' : compObj 𝒯.comp f₀₁ f₁₃ ⟶ f₀₃} {χ₀₁₄ χ₀₁₄' : compObj 𝒯.comp f₀₁ f₁₄ ⟶ f₀₄}
  {χ₀₂₃ χ₀₂₃' : compObj 𝒯.comp f₀₂ f₂₃ ⟶ f₀₃} {χ₀₂₄ χ₀₂₄' : compObj 𝒯.comp f₀₂ f₂₄ ⟶ f₀₄}
  {χ₀₃₄ χ₀₃₄' : compObj 𝒯.comp f₀₃ f₃₄ ⟶ f₀₄} {χ₁₂₃ χ₁₂₃' : compObj 𝒯.comp f₁₂ f₂₃ ⟶ f₁₃}
  {χ₁₂₄ χ₁₂₄' : compObj 𝒯.comp f₁₂ f₂₄ ⟶ f₁₄} {χ₁₃₄ χ₁₃₄' : compObj 𝒯.comp f₁₃ f₃₄ ⟶ f₁₄}
  {χ₂₃₄ χ₂₃₄' : compObj 𝒯.comp f₂₃ f₃₄ ⟶ f₂₄}

theorem exists_assocCell (h₀₁₂ : χ₀₁₂' = χ₀₁₂) (h₀₂₃ : χ₀₂₃' = χ₀₂₃) (h₁₂₃ : χ₁₂₃' = χ₁₂₃)
    (h₀₁₃ : χ₀₁₃' = χ₀₁₃) (ω : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃) :
    ∃ ω' : AssocCell χ₀₁₂' χ₀₂₃' χ₁₂₃' χ₀₁₃', ω' ≍ ω := by
  subst h₀₁₂ h₀₂₃ h₁₂₃ h₀₁₃
  exact ⟨ω, HEq.rfl⟩

theorem hta1_congr (h₀₁₂ : χ₀₁₂' = χ₀₁₂) (h₀₁₃ : χ₀₁₃' = χ₀₁₃) (h₀₁₄ : χ₀₁₄' = χ₀₁₄)
    (h₀₂₃ : χ₀₂₃' = χ₀₂₃) (h₀₂₄ : χ₀₂₄' = χ₀₂₄) (h₀₃₄ : χ₀₃₄' = χ₀₃₄) (h₁₂₃ : χ₁₂₃' = χ₁₂₃)
    (h₁₂₄ : χ₁₂₄' = χ₁₂₄) (h₁₃₄ : χ₁₃₄' = χ₁₃₄) (h₂₃₄ : χ₂₃₄' = χ₂₃₄)
    {ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃} {ω₀₁₂₃' : AssocCell χ₀₁₂' χ₀₂₃' χ₁₂₃' χ₀₁₃'}
    {ω₀₁₂₄ : AssocCell χ₀₁₂ χ₀₂₄ χ₁₂₄ χ₀₁₄} {ω₀₁₂₄' : AssocCell χ₀₁₂' χ₀₂₄' χ₁₂₄' χ₀₁₄'}
    {ω₀₁₃₄ : AssocCell χ₀₁₃ χ₀₃₄ χ₁₃₄ χ₀₁₄} {ω₀₁₃₄' : AssocCell χ₀₁₃' χ₀₃₄' χ₁₃₄' χ₀₁₄'}
    {ω₀₂₃₄ : AssocCell χ₀₂₃ χ₀₃₄ χ₂₃₄ χ₀₂₄} {ω₀₂₃₄' : AssocCell χ₀₂₃' χ₀₃₄' χ₂₃₄' χ₀₂₄'}
    {ω₁₂₃₄ : AssocCell χ₁₂₃ χ₁₃₄ χ₂₃₄ χ₁₂₄} {ω₁₂₃₄' : AssocCell χ₁₂₃' χ₁₃₄' χ₂₃₄' χ₁₂₄'}
    (e₀₁₂₃ : ω₀₁₂₃' ≍ ω₀₁₂₃) (e₀₁₂₄ : ω₀₁₂₄' ≍ ω₀₁₂₄) (e₀₁₃₄ : ω₀₁₃₄' ≍ ω₀₁₃₄)
    (e₀₂₃₄ : ω₀₂₃₄' ≍ ω₀₂₃₄) (e₁₂₃₄ : ω₁₂₃₄' ≍ ω₁₂₃₄)
    (h : hta1Left ω₀₁₂₃ ω₀₁₃₄ ω₁₂₃₄ = hta1Right ω₀₁₂₄ ω₀₂₃₄ (Iso.refl _)) :
    hta1Left ω₀₁₂₃' ω₀₁₃₄' ω₁₂₃₄' = hta1Right ω₀₁₂₄' ω₀₂₃₄' (Iso.refl _) := by
  subst h₀₁₂ h₀₁₃ h₀₁₄ h₀₂₃ h₀₂₄ h₀₃₄ h₁₂₃ h₁₂₄ h₁₃₄ h₂₃₄
  cases e₀₁₂₃
  cases e₀₁₂₄
  cases e₀₁₃₄
  cases e₀₂₃₄
  cases e₁₂₃₄
  exact h

variable {i : 𝒯.Hom b b} {ι ι' : idObj 𝒯.id b ⟶ i} {χ₀₁₁ χ₀₁₁' : compObj 𝒯.comp f₀₁ i ⟶ f₀₁}
  {χ₁₁₂ χ₁₁₂' : compObj 𝒯.comp i f₁₂ ⟶ f₁₂}

theorem exists_leftCell (hι : ι' = ι) (h₁₁₂ : χ₁₁₂' = χ₁₁₂) (γ : LeftCell ι χ₁₁₂) :
    ∃ γ' : LeftCell ι' χ₁₁₂', γ' ≍ γ := by
  subst hι h₁₁₂
  exact ⟨γ, HEq.rfl⟩

theorem exists_rightCell (hι : ι' = ι) (h₀₁₁ : χ₀₁₁' = χ₀₁₁) (δ : RightCell ι χ₀₁₁) :
    ∃ δ' : RightCell ι' χ₀₁₁', δ' ≍ δ := by
  subst hι h₀₁₁
  exact ⟨δ, HEq.rfl⟩

theorem hta2_congr (hι : ι' = ι) (h₀₁₁ : χ₀₁₁' = χ₀₁₁) (h₁₁₂ : χ₁₁₂' = χ₁₁₂) (h₀₁₂ : χ₀₁₂' = χ₀₁₂)
    {ω : AssocCell χ₀₁₁ χ₀₁₂ χ₁₁₂ χ₀₁₂} {ω' : AssocCell χ₀₁₁' χ₀₁₂' χ₁₁₂' χ₀₁₂'}
    {γ : LeftCell ι χ₁₁₂} {γ' : LeftCell ι' χ₁₁₂'} {δ : RightCell ι χ₀₁₁} {δ' : RightCell ι' χ₀₁₁'}
    (hω : ω' ≍ ω) (hγ : γ' ≍ γ) (hδ : δ' ≍ δ)
    (h : hta2Left χ₀₁₂ γ = hta2Right ω δ (Iso.refl _)) :
    hta2Left χ₀₁₂' γ' = hta2Right ω' δ' (Iso.refl _) := by
  subst hι h₀₁₁ h₁₁₂ h₀₁₂
  cases hω
  cases hγ
  cases hδ
  exact h

end Congruence

theorem exists_monoidAction (E : Trifunctor (Cocycle.diagram (monoidNerve S)) 𝒯) :
    ∃ a : MonoidAction S (E.obj ⟨⟩), ∀ g,
      a.F g = (E.hom ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1)).obj ⟨⟨string₁ g⟩⟩ := by
  obtain ⟨-, obj, hom, hom_restrict, χ, χ_restrict, ι, ι_restrict, ω, -, ω_restrict, γ, -,
    γ_restrict, δ, -, δ_restrict, hta1, hta2⟩ := E
  obtain ⟨G, rfl⟩ := exists_hom_eq (S := S) (c := obj ⟨⟩) (hom := hom) hom_restrict
  have hχ (s : LabelledSimplex PUnit) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
      (x : (monoidNerve S) _⦋s.len⦌) :
      (χ ⟨2, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 2) (by decide) (by decide)).hom.app
          ⟨⟨string₂ (edge x ij) (edge x jk)⟩⟩ ≍ (χ s ij jk).hom.app ⟨⟨x⟩⟩ := by
    rw [← face_three_eq]
    have h := (comp_tensor _ _ _).trans (congrArg₂ tensor
      (hom_restrict s (Cocycle.three ij jk) (i := 0) (j := 1) (by decide))
      (hom_restrict s (Cocycle.three ij jk) (i := 1) (j := 2) (by decide)))
    exact app_heq h (hom_restrict _ _ _) (hom_heq h (hom_restrict _ _ _)
      (χ_restrict s (Cocycle.three ij jk) (i := 0) (j := 1) (k := 2) (by decide) (by decide)))
        ⟨⟨x⟩⟩
  have hι (s : LabelledSimplex PUnit) (i : Fin (s.len + 1)) (x : (monoidNerve S) _⦋s.len⦌) :
      (ι ⟨0, fun _ => ⟨⟩⟩ 0).hom.app ⟨⟨string₀⟩⟩ ≍ (ι s i).hom.app ⟨⟨x⟩⟩ := by
    rw [← face_one_eq x i]
    exact app_heq (comp_identity _) (hom_restrict _ _ _)
      (hom_heq (comp_identity _) (hom_restrict _ _ _) (ι_restrict s (Cocycle.one i) 0)) ⟨⟨x⟩⟩
  have hω (s : LabelledSimplex PUnit) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
      (kl : k ≤ l) (x : (monoidNerve S) _⦋s.len⦌) :
      ω ⟨3, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide)
          ⟨⟨string₃ (edge x ij) (edge x jk) (edge x kl)⟩⟩ ≍ ω s ij jk kl ⟨⟨x⟩⟩ := by
    rw [← face_four_eq]
    exact ω_restrict s (Cocycle.four ij jk kl) (i := 0) (j := 1) (k := 2) (l := 3) (by decide)
      (by decide) (by decide) ⟨⟨x⟩⟩
  have hγ (s : LabelledSimplex PUnit) {i j : Fin (s.len + 1)} (ij : i ≤ j)
      (x : (monoidNerve S) _⦋s.len⦌) :
      γ ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1) ⟨⟨string₁ (edge x ij)⟩⟩ ≍
        γ s ij ⟨⟨x⟩⟩ := by
    rw [← face_two_eq]
    exact γ_restrict s (Cocycle.two ij) (i := 0) (j := 1) (Fin.zero_le 1) ⟨⟨x⟩⟩
  have hδ (s : LabelledSimplex PUnit) {i j : Fin (s.len + 1)} (ij : i ≤ j)
      (x : (monoidNerve S) _⦋s.len⦌) :
      δ ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1) ⟨⟨string₁ (edge x ij)⟩⟩ ≍
        δ s ij ⟨⟨x⟩⟩ := by
    rw [← face_two_eq]
    exact δ_restrict s (Cocycle.two ij) (i := 0) (j := 1) (Fin.zero_le 1) ⟨⟨x⟩⟩
  obtain ⟨χ', hχ'⟩ : ∃ χ' : ∀ {g h p : S} (_ : g * h = p), Bicategory.Equivalence
      (compObj 𝒯.comp (G.obj ⟨⟨g⟩⟩) (G.obj ⟨⟨h⟩⟩)) (G.obj ⟨⟨p⟩⟩),
      ∀ (s : LabelledSimplex PUnit) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
        (x : (monoidNerve S) _⦋s.len⦌),
          (χ' (edge_mul_edge x ij jk)).hom = (χ s ij jk).hom.app ⟨⟨x⟩⟩ := by
    have h (g h p : S) (e : g * h = p) : ∃ E : Bicategory.Equivalence
        (compObj 𝒯.comp (G.obj ⟨⟨g⟩⟩) (G.obj ⟨⟨h⟩⟩)) (G.obj ⟨⟨p⟩⟩), E.hom ≍
          (χ ⟨2, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 2) (by decide) (by decide)).hom.app
            ⟨⟨string₂ g h⟩⟩ := by
      subst e
      exact ⟨(χ ⟨2, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 2) (by decide)
        (by decide)).appEquivalence ⟨⟨string₂ g h⟩⟩, HEq.rfl⟩
    choose χ' hχ' using h
    exact ⟨fun e => χ' _ _ _ e, fun s _ _ _ ij jk x =>
      eq_of_heq ((hχ' _ _ _ _).trans (hχ s ij jk x))⟩
  obtain ⟨ι', hι'⟩ : ∃ ι' : ∀ {i : S} (_ : i = 1), Bicategory.Equivalence
      (idObj 𝒯.id (obj ⟨⟩)) (G.obj ⟨⟨i⟩⟩),
      ∀ (s : LabelledSimplex PUnit) (i : Fin (s.len + 1)) (x : (monoidNerve S) _⦋s.len⦌),
          (ι' (edge_self x i)).hom = (ι s i).hom.app ⟨⟨x⟩⟩ := by
    have h (i : S) (e : i = 1) : ∃ E : Bicategory.Equivalence (idObj 𝒯.id (obj ⟨⟩)) (G.obj ⟨⟨i⟩⟩),
        E.hom ≍ (ι ⟨0, fun _ => ⟨⟩⟩ 0).hom.app ⟨⟨string₀⟩⟩ := by
      subst e
      exact ⟨(ι ⟨0, fun _ => ⟨⟩⟩ 0).appEquivalence ⟨⟨string₀⟩⟩, HEq.rfl⟩
    choose ι' hι' using h
    exact ⟨fun e => ι' _ e, fun s i x => eq_of_heq ((hι' _ _).trans (hι s i x))⟩
  obtain ⟨ω', hω'⟩ : ∃ ω' : ∀ {g h k gh hk p : S} (e₁ : g * h = gh) (e₂ : gh * k = p)
      (e₃ : h * k = hk) (e₄ : g * hk = p),
        AssocCell (χ' e₁).hom (χ' e₂).hom (χ' e₃).hom (χ' e₄).hom,
      ∀ (s : LabelledSimplex PUnit) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
        (kl : k ≤ l) (x : (monoidNerve S) _⦋s.len⦌),
          ω' (edge_mul_edge x ij jk) (edge_mul_edge x (ij.trans jk) kl) (edge_mul_edge x jk kl)
            (edge_mul_edge x ij (jk.trans kl)) ≍ ω s ij jk kl ⟨⟨x⟩⟩ := by
    have h (g h k gh hk p : S) (e₁ : g * h = gh) (e₂ : gh * k = p) (e₃ : h * k = hk)
        (e₄ : g * hk = p) : ∃ W : AssocCell (χ' e₁).hom (χ' e₂).hom (χ' e₃).hom (χ' e₄).hom,
          W ≍ ω ⟨3, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide)
            (by decide) ⟨⟨string₃ g h k⟩⟩ := by
      obtain ⟨W, hW⟩ := exists_assocCell
        (hχ' ⟨3, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (string₃ g h k))
        (hχ' ⟨3, fun _ => ⟨⟩⟩ (i := 0) (j := 2) (k := 3) (by decide) (by decide) (string₃ g h k))
        (hχ' ⟨3, fun _ => ⟨⟩⟩ (i := 1) (j := 2) (k := 3) (by decide) (by decide) (string₃ g h k))
        (hχ' ⟨3, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 3) (by decide) (by decide) (string₃ g h k))
        (ω ⟨3, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide)
            (by decide) ⟨⟨string₃ g h k⟩⟩)
      subst e₁ e₃ e₄
      exact ⟨W, hW⟩
    choose ω' hω' using h
    exact ⟨fun e₁ e₂ e₃ e₄ => ω' _ _ _ _ _ _ e₁ e₂ e₃ e₄, fun s i j k l ij jk kl x =>
      (hω' _ _ _ _ _ _ _ _ _ _).trans (hω s ij jk kl x)⟩
  obtain ⟨γ', hγ'⟩ : ∃ γ' : ∀ {i g : S} (e : i = 1) (e₁ : i * g = g),
        LeftCell (ι' e).hom (χ' e₁).hom,
      ∀ (s : LabelledSimplex PUnit) {i j : Fin (s.len + 1)} (ij : i ≤ j)
        (x : (monoidNerve S) _⦋s.len⦌),
          γ' (edge_self x i) (edge_mul_edge x (le_refl i) ij) ≍ γ s ij ⟨⟨x⟩⟩ := by
    have h (i g : S) (e : i = 1) (e₁ : i * g = g) :
        ∃ W : LeftCell (ι' e).hom (χ' e₁).hom, W ≍ γ ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1)
          (Fin.zero_le 1) ⟨⟨string₁ g⟩⟩ := by
      obtain ⟨W, hW⟩ := exists_leftCell (hι' ⟨1, fun _ => ⟨⟩⟩ 0 (string₁ g))
        (hχ' ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 0) (k := 1) (le_refl 0) (Fin.zero_le 1) (string₁ g))
        (γ ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1) ⟨⟨string₁ g⟩⟩)
      subst e
      exact ⟨W, hW⟩
    choose γ' hγ' using h
    exact ⟨fun e e₁ => γ' _ _ e e₁, fun s i j ij x => (hγ' _ _ _ _).trans (hγ s ij x)⟩
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ∀ {i g : S} (e : i = 1) (e₁ : g * i = g),
        RightCell (ι' e).hom (χ' e₁).hom,
      ∀ (s : LabelledSimplex PUnit) {i j : Fin (s.len + 1)} (ij : i ≤ j)
        (x : (monoidNerve S) _⦋s.len⦌),
          δ' (edge_self x j) (edge_mul_edge x ij (le_refl j)) ≍ δ s ij ⟨⟨x⟩⟩ := by
    have h (i g : S) (e : i = 1) (e₁ : g * i = g) :
        ∃ W : RightCell (ι' e).hom (χ' e₁).hom, W ≍ δ ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1)
          (Fin.zero_le 1) ⟨⟨string₁ g⟩⟩ := by
      obtain ⟨W, hW⟩ := exists_rightCell (hι' ⟨1, fun _ => ⟨⟩⟩ 1 (string₁ g))
        (hχ' ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 1) (Fin.zero_le 1) (le_refl 1) (string₁ g))
        (δ ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1) ⟨⟨string₁ g⟩⟩)
      subst e
      exact ⟨W, hW⟩
    choose δ' hδ' using h
    exact ⟨fun e e₁ => δ' _ _ e e₁, fun s i j ij x => (hδ' _ _ _ _).trans (hδ s ij x)⟩
  have h₁ (s : LabelledSimplex PUnit) {i j k l m : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
      (kl : k ≤ l) (lm : l ≤ m) (x : (monoidNerve S) _⦋s.len⦌) :=
    hta1_congr (hχ' s ij jk x) (hχ' s ij (jk.trans kl) x) (hχ' s ij (jk.trans (kl.trans lm)) x)
      (hχ' s (ij.trans jk) kl x) (hχ' s (ij.trans jk) (kl.trans lm) x)
      (hχ' s (ij.trans (jk.trans kl)) lm x) (hχ' s jk kl x) (hχ' s jk (kl.trans lm) x)
      (hχ' s (jk.trans kl) lm x) (hχ' s kl lm x) (hω' s ij jk kl x) (hω' s ij jk (kl.trans lm) x)
      (hω' s ij (jk.trans kl) lm x) (hω' s (ij.trans jk) kl lm x) (hω' s jk kl lm x)
      (hta1_iff_forall.1 hta1 s ij jk kl lm ⟨⟨x⟩⟩)
  have h₂ (s : LabelledSimplex PUnit) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
      (x : (monoidNerve S) _⦋s.len⦌) :=
    hta2_congr (hι' s j x) (hχ' s ij (le_refl j) x) (hχ' s (le_refl j) jk x) (hχ' s ij jk x)
      (hω' s ij (le_refl j) jk x) (hγ' s jk x) (hδ' s ij x)
      (hta2_iff_forall.1 hta2 s ij jk ⟨⟨x⟩⟩)
  exact ⟨{
    F g := G.obj ⟨⟨g⟩⟩
    χ := χ'
    ι := ι'
    ω := ω'
    γ := γ'
    δ := δ'
    hta1 {g h k l _ _ _ _ _ _} e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ := by
      subst e₁ e₂ e₃ e₅ e₇ e₁₀
      exact h₁ ⟨4, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (by decide) (by decide)
        (by decide) (by decide) (string₄ g h k l)
    hta2 {g h _ _} e e₁ e₂ e₃ := by
      subst e e₃
      exact h₂ ⟨2, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (string₂ g h) },
    fun g => rfl⟩

end StatementNotions
