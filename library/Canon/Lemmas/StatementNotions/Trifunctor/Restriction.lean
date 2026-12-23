/-
Adjoint equivalences that agree with their restrictions.
-/
import Canon.Lemmas.StatementNotions.SegalTricategory.Restriction

/-!
# Adjoint equivalences that agree with their restrictions

The comparisons `χ` and `ι` of a trifunctor are adjoint equivalences on all simplices, and agree
with their restrictions to other simplices. It is enough that their transformations agree: then the
inverses, units and counits can be chosen on the small simplices and restricted to the others.

* `StatementNotions.Trifunctor.comp_tensor`, `StatementNotions.Trifunctor.comp_identity`: composites and
  identities, restricted.
* `StatementNotions.Trifunctor.exists_restricting`: the choice of the inverses.
* `StatementNotions.Trifunctor.composites`, `StatementNotions.Trifunctor.units`: the comparisons `χ` and
  `ι` with these inverses.
-/

universe w v u w' v' u' u₀ uO w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

noncomputable section

open CategoryTheory Bicategory Opposite CobordismLurie
open AlgebraicTricategory hiding pasteNat idNat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace StatementNotions.Trifunctor

open SegalTricategory (strongTrans_heq comp_assoc preWhisker_preWhisker)

/-! ### Equality of adjoint equivalences -/

section Equality

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {E : Type u₄} [Bicategory.{w₄, v₄} E]

/-- Adjoint equivalences between equal pseudofunctors are equal if their transformations and the
components of their units and counits are. -/
theorem equivalence_heq {F F' G G' : A ⥤ᵖ B} (hF : F = F') (hG : G = G')
    {e : Bicategory.Equivalence F G} {e' : Bicategory.Equivalence F' G'} (h : e.hom ≍ e'.hom)
    (h' : e.inv ≍ e'.inv) (hu : ∀ x, e.unit.hom.as.app x ≍ e'.unit.hom.as.app x)
    (hc : ∀ x, e.counit.hom.as.app x ≍ e'.counit.hom.as.app x) : e ≍ e' := by
  subst hF hG
  obtain ⟨f, g, u, c, t⟩ := e
  obtain ⟨f', g', u', c', t'⟩ := e'
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq h'
  obtain rfl : u = u' := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun x =>
    eq_of_heq (hu x))
  obtain rfl : c = c' := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun x =>
    eq_of_heq (hc x))
  rfl

/-- Equal adjoint equivalences have equal transformations. -/
theorem hom_heq {F F' G G' : A ⥤ᵖ B} (hF : F = F') (hG : G = G')
    {e : Bicategory.Equivalence F G} {e' : Bicategory.Equivalence F' G'} (h : e ≍ e') :
    e.hom ≍ e'.hom := by
  subst hF hG
  rw [eq_of_heq h]

/-- Equal adjoint equivalences have equal restrictions. -/
theorem restrictEquivalence_heq (R : A ⥤ᵖ B) {F F' G G' : B ⥤ᵖ C} (hF : F = F') (hG : G = G')
    {e : Bicategory.Equivalence F G} {e' : Bicategory.Equivalence F' G'} (h : e ≍ e') :
    restrictEquivalence R e ≍ restrictEquivalence R e' := by
  subst hF hG
  rw [eq_of_heq h]

/-- Two successive restrictions are the restriction along the composite. -/
theorem restrictEquivalence_restrictEquivalence (S : A ⥤ᵖ B) (R : B ⥤ᵖ C) {F G : C ⥤ᵖ E}
    (e : Bicategory.Equivalence F G) :
    restrictEquivalence S (restrictEquivalence R e) ≍ restrictEquivalence (S.comp R) e :=
  equivalence_heq (comp_assoc _ _ _) (comp_assoc _ _ _) (preWhisker_preWhisker _ _ _)
    (preWhisker_preWhisker _ _ _) (fun _ => .rfl) fun _ => .rfl

/-- An adjoint equivalence with a given transformation. -/
def withHom {a b : A} (f : a ⟶ b) (e : Bicategory.Equivalence a b) (h : e.hom = f) :
    Bicategory.Equivalence a b where
  hom := f
  inv := e.inv
  unit := h ▸ e.unit
  counit := h ▸ e.counit
  left_triangle := by
    subst h
    exact e.left_triangle

theorem withHom_eq {a b : A} (f : a ⟶ b) (e : Bicategory.Equivalence a b) (h : e.hom = f) :
    withHom f e h = e := by
  subst h
  rfl

/-- An adjoint equivalence between equal pseudofunctors, with a given transformation. -/
theorem exists_heq {F F' G G' : A ⥤ᵖ B} (hF : F = F') (hG : G = G')
    (e : Bicategory.Equivalence F G) (f : F' ⟶ G') (h : e.hom ≍ f) :
    ∃ e' : Bicategory.Equivalence F' G', e'.hom = f ∧ e' ≍ e := by
  subst hF hG
  exact ⟨e, eq_of_heq h, .rfl⟩

end Equality

/-! ### The choice of the inverses -/

section Choice

variable {O : Type uO} (D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u})

/-- Two successive restrictions of strings. -/
theorem restrict_comp_restrict (s : LabelledSimplex O) {m n : ℕ}
    (θ : Fin (m + 1) →o Fin (s.len + 1)) (φ : Fin (n + 1) →o Fin (m + 1)) :
    (restrict D s θ).comp (restrict D ⟨m, s.vert ∘ θ⟩ φ) = restrict D s (θ.comp φ) :=
  let f : (⟨m, s.vert ∘ θ⟩ : LabelledSimplex O) ⟶ s := ⟨SimplexCategory.mkHom θ, fun _ => rfl⟩
  let g : (⟨n, s.vert ∘ θ ∘ φ⟩ : LabelledSimplex O) ⟶ ⟨m, s.vert ∘ θ⟩ :=
    ⟨SimplexCategory.mkHom φ, fun _ => rfl⟩
  (D.map_comp f.op g.op).symm

variable {D} {n : ℕ} {X : (Fin (n + 1) → O) → Type u'} [∀ v, Bicategory.{w', v'} (X v)]
  {P Q : ∀ (s : LabelledSimplex O) (φ : Fin (n + 1) →o Fin (s.len + 1)),
    D.obj (op s) ⥤ᵖ X (s.vert ∘ φ)}

/-- Adjoint equivalences on all simplices whose transformations agree with their restrictions. The
inverses, units and counits can be chosen such that they agree too. -/
theorem exists_restricting
    (hP : ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
      (φ : Fin (n + 1) →o Fin (m + 1)),
      (restrict D s θ).comp (P ⟨m, s.vert ∘ θ⟩ φ) = P s (θ.comp φ))
    (hQ : ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
      (φ : Fin (n + 1) →o Fin (m + 1)),
      (restrict D s θ).comp (Q ⟨m, s.vert ∘ θ⟩ φ) = Q s (θ.comp φ))
    (e : ∀ s φ, Bicategory.Equivalence (P s φ) (Q s φ))
    (he : ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
      (φ : Fin (n + 1) →o Fin (m + 1)),
      (e ⟨m, s.vert ∘ θ⟩ φ).hom.preWhisker (restrict D s θ) ≍ (e s (θ.comp φ)).hom) :
    ∃ e' : ∀ s φ, Bicategory.Equivalence (P s φ) (Q s φ), (∀ s φ, (e' s φ).hom = (e s φ).hom) ∧
      ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
        (φ : Fin (n + 1) →o Fin (m + 1)),
        restrictEquivalence (restrict D s θ) (e' ⟨m, s.vert ∘ θ⟩ φ) ≍ e' s (θ.comp φ) := by
  have h (s : LabelledSimplex O) (φ : Fin (n + 1) →o Fin (s.len + 1)) :
      ∃ e' : Bicategory.Equivalence (P s φ) (Q s φ), e'.hom = (e s φ).hom ∧
        e' ≍ restrictEquivalence (restrict D s φ) (e ⟨n, s.vert ∘ φ⟩ OrderHom.id) :=
    exists_heq (hP s φ OrderHom.id) (hQ s φ OrderHom.id) _ _ (he s φ OrderHom.id)
  choose e' h₁ h₂ using h
  refine ⟨e', h₁, fun s m θ φ => ?_⟩
  refine (restrictEquivalence_heq _ (hP ⟨m, s.vert ∘ θ⟩ φ OrderHom.id).symm
    (hQ ⟨m, s.vert ∘ θ⟩ φ OrderHom.id).symm (h₂ ⟨m, s.vert ∘ θ⟩ φ)).trans ?_
  refine (restrictEquivalence_restrictEquivalence _ _ _).trans ?_
  rw [restrict_comp_restrict]
  exact (h₂ s (θ.comp φ)).symm

end Choice

/-! ### Composites and identities -/

section Composites

variable {𝒯 : AlgebraicTricategory.{w', v', u', u₀}}

section Equalities

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B] (R : A ⥤ᵖ B)
  {a b c : 𝒯.Obj}

/-- Values of composites, with identities between. -/
theorem map₂_between {A E : Type*} [Bicategory A] [Bicategory E] (C : A ⥤ᵖ E) {x y : A}
    {f g h : x ⟶ y} (r : f ⟶ g) (p : g ⟶ h) {k : C.obj x ⟶ C.obj y} (z : C.map h ⟶ k)
    {i : g ⟶ g} (hi : i = 𝟙 g) {j : f ⟶ f} (hj : j = 𝟙 f) :
    C.map₂ r ≫ C.map₂ i ≫ C.map₂ p ≫ z = C.map₂ j ≫ C.map₂ (r ≫ p) ≫ z := by
  subst hi hj
  simp

/-- The composite of two pseudofunctors to a tricategory, restricted. -/
theorem comp_tensor (P : B ⥤ᵖ 𝒯.Hom a b) (Q : B ⥤ᵖ 𝒯.Hom b c) :
    R.comp (tensor P Q) = tensor (R.comp P) (R.comp Q) := by
  refine Bicat.pseudofunctor_ext rfl HEq.rfl HEq.rfl
    (heq_of_eq (funext fun X => Iso.ext ?_))
    (heq_of_eq (funext fun X => funext fun Y => funext fun Z => funext fun f => funext fun g =>
      Iso.ext ?_))
  · refine map₂_between (𝒯.comp a b c)
      (P.map₂ (R.mapId X).hom ×ₘ Q.map₂ (R.mapId X).hom)
      ((P.mapId (R.obj X)).hom ×ₘ (Q.mapId (R.obj X)).hom)
      ((𝒯.comp a b c).mapId (P.obj (R.obj X), Q.obj (R.obj X))).hom ?_ ?_
    · exact Prod.ext (P.map₂_id _) (Q.map₂_id _)
    · exact Prod.ext ((congrArg P.map₂ (R.map₂_id _)).trans (P.map₂_id _))
        ((congrArg Q.map₂ (R.map₂_id _)).trans (Q.map₂_id _))
  · refine map₂_between (𝒯.comp a b c)
      (P.map₂ (R.mapComp f g).hom ×ₘ Q.map₂ (R.mapComp f g).hom)
      ((P.mapComp (R.map f) (R.map g)).hom ×ₘ (Q.mapComp (R.map f) (R.map g)).hom)
      ((𝒯.comp a b c).mapComp (P.map (R.map f) ×ₘ Q.map (R.map f))
        (P.map (R.map g) ×ₘ Q.map (R.map g))).hom ?_ ?_
    · exact Prod.ext (P.map₂_id _) (Q.map₂_id _)
    · exact Prod.ext ((congrArg P.map₂ (R.map₂_id _)).trans (P.map₂_id _))
        ((congrArg Q.map₂ (R.map₂_id _)).trans (Q.map₂_id _))

/-- The constant pseudofunctor at the identity, restricted. -/
theorem comp_identity (a : 𝒯.Obj) : R.comp (identity B a) = identity A a := by
  refine Bicat.pseudofunctor_ext rfl HEq.rfl HEq.rfl
    (heq_of_eq (funext fun X => Iso.ext ?_))
    (heq_of_eq (funext fun X => funext fun Y => funext fun Z => funext fun f => funext fun g =>
      Iso.ext ?_))
  · exact (congrArg (· ≫ ((identity A a).mapId X).hom) ((𝒯.id a).map₂_id (𝟙 pt))).trans
      (Category.id_comp _)
  · exact (congrArg (· ≫ ((identity A a).mapComp f g).hom) ((𝒯.id a).map₂_id (𝟙 pt))).trans
      (Category.id_comp _)

end Equalities

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}} {obj : O → 𝒯.Obj}
  {hom : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)}, i ≤ j →
    (D.obj (op s) ⥤ᵖ 𝒯.Hom (obj (s.vert i)) (obj (s.vert j)))}
  (hom_restrict : ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j),
    (restrict D s θ).comp (hom ⟨m, s.vert ∘ θ⟩ ij) = hom s (θ.monotone ij))

section Tensor

variable
  (χ : ∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k),
    Bicategory.Equivalence (tensor (hom s ij) (hom s jk)) (hom s (ij.trans jk)))
  (χ_restrict : ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k),
    (χ ⟨m, s.vert ∘ θ⟩ ij jk).hom.preWhisker (restrict D s θ) ≍
      (χ s (θ.monotone ij) (θ.monotone jk)).hom)

include hom_restrict in
/-- Composites agree with their restrictions. -/
theorem tensor_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    (restrict D s θ).comp (tensor (hom ⟨m, s.vert ∘ θ⟩ ij) (hom ⟨m, s.vert ∘ θ⟩ jk)) =
      tensor (hom s (θ.monotone ij)) (hom s (θ.monotone jk)) :=
  (comp_tensor _ _ _).trans (congrArg₂ tensor (hom_restrict s θ ij) (hom_restrict s θ jk))

include hom_restrict χ_restrict in
theorem exists_composites : ∃ χ' : ∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j)
      (jk : j ≤ k), Bicategory.Equivalence (tensor (hom s ij) (hom s jk)) (hom s (ij.trans jk)),
    (∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k),
      (χ' s ij jk).hom = (χ s ij jk).hom) ∧
    ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) {i j k : Fin (m + 1)}
      (ij : i ≤ j) (jk : j ≤ k), restrictEquivalence (restrict D s θ) (χ' ⟨m, s.vert ∘ θ⟩ ij jk) ≍
        χ' s (θ.monotone ij) (θ.monotone jk) := by
  have h₀ : (0 : Fin 3) ≤ 1 := by decide
  have h₁ : (1 : Fin 3) ≤ 2 := by decide
  obtain ⟨e, he, h⟩ := exists_restricting (D := D) (n := 2)
    (X := fun v => 𝒯.Hom (obj (v 0)) (obj (v 2)))
    (P := fun s φ => tensor (hom s (φ.monotone h₀)) (hom s (φ.monotone h₁)))
    (Q := fun s φ => hom s (φ.monotone (h₀.trans h₁)))
    (fun s m θ φ => tensor_restrict hom_restrict s θ _ _) (fun s m θ φ => hom_restrict s θ _)
    (fun s φ => χ s (φ.monotone h₀) (φ.monotone h₁)) fun s m θ φ => χ_restrict s θ _ _
  refine ⟨fun s i j k ij jk => e s (SimplexCategory.mkOfLeComp i j k ij jk).toOrderHom,
    fun s i j k ij jk => he s _, fun s m θ i j k ij jk => (h s θ _).trans ?_⟩
  have hφ : θ.comp (SimplexCategory.mkOfLeComp i j k ij jk).toOrderHom =
      (SimplexCategory.mkOfLeComp _ _ _ (θ.monotone ij) (θ.monotone jk)).toOrderHom :=
    OrderHom.ext _ _ (funext fun x => match x with
      | 0 | 1 | 2 => rfl)
  rw [hφ]
  exact .rfl

/-- Comparisons of composites with given transformations, whose inverses, units and counits agree
with their restrictions. -/
def composites (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    Bicategory.Equivalence (tensor (hom s ij) (hom s jk)) (hom s (ij.trans jk)) :=
  withHom (χ s ij jk).hom ((exists_composites hom_restrict χ χ_restrict).choose s ij jk)
    ((exists_composites hom_restrict χ χ_restrict).choose_spec.1 s ij jk)

theorem composites_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    restrictEquivalence (restrict D s θ)
        (composites hom_restrict χ χ_restrict ⟨m, s.vert ∘ θ⟩ ij jk) ≍
      composites hom_restrict χ χ_restrict s (θ.monotone ij) (θ.monotone jk) := by
  unfold composites
  rw [withHom_eq, withHom_eq]
  exact (exists_composites hom_restrict χ χ_restrict).choose_spec.2 s θ ij jk

end Tensor

section Identity

variable
  (ι : ∀ (s : LabelledSimplex O) (i : Fin (s.len + 1)),
    Bicategory.Equivalence (identity _ (obj (s.vert i))) (hom s (le_refl i)))
  (ι_restrict : ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    (i : Fin (m + 1)), (ι ⟨m, s.vert ∘ θ⟩ i).hom.preWhisker (restrict D s θ) ≍ (ι s (θ i)).hom)

include hom_restrict ι_restrict in
theorem exists_units : ∃ ι' : ∀ (s : LabelledSimplex O) (i : Fin (s.len + 1)),
      Bicategory.Equivalence (identity _ (obj (s.vert i))) (hom s (le_refl i)),
    (∀ (s : LabelledSimplex O) (i : Fin (s.len + 1)), (ι' s i).hom = (ι s i).hom) ∧
    ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) (i : Fin (m + 1)),
      restrictEquivalence (restrict D s θ) (ι' ⟨m, s.vert ∘ θ⟩ i) ≍ ι' s (θ i) := by
  obtain ⟨e, he, h⟩ := exists_restricting (D := D) (n := 0)
    (X := fun v => 𝒯.Hom (obj (v 0)) (obj (v 0)))
    (P := fun s φ => identity _ (obj (s.vert (φ 0)))) (Q := fun s φ => hom s (le_refl (φ 0)))
    (fun s m θ φ => comp_identity _ _) (fun s m θ φ => hom_restrict s θ _)
    (fun s φ => ι s (φ 0)) fun s m θ φ => ι_restrict s θ _
  exact ⟨fun s i => e s (OrderHom.const _ i), fun s i => he s _, fun s m θ i => h s θ _⟩

/-- Comparisons of identities with given transformations, whose inverses, units and counits agree
with their restrictions. -/
def units (s : LabelledSimplex O) (i : Fin (s.len + 1)) :
    Bicategory.Equivalence (identity _ (obj (s.vert i))) (hom s (le_refl i)) :=
  withHom (ι s i).hom ((exists_units hom_restrict ι ι_restrict).choose s i)
    ((exists_units hom_restrict ι ι_restrict).choose_spec.1 s i)

theorem units_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    (i : Fin (m + 1)) :
    restrictEquivalence (restrict D s θ) (units hom_restrict ι ι_restrict ⟨m, s.vert ∘ θ⟩ i) ≍
      units hom_restrict ι ι_restrict s (θ i) := by
  unfold units
  rw [withHom_eq, withHom_eq]
  exact (exists_units hom_restrict ι ι_restrict).choose_spec.2 s θ i

end Identity

end Composites

/-! ### The transformations of a trifunctor -/

section Trifunctor

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}}
  {𝒯 : AlgebraicTricategory.{w', v', u', u₀}} (E : Trifunctor D 𝒯) (s : LabelledSimplex O) {m : ℕ}
  (θ : Fin (m + 1) →o Fin (s.len + 1))

/-- The transformations `χ` agree with their restrictions. -/
theorem χ_hom_restrict {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    (E.χ ⟨m, s.vert ∘ θ⟩ ij jk).hom.preWhisker (restrict D s θ) ≍
      (E.χ s (θ.monotone ij) (θ.monotone jk)).hom :=
  hom_heq (tensor_restrict E.hom_restrict s θ ij jk) (E.hom_restrict s θ _) (E.χ_restrict s θ ij jk)

/-- The transformations `ι` agree with their restrictions. -/
theorem ι_hom_restrict (i : Fin (m + 1)) :
    (E.ι ⟨m, s.vert ∘ θ⟩ i).hom.preWhisker (restrict D s θ) ≍ (E.ι s (θ i)).hom :=
  hom_heq (comp_identity _ _) (E.hom_restrict s θ _) (E.ι_restrict s θ i)

end Trifunctor

end StatementNotions.Trifunctor
