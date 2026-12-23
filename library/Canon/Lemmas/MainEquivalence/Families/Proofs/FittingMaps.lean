import Canon.Lemmas.MainEquivalence.Families.Proofs.CommutingPositions
import Canon.Lemmas.MainEquivalence.Families.Proofs.StartedComparisons

/-!
# Maps of readings that fit to comparisons

Let two arrows go to the objects of a comparison.  A map of the readings of their sources fits to
the comparison if it commutes with the readings of the arrows.  If the reading of the second arrow
is invertible then there is one such map.  Comparisons whose maps fit at the operations out of a
tuple commute with the two arrows.

## Main results

* `SatakeTheory.MainEquivalence.Comparison.existsUnique_fits`: there is one map that fits.
* `SatakeTheory.MainEquivalence.Comparison.map_comp_app_of_fits`: comparisons commute with arrows if
  their maps fit.
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ y₁ z₁ : 𝒴₁} {x₂ y₂ z₂ : 𝒴₂}

section Pulls

variable {ρ σ τ : Operation π}

/-- A map between inverse images is the inverse image of one map, if these are full. -/
theorem exists_pullImaged_heq (u : ρ ⟶ σ) (hu : (pullImaged (hlift := hlift) (hfac := hfac) u).Full)
    {x y : ((SSet.truncation 2).obj (ImagedTuples hlift hfac σ)).HomotopyCategory} {x' y'}
    (hx : x' = (pullImaged u).obj x) (hy : y' = (pullImaged u).obj y) {m n : FinPtd.{u + 1}}
    {f : m ⟶ n} {g : x' ⟶ y'} (hg : (imagedIndex hlift hfac ρ).IsHomLift f g) :
    ∃ g' : x ⟶ y, g ≍ (pullImaged u).map g' ∧ (imagedIndex hlift hfac σ).IsHomLift f g' := by
  subst hx hy
  obtain ⟨g, rfl⟩ := (pullImaged u).map_surjective g
  exact ⟨g, HEq.rfl, LanglandsTheory.isHomLift_of_map (pullImaged_index u) hg⟩

/-- Inverse images lie over the same maps. -/
theorem isHomLift_of_heq (u : ρ ⟶ σ)
    {x y : ((SSet.truncation 2).obj (ImagedTuples hlift hfac σ)).HomotopyCategory} {x' y'}
    (hx : x' = (pullImaged u).obj x) (hy : y' = (pullImaged u).obj y) {m n : FinPtd.{u + 1}}
    {f : m ⟶ n} {g : x ⟶ y} {g' : x' ⟶ y'} (h : g' ≍ (pullImaged u).map g)
    (hg : (imagedIndex hlift hfac σ).IsHomLift f g) :
    (imagedIndex hlift hfac ρ).IsHomLift f g' := by
  obtain ⟨g'', h', hg'⟩ := exists_heq_pullImaged u hx hy hg
  exact eq_of_heq (h.trans h'.symm) ▸ hg'

/-- Inverse images of inverse images. -/
theorem heq_pullImaged_comp (u : ρ ⟶ σ) (v : σ ⟶ τ)
    {x y : ((SSet.truncation 2).obj (ImagedTuples hlift hfac τ)).HomotopyCategory} {x' y'}
    (hx : x' = (pullImaged v).obj x) (hy : y' = (pullImaged v).obj y) {f : x ⟶ y} {g : x' ⟶ y'}
    (h : g ≍ (pullImaged v).map f) : (pullImaged u).map g ≍ (pullImaged (u ≫ v)).map f :=
  (map_heq _ hx hy h).trans (Functor.hcongr_hom (pullImaged_comp u v) f).symm

end Pulls

section Singles

variable {t t' : O} (g : t ⟶ t') {i : Fin (π.obj t).card} {j : Fin (π.obj t').card}
  (hij : ∀ l, InfinityCat.positionMap π g l = some j → l = i) {ρ σ : Operation π}

/-- A map of tuples under which one position goes to a given one. -/
def RootTuple.singleHom {u : ρ ⟶ Operation.identity t i} {w : ρ ⟶ Operation.identity t' j}
    (h : u.pre ≫ g = w.pre) (h' : g ≫ w.post = u.post) :
    RootTuple.single u ⟶ RootTuple.single w where
  map := PartTuple.homMk g fun _ hl => Option.bind_eq_none_iff.2 fun _ hl' =>
    PartTuple.select_ofSet.2 fun e =>
      PartTuple.select_ofSet.1 hl (hij _ (hl'.trans (congrArg some e)))
  pre_map := h
  map_post := h'

end Singles

namespace Comparison

/-- Comparisons at single positions are inverse images of each other. -/
theorem app_single_heq (d : Comparison R₁ R₂ Z x₁ x₂) {ρ σ : Operation π} (hρ : Z ρ) (hσ : Z σ)
    (v : ρ ⟶ σ) {t : O} {i : Fin (π.obj t).card} {u : σ ⟶ Operation.identity t i}
    {u' : ρ ⟶ Operation.identity t i} (hu : v ≫ u = u') (h₁ h₂) :
    d.app hρ (RootTuple.single u') h₁ h₂ ≍
      (pullImaged v).map (d.app hσ (RootTuple.single u) h₁ h₂) := by
  subst hu
  exact d.along hρ hσ v (RootTuple.single u) h₁ h₂

/-- **A map of readings fits to a comparison** of the targets of two arrows. -/
def Fits (d : Comparison R₁ R₂ Z y₁ y₂) {ρ : Operation π} (hρ : Z ρ) {Y Y' : RootTuple ρ}
    (f : Y ⟶ Y') {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂}
    (e₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁)
    (e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂) {h₁ h₂}
    (φ : (R₁.read ρ).obj ⟨Y, x₁, h₁⟩ ⟶ (R₂.read ρ).obj ⟨Y, x₂, h₂⟩) : Prop :=
  ∀ h₁' h₂', (R₁.read ρ).map (⟨f, a₁, e₁⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨Y', y₁, h₁'⟩) ≫
      d.app hρ Y' h₁' h₂' =
    φ ≫ (R₂.read ρ).map (⟨f, a₂, e₂⟩ : (⟨Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨Y', y₂, h₂'⟩)

section

variable {d : Comparison R₁ R₂ Z y₁ y₂} {ρ σ : Operation π} {hρ : Z ρ} {hσ : Z σ} (v : ρ ⟶ σ)
  {Y Y' : RootTuple σ} {f : Y ⟶ Y'} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂}
  {e₁ : P₁.IsHomLift ((RootTuple.operator σ).map f) a₁}
  {e₂ : P₂.IsHomLift ((RootTuple.operator σ).map f) a₂} {h₁ h₂}
  {φ : (R₁.read σ).obj ⟨Y, x₁, h₁⟩ ⟶ (R₂.read σ).obj ⟨Y, x₂, h₂⟩}
  {φ' : (R₁.read ρ).obj ⟨(RootTuple.along v).obj Y, x₁, h₁⟩ ⟶
    (R₂.read ρ).obj ⟨(RootTuple.along v).obj Y, x₂, h₂⟩}

/-- The two composites are compatible with inverse images. -/
private theorem fits_aux (hφ : φ' ≍ (pullImaged v).map φ) (h₁' h₂') :
    (R₁.read ρ).map (⟨(RootTuple.along v).map f, a₁, e₁⟩ :
        (⟨(RootTuple.along v).obj Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶
          ⟨(RootTuple.along v).obj Y', y₁, h₁'⟩) ≫ d.app hρ ((RootTuple.along v).obj Y') h₁' h₂' ≍
      (pullImaged v).map ((R₁.read σ).map (⟨f, a₁, e₁⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶
        ⟨Y', y₁, h₁'⟩) ≫ d.app hσ Y' h₁' h₂') ∧
    φ' ≫ (R₂.read ρ).map (⟨(RootTuple.along v).map f, a₂, e₂⟩ :
        (⟨(RootTuple.along v).obj Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶
          ⟨(RootTuple.along v).obj Y', y₂, h₂'⟩) ≍
      (pullImaged v).map (φ ≫ (R₂.read σ).map (⟨f, a₂, e₂⟩ : (⟨Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶
        ⟨Y', y₂, h₂'⟩)) := by
  rw [Functor.map_comp, Functor.map_comp]
  exact ⟨heq_comp (Functor.congr_obj (R₁.moveBase_read v) ⟨Y, x₁, h₁⟩)
      (Functor.congr_obj (R₁.moveBase_read v) ⟨Y', y₁, h₁'⟩)
      (Functor.congr_obj (R₂.moveBase_read v) ⟨Y', y₂, h₂'⟩)
      (Functor.hcongr_hom (R₁.moveBase_read v)
        (⟨f, a₁, e₁⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨Y', y₁, h₁'⟩))
      (d.along hρ hσ v Y' _ _),
    heq_comp (Functor.congr_obj (R₁.moveBase_read v) ⟨Y, x₁, h₁⟩)
      (Functor.congr_obj (R₂.moveBase_read v) ⟨Y, x₂, h₂⟩)
      (Functor.congr_obj (R₂.moveBase_read v) ⟨Y', y₂, h₂'⟩) hφ
      (Functor.hcongr_hom (R₂.moveBase_read v)
        (⟨f, a₂, e₂⟩ : (⟨Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨Y', y₂, h₂'⟩))⟩

/-- Inverse images of maps that fit do so. -/
theorem Fits.along (h : d.Fits hσ f e₁ e₂ φ) (hφ : φ' ≍ (pullImaged v).map φ) :
    d.Fits hρ ((RootTuple.along v).map f) e₁ e₂ φ' := fun h₁' h₂' => by
  obtain ⟨l, r⟩ := fits_aux (d := d) (hρ := hρ) (hσ := hσ) (e₁ := e₁) (e₂ := e₂) v hφ h₁' h₂'
  exact eq_of_heq (l.trans ((heq_of_eq (congrArg (pullImaged v).map (h h₁' h₂'))).trans r.symm))

/-- Inverse images of maps that fit do so, at single positions. -/
theorem Fits.along_single {t t' : O} {g : t ⟶ t'} {i j} {hij} {u : σ ⟶ Operation.identity t i}
    {w : σ ⟶ Operation.identity t' j} {u' : ρ ⟶ Operation.identity t i}
    {w' : ρ ⟶ Operation.identity t' j} (hu : v ≫ u = u') (hw : v ≫ w = w') {p p' r r' i₁ i₂ h₁ h₂}
    {φ : (R₁.read σ).obj ⟨RootTuple.single u, x₁, h₁⟩ ⟶
      (R₂.read σ).obj ⟨RootTuple.single u, x₂, h₂⟩}
    {φ' : (R₁.read ρ).obj ⟨RootTuple.single u', x₁, h₁⟩ ⟶
      (R₂.read ρ).obj ⟨RootTuple.single u', x₂, h₂⟩}
    (h : d.Fits hσ (RootTuple.singleHom (u := u) (w := w) g hij p p') (a₁ := a₁) (a₂ := a₂) i₁ i₂ φ)
    (hφ : φ' ≍ (pullImaged v).map φ) :
    d.Fits hρ (RootTuple.singleHom (u := u') (w := w') g hij r r') (a₁ := a₁) (a₂ := a₂) i₁ i₂
      φ' := by
  subst hu hw
  exact h.along v hφ

/-- Maps fit if their inverse images do so, along maps where these lose nothing. -/
theorem Fits.of_along (hv : (pullImaged (hlift := hlift) (hfac := hfac) v).Faithful)
    (h : d.Fits hρ ((RootTuple.along v).map f) e₁ e₂ φ') (hφ : φ' ≍ (pullImaged v).map φ) :
    d.Fits hσ f e₁ e₂ φ := fun h₁' h₂' => by
  obtain ⟨l, r⟩ := fits_aux (d := d) (hρ := hρ) (hσ := hσ) (e₁ := e₁) (e₂ := e₂) v hφ h₁' h₂'
  exact (pullImaged v).map_injective (eq_of_heq (l.symm.trans ((heq_of_eq (h h₁' h₂')).trans r)))

/-- Maps fit at single positions if their inverse images do so, along maps where these lose
nothing. -/
theorem Fits.of_along_single (hv : (pullImaged (hlift := hlift) (hfac := hfac) v).Faithful)
    {t t' : O} {g : t ⟶ t'} {i j} {hij} {u : σ ⟶ Operation.identity t i}
    {w : σ ⟶ Operation.identity t' j} {u' : ρ ⟶ Operation.identity t i}
    {w' : ρ ⟶ Operation.identity t' j} (hu : v ≫ u = u') (hw : v ≫ w = w') {p p' r r' i₁ i₂ h₁ h₂}
    {φ : (R₁.read σ).obj ⟨RootTuple.single u, x₁, h₁⟩ ⟶
      (R₂.read σ).obj ⟨RootTuple.single u, x₂, h₂⟩}
    {φ' : (R₁.read ρ).obj ⟨RootTuple.single u', x₁, h₁⟩ ⟶
      (R₂.read ρ).obj ⟨RootTuple.single u', x₂, h₂⟩}
    (h : d.Fits hρ (RootTuple.singleHom (u := u') (w := w') g hij r r') (a₁ := a₁) (a₂ := a₂) i₁ i₂
      φ') (hφ : φ' ≍ (pullImaged v).map φ) :
    d.Fits hσ (RootTuple.singleHom (u := u) (w := w) g hij p p') (a₁ := a₁) (a₂ := a₂) i₁ i₂ φ := by
  subst hu hw
  exact Fits.of_along v hv h hφ

end

section

variable {d : Comparison R₁ R₂ Z y₁ y₂} {d' : Comparison R₁ R₂ Z z₁ z₂} {ρ : Operation π} {hρ : Z ρ}
  {Y Y' Y'' : RootTuple ρ} {f : Y ⟶ Y'} {f' : Y' ⟶ Y''} {f'' : Y ⟶ Y''} {a₁ : x₁ ⟶ y₁}
  {a₂ : x₂ ⟶ y₂} {b₁ : y₁ ⟶ z₁} {b₂ : y₂ ⟶ z₂} {c₁ : x₁ ⟶ z₁} {c₂ : x₂ ⟶ z₂}
  {i₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁}
  {i₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂}
  {j₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f') b₁}
  {j₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f') b₂}
  {l₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f'') c₁}
  {l₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f'') c₂}
  (hf : f ≫ f' = f'') (h₁ : a₁ ≫ b₁ = c₁) (h₂ : a₂ ≫ b₂ = c₂) {k₁ k₂}
  {φ : (R₁.read ρ).obj ⟨Y, x₁, k₁⟩ ⟶ (R₂.read ρ).obj ⟨Y, x₂, k₂⟩}

include hf h₁ h₂ i₁ i₂ j₁ j₂

/-- Maps that fit do so after further arrows. -/
theorem Fits.comp (hd : d.Commutes d' b₁ b₂) (h : d.Fits hρ f i₁ i₂ φ) :
    d'.Fits hρ f'' l₁ l₂ φ := fun r₁ r₂ => by
  have s₁ := IsHomLift.codomain_eq P₁ ((RootTuple.operator ρ).map f) a₁
  have s₂ := IsHomLift.codomain_eq P₂ ((RootTuple.operator ρ).map f) a₂
  have e := hd.map_comp_app hρ f' s₁ s₂ r₁ r₂ j₁ j₂
  exact (congrArg (· ≫ _) (R₁.map_comp_map i₁ j₁ hf h₁ l₁).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (h s₁ s₂)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (R₂.map_comp_map i₂ j₂ hf h₂ l₂)))))))

/-- Maps that fit after further arrows do so before them, if these have invertible readings. -/
theorem Fits.of_comp (hd : d.Commutes d' b₁ b₂)
    (hb : ∀ r r', Mono ((R₂.read ρ).map (⟨f', b₂, j₂⟩ : (⟨Y', y₂, r⟩ : BaseChange _ P₂) ⟶
      ⟨Y'', z₂, r'⟩))) (h : d'.Fits hρ f'' l₁ l₂ φ) :
    d.Fits hρ f i₁ i₂ φ := fun s₁ s₂ => by
  have r₁ := IsHomLift.codomain_eq P₁ ((RootTuple.operator ρ).map f') b₁
  have r₂ := IsHomLift.codomain_eq P₂ ((RootTuple.operator ρ).map f') b₂
  have := hb s₂ r₂
  have e := hd.map_comp_app hρ f' s₁ s₂ r₁ r₂ j₁ j₂
  refine (cancel_mono ((R₂.read ρ).map (⟨f', b₂, j₂⟩ : (⟨Y', y₂, s₂⟩ : BaseChange _ P₂) ⟶
    ⟨Y'', z₂, r₂⟩))).1 ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (R₁.map_comp_map i₁ j₁ hf h₁ l₁)).trans
      ((h r₁ r₂).trans ((congrArg (_ ≫ ·) (R₂.map_comp_map i₂ j₂ hf h₂ l₂).symm).trans
        (Category.assoc _ _ _).symm)))))

end

/-- **There is one map that fits** if the reading of the second arrow is invertible. -/
theorem existsUnique_fits (d : Comparison R₁ R₂ Z y₁ y₂) {ρ : Operation π} (hρ : Z ρ)
    {Y Y' : RootTuple ρ} {f : Y ⟶ Y'} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂}
    (e₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁)
    (e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂) (h₁ h₂)
    (h : ∀ r r', IsIso ((R₂.read ρ).map (⟨f, a₂, e₂⟩ : (⟨Y, x₂, r⟩ : BaseChange _ P₂) ⟶
      ⟨Y', y₂, r'⟩))) :
    ∃! φ : (R₁.read ρ).obj ⟨Y, x₁, h₁⟩ ⟶ (R₂.read ρ).obj ⟨Y, x₂, h₂⟩,
      (imagedIndex hlift hfac ρ).IsHomLift (𝟙 ((RootTuple.part ρ).obj Y)) φ ∧
        d.Fits hρ f e₁ e₂ φ := by
  have h₁' := IsHomLift.codomain_eq P₁ ((RootTuple.operator ρ).map f) a₁
  have h₂' := IsHomLift.codomain_eq P₂ ((RootTuple.operator ρ).map f) a₂
  let b₁ : (⟨Y, x₁, h₁⟩ : BaseChange (RootTuple.operator ρ) P₁) ⟶ ⟨Y', y₁, h₁'⟩ := ⟨f, a₁, e₁⟩
  let b₂ : (⟨Y, x₂, h₂⟩ : BaseChange (RootTuple.operator ρ) P₂) ⟶ ⟨Y', y₂, h₂'⟩ := ⟨f, a₂, e₂⟩
  let r₁ := (R₁.read ρ).map b₁
  let r₂ := (R₂.read ρ).map b₂
  have := h h₂ h₂'
  have hr₁ : (imagedIndex hlift hfac ρ).IsHomLift ((RootTuple.part ρ).map f) r₁ :=
    isHomLift_of_comp_eq (R₁.read_index ρ) b₁
  have hr₂ : (imagedIndex hlift hfac ρ).IsHomLift ((RootTuple.part ρ).map f) r₂ :=
    isHomLift_of_comp_eq (R₂.read_index ρ) b₂
  have hd := d.isHomLift hρ Y' h₁' h₂'
  have hc : (imagedIndex hlift hfac ρ).IsHomLift ((RootTuple.part ρ).map f)
      (r₁ ≫ d.app hρ Y' h₁' h₂') := by
    rw [← Category.comp_id ((RootTuple.part ρ).map f)]
    infer_instance
  have hs : (imagedIndex hlift hfac ρ).IsStronglyCartesian ((RootTuple.part ρ).map f) r₂ :=
    Functor.IsStronglyCartesian.of_isIso _ _ _
  obtain ⟨φ, ⟨h, e⟩, u⟩ := Functor.IsCartesian.universal_property (p := imagedIndex hlift hfac ρ)
    (f := (RootTuple.part ρ).map f) (φ := r₂) (r₁ ≫ d.app hρ Y' h₁' h₂')
  exact ⟨φ, ⟨h, fun _ _ => e.symm⟩, fun φ' hφ' => u φ' ⟨hφ'.1, (hφ'.2 h₁' h₂').symm⟩⟩

/-- **Comparisons commute with two arrows at a position** under which there is one position, if they
do so at the operations out of the source. -/
theorem map_comp_app_of_fits (hZ : ∀ {S T T' : O} (τ : T ⟶ S) (τ' : T' ⟶ S)
      {s : Fin (π.obj S).card}, Z (operationAt τ s) → Z (operationAt τ' s)) {t t' : O} {g : t ⟶ t'}
    {c : Comparison R₁ R₂ Z x₁ x₂} {d : Comparison R₁ R₂ Z y₁ y₂} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂}
    (ha₁ : P₁.IsHomLift g a₁) (ha₂ : P₂.IsHomLift g a₂) {h₁ : P₁.obj x₁ = t} {h₂ : P₂.obj x₂ = t}
    {h₁' : P₁.obj y₁ = t'} {h₂' : P₂.obj y₂ = t'} {i j}
    (hi : InfinityCat.positionMap π g i = some j)
    (hij : ∀ x, InfinityCat.positionMap π g x = some j → x = i)
    (H : ∀ {S : O} (w : t' ⟶ S) {s} (hw : InfinityCat.positionMap π w j = some s)
      (h : InfinityCat.positionMap π (g ≫ w) i = some s) (hs : Z (operationAt (g ≫ w) s)),
      d.Fits hs (RootTuple.singleHom (u := toInputAt h) (w := toSecond rfl s ≫ toInputAt hw) g hij
          ((Category.id_comp _).trans (Category.comp_id _).symm)
          (congrArg (_ ≫ ·) (Category.comp_id _)))
        ha₁ ha₂ (c.app hs (RootTuple.single (toInputAt h)) h₁ h₂))
    {ρ : Operation π} (hρ : Z ρ) (u : ρ ⟶ Operation.identity t' j) {Y : RootTuple ρ}
    (f : Y ⟶ RootTuple.single u) (k₁ k₂)
    (e₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁)
    (e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂) :
    (R₁.read ρ).map (⟨f, a₁, e₁⟩ : (⟨Y, x₁, k₁⟩ : BaseChange _ P₁) ⟶ ⟨.single u, y₁, h₁'⟩) ≫
        d.app hρ (RootTuple.single u) h₁' h₂' =
      c.app hρ Y k₁ k₂ ≫ (R₂.read ρ).map
        (⟨f, a₂, e₂⟩ : (⟨Y, x₂, k₂⟩ : BaseChange _ P₂) ⟶ ⟨.single u, y₂, h₂'⟩) := by
  obtain rfl : t = Y.tuple.whole := h₁.symm.trans k₁
  have hf : (RootTuple.operator ρ).map f = g :=
    (@IsHomLift.fac _ _ _ _ P₁ _ _ _ _ _ a₁ e₁).trans
      (@IsHomLift.fac _ _ _ _ P₁ _ _ _ _ g a₁ ha₁).symm
  have hpost : g ≫ u.post = Y.post := hf ▸ RootTuple.Hom.map_post f
  have hpre : Y.pre ≫ g = u.pre := hf ▸ RootTuple.Hom.pre_map f
  have h : InfinityCat.positionMap π (g ≫ u.post) i = some ρ.root :=
    (positionMap_comp π g u.post i).trans ((congrArg (Option.bind · _) hi).trans u.map_root)
  let v : ρ ⟶ operationAt (g ≫ u.post) ρ.root :=
    toSecond ((congrArg (Y.pre ≫ ·) hpost).trans Y.fac) ρ.root
  let u' : ρ ⟶ Operation.identity Y.tuple.whole i :=
    ⟨Y.pre, Y.post, (congrArg (Y.pre ≫ ·) (Category.id_comp _)).trans Y.fac,
      (congrArg (InfinityCat.positionMap π · i) hpost.symm).trans h⟩
  have hv : v ≫ toInputAt h = u' :=
    Operation.Hom.ext (Category.comp_id _) ((Category.comp_id _).trans hpost)
  have hv' : v ≫ toSecond rfl ρ.root ≫ toInputAt u.map_root = u :=
    Operation.Hom.ext ((congrArg (Y.pre ≫ ·) (Category.comp_id g)).trans hpre)
      ((Category.comp_id _).trans (Category.comp_id _))
  have H' := (H u.post u.map_root h (hZ ρ.hom _ hρ)).along_single (hρ := hρ) v hv hv' (r := hpre)
    (r' := hpost) (φ' := c.app hρ (RootTuple.single u') k₁ k₂)
    (c.app_single_heq hρ (hZ ρ.hom _ hρ) v hv k₁ k₂)
  let l : Fin (RootTuple.single u).tuple.part.card :=
    ⟨0, (PartTuple.card_ofSet_singleton j).symm ▸ Nat.one_pos⟩
  have hl : (RootTuple.single u).tuple.position l = j := PartTuple.position_mem_ofSet (s := {j}) l
  let s : Y ⟶ RootTuple.single u' :=
    { map := PartTuple.homMk (𝟙 _) fun x hx =>
        (congrArg (Option.bind · _) (congrFun (positionMap_id π Y.tuple.whole) x)).trans
          (PartTuple.select_ofSet.2 fun e => PartTuple.positionMap_ne (RootTuple.Hom.map f) hx l
            ((congrArg (InfinityCat.positionMap π · x) hf).trans ((congrArg
              (InfinityCat.positionMap π g) e).trans (hi.trans (congrArg some hl.symm)))))
      pre_map := Category.comp_id _
      map_post := Category.id_comp _ }
  exact map_comp_app_of_select hρ (s := s) (g := RootTuple.singleHom g hij hpre hpost)
    (RootTuple.hom_ext ((Category.id_comp _).trans hf.symm)) (IsHomLift.id k₁) (IsHomLift.id k₂)
    (H' h₁' h₂') e₁ e₂

end Comparison

end SatakeTheory.MainEquivalence

end
