import Canon.Lemmas.Supergeometry.OpenSub
import Canon.Supergeometry.ModuleSheaf

/-!
# Germs of morphisms of supermanifolds

## Main definitions

* `Supermanifold.LocalHom M N`: morphisms from an open subset of `M` to `N`.
* `Supermanifold.Germ A B`: germs along a subset `A` of such morphisms that send `A` to
  `B`, with their composition.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable {K L M N : Supermanifold.{u}}

theorem Hom.comp_assoc (h : Hom M N) (g : Hom L M) (f : Hom K L) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

/-- The flip is natural. -/
theorem comp_parityHom (f : Hom M N) : f.comp (parityHom M) = (parityHom N).comp f :=
  Hom.ext_of_pullback rfl fun V a =>
    ((f.pullback V).map_parity a).symm.trans (M.restrict_refl _ _).symm

/-- The inclusion of an open subset in a larger one. -/
def inclusion (M : Supermanifold.{u}) {U V : Opens M.space} (h : U ≤ V) : Hom (M.sub U) (M.sub V) :=
  (M.incl U).lift fun x => h x.2

theorem incl_comp_inclusion {U V : Opens M.space} (h : U ≤ V) :
    (M.incl V).comp (M.inclusion h) = M.incl U :=
  incl_comp_lift _ _

theorem Hom.lift_comp (g : Hom L M) {U : Opens M.space} (h : ∀ t, g t ∈ U) (f : Hom K L) :
    (g.lift h).comp f = (g.comp f).lift fun t => h (f t) :=
  incl_comp_injective ((congrArg (Hom.comp · f) (incl_comp_lift g h)).trans
    (incl_comp_lift (g.comp f) fun t => h (f t)).symm)

theorem Hom.lift_congr {f g : Hom L M} (e : f = g) {U : Opens M.space} (h : ∀ t, f t ∈ U)
    (h' : ∀ t, g t ∈ U) : f.lift h = g.lift h' := by
  subst e
  rfl

theorem inclusion_comp_lift (f : Hom L M) {U V : Opens M.space} (h : U ≤ V) (hf : ∀ t, f t ∈ U) :
    (M.inclusion h).comp (f.lift hf) = f.lift fun t => h (hf t) :=
  (Hom.lift_comp _ _ _).trans (Hom.lift_congr (incl_comp_lift f hf) _ _)

theorem inclusion_comp_inclusion {U V W : Opens M.space} (h : U ≤ V) (h' : V ≤ W) :
    (M.inclusion h').comp (M.inclusion h) = M.inclusion (h.trans h') :=
  inclusion_comp_lift _ _ _

/-- The morphisms to `N` that are defined on an open subset of `M`. -/
def LocalHom (M N : Supermanifold.{u}) : Type u :=
  Σ U : Opens M.space, Hom (M.sub U) N

namespace LocalHom

/-- The open subset. -/
abbrev domain (φ : LocalHom M N) : Opens M.space :=
  φ.1

/-- The morphism. -/
abbrev map (φ : LocalHom M N) : Hom (M.sub φ.domain) N :=
  φ.2

/-- A morphism, as one that is defined everywhere. -/
def ofHom (f : Hom M N) : LocalHom M N :=
  ⟨⊤, f.comp (M.incl ⊤)⟩

/-- The composite of two local morphisms, on the largest open subset where it makes sense. -/
def comp (ψ : LocalHom M N) (φ : LocalHom L M) : LocalHom L N :=
  ⟨subImage (Opens.comap φ.map.toContinuousMap ψ.domain),
    ψ.map.comp ((φ.map.comp (L.inclusion (by rintro _ ⟨x, -, rfl⟩; exact x.2))).lift (by
      rintro ⟨_, x, hx, rfl⟩; exact hx))⟩

/-- The image of a set under a local morphism. -/
def image (φ : LocalHom M N) (A : Set M.space) : Set N.space :=
  φ.map '' (Subtype.val ⁻¹' A)

theorem image_ofHom_id (A : Set M.space) : (ofHom (.id M)).image A = A := by
  ext x
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨⟨x, trivial⟩, hx, rfl⟩⟩

/-- Two local morphisms agree near the set `A`. -/
def AgreeNear (A : Set M.space) (φ ψ : LocalHom M N) : Prop :=
  ∃ (U : Opens M.space) (h : U ≤ φ.domain) (h' : U ≤ ψ.domain), A ⊆ U ∧
    φ.map.comp (M.inclusion h) = ψ.map.comp (M.inclusion h')

theorem mem_domain_comp {ψ : LocalHom M N} {φ : LocalHom L M} {x : L.space} :
    x ∈ (ψ.comp φ).domain ↔ ∃ h : x ∈ φ.domain, φ.map ⟨x, h⟩ ∈ ψ.domain := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

/-- The composite of two local morphisms, composed with a morphism to its domain. -/
theorem comp_map_comp_lift (ψ : LocalHom M N) (φ : LocalHom L M) (f : Hom K L)
    (h : ∀ t, f t ∈ (ψ.comp φ).domain) (h' : ∀ t, f t ∈ φ.domain)
    (h'' : ∀ t, φ.map.comp (f.lift h') t ∈ ψ.domain) :
    (ψ.comp φ).map.comp (f.lift h) = ψ.map.comp ((φ.map.comp (f.lift h')).lift h'') := by
  refine (Hom.comp_assoc _ _ _).trans (congrArg ψ.map.comp ?_)
  refine (Hom.lift_comp _ _ _).trans (Hom.lift_congr ?_ _ _)
  exact (Hom.comp_assoc _ _ _).trans (congrArg φ.map.comp (inclusion_comp_lift _ _ _))

theorem image_mono (φ : LocalHom M N) {A B : Set M.space} (h : A ⊆ B) : φ.image A ⊆ φ.image B :=
  Set.image_mono (preimage_mono h)

theorem image_comp (ψ : LocalHom M N) (φ : LocalHom L M) (A : Set L.space) :
    (ψ.comp φ).image A = ψ.image (φ.image A) := by
  ext z
  constructor
  · rintro ⟨⟨_, x, hx, rfl⟩, hA, rfl⟩
    exact ⟨⟨_, hx⟩, ⟨x, hA, rfl⟩, rfl⟩
  · rintro ⟨⟨_, hx⟩, ⟨x, hA, rfl⟩, rfl⟩
    exact ⟨⟨x, mem_domain_comp.2 ⟨x.2, hx⟩⟩, hA, rfl⟩

theorem comp_map_comp_inclusion (ψ : LocalHom M N) (φ : LocalHom L M) {U : Opens L.space}
    (h : U ≤ (ψ.comp φ).domain) (h' : U ≤ φ.domain)
    (h'' : ∀ x, φ.map.comp (L.inclusion h') x ∈ ψ.domain) :
    (ψ.comp φ).map.comp (L.inclusion h) =
      ψ.map.comp ((φ.map.comp (L.inclusion h')).lift h'') :=
  comp_map_comp_lift ψ φ (L.incl U) (fun x => h x.2) (fun x => h' x.2) h''

theorem AgreeNear.refl (φ : LocalHom M N) {A : Set M.space} (h : A ⊆ φ.domain) : φ.AgreeNear A φ :=
  ⟨φ.domain, le_rfl, le_rfl, h, rfl⟩

theorem AgreeNear.symm {φ ψ : LocalHom M N} {A : Set M.space} (h : φ.AgreeNear A ψ) :
    ψ.AgreeNear A φ :=
  let ⟨U, h₁, h₂, hA, e⟩ := h
  ⟨U, h₂, h₁, hA, e.symm⟩

theorem AgreeNear.trans {φ ψ χ : LocalHom M N} {A : Set M.space} (h : φ.AgreeNear A ψ)
    (h' : ψ.AgreeNear A χ) : φ.AgreeNear A χ := by
  obtain ⟨U, h₁, h₂, hA, e⟩ := h
  obtain ⟨V, h₃, h₄, hA', e'⟩ := h'
  refine ⟨U ⊓ V, inf_le_left.trans h₁, inf_le_right.trans h₄, subset_inter hA hA', ?_⟩
  have k : ∀ (φ : LocalHom M N) {W W' : Opens M.space} (h : W' ≤ W) (h' : W ≤ φ.domain),
      φ.map.comp (M.inclusion (h.trans h')) = (φ.map.comp (M.inclusion h')).comp (M.inclusion h) :=
    fun φ _ _ h h' => (congrArg φ.map.comp (inclusion_comp_inclusion h h').symm).trans
      (Hom.comp_assoc _ _ _).symm
  rw [k φ inf_le_left h₁, k χ inf_le_right h₄, e, ← e', ← k ψ, ← k ψ]

theorem AgreeNear.comp {A : Set L.space} {B : Set M.space} {φ φ' : LocalHom L M}
    {ψ ψ' : LocalHom M N} (hψ : ψ.AgreeNear B ψ') (hφ : φ.AgreeNear A φ') (h : φ.image A ⊆ B) :
    (ψ.comp φ).AgreeNear A (ψ'.comp φ') := by
  obtain ⟨U, hU, hU', hAU, e⟩ := hφ
  obtain ⟨V, hV, hV', hBV, e'⟩ := hψ
  let W : Opens L.space := subImage (Opens.comap (φ.map.comp (L.inclusion hU)).toContinuousMap V)
  have hWU : W ≤ U := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have k : ∀ (φ : LocalHom L M) (hU : U ≤ φ.domain), φ.map.comp (L.inclusion (hWU.trans hU)) =
      (φ.map.comp (L.inclusion hU)).comp (L.inclusion hWU) :=
    fun φ hU => (congrArg φ.map.comp (inclusion_comp_inclusion hWU hU).symm).trans
      (Hom.comp_assoc _ _ _).symm
  have hW : ∀ x, (φ.map.comp (L.inclusion hU)).comp (L.inclusion hWU) x ∈ V := by
    rintro ⟨_, x, hx, rfl⟩
    exact hx
  have e₁ : φ.map.comp (L.inclusion (hWU.trans hU)) =
      φ'.map.comp (L.inclusion (hWU.trans hU')) := by
    rw [k φ hU, k φ' hU', e]
  have hφ : ∀ x, φ.map.comp (L.inclusion (hWU.trans hU)) x ∈ V := k φ hU ▸ hW
  have hφ' : ∀ x, φ'.map.comp (L.inclusion (hWU.trans hU')) x ∈ V := e₁ ▸ hφ
  have h₁ : W ≤ (ψ.comp φ).domain := fun x hx =>
    mem_domain_comp.2 ⟨hU (hWU hx), hV (hφ ⟨x, hx⟩)⟩
  have h₂ : W ≤ (ψ'.comp φ').domain := fun x hx =>
    mem_domain_comp.2 ⟨hU' (hWU hx), hV' (hφ' ⟨x, hx⟩)⟩
  refine ⟨W, h₁, h₂, fun x hx => ⟨⟨x, hAU hx⟩, hBV (h ⟨⟨x, hU (hAU hx)⟩, hx, rfl⟩), rfl⟩, ?_⟩
  rw [comp_map_comp_inclusion ψ φ h₁ (hWU.trans hU) fun x => hV (hφ x),
    comp_map_comp_inclusion ψ' φ' h₂ (hWU.trans hU') fun x => hV' (hφ' x),
    ← inclusion_comp_lift _ hV hφ, ← inclusion_comp_lift _ hV' hφ', Hom.lift_congr e₁ hφ hφ',
    ← Hom.comp_assoc, ← Hom.comp_assoc, e']

end LocalHom

/-- The germs along `A` of morphisms from `M` to `N` that send `A` to `B`: morphisms defined near
`A`, of which two are the same germ if they agree near `A`. -/
def Germ (A : Set M.space) (B : Set N.space) : Type u :=
  Quot fun φ ψ : {φ : LocalHom M N // A ⊆ φ.domain ∧ φ.image A ⊆ B} => φ.1.AgreeNear A ψ.1

namespace Germ

variable {A : Set L.space} {B : Set M.space} {C : Set N.space}

theorem mk_eq_mk_iff {φ ψ : {φ : LocalHom L M // A ⊆ φ.domain ∧ φ.image A ⊆ B}} :
    (Quot.mk _ φ : Germ A B) = Quot.mk _ ψ ↔ φ.1.AgreeNear A ψ.1 := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  have e : Equivalence fun φ ψ : {φ : LocalHom L M // A ⊆ φ.domain ∧ φ.image A ⊆ B} =>
      φ.1.AgreeNear A ψ.1 := ⟨fun φ => .refl φ.1 φ.2.1, .symm, .trans⟩
  exact e.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- The composite of two germs. -/
def comp (ψ : Germ B C) (φ : Germ A B) : Germ A C :=
  Quot.map₂ (fun ψ φ => ⟨ψ.1.comp φ.1, fun x hx => LocalHom.mem_domain_comp.2
      ⟨φ.2.1 hx, ψ.2.1 (φ.2.2 ⟨_, hx, rfl⟩)⟩, by
        rintro _ ⟨⟨_, x, hx, rfl⟩, hA, rfl⟩
        exact ψ.2.2 ⟨_, φ.2.2 ⟨x, hA, rfl⟩, rfl⟩⟩)
    (fun ψ φ _ h => (LocalHom.AgreeNear.refl ψ.1 ψ.2.1).comp h φ.2.2)
    (fun _ _ φ h => h.comp (.refl φ.1 φ.2.1) φ.2.2) ψ φ

/-- The identity, as a germ along a subset. -/
def ofSubset {A A' : Set L.space} (h : A ⊆ A') : Germ A A' :=
  Quot.mk _ ⟨.ofHom (.id L), fun _ _ => trivial, by rintro _ ⟨x, hx, rfl⟩; exact h hx⟩

/-- The identity germ. -/
def id (A : Set L.space) : Germ A A :=
  ofSubset subset_rfl

/-- The map of points that belongs to a germ. -/
def toFun (φ : Germ A B) : A → B :=
  Quot.lift (fun φ x => ⟨φ.1.map ⟨x, φ.2.1 x.2⟩, φ.2.2 ⟨_, x.2, rfl⟩⟩) (fun φ ψ h => by
    obtain ⟨U, h₁, h₂, hA, e⟩ := h
    exact funext fun x => Subtype.ext (congrArg (fun k : Hom (L.sub U) M => k ⟨x, hA x.2⟩) e)) φ

/-- A germ of a map of families over the morphism `f` of their parameter spaces is fibrewise
invertible on the points: it maps the part of `A` over each parameter bijectively to the part of `B`
over the image of the parameter. -/
def IsFibrewise {P Q : Supermanifold.{u}} (p : Hom L P) (q : Hom M Q) (f : Hom P Q) (φ : Germ A B) :
    Prop :=
  ∀ s, BijOn φ.toFun {x | p x = s} {y | q y = f s}

theorem toFun_comp (ψ : Germ B C) (φ : Germ A B) (x : A) :
    (ψ.comp φ).toFun x = ψ.toFun (φ.toFun x) := by
  obtain ⟨ψ, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨φ, rfl⟩ := Quot.exists_rep φ
  rfl

theorem IsFibrewise.comp {P P' P'' : Supermanifold.{u}} {p'' : Hom L P''} {p' : Hom M P'}
    {p : Hom N P} {f : Hom P' P} {g : Hom P'' P'} {ψ : Germ B C} {φ : Germ A B}
    (hψ : ψ.IsFibrewise p' p f) (hφ : φ.IsFibrewise p'' p' g) :
    (ψ.comp φ).IsFibrewise p'' p (f.comp g) := fun s =>
  (funext (toFun_comp ψ φ) : (ψ.comp φ).toFun = ψ.toFun ∘ φ.toFun) ▸ (hψ (g s)).comp (hφ s)

variable {A' : Set K.space}

theorem comp_assoc (χ : Germ B C) (ψ : Germ A B) (φ : Germ A' A) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  obtain ⟨χ, rfl⟩ := Quot.exists_rep χ
  obtain ⟨ψ, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨φ, rfl⟩ := Quot.exists_rep φ
  refine Quot.sound ?_
  let U := ((χ.1.comp ψ.1).comp φ.1).domain
  have h₁ : ∀ x : U, x.1 ∈ φ.1.domain := fun x => (LocalHom.mem_domain_comp.1 x.2).1
  let f := φ.1.map.comp ((K.incl U).lift h₁)
  have h₂ : ∀ x, f x ∈ (χ.1.comp ψ.1).domain := fun x => (LocalHom.mem_domain_comp.1 x.2).2
  have h₃ : ∀ x, f x ∈ ψ.1.domain := fun x => (LocalHom.mem_domain_comp.1 (h₂ x)).1
  let g := ψ.1.map.comp (f.lift h₃)
  have h₄ : ∀ x, g x ∈ χ.1.domain := fun x => (LocalHom.mem_domain_comp.1 (h₂ x)).2
  have h₅ : ∀ x : U, x.1 ∈ (ψ.1.comp φ.1).domain := fun x =>
    LocalHom.mem_domain_comp.2 ⟨h₁ x, h₃ x⟩
  have e : (ψ.1.comp φ.1).map.comp ((K.incl U).lift h₅) = g :=
    LocalHom.comp_map_comp_lift ψ.1 φ.1 _ h₅ h₁ h₃
  have h₆ : U ≤ (χ.1.comp (ψ.1.comp φ.1)).domain := fun x hx =>
    LocalHom.mem_domain_comp.2 ⟨h₅ ⟨x, hx⟩, h₄ ⟨x, hx⟩⟩
  refine ⟨U, le_rfl, h₆, fun x hx => LocalHom.mem_domain_comp.2 ⟨φ.2.1 hx,
    LocalHom.mem_domain_comp.2 ⟨ψ.2.1 (φ.2.2 ⟨_, hx, rfl⟩),
      χ.2.1 (ψ.2.2 ⟨_, φ.2.2 ⟨_, hx, rfl⟩, rfl⟩)⟩⟩, ?_⟩
  have e₁ := (LocalHom.comp_map_comp_lift (χ.1.comp ψ.1) φ.1 (K.incl U) (fun x => x.2) h₁ h₂).trans
    (LocalHom.comp_map_comp_lift χ.1 ψ.1 f h₂ h₃ h₄)
  have e₂ := LocalHom.comp_map_comp_lift χ.1 (ψ.1.comp φ.1) (K.incl U) (fun x => h₆ x.2) h₅
    (e ▸ h₄)
  exact e₁.trans ((congrArg χ.1.map.comp (Hom.lift_congr e _ h₄)).symm.trans e₂.symm)

theorem ofSubset_comp_mk {B' : Set M.space} (h : B ⊆ B')
    (φ : {φ : LocalHom L M // A ⊆ φ.domain ∧ φ.image A ⊆ B}) :
    (ofSubset h).comp (Quot.mk _ φ) = Quot.mk _ ⟨φ.1, φ.2.1, φ.2.2.trans h⟩ := by
  refine Quot.sound ⟨φ.1.domain, fun x hx => LocalHom.mem_domain_comp.2 ⟨hx, trivial⟩, le_rfl,
    φ.2.1, ?_⟩
  refine (LocalHom.comp_map_comp_lift (.ofHom (.id M)) φ.1 (L.incl φ.1.domain) (fun x =>
    LocalHom.mem_domain_comp.2 ⟨x.2, trivial⟩) (fun x => x.2) fun _ => trivial).trans ?_
  exact incl_comp_lift _ _

theorem id_comp (φ : Germ A B) : (Germ.id B).comp φ = φ := by
  obtain ⟨φ, rfl⟩ := Quot.exists_rep φ
  exact ofSubset_comp_mk subset_rfl φ

theorem mk_comp_ofSubset {A' : Set L.space} (φ : {φ : LocalHom L M // A ⊆ φ.domain ∧ φ.image A ⊆ B})
    (h : A' ⊆ A) : Germ.comp (Quot.mk _ φ) (ofSubset h) =
      Quot.mk _ ⟨φ.1, h.trans φ.2.1, (image_mono (preimage_mono h)).trans φ.2.2⟩ := by
  refine Quot.sound ⟨φ.1.domain, fun x hx => LocalHom.mem_domain_comp.2 ⟨trivial, hx⟩, le_rfl,
    h.trans φ.2.1, ?_⟩
  refine (LocalHom.comp_map_comp_lift φ.1 (.ofHom (.id L)) (L.incl φ.1.domain) (fun x =>
    LocalHom.mem_domain_comp.2 ⟨trivial, x.2⟩) (fun _ => trivial) fun x => x.2).trans ?_
  exact congrArg φ.1.map.comp (Hom.lift_congr (incl_comp_lift (L.incl φ.1.domain) (U := ⊤) _) _ _)

theorem comp_id (φ : Germ A B) : φ.comp (Germ.id A) = φ := by
  obtain ⟨φ, rfl⟩ := Quot.exists_rep φ
  exact mk_comp_ofSubset φ subset_rfl

theorem isFibrewise_ofSubset {P : Supermanifold.{u}} (p : Hom L P) {A A' : Set L.space} (h : A ⊆ A')
    (h' : A' ⊆ A) : (ofSubset h).IsFibrewise p p (.id P) := fun _ =>
  ⟨fun _ hx => hx, fun _ _ _ _ e => Subtype.ext (congrArg (fun y => y.1) e),
    fun y hy => ⟨⟨y.1, h' y.2⟩, hy, rfl⟩⟩

theorem isFibrewise_id {P : Supermanifold.{u}} (p : Hom L P) (A : Set L.space) :
    (Germ.id A).IsFibrewise p p (.id P) := fun _ => bijOn_id _

theorem ofSubset_comp_ofSubset {A A' A'' : Set L.space} (h : A ⊆ A') (h' : A' ⊆ A'') :
    (ofSubset h').comp (ofSubset h) = ofSubset (h.trans h') :=
  mk_comp_ofSubset _ h

theorem comp_ofSubset_comp_ofSubset {A' : Set L.space} (φ : Germ A B) (h : A ⊆ A') (h' : A' ⊆ A) :
    (φ.comp (ofSubset h')).comp (ofSubset h) = φ := by
  rw [comp_assoc, ofSubset_comp_ofSubset]
  exact φ.comp_id

/-- The flip, which changes the sign of odd functions, as a germ. -/
def flip (A : Set L.space) : Germ A A :=
  Quot.mk _ ⟨.ofHom (parityHom L), fun _ _ => trivial, by rintro _ ⟨x, hx, rfl⟩; exact hx⟩

theorem isFibrewise_flip {P : Supermanifold.{u}} (p : Hom L P) (A : Set L.space) :
    (flip A).IsFibrewise p p (parityHom P) := fun _ => bijOn_id _

theorem comp_flip (φ : Germ A B) : φ.comp (flip A) = (flip B).comp φ := by
  obtain ⟨φ, rfl⟩ := Quot.exists_rep φ
  let U := φ.1.domain
  have h : ∀ x : U, (parityHom L).comp (L.incl U) x ∈ U := fun x => x.2
  have h₁ : U ≤ (φ.1.comp (.ofHom (parityHom L))).domain := fun x hx =>
    LocalHom.mem_domain_comp.2 ⟨trivial, hx⟩
  have h₂ : U ≤ ((LocalHom.ofHom (parityHom M)).comp φ.1).domain := fun x hx =>
    LocalHom.mem_domain_comp.2 ⟨hx, trivial⟩
  refine Quot.sound ⟨U, h₁, h₂, φ.2.1, ?_⟩
  refine (LocalHom.comp_map_comp_lift φ.1 (.ofHom (parityHom L)) (L.incl U) (fun x => h₁ x.2)
    (fun _ => trivial) h).trans (Eq.trans ?_ (LocalHom.comp_map_comp_lift (.ofHom (parityHom M)) φ.1
      (L.incl U) (fun x => h₂ x.2) (fun x => x.2) fun _ => trivial).symm)
  have e : ((L.incl U).lift fun x => x.2) = .id (L.sub U) :=
    incl_comp_injective (incl_comp_lift _ _)
  have e' : ((parityHom L).comp (L.incl U)).lift h = parityHom (L.sub U) :=
    incl_comp_injective ((incl_comp_lift _ _).trans (comp_parityHom _).symm)
  refine (congrArg φ.1.map.comp (Eq.trans ?_ e')).trans ?_
  · exact Hom.lift_congr (congrArg (parityHom L).comp (incl_comp_lift _ _)) _ _
  · have e'' := (incl_comp_lift (φ.1.map.comp ((L.incl U).lift fun x => x.2)) (U := ⊤)
      fun _ => trivial).trans (congrArg φ.1.map.comp e)
    exact (comp_parityHom φ.1.map).trans (congrArg (parityHom M).comp e''.symm)

end Germ

end Supermanifold
