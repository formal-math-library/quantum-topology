import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.SquareFunctor

/-!
# Objects over operations that satisfy a condition

Let a category be cofibred in groupoids over operations and algebras and let another category of
operations map to the first one.  Its operations with an object over their image that satisfies a
condition kept by all morphisms are again cofibred in groupoids, and a square of operations that is
a pullback of objects stays one when the condition is reflected along its first side.

## Main definitions and results

* `SatakeTheory.DisjointAction.RestrictedObject`: the category, with its projection `toBase`.
* `SatakeTheory.DisjointAction.RestrictedObject.exists_isHomLift`,
  `SatakeTheory.DisjointAction.RestrictedObject.existsUnique_factor`: it is cofibred in groupoids.
* `SatakeTheory.DisjointAction.RestrictedObject.isObjectPullback`: squares of operations.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.DisjointAction

variable {k : Type u} [CommRing k] {B B' : Type (u + 1)} [Category.{0} B] [Category.{0} B']
  {C : Type (u + 1)} [Category.{u} C]

/-- An operation with an object over its image that satisfies a condition. -/
structure RestrictedObject (F : B' ⥤ B) (p : C ⥤ B × CommAlgCat.{u} k)
    (Q : ∀ (ρ : B') (c : C), (p.obj c).1 = F.obj ρ → Prop) where
  /-- The operation. -/
  operation : B'
  /-- The object. -/
  object : C
  /-- It lies over the image of the operation. -/
  over : (p.obj object).1 = F.obj operation
  /-- It satisfies the condition. -/
  property : Q operation object over

namespace RestrictedObject

variable {F : B' ⥤ B} {p : C ⥤ B × CommAlgCat.{u} k}
  {Q : ∀ (ρ : B') (c : C), (p.obj c).1 = F.obj ρ → Prop}

/-- A morphism: a map of operations and one of objects over its image. -/
@[ext]
structure Hom (a b : RestrictedObject F p Q) where
  /-- The map of operations. -/
  operation : a.operation ⟶ b.operation
  /-- The map of objects. -/
  object : a.object ⟶ b.object
  /-- It lies over the image of the map of operations. -/
  over : (p.map object).1 = eqToHom a.over ≫ F.map operation ≫ eqToHom b.over.symm

instance : Category.{u} (RestrictedObject F p Q) where
  Hom := Hom
  id a := ⟨𝟙 _, 𝟙 _, by rw [p.map_id, F.map_id, Category.id_comp, eqToHom_trans]; rfl⟩
  comp f g := ⟨f.operation ≫ g.operation, f.object ≫ g.object, by
    rw [p.map_comp, F.map_comp]
    exact (congrArg₂ (· ≫ ·) f.over g.over).trans (by simp)⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

variable (F p Q) in
/-- The operation and the algebra. -/
def toBase : RestrictedObject F p Q ⥤ B' × CommAlgCat.{u} k where
  obj a := (a.operation, (p.obj a.object).2)
  map f := Prod.mkHom f.operation (p.map f.object).2
  map_id a := congrArg (Prod.mkHom (𝟙 a.operation)) (congrArg (fun m => m.2) (p.map_id a.object))
  map_comp f g := congrArg (Prod.mkHom (f.operation ≫ g.operation))
    (congrArg (fun m => m.2) (p.map_comp f.object g.object))

variable (F p Q) in
/-- The object. -/
def toObject : RestrictedObject F p Q ⥤ C where
  obj a := a.object
  map f := f.object

/-- The condition at equal operations and objects. -/
theorem condition_congr {ρ ρ' : B'} {c c' : C} (hρ : ρ = ρ') (hc : c = c')
    (h : (p.obj c).1 = F.obj ρ) (h' : (p.obj c').1 = F.obj ρ') : Q ρ c h ↔ Q ρ' c' h' := by
  subst hρ hc
  rfl

/-- The two parts of a lift of a pair. -/
theorem fac_mkHom {D D' : Type*} [Category* D] [Category* D'] {X Y : D × D'} {x y : D} {x' y' : D'}
    (hX : X = (x, x')) (hY : Y = (y, y')) (f : x ⟶ y) (g : x' ⟶ y') :
    eqToHom hX ≫ Prod.mkHom f g ≫ eqToHom hY.symm =
      ((eqToHom (congrArg Prod.fst hX) ≫ f ≫ eqToHom (congrArg Prod.fst hY.symm),
        eqToHom (congrArg Prod.snd hX) ≫ g ≫ eqToHom (congrArg Prod.snd hY.symm)) : X ⟶ Y) := by
  subst hX hY
  simp

/-- A map of objects over the image of a map of operations that fixes the algebra gives a
morphism over the map of operations. -/
theorem exists_hom {a b : RestrictedObject F p Q} {R : CommAlgCat.{u} k}
    (e : a.operation ⟶ b.operation) {m : a.object ⟶ b.object}
    (hm : p.IsHomLift (Prod.mkHom (F.map e) (𝟙 R)) m) :
    ∃ φ : a ⟶ b, φ.operation = e ∧ φ.object = m ∧
      (toBase F p Q).IsHomLift (Prod.mkHom e (𝟙 R)) φ := by
  have ha := IsHomLift.domain_eq p (Prod.mkHom (F.map e) (𝟙 R)) m
  have hb := IsHomLift.codomain_eq p (Prod.mkHom (F.map e) (𝟙 R)) m
  have h := (IsHomLift.fac' p (Prod.mkHom (F.map e) (𝟙 R)) m).trans (fac_mkHom ha hb _ _)
  have ha' : (toBase F p Q).obj a = (a.operation, R) :=
    congrArg (Prod.mk a.operation) (congrArg Prod.snd ha)
  have hb' : (toBase F p Q).obj b = (b.operation, R) :=
    congrArg (Prod.mk b.operation) (congrArg Prod.snd hb)
  refine ⟨⟨e, m, congrArg Prod.fst h⟩, rfl, rfl, IsHomLift.of_fac' _ _ _ ha' hb' ?_⟩
  rw [fac_mkHom ha' hb']
  exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _)).symm
    (congrArg (fun z : p.obj a.object ⟶ p.obj b.object => z.2) h)

/-- A morphism over a map of operations that fixes the algebra. -/
theorem isHomLift_object {ρ σ : B'} {e : ρ ⟶ σ} {R : CommAlgCat.{u} k}
    {a b : RestrictedObject F p Q} {φ : a ⟶ b}
    (h : (toBase F p Q).IsHomLift (Prod.mkHom e (𝟙 R)) φ) :
    ∃ (ha : a.operation = ρ) (hb : b.operation = σ),
      φ.operation = eqToHom ha ≫ e ≫ eqToHom hb.symm ∧
        p.IsHomLift (Prod.mkHom (F.map e) (𝟙 R)) φ.object := by
  have ha := IsHomLift.domain_eq (toBase F p Q) (Prod.mkHom e (𝟙 R)) φ
  have hb := IsHomLift.codomain_eq (toBase F p Q) (Prod.mkHom e (𝟙 R)) φ
  have hf := (IsHomLift.fac' (toBase F p Q) (Prod.mkHom e (𝟙 R)) φ).trans (fac_mkHom ha hb _ _)
  obtain rfl : a.operation = ρ := congrArg Prod.fst ha
  obtain rfl : b.operation = σ := congrArg Prod.fst hb
  have he : φ.operation = e :=
    (congrArg Prod.fst hf).trans ((Category.id_comp _).trans (Category.comp_id _))
  subst he
  have ha' : p.obj a.object = (F.obj a.operation, R) :=
    Prod.ext a.over (congrArg (fun z : B' × CommAlgCat.{u} k => z.2) ha)
  have hb' : p.obj b.object = (F.obj b.operation, R) :=
    Prod.ext b.over (congrArg (fun z : B' × CommAlgCat.{u} k => z.2) hb)
  refine ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm,
    IsHomLift.of_fac' _ _ _ ha' hb' ?_⟩
  rw [fac_mkHom ha' hb']
  exact Prod.ext φ.over (congrArg (fun z : (toBase F p Q).obj a ⟶ (toBase F p Q).obj b => z.2) hf)

/-- Morphisms over one map of operations with equal maps of objects are equal. -/
theorem hom_ext {ρ σ : B'} {e : ρ ⟶ σ} {R : CommAlgCat.{u} k} {a b : RestrictedObject F p Q}
    {φ ψ : a ⟶ b} (hφ : (toBase F p Q).IsHomLift (Prod.mkHom e (𝟙 R)) φ)
    (hψ : (toBase F p Q).IsHomLift (Prod.mkHom e (𝟙 R)) ψ) (h : φ.object = ψ.object) : φ = ψ := by
  obtain ⟨_, _, h₁, -⟩ := isHomLift_object hφ
  obtain ⟨_, _, h₂, -⟩ := isHomLift_object hψ
  exact Hom.ext (h₁.trans h₂.symm) h

section Cofibred

variable (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  (hQ : ∀ {ρ σ : B'} (e : ρ ⟶ σ) {c d : C} (φ : c ⟶ d) (hc : (p.obj c).1 = F.obj ρ)
    (hd : (p.obj d).1 = F.obj σ), (p.map φ).1 = eqToHom hc ≫ F.map e ≫ eqToHom hd.symm →
      Q ρ c hc → Q σ d hd)

include hlift hQ in
/-- Objects that satisfy the condition have images. -/
theorem exists_isHomLift (a : RestrictedObject F p Q) {d : B' × CommAlgCat.{u} k}
    (f : (toBase F p Q).obj a ⟶ d) :
    ∃ (b : RestrictedObject F p Q) (φ : a ⟶ b), (toBase F p Q).IsHomLift f φ := by
  obtain ⟨σ, R⟩ := d
  obtain ⟨e, m⟩ := f
  let g : p.obj a.object ⟶ (F.obj σ, R) := (eqToHom a.over ≫ F.map e, m)
  obtain ⟨b, φ, hφ⟩ := hlift a.object g
  have hb : p.obj b = (F.obj σ, R) := IsHomLift.codomain_eq p g φ
  have hm := IsHomLift.fac' p g φ
  have h₁ : (p.map φ).1 = eqToHom a.over ≫ F.map e ≫ eqToHom (congrArg Prod.fst hb).symm := by
    rw [hm]
    simp [g]
  refine ⟨⟨σ, b, congrArg Prod.fst hb, hQ e φ a.over _ h₁ a.property⟩, ⟨e, φ, h₁⟩,
    IsHomLift.of_fac' _ _ _ rfl (congrArg (Prod.mk σ) (congrArg Prod.snd hb)) ?_⟩
  have h₂ : (p.map φ).2 = m ≫ eqToHom (congrArg Prod.snd hb).symm := by
    rw [hm]
    simp [g]
  refine Prod.ext ?_ ?_
  · simp [toBase]
  · refine h₂.trans ?_
    simp

omit hlift hQ in
include hfac in
/-- Morphisms factor uniquely when their images do. -/
theorem existsUnique_factor {a b c : RestrictedObject F p Q} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (toBase F p Q).obj b ⟶ (toBase F p Q).obj c)
    (h : (toBase F p Q).map φ ≫ w = (toBase F p Q).map g) :
    ∃! χ : b ⟶ c, (toBase F p Q).map χ = w ∧ φ ≫ χ = g := by
  obtain ⟨w₁, w₂⟩ := w
  have h₁ : φ.operation ≫ w₁ = g.operation := congrArg Prod.fst h
  have h₂ : (p.map φ.object).2 ≫ w₂ = (p.map g.object).2 :=
    congrArg (fun z : (toBase F p Q).obj a ⟶ (toBase F p Q).obj c => z.2) h
  let w₀ : p.obj b.object ⟶ p.obj c.object :=
    (eqToHom b.over ≫ F.map w₁ ≫ eqToHom c.over.symm, w₂)
  obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := hfac φ.object g.object w₀ (Prod.ext (by
    refine (congrArg (· ≫ w₀.1) φ.over).trans (Eq.trans ?_ g.over.symm)
    simp [w₀, ← h₁]) h₂)
  refine ⟨⟨w₁, χ, congrArg Prod.fst hχ⟩, ⟨Prod.ext rfl ?_, Hom.ext h₁ hc⟩, ?_⟩
  · exact congrArg (fun z : p.obj b.object ⟶ p.obj c.object => z.2) hχ
  · rintro χ' ⟨e₁, e₂⟩
    have e : χ'.operation = w₁ := congrArg Prod.fst e₁
    subst e
    refine Hom.ext rfl (hu χ'.object ⟨Prod.ext χ'.over ?_, congrArg Hom.object e₂⟩)
    exact congrArg (fun z : (toBase F p Q).obj b ⟶ (toBase F p Q).obj c => z.2) e₁

end Cofibred

/-- **Squares of operations stay pullbacks of objects** when the condition is reflected along the
first side. -/
theorem isObjectPullback {x y u' v' : B'} {e : x ⟶ y} {f : x ⟶ u'} {e' : u' ⟶ v'} {f' : y ⟶ v'}
    (hsq : f ≫ e' = e ≫ f')
    (he : ∀ {R : CommAlgCat.{u} k} {c d : C} (φ : c ⟶ d),
      p.IsHomLift (Prod.mkHom (F.map e) (𝟙 R)) φ → ∀ hc hd, Q y d hd → Q x c hc)
    (H : IsObjectPullback p (F.map e) (F.map f) (F.map e') (F.map f')) :
    IsObjectPullback (toBase F p Q) e f e' f' := by
  refine ⟨fun {R} hR {U Y V} ψu ψy h₁ h₂ => ?_,
    fun {R} hR {X X' U Y V} φu φy ψu ψy m n h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_⟩
  · obtain ⟨rfl, rfl, e₁, h₁'⟩ := isHomLift_object h₁
    obtain ⟨rfl, hV, e₂, h₂'⟩ := isHomLift_object h₂
    obtain ⟨X, φu, φy, hu, hy, hc⟩ := H.exists_obj hR ψu.object ψy.object h₁' h₂'
    have hX := congrArg Prod.fst (IsHomLift.domain_eq p (Prod.mkHom (F.map e) (𝟙 R)) φy)
    let X' : RestrictedObject F p Q := ⟨x, X, hX, he φy hy hX Y.over Y.property⟩
    obtain ⟨φu', a₁, a₂, a₃⟩ := exists_hom (a := X') (b := U) f hu
    obtain ⟨φy', b₁, b₂, b₃⟩ := exists_hom (a := X') (b := Y) e hy
    refine ⟨X', φu', φy', a₃, b₃, Hom.ext ?_ ?_⟩
    · change φu'.operation ≫ ψu.operation = φy'.operation ≫ ψy.operation
      rw [a₁, b₁, e₁, e₂]
      simpa using hsq
    · change φu'.object ≫ ψu.object = φy'.object ≫ ψy.object
      rw [a₂, b₂, hc]
  · obtain ⟨rfl, rfl, e₁, h₁'⟩ := isHomLift_object h₁
    obtain ⟨_, rfl, e₂, h₂'⟩ := isHomLift_object h₂
    obtain ⟨_, rfl, e₃, h₃'⟩ := isHomLift_object h₃
    obtain ⟨_, _, e₄, h₄'⟩ := isHomLift_object h₄
    obtain ⟨ρ, X, hX, hQ⟩ := X
    obtain rfl : ρ = X'.operation := (isHomLift_object h₆).choose
    obtain ⟨_, _, e₆, h₆'⟩ := isHomLift_object h₆
    obtain ⟨_, _, e₇, h₇'⟩ := isHomLift_object h₇
    obtain ⟨χ, ⟨hχ, hu, hy⟩, huniq⟩ := H.existsUnique_hom hR φu.object φy.object ψu.object
      ψy.object m.object n.object h₁' h₂' h₃' h₄' (congrArg Hom.object h₅) h₆' h₇'
      (congrArg Hom.object h₈)
    obtain ⟨χ', c₁, c₂, c₃⟩ := exists_hom (a := ⟨X'.operation, X, hX, hQ⟩) (b := X')
      (𝟙 X'.operation) (m := χ) (R := R) (by rwa [F.map_id])
    refine ⟨χ', ⟨c₃, Hom.ext ?_ ?_, Hom.ext ?_ ?_⟩, fun ξ ⟨hξ, hξu, hξy⟩ => hom_ext hξ c₃ ?_⟩
    · change χ'.operation ≫ φu.operation = m.operation
      rw [c₁, e₁, e₆, Category.id_comp]
    · change χ'.object ≫ φu.object = m.object
      rw [c₂, hu]
    · change χ'.operation ≫ φy.operation = n.operation
      rw [c₁, e₂, e₇, Category.id_comp]
    · change χ'.object ≫ φy.object = n.object
      rw [c₂, hy]
    · obtain ⟨_, _, -, hξ'⟩ := isHomLift_object hξ
      rw [F.map_id] at hξ'
      exact (huniq ξ.object ⟨hξ', congrArg Hom.object hξu, congrArg Hom.object hξy⟩).trans c₂.symm

end RestrictedObject

end SatakeTheory.DisjointAction

end
