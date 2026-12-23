import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells
import Canon.Lemmas.StatementNotions.Supercohomology.InvertibleClasses
import Canon.Lemmas.StatementNotions.Supercohomology.TupleCells

/-!
# The classes of even cells

The objects of even cells have coherent classes.  Even cells with given classes extend from the
boundary of a simplex.

## Main definitions

* `StatementNotions.EvenCells.classes`: the classes of the objects.

## Main results

* `StatementNotions.EvenCells.exists_of_faces`: even cells with given classes extend from the
  boundary.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace StatementNotions

open FurtherProofs
open FurtherProofs.MultifusionClassification (IsInvertible)

variable {k : Type w} [Field k] {ι κ : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

/-- The restriction of coherent classes along a map of vertices. -/
def ObjectClasses.restrict {D : LinearGrayCat.{w, u} k ι} (f : κ → ι) (c : ObjectClasses D) :
    ObjectClasses (D.reindex f) where
  cls a b := c.cls (f a) (f b)
  cls_comp a b d := c.cls_comp (f a) (f b) (f d)

namespace EvenCells

variable {X Y : CentralCat.{w, u} k ι E} {ℓ : ZMod 2 → E}

/-- The classes of the objects. -/
def classes (c : EvenCells X ℓ) : ObjectClasses X.toGrayCat where
  cls a b := InvertibleClasses.mk (c.isInvertible_obj a b)
  cls_comp a b d := InvertibleClasses.mk_eq_mk_iff.2 ⟨c.mul a b d, c.isEquivalence_mul a b d⟩

theorem sigma_congr {V A : Type*} {B : V → V → V → V → A → Type*} {p q : V → V → V → V → A}
    (h : p = q) {s : ∀ a b d e, B a b d e (p a b d e)} {t : ∀ a b d e, B a b d e (q a b d e)}
    (h' : s ≍ t) (a b d e : V) :
    (⟨p a b d e, s a b d e⟩ : Σ r, B a b d e r) = ⟨q a b d e, t a b d e⟩ := by
  subst h
  rw [eq_of_heq h']

variable (X ℓ) in
/-- The possible associators for given objects and multiplications. -/
abbrev AssocAt {x : ∀ a b, X.toGrayCat.hom a b}
    (f : ∀ a b d, X.toGrayCat.tensor (x a b) (x b d) ⟶ x a d) (a b d e : ι) (p : ZMod 2) :=
  ((X.toGrayCat.right (x d e)).map _ _).obj (f a b d) ≫ f a d e ≅
    eqToHom (X.toGrayCat.tensor_assoc _ _ _) ≫ ((X.toGrayCat.left (x a b)).map _ _).obj (f b d e) ≫
      f a b e ≫ rightValue X (x a e) (ℓ p)

section

variable {n : SimplexCategory} {X : CentralCat.{w, u} k (Fin (n.len + 1)) E}
  (l : ObjectClasses X.toGrayCat)
  (c : ∀ {m : SimplexCategory} (φ : m ⟶ n), ¬ Function.Surjective φ.toOrderHom →
    EvenCells (X.reindex φ.toOrderHom) ℓ)

/-- Objects with given classes extend from the boundary. -/
theorem exists_obj_of_faces
    (hc : ∀ {m m' : SimplexCategory} (ψ : m' ⟶ m) (φ : m ⟶ n) (h) (h'),
      (c φ h).restrict ψ.toOrderHom = c (ψ ≫ φ) h')
    (hl : ∀ {m : SimplexCategory} (φ : m ⟶ n) (h), (c φ h).classes = l.restrict φ.toOrderHom) :
    ∃ (x : ∀ a b, X.toGrayCat.hom a b) (hx : ∀ a b, IsInvertible (x a b)),
      (∀ a b, InvertibleClasses.mk (hx a b) = l.cls a b) ∧
      ∀ {m : SimplexCategory} (φ : m ⟶ n) (h) (a b),
        (c φ h).obj a b = x (φ.toOrderHom a) (φ.toOrderHom b) := by
  obtain ⟨x, hx⟩ := Tuples.exists_of_faces (J := .pairs)
    (D := fun s => {x : X.toGrayCat.hom s.1 s.2 // ∃ hx : IsInvertible x,
      InvertibleClasses.mk hx = l.cls s.1 s.2})
    (fun φ h t => ⟨(c φ h).obj t.1 t.2, (c φ h).isInvertible_obj t.1 t.2,
      congrArg (fun l : ObjectClasses _ => l.cls t.1 t.2) (hl φ h)⟩)
    (fun s => (Quotient.exists_rep (l.cls s.1 s.2)).elim fun x hx => ⟨x.1, x.2, hx⟩)
    fun ψ φ h h' t => heq_of_eq (Subtype.ext
      (congrArg (fun c : EvenCells _ ℓ => c.obj t.1 t.2) (hc ψ φ h h')))
  exact ⟨fun a b => (x (a, b)).1, fun a b => (x (a, b)).2.choose,
    fun a b => (x (a, b)).2.choose_spec, fun φ h a b => congrArg Subtype.val (hx φ h (a, b)).symm⟩

/-- Multiplications extend from the boundary. -/
theorem exists_mul_of_faces
    (hc : ∀ {m m' : SimplexCategory} (ψ : m' ⟶ m) (φ : m ⟶ n) (h) (h'),
      (c φ h).restrict ψ.toOrderHom = c (ψ ≫ φ) h')
    {x : ∀ a b, X.toGrayCat.hom a b} (hx : ∀ a b, IsInvertible (x a b))
    (hcx : ∀ {m : SimplexCategory} (φ : m ⟶ n) (h) (a b),
      (c φ h).obj a b = x (φ.toOrderHom a) (φ.toOrderHom b))
    (hm : ∀ a b d, ∃ f : X.toGrayCat.tensor (x a b) (x b d) ⟶ x a d, Bicategory.IsEquivalence f) :
    ∃ (f : ∀ a b d, X.toGrayCat.tensor (x a b) (x b d) ⟶ x a d)
      (hf : ∀ a b d, Bicategory.IsEquivalence (f a b d)),
      ∀ {m : SimplexCategory} (φ : m ⟶ n) (h), ∃ p s, c φ h =
        ⟨fun a b => x (φ.toOrderHom a) (φ.toOrderHom b), fun _ _ => hx _ _,
          fun a b d => f (φ.toOrderHom a) (φ.toOrderHom b) (φ.toOrderHom d), fun _ _ _ => hf _ _ _,
          p, s⟩ := by
  have h₀ {m : SimplexCategory} (φ : m ⟶ n) (h) : ∃ (f : ∀ t : Fin (m.len + 1) × Fin (m.len + 1) ×
      Fin (m.len + 1), {f : X.toGrayCat.tensor (x (φ.toOrderHom t.1) (φ.toOrderHom t.2.1))
        (x (φ.toOrderHom t.2.1) (φ.toOrderHom t.2.2)) ⟶ x (φ.toOrderHom t.1) (φ.toOrderHom t.2.2) //
          Bicategory.IsEquivalence f}) (p : _) (s : _), c φ h =
        ⟨fun a b => x (φ.toOrderHom a) (φ.toOrderHom b), fun _ _ => hx _ _,
          fun a b d => (f (a, b, d)).1, fun a b d => (f (a, b, d)).2, p, s⟩ := by
    have e := funext fun a => funext (hcx φ h a)
    generalize c φ h = c' at e
    obtain ⟨o, i, m, hm, p, s⟩ := c'
    obtain rfl : o = _ := e
    exact ⟨fun t => ⟨m t.1 t.2.1 t.2.2, hm _ _ _⟩, p, s, rfl⟩
  choose f p s hs using @h₀
  obtain ⟨g, hg⟩ := Tuples.exists_of_faces (J := .triples)
    (D := fun t => {f : X.toGrayCat.tensor (x t.1 t.2.1) (x t.2.1 t.2.2) ⟶ x t.1 t.2.2 //
      Bicategory.IsEquivalence f}) f (fun t => (hm t.1 t.2.1 t.2.2).elim fun f hf => ⟨f, hf⟩)
    fun ψ φ h h' t => by
      have e := hc ψ φ h h'
      rw [hs, hs] at e
      have e := congrFun (congrFun (congrFun (eq_of_heq (EvenCells.mk.inj e).2.1) t.1) t.2.1) t.2.2
      exact heq_of_eq (Subtype.ext e)
  refine ⟨fun a b d => (g (a, b, d)).1, fun a b d => (g (a, b, d)).2, fun φ h => ?_⟩
  have e : ∃ p s, c φ h = ⟨fun a b => x (φ.toOrderHom a) (φ.toOrderHom b), fun _ _ => hx _ _,
      fun a b d => (f φ h (a, b, d)).1, fun a b d => (f φ h (a, b, d)).2, p, s⟩ := ⟨_, _, hs φ h⟩
  rwa [← funext (hg φ h)] at e

/-- Associators extend from the boundary. -/
theorem exists_assoc_of_faces
    (hc : ∀ {m m' : SimplexCategory} (ψ : m' ⟶ m) (φ : m ⟶ n) (h) (h'),
      (c φ h).restrict ψ.toOrderHom = c (ψ ≫ φ) h')
    {x : ∀ a b, X.toGrayCat.hom a b} (hx : ∀ a b, IsInvertible (x a b))
    {f : ∀ a b d, X.toGrayCat.tensor (x a b) (x b d) ⟶ x a d}
    (hf : ∀ a b d, Bicategory.IsEquivalence (f a b d))
    (hcf : ∀ {m : SimplexCategory} (φ : m ⟶ n) (h), ∃ p s, c φ h =
      ⟨fun a b => x (φ.toOrderHom a) (φ.toOrderHom b), fun _ _ => hx _ _,
        fun a b d => f (φ.toOrderHom a) (φ.toOrderHom b) (φ.toOrderHom d), fun _ _ _ => hf _ _ _,
        p, s⟩)
    (hs : ∀ a b d e, ∃ p, Nonempty (AssocAt X ℓ f a b d e p)) :
    ∃ p s, ∀ {m : SimplexCategory} (φ : m ⟶ n) (h),
      (⟨x, hx, f, hf, p, s⟩ : EvenCells X ℓ).restrict φ.toOrderHom = c φ h := by
  choose p s hps using @hcf
  obtain ⟨g, hg⟩ := Tuples.exists_of_faces (J := .quadruples)
    (D := fun t => Σ p, AssocAt X ℓ f t.1 t.2.1 t.2.2.1 t.2.2.2 p)
    (fun φ h t => ⟨p φ h t.1 t.2.1 t.2.2.1 t.2.2.2, s φ h t.1 t.2.1 t.2.2.1 t.2.2.2⟩)
    (fun t => (hs t.1 t.2.1 t.2.2.1 t.2.2.2).elim fun p ⟨s⟩ => ⟨p, s⟩)
    fun {m m'} ψ φ h h' t => by
      have e := hc ψ φ h h'
      rw [hps, hps] at e
      exact heq_of_eq (sigma_congr (B := fun a b d e => AssocAt X ℓ f
        (φ.toOrderHom (ψ.toOrderHom a)) (φ.toOrderHom (ψ.toOrderHom b))
          (φ.toOrderHom (ψ.toOrderHom d)) (φ.toOrderHom (ψ.toOrderHom e)))
            (EvenCells.mk.inj e).2.2.1 (EvenCells.mk.inj e).2.2.2 t.1 t.2.1 t.2.2.1 t.2.2.2)
  refine ⟨fun a b d e => (g (a, b, d, e)).1, fun a b d e => (g (a, b, d, e)).2, fun {m} φ h => ?_⟩
  let F (g : ∀ t : Tuples.quadruples.obj (Fin (m.len + 1)), Σ p, AssocAt X ℓ f (φ.toOrderHom t.1)
      (φ.toOrderHom t.2.1) (φ.toOrderHom t.2.2.1) (φ.toOrderHom t.2.2.2) p) :
      EvenCells (X.reindex φ.toOrderHom) ℓ :=
    ⟨fun a b => x (φ.toOrderHom a) (φ.toOrderHom b), fun _ _ => hx _ _, fun a b d =>
      f (φ.toOrderHom a) (φ.toOrderHom b) (φ.toOrderHom d), fun _ _ _ => hf _ _ _,
      fun a b d e => (g (a, b, d, e)).1, fun a b d e => (g (a, b, d, e)).2⟩
  exact (congrArg F (funext (hg φ h))).trans (hps φ h).symm

/-- **Even cells with given classes extend from the boundary** if any two parallel equivalences of
invertible objects are isomorphic up to one of the two lines. -/
theorem exists_of_faces
    (hX : ∀ {i j} {x y : X.toGrayCat.hom i j} {f g : x ⟶ y}, IsInvertible y →
      Bicategory.IsEquivalence f → Bicategory.IsEquivalence g →
        ∃ s, Nonempty (f ≅ g ≫ rightValue X y (ℓ s)))
    (hc : ∀ {m m' : SimplexCategory} (ψ : m' ⟶ m) (φ : m ⟶ n) (h) (h'),
      (c φ h).restrict ψ.toOrderHom = c (ψ ≫ φ) h')
    (hl : ∀ {m : SimplexCategory} (φ : m ⟶ n) (h), (c φ h).classes = l.restrict φ.toOrderHom) :
    ∃ c₀ : EvenCells X ℓ, c₀.classes = l ∧
      ∀ {m : SimplexCategory} (φ : m ⟶ n) (h), c₀.restrict φ.toOrderHom = c φ h := by
  obtain ⟨x, hx, hxl, hcx⟩ := exists_obj_of_faces l c hc hl
  obtain ⟨f, hf, hcf⟩ := exists_mul_of_faces c hc hx hcx fun a b d =>
    InvertibleClasses.mk_eq_mk_iff (hx := isInvertible_tensor (hx a b) (hx b d)) (hy := hx a d)
      |>.1 (by
      have h := l.cls_comp a b d
      rw [← hxl, ← hxl, ← hxl] at h
      exact h)
  obtain ⟨p, s, hps⟩ := exists_assoc_of_faces c hc hx hf hcf fun a b d e => by
    obtain ⟨p, ⟨s⟩⟩ := hX (hx a e)
      ((CoherentSections.isEquivalence_map (X.toGrayCat.right (x d e)) (hf a b d)).comp (hf a d e))
      ((CoherentSections.isEquivalence_eqToHom (X.toGrayCat.tensor_assoc _ _ _)).comp
        ((CoherentSections.isEquivalence_map (X.toGrayCat.left (x a b)) (hf b d e)).comp
          (hf a b e)))
    exact ⟨p, ⟨s ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _)⟩⟩
  exact ⟨⟨x, hx, f, hf, p, s⟩, ObjectClasses.ext (funext fun a => funext (hxl a)), hps⟩

end

end EvenCells

end StatementNotions
