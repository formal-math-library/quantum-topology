import Canon.Models.WeakEquivalence.Defs

universe u

open scoped unitInterval Topology

namespace WeakEquivalence

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

/-- The mapping path space `E_f`: pairs of a point `x` and a path in `Y` starting at `f x`. -/
def PathSpace : Type u := {p : X × C(I, Y) // p.2 0 = f p.1}

/-- `E_f` has the topology of a subspace of `X × C(I, Y)`. -/
instance : TopologicalSpace (PathSpace f) :=
  inferInstanceAs (TopologicalSpace {p : X × C(I, Y) // p.2 0 = f p.1})

namespace PathSpace

/-- `x ↦ (x, const)`. -/
def incl : C(X, PathSpace f) where
  toFun x := ⟨(x, ContinuousMap.const I (f x)), rfl⟩
  continuous_toFun := Continuous.subtype_mk (continuous_id.prodMk
    (ContinuousMap.continuous_const'.comp f.continuous)) _

/-- `(x, γ) ↦ x`. -/
def retr : C(PathSpace f, X) where
  toFun p := p.1.1
  continuous_toFun := continuous_fst.comp continuous_subtype_val

/-- `(x, γ) ↦ γ 1`. -/
def proj : C(PathSpace f, Y) where
  toFun p := p.1.2 1
  continuous_toFun := (continuous_eval_const 1).comp (continuous_snd.comp continuous_subtype_val)

/-- `X → E_f → Y` is `f`. -/
theorem proj_incl (x : X) : proj f (incl f x) = f x := rfl

/-- `X → E_f → X` is the identity. -/
theorem retr_incl (x : X) : retr f (incl f x) = x := rfl

/-- A map to `E_f` from a map `c` to `X` and a homotopy starting at `f ∘ c`. -/
def lift {K : Type*} [TopologicalSpace K] (c : C(K, X)) (Γ : C(K × I, Y))
    (h : ∀ k, Γ (k, 0) = f (c k)) : C(K, PathSpace f) where
  toFun k := ⟨(c k, Γ.curry k), h k⟩
  continuous_toFun := Continuous.subtype_mk (c.continuous.prodMk Γ.curry.continuous) _

/-- The homotopy in `Y` carried by a map to `E_f`. -/
def homotopyOf {K : Type*} [TopologicalSpace K] (a : C(K, PathSpace f)) : C(K × I, Y) where
  toFun q := (a q.1).1.2 q.2
  continuous_toFun := ((continuous_snd.comp continuous_subtype_val).comp
    (a.continuous.comp continuous_fst)).eval continuous_snd

/-- Two points of `E_f` with the same point of `X` and the same path are equal. -/
theorem ext {p q : PathSpace f} (h₁ : p.1.1 = q.1.1) (h₂ : ∀ t, p.1.2 t = q.1.2 t) : p = q :=
  Subtype.ext (Prod.ext h₁ (ContinuousMap.ext h₂))

/-- The path `t ↦ γ (τ t)`. -/
def shrinkPath (τ : I) (γ : C(I, Y)) : C(I, Y) :=
  γ.comp ⟨fun t => τ * t, continuous_const.mul continuous_id⟩

/-- `(τ, γ) ↦ (t ↦ γ (τ t))` is continuous. -/
theorem continuous_shrinkPath : Continuous fun q : I × C(I, Y) => shrinkPath q.1 q.2 :=
  ContinuousMap.continuous_of_continuous_uncurry (fun q : I × C(I, Y) => shrinkPath q.1 q.2)
    ((continuous_snd.comp continuous_fst).eval
      ((continuous_fst.comp continuous_fst).mul continuous_snd))

/-- The map `(τ, (x, γ)) ↦ (x, t ↦ γ (τ t))` on `E_f`. -/
def shrinkFun (q : I × PathSpace f) : PathSpace f :=
  ⟨(q.2.1.1, shrinkPath q.1 q.2.1.2), by
    change q.2.1.2 (q.1 * 0) = f q.2.1.1
    rw [mul_zero]
    exact q.2.2⟩

/-- `(τ, (x, γ)) ↦ (x, t ↦ γ (τ t))` is continuous. -/
theorem continuous_shrinkFun : Continuous (shrinkFun f) :=
  Continuous.subtype_mk ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
    (continuous_shrinkPath.comp (continuous_fst.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))) _

/-- Shrinking the paths: the homotopy `(τ, (x, γ)) ↦ (x, t ↦ γ (τ t))` from `incl ∘ retr` to the
identity of `E_f`. -/
def shrink : ((incl f).comp (retr f)).Homotopy (ContinuousMap.id (PathSpace f)) where
  toFun := shrinkFun f
  continuous_toFun := continuous_shrinkFun f
  map_zero_left p := ext f rfl fun t => by
    change p.1.2 (0 * t) = f p.1.1
    rw [zero_mul]
    exact p.2
  map_one_left p := ext f rfl fun t => by
    change p.1.2 (1 * t) = p.1.2 t
    rw [one_mul]

/-- If `f` has the property `HelpHomotopy` for `(K, A)`, every `b : K → Y` with a lift `a` to `E_f`
over `A` has a lift to `E_f` that extends `a`. -/
theorem exists_lift {K : Type*} [TopologicalSpace K] {A : Set K} (h : HelpHomotopy f K A)
    (a : C(A, PathSpace f)) (b : C(K, Y)) (hab : ∀ z : A, proj f (a z) = b z) :
    ∃ l : C(K, PathSpace f), (∀ z : A, l z = a z) ∧ ∀ k, proj f (l k) = b k := by
  obtain ⟨c, Γ, hc, h0, h1, hΓ⟩ := h ((retr f).comp a) b (homotopyOf f a) (fun z => (a z).2) hab
  exact ⟨lift f c Γ h0, fun z => ext f (hc z) fun t => hΓ z t, h1⟩

end PathSpace

end WeakEquivalence
