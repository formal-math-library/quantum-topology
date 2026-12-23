import Canon.Topology.Homotopy.Fibration.Transport

/-!
# Elements of the monoid of self-homotopy-equivalences

Homeomorphisms and continuous group actions give elements of `ContinuousMap.HomotopyAut X`, the
monoid of self-maps of `X` that are homotopy equivalences; evaluation at a point is continuous.
-/

universe u

namespace ContinuousMap.HomotopyAut

variable {X : Type u} [TopologicalSpace X]

/-- A homeomorphism of `X`, as a self-homotopy-equivalence. -/
def ofHomeomorph (h : X ≃ₜ X) : HomotopyAut X :=
  ⟨(h : C(X, X)), ⟨h.toHomotopyEquiv, rfl⟩⟩

/-- The self-homotopy-equivalence of a homeomorphism `h` is the map `h`. -/
theorem ofHomeomorph_apply (h : X ≃ₜ X) (x : X) : (ofHomeomorph h).1 x = h x :=
  rfl

/-- Evaluation at a point is continuous on `Aut(X)`. -/
theorem continuous_eval (x : X) : Continuous fun f : HomotopyAut X => f.1 x :=
  (continuous_eval_const (F := C(X, X)) x).comp continuous_subtype_val

/-- A space with at most one point has only the identity as a self-map. -/
instance [Subsingleton X] : Subsingleton (HomotopyAut X) :=
  ⟨fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩

section Conj

variable {Y : Type u} [TopologicalSpace Y]

/-- Conjugation by a homeomorphism `h : X ≃ₜ Y`, an isomorphism of the monoids of
self-homotopy-equivalences: `f ↦ h ∘ f ∘ h⁻¹`. -/
def conj (h : X ≃ₜ Y) : HomotopyAut X ≃* HomotopyAut Y where
  toFun f := ⟨(h : C(X, Y)).comp (f.1.comp (h.symm : C(Y, X))), by
    obtain ⟨e, he⟩ := f.2
    exact ⟨(h.symm.toHomotopyEquiv.trans e).trans h.toHomotopyEquiv, by rw [← he]; rfl⟩⟩
  invFun g := ⟨(h.symm : C(Y, X)).comp (g.1.comp (h : C(X, Y))), by
    obtain ⟨e, he⟩ := g.2
    exact ⟨(h.toHomotopyEquiv.trans e).trans h.symm.toHomotopyEquiv, by rw [← he]; rfl⟩⟩
  left_inv f := Subtype.ext (ContinuousMap.ext fun x => by
    show h.symm (h (f.1 (h.symm (h x)))) = f.1 x
    rw [h.symm_apply_apply, h.symm_apply_apply])
  right_inv g := Subtype.ext (ContinuousMap.ext fun y => by
    show h (h.symm (g.1 (h (h.symm y)))) = g.1 y
    rw [h.apply_symm_apply, h.apply_symm_apply])
  map_mul' f g := Subtype.ext (ContinuousMap.ext fun y => by
    show h (f.1 (g.1 (h.symm y))) = h (f.1 (h.symm (h (g.1 (h.symm y)))))
    rw [h.symm_apply_apply])

/-- The conjugate of `f` by `h` is the map `y ↦ h (f (h.symm y))`. -/
theorem conj_apply (h : X ≃ₜ Y) (f : HomotopyAut X) (y : Y) :
    (conj h f).1 y = h (f.1 (h.symm y)) :=
  rfl

/-- The inverse of conjugation by `h` sends `g` to the map `x ↦ h.symm (g (h x))`. -/
theorem conj_symm_apply (h : X ≃ₜ Y) (g : HomotopyAut Y) (x : X) :
    ((conj h).symm g).1 x = h.symm (g.1 (h x)) :=
  rfl

/-- Conjugation by a homeomorphism is continuous for the compact-open topologies. -/
theorem continuous_conj (h : X ≃ₜ Y) : Continuous (conj h) :=
  continuous_induced_rng.2 (((ContinuousMap.continuous_postcomp (h : C(X, Y))).comp
    (ContinuousMap.continuous_precomp (h.symm : C(Y, X)))).comp continuous_subtype_val)

/-- The inverse of conjugation by a homeomorphism is continuous. -/
theorem continuous_conj_symm (h : X ≃ₜ Y) : Continuous (conj h).symm :=
  continuous_induced_rng.2 (((ContinuousMap.continuous_postcomp (h.symm : C(Y, X))).comp
    (ContinuousMap.continuous_precomp (h : C(X, Y)))).comp continuous_subtype_val)

end Conj

end ContinuousMap.HomotopyAut

namespace ContinuousMap.HomotopyAut

variable (G : Type u) (X : Type u) [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- The action map `G →* Aut(X)`, `g ↦ (x ↦ g • x)`, of a continuous action of a group on a
space: each `g • -` is a homeomorphism, and `(g h) • x = g • (h • x)` is composition. -/
def ofAction : G →* HomotopyAut X where
  toFun g := ⟨ContinuousMap.curry ⟨fun p : G × X => p.1 • p.2, continuous_smul⟩ g,
    ⟨(Homeomorph.smul g).toHomotopyEquiv, rfl⟩⟩
  map_one' := Subtype.ext (ContinuousMap.ext fun x => one_smul G x)
  map_mul' g h := Subtype.ext (ContinuousMap.ext fun x => mul_smul g h x)

/-- The self-homotopy-equivalence `ofAction G X g` is the map `x ↦ g • x`. -/
theorem ofAction_apply (g : G) (x : X) : (ofAction G X g).1 x = g • x :=
  rfl

/-- The action map is continuous for the compact-open topology: it is the curried action. -/
theorem continuous_ofAction : Continuous (ofAction G X) :=
  continuous_induced_rng.2
    (ContinuousMap.curry ⟨fun p : G × X => p.1 • p.2, continuous_smul⟩).continuous

/-- A faithful action has an injective action map. -/
theorem ofAction_injective [FaithfulSMul G X] : Function.Injective (ofAction G X) :=
  fun g h hgh => eq_of_smul_eq_smul (α := X) fun x => by
    rw [← ofAction_apply, ← ofAction_apply, hgh]

end ContinuousMap.HomotopyAut

/-- The homomorphism from the group `{1, -1}` of units of `ℤ` to a monoid that sends `-1` to a
given element `s` with `s * s = 1`. -/
def Int.unitsHom {N : Type*} [Monoid N] (s : N) (hs : s * s = 1) : ℤˣ →* N where
  toFun u := if u = 1 then 1 else s
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [hs]

/-- The homomorphism `Int.unitsHom s hs` sends `-1` to `s`. -/
theorem Int.unitsHom_neg_one {N : Type*} [Monoid N] (s : N) (hs : s * s = 1) :
    Int.unitsHom s hs (-1) = s :=
  if_neg (c := (-1 : ℤˣ) = 1) (t := (1 : N)) (by decide)
