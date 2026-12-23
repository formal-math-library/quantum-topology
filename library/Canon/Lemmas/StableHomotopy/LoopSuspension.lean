import Canon.AlgebraicTopology.StableHomotopy.Suspension
import Canon.Lemmas.HomotopyGroup.SquareRotation
import Canon.Lemmas.StableHomotopy.Loop

/-!
# Loops of the suspension

For a spectrum `X` the map `X → Ω(X ∧ S¹)`, which sends a point `x` to the loop `u ↦ [x, u]`, is
a weak equivalence of spectra.  Hence every spectrum is weakly equivalent to a loop spectrum.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

noncomputable section

namespace GenLoop

variable {N : Type*} {W : Type*} [TopologicalSpace W] {w : W}

/-- Two cubes of loops `p` and `q` are homotopic as soon as there are two families of cubes of
loops, given by maps `E₁` and `E₂` to the space, that start at `p` and at `q` and have the same
end. -/
theorem homotopic_of_pathFamilies (p q : GenLoop N (Path w w) (Path.refl w))
    (E₁ E₂ : C((I × (N → I)) × I, W))
    (h₁s : ∀ ry, E₁ (ry, 0) = w) (h₁t : ∀ ry, E₁ (ry, 1) = w)
    (h₁b : ∀ r y, y ∈ Cube.boundary N → ∀ u, E₁ ((r, y), u) = w)
    (h₂s : ∀ ry, E₂ (ry, 0) = w) (h₂t : ∀ ry, E₂ (ry, 1) = w)
    (h₂b : ∀ r y, y ∈ Cube.boundary N → ∀ u, E₂ ((r, y), u) = w)
    (hp : ∀ y u, E₁ ((0, y), u) = p y u) (hq : ∀ y u, E₂ ((0, y), u) = q y u)
    (h : ∀ y u, E₁ ((1, y), u) = E₂ ((1, y), u)) : GenLoop.Homotopic p q := by
  have key (E : C((I × (N → I)) × I, W)) (hs : ∀ ry, E (ry, 0) = w) (ht : ∀ ry, E (ry, 1) = w)
      (hb : ∀ r y, y ∈ Cube.boundary N → ∀ u, E ((r, y), u) = w)
      (p' : GenLoop N (Path w w) (Path.refl w)) (hp' : ∀ y u, E ((0, y), u) = p' y u) :
      ∃ q' : GenLoop N (Path w w) (Path.refl w), (∀ y u, q' y u = E ((1, y), u)) ∧
        GenLoop.Homotopic p' q' := by
    let F : C(I × (N → I), Path w w) :=
      ⟨fun ry => ⟨⟨fun u => E (ry, u), E.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        hs ry, ht ry⟩, Path.continuous_uncurry_iff.1 E.continuous⟩
    refine ⟨⟨⟨fun y => F (1, y), F.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun y hy => Path.ext (funext fun u => hb 1 y hy u)⟩, fun _ _ => rfl, ⟨?_⟩⟩
    exact
      { toFun := F
        continuous_toFun := F.continuous
        map_zero_left := fun y => Path.ext (funext fun u => hp' y u)
        map_one_left := fun y => rfl
        prop' := fun r y hy => Path.ext (funext fun u => (hb r y hy u).trans
          (congrArg (fun γ : Path w w => γ u) (p'.2 y hy)).symm) }
  obtain ⟨p', hp', hpp'⟩ := key E₁ h₁s h₁t h₁b p hp
  obtain ⟨q', hq', hqq'⟩ := key E₂ h₂s h₂t h₂b q hq
  have e : p' = q' := GenLoop.ext _ _ fun y => Path.ext (funext fun u =>
    (hp' y u).trans ((h y u).trans (hq' y u).symm))
  exact hpp'.trans (e ▸ hqq'.symm)

end GenLoop

namespace SequentialSpectrum

variable (X : SequentialSpectrum.{u})

/-- A collapsed point of `X_n × I` has the class of the base point. -/
theorem suspensionMk_eq_base {n : ℕ} {p : X.space n × I} (hp : X.IsCollapsed I {0, 1} n p) :
    X.suspensionMk n p = X.suspension.base n :=
  X.smashSpace_eq_base 0 hp

/-- The structure map of `X` sends a collapsed point of `X_n × I` to the base point. -/
theorem structMap_of_isCollapsed {n : ℕ} {p : X.space n × I} (hp : X.IsCollapsed I {0, 1} n p) :
    X.structMap n (p.2, p.1) = X.base (n + 1) := by
  obtain ⟨x, u⟩ := p
  rcases hp with h | h | h
  · subst h; exact X.structMap_base n u
  · subst h; exact X.structMap_zero n x
  · rw [Set.mem_singleton_iff.1 h]; exact X.structMap_one n x

/-- The map `X_n ∧ S¹ → X_{n+1}` given by the structure map of the spectrum. -/
def suspensionCollapse (n : ℕ) : C(X.suspension.space n, X.space (n + 1)) :=
  ⟨Quot.lift (fun p : X.space n × I => X.structMap n (p.2, p.1)) fun _ _ h =>
      (X.structMap_of_isCollapsed h.1).trans (X.structMap_of_isCollapsed h.2).symm,
    continuous_quot_lift _ ((X.structMap n).continuous.comp (continuous_snd.prodMk continuous_fst))⟩

/-- The map `X_n ∧ S¹ → X_{n+1}` on the class of a point. -/
@[simp]
theorem suspensionCollapse_mk (n : ℕ) (p : X.space n × I) :
    X.suspensionCollapse n (X.suspensionMk n p) = X.structMap n (p.2, p.1) := rfl

/-- The map `X_n ∧ S¹ → X_{n+1}` preserves the base points. -/
@[simp]
theorem suspensionCollapse_base (n : ℕ) :
    X.suspensionCollapse n (X.suspension.base n) = X.base (n + 1) :=
  X.structMap_base n 0

/-- The map `X → Ω(X ∧ S¹)` of spectra sending a point `x` to the loop `u ↦ [x, u]`. -/
def loopUnit : X ⟶ X.suspension.loop where
  app n :=
    { toFun := fun x =>
        { toFun := fun u => X.suspensionMk n (x, u)
          continuous_toFun := (X.suspensionMk n).continuous.comp
            (continuous_const.prodMk continuous_id)
          source' := X.suspensionMk_eq_base (Or.inr (Set.mem_insert _ _))
          target' := X.suspensionMk_eq_base (Or.inr (Set.mem_insert_of_mem _ rfl)) }
      continuous_toFun := Path.continuous_uncurry_iff.1 (X.suspensionMk n).continuous }
  app_base _ := Path.ext (funext fun _ => X.suspensionMk_eq_base (Or.inl rfl))
  app_structMap _ _ _ := Path.ext (funext fun _ => rfl)

/-- The map `X → Ω(X ∧ S¹)` sends a point `x` to the loop `u ↦ [x, u]`. -/
@[simp]
theorem loopUnit_app_apply (n : ℕ) (x : X.space n) (u : I) :
    (Hom.app X.loopUnit n x : Path (X.suspension.base n) (X.suspension.base n)) u =
      X.suspensionMk n (x, u) := rfl

/-- The map of suspensions `X ∧ S¹ → Y ∧ S¹` induced by a map of spectra `X → Y`. -/
def suspensionMap {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y) : X.suspension ⟶ Y.suspension :=
  smashPairMap I {0, 1} f 0

/-- The map `X → Ω(X ∧ S¹)` is natural in the spectrum. -/
theorem loopUnit_naturality {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y) :
    f ≫ Y.loopUnit = X.loopUnit ≫ loopMap (suspensionMap f) :=
  hom_ext fun _ _ => Path.ext (funext fun _ => rfl)

/-- The class of `(s_k (s, x), v)` in `X_{k+1} ∧ S¹` is the base point when `x` is the base
point or `(s, v)` lies on the boundary of the square. -/
theorem suspensionMk_structMap_eq_base (k : ℕ) {x : X.space k} {sv : I × I}
    (h : x = X.base k ∨ sv ∈ unitInterval.squareBoundary) :
    X.suspensionMk (k + 1) (X.structMap k (sv.1, x), sv.2) = X.suspension.base (k + 1) := by
  obtain ⟨s, v⟩ := sv
  apply X.suspensionMk_eq_base
  rcases h with h | h | h | h | h
  · exact Or.inl (h ▸ X.structMap_base k s)
  · exact Or.inl ((congrArg (fun t => X.structMap k (t, x)) h).trans (X.structMap_zero k x))
  · exact Or.inl ((congrArg (fun t => X.structMap k (t, x)) h).trans (X.structMap_one k x))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- The loop coordinate of a cube of loops of `X_k ∧ S¹` becomes a new first coordinate of the
cube: a cube `γ : I^m → Ω(X_k ∧ S¹)` gives the cube `(t₀, t₁, …, t_m) ↦ c (γ (t₁, …, t_m) (t₀))`
of `X_{k+1}`, where `c : X_k ∧ S¹ → X_{k+1}` is given by the structure map. -/
def collapseLoop (k m : ℕ)
    (γ : GenLoop (Fin m) (X.suspension.loop.space k) (X.suspension.loop.base k)) :
    GenLoop (Fin (m + 1)) (X.space (k + 1)) (X.base (k + 1)) :=
  ⟨(X.suspensionCollapse k).comp
    ⟨fun y => (γ (fun i => y i.succ) : Path (X.suspension.base k) (X.suspension.base k)) (y 0),
      continuous_eval.comp ((γ.1.continuous.comp
        (continuous_pi fun i => continuous_apply i.succ)).prodMk (continuous_apply 0))⟩,
    fun y ⟨i, hi⟩ => by
      change X.suspensionCollapse k ((γ (fun i => y i.succ) :
        Path (X.suspension.base k) (X.suspension.base k)) (y 0)) = X.base (k + 1)
      induction i using Fin.cases with
      | zero =>
        rcases hi with h | h <;> rw [h]
        · rw [Path.source]; exact X.suspensionCollapse_base k
        · rw [Path.target]; exact X.suspensionCollapse_base k
      | succ j =>
        rw [show γ (fun i => y i.succ) = Path.refl (X.suspension.base k) from
          γ.2 (fun i => y i.succ) ⟨j, hi⟩]
        exact X.suspensionCollapse_base k⟩

/-- The value of the cube made from a cube of loops. -/
@[simp]
theorem collapseLoop_apply (k m : ℕ)
    (γ : GenLoop (Fin m) (X.suspension.loop.space k) (X.suspension.loop.base k))
    (y : Fin (m + 1) → I) :
    X.collapseLoop k m γ y = X.suspensionCollapse k
      ((γ (fun i => y i.succ) : Path (X.suspension.base k) (X.suspension.base k)) (y 0)) :=
  rfl

/-- Homotopic cubes of loops give homotopic cubes. -/
theorem collapseLoop_homotopic (k m : ℕ)
    {p q : GenLoop (Fin m) (X.suspension.loop.space k) (X.suspension.loop.base k)}
    (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (X.collapseLoop k m p) (X.collapseLoop k m q) := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun ty => X.suspensionCollapse k
      ((H (ty.1, fun i => ty.2 i.succ) : Path (X.suspension.base k) (X.suspension.base k))
        (ty.2 0))
    continuous_toFun := (X.suspensionCollapse k).continuous.comp (continuous_eval.comp
      ((H.continuous.comp (continuous_fst.prodMk
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd))).prodMk
          ((continuous_apply 0).comp continuous_snd)))
    map_zero_left := fun y => congrArg (fun z : Path (X.suspension.base k)
      (X.suspension.base k) => X.suspensionCollapse k (z (y 0)))
        (ContinuousMap.HomotopyWith.apply_zero H _)
    map_one_left := fun y => congrArg (fun z : Path (X.suspension.base k)
      (X.suspension.base k) => X.suspensionCollapse k (z (y 0)))
        (ContinuousMap.HomotopyWith.apply_one H _)
    prop' := fun t y hy => ((X.collapseLoop k m ⟨⟨fun x => H (t, x), H.continuous.comp
      (continuous_const.prodMk continuous_id)⟩, fun x hx => (H.eq_fst t hx).trans (p.2 x hx)⟩).2
        y hy).trans ((X.collapseLoop k m p).2 y hy).symm }⟩

/-- The structure map `(s, [x, v]) ↦ [s_k (s, x), v]` of `X ∧ S¹` with its two circle coordinates
`(s, v)` turned by the rotation of the square at time `r`: a map of `(r, s)` and `[x, v]`. -/
def rotStructMap (k : ℕ) : C((I × I) × X.suspension.space k, X.suspension.space (k + 1)) :=
  ⟨fun q => Quot.lift
      (fun p : X.space k × I => X.suspensionMk (k + 1)
        (X.structMap k ((unitInterval.squareRotation (q.1.1, (q.1.2, p.2))).1, p.1),
          (unitInterval.squareRotation (q.1.1, (q.1.2, p.2))).2))
      (fun p p' h =>
        have key (r : X.space k × I) (hr : X.IsCollapsed I {0, 1} k r) :
            X.suspensionMk (k + 1)
              (X.structMap k ((unitInterval.squareRotation (q.1.1, (q.1.2, r.2))).1, r.1),
                (unitInterval.squareRotation (q.1.1, (q.1.2, r.2))).2) =
              X.suspension.base (k + 1) :=
          X.suspensionMk_structMap_eq_base k (hr.imp id fun h =>
            unitInterval.squareRotation_mem_boundary _ (Or.inr (Or.inr h)))
        (key p h.1).trans (key p' h.2).symm) q.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right <|
      have hρ : Continuous fun p : (I × I) × (X.space k × I) =>
          unitInterval.squareRotation (p.1.1, (p.1.2, p.2.2)) :=
        unitInterval.squareRotation.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
      (X.suspensionMk (k + 1)).continuous.comp (((X.structMap k).continuous.comp
        ((continuous_fst.comp hρ).prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp hρ))⟩

/-- The rotated structure map on the class of a point. -/
theorem rotStructMap_mk (k : ℕ) (r s : I) (p : X.space k × I) :
    X.rotStructMap k ((r, s), X.suspensionMk k p) = X.suspensionMk (k + 1)
      (X.structMap k ((unitInterval.squareRotation (r, (s, p.2))).1, p.1),
        (unitInterval.squareRotation (r, (s, p.2))).2) := rfl

/-- The rotated structure map sends the base point to the base point. -/
theorem rotStructMap_base (k : ℕ) (rs : I × I) :
    X.rotStructMap k (rs, X.suspension.base k) = X.suspension.base (k + 1) :=
  X.suspensionMk_structMap_eq_base k (Or.inl rfl)

/-- The rotated structure map sends the points with circle coordinate `s = 0` or `s = 1` to the
base point. -/
theorem rotStructMap_of_mem (k : ℕ) (r : I) {s : I} (hs : s = 0 ∨ s = 1)
    (z : X.suspension.space k) : X.rotStructMap k ((r, s), z) = X.suspension.base (k + 1) := by
  induction z using Quot.ind with
  | _ p =>
    refine X.suspensionMk_structMap_eq_base k (Or.inr ?_)
    refine unitInterval.squareRotation_mem_boundary _ ?_
    rcases hs with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- At time `0` the rotated structure map is the structure map of `X ∧ S¹`. -/
theorem rotStructMap_zero (k : ℕ) (s : I) (z : X.suspension.space k) :
    X.rotStructMap k ((0, s), z) = X.suspension.structMap k (s, z) := by
  induction z using Quot.ind with
  | _ p =>
    refine (X.rotStructMap_mk k 0 s p).trans ?_
    rw [unitInterval.squareRotation_zero]
    rfl

/-- At time `1` the rotated structure map is `(s, z) ↦ [c z, 1 - s]`, where
`c : X_k ∧ S¹ → X_{k+1}` is given by the structure map of `X`. -/
theorem rotStructMap_one (k : ℕ) (s : I) (z : X.suspension.space k) :
    X.rotStructMap k ((1, s), z) = X.suspensionMk (k + 1) (X.suspensionCollapse k z, σ s) := by
  induction z using Quot.ind with
  | _ p =>
    refine (X.rotStructMap_mk k 1 s p).trans ?_
    rw [unitInterval.squareRotation_one]
    rfl

/-- For a loop `γ` of `X_k ∧ S¹` and a point `(a, b)` on the boundary of the square, the class of
`(c (γ a), b)` in `X_{k+1} ∧ S¹` is the base point, where `c : X_k ∧ S¹ → X_{k+1}` is given by
the structure map of `X`. -/
theorem suspensionMk_collapse_eq_base (k : ℕ)
    (γ : Path (X.suspension.base k) (X.suspension.base k)) {ab : I × I}
    (h : ab ∈ unitInterval.squareBoundary) :
    X.suspensionMk (k + 1) (X.suspensionCollapse k (γ ab.1), ab.2) =
      X.suspension.base (k + 1) := by
  obtain ⟨a, b⟩ := ab
  rcases h with h | h | h | h
  · rw [show a = 0 from h, Path.source, suspensionCollapse_base]
    exact X.suspensionMk_eq_base (Or.inl rfl)
  · rw [show a = 1 from h, Path.target, suspensionCollapse_base]
    exact X.suspensionMk_eq_base (Or.inl rfl)
  · exact X.suspensionMk_eq_base (Or.inr (Or.inl h))
  · exact X.suspensionMk_eq_base (Or.inr (Or.inr h))

/-- The two ways to suspend a cube `γ` of loops of `X_k ∧ S¹` to a cube of loops of
`X_{k+1} ∧ S¹` are homotopic: make the loop coordinate a cube coordinate and take the loops
`u ↦ [·, u]`, or apply the structure map of the loop spectrum.  The homotopy rotates the square
of the two coordinates involved. -/
theorem mapLoop_collapseLoop_homotopic (k m : ℕ)
    (γ : GenLoop (Fin m) (X.suspension.loop.space k) (X.suspension.loop.base k)) :
    GenLoop.Homotopic (X.loopUnit.mapLoop (k + 1) (X.collapseLoop k m γ))
      (X.suspension.loop.suspendLoop k m γ) := by
  let Γ (y : Fin (m + 1) → I) : Path (X.suspension.base k) (X.suspension.base k) :=
    γ fun i => y i.succ
  have hΓ : Continuous Γ := γ.1.continuous.comp (continuous_pi fun i => continuous_apply i.succ)
  have hΓb (y : Fin (m + 1) → I) (j : Fin m) (hj : y j.succ = 0 ∨ y j.succ = 1) :
      Γ y = Path.refl (X.suspension.base k) := γ.2 (fun i => y i.succ) ⟨j, hj⟩
  have hρ : Continuous fun q : (I × (Fin (m + 1) → I)) × I =>
      unitInterval.squareRotation (q.1.1, (q.1.2 0, q.2)) :=
    unitInterval.squareRotation.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (((continuous_apply 0).comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
  let E₁ : C((I × (Fin (m + 1) → I)) × I, X.suspension.space (k + 1)) :=
    ⟨fun q => X.suspensionMk (k + 1) (X.suspensionCollapse k
        (Γ q.1.2 (unitInterval.squareRotation (q.1.1, (q.1.2 0, q.2))).1),
        (unitInterval.squareRotation (q.1.1, (q.1.2 0, q.2))).2),
      (X.suspensionMk (k + 1)).continuous.comp (((X.suspensionCollapse k).continuous.comp
        (continuous_eval.comp ((hΓ.comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_fst.comp hρ)))).prodMk (continuous_snd.comp hρ))⟩
  let E₂ : C((I × (Fin (m + 1) → I)) × I, X.suspension.space (k + 1)) :=
    ⟨fun q => X.rotStructMap k ((q.1.1, q.1.2 0), Γ q.1.2 q.2),
      (X.rotStructMap k).continuous.comp (((continuous_fst.comp continuous_fst).prodMk
        ((continuous_apply 0).comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_eval.comp ((hΓ.comp (continuous_snd.comp continuous_fst)).prodMk
            continuous_snd)))⟩
  refine GenLoop.homotopic_of_pathFamilies _ _ E₁ E₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, y⟩
    exact X.suspensionMk_collapse_eq_base k (Γ y)
      (unitInterval.squareRotation_mem_boundary r (Or.inr (Or.inr (Or.inl rfl))))
  · rintro ⟨r, y⟩
    exact X.suspensionMk_collapse_eq_base k (Γ y)
      (unitInterval.squareRotation_mem_boundary r (Or.inr (Or.inr (Or.inr rfl))))
  · rintro r y ⟨i, hi⟩ u
    induction i using Fin.cases with
    | zero =>
      refine X.suspensionMk_collapse_eq_base k (Γ y)
        (unitInterval.squareRotation_mem_boundary r ?_)
      rcases hi with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    | succ j =>
      change X.suspensionMk (k + 1) (X.suspensionCollapse k (Γ y _), _) = _
      rw [hΓb y j hi, Path.refl_apply, suspensionCollapse_base]
      exact X.suspensionMk_eq_base (Or.inl rfl)
  · rintro ⟨r, y⟩
    change X.rotStructMap k ((r, y 0), Γ y 0) = _
    rw [Path.source]
    exact X.rotStructMap_base k _
  · rintro ⟨r, y⟩
    change X.rotStructMap k ((r, y 0), Γ y 1) = _
    rw [Path.target]
    exact X.rotStructMap_base k _
  · rintro r y ⟨i, hi⟩ u
    induction i using Fin.cases with
    | zero => exact X.rotStructMap_of_mem k r hi _
    | succ j =>
      change X.rotStructMap k ((r, y 0), Γ y u) = _
      rw [hΓb y j hi, Path.refl_apply]
      exact X.rotStructMap_base k _
  · intro y u
    change X.suspensionMk (k + 1) (X.suspensionCollapse k
        (Γ y (unitInterval.squareRotation (0, (y 0, u))).1),
        (unitInterval.squareRotation (0, (y 0, u))).2) = _
    rw [unitInterval.squareRotation_zero]
    rfl
  · intro y u
    exact X.rotStructMap_zero k (y 0) (Γ y u)
  · intro y u
    change X.suspensionMk (k + 1) (X.suspensionCollapse k
        (Γ y (unitInterval.squareRotation (1, (y 0, u))).1),
        (unitInterval.squareRotation (1, (y 0, u))).2) = X.rotStructMap k ((1, y 0), Γ y u)
    rw [unitInterval.squareRotation_one, rotStructMap_one]

/-- The map `X → Ω(X ∧ S¹)` is a weak equivalence of spectra. -/
theorem weakEquivalences_loopUnit : weakEquivalences X.loopUnit :=
  weakEquivalences_of_interleaving X.loopUnit
    (fun k m _ => Quotient.map (X.collapseLoop k m) fun _ _ h => X.collapseLoop_homotopic k m h)
    (fun k m _ x => by
      induction x using Quotient.inductionOn with
      | _ γ => exact congrArg Quotient.mk' (GenLoop.ext _ _ fun y => rfl))
    (fun k m _ y => by
      induction y using Quotient.inductionOn with
      | _ γ => exact Quotient.sound (X.mapLoop_collapseLoop_homotopic k m γ))

end SequentialSpectrum
