/-
The reduced suspension of pointed maps, pointed homotopies and pointed homotopy equivalences.
-/
import Canon.AlgebraicTopology.LoopSpace.Basic
import Canon.Lemmas.Topology.PairHomotopy
import Mathlib.Topology.CompactOpen

/-!
# Suspension of pointed homotopy equivalences

The reduced suspension `PointedTopCat.suspension` of a pointed space `X` is the quotient of
`X × [0, 1]` by the set of the points `(x, t)` with `x` the base point, `t = 0` or `t = 1`.  A
family of pointed maps `X → Y` which is continuous in a parameter from a locally compact space
induces such a family between the suspensions.  Hence a homotopy equivalence of pointed spaces
induces one between their suspensions, and between their iterated suspensions.

## Main results

* `PointedTopCat.hom_pt`: morphisms of pointed spaces keep the base point.
* `PointedTopCat.suspension_mk_eq_mk_iff`: when two points of `X × [0, 1]` give the same point
  of the suspension.
* `PointedTopCat.exists_suspension_lift`, `PointedTopCat.exists_suspension_map`: families of
  maps of suspensions from families of maps of cylinders, and of pointed maps.
* `PointedTopCat.nonempty_basedHomotopyEquiv_suspension`,
  `PointedTopCat.nonempty_basedHomotopyEquiv_iteratedSuspension`: suspensions of homotopy
  equivalent pointed spaces are homotopy equivalent.
* `PointedTopCat.iteratedSuspension_add_obj`: `Σ^(m + n) X = Σ^n (Σ^m X)`.
* `PointedTopCat.congruence_homotopic`: homotopy of pointed maps through pointed maps is a
  congruence.
* `PointedTopCat.homotopic_suspension_map`, `PointedTopCat.homotopic_iteratedSuspension_map`:
  suspensions of homotopic pointed maps are homotopic.
-/

universe u v

open unitInterval CategoryTheory

namespace PointedTopCat

/-- A morphism of pointed spaces maps the base point to the base point. -/
theorem hom_pt {X Y : PointedTopCat.{u}} (f : X ⟶ Y) : f.right.hom X.pt = Y.pt :=
  ConcreteCategory.congr_hom (Under.w f) PUnit.unit

/-- Two points of `X × [0, 1]` give the same point of the reduced suspension of `X` exactly when
they are equal or both lie in the collapsed set. -/
theorem suspension_mk_eq_mk_iff (X : PointedTopCat.{u}) (p q : X.right × I) :
    (Quot.mk _ p : (suspension.obj X).right) = Quot.mk _ q ↔
      p = q ∨ (SuspensionCollapsed X.pt p ∧ SuspensionCollapsed X.pt q) := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b hab => exact Or.inr hab
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h1⟩
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, h2⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨h3, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h4⟩
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

/-- A point of `X × [0, 1]` gives the base point of the reduced suspension of `X` exactly when
it lies in the collapsed set. -/
theorem suspension_mk_eq_pt_iff (X : PointedTopCat.{u}) (p : X.right × I) :
    (Quot.mk _ p : (suspension.obj X).right) = (suspension.obj X).pt ↔
      SuspensionCollapsed X.pt p := by
  have h0 : SuspensionCollapsed X.pt (X.pt, (0 : I)) := Or.inl rfl
  change (Quot.mk _ p : (suspension.obj X).right) = Quot.mk _ (X.pt, 0) ↔ _
  rw [suspension_mk_eq_mk_iff]
  constructor
  · rintro (rfl | h)
    · exact h0
    · exact h.1
  · exact fun h => Or.inr ⟨h, h0⟩

/-- **Maps of suspensions from maps of cylinders.**  A family of maps `X × [0, 1] → Y × [0, 1]`
which preserve the collapsed sets, continuous in a parameter from a locally compact space `T`,
induces a family of maps between the reduced suspensions, continuous in the parameter. -/
theorem exists_suspension_lift {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    (X : PointedTopCat.{u}) (Y : PointedTopCat.{v}) (G : C(T × (X.right × I), Y.right × I))
    (hG : ∀ t p, SuspensionCollapsed X.pt p → SuspensionCollapsed Y.pt (G (t, p))) :
    ∃ K : C(T × (suspension.obj X).right, (suspension.obj Y).right),
      ∀ (t : T) (p : X.right × I), K (t, Quot.mk _ p) = Quot.mk _ (G (t, p)) := by
  have hwd : ∀ (t : T) (p q : X.right × I),
      SuspensionCollapsed X.pt p ∧ SuspensionCollapsed X.pt q →
      (Quot.mk _ (G (t, p)) : (suspension.obj Y).right) = Quot.mk _ (G (t, q)) :=
    fun t p q hpq => Quot.sound ⟨hG t p hpq.1, hG t q hpq.2⟩
  let K : T × (suspension.obj X).right → (suspension.obj Y).right := fun z =>
    Quot.lift (fun p : X.right × I => (Quot.mk _ (G (z.1, p)) : (suspension.obj Y).right))
      (hwd z.1) z.2
  have hK : Continuous K := by
    refine (isQuotientMap_quot_mk (r := fun p q : X.right × I =>
      SuspensionCollapsed X.pt p ∧ SuspensionCollapsed X.pt q)).continuous_lift_prod_right ?_
    change Continuous fun p : T × (X.right × I) =>
      (Quot.mk _ (G p) : (suspension.obj Y).right)
    exact continuous_quot_mk.comp G.continuous
  exact ⟨⟨K, hK⟩, fun t p => rfl⟩

/-- **Suspension of a family of pointed maps.**  A family of maps `X → Y` preserving the base
points, continuous in a parameter from a locally compact space `T`, induces a family of maps
between the reduced suspensions, continuous in the parameter: the point `[x, s]` goes to
`[H (t, x), s]`. -/
theorem exists_suspension_map {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    (X : PointedTopCat.{u}) (Y : PointedTopCat.{v}) (H : C(T × X.right, Y.right))
    (hH : ∀ t, H (t, X.pt) = Y.pt) :
    ∃ K : C(T × (suspension.obj X).right, (suspension.obj Y).right),
      ∀ (t : T) (x : X.right) (s : I),
        K (t, Quot.mk _ (x, s)) = Quot.mk _ (H (t, x), s) := by
  obtain ⟨K, hK⟩ := exists_suspension_lift X Y
    ⟨fun z => (H (z.1, z.2.1), z.2.2), by fun_prop⟩ (by
      rintro t ⟨x, s⟩ (h | h | h)
      · exact Or.inl (by rw [show x = X.pt from h]; exact hH t)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))
  exact ⟨K, fun t x s => hK t (x, s)⟩

/-- A homotopy equivalence of pointed spaces induces a homotopy equivalence of their reduced
suspensions. -/
theorem nonempty_basedHomotopyEquiv_suspension {X : PointedTopCat.{u}} {Y : PointedTopCat.{v}}
    (h : Nonempty (ContinuousMap.BasedHomotopyEquiv X.pt Y.pt)) :
    Nonempty (ContinuousMap.BasedHomotopyEquiv (suspension.obj X).pt (suspension.obj Y).pt) := by
  obtain ⟨e⟩ := h
  -- the suspensions of the two maps
  obtain ⟨F, hF⟩ := exists_suspension_map (T := PUnit.{1}) X Y
    (e.toFun.1.comp ContinuousMap.snd) fun _ => e.toFun.2
  obtain ⟨G, hG⟩ := exists_suspension_map (T := PUnit.{1}) Y X
    (e.invFun.1.comp ContinuousMap.snd) fun _ => e.invFun.2
  let f : C((suspension.obj X).right, (suspension.obj Y).right) :=
    F.comp ⟨fun z => (PUnit.unit, z), by fun_prop⟩
  let g : C((suspension.obj Y).right, (suspension.obj X).right) :=
    G.comp ⟨fun z => (PUnit.unit, z), by fun_prop⟩
  have hf : ∀ (x : X.right) (s : I), f (Quot.mk _ (x, s)) = Quot.mk _ (e.toFun.1 x, s) :=
    fun x s => hF PUnit.unit x s
  have hg : ∀ (y : Y.right) (s : I), g (Quot.mk _ (y, s)) = Quot.mk _ (e.invFun.1 y, s) :=
    fun y s => hG PUnit.unit y s
  -- the suspensions of the two homotopies
  obtain ⟨L, hL0, hL1, hL⟩ := ContinuousMap.exists_map_of_homotopicOfPairs e.left_inv
  obtain ⟨R, hR0, hR1, hR⟩ := ContinuousMap.exists_map_of_homotopicOfPairs e.right_inv
  obtain ⟨L', hL'⟩ := exists_suspension_map X X L fun t => hL t _ rfl
  obtain ⟨R', hR'⟩ := exists_suspension_map Y Y R fun t => hR t _ rfl
  refine ⟨⟨⟨f, ?_⟩, ⟨g, ?_⟩, ?_, ?_⟩⟩
  · change f (Quot.mk _ (X.pt, 0)) = Quot.mk _ (Y.pt, 0)
    rw [hf, e.toFun.2]
  · change g (Quot.mk _ (Y.pt, 0)) = Quot.mk _ (X.pt, 0)
    rw [hg, e.invFun.2]
  · refine ContinuousMap.homotopicOfPairs_of_map L' ?_ ?_ ?_
    · intro z
      induction z using Quot.ind with
      | mk p =>
        obtain ⟨x, s⟩ := p
        rw [hL', hL0]
        change _ = g (f (Quot.mk _ (x, s)))
        rw [hf, hg]
        rfl
    · intro z
      induction z using Quot.ind with
      | mk p =>
        obtain ⟨x, s⟩ := p
        rw [hL', hL1]
        rfl
    · intro t z hz
      rw [Set.mem_singleton_iff] at hz ⊢
      rw [hz]
      change L' (t, Quot.mk _ (X.pt, 0)) = Quot.mk _ (X.pt, 0)
      rw [hL', hL t _ rfl]
  · refine ContinuousMap.homotopicOfPairs_of_map R' ?_ ?_ ?_
    · intro z
      induction z using Quot.ind with
      | mk p =>
        obtain ⟨y, s⟩ := p
        rw [hR', hR0]
        change _ = f (g (Quot.mk _ (y, s)))
        rw [hg, hf]
        rfl
    · intro z
      induction z using Quot.ind with
      | mk p =>
        obtain ⟨y, s⟩ := p
        rw [hR', hR1]
        rfl
    · intro t z hz
      rw [Set.mem_singleton_iff] at hz ⊢
      rw [hz]
      change R' (t, Quot.mk _ (Y.pt, 0)) = Quot.mk _ (Y.pt, 0)
      rw [hR', hR t _ rfl]

/-- A homotopy equivalence of pointed spaces induces a homotopy equivalence of their `n`-fold
reduced suspensions. -/
theorem nonempty_basedHomotopyEquiv_iteratedSuspension {X : PointedTopCat.{u}}
    {Y : PointedTopCat.{v}} (h : Nonempty (ContinuousMap.BasedHomotopyEquiv X.pt Y.pt)) (n : ℕ) :
    Nonempty (ContinuousMap.BasedHomotopyEquiv ((iteratedSuspension n).obj X).pt
      ((iteratedSuspension n).obj Y).pt) := by
  induction n with
  | zero => exact h
  | succ n ih => exact nonempty_basedHomotopyEquiv_suspension ih

/-- The `(m + n)`-fold reduced suspension is the `n`-fold suspension of the `m`-fold one. -/
theorem iteratedSuspension_add_obj (X : PointedTopCat.{u}) (m n : ℕ) :
    (iteratedSuspension (m + n)).obj X =
      (iteratedSuspension n).obj ((iteratedSuspension m).obj X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change suspension.obj ((iteratedSuspension (m + n)).obj X) = _
    rw [ih]
    rfl

/-- A morphism of pointed spaces maps the base point into the set of the base point. -/
theorem mapsTo_pt {X Y : PointedTopCat.{u}} (f : X ⟶ Y) :
    Set.MapsTo f.right.hom {X.pt} {Y.pt} := fun x hx => by
  rw [Set.mem_singleton_iff] at hx ⊢
  rw [hx, hom_pt]

/-- Homotopy of pointed maps through pointed maps is a congruence on the category of pointed
spaces. -/
instance congruence_homotopic : Congruence homotopic.{u} where
  equivalence :=
    { refl := fun f => ContinuousMap.HomotopicWith.refl _ (mapsTo_pt f)
      symm := fun h => ContinuousMap.HomotopicWith.symm h
      trans := fun h h' => ContinuousMap.HomotopicWith.trans h h' }
  comp_left f _ _ h := ContinuousMap.homotopicOfPairs_comp_right f.right.hom (mapsTo_pt f) h
  comp_right g h := ContinuousMap.homotopicOfPairs_comp_left g.right.hom (mapsTo_pt g) h

/-- Identifications of the source and of the target do not change whether two pointed maps are
homotopic through pointed maps. -/
theorem homotopic_eqToHom_comp_comp_eqToHom_iff {A A' B B' : PointedTopCat.{u}} (p : A' = A)
    (q : B = B') (f g : A ⟶ B) :
    homotopic (eqToHom p ≫ f ≫ eqToHom q) (eqToHom p ≫ g ≫ eqToHom q) ↔ homotopic f g := by
  subst p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The reduced suspensions of pointed maps which are homotopic through pointed maps are
homotopic through pointed maps. -/
theorem homotopic_suspension_map {X Y : PointedTopCat.{u}} {f g : X ⟶ Y} (h : homotopic f g) :
    homotopic (suspension.map f) (suspension.map g) := by
  obtain ⟨H, h0, h1, hH⟩ := ContinuousMap.exists_map_of_homotopicOfPairs h
  obtain ⟨K, hK⟩ := exists_suspension_map X Y H fun t => hH t _ rfl
  refine ContinuousMap.homotopicOfPairs_of_map K ?_ ?_ ?_
  · intro z
    induction z using Quot.ind with | mk p => ?_
    exact (hK 0 p.1 p.2).trans (congrArg (Quot.mk _) (Prod.ext (h0 p.1) rfl))
  · intro z
    induction z using Quot.ind with | mk p => ?_
    exact (hK 1 p.1 p.2).trans (congrArg (Quot.mk _) (Prod.ext (h1 p.1) rfl))
  · intro t z hz
    rw [Set.mem_singleton_iff] at hz ⊢
    rw [hz]
    exact (hK t X.pt 0).trans (congrArg (Quot.mk _) (Prod.ext (hH t _ rfl) rfl))

/-- The iterated reduced suspensions of pointed maps which are homotopic through pointed maps
are homotopic through pointed maps. -/
theorem homotopic_iteratedSuspension_map {X Y : PointedTopCat.{u}} {f g : X ⟶ Y}
    (h : homotopic f g) (n : ℕ) :
    homotopic ((iteratedSuspension n).map f) ((iteratedSuspension n).map g) := by
  induction n with
  | zero => exact h
  | succ n ih => exact homotopic_suspension_map ih

/-- Pointed maps whose `j`-fold suspensions are homotopic through pointed maps have homotopic
`j'`-fold suspensions for every `j' ≥ j`. -/
theorem homotopic_iteratedSuspension_map_of_le {X Y : PointedTopCat.{u}} {f g : X ⟶ Y} {j : ℕ}
    (h : homotopic ((iteratedSuspension j).map f) ((iteratedSuspension j).map g)) {j' : ℕ}
    (hj : j ≤ j') :
    homotopic ((iteratedSuspension j').map f) ((iteratedSuspension j').map g) := by
  induction j', hj using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact homotopic_suspension_map ih

end PointedTopCat
