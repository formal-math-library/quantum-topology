/-
The moduli spaces of thick surfaces as quotients by mapping class groups.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.CoverHomology
import Canon.Lemmas.StatementNotions.OpenModuli.FlagSystem
import Canon.Lemmas.StatementNotions.OpenModuli.Restrict
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Oriented

/-!
# Moduli of thick surfaces

The families of thick surfaces are, up to isomorphism, the disjoint union of the quotients of the
Teichmüller spaces by the mapping class groups.

## Main definitions

* `StatementNotions.OpenModuli.thickSurfaces`: the oriented families of thick surfaces.
* `StatementNotions.OpenModuli.coverThickSurfaces`: their cover by Teichmüller spaces.
-/

open CategoryTheory Simplicial ChainFactorization Opposite

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

open SurfaceFamily

section Cover

variable {I : Type*} {G : I → Type*} [∀ i, Group (G i)] {χ : ∀ i, G i → ℤ}
  {T : ∀ i, Action SSet.{u} (G i)} {X : OrientedSimplicialSet.{u}}

namespace OrientedSimplicialSet

theorem eq_turn_of_turn_eq {k : ℤ} {n : ℕ} {σ τ : X.simplices _⦋n⦌} (h : X.turn k σ = τ) :
    σ = X.turn k τ := by
  rw [← h, turn_turn, turn_of_even ⟨k, rfl⟩]

/-- A cover is given by its quotient maps. -/
def Cover.ofProj (proj : ∀ (i : I) {n : ℕ}, (T i).V _⦋n⦌ → X.simplices _⦋n⦌)
    (map_proj : ∀ {i : I} {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : (T i).V _⦋n⦌),
      X.simplices.map θ.op (proj i x) = proj i ((T i).V.map θ.op x))
    (exists_proj : ∀ {n : ℕ} (σ : X.simplices _⦋n⦌), ∃ i x k, X.turn k (proj i x) = σ)
    (proj_act : ∀ {i : I} {n : ℕ} (g : G i) (x : (T i).V _⦋n⦌),
      proj i (((T i).ρ g).app (op ⦋n⦌) x) = X.turn (χ i g) (proj i x))
    (eq_of_proj : ∀ {i j : I} {n : ℕ} (x : (T i).V _⦋n⦌) (y : (T j).V _⦋n⦌) (k : ℤ),
      proj j y = X.turn k (proj i x) → i = j)
    (exists_act : ∀ {i : I} {n : ℕ} (x y : (T i).V _⦋n⦌) (k : ℤ), proj i y = X.turn k (proj i x) →
      ∃ g : G i, ((T i).ρ g).app (op ⦋n⦌) x = y ∧ Even (χ i g + k)) : X.Cover χ T where
  type σ := (exists_proj σ).choose
  proj := proj
  type_turn k σ := by
    obtain ⟨x, l, h⟩ := (exists_proj σ).choose_spec
    obtain ⟨x', l', h'⟩ := (exists_proj (X.turn k σ)).choose_spec
    refine (eq_of_proj x x' (l' + (k + l)) ?_).symm
    rw [eq_turn_of_turn_eq h', ← turn_turn, ← turn_turn, h]
  type_proj x := by
    obtain ⟨y, l, h⟩ := (exists_proj (proj _ x)).choose_spec
    exact eq_of_proj y x l h.symm
  map_proj := map_proj
  exists_proj := exists_proj
  proj_act := proj_act
  exists_act := exists_act

end OrientedSimplicialSet

end Cover

variable {L : Type u} {T : OrientationTheory L} {α β : OpenBoundary L} {n : ℕ}

variable (T α β) in
/-- The oriented families of thick surfaces. -/
abbrev thickSurfaces : OrientedSimplicialSet.{u} :=
  ((orientedSystem T).hom α β).restrict
    ((orientedSystem T).part (P := fun _ x => x.1.IsThick) fun θ _ h => h.comap θ.toOrderHom) (by
      rintro n _ ⟨x, hx, rfl⟩
      exact ⟨(orientedSystem T).reverse x, hx, ((orientedSystem T).reverse_cls x).symm⟩)

/-- The class of an oriented family. -/
abbrev thickClass (X : SurfaceFamily α.1 β.1 n) (hX : X.IsThick) (a : T.Or X) :
    (thickSurfaces T α β).simplices _⦋n⦌ :=
  ⟨(orientedSystem T).cls (α := α) (β := β) (n := n) ⟨X, a⟩, ⟨X, a⟩, hX, rfl⟩

/-- The class of an oriented family up to reversal. -/
theorem turn_thickClass (k : ℤ) {X : SurfaceFamily α.1 β.1 n} (hX : X.IsThick) (a : T.Or X) :
    (thickSurfaces T α β).turn k (thickClass X hX a) =
      thickClass X hX (if Even k then a else T.neg a) := by
  unfold OrientedSimplicialSet.turn
  split_ifs
  · rfl
  · exact Subtype.ext ((orientedSystem T).reverse_cls (⟨X, a⟩ : Σ X : SurfaceFamily _ _ _, T.Or X))

theorem thickClass_eq {X X' : SurfaceFamily α.1 β.1 n} {hX : X.IsThick} {hX' : X'.IsThick}
    {a : T.Or X} {a' : T.Or X'} : thickClass X hX a = thickClass X' hX' a' ↔
      ∃ φ, IsIso X X' φ ∧ T.Carries φ a a' :=
  Subtype.ext_iff.trans (orientedSystem T).cls_eq_cls

theorem SurfaceFamily.IsThick.family {α β : OpenClosedBoundary L} {Y : SurfaceFamily α β 0}
    (hY : Y.IsThick) (J : Y.Structures n) : (family J).IsThick := by
  obtain ⟨R, o, e, hR, he, h⟩ := hY
  exact ⟨R, o, e, hR, he, fun b => h default⟩

/-- The Teichmüller space with the action of the mapping class group, in any universe. -/
abbrev SurfaceFamily.teichmullerLift {α β : OpenClosedBoundary L} (Y : SurfaceFamily α β 0) :
    Action SSet.{u} Y.MappingClassGroup :=
  (SSet.uliftFunctor.{u, 0}.mapAction _).obj Y.teichmullerAction

variable (hT : T.IsSmooth) (o : ∀ i : ThickType α.1 β.1, T.Or i.surface)

/-- The class of the family given by a point of the Teichmüller space. -/
def thickProj (i : ThickType α.1 β.1) (x : i.surface.teichmuller _⦋n⦌) :
    (thickSurfaces T α β).simplices _⦋n⦌ :=
  Quotient.lift (fun J => thickClass _ (i.isThick_surface.family J) (hT.orient (o i) J))
    (fun J J' h => thickClass_eq.2 (by
      obtain ⟨ψ, h⟩ := hT.exists_isIso_of_teichmuller (o i) h
      exact ⟨_, h⟩)) x

theorem exists_isIso_of_thickProj {i j : ThickType α.1 β.1} {J : i.surface.Structures n}
    {J' : j.surface.Structures n} {k : ℤ}
    (h : thickProj hT o j (Quotient.mk _ J') =
      (thickSurfaces T α β).turn k (thickProj hT o i (Quotient.mk _ J))) :
    ∃ φ, IsIso (SurfaceFamily.family J) (SurfaceFamily.family J') φ ∧
      T.Carries (X := SurfaceFamily.family J) (Y := SurfaceFamily.family J') φ
        (if Even k then hT.orient (o i) J else T.neg (hT.orient (o i) J)) (hT.orient (o j) J') :=
  (thickClass_eq (hX' := j.isThick_surface.family J')).1
    ((turn_thickClass k (i.isThick_surface.family J) _).symm.trans h.symm)

/-- **The moduli of thick surfaces** are covered by the Teichmüller spaces. -/
def coverThickSurfaces : (thickSurfaces T α β).Cover
    (fun (i : ThickType α.1 β.1) (g : i.surface.MappingClassGroup) => T.parity g)
    fun i => i.surface.teichmullerLift :=
  .ofProj (fun i n x => thickProj hT o i x.down)
    (fun {i m n} θ ⟨x⟩ => by
      induction x using Quotient.inductionOn with
      | h J =>
        refine Subtype.ext (((orientedSystem T).map_cls θ _).trans ?_)
        exact congrArg (fun a => (orientedSystem T).cls (α := α) (β := β) (n := m)
          ⟨SurfaceFamily.family (J.comap θ.toOrderHom), a⟩) (hT.comap_orient (o i) θ.toOrderHom J))
    (fun {n} ⟨σ, ⟨X, a⟩, hX, h⟩ => by
      obtain ⟨i, J, k, φ, hφ, ho⟩ := hT.exists_isIso o hX a
      exact ⟨i, ⟨Quotient.mk _ J⟩, k, (turn_thickClass k (i.isThick_surface.family J) _).trans
        (((thickClass_eq (hX' := hX)).2 ⟨φ, hφ, ho⟩).trans (Subtype.ext h))⟩)
    (fun {i n} g ⟨x⟩ => by
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
      induction x using Quotient.inductionOn with
      | h J =>
        refine OrientedSimplicialSet.eq_turn_of_turn_eq ?_
        refine (turn_thickClass _ (i.isThick_surface.family (J.map γ)) _).trans ?_
        exact ((thickClass_eq (hX := i.isThick_surface.family J)).2
          ⟨_, isIso_map γ J, hT.carries_orient_const (o i) γ J _⟩).symm)
    (fun {i j n} ⟨x⟩ ⟨y⟩ k h => by
      induction x using Quotient.inductionOn with
      | h J =>
        induction y using Quotient.inductionOn with
        | h J' =>
          obtain ⟨φ, hφ, -⟩ := exists_isIso_of_thickProj hT o h
          exact ThickType.eq_of_isSmoothIso (hφ.isSmoothIso.member (Classical.arbitrary _)))
    fun {i n} ⟨x⟩ ⟨y⟩ k h => by
      induction x using Quotient.inductionOn with
      | h J =>
        induction y using Quotient.inductionOn with
        | h J' =>
          obtain ⟨φ, hφ, ho⟩ := exists_isIso_of_thickProj hT o h
          obtain ⟨γ, hγ, hk, -⟩ := hT.exists_map (o i) hφ ho
          exact ⟨γ, congrArg ULift.up (Quotient.sound hγ), hk⟩

end StatementNotions.OpenModuli

end
