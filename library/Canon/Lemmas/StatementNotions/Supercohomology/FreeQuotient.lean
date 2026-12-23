import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.CoefficientBar

/-!
# Quotients by free actions

Let a simplicial set `G` act freely on simplicial sets `X` and `Y`, with the quotients `A` and `B`.
If an equivariant map from `X` to `Y` is a weak equivalence, then so is the map from `A` to `B`.
Here a quotient is a map that is surjective on simplices, such that two simplices have the same
image only if exactly one element carries the first one to the second one.

## Main definitions

* `StatementNotions.FreeQuotient`: quotients by free actions.

## Main results

* `StatementNotions.FreeQuotient.isWeakEquivalence`: the maps of quotients.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismProgram.Bisimplicial (diag isWeakEquivalence_diag_map)
open SatakeTheory.AnimatedEquivalence (isWeakEquivalence_diag_map_of_flip)

namespace StatementNotions

variable {G X Y A B : SSet.{u}}

/-- The sequences of simplices with one image under a map, as a bisimplicial set. -/
def fibrePowers (q : X ⟶ A) : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj m :=
    { obj n := {x : Fin (m.unop.len + 1) → X.obj n // ∀ i j, q.app n (x i) = q.app n (x j)}
      map θ := ↾fun x => ⟨fun i => X.map θ (x.1 i), fun i j =>
        (NatTrans.naturality_apply q θ _).trans ((congrArg (A.map θ) (x.2 i j)).trans
          (NatTrans.naturality_apply q θ _).symm)⟩
      map_id n := ConcreteCategory.hom_ext _ _ fun x =>
        Subtype.ext (funext fun i => Functor.map_id_apply X n (x.1 i))
      map_comp θ η := ConcreteCategory.hom_ext _ _ fun x =>
        Subtype.ext (funext fun i => Functor.map_comp_apply X θ η (x.1 i)) }
  map φ := { app n := ↾fun x => ⟨fun i => x.1 (φ.unop.toOrderHom i), fun _ _ => x.2 _ _⟩ }

/-- The common image of the simplices of a sequence. -/
def fibreImage (q : X ⟶ A) : fibrePowers q ⟶ (Functor.const _).obj A where
  app m :=
    { app n := ↾fun x => q.app n (x.1 0)
      naturality n n' θ := by
        ext x
        exact NatTrans.naturality_apply q θ (x.1 0) }
  naturality m m' φ := by
    ext n x
    exact x.2 _ _

/-- The section of the images of sequences by constant sequences. -/
def fibreSection (q : X ⟶ A) {n : SimplexCategoryᵒᵖ} (s : A.obj n → X.obj n) :
    ((Functor.const SimplexCategoryᵒᵖ).obj A).flip.obj n ⟶ (fibrePowers q).flip.obj n where
  app m := ↾fun a => ⟨fun _ => s a, fun _ _ => rfl⟩

open Classical in
/-- The contraction of the sequences to the constant ones. -/
noncomputable def fibreContraction (q : X ⟶ A) {n : SimplexCategoryᵒᵖ} {s : A.obj n → X.obj n}
    (hs : ∀ a, q.app n (s a) = a) :
    (fibrePowers q).flip.obj n ⊗ Δ[1] ⟶ (fibrePowers q).flip.obj n where
  app m := ↾fun x => ⟨fun i => if SSet.stdSimplex.asOrderHom x.2 i = 0 then s (q.app n (x.1.1 0))
    else x.1.1 i, fun i j => by
      have h (i : Fin (m.unop.len + 1)) : q.app n (if SSet.stdSimplex.asOrderHom x.2 i = 0 then
          s (q.app n (x.1.1 0)) else x.1.1 i) = q.app n (x.1.1 0) := by
        split
        · exact hs _
        · exact x.1.2 _ _
      exact (h i).trans (h j).symm⟩
  naturality m m' φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun i => ?_)
    exact congrArg (fun a => if SSet.stdSimplex.asOrderHom x.2 (φ.unop.toOrderHom i) = 0 then s a
      else x.1.1 (φ.unop.toOrderHom i)) (x.1.2 _ _)

theorem isWeakEquivalence_diag_fibreImage (q : X ⟶ A)
    (hq : ∀ n, Function.Surjective (q.app n)) : IsWeakEquivalence (diag.map (fibreImage q)) := by
  refine isWeakEquivalence_diag_map_of_flip _ fun n => ?_
  choose s hs using hq n
  refine isWeakEquivalence_of_homotopyInverse _ (fibreSection q s)
    (HomotopyClass.mk_eq_of_homotopy ?_) (congrArg HomotopyClass.mk ?_)
  · exact
      { h := fibreContraction q hs
        h₀ := by
          refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
          exact Subtype.ext (funext fun i => if_pos (c := (0 : Fin 2) = 0) (e := x.1 i) rfl)
        h₁ := by
          refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
          exact Subtype.ext (funext fun i => if_neg (c := (1 : Fin 2) = 0)
            (t := s (q.app n (x.1 0))) one_ne_zero)
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }
  · ext m a
    exact hs a

/-- A map of the maps whose fibres are taken. -/
def fibrePowersMap {q : X ⟶ A} {r : Y ⟶ B} (f : X ⟶ Y) (g : A ⟶ B) (h : f ≫ r = q ≫ g) :
    fibrePowers q ⟶ fibrePowers r where
  app m :=
    { app n := ↾fun x => ⟨fun i => f.app n (x.1 i), fun i j =>
        (ConcreteCategory.congr_hom (NatTrans.congr_app h n) (x.1 i)).trans
          ((congrArg (g.app n) (x.2 i j)).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app h n) (x.1 j)).symm)⟩
      naturality n n' θ := ConcreteCategory.hom_ext _ _ fun x =>
        Subtype.ext (funext fun i => NatTrans.naturality_apply f θ (x.1 i)) }

theorem fibrePowersMap_comp_fibreImage {q : X ⟶ A} {r : Y ⟶ B} (f : X ⟶ Y) (g : A ⟶ B)
    (h : f ≫ r = q ≫ g) :
    fibrePowersMap f g h ≫ fibreImage r = fibreImage q ≫ (Functor.const _).map g := by
  ext m n x
  exact congrArg (fun f => f.app n (x.1 0)) h

/-- A map is the quotient by a free action of `G`. -/
structure FreeQuotient (G : SSet.{u}) (q : X ⟶ A) where
  /-- The action. -/
  act : G ⊗ X ⟶ X
  surjective (n : SimplexCategoryᵒᵖ) : Function.Surjective (q.app n)
  act_comp : act ≫ q = CartesianMonoidalCategory.snd G X ≫ q
  existsUnique {n : SimplexCategoryᵒᵖ} (x y : X.obj n) :
    q.app n x = q.app n y → ∃! g, act.app n (g, x) = y

/-- The sequences of simplices of a simplicial set. -/
def powers (G : SSet.{u}) (m : ℕ) : SSet.{u} where
  obj n := Fin m → G.obj n
  map θ := ↾fun g i => G.map θ (g i)
  map_id n := by
    ext g
    exact Functor.map_id_apply G n (g _)
  map_comp θ η := by
    ext g
    exact Functor.map_comp_apply G θ η (g _)

namespace FreeQuotient

variable {q : X ⟶ A} (F : FreeQuotient G q) {n : SimplexCategoryᵒᵖ}

theorem app_act (g : G.obj n) (x : X.obj n) : q.app n (F.act.app n (g, x)) = q.app n x :=
  congrArg (fun f => f.app n (g, x)) F.act_comp

theorem act_map {n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (g : G.obj n) (x : X.obj n) :
    F.act.app n' (G.map θ g, X.map θ x) = X.map θ (F.act.app n (g, x)) :=
  congrArg (fun f => f (g, x)) (F.act.naturality θ)

/-- A simplex with its translates. -/
def orbit {m : ℕ} (g : Fin m → G.obj n) (x : X.obj n) : Fin (m + 1) → X.obj n :=
  Fin.cons x fun i => F.act.app n (g i, x)

theorem app_orbit {m : ℕ} (g : Fin m → G.obj n) (x : X.obj n) (i : Fin (m + 1)) :
    q.app n (F.orbit g x i) = q.app n x := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i => exact F.app_act (g i) x

theorem exists_orbit_eq {m : ℕ} (x : Fin (m + 1) → X.obj n)
    (h : ∀ i, q.app n (x i) = q.app n (x 0)) : ∃ g, F.orbit g (x 0) = x := by
  choose g hg _ using fun i : Fin m => F.existsUnique (x 0) (x i.succ) (h i.succ).symm
  refine ⟨g, funext fun i => ?_⟩
  induction i using Fin.cases with
  | zero => rfl
  | succ i => exact hg i

theorem orbit_injective {m : ℕ} {g h : Fin m → G.obj n} {x y : X.obj n}
    (e : F.orbit g x = F.orbit h y) : g = h ∧ x = y := by
  obtain rfl : x = y := congrFun e 0
  refine ⟨funext fun i => ?_, rfl⟩
  exact (F.existsUnique x _ (F.app_act (g i) x).symm).unique rfl (congrFun e i.succ).symm

/-- The sequences of the translates of a simplex. -/
def translates (m : SimplexCategoryᵒᵖ) :
    powers G m.unop.len ⊗ X ⟶ (fibrePowers q).obj m where
  app n := ↾fun x => ⟨F.orbit (n := n) x.1 x.2, fun i j =>
    (F.app_orbit (n := n) x.1 x.2 i).trans (F.app_orbit (n := n) x.1 x.2 j).symm⟩
  naturality n n' θ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact F.act_map θ (@id (Fin m.unop.len → G.obj n) x.1 i) x.2)

theorem isIso_translates (m : SimplexCategoryᵒᵖ) : IsIso (F.translates m) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((F.translates m).app n) := by
    refine (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun x => ?_⟩
    · obtain ⟨h₁, h₂⟩ := F.orbit_injective (n := n) (congrArg Subtype.val h)
      exact Prod.ext h₁ h₂
    · obtain ⟨g, hg⟩ := F.exists_orbit_eq (n := n) x.1 fun i => x.2 i 0
      exact ⟨(g, x.1 0), Subtype.ext hg⟩
  exact NatIso.isIso_of_isIso_app _

variable {r : Y ⟶ B} (H : FreeQuotient G r) (f : X ⟶ Y) (g : A ⟶ B)

/-- **Quotients of weak equivalences by free actions are weak equivalences.** -/
theorem isWeakEquivalence (h : f ≫ r = q ≫ g) (hf : F.act ≫ f = G ◁ f ≫ H.act)
    (hw : IsWeakEquivalence f) : IsWeakEquivalence g := by
  have h₁ (m : SimplexCategoryᵒᵖ) : IsWeakEquivalence ((fibrePowersMap f g h).app m) := by
    have := F.isIso_translates m
    have := H.isIso_translates m
    refine (isWeakEquivalence_of_isIso (F.translates m)).of_comp_left ?_
    have e : F.translates m ≫ (fibrePowersMap f g h).app m =
        powers G m.unop.len ◁ f ≫ H.translates m := by
      refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x =>
        Subtype.ext (funext fun i => ?_)
      induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        exact congrArg (fun f => f.app n (@id (Fin m.unop.len → G.obj n) x.1 i, x.2)) hf
    rw [e]
    exact (hw.tensor_left _).comp (isWeakEquivalence_of_isIso _)
  have h₂ : IsWeakEquivalence (diag.map ((Functor.const SimplexCategoryᵒᵖ).map g)) := by
    refine (isWeakEquivalence_diag_fibreImage q F.surjective).of_comp_left ?_
    rw [← Functor.map_comp, ← fibrePowersMap_comp_fibreImage f g h, Functor.map_comp]
    exact (isWeakEquivalence_diag_map _ h₁).comp
      (isWeakEquivalence_diag_fibreImage r H.surjective)
  exact h₂

end FreeQuotient

end StatementNotions
