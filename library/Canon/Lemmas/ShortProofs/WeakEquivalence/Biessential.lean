/-
Weak equivalences out of finite semisimple 2-categories are surjective on objects up to equivalence.
-/
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorBiequivalence
import Canon.Lemmas.ShortProofs.WeakEquivalence.Condensation
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Weak equivalences of finite semisimple 2-categories

A weak equivalence asks every object of the target to be a condensate of a sum of values.  When
the source is a finite semisimple 2-category, with direct sums and split separable monads, and the
target is locally finite semisimple with adjoints, this is the same as being equivalent to a
value: the two notions of equivalence of such 2-categories agree.

## Main results

* `ShortProofs.WeakEquivalence.exists_retract_family`: finitely many objects lie in one.
* `ShortProofs.WeakEquivalence.exists_equivalence_of_generates`: generation gives essential
  surjectivity up to equivalence.
* `ShortProofs.WeakEquivalence.isWeakEquivalence_iff_exists_equivalence`: the comparison.
-/

universe w u

open CategoryTheory Bicategory Limits HigherFusion HigherFusion.Reduction

namespace ShortProofs.WeakEquivalence

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k}

/-- A retraction inside a composite with an isomorphism to an identity. -/
theorem retract_comp_retract {x y z : B} {p : x ⟶ y} {q : y ⟶ x} {i : y ⟶ z} {j : z ⟶ y}
    (e : i ≫ j ≅ 𝟙 y) (u : 𝟙 x ⟶ p ≫ q) (v : p ≫ q ⟶ 𝟙 x) :
    (u ⊗≫ p ◁ e.inv ▷ q ⊗≫ 𝟙 ((p ≫ i) ≫ j ≫ q)) ≫
        (𝟙 ((p ≫ i) ≫ j ≫ q) ⊗≫ p ◁ e.hom ▷ q ⊗≫ v) =
      u ≫ v := by
  calc _ = u ⊗≫ p ◁ (e.inv ≫ e.hom) ▷ q ⊗≫ v := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- In a 2-category with direct sums, the identities of finitely many objects are retracts of
composites through one object. -/
theorem exists_retract_family (h : HasFiniteDirectSums B.Obj) {n : ℕ} (x : Fin n → B) :
    ∃ (X : B) (ι : ∀ i, x i ⟶ X) (π : ∀ i, X ⟶ x i) (u : ∀ i, 𝟙 (x i) ⟶ ι i ≫ π i)
      (v : ∀ i, ι i ≫ π i ⟶ 𝟙 (x i)), ∀ i, u i ≫ v i = 𝟙 (𝟙 (x i)) := by
  induction n with
  | zero =>
    obtain ⟨Z, -⟩ := h.exists_isZero
    exact ⟨Z, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨X, ι, π, u, v, huv⟩ := ih fun i => x i.succ
    obtain ⟨S⟩ := h.nonempty_binaryDirectSum (x 0) X
    refine ⟨S.pt, Fin.cases S.ι₁ fun i => ι i ≫ S.ι₂, Fin.cases S.π₁ fun i => S.π₂ ≫ π i,
      Fin.cases S.ιπ₁.inv fun i => show 𝟙 (x i.succ) ⟶ (ι i ≫ S.ι₂) ≫ S.π₂ ≫ π i from
        u i ⊗≫ ι i ◁ S.ιπ₂.inv ▷ π i ⊗≫ 𝟙 ((ι i ≫ S.ι₂) ≫ S.π₂ ≫ π i),
      Fin.cases S.ιπ₁.hom fun i => show (ι i ≫ S.ι₂) ≫ S.π₂ ≫ π i ⟶ 𝟙 (x i.succ) from
        𝟙 ((ι i ≫ S.ι₂) ≫ S.π₂ ≫ π i) ⊗≫ ι i ◁ S.ιπ₂.hom ▷ π i ⊗≫ v i,
      Fin.cases S.ιπ₁.inv_hom_id fun i => ?_⟩
    exact (retract_comp_retract S.ιπ₂ (u i) (v i)).trans (huv i)

/-- A 2-morphism out of a composite `f ≫ g` into an identity factors through the counit of a left
adjoint of `f`. -/
theorem whiskerLeft_mate_comp_counit {a b : B} {l : a ⟶ b} {f : b ⟶ a}
    (adj : Bicategory.Adjunction l f) {g : a ⟶ b} (r : f ≫ g ⟶ 𝟙 b) :
    f ◁ (𝟙 _ ⊗≫ adj.unit ▷ g ⊗≫ l ◁ r ⊗≫ 𝟙 l) ≫ adj.counit = r := by
  calc _ = 𝟙 _ ⊗≫ f ◁ adj.unit ▷ g ⊗≫ ((f ≫ l) ◁ r ≫ adj.counit ▷ 𝟙 b) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ▷ g ⊗≫ r := by
      rw [whisker_exchange, rightZigzag]; bicategory
    _ = r := by rw [adj.right_triangle]; bicategory

section Pseudofunctor

variable {M D : Type u} [Bicategory.{u, u} M] [Bicategory.{u, u} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

/-- An adjunction with split counit out of a value comes, up to equivalence, from a value of a
pseudofunctor that is an equivalence on the endomorphisms there, if separable monads split. -/
theorem exists_equivalence_of_adjunction (G : M ⥤ᵖ D) {X : M} [(G.mapFunctor X X).IsEquivalence]
    (hsplit : SeparableMonadsSplit M) (hD : ∀ b c : D, Linear.IsFiniteSemisimple k (b ⟶ c))
    {y : D} {l : G.obj X ⟶ y} {f : y ⟶ G.obj X} (adj : Bicategory.Adjunction l f)
    (t : 𝟙 y ⟶ f ≫ l) (ht : t ≫ adj.counit = 𝟙 (𝟙 y)) :
    ∃ b : M, Nonempty (Bicategory.Equivalence (G.obj b) y) := by
  let p := (G.mapFunctor X X).objPreimage (l ≫ f)
  let e : G.map p ≅ l ≫ f := (G.mapFunctor X X).objObjPreimageIso _
  obtain ⟨h₁, h₂⟩ := adjunctionMul_section adj t
  let mon₀ : MonObj (C := EndMonoidal (G.obj X)) (l ≫ f) :=
    { one := adj.unit
      mul := adjunctionMul adj
      one_mul := adjunctionMul_one' adj
      mul_one := adjunctionMul_one adj
      mul_assoc := adjunctionMul_assoc adj }
  let _ : MonObj (G.map p) := MonObj.ofIso (C := EndMonoidal (G.obj X)) e.symm
  have hμ : adjunctionMul adj ≫ e.inv =
      e.inv ▷ (l ≫ f) ≫ G.map p ◁ e.inv ≫ monadMul (G.map p) := by
    change _ = _ ≫ _ ≫ (MonoidalCategoryStruct.tensorHom (C := EndMonoidal (G.obj X)) e.hom e.hom ≫
      adjunctionMul adj ≫ e.inv)
    rw [show MonoidalCategoryStruct.tensorHom (C := EndMonoidal (G.obj X)) e.hom e.hom =
      e.hom ▷ G.map p ≫ (l ≫ f) ◁ e.hom from MonoidalCategory.tensorHom_def _ _]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]
  let sec₀ := l ◁ ((λ_ f).inv ≫ t ▷ f ≫ (α_ f l f).hom) ≫ (α_ l f (l ≫ f)).inv
  have hsec : sec₀ ≫ adjunctionMul adj = 𝟙 (l ≫ f) := by
    calc _ = 𝟙 _ ⊗≫ l ◁ (t ≫ adj.counit) ▷ f ⊗≫ 𝟙 _ := by
          simp only [sec₀, adjunctionMul]; bicategory
      _ = _ := by rw [ht]; bicategory
  obtain ⟨_, hp, hmul⟩ := exists_monad_preimage G p
    (isSeparableMonad_of_iso e.symm (adjunctionMul adj) sec₀ hμ h₂ h₁ hsec)
  obtain ⟨b, m, m', S, hS⟩ := hsplit X p hp
  obtain ⟨c, hc⟩ := hS.exists_splitEpi
  have h₃ : SplitsThrough p (monadMul p) b :=
    ⟨m, m', S.adj, ⟨c, hc⟩, S.ψ, (Category.assoc _ _ _).trans (by simpa using S.mul_ψ)⟩
  have h₄ : SplitsThrough (G.map p) (mapMul G (monadMul p)) y := by
    refine SplitsThrough.of_iso (m := adjunctionMul adj) e.symm ?_
      ⟨l, f, adj, ⟨t, ht⟩, Iso.refl _, by simp⟩
    rw [hmul]
    exact hμ
  exact ⟨b, (h₃.map G).nonempty_equivalence hD h₄⟩

end Pseudofunctor

/-- A strict linear 2-functor as a pseudofunctor. -/
def toPseudofunctor {Φ : B → C} (F : LinearTwoFun B C Φ) : B.Obj ⥤ᵖ C.Obj :=
  (StrictPseudofunctor.mk''
    { obj := Φ
      map := fun {a b} p => (F.map a b).obj p
      map₂ := fun {a b} {_ _} η => (F.map a b).map η
      map₂_id := fun {a b} p => (F.map a b).map_id p
      map₂_comp := fun {a b} {_ _ _} η θ => (F.map a b).map_comp η θ
      map_id := F.map_id
      map_comp := F.map_comp
      map₂_whisker_left := fun {_ _ _} p {_ _} θ => F.map_whiskerLeft p θ
      map₂_whisker_right := fun η q => F.map_whiskerRight η q }).toPseudofunctor

/-- **A weak equivalence out of a finite semisimple 2-category reaches every object up to
equivalence.**  If a strict linear 2-functor from a finite semisimple 2-category is an equivalence
on all categories of 1-morphisms and its values generate a locally finite semisimple target with
adjoints, then every object of the target is equivalent to a value. -/
theorem exists_equivalence_of_generates {Φ : B → C} (F : LinearTwoFun B C Φ)
    (hF : ∀ x y, (F.map x y).IsEquivalence) (hB : IsFiniteSemisimpleTwoCategory B.Obj k)
    (hC : ∀ x y : C, Linear.IsFiniteSemisimple k (x ⟶ y))
    (hadj : ∀ {x y : C} (f : x ⟶ y), HasAdjoints f) {y : C} (hy : C.IsCondensate Φ y) :
    ∃ x : B, Nonempty (Bicategory.Equivalence (Φ x) y) := by
  obtain ⟨n, a, f, g, s, r, hsr⟩ := hy
  -- all the values lie in the value of a direct sum
  obtain ⟨X, ι, π, u, v, huv⟩ := exists_retract_family hB.hasFiniteDirectSums a
  have h1 : C.IsCondensate (fun _ : PUnit.{1} => Φ X) y := by
    let f' (i) : y ⟶ Φ X := f i ≫ (F.map _ _).obj (ι i)
    let g' (i) : Φ X ⟶ y := (F.map _ _).obj (π i) ≫ g i
    let u' (i) : 𝟙 (Φ (a i)) ⟶ (F.map _ _).obj (ι i) ≫ (F.map _ _).obj (π i) :=
      eqToHom (F.map_id _).symm ≫ (F.map _ _).map (u i) ≫ eqToHom (F.map_comp _ _)
    let v' (i) : (F.map _ _).obj (ι i) ≫ (F.map _ _).obj (π i) ⟶ 𝟙 (Φ (a i)) :=
      eqToHom (F.map_comp _ _).symm ≫ (F.map _ _).map (v i) ≫ eqToHom (F.map_id _)
    refine ⟨n, fun _ => PUnit.unit, f', g', fun i => s i ⊗≫ f i ◁ u' i ▷ g i ⊗≫ 𝟙 _,
      fun i => 𝟙 _ ⊗≫ f i ◁ v' i ▷ g i ⊗≫ r i, ?_⟩
    rw [← hsr]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : u' i ≫ v' i = 𝟙 _ := by
      simp [u', v', ← CategoryTheory.Functor.map_comp_assoc, huv i]
    calc _ = s i ⊗≫ f i ◁ (u' i ≫ v' i) ▷ g i ⊗≫ r i := by bicategory
      _ = _ := by rw [h]; bicategory
  have := (hC y (Φ X)).1
  have := (hC (Φ X) y).1
  obtain ⟨f, g, s, r, hsr⟩ := isCondensate_const_iff.1 h1
  -- the condensation is split by an adjunction with a split counit
  obtain ⟨-, l, ⟨adj⟩⟩ := hadj f
  let t : 𝟙 y ⟶ f ≫ l := s ≫ f ◁ (𝟙 _ ⊗≫ adj.unit ▷ g ⊗≫ l ◁ r ⊗≫ 𝟙 l)
  have ht : t ≫ adj.counit = 𝟙 (𝟙 y) := by
    rw [Category.assoc, whiskerLeft_mate_comp_counit, hsr]
  -- its monad comes from the source, where it splits
  have : ((toPseudofunctor F).mapFunctor X X).IsEquivalence := hF X X
  exact exists_equivalence_of_adjunction (toPseudofunctor F) hB.separableMonadsSplit hC adj t ht

variable {ι : Type} {D E : LinearGrayCat.{w, u} k ι}

/-- **Weak equivalences are equivalences up to equivalence of objects.**  Between linear Gray
categories whose 2-categories of morphisms are finite semisimple, a strict functor is a weak
equivalence exactly when it is an equivalence on all categories of 2-morphisms and every object
of the target is equivalent to a value. -/
theorem isWeakEquivalence_iff_exists_equivalence
    (hD : ∀ i j, IsFiniteSemisimpleTwoCategory (D.hom i j).Obj k)
    (hE : ∀ i j, IsFiniteSemisimpleTwoCategory (E.hom i j).Obj k)
    (Φ : LinearGrayCat.Functor D E) :
    Φ.IsWeakEquivalence ↔
      (∀ (i j : ι) (x y : D.hom i j), ((Φ.fn i j).map x y).IsEquivalence) ∧
        ∀ (i j : ι) (y : E.hom i j), ∃ x, Nonempty (Bicategory.Equivalence (Φ.obj i j x) y) := by
  refine ⟨fun h => ⟨h.isEquivalence, fun i j y => exists_equivalence_of_generates (Φ.fn i j)
    (h.isEquivalence i j) (hD i j) (hE i j).isFiniteSemisimple
    (fun f => (hE i j).hasAdjoints f) (h.generates i j y)⟩, fun h => ⟨h.1, fun i j y => ?_⟩⟩
  obtain ⟨x, ⟨e⟩⟩ := h.2 i j y
  exact ⟨1, fun _ => x, fun _ => e.inv, fun _ => e.hom, fun _ => e.counit.inv,
    fun _ => e.counit.hom, (Fin.sum_univ_one _).trans e.counit.inv_hom_id⟩

end ShortProofs.WeakEquivalence
