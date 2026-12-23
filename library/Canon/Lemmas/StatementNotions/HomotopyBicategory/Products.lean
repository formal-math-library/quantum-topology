/-
Homotopy 2-categories of maps to finite products.
-/
import Canon.Lemmas.HigherCat.HoCatSegalFunctor
import Canon.Lemmas.StatementNotions.HomotopyBicategory.EquivalentObjects
import Canon.StatementNotions.HomotopyBicategoryMap

/-!
# Homotopy 2-categories of maps to finite products

A weak equivalence from a Segal space to a finite product of Segal spaces gives an equivalence from
its homotopy category or 2-category to the product of theirs. By the Segal condition this applies to
the simplices over given objects and their short edges.

## Main results

* `StatementNotions.isEquivalence_pi'_firstHoCatMap`: homotopy categories.
* `StatementNotions.isEquivalence_pi'_mapFunctor`, `StatementNotions.exists_equivalent_obj`: homotopy
  2-categories.
* `StatementNotions.isWeakEquivalence_pi_lift_simplexMap`: the short edges of simplices.
-/

universe u w

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLurie

namespace StatementNotions

variable {ι : Type} [Finite ι]

/-- A weak equivalence to a finite product of spaces with Kan levels gives an equivalence of the
homotopy category with the product of the homotopy categories. -/
theorem isEquivalence_pi'_firstHoCatMap {n : ℕ} {A : NUpleSimplicialSpace.{u} (n + 1)}
    {B : ι → NUpleSimplicialSpace.{u} (n + 1)} {hA : IsSegalSpace A.zeroSlice}
    {hB : ∀ i, IsSegalSpace (B i).zeroSlice} (γ : ∀ i, A ⟶ B i)
    (kA : ∀ K, SSet.KanComplex (A.obj K)) (kB : ∀ i K, SSet.KanComplex ((B i).obj K))
    (h : ∀ K, IsWeakEquivalence (Pi.lift fun i => (γ i).app K)) :
    (Functor.pi' fun i => FirstHoCat.map (h := hA) (h' := hB i) (γ i)).IsEquivalence := by
  have hbij : ∀ x y : A.Obj, Function.Bijective
      fun (c : SSet.π₀ ((A.homSpace x y).obj (op (zeroIndex n)))) i =>
        SSet.mapπ₀ ((homSpaceMap (γ i) x y).app (op (zeroIndex n))) c := fun x y =>
    bijective_π₀_of_pi_lift _ (isWeakEquivalence_pi_lift_homSpaceMapOfEq_app γ (fun _ => rfl)
      (fun _ => rfl) kA kB h _)
  refine { faithful := ⟨fun {p q} _ _ hg => (hbij p.obj q.obj).1 (funext fun i => congrFun hg i)⟩,
           full := ⟨fun {p q} φ => ?_⟩, essSurj := ⟨fun v => ?_⟩ }
  · obtain ⟨c, hc⟩ := (hbij p.obj q.obj).2 φ
    exact ⟨c, funext fun i => congrFun hc i⟩
  · obtain ⟨c, hc⟩ := (bijective_π₀_of_pi_lift (fun i => (γ i).app (op (zeroIndex (n + 1))))
      (h _)).2 fun i => SSet.π₀.mk (v i).obj
    obtain ⟨W, rfl⟩ := SSet.π₀.mk_surjective c
    refine ⟨⟨W⟩, ⟨Pi.isoMk fun i => Classical.choice ?_⟩⟩
    have := kB i (op (zeroIndex (n + 1)))
    exact FirstHoCat.nonempty_iso_of_π₀_eq ((SSet.mapπ₀_mk _ _).symm.trans (congrFun hc i))

/-- A weak equivalence to a finite product of n-fold Segal spaces gives equivalences of the
categories of 1-morphisms with the products of those of the factors. -/
theorem isEquivalence_pi'_mapFunctor {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    {Y : ι → NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X} {hY : ∀ i, IsNFoldSegal (Y i)}
    (φ : ∀ i, X ⟶ Y i) (h : ∀ K, IsWeakEquivalence (Pi.lift fun i => (φ i).app K))
    (a b : HomotopyBicategory X hX) :
    (Functor.pi' fun i =>
      (homotopyBicategoryMap (hY := hY i) (φ i)).mapFunctor a b).IsEquivalence :=
  isEquivalence_pi'_firstHoCatMap (fun i => homSpaceMap (φ i) a.obj b.obj)
    (fun k => kanComplex_simplexSpace hX ![a.obj, b.obj] k)
    (fun i k => kanComplex_simplexSpace (hY i) ![objMap (φ i) a.obj, objMap (φ i) b.obj] k)
    fun K => isWeakEquivalence_pi_lift_homSpaceMapOfEq_app φ (fun _ => rfl) (fun _ => rfl)
      (fun k => hX.1.kanComplex_obj 0 k.unop) (fun i k => (hY i).1.kanComplex_obj 0 k.unop) h K

/-- A weak equivalence to a finite product of n-fold Segal spaces reaches every family of objects up
to equivalence in the homotopy 2-categories. -/
theorem exists_equivalent_obj {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    {Y : ι → NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X} {hY : ∀ i, IsNFoldSegal (Y i)}
    (φ : ∀ i, X ⟶ Y i) (h : ∀ K, IsWeakEquivalence (Pi.lift fun i => (φ i).app K))
    (b : ∀ i, HomotopyBicategory (Y i) (hY i)) :
    ∃ a : HomotopyBicategory X hX, ∀ i, Bicategory.Equivalent _
      ((homotopyBicategoryMap (hY := hY i) (φ i)).obj a) (b i) := by
  obtain ⟨c, hc⟩ := (bijective_π₀_of_pi_lift (fun i => (φ i).app (op (zeroIndex (n + 2))))
    (h _)).2 fun i => SSet.π₀.mk (b i).obj
  obtain ⟨W, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨⟨W⟩, fun i => HomotopyBicategory.equivalent_of_π₀_mk_eq
    ((SSet.mapπ₀_mk _ _).symm.trans (congrFun hc i))⟩

/-- Maps of labelled simplices to one simplex are equal if their maps of vertices are. -/
theorem sigma_hom_ext {O : Type w} {t : LabelledSimplex O} {N : ℕ} {v v' : Fin (N + 1) → O}
    (f : (⟨N, v⟩ : LabelledSimplex O) ⟶ t) (g : (⟨N, v'⟩ : LabelledSimplex O) ⟶ t)
    (h : f.1 = g.1) : (⟨_, f⟩ : Σ s, s ⟶ t) = ⟨_, g⟩ := by
  obtain rfl : v = v' := funext fun i => (f.2 i).symm.trans
    ((congrArg (fun k : ⦋N⦌ ⟶ ⦋t.len⦌ => t.vert (k.toOrderHom i)) h).trans (g.2 i))
  obtain rfl : f = g := Subtype.ext h
  rfl

/-- The Segal condition for the simplices over given objects: the map to their short edges is a weak
equivalence. -/
theorem isWeakEquivalence_pi_lift_simplexMap {n N : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsNFoldSegal X) (x : Fin (N + 1) → X.Obj) (e : Fin N → (Fin 2 ↪o Fin (N + 1)))
    (he : ∀ i, e i 0 = i.castSucc ∧ e i 1 = i.succ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun i => (simplexMap X (s := ⟨1, x ∘ e i⟩) (t := ⟨N, x⟩)
      ⟨SimplexCategory.mkHom (e i).toOrderHom, fun _ => rfl⟩).app K) := by
  let t : LabelledSimplex X.Obj := ⟨N, x⟩
  have key : (fun i => (⟨⟨1, x ∘ e i⟩, ⟨SimplexCategory.mkHom (e i).toOrderHom, fun _ => rfl⟩⟩ :
      Σ s : LabelledSimplex X.Obj, s ⟶ t)) = fun i => ⟨_, t.spineEdge i⟩ := funext fun i =>
    sigma_hom_ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => match j with
      | 0 => (he i).1
      | 1 => (he i).2)))
  exact (congrArg (fun p : Fin N → Σ s : LabelledSimplex X.Obj, s ⟶ t =>
    IsWeakEquivalence (Pi.lift fun i => (simplexMap X (p i).2).app K)) key).mpr
      (isWeakEquivalence_spine hX N x K)

end StatementNotions
