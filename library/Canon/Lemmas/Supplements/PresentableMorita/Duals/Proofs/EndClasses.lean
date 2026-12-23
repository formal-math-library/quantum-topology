import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Intervals
import Canon.Lemmas.InfinityCat.KanExtension.WideLegs

/-!
# Algebras over a shape extend from a class of ends

A class of objects of `Δⁿ` over a shape is a class of ends if it is closed under arrows and under
active arrows into it, as the words that lie over one end of a shape are.  A homotopy of algebras is
given by its end and its values on a class of ends, if the values at the other cells are to be kept.

## Main definitions and results

* `InfinityCat.IsEndClass`
* `InfinityCat.EndClass.isStablyExtendable`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.KanExtension

noncomputable section

namespace InfinityCat.EndClass

variable {n : ℕ} {I : Fin n → SimplexCategory}

/-- The category of the objects of `Δⁿ` over a shape, read backwards. -/
abbrev OverShape (I : Fin n → SimplexCategory) : Type u := (Over (DeltaN.of.{u} I))ᵒᵖ

variable (I) in
/-- The inert arrows of the objects over a shape, with a time. -/
def inert : MorphismProperty (OverShape.{u} I × Fin 2) :=
  fun _ _ f => DeltaN.IsInert f.1.unop.left

instance : (inert.{u} I).IsMultiplicative where
  id_mem _ := fun _ i => by
    change (i : ℕ) = 0 + i
    omega
  comp_mem _ _ hf hg := DeltaN.IsInert.comp hg hf

end InfinityCat.EndClass

namespace InfinityCat

variable {n : ℕ} {I : Fin n → SimplexCategory}

open EndClass

/-- A class of objects over a shape that is closed under arrows and contains the sources of active
arrows into it. -/
structure IsEndClass (Z : OverShape.{u} I → Prop) : Prop where
  /-- It is closed under arrows. -/
  of_hom {x y : OverShape.{u} I} (f : x ⟶ y) (hx : Z x) : Z y
  /-- It contains the sources of active arrows. -/
  of_isActive {x y : OverShape.{u} I} (f : x ⟶ y) (hf : DeltaN.IsActive f.unop.left) (hy : Z y) :
    Z x

namespace EndClass

/-- The objects of the class at the time `0` and all objects at the time `1`. -/
def given (Z : OverShape.{u} I → Prop) (x : OverShape.{u} I × Fin 2) : Prop :=
  Z x.1 ∨ x.2 = 1

/-- The cells of the class at the time `0` and all cells at the time `1`. -/
def givenCell (Z : OverShape.{u} I → Prop) (x : OverShape.{u} I × Fin 2) : Prop :=
  (∃ f : DeltaN.corolla.{u} n ⟶ DeltaN.of I, x.1 = op (Over.mk f)) ∧ given Z x

variable {Z : OverShape.{u} I → Prop} (hZ : IsEndClass Z)

include hZ in
/-- Every arrow factors into an inert and an active one. -/
theorem hasPieces : HasPieces (inert.{u} I) (given Z) where
  epi {b y f} hf := ⟨fun g h e => by
    refine Prod.ext (Quiver.Hom.unop_inj ?_) (Subsingleton.elim _ _)
    refine Over.OverMorphism.ext (DeltaN.IsInert.eq_of_comp_eq hf ?_)
    exact congrArg (fun k => k.1.unop.left) e⟩
  of_comp {a b c f g} hf hfg := DeltaN.IsInert.of_comp hfg hf
  exists_factor {b y} f hy := by
    obtain ⟨K, p, i, hp, hi, hpi⟩ := DeltaN.exists_isActive_isInert f.1.unop.left
    let z : OverShape.{u} I := op (Over.mk (i ≫ b.1.unop.hom))
    let u : b.1 ⟶ z := (Over.homMk i rfl : Over.mk (i ≫ b.1.unop.hom) ⟶ b.1.unop).op
    let k : z ⟶ y.1 := (Over.homMk p (by
      have h := Over.w f.1.unop
      rw [← hpi] at h
      exact (Category.assoc _ _ _).symm.trans h) : y.1.unop ⟶ Over.mk (i ≫ b.1.unop.hom)).op
    refine ⟨(z, y.2), hy.imp (hZ.of_isActive k hp) id, (u, f.2), (k, 𝟙 _), hi, ?_, ?_⟩
    · exact Prod.ext (Quiver.Hom.unop_inj (Over.OverMorphism.ext hpi)) (Subsingleton.elim _ _)
    · intro z' u' k' hu' e
      have e' : p ≫ i = k'.1.unop.left ≫ u'.1.unop.left :=
        hpi.trans (congrArg (fun k => k.1.unop.left) e).symm
      obtain ⟨l, hl, hl'⟩ := hp.exists_lift hu' e'
      refine ⟨((Over.homMk l (by
        refine Eq.trans ?_ (congrArg (· ≫ b.1.unop.hom) hl')
        exact (congrArg (l ≫ ·) (Over.w u'.1.unop).symm).trans (Category.assoc _ _ _).symm) :
          Over.mk (i ≫ b.1.unop.hom) ⟶ z'.1.unop).op, k'.2), ?_⟩
      exact Prod.ext (Quiver.Hom.unop_inj (Over.OverMorphism.ext hl')) (Subsingleton.elim _ _)

/-- A cell of an object over a shape. -/
abbrev cellOver (x : OverShape.{u} I) (c : DeltaN.Cell x.unop.left.shape) : OverShape.{u} I :=
  op (Over.mk (DeltaN.cellHom.{u} _ c ≫ x.unop.hom))

/-- The arrow to a cell. -/
def cellArrow (x : OverShape.{u} I) (c : DeltaN.Cell x.unop.left.shape) : x ⟶ cellOver x c :=
  (Over.homMk (DeltaN.cellHom.{u} _ c) rfl :
    Over.mk (DeltaN.cellHom.{u} _ c ≫ x.unop.hom) ⟶ x.unop).op

open Classical in
/-- The time of a cell: the time `0` only if the cell is in the class. -/
def cellTime (Z : OverShape.{u} I → Prop) (x : OverShape.{u} I × Fin 2)
    (c : DeltaN.Cell x.1.unop.left.shape) : Fin 2 :=
  if Z (cellOver x.1 c) then x.2 else 1

/-- The time of a cell is not before that of its object. -/
theorem le_cellTime (Z : OverShape.{u} I → Prop) (x : OverShape.{u} I × Fin 2)
    (c : DeltaN.Cell x.1.unop.left.shape) : x.2 ≤ cellTime Z x c := by
  rw [cellTime]
  split_ifs
  exacts [le_rfl, Fin.le_last _]

/-- The legs: the arrows to the cells. -/
def leg (Z : OverShape.{u} I → Prop) (x : WideSubcategory (inert.{u} I))
    (c : DeltaN.Cell x.obj.1.unop.left.shape) :
    x ⟶ ⟨(cellOver x.obj.1 c, cellTime Z x.obj c)⟩ :=
  ⟨(cellArrow x.obj.1 c, homOfLE (le_cellTime Z x.obj c)), DeltaN.isInert_cellHom _ c⟩

/-- The legs of an object. -/
theorem areLegs (x : WideSubcategory (inert.{u} I)) :
    AreLegs (fun e : WideSubcategory (inert.{u} I) => givenCell Z e.obj) (leg Z x) where
  mem c := ⟨⟨_, rfl⟩, by
    by_cases h : Z (cellOver x.obj.1 c)
    · exact Or.inl h
    · exact Or.inr (if_neg h)⟩
  existsUnique {y} hy f := by
    obtain ⟨y, t⟩ := y
    obtain ⟨⟨g, rfl : y = op (Over.mk g)⟩, ht⟩ := hy
    obtain ⟨⟨f, s⟩, hf⟩ := f
    obtain ⟨c, hc⟩ := DeltaN.IsInert.exists_cellHom_eq hf
    have hg : DeltaN.cellHom.{u} _ c ≫ x.obj.1.unop.hom = g :=
      (congrArg (· ≫ x.obj.1.unop.hom) hc).trans (Over.w f.unop)
    subst hg
    have hle : cellTime Z x.obj c ≤ t := by
      rw [cellTime]
      split_ifs with h
      · exact leOfHom s
      · exact (ht.resolve_left h).ge
    refine ⟨⟨c, (𝟙 _, homOfLE hle), (inert.{u} I).id_mem (cellOver x.obj.1 c, t)⟩,
      WideSubcategory.hom_ext _ (Prod.ext (Quiver.Hom.unop_inj (Over.OverMorphism.ext ?_))
        (Subsingleton.elim _ _)), ?_⟩
    · exact (Category.id_comp _).trans hc
    · rintro ⟨c', h'⟩ e
      have e' : h'.hom.1.unop.left ≫ DeltaN.cellHom.{u} _ c' = DeltaN.cellHom.{u} _ c :=
        (congrArg (fun k => k.hom.1.unop.left) e).trans hc.symm
      obtain rfl := DeltaN.eq_of_comp_cellHom e'
      refine Sigma.ext rfl (heq_of_eq (WideSubcategory.hom_ext _ (Prod.ext (Quiver.Hom.unop_inj
        (Over.OverMorphism.ext ?_)) (Subsingleton.elim _ _))))
      exact (DeltaN.isInert_cellHom _ c').eq_of_comp_eq (e'.trans (Category.id_comp _).symm)

variable (I) in
/-- The objects over a shape with a time, over the opposite of `Δⁿ`. -/
abbrev timedProj : nerve (OverShape.{u} I × Fin 2) ⟶ NDelta.{u} n :=
  nerveMap (CategoryTheory.Prod.fst _ _) ≫ NDelta.overProj.{u} I

/-- The functors associated to a family of edges depend on the edges only. -/
theorem exists_associatedFunctors_congr {K : Type} {X S : SSet.{u}} {p : X ⟶ S} {s s' : S _⦋0⦌}
    {r r' : K → S _⦋0⦌} {φ : ∀ i, Edge s (r i)} {φ' : ∀ i, Edge s' (r' i)} (hs : s = s')
    (h : ∀ i, (φ i).edge = (φ' i).edge)
    (hF : ∃ F : ∀ i, (fibre p s : SSet.{u}) ⟶ fibre p (r i),
      (∀ i, IsAssociatedFunctor p (φ i) (F i)) ∧ IsEquivalence (Pi.lift F)) :
    ∃ F : ∀ i, (fibre p s' : SSet.{u}) ⟶ fibre p (r' i),
      (∀ i, IsAssociatedFunctor p (φ' i) (F i)) ∧ IsEquivalence (Pi.lift F) := by
  subst hs
  obtain rfl : r = r' := funext fun i => by
    rw [← (φ i).tgt_eq, ← (φ' i).tgt_eq, h]
  obtain rfl : φ = φ' := funext fun i => Edge.ext (h i)
  exact hF

/-- The cells split the fibres of an infinity-category with `n` compatible tensor products. -/
theorem splitFibre {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} (hp : IsDeltaMonoidal n p)
    (x : WideSubcategory (inert.{u} I)) :
    SplitFibre p (nerveMap (wideSubcategoryInclusion (inert.{u} I)) ≫ timedProj I) (leg Z x) := by
  refine exists_associatedFunctors_congr (s := NDelta.pt x.obj.1.unop.left.shape)
    (φ := fun c => NDelta.cellEdge x.obj.1.unop.left.shape c) ?_ (fun c => ?_)
    (hp.segal x.obj.1.unop.left.shape)
  · exact ComposableArrows.ext₀ rfl
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

include hZ in
/-- **Algebras over a shape extend from a class of ends.** -/
theorem isStablyExtendable_times {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} (hp : IsDeltaMonoidal n p) :
    IsStablyExtendable p (chainsIn.{0, u} (opClass (given Z)))
      {e : (nerve (OverShape.{u} I × Fin 2)) _⦋1⦌ |
        ∃ b i, e = ComposableArrows.mk₁ (leg Z b i).hom} (timedProj.{u} I) :=
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  (hasPieces hZ).isStablyExtendable (Y := givenCell Z) hp.isCoCartesianFibration
    (fun _ h => h.2) areLegs (splitFibre hp)

/-- Stable extendability is invariant under isomorphisms. -/
theorem isStablyExtendable_of_inverse {X S B B' : SSet.{u}} {p : X ⟶ S} {A' : B'.Subcomplex}
    {M' : Set (B' _⦋1⦌)} {v' : B' ⟶ S} (φ : B ⟶ B') (ψ : B' ⟶ B) (hφψ : φ ≫ ψ = 𝟙 B)
    (hψφ : ψ ≫ φ = 𝟙 B') (h : IsStablyExtendable p A' M' v') :
    IsStablyExtendable p (A'.preimage φ) {e | φ.app _ e ∈ M'} (φ ≫ v') := fun T T' =>
  HasMarkedExtensions.of_inverse (φ ▷ T) (ψ ▷ T)
    (by rw [← comp_whiskerRight, hφψ, id_whiskerRight])
    (by rw [← comp_whiskerRight, hψφ, id_whiskerRight]) rfl (fun e => by
      refine or_congr Iff.rfl (iff_of_false ?_ ?_) <;> exact fun h => Set.notMem_empty _ h.1)
        rfl (h T T')

variable (Z) in
/-- The arrows to the cells, with times. -/
def legEdges : Set ((nerve (OverShape.{u} I) ⊗ Δ[1] : SSet.{u}) _⦋1⦌) :=
  {e | ∃ b i, (timesJoin (OverShape.{u} I) 1).app _ e = ComposableArrows.mk₁ (leg Z b i).hom}

include hZ in
/-- The chains given at the two times. -/
theorem unionProd_eq : (chainsIn.{0, u} (opClass Z)).unionProd
      (SSet.stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex) =
    (chainsIn.{0, u} (opClass (given Z))).preimage (timesJoin (OverShape.{u} I) 1) := by
  ext d ⟨b, s⟩
  refine (Subcomplex.mem_unionProd_iff _ _ _).trans ⟨?_, fun h => ?_⟩
  · rintro (h | h) i
    · exact Or.inr (Finset.mem_singleton.1
        ((SSet.stdSimplex.mem_face_iff (d := d.unop.len) {1} s).1 h i))
    · exact Or.inl (h i)
  · let b' : ComposableArrows (OverShape.{u} I) d.unop.len := b
    let s' : (Δ[1] : SSet.{u}) _⦋d.unop.len⦌ := s
    replace h : ∀ i, Z (b'.obj i) ∨ s' i = 1 := h
    by_cases hs : ∀ i, s' i = 1
    · exact Or.inl ((SSet.stdSimplex.mem_face_iff {1} s').2 fun i => Finset.mem_singleton.2 (hs i))
    · obtain ⟨i, hi⟩ := not_forall.1 hs
      have h₀ : Z (b'.obj 0) := (h 0).resolve_right fun e => hi (le_antisymm (Fin.le_last _)
        (e.ge.trans (SSet.stdSimplex.monotone_apply s' (Fin.zero_le i))))
      exact Or.inr fun j => hZ.of_hom (b'.map (homOfLE (Fin.zero_le j))) h₀

include hZ in
/-- **Algebras over a shape extend from a class of ends**, in families on an interval. -/
theorem isStablyExtendable {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} (hp : IsDeltaMonoidal n p) :
    IsStablyExtendable p ((chainsIn.{0, u} (opClass Z)).unionProd
        (SSet.stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex)) (legEdges Z)
      (fst _ _ ≫ NDelta.overProj.{u} I) := by
  have h := isStablyExtendable_of_inverse (timesJoin (OverShape.{u} I) 1)
    (timesSplit (OverShape.{u} I) 1) (timesJoin_timesSplit 1) rfl (isStablyExtendable_times hZ hp)
  rw [unionProd_eq hZ]
  have e : timesJoin (OverShape.{u} I) 1 ≫ timedProj.{u} I = fst _ _ ≫ NDelta.overProj.{u} I := rfl
  rw [e] at h
  exact h

end EndClass

end InfinityCat
