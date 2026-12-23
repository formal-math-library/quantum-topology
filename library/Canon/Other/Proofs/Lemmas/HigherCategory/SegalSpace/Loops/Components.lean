import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClosedComponents
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Segal

/-!
# Loops in a union of components

A map of injectively fibrant spaces which is at every index a weak equivalence onto the components
it meets induces a weak equivalence of loops, provided every loop lies in such a component.

## Main results

* `Canon.isWeakEquivalence_componentsLift_range`
* `Canon.MultiSimplicialSpace.isLevelwiseWeakEquivalence_loopsMapTo_of_components`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

/-- A point is in a component which a map meets. -/
theorem mapπ₀_mem_range {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    SSet.π₀.mk (f.app (op ⦋0⦌) x) ∈ Set.range (SSet.mapπ₀ f) :=
  ⟨SSet.π₀.mk x, SSet.mapπ₀_mk f x⟩

/-- A map which corresponds under weak equivalences to a weak equivalence onto some components is
a weak equivalence onto the components it meets. -/
theorem isWeakEquivalence_componentsLift_range {A A' X X' : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex X'] {S : Set (SSet.π₀ X)} {f : A ⟶ (componentsSubcomplex X S : SSet)}
    (hf : IsWeakEquivalence f) {α : A ⟶ A'} (hα : IsWeakEquivalence α) {β : X ⟶ X'}
    (hβ : IsWeakEquivalence β) {g : A' ⟶ X'}
    (w : α ≫ g = f ≫ (componentsSubcomplex X S).ι ≫ β) :
    IsWeakEquivalence (componentsLift (Set.range (SSet.mapπ₀ g)) g (mapπ₀_mem_range g)) := by
  have e : ∀ a, SSet.mapπ₀ g (SSet.mapπ₀ α a) =
      SSet.mapπ₀ β (SSet.mapπ₀ (componentsSubcomplex X S).ι (SSet.mapπ₀ f a)) := fun a ↦ by
    obtain ⟨a, rfl⟩ := a.mk_surjective
    exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) a)
  have hS : ∀ c, c ∈ S ↔ SSet.mapπ₀ β c ∈ Set.range (SSet.mapπ₀ g) := fun c ↦ by
    constructor
    · intro hc
      induction c with | mk x =>
      have hx : x ∈ (componentsSubcomplex X S).obj (op ⦋0⦌) := fun i ↦ by
        rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ _ i) (𝟙 ⦋0⦌), op_id, X.map_id]
        exact hc
      obtain ⟨a, ha⟩ := hf.bijective_mapπ₀.2 (SSet.π₀.mk ⟨x, hx⟩)
      exact ⟨SSet.mapπ₀ α a, (e a).trans (congrArg (fun d ↦ SSet.mapπ₀ β
        (SSet.mapπ₀ (componentsSubcomplex X S).ι d)) ha)⟩
    · rintro ⟨a', ha'⟩
      obtain ⟨a, rfl⟩ := hα.bijective_mapπ₀.2 a'
      rw [e] at ha'
      rw [← hβ.bijective_mapπ₀.1 ha']
      generalize SSet.mapπ₀ f a = d
      induction d with | mk y => exact π₀_mk_mem_of_componentsSubcomplex S y
  let a := componentsLift (Set.range (SSet.mapπ₀ g)) ((componentsSubcomplex X S).ι ≫ β) fun x ↦
    (hS _).1 (π₀_mk_mem_of_componentsSubcomplex S x)
  refine (IsWeakEquivalence.comp_iff_right hα).1 ?_
  have : α ≫ componentsLift _ g (mapπ₀_mem_range g) = f ≫ a :=
    (cancel_mono (componentsSubcomplex X' _).ι).1 ((Category.assoc _ _ _).trans
      (Eq.trans (congrArg (α ≫ ·) (componentsLift_ι _ g _)) (w.trans
        (Eq.trans (congrArg (f ≫ ·) (componentsLift_ι _ _ _).symm) (Category.assoc _ _ _).symm))))
  rw [this]
  exact hf.comp (isWeakEquivalence_componentsLift hβ hS (componentsLift_ι _ _ _))

namespace MultiSimplicialSpace

/-- Loops in chosen components are all loops when every loop lies in one of them. -/
theorem isIso_loopsMapTo_ι {k n : ℕ} {X : MultiSimplicialSpace.{u} (k + n)}
    (Q : ClosedComponents X) {c : Q.space.Object} {c' : X.Object} (h : Object.map Q.ι c = c')
    (hloop : ∀ (j : MultiSimplex n) (σ : (loopsSubcomplex X c' j : SSet) _⦋0⦌),
      SSet.π₀.mk σ.1 ∈ Q.carrier ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j)) :
    IsIso (loopsMapTo Q.ι h) := by
  suffices ∀ j l, IsIso (((loopsMapTo Q.ι h).app j).app l) from
    have : ∀ j, IsIso ((loopsMapTo Q.ι h).app j) := fun j ↦ NatIso.isIso_of_isIso_app _
    NatIso.isIso_of_isIso_app _
  intro j l
  subst h
  rw [isIso_iff_bijective]
  refine ⟨fun σ τ e ↦ Subtype.ext (Subtype.ext (congrArg Subtype.val e :)), fun τ ↦ ?_⟩
  let b := (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j.unop
  have hτ : τ.1 ∈ (componentsSubcomplex (X.obj (op b)) (Q.carrier b)).obj l := fun i ↦
    hloop j.unop ((loopsSubcomplex X (Object.map Q.ι c) j.unop : SSet).map
      (SimplexCategory.const ⦋0⦌ l.unop i).op τ)
  let σ : (Q.space.obj (op b)).obj l := ⟨τ.1, hτ⟩
  have hσ : σ ∈ (loopsSubcomplex Q.space c j.unop).obj l :=
    mem_loopsSubcomplex_iff_const.2 fun p f hf ↦ Subtype.ext
      ((mem_loopsSubcomplex_iff_const.1 τ.2 p f hf).trans
        (congrArg ((X.obj (op p)).map _) (map_degenerate Q.ι c p).symm))
  exact ⟨⟨σ, hσ⟩, rfl⟩

/-- A map of injectively fibrant spaces which is a weak equivalence onto the components it meets
induces one on loops when every loop lies in such a component. -/
theorem isLevelwiseWeakEquivalence_loopsMapTo_of_components {k : ℕ}
    {X Y : MultiSimplicialSpace.{u} (k + 1)} (F : X ⟶ Y) (hX : IsInjectivelyFibrant X)
    (hY : IsInjectivelyFibrant Y)
    (hF : ∀ v, IsWeakEquivalence
      (componentsLift (Set.range (SSet.mapπ₀ (F.app v))) (F.app v) (mapπ₀_mem_range _)))
    {c : X.Object} {c' : Y.Object} (h : Object.map F c = c')
    (hloop : ∀ (j : MultiSimplex 1) (σ : (loopsSubcomplex (k := k) (n := 1) Y c' j : SSet) _⦋0⦌),
      SSet.π₀.mk σ.1 ∈ Set.range (SSet.mapπ₀
        (F.app (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))))) :
    IsLevelwiseWeakEquivalence (loopsMapTo (k := k) (n := 1) F h) := by
  let Q : ClosedComponents Y :=
    { carrier := fun v ↦ Set.range (SSet.mapπ₀ (F.app (op v)))
      map_mem := by
        rintro v' v θ _ ⟨a, rfl⟩
        refine ⟨SSet.mapπ₀ (X.map θ.op) a, ?_⟩
        obtain ⟨a, rfl⟩ := a.mk_surjective
        exact congrArg SSet.π₀.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality θ.op) (op ⦋0⦌)) a) }
  obtain ⟨w, hw⟩ := Q.exists_comp_ι F fun v x ↦ mapπ₀_mem_range (F.app v) x
  have hwe : IsLevelwiseWeakEquivalence w := fun v ↦ by
    have e : w.app v = componentsLift _ (F.app v) (mapπ₀_mem_range _) :=
      (cancel_mono (componentsSubcomplex (Y.obj v) (Q.carrier v.unop)).ι).1
        ((congrArg (fun φ ↦ NatTrans.app φ v) hw).trans (componentsLift_ι _ _ _).symm)
    exact e ▸ hF v
  subst h
  let d := Object.map w c
  have hd : Object.map Q.ι d = Object.map F c := congrArg (fun φ ↦ Object.map φ c) hw
  have e : loopsMapTo (k := k) (n := 1) F (rfl : Object.map F c = _) =
      loopsMapTo w (rfl : Object.map w c = d) ≫ loopsMapTo Q.ι hd :=
    (loopsMapTo_congr hw.symm _ (hd : Object.map (w ≫ Q.ι) c = _)).trans (loopsMapTo_comp _ _ _ _ _)
  have hiso := isIso_loopsMapTo_ι Q hd hloop
  rw [e]
  intro j
  exact (isLevelwiseWeakEquivalence_loopsMapTo hX (Q.isInjectivelyFibrant_space hY) hwe rfl j).comp
    (IsWeakEquivalence.of_isIso ((loopsMapTo Q.ι hd).app j))

end MultiSimplicialSpace

end Canon
