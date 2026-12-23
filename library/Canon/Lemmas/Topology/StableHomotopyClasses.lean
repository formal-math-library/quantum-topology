/-
The stable homotopy classes of maps of pointed spaces by pointed maps.
-/
import Canon.Topology.StableHomotopyClasses
import Canon.Lemmas.Topology.FormalSuspensionCategory

/-!
# The stable homotopy classes of maps by pointed maps

A stable homotopy class of maps from `X` to `Y` is the class
`Topology.StableHomotopyClasses.of n f` of a pointed map `f : Σ^n X ⟶ Σ^n Y`.  This file
describes the set `{X, Y}` by these pointed maps, and identifies it with the set of the stable
maps `(X, 0) ⟶ (Y, 0)` of formal suspensions.

## Main results

* `Topology.StableHomotopyClasses.of_suspension_map`: a pointed map and its suspension have the
  same stable homotopy class.
* `Topology.StableHomotopyClasses.exists_of_eq_of_le`: every stable homotopy class is the class
  of a pointed map at all late stages.
* `Topology.StableHomotopyClasses.stableMapEquiv`: the stable homotopy classes of maps from `X`
  to `Y` are the stable maps `(X, 0) ⟶ (Y, 0)`.
* `Topology.StableHomotopyClasses.of_eq_of_iff`: two pointed maps at one stage have the same
  stable homotopy class exactly when they are homotopic through pointed maps after finitely
  many suspensions.
* `Topology.StableHomotopyClasses.suspensionEquiv`: the stable homotopy classes of maps from
  `X` to `Y` are those from `Σ X` to `Σ Y`.
-/

universe u

open CategoryTheory

namespace Topology

namespace StableHomotopyClasses

open PointedTopCat (iteratedSuspension suspension homotopic)

open FormalSuspension

variable {X Y : PointedTopCat.{u}}

/-- The class in `[Σ^n X, Σ^n Y]` of a pointed map `Σ^n X ⟶ Σ^n Y`. -/
def stageClass (n : ℕ) (f : (iteratedSuspension n).obj X ⟶ (iteratedSuspension n).obj Y) :
    (stableHomotopySystem X Y).obj n :=
  Quot.mk _ f

/-- Every element of `[Σ^n X, Σ^n Y]` is the class of a pointed map. -/
theorem exists_stageClass_eq {n : ℕ} (x : (stableHomotopySystem X Y).obj n) :
    ∃ f : (iteratedSuspension n).obj X ⟶ (iteratedSuspension n).obj Y, stageClass n f = x :=
  Quot.exists_rep x

/-- The stable homotopy class of a pointed map is the image of its class in
`[Σ^n X, Σ^n Y]`. -/
theorem of_eq_ιColimitType (n : ℕ)
    (f : (iteratedSuspension n).obj X ⟶ (iteratedSuspension n).obj Y) :
    of n f = (stableHomotopySystem X Y).ιColimitType n (stageClass n f) :=
  rfl

/-- The map of the directed system from `[Σ^n X, Σ^n Y]` to the next set sends the class of a
pointed map to the class of its reduced suspension. -/
theorem stableHomotopySystem_map_succ (n : ℕ)
    (f : (iteratedSuspension n).obj X ⟶ (iteratedSuspension n).obj Y) :
    (stableHomotopySystem X Y).map (homOfLE (Nat.le_add_right n 1)) (stageClass n f) =
      stageClass (n + 1) (suspension.map f) := by
  unfold stableHomotopySystem
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

/-- A pointed map and its reduced suspension have the same stable homotopy class. -/
theorem of_suspension_map (n : ℕ)
    (f : (iteratedSuspension n).obj X ⟶ (iteratedSuspension n).obj Y) :
    of (n + 1) (suspension.map f) = of n f :=
  (congrArg ((stableHomotopySystem X Y).ιColimitType (n + 1))
    (stableHomotopySystem_map_succ n f).symm).trans
      ((stableHomotopySystem X Y).ιColimitType_map _ _)

/-- Pointed maps which are homotopic through pointed maps have the same stable homotopy
class. -/
theorem of_eq_of_homotopic (n : ℕ)
    {f g : (iteratedSuspension n).obj X ⟶ (iteratedSuspension n).obj Y} (h : homotopic f g) :
    of n f = of n g :=
  congrArg ((stableHomotopySystem X Y).ιColimitType n) (Quot.sound h)

/-- Every stable homotopy class is the class of a pointed map. -/
theorem exists_of_eq (φ : StableHomotopyClasses X Y) :
    ∃ (n : ℕ) (f : (iteratedSuspension n).obj X ⟶ (iteratedSuspension n).obj Y), of n f = φ := by
  obtain ⟨n, x, rfl⟩ := (stableHomotopySystem X Y).ιColimitType_jointly_surjective φ
  obtain ⟨f, rfl⟩ := exists_stageClass_eq x
  exact ⟨n, f, rfl⟩

/-- Every stable homotopy class is the class of a pointed map at all late stages. -/
theorem exists_of_eq_of_le (φ : StableHomotopyClasses X Y) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ f : (iteratedSuspension n).obj X ⟶ (iteratedSuspension n).obj Y, of n f = φ := by
  obtain ⟨N, x, rfl⟩ := (stableHomotopySystem X Y).ιColimitType_jointly_surjective φ
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨f, hf⟩ := exists_stageClass_eq ((stableHomotopySystem X Y).map (homOfLE hn) x)
  exact ⟨f, (congrArg ((stableHomotopySystem X Y).ιColimitType n) hf).trans
    ((stableHomotopySystem X Y).ιColimitType_map _ _)⟩

/-! ### The stable maps `(X, 0) ⟶ (Y, 0)` -/

/-- The stable map `(X, 0) ⟶ (Y, 0)` of a class of pointed maps `Σ^n X ⟶ Σ^n Y`. -/
def stageToStableMap (X Y : PointedTopCat.{u}) (n : ℕ) :
    (stableHomotopySystem X Y).obj n → ((⟨X, 0⟩ : FormalSuspension.{u}) ⟶ ⟨Y, 0⟩) :=
  Quot.lift (StableMap.of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) n n rfl)
    fun _ _ h => StableMap.of_eq_of_homotopic (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) n n rfl h

/-- The stable maps of the classes of pointed maps are compatible with the maps of the directed
system. -/
theorem stageToStableMap_map {n m : ℕ} (h : n ≤ m) (x : (stableHomotopySystem X Y).obj n) :
    stageToStableMap X Y m ((stableHomotopySystem X Y).map (homOfLE h) x) =
      stageToStableMap X Y n x := by
  induction m, h using Nat.le_induction with
  | base =>
    have h0 : homOfLE (le_refl n) = 𝟙 n := rfl
    rw [h0, CategoryTheory.Functor.map_id]
    rfl
  | succ m h ih =>
    have h' : (stableHomotopySystem X Y).map (homOfLE (h.trans (Nat.le_add_right m 1))) x =
        (stableHomotopySystem X Y).map (homOfLE (Nat.le_add_right m 1))
          ((stableHomotopySystem X Y).map (homOfLE h) x) :=
      ConcreteCategory.congr_hom ((stableHomotopySystem X Y).map_comp (homOfLE h)
        (homOfLE (Nat.le_add_right m 1))) x
    obtain ⟨g, hg⟩ := exists_stageClass_eq ((stableHomotopySystem X Y).map (homOfLE h) x)
    rw [← ih, h', ← hg]
    exact (congrArg (stageToStableMap X Y (m + 1)) (stableHomotopySystem_map_succ m g)).trans
      (StableMap.of_suspension_map (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) m m rfl g rfl)

/-- The stable map `(X, 0) ⟶ (Y, 0)` of a stable homotopy class of maps from `X` to `Y`. -/
def toStableMap : StableHomotopyClasses X Y → ((⟨X, 0⟩ : FormalSuspension.{u}) ⟶ ⟨Y, 0⟩) :=
  (stableHomotopySystem X Y).descColimitType
    { pt := (⟨X, 0⟩ : FormalSuspension.{u}) ⟶ ⟨Y, 0⟩
      ι := stageToStableMap X Y
      ι_naturality := fun f => funext fun x => stageToStableMap_map (leOfHom f) x }

/-- The stable map of the stable homotopy class of a pointed map is the stable map of the
pointed map. -/
theorem toStableMap_of (n : ℕ)
    (f : (iteratedSuspension n).obj X ⟶ (iteratedSuspension n).obj Y) :
    toStableMap (of n f) = StableMap.of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) n n rfl f :=
  rfl

/-- The two stages of a pointed map that represents a stable map `(X, 0) ⟶ (Y, 0)` are
equal. -/
theorem _root_.Topology.FormalSuspension.StableMap.Rep.stage_eq_of_degree_zero
    (a : StableMap.Rep (⟨X, 0⟩ : FormalSuspension.{u}) ⟨Y, 0⟩) : a.1.1.2 = a.1.1.1 := by
  have h : (0 : ℤ) - a.1.1.1 = 0 - a.1.1.2 := a.1.2
  omega

/-- The stable homotopy class of a pointed map that represents a stable map
`(X, 0) ⟶ (Y, 0)`. -/
def ofRep (a : StableMap.Rep (⟨X, 0⟩ : FormalSuspension.{u}) ⟨Y, 0⟩) :
    StableHomotopyClasses X Y :=
  of a.1.1.1 (a.2 ≫ eqToHom (congrArg (fun n => (iteratedSuspension n).obj Y)
    a.stage_eq_of_degree_zero))

/-- Pointed maps that represent one stable map `(X, 0) ⟶ (Y, 0)` by a single step have the same
stable homotopy class. -/
theorem ofRep_eq_of_rel {a b : StableMap.Rep (⟨X, 0⟩ : FormalSuspension.{u}) ⟨Y, 0⟩}
    (h : StableMap.Rel _ _ a b) : ofRep a = ofRep b := by
  obtain ⟨g, hg, rfl⟩ | rfl := h
  · exact of_eq_of_homotopic _ (HomRel.comp_right _ hg)
  · refine (of_suspension_map _ _).symm.trans (congrArg (of _) ?_)
    rw [CategoryTheory.Functor.map_comp, eqToHom_map]
    rfl

/-- The stable homotopy class of maps from `X` to `Y` of a stable map `(X, 0) ⟶ (Y, 0)`. -/
def ofStableMap : ((⟨X, 0⟩ : FormalSuspension.{u}) ⟶ ⟨Y, 0⟩) → StableHomotopyClasses X Y :=
  Quot.lift ofRep fun _ _ h => ofRep_eq_of_rel h

/-- The stable homotopy classes of maps from `X` to `Y` are the stable maps `(X, 0) ⟶ (Y, 0)`
of formal suspensions: the class of a pointed map `Σ^n X ⟶ Σ^n Y` is the stable map of this
pointed map. -/
def stableMapEquiv (X Y : PointedTopCat.{u}) :
    StableHomotopyClasses X Y ≃ ((⟨X, 0⟩ : FormalSuspension.{u}) ⟶ ⟨Y, 0⟩) where
  toFun := toStableMap
  invFun := ofStableMap
  left_inv φ := by
    obtain ⟨n, f, rfl⟩ := exists_of_eq φ
    exact congrArg (of n) (Category.comp_id f)
  right_inv ψ := by
    induction ψ using Quot.ind with | mk a => ?_
    obtain ⟨⟨⟨p, q⟩, h⟩, f⟩ := a
    obtain rfl : q = p := by
      have h' : (0 : ℤ) - p = 0 - q := h
      omega
    exact congrArg (StableMap.of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) q q rfl) (Category.comp_id f)

/-- The stable map of the stable homotopy class of a pointed map. -/
theorem stableMapEquiv_of (n : ℕ)
    (f : (iteratedSuspension n).obj X ⟶ (iteratedSuspension n).obj Y) :
    stableMapEquiv X Y (of n f) = StableMap.of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) n n rfl f :=
  rfl

/-- Two pointed maps `Σ^n X ⟶ Σ^n Y` have the same stable homotopy class exactly when some
iterated suspensions of them are homotopic through pointed maps. -/
theorem of_eq_of_iff (n : ℕ)
    (f f' : (iteratedSuspension n).obj X ⟶ (iteratedSuspension n).obj Y) :
    of n f = of n f' ↔
      ∃ j : ℕ, homotopic ((iteratedSuspension j).map f) ((iteratedSuspension j).map f') :=
  ((stableMapEquiv X Y).apply_eq_iff_eq (x := of n f) (y := of n f')).symm.trans
    (StableMap.of_eq_of_iff (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) n n rfl f f')

/-! ### Suspension -/

/-- The stable maps `(X, 0) ⟶ (Y, 0)` are the stable maps `(Σ X, 0) ⟶ (Σ Y, 0)`: the formal
suspension functor is fully faithful, and `(Σ X, 0)` is isomorphic to `(X, 1)`. -/
noncomputable def stableMapSuspensionEquiv (X Y : PointedTopCat.{u}) :
    ((⟨X, 0⟩ : FormalSuspension.{u}) ⟶ ⟨Y, 0⟩) ≃
      ((⟨suspension.obj X, 0⟩ : FormalSuspension.{u}) ⟶ ⟨suspension.obj Y, 0⟩) :=
  (Equiv.ofBijective ((suspendFunctor 1).map (X := ⟨X, 0⟩) (Y := ⟨Y, 0⟩))
    ⟨(suspendFunctor 1).map_injective, (suspendFunctor 1).map_surjective⟩).trans
    ((suspensionIso X 0).homCongr (suspensionIso Y 0)).symm

/-- The bijection of the stable maps `(X, 0) ⟶ (Y, 0)` with the stable maps
`(Σ X, 0) ⟶ (Σ Y, 0)` sends the stable map of a pointed map to the stable map of its reduced
suspension. -/
theorem stableMapSuspensionEquiv_of (f : X ⟶ Y) :
    stableMapSuspensionEquiv X Y (StableMap.of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) 0 0 rfl f) =
      StableMap.of (E := ⟨suspension.obj X, 0⟩) (F := ⟨suspension.obj Y, 0⟩) 0 0 rfl
        (suspension.map f) := by
  have h := suspensionIso_hom_naturality f 0
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (suspensionIso Y 0).inv) h.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
      (Category.comp_id _))))

/-- **Suspension.**  The stable homotopy classes of maps from `X` to `Y` are the stable
homotopy classes of maps from the reduced suspension `Σ X` to `Σ Y`. -/
noncomputable def suspensionEquiv (X Y : PointedTopCat.{u}) :
    StableHomotopyClasses X Y ≃
      StableHomotopyClasses (suspension.obj X) (suspension.obj Y) :=
  ((stableMapEquiv X Y).trans (stableMapSuspensionEquiv X Y)).trans
    (stableMapEquiv (suspension.obj X) (suspension.obj Y)).symm

/-- The bijection of `{X, Y}` with `{Σ X, Σ Y}` sends the stable homotopy class of a pointed
map `X ⟶ Y` to the class of its reduced suspension. -/
theorem suspensionEquiv_of (f : X ⟶ Y) :
    suspensionEquiv X Y (of 0 f) = of 0 (suspension.map f) :=
  show (stableMapEquiv (suspension.obj X) (suspension.obj Y)).symm
      (stableMapSuspensionEquiv X Y (stableMapEquiv X Y (of 0 f))) = _ from
    (Equiv.symm_apply_eq _).2 (stableMapSuspensionEquiv_of f)

end StableHomotopyClasses

end Topology
