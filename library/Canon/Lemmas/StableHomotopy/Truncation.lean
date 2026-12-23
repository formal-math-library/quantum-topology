import Canon.Lemmas.StableHomotopy.Basic
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Truncations of spectra and iterated suspensions of loops

The truncation `τ_m A` of a spectrum `A` keeps the spaces `A_n` for `n ≥ m` and replaces the
earlier ones by the base point.  Its inclusion into `A` is a weak equivalence, since the homotopy
groups of a spectrum only depend on the spaces from any given level on.  A loop `I^m → X_m` has
iterated suspensions `I^n → X_n` for all `n ≥ m`; together they are the data of a map into `X`
out of the truncation `τ_m` of a sphere spectrum.

## Main results

* `SequentialSpectrum.truncation`: the truncation `τ_m A`.
* `SequentialSpectrum.weakEquivalences_truncationι`: the inclusion `τ_m A → A` is a weak
  equivalence.
* `SequentialSpectrum.truncationIso`: the isomorphism `τ_m A ≅ A` of the homotopy category.
* `SequentialSpectrum.iterSuspendLoop`: the iterated suspensions of a loop.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

namespace SequentialSpectrum

variable {X Y : SequentialSpectrum.{u}}

/-- A map of spectra whose `k`-th map is a homeomorphism of pointed spaces, given by a continuous
two-sided inverse, induces bijections on the homotopy groups of the `k`-th spaces. -/
theorem Hom.mapHomotopyGroup_bijective_of_inverse (f : X ⟶ Y) (k m : ℕ) [Nonempty (Fin m)]
    (g : C(Y.space k, X.space k)) (hg : g (Y.base k) = X.base k)
    (hgf : ∀ x, g (Hom.app f k x) = x) (hfg : ∀ y, Hom.app f k (g y) = y) :
    Function.Bijective (f.mapHomotopyGroup k m) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        intro h
        have h' : GenLoop.Homotopic (f.mapLoop k p) (f.mapLoop k q) := Quotient.exact h
        have h'' := ContinuousMap.HomotopicRel.comp_continuousMap h' g
        have e : ∀ p : GenLoop (Fin m) (X.space k) (X.base k), g.comp (f.mapLoop k p).1 = p.1 :=
          fun p => ContinuousMap.ext fun v => hgf _
        rw [e p, e q] at h''
        exact Quotient.sound h''
  · intro y
    induction y using Quotient.inductionOn with
    | _ q =>
      exact ⟨Quotient.mk _ ⟨g.comp q.1, fun v hv => (congrArg g (q.2 v hv)).trans hg⟩,
        congrArg (Quotient.mk _) (GenLoop.ext _ _ fun v => hfg _)⟩

section Truncation

variable (A : SequentialSpectrum.{u})

/-- The truncation `τ_m A` of a spectrum `A` below the level `m`: its `n`-th space is `A_n` for
`n ≥ m` and the base point of `A_n` for `n < m`, with the structure maps of `A`. -/
abbrev truncation (m : ℕ) : SequentialSpectrum.{u} where
  space n := {x : A.space n // m ≤ n ∨ x = A.base n}
  base n := ⟨A.base n, Or.inr rfl⟩
  structMap n := ⟨fun p => ⟨A.structMap n (p.1, p.2.1), p.2.2.elim
      (fun h => Or.inl (Nat.le_succ_of_le h))
      (fun h => Or.inr ((congrArg (fun x => A.structMap n (p.1, x)) h).trans
        (A.structMap_base n p.1)))⟩,
    Continuous.subtype_mk ((A.structMap n).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _⟩
  structMap_zero n x := Subtype.ext (A.structMap_zero n x.1)
  structMap_one n x := Subtype.ext (A.structMap_one n x.1)
  structMap_base n t := Subtype.ext (A.structMap_base n t)

/-- The inclusion `τ_m A → A` of the truncation of a spectrum. -/
def truncationι (m : ℕ) : A.truncation m ⟶ A where
  app _ := ⟨Subtype.val, continuous_subtype_val⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

@[simp]
theorem truncationι_app_apply (m n : ℕ) (x : (A.truncation m).space n) :
    Hom.app (A.truncationι m) n x = x.1 := rfl

/-- The inclusion `τ_{m+1} A → τ_m A` of successive truncations of a spectrum. -/
def truncationMap (m : ℕ) : A.truncation (m + 1) ⟶ A.truncation m where
  app _ := ⟨fun x => ⟨x.1, x.2.imp (fun h => Nat.le_of_succ_le h) id⟩,
    Continuous.subtype_mk continuous_subtype_val _⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

@[simp]
theorem truncationMap_app_apply (m n : ℕ) (x : (A.truncation (m + 1)).space n) :
    (Hom.app (A.truncationMap m) n x).1 = x.1 := rfl

/-- The inclusions of the truncations of a spectrum are compatible. -/
@[reassoc (attr := simp)]
theorem truncationMap_truncationι (m : ℕ) :
    A.truncationMap m ≫ A.truncationι m = A.truncationι (m + 1) := rfl

/-- The inclusion `τ_m A → A` of the truncation of a spectrum is a weak equivalence: it is the
identity from the level `m` on. -/
theorem weakEquivalences_truncationι (m : ℕ) : weakEquivalences (A.truncationι m) :=
  weakEquivalences_of_bijective_of_le _ m fun k m' _ hk _ =>
    Hom.mapHomotopyGroup_bijective_of_inverse _ k m'
      ⟨fun x => ⟨x, Or.inl hk⟩, Continuous.subtype_mk continuous_id _⟩ rfl
      (fun _ => Subtype.ext rfl) (fun _ => rfl)

/-- The isomorphism `τ_m A ≅ A` of the homotopy category of spectra given by the inclusion of the
truncation. -/
noncomputable def truncationIso (m : ℕ) :
    toHomotopyCategory.obj (A.truncation m) ≅ toHomotopyCategory.obj A :=
  Localization.isoOfHom toHomotopyCategory weakEquivalences (A.truncationι m)
    (A.weakEquivalences_truncationι m)

@[simp]
theorem truncationIso_hom (m : ℕ) :
    (A.truncationIso m).hom = toHomotopyCategory.map (A.truncationι m) := rfl

/-- In the homotopy category, the inverses of the inclusions of the truncations of a spectrum are
compatible with the inclusions of successive truncations. -/
theorem truncationIso_inv_map_truncationMap (m : ℕ) :
    (A.truncationIso (m + 1)).inv ≫ toHomotopyCategory.map (A.truncationMap m) =
      (A.truncationIso m).inv := by
  rw [Iso.inv_comp_eq, ← cancel_mono (A.truncationIso m).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, truncationIso_hom, truncationIso_hom, ← Functor.map_comp,
    truncationMap_truncationι]

end Truncation

section IterSuspendLoop

variable (X)

/-- The iterated suspensions of a loop `γ : I^m → X_m` in the `m`-th space of a spectrum: the
loops `I^n → X_n`, `n ≥ m`, obtained by suspending `n - m` times; for `n < m` the constant
loop. -/
def iterSuspendLoop (m : ℕ) (γ : GenLoop (Fin m) (X.space m) (X.base m)) (n : ℕ) :
    GenLoop (Fin n) (X.space n) (X.base n) :=
  if h : m ≤ n then
    Nat.leRecOn (C := fun k => GenLoop (Fin k) (X.space k) (X.base k)) h
      (fun {k} => X.suspendLoop k k) γ
  else GenLoop.const

variable {m : ℕ} (γ : GenLoop (Fin m) (X.space m) (X.base m))

theorem iterSuspendLoop_self : X.iterSuspendLoop m γ m = γ := by
  rw [iterSuspendLoop, dif_pos le_rfl]
  exact Nat.leRecOn_self (C := fun k => GenLoop (Fin k) (X.space k) (X.base k)) γ

theorem iterSuspendLoop_succ {n : ℕ} (h : m ≤ n) :
    X.iterSuspendLoop m γ (n + 1) = X.suspendLoop n n (X.iterSuspendLoop m γ n) := by
  rw [iterSuspendLoop, iterSuspendLoop, dif_pos h, dif_pos (Nat.le_succ_of_le h)]
  exact Nat.leRecOn_succ (C := fun k => GenLoop (Fin k) (X.space k) (X.base k)) h γ

theorem iterSuspendLoop_of_lt {n : ℕ} (h : n < m) : X.iterSuspendLoop m γ n = GenLoop.const :=
  dif_neg (not_le.2 h)

/-- The iterated suspensions of the suspension of a loop are those of the loop. -/
theorem iterSuspendLoop_suspendLoop {n : ℕ} (h : m + 1 ≤ n) :
    X.iterSuspendLoop (m + 1) (X.suspendLoop m m γ) n = X.iterSuspendLoop m γ n := by
  rw [iterSuspendLoop, iterSuspendLoop, dif_pos h, dif_pos (Nat.le_of_succ_le h)]
  exact Nat.leRecOn_succ_left (C := fun k => GenLoop (Fin k) (X.space k) (X.base k))
    (next := fun {k} => X.suspendLoop k k) γ (Nat.le_of_succ_le h) h

variable {X}

/-- A map of spectra takes the iterated suspensions of a loop to those of its image. -/
theorem Hom.mapLoop_iterSuspendLoop (f : X ⟶ Y) (n : ℕ) :
    f.mapLoop n (X.iterSuspendLoop m γ n) = Y.iterSuspendLoop m (f.mapLoop m γ) n := by
  by_cases h : m ≤ n
  · induction n, h using Nat.le_induction with
    | base => rw [iterSuspendLoop_self, iterSuspendLoop_self]
    | succ n h ih =>
      rw [X.iterSuspendLoop_succ γ h, Y.iterSuspendLoop_succ _ h, f.mapLoop_suspendLoop, ih]
  · rw [X.iterSuspendLoop_of_lt γ (not_le.1 h), Y.iterSuspendLoop_of_lt _ (not_le.1 h)]
    exact GenLoop.ext _ _ fun _ => f.app_base n

end IterSuspendLoop

end SequentialSpectrum
