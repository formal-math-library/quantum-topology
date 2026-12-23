import Canon.Lemmas.StatementNotions.Supercohomology.Loops.TotalSimplex

/-!
# The space whose loops are supercohomology

The families of supercohomology cocycles, one for each vertex, form a contractible superspace on
which `Σ⁴SH` acts by translations.  The quotient is a superspace whose loops are `Σ⁴SH`.

## Main definitions

* `StatementNotions.totalSpace`: the superspace of the families of cocycles.
* `StatementNotions.classSpace`: the superspace of the families up to translations.
* `StatementNotions.paritySpace`: the superspace of the trivialisations of the twist.

## Main results

* `StatementNotions.isPullback_supercohomologySpace`: the fibre of the quotient map over the zero
  section is `Σ⁴SH`.
-/

open CategoryTheory Simplicial Opposite HigherFusion

namespace StatementNotions

open Supercocycle Supersimplex

namespace TotalSimplex

variable {ι κ : Type}

theorem pullback_smul (φ : κ → ι) (y : Supersimplex ι) (x : TotalSimplex ι)
    (h : x.parity = y.parity) : pullback φ (smul y x h) =
      smul (Supersimplex.pullback φ y) (pullback φ x)
        (congrArg (fun p a b => p (φ a) (φ b)) h) := rfl

theorem translate_smul (p : ι → ZMod 2) (y : Supersimplex ι) (x : TotalSimplex ι)
    (h : x.parity = y.parity) : translate p (smul y x h) =
      smul (Supersimplex.translate p y) (translate p x)
        (congrArg (fun q a b => q a b + (p a + p b)) h) := by
  refine TotalSimplex.ext rfl (funext fun k => Supersimplex.ext rfl rfl rfl ?_)
  funext a b c d e
  simp only [translate, smul, Supersimplex.scale, stack, Supersimplex.translate, twist_add]
  rfl

theorem translate_potential_map {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (z : BZTwo.{0}.X.obj m)
    (x : TotalSimplex (Fin (n.unop.len + 1))) : translate (potential (BZTwo.{0}.X.map θ z)) x =
      translate (fun i => potential z (θ.unop.toOrderHom i)) x :=
  TotalSimplex.ext (congrArg Supersimplex.parity (Supersimplex.translate_potential_map θ z
    (zeroWith x.parity))) (funext fun k => Supersimplex.translate_potential_map θ z (x.cocycle k))

theorem translate_zero (x : TotalSimplex ι) : translate (fun _ => 0) x = x :=
  TotalSimplex.ext (congrArg Supersimplex.parity (Supersimplex.translate_zero (zeroWith x.parity)))
    (funext fun k => Supersimplex.translate_zero (x.cocycle k))

theorem translate_add (p q : ι → ZMod 2) (x : TotalSimplex ι) :
    translate (fun i => p i + q i) x = translate p (translate q x) :=
  TotalSimplex.ext (congrArg Supersimplex.parity
    (Supersimplex.translate_add p q (zeroWith x.parity)))
    (funext fun k => Supersimplex.translate_add p q (x.cocycle k))

/-- The families of cocycles up to translations. -/
abbrev Class (ι : Type) : Type := Quotient (TotalSimplex.setoid ι)

theorem exists_smul_eq {x x' : TotalSimplex ι} (h : (⟦x⟧ : Class ι) = ⟦x'⟧) :
    ∃ y h, smul y x h = x' :=
  Quotient.exact h

theorem mk_smul (y : Supersimplex ι) (x : TotalSimplex ι) (h : x.parity = y.parity) :
    (⟦smul y x h⟧ : Class ι) = ⟦x⟧ :=
  Quotient.sound (Setoid.symm (⟨y, h, rfl⟩ : x ≈ smul y x h))

/-- The pullback of a class along a map of vertices. -/
def Class.pullback (φ : κ → ι) : Class ι → Class κ :=
  Quotient.map (TotalSimplex.pullback φ) fun _ _ ⟨y, h, e⟩ =>
    ⟨_, _, (pullback_smul φ y _ h).symm.trans (congrArg _ e)⟩

/-- Fermion parity translates the trivialisation of the twist of a class. -/
def Class.translate (p : ι → ZMod 2) : Class ι → Class ι :=
  Quotient.map (TotalSimplex.translate p) fun _ _ ⟨y, h, e⟩ =>
    ⟨_, _, (translate_smul p y _ h).symm.trans (congrArg _ e)⟩

end TotalSimplex

open TotalSimplex

/-- The superspace of the families of cocycles. -/
def totalSpace : Superspace.{0} where
  X :=
    { obj n := TotalSimplex (Fin (n.unop.len + 1))
      map θ := ↾(TotalSimplex.pullback θ.unop.toOrderHom) }
  mod :=
    { smul :=
        { app := fun n => ↾fun x => TotalSimplex.translate (potential x.1) x.2
          naturality := fun m n θ => by
            ext ⟨z, x⟩ : 3
            exact TotalSimplex.translate_potential_map θ z
              (TotalSimplex.pullback θ.unop.toOrderHom x) }
      one_smul := by
        ext n x : 4
        exact TotalSimplex.translate_zero x.2
      mul_smul := by
        ext n x : 4
        exact TotalSimplex.translate_add (potential x.1.1) (potential x.1.2) x.2 }

/-- The superspace of the families of cocycles up to translations. -/
def classSpace : Superspace.{0} where
  X :=
    { obj n := Class (Fin (n.unop.len + 1))
      map θ := ↾(Class.pullback θ.unop.toOrderHom)
      map_id n := by
        ext ⟨x⟩
        rfl
      map_comp θ φ := by
        ext ⟨x⟩
        rfl }
  mod :=
    { smul :=
        { app := fun n => ↾fun x => Class.translate (potential x.1) x.2
          naturality := fun m n θ => by
            ext ⟨z, ⟨x⟩⟩ : 3
            exact congrArg (Quotient.mk _) (TotalSimplex.translate_potential_map θ z
              (TotalSimplex.pullback θ.unop.toOrderHom x)) }
      one_smul := by
        ext n ⟨z, ⟨x⟩⟩ : 4
        exact congrArg (Quotient.mk _) (TotalSimplex.translate_zero x)
      mul_smul := by
        ext n ⟨⟨z, w⟩, ⟨x⟩⟩ : 4
        exact congrArg (Quotient.mk _)
          (TotalSimplex.translate_add (potential z) (potential w) x) }

/-- The class of a family of cocycles. -/
def toClassSpace : totalSpace ⟶ classSpace where
  hom :=
    { app := fun _ => ↾(Quotient.mk _)
      naturality := fun _ _ _ => rfl }
  isModHom := ⟨rfl⟩

/-- The superspace of the trivialisations of the twist. -/
def paritySpace : Superspace.{0} where
  X :=
    { obj n := Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → ZMod 2
      map θ := ↾fun p a b => p (θ.unop.toOrderHom a) (θ.unop.toOrderHom b) }
  mod :=
    { smul :=
        { app := fun n => ↾fun x a b => x.2 a b + (potential x.1 a + potential x.1 b)
          naturality := fun m n θ => by
            ext ⟨z, p⟩ : 3
            exact congrArg Supersimplex.parity (Supersimplex.translate_potential_map θ z
              (Supersimplex.pullback θ.unop.toOrderHom (zeroWith p))) }
      one_smul := by
        ext n x : 4
        exact congrArg Supersimplex.parity (Supersimplex.translate_zero (zeroWith x.2))
      mul_smul := by
        ext n x : 4
        exact congrArg Supersimplex.parity
          (Supersimplex.translate_add (potential x.1.1) (potential x.1.2) (zeroWith x.2)) }

/-- The trivialisation of the twist of a cocycle. -/
def toParitySpace : supercohomologySpace ⟶ paritySpace where
  hom :=
    { app := fun _ => ↾(Supersimplex.parity)
      naturality := fun _ _ _ => rfl }
  isModHom := ⟨rfl⟩

/-- The constant family of a cocycle. -/
def TotalSimplex.const {ι : Type} (y : Supersimplex ι) : TotalSimplex ι :=
  ⟨y.parity, fun _ => y, fun _ => rfl⟩

/-- A cocycle as a constant family. -/
def toTotalSpace : supercohomologySpace ⟶ totalSpace where
  hom :=
    { app := fun _ => ↾TotalSimplex.const
      naturality := fun _ _ _ => rfl }
  isModHom := ⟨rfl⟩

/-- The class of the zero cocycle with a given trivialisation of its twist. -/
def zeroSection : paritySpace ⟶ classSpace where
  hom :=
    { app := fun _ => ↾fun p => Quotient.mk _ (TotalSimplex.const (zeroWith p))
      naturality := fun _ _ _ => rfl }
  isModHom := ⟨by
    ext n x : 4
    exact congrArg (Quotient.mk _) (TotalSimplex.ext rfl (funext fun _ =>
      Supersimplex.ext rfl rfl rfl rfl))⟩

/-- A constant family is the translate of the zero family. -/
theorem TotalSimplex.smul_const_zeroWith {ι : Type} (y : Supersimplex ι) :
    smul y (const (zeroWith y.parity)) rfl = const y := by
  refine TotalSimplex.ext rfl (funext fun k => Supersimplex.ext rfl ?_ ?_ ?_)
  · funext a b c
    exact add_zero _
  · funext a b c d
    simp [smul, Supersimplex.scale, stack, const, zeroWith, zero, cupOne]
  · funext a b c d e
    have h0 : stackRoot (twist y.parity) y.majorana (zeroWith y.parity).majorana y.fermion
        (zeroWith y.parity).fermion a b c d e = 0 := by
      simp [zeroWith, zero, stackRoot, stackExponent, stackSign, cross, cupOne, fermionCoboundary,
        lift]
    have h1 : translationRoot y (const (zeroWith y.parity)) k = 0 := by
      funext a b c d
      simp [translationRoot, const, zeroWith, zero, associatorRoot, lift]
    change y.phase a b c d e * 1 * root (stackRoot (twist y.parity) y.majorana
      (zeroWith y.parity).majorana y.fermion (zeroWith y.parity).fermion a b c d e) *
        rootBoundary (translationRoot y _ k) a b c d e = y.phase a b c d e
    rw [h0, h1]
    simp [rootBoundary, root_zero]

/-- **The fibre over the zero section.**  The families whose class is zero are the constant ones. -/
theorem isPullback_supercohomologySpace :
    IsPullback toTotalSpace.hom toParitySpace.hom toClassSpace.hom zeroSection.hom := by
  refine IsPullback.of_forall_isPullback_app fun n => (Limits.Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun y y' h => congrFun (congrArg TotalSimplex.cocycle h.1) 0, fun x p h => ?_⟩
  · ext y
    exact (congrArg (Quotient.mk _) (smul_const_zeroWith y)).symm.trans (mk_smul y _ rfl)
  · obtain ⟨y, hp, e⟩ := exists_smul_eq h.symm
    obtain rfl : p = y.parity := hp
    exact ⟨y, (smul_const_zeroWith y).symm.trans e, rfl⟩

end StatementNotions
