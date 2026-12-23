import Canon.Lemmas.StableHomotopy.SignLoopAdditive
import Canon.Lemmas.StableHomotopy.ActMap
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Classes into uniquely divisible spectra are detected without the involution

For a `ℤ/2`-spectrum `C` the map `c ↦ (c, θ c)` to `C × C`, on which the involution swaps the
factors, is equivariant, and so is the map `(a, b) ↦ [a] * [θ b]` from there to `Ω^σ (C ∧ S^σ)`,
which concatenates the two loops. The composite is twice a weak equivalence, hence one when the
homotopy groups of `C` are uniquely divisible. A class of equivariant maps into such a `C` is
therefore zero as soon as it is zero without the involution.

## Main statements

* `GSpectrum.eq_zero_of_hoForget_map_eq_zero`: such a class is zero.
-/

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace GSpectrum

/-- The product `X × X` with the involution that swaps the factors, indexed by `ℤˣ`. -/
def swapSquare (X : SequentialSpectrum.{0}) : GSpectrum.{0} ℤˣ where
  toSequentialSpectrum := SequentialSpectrum.pi fun _ : ℤˣ => X
  act _ g x := fun j => x (g * j)
  act_one _ x := funext fun j => congrArg x (one_mul j)
  act_mul _ g h x := funext fun j => congrArg x (by rw [mul_comm g h, mul_assoc])
  continuous_act _ := continuous_prod_of_discrete_left.2 fun g =>
    continuous_pi fun j => continuous_apply (g * j)
  act_base _ _ := rfl
  act_structMap _ _ _ _ := rfl

/-- The functor `X ↦ X × X` with the swap. -/
def swapSquareFunctor : SequentialSpectrum.{0} ⥤ GSpectrum.{0} ℤˣ where
  obj := swapSquare
  map f := Hom.mk (SequentialSpectrum.piMap (fun _ : ℤˣ => _) fun _ => f) fun _ _ _ => rfl
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor induced on the homotopy categories by `X ↦ X × X` with the swap. -/
def hoSwapSquare : SequentialSpectrum.HomotopyCategory.{0} ⥤ BorelHomotopyCategory.{0} ℤˣ :=
  Localization.Construction.lift (swapSquareFunctor ⋙ (borelWeakEquivalences.{0} ℤˣ).Q)
    fun _ _ f hf => (borelWeakEquivalences ℤˣ).Q_inverts (swapSquareFunctor.map f)
      (SequentialSpectrum.weakEquivalences_piMap (fun _ : ℤˣ => f) fun _ => hf)

/-- The map `c ↦ (g c)_g` into the square with the swap. -/
def toSwapSquare (C : GSpectrum.{0} ℤˣ) : C ⟶ swapSquare C.toSequentialSpectrum :=
  Hom.mk (SequentialSpectrum.piLift fun j => C.actMap j) fun n g c => funext fun j => by
    show C.act n j (C.act n g c) = C.act n (g * j) c
    rw [← C.act_mul, mul_comm]

/-- The map into the square with the swap is natural. -/
theorem toSwapSquare_naturality {A C : GSpectrum.{0} ℤˣ} (f : A ⟶ C) :
    f ≫ toSwapSquare C = toSwapSquare A ≫ swapSquareFunctor.map f.hom :=
  hom_ext (SequentialSpectrum.hom_ext fun n a => funext fun j => (f.hom_act n j a).symm)

/-- The map `c ↦ [c]` of spectra from `C` to `Ω^σ (C ∧ S^σ)`. -/
def signUnit (C : GSpectrum.{0} ℤˣ) : C.toSequentialSpectrum ⟶ C.smashSign.signLoop.toSequentialSpectrum :=
  C.toSequentialSpectrum.loopUnit

/-- The involution of `Ω^σ (C ∧ S^σ)` takes `[c]` to `[θ c]`. -/
theorem signLoop_act_signUnit (C : GSpectrum.{0} ℤˣ) (n : ℕ) (g : ℤˣ) (c : C.space n) :
    C.smashSign.signLoop.act n g (SequentialSpectrum.Hom.app (signUnit C) n c) =
      SequentialSpectrum.Hom.app (signUnit C) n (C.act n g c) :=
  Path.ext (funext fun t => congrArg (Quot.mk _)
    (Prod.ext rfl (signReflection_signReflection g t)))

/-- The map `(a, b) ↦ [a] * [θ b]` from the square with the swap to `Ω^σ (C ∧ S^σ)`. -/
def swapSquareFold (C : GSpectrum.{0} ℤˣ) :
    swapSquare C.toSequentialSpectrum ⟶ C.smashSign.signLoop :=
  Hom.mk (SequentialSpectrum.prodLift
      (SequentialSpectrum.piProj _ (1 : ℤˣ) ≫ signUnit C)
      (SequentialSpectrum.piProj _ (-1 : ℤˣ) ≫ C.actMap (-1) ≫ signUnit C) ≫
        SequentialSpectrum.loopMul C.smashSign.toSequentialSpectrum)
    fun n g x => by
      let Y := C.smashSign
      let η : C.space n → Path (Y.base n) (Y.base n) := SequentialSpectrum.Hom.app (signUnit C) n
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [GSpectrum.act_one, GSpectrum.act_one]
      refine Path.ext (funext fun t => ?_)
      show ((η (x ((-1) * 1))).trans (η (C.act n (-1) (x ((-1) * -1))))) t =
        Y.act n (-1) (((η (x 1)).trans (η (C.act n (-1) (x (-1))))) (unitInterval.symm t))
      have h : ∀ c u, Y.act n (-1) (η c u) = η (C.act n (-1) c) (unitInterval.symm u) :=
        fun _ _ => rfl
      refine Eq.trans ?_ (congrArg (Y.act n (-1)) (congrArg (fun P : Path _ _ => P t)
        (Path.trans_symm (η (x 1)) (η (C.act n (-1) (x (-1))))))).symm
      rw [show (-1 : ℤˣ) * 1 = -1 from rfl, show (-1 : ℤˣ) * -1 = 1 from rfl, Path.trans_apply,
        Path.trans_apply]
      split_ifs with ht
      · refine ((h _ _).trans ?_).symm
        rw [← C.act_mul, show (-1 : ℤˣ) * -1 = 1 from rfl, C.act_one, unitInterval.symm_symm]
      · refine ((h _ _).trans ?_).symm
        rw [unitInterval.symm_symm]

/-- When the homotopy groups of `C` are uniquely divisible the composite
`C → C × C → Ω^σ (C ∧ S^σ)` is a weak equivalence: on homotopy groups it is twice one. -/
theorem borelWeakEquivalences_toSwapSquare_comp_fold (C : GSpectrum.{0} ℤˣ)
    (hC : ∀ n : ℤ, Function.Bijective fun z : C.toSequentialSpectrum.homotopyGroup n => z ^ 2) :
    borelWeakEquivalences ℤˣ (toSwapSquare C ≫ swapSquareFold C) := by
  intro n
  let η : C.toSequentialSpectrum ⟶ C.smashSign.toSequentialSpectrum.loop := signUnit C
  have e : (toSwapSquare C ≫ swapSquareFold C).hom =
      SequentialSpectrum.prodLift η η ≫ SequentialSpectrum.loopMul _ := by
    refine SequentialSpectrum.hom_ext fun k c => ?_
    show Path.trans (SequentialSpectrum.Hom.app η k (C.act k 1 c))
        (SequentialSpectrum.Hom.app η k (C.act k (-1) (C.act k (-1) c))) = _
    rw [C.act_one, ← C.act_mul, show (-1 : ℤˣ) * -1 = 1 from rfl, C.act_one]
    rfl
  have key : ∀ z, SequentialSpectrum.Hom.homotopyGroupMap
      (toSwapSquare C ≫ swapSquareFold C).hom n z = η.homotopyGroupMap n (z ^ 2) := fun z => by
    refine (congrArg (fun f => SequentialSpectrum.Hom.homotopyGroupMap f n z) e).trans ?_
    refine (congrArg (fun v : SequentialSpectrum.toHomotopyCategory.obj C.toSequentialSpectrum ⟶
      SequentialSpectrum.toHomotopyCategory.obj C.smashSign.toSequentialSpectrum.loop =>
      ((SequentialSpectrum.hoHomotopyGroupCommGrp n).map v).hom z)
      (SequentialSpectrum.map_add_map_loop η η).symm).trans ?_
    refine (SequentialSpectrum.hoHomotopyGroupCommGrp_map_add n
      (A := SequentialSpectrum.toHomotopyCategory.obj C.toSequentialSpectrum)
      (SequentialSpectrum.toHomotopyCategory.map η) _ z).trans ?_
    show η.homotopyGroupMap n z * η.homotopyGroupMap n z = _
    rw [map_pow, pow_two]
  exact (funext key).symm ▸ ((C.toSequentialSpectrum.weakEquivalences_loopUnit n).comp (hC n))

/-- A class of equivariant maps into a spectrum with uniquely divisible homotopy groups is zero
when it is zero without the involution. -/
theorem eq_zero_of_hoForget_map_eq_zero {A C : GSpectrum.{0} ℤˣ}
    (hC : ∀ n : ℤ, Function.Bijective fun z : C.toSequentialSpectrum.homotopyGroup n => z ^ 2)
    {f : BorelHomotopyClasses A C} (hf : hoForget.map f = 0) : f = 0 := by
  let Q := toBorelHomotopyCategory ℤˣ
  obtain ⟨ρ, hρ⟩ := Roof.exists_toHom_eq f
  have := (borelWeakEquivalences ℤˣ).Q_inverts ρ.back ρ.back_mem
  have e : Q.map ρ.back ≫ f = Q.map ρ.fwd :=
    hρ ▸ (Localization.Construction.wIso ρ.back ρ.back_mem).hom_inv_id_assoc _
  have h0 : SequentialSpectrum.toHomotopyCategory.map ρ.fwd.hom =
      SequentialSpectrum.toHomotopyCategory.map 0 := by
    refine (congrArg (hoForget.map) e).symm.trans ?_
    rw [Functor.map_comp, hf, Limits.comp_zero]
    exact (SequentialSpectrum.toHomotopyCategory.map_zero _ _).symm
  have h1 : Q.map (swapSquareFunctor.map ρ.fwd.hom) = 0 := by
    refine (congrArg hoSwapSquare.map h0).trans ?_
    exact (congrArg Q.map (hom_ext (SequentialSpectrum.hom_ext fun _ _ => rfl) :
      swapSquareFunctor.map (0 : ρ.apex.toSequentialSpectrum ⟶ C.toSequentialSpectrum) =
        (0 : swapSquare ρ.apex.toSequentialSpectrum ⟶ swapSquare C.toSequentialSpectrum))).trans
      (Q.map_zero _ _)
  have := (borelWeakEquivalences ℤˣ).Q_inverts _
    (borelWeakEquivalences_toSwapSquare_comp_fold C hC)
  rw [← cancel_epi (Q.map ρ.back), Limits.comp_zero, e,
    ← cancel_mono (Q.map (toSwapSquare C ≫ swapSquareFold C)), Limits.zero_comp, ← Q.map_comp,
    ← Category.assoc, toSwapSquare_naturality]
  refine (Q.map_comp _ _).trans ((congrArg (· ≫ Q.map (swapSquareFold C))
    ((Q.map_comp _ _).trans ((congrArg (Q.map (toSwapSquare ρ.apex) ≫ ·) h1).trans ?_))).trans
      Limits.zero_comp)
  exact Limits.comp_zero

end GSpectrum
