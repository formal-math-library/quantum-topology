import Canon.AlgebraicTopology.Spectrum.SModule.RModule
import Canon.Lemmas.StableHomotopy.BasedSetModel

/-!
# Actions of the integers on based sets

Candidate actions of the S-algebra `(ℤ, 0)` in the model of based sets, used to test modules and
bimodules, each with the law it has and the law it lacks, and the fact that the free `ℤ`-module
`ℤ ∧ ℤ` does not embed in `ℤ`. Based sets have coequalizers.

* `dropAct`: everything acts as `0`; associative, not unital.
* `shiftAct`: `m · r = m (2r - 1)`; unital, not associative.
* `collapseAct`: units act as the identity and other nonzero integers send every nonzero point to
  `1`; a right action, which does not commute with the multiplication on the left.
-/

open CategoryTheory CategoryTheory.Limits CoordinateFree

noncomputable section

namespace BasedSetModel

/-- The map `ℤ ∧ ℤ → ℤ` that sends everything to the base point. -/
def dropAct : smObj intAlg intAlg ⟶ intAlg :=
  toMk _ (fun _ => (0 : ℤ)) rfl

/-- The map `ℤ ∧ ℤ → ℤ`, `(m, r) ↦ m (2r - 1)`. -/
def shiftAct : smObj intAlg intAlg ⟶ intAlg :=
  toMk _ (fun x => x.elim (0 : ℤ) fun p => p.1.1 * (2 * p.2.1 - 1)) rfl

/-- The map `ℤ ∧ ℤ → ℤ` sending `(m, r)` to `m` for `r = ±1` and to `1` otherwise. -/
def collapseAct : smObj intAlg intAlg ⟶ intAlg :=
  toMk _ (fun x => x.elim (0 : ℤ) fun p => if IsUnit p.2.1 then p.1.1 else 1) rfl

/-- The value of `shiftAct` at a pair. -/
@[simp] theorem fn_shiftAct (m r : Pt intAlg) :
    fn shiftAct (some (m, r)) = m.1 * (2 * r.1 - 1) := rfl

/-- The value of `collapseAct` at a pair. -/
@[simp] theorem fn_collapseAct (m r : Pt intAlg) :
    fn collapseAct (some (m, r)) = if IsUnit r.1 then m.1 else 1 := rfl

/-- `collapseAct` takes no pair to the base point. -/
theorem fn_collapseAct_ne_zero (m r : Pt intAlg) : fn collapseAct (some (m, r)) ≠ (0 : ℤ) := by
  rw [fn_collapseAct]
  by_cases h : IsUnit r.1
  · rw [if_pos h]; exact m.2
  · rw [if_neg h]; exact one_ne_zero

/-- `dropAct` is associative. -/
theorem dropAct_assoc : smMap dropAct (𝟙 intAlg) ≫ dropAct =
    (assocIso intAlg intAlg intAlg).hom ≫ smMap (𝟙 intAlg) intMul ≫ dropAct :=
  hom_ext' fun _ => rfl

/-- `shiftAct` is unital. -/
theorem shiftAct_unit : smMap (𝟙 intAlg) intUnit ≫ shiftAct =
    (braidIso intAlg sphere).hom ≫ unitMapApp intAlg :=
  hom_ext' fun x => by
    rcases x with _ | ⟨m, ⟨_ | ⟨⟩, h⟩⟩
    · rfl
    · exact absurd rfl h
    · change fn shiftAct (pair (fo (𝟙 intAlg) m) (ofCar (M := intAlg) 1)) = m.1
      rw [fo_id, ofCar_int 1 one_ne_zero, pair_some, fn_shiftAct]
      norm_num

/-- `collapseAct` is unital. -/
theorem collapseAct_unit : smMap (𝟙 intAlg) intUnit ≫ collapseAct =
    (braidIso intAlg sphere).hom ≫ unitMapApp intAlg :=
  hom_ext' fun x => by
    rcases x with _ | ⟨m, ⟨_ | ⟨⟩, h⟩⟩
    · rfl
    · exact absurd rfl h
    · change fn collapseAct (pair (fo (𝟙 intAlg) m) (ofCar (M := intAlg) 1)) = m.1
      rw [fo_id, ofCar_int 1 one_ne_zero, pair_some, fn_collapseAct, if_pos isUnit_one]

/-- `collapseAct` is associative. -/
theorem collapseAct_assoc : smMap collapseAct (𝟙 intAlg) ≫ collapseAct =
    (assocIso intAlg intAlg intAlg).hom ≫ smMap (𝟙 intAlg) intMul ≫ collapseAct :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · change fn collapseAct
          (pair (ofCar (M := intAlg) (fn collapseAct (some (a, b)))) (fo (𝟙 intAlg) c)) =
        fn collapseAct (pair (fo (𝟙 intAlg) a) (ofCar (M := intAlg) (b.1 * c.1)))
      rw [ofCar_int _ (fn_collapseAct_ne_zero a b), ofCar_int _ (mul_ne_zero b.2 c.2), fo_id,
        fo_id, pair_some, pair_some]
      by_cases hb : IsUnit b.1 <;> by_cases hc : IsUnit c.1 <;>
        simp [fn_collapseAct, hb, hc]

/-- **The free module `ℤ ∧ ℤ` does not embed in `ℤ`.** A `ℤ`-linear map `g : ℤ ∧ ℤ → ℤ` takes
`(g(1,2), 1)` and `(g(1,1), 2)` to the same point. -/
theorem not_injective_freeMap (g : pointedSmash.smashRModule intSAlgebra intAlg ⟶
    pointedSmash.selfRModule intSAlgebra) : ¬ Function.Injective (fn g.hom.hom) := by
  intro hinj
  let k : smObj intAlg intAlg ⟶ intAlg := g.hom.hom
  have hk : smMap (𝟙 intAlg) k ≫ intMul =
      ((assocIso intAlg intAlg intAlg).inv ≫ smMap intMul (𝟙 intAlg)) ≫ k := g.hom.comm
  have hne : ∀ x : Pt intAlg, fn k (some (intOne, x)) ≠ (0 : ℤ) := fun x e =>
    Option.some_ne_none _ (hinj (e.trans (fn_base k).symm))
  have hg : ∀ a x : Pt intAlg, fn k (some (a, x)) = a.1 * fn k (some (intOne, x)) := by
    intro a x
    have h := congrArg
      (fun φ => fn φ (some (a, ⟨some (intOne, x), Option.some_ne_none _⟩))) hk
    change fn intMul (pair (fo (𝟙 intAlg) a) (ofCar (M := intAlg) (fn k (some (intOne, x))))) =
      fn k (pair (ofCar (M := intAlg) (a.1 * intOne.1)) (fo (𝟙 intAlg) x)) at h
    rw [fo_id, ofCar_int _ (hne x), pair_some, fn_intMul_some,
      show a.1 * intOne.1 = a.1 from mul_one _, ofCar_val, fo_id, pair_some] at h
    exact h.symm
  have h : fn k (some ((⟨_, hne intTwo⟩ : Pt intAlg), intOne)) =
      fn k (some ((⟨_, hne intOne⟩ : Pt intAlg), intTwo)) := by
    exact (hg ⟨_, hne intTwo⟩ intOne).trans
      ((mul_comm _ _).trans (hg ⟨_, hne intOne⟩ intTwo).symm)
  have h' := congrArg Subtype.val (congrArg Prod.snd (Option.some.inj (hinj h)))
  exact absurd h' (by norm_num [intOne, intTwo])

/-- The identity of `ℤ` is a map of S-algebras. -/
theorem intMul_id :
    intSAlgebra.mul ≫ 𝟙 intSAlgebra.carrier.obj =
      (pointedSmash.smash.map (𝟙 intSAlgebra.carrier.obj)).app _ ≫
        (pointedSmash.smash.obj intSAlgebra.carrier.obj).map (𝟙 intSAlgebra.carrier.obj) ≫
          intSAlgebra.mul := by
  simp

/-- Based sets have coequalizers: the quotient of the target by `f x ~ g x`. -/
theorem hasCoequalizers : HasCoequalizers Alg := by
  have : ∀ {X Y : Alg} (f g : X ⟶ Y), HasColimit (parallelPair f g) := fun {X Y} f g => by
    let r : car Y → car Y → Prop := fun y y' => ∃ x, fn f x = y ∧ fn g x = y'
    let q : Y ⟶ mkAlg (Quot r) (Quot.mk r (pt Y)) := toMk Y (Quot.mk r) rfl
    exact HasColimit.mk ⟨Cofork.ofπ q (hom_ext' fun x => Quot.sound ⟨x, rfl, rfl⟩),
      Cofork.IsColimit.mk _
        (fun s => ofMk s.pt (Quot.lift (fn s.π) (by
          rintro _ _ ⟨x, rfl, rfl⟩
          exact congrArg (fun k => fn k x) s.condition)) (fn_base s.π))
        (fun _ => hom_ext' fun _ => rfl)
        (fun s m hm => hom_ext' fun z => by
          induction z using Quot.ind with
          | mk y => exact congrArg (fun k => fn k y) hm)⟩
  exact hasCoequalizers_of_hasColimit_parallelPair Alg

end BasedSetModel
