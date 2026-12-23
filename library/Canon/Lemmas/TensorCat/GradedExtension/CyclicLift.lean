/-
A lift of the group of order three whose associativity isomorphisms fail the pentagon.
-/
import Canon.Lemmas.TensorCat.GradedExtension.BraidedTwist
import Canon.Lemmas.TensorCat.GradedExtension.LiftOfComposites
import Canon.Lemmas.TensorCat.GradedExtension.PentagonComparison
import Canon.Lemmas.TensorCat.Picard.Presentation
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.SingleBraiding
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.TensorCat.GradedExtension.UnitsModule
import Canon.TensorCat.VecG.Braided
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# The lift given by a line with self-braiding of order three

Let `C` be the lines graded by the group of order three over the field with seven elements,
braided by `(a, b) ↦ 2 ^ (a b)`. Naming `C` in every degree of the group `G` of order three and
twisting the product of degrees `g`, `h` by the line of degree the carry of `g + h` gives a lift
whose pentagon fails by `2 ^ (carry (l, n) carry (g, h))`.

* `TensorCat.CyclicLift.lift`: the lift.
* `TensorCat.CyclicLift.twists`, `TensorCat.CyclicLift.assocs`,
  `TensorCat.CyclicLift.isPentagonScalar`: its composites, their associativity isomorphisms and
  the pentagon scalar.
* `TensorCat.CyclicLift.exists_eq_mul_differential`: the scalars of any other choices differ
  from that one by a differential.
* `TensorCat.CyclicLift.π_carryCochain_ne_zero`: the class is not zero.
-/

noncomputable section

namespace TensorCat.CyclicLift

open CategoryTheory MonoidalCategory groupCohomology VecG

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The powers of `2` in the field with seven elements, of order three. -/
def root : Multiplicative (ZMod 3) →* (ZMod 7)ˣ :=
  MonoidHom.mk' (fun a => (Units.mk0 (2 : ZMod 7) (by decide)) ^ a.toAdd.val) (by decide)

/-- The abelian cocycle `(1, 2 ^ (a b))`. -/
def cocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) (ZMod 7)ˣ :=
  mulAbelianCocycles₃.ofBicharacter
    (fun a b => root (Multiplicative.ofAdd (a.toAdd * b.toAdd)))
    (by decide) (by decide)

/-- The braided lines graded by the group of order three, as a finite tensor category. -/
abbrev lines : FinTensorCat.{0, 0, 1} (ZMod 7) :=
  FinTensorCat.vecG (ZMod 7) (mulAbelianCocycles₃.toCocycle cocycle)

instance : BraidedCategory lines.carrier :=
  inferInstanceAs (BraidedCategory (VecG (ZMod 7) (mulAbelianCocycles₃.toCocycle cocycle)))

/-- The line of degree `a`. -/
abbrev line (a : ZMod 3) : VecG (ZMod 7) (mulAbelianCocycles₃.toCocycle cocycle) :=
  single (ZMod 7) _ (Multiplicative.ofAdd a)

instance (a : ZMod 3) : Subsingleton (line a).ι := inferInstanceAs (Subsingleton PUnit)

instance (a : ZMod 3) : Nonempty (line a).ι := ⟨PUnit.unit⟩

instance (X Y : VecG (ZMod 7) (mulAbelianCocycles₃.toCocycle cocycle)) [Subsingleton X.ι]
    [Subsingleton Y.ι] : Subsingleton (X ⊗ Y).ι :=
  inferInstanceAs (Subsingleton (X.ι × Y.ι))

instance (X Y : VecG (ZMod 7) (mulAbelianCocycles₃.toCocycle cocycle)) [Nonempty X.ι]
    [Nonempty Y.ι] : Nonempty (X ⊗ Y).ι :=
  inferInstanceAs (Nonempty (X.ι × Y.ι))

/-- Products of lines of the same total degree are isomorphic. -/
def lineIso (a b d e : ZMod 3) (h : a + b = d + e) : line a ⊗ line b ≅ line d ⊗ line e :=
  monoIso (Equiv.refl (PUnit × PUnit)) (fun _ => congrArg Multiplicative.ofAdd h.symm) fun _ => 1

section Entry

variable {X Y Z : VecG (ZMod 7) (mulAbelianCocycles₃.toCocycle cocycle)}

/-- All entries of `f` are `r`. -/
def HasEntry (f : X ⟶ Y) (r : ZMod 7) : Prop := ∀ i j, mat f i j = r

theorem HasEntry.comp [Subsingleton Y.ι] [Nonempty Y.ι] {f : X ⟶ Y} {g : Y ⟶ Z} {r s : ZMod 7}
    (hf : HasEntry f r) (hg : HasEntry g s) : HasEntry (f ≫ g) (r * s) := fun i j => by
  rw [mat_comp_apply, Fintype.sum_subsingleton _ (Classical.arbitrary Y.ι), hf, hg]

theorem HasEntry.whiskerRight [Subsingleton Z.ι] {f : X ⟶ Y} {r : ZMod 7} (hf : HasEntry f r) :
    HasEntry (f ▷ Z) r := fun p q => by
  rw [mat_whiskerRight, if_pos (Subsingleton.elim _ _), hf]

theorem HasEntry.whiskerLeft [Subsingleton Z.ι] {f : X ⟶ Y} {r : ZMod 7} (hf : HasEntry f r) :
    HasEntry (Z ◁ f) r := fun p q => by
  rw [mat_whiskerLeft, if_pos (Subsingleton.elim _ _), hf]

theorem HasEntry.smul {f : X ⟶ Y} {r : ZMod 7} (c : ZMod 7) (hf : HasEntry f r) :
    HasEntry (c • f) (c * r) := fun i j => by
  rw [mat_smul_apply, hf]

theorem HasEntry.ext {f g : X ⟶ Y} {r s : ZMod 7} (hf : HasEntry f r) (hg : HasEntry g s)
    (h : r = s) : f = g :=
  hom_ext fun i j => ((hf i j).trans h).trans (hg i j).symm

theorem hasEntry_mono [Subsingleton Y.ι] {e : X.ι ≃ Y.ι} {he : Obj.DegPreserving X Y e}
    {s : X.ι → ZMod 7} {r : ZMod 7} (hs : ∀ i, s i = r) : HasEntry (mono e he s) r := fun i j => by
  rw [mat_mono_apply, if_pos (Subsingleton.elim _ _), hs]

end Entry

/-- The five identifications commute up to the braiding of the lines of degree `e` and `c`. -/
theorem lineIso_pentagon (a b c d e f g i j l : ZMod 3) (h₁ : a + b = d + e) (h₂ : d + c = f + g)
    (h₃ : b + c = i + j) (h₄ : a + i = f + l) (h₅ : l + j = g + e) :
    (α_ (line a) (line b) (line c)).inv ≫
        (lineIso a b d e h₁).hom ▷ line c ≫ (α_ _ _ _).hom ≫
          line d ◁ (β_ (line e) (line c)).hom ≫ (α_ _ _ _).inv ≫
            (lineIso d c f g h₂).hom ▷ line e ≫ (α_ _ _ _).hom =
      ((root (Multiplicative.ofAdd (e * c)) : (ZMod 7)ˣ) : ZMod 7) •
        (line a ◁ (lineIso b c i j h₃).hom ≫ (α_ _ _ _).inv ≫
          (lineIso a i f l h₄).hom ▷ line j ≫ (α_ _ _ _).hom ≫
            line f ◁ (lineIso l j g e h₅).hom) := by
  have hβ : HasEntry (β_ (line e) (line c)).hom
      ((root (Multiplicative.ofAdd (e * c)) : (ZMod 7)ˣ) : ZMod 7) := fun p q => by
    rw [braiding_hom_eq]
    exact hasEntry_mono (fun _ => rfl) p q
  have hψ : ∀ a b d e h, HasEntry (lineIso a b d e h).hom 1 := fun _ _ _ _ _ p q => by
    simp only [lineIso, monoIso]
    exact hasEntry_mono (fun _ => Units.val_one) p q
  have hα : ∀ a b c, HasEntry (α_ (line a) (line b) (line c)).hom 1 := fun _ _ _ p q => by
    rw [associator_hom_eq]
    exact hasEntry_mono (fun _ => Units.val_one) p q
  have hα' : ∀ a b c, HasEntry (α_ (line a) (line b) (line c)).inv 1 := fun _ _ _ => by
    rw [associator_inv_eq]
    exact hasEntry_mono fun _ => (congrArg Units.val inv_one).trans Units.val_one
  exact HasEntry.ext ((hα' _ _ _).comp ((hψ _ _ _ _ h₁).whiskerRight.comp ((hα _ _ _).comp
      (hβ.whiskerLeft.comp ((hα' _ _ _).comp ((hψ _ _ _ _ h₂).whiskerRight.comp (hα _ _ _)))))))
    (((hψ _ _ _ _ h₃).whiskerLeft.comp ((hα' _ _ _).comp ((hψ _ _ _ _ h₄).whiskerRight.comp
      ((hα _ _ _).comp (hψ _ _ _ _ h₅).whiskerLeft)))).smul _) (by simp)

/-- The carry of the addition of two residues modulo three. -/
def carry (g h : Multiplicative (ZMod 3)) : ZMod 3 :=
  if 3 ≤ g.toAdd.val + h.toAdd.val then 1 else 0

theorem carry_cocycle : ∀ g h l : Multiplicative (ZMod 3),
    carry (g * h) l + carry g h = carry g (h * l) + carry h l := by
  decide

theorem isEquivalence_line (a : ZMod 3) :
    (FinBimodCat.braidedMul (C := lines) (line a)).toFunctor.IsEquivalence :=
  let e : line a ⊗ line (-a) ≅ 𝟙_ (VecG (ZMod 7) (mulAbelianCocycles₃.toCocycle cocycle)) :=
    monoIso (Equiv.prodPUnit PUnit)
      (fun _ => (congrArg Multiplicative.ofAdd (add_neg_cancel a)).symm) fun _ => 1
  let e' : line (-a) ⊗ line a ≅ 𝟙_ (VecG (ZMod 7) (mulAbelianCocycles₃.toCocycle cocycle)) :=
    monoIso (Equiv.prodPUnit PUnit)
      (fun _ => (congrArg Multiplicative.ofAdd (neg_add_cancel a)).symm) fun _ => 1
  FinBimodCat.isEquivalence_braidedMul (C := lines) e e'

/-- The group of order three. -/
abbrev G : Type := Multiplicative (ZMod 3)

/-- The regular bimodule category, as a named object. -/
abbrev regularObj (_ : G) : (EquivClassCat.invertible lines).FullSubcategory :=
  ⟨⟨FinBimodCat.regular lines⟩, FinBimodCat.isInvertible_regular lines⟩

/-- The product twisted by the line of the carry. -/
def twists {g h m : G} (_ : g * h = m) :
    FinBimodCat.Composite (FinBimodCat.regular lines) (FinBimodCat.regular lines)
      (FinBimodCat.regular lines) :=
  FinBimodCat.twistComposite (line (carry g h)) (isEquivalence_line _)

theorem carry_assoc {g h l gh hl : G} (p : g * h = gh) (q : h * l = hl) :
    carry gh l + carry g h = carry g hl + carry h l := by
  subst p q
  exact carry_cocycle g h l

/-- The associativity isomorphisms of the twisted products. -/
def assocs {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m) : BimodClass.AssocIso (twists p) (twists p') (twists q) (twists q') :=
  BimodClass.twistAssocIso (isEquivalence_line _) (isEquivalence_line _) (isEquivalence_line _)
    (isEquivalence_line _) (lineIso _ _ _ _ (carry_assoc p q))

/-- The factor `2 ^ (carry (l, n) carry (g, h))`. -/
def factor (g h l n : G) : (ZMod 7)ˣ := root (Multiplicative.ofAdd (carry l n * carry g h))

/-- The pentagon fails by `factor`. -/
theorem isPentagonScalar : BimodClass.IsPentagonScalar (M := fun _ : G => FinBimodCat.regular lines)
    twists assocs factor := by
  intro g h l n gh hl ln ghl hln m p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s
  exact BimodClass.twistAssocApp_pentagon (C := lines) _ _ _ _ _ _
    (lineIso_pentagon (carry ghl n) (carry gh l) (carry g h) (carry gh ln) (carry l n)
      (carry g hln) (carry h ln) (carry g hl) (carry h l) (carry hl n) _ _ _ _ _) u v r s

/-- The lift. -/
def lift : MonoidalFunctor (Discrete G) (EquivClassCat.invertible lines).FullSubcategory :=
  (brauerPicardPresentation lines).liftOfComposites regularObj twists assocs

/-- The lift carries the products to the twisted ones. -/
theorem isInduced_lift {g h m : G} (p : g * h = m) :
    ((brauerPicardPresentation lines).tensor (lift.obj ⟨g⟩) (lift.obj ⟨h⟩)).IsInduced
      (twists p) (𝟙 _) (𝟙 _) ((brauerPicardPresentation lines).map
        ((Functor.Monoidal.μIso lift.toFunctor ⟨g⟩ ⟨h⟩).hom ≫
          eqToHom (congrArg (fun j => lift.obj ⟨j⟩) p))) :=
  (brauerPicardPresentation lines).isInduced_liftOfComposites regularObj twists assocs p

instance : Fact (Function.Surjective (algebraMap (ZMod 7) (End (𝟙_ lines.carrier)))) :=
  haveI : IsFusion (ZMod 7) lines.carrier := VecG.isFusion
  ⟨(IsFusion.unit_end (k := ZMod 7) (C := lines.carrier)).2⟩

/-- Other composites carried from the products by the same lift, with any associativity
isomorphisms, fail the pentagon by `factor` times a differential. -/
theorem exists_eq_mul_differential
    {t : ∀ {g h m : G}, g * h = m → FinBimodCat.Composite (FinBimodCat.regular lines)
      (FinBimodCat.regular lines) (FinBimodCat.regular lines)}
    {a : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m), BimodClass.AssocIso (t p) (t p') (t q) (t q')}
    {z : G → G → G → G → (ZMod 7)ˣ}
    (ht : ∀ {g h m : G} (p : g * h = m),
      ((brauerPicardPresentation lines).tensor (lift.obj ⟨g⟩) (lift.obj ⟨h⟩)).IsInduced
        (t p) (𝟙 _) (𝟙 _) ((brauerPicardPresentation lines).map
          ((Functor.Monoidal.μIso lift.toFunctor ⟨g⟩ ⟨h⟩).hom ≫
            eqToHom (congrArg (fun j => lift.obj ⟨j⟩) p))))
    (hz : BimodClass.IsPentagonScalar (M := fun _ : G => FinBimodCat.regular lines) t a z) :
    ∃ β : G → G → G → (ZMod 7)ˣ, ∀ g h l n,
      z g h l n * (β g h (l * n) * β (g * h) l n) =
        factor g h l n * (β h l n * β g (h * l) n * β g h l) := by
  have : IsFusion (ZMod 7) lines.carrier := VecG.isFusion
  have := IsFusion.simple_unit (ZMod 7) lines.carrier
  have hθ : ∀ {g h m : G} (p : g * h = m), ∃ θ,
      (twists p).IsInducedIso (t p) (𝟙 _) (𝟙 _) (𝟙 (FinBimodCat.regular lines)) θ := fun p =>
    FinBimodCat.Composite.exists_isInducedIso_id (isInduced_lift p) (ht p)
  choose θ hθ using @hθ
  exact isPentagonScalar.exists_eq_mul_differential
    (fun _ => FinBimodCat.isInvertible_regular lines) hz (fun _ => 𝟙 _)
    (fun _ => inferInstanceAs (𝟭 lines.carrier).IsEquivalence) @θ @hθ

/-- The exponents of `factor`, as a cochain with values in the units. -/
def carryCochain (v : Fin 4 → G) : Additive (ZMod 7)ˣ :=
  Additive.ofMul (factor (v 0) (v 1) (v 2) (v 3))

theorem carryCochain_cocycle :
    inhomogeneousCochains.d (unitsModule (ZMod 7) G) 4 carryCochain = 0 := by
  funext v
  rw [inhomogeneousCochains.d_hom_apply]
  simp only [Representation.trivial_apply]
  erw [Fin.sum_univ_five]
  have hexp : ∀ a b c d e : G, carry d e * carry b c - carry d e * carry (a * b) c +
      carry d e * carry a (b * c) - carry (c * d) e * carry a b + carry c (d * e) * carry a b -
        carry c d * carry a b = 0 := by
    decide
  have key := congrArg (fun x => Additive.ofMul (root (Multiplicative.ofAdd x)))
    (hexp (v 0) (v 1) (v 2) (v 3) (v 4))
  simp only [ofAdd_add, ofAdd_sub, map_mul, map_div, ofMul_mul, ofMul_div, ofAdd_zero, map_one,
    ofMul_one] at key
  change _ = (0 : Additive (ZMod 7)ˣ)
  simpa [carryCochain, factor, Fin.contractNth, Fin.succ, pow_succ, sub_eq_add_neg, add_assoc]
    using key

/-- The class of the pentagon of the lift. -/
def carryClass : groupCohomology (unitsModule (ZMod 7) G) 4 :=
  groupCohomology.π (unitsModule (ZMod 7) G) 4
    (groupCohomology.cocyclesMk carryCochain carryCochain_cocycle)

/-- The differential of a three-cochain with values in trivial coefficients. -/
theorem d_three_apply (f : (Fin 3 → G) → Additive (ZMod 7)ˣ) (a b c d : G) :
    inhomogeneousCochains.d (unitsModule (ZMod 7) G) 3 f ![a, b, c, d] =
      f ![b, c, d] - f ![a * b, c, d] + f ![a, b * c, d] - f ![a, b, c * d] + f ![a, b, c] := by
  rw [inhomogeneousCochains.d_hom_apply]
  simp only [Representation.trivial_apply]
  erw [Fin.sum_univ_four]
  have h0 : (fun i : Fin 3 => ![a, b, c, d] i.succ) = ![b, c, d] := by
    funext i; fin_cases i <;> rfl
  have h1 : Fin.contractNth (0 : Fin 4) (· * ·) ![a, b, c, d] = ![a * b, c, d] := by
    funext i; fin_cases i <;> rfl
  have h2 : Fin.contractNth (1 : Fin 4) (· * ·) ![a, b, c, d] = ![a, b * c, d] := by
    funext i; fin_cases i <;> rfl
  have h3 : Fin.contractNth (2 : Fin 4) (· * ·) ![a, b, c, d] = ![a, b, c * d] := by
    funext i; fin_cases i <;> rfl
  have h4 : Fin.contractNth (3 : Fin 4) (· * ·) ![a, b, c, d] = ![a, b, c] := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1, h2, h3, h4]
  simp [sub_eq_add_neg, add_assoc]

/-- The values of a coboundary at the `(g, a, g, b)`, `g` the generator, multiply to a cube, and
`2` is not a cube. -/
theorem π_carryCochain_ne_zero : carryClass ≠ 0 := by
  intro h
  obtain ⟨f, hf⟩ : ∃ f, groupCohomology.toCocycles (unitsModule (ZMod 7) G) 3 4 f =
      groupCohomology.cocyclesMk carryCochain carryCochain_cocycle :=
    (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk _ _ (HomologicalComplex.toCycles_comp_homologyπ _ 3 4))
      (HomologicalComplex.homologyIsCokernel _ 3 4 (by simp))) _ h
  have h1 := congrArg (groupCohomology.iCocycles (unitsModule (ZMod 7) G) 4) hf
  rw [groupCohomology.iCocycles_mk] at h1
  change ((groupCohomology.toCocycles _ 3 4) ≫ groupCohomology.iCocycles _ 4) f = _ at h1
  rw [HomologicalComplex.toCycles_i, groupCohomology.inhomogeneousCochains.d_def] at h1
  let f' : (Fin 3 → G) → Additive (ZMod 7)ˣ := f
  let g : G := Multiplicative.ofAdd 1
  have hsum : ∑ a : G, ∑ b : G,
      (f' ![a, g, b] - f' ![g * a, g, b] + f' ![g, a * g, b] - f' ![g, a, g * b] + f' ![g, a, g]) =
        3 • ∑ a : G, f' ![g, a, g] := by
    have e₁ : ∑ a : G, ∑ b : G, f' ![g * a, g, b] = ∑ a : G, ∑ b : G, f' ![a, g, b] :=
      Equiv.sum_comp (Equiv.mulLeft g) fun a => ∑ b : G, f' ![a, g, b]
    have e₂ : ∑ a : G, ∑ b : G, f' ![g, a * g, b] = ∑ a : G, ∑ b : G, f' ![g, a, b] :=
      Equiv.sum_comp (Equiv.mulRight g) fun a => ∑ b : G, f' ![g, a, b]
    have e₃ : ∀ a : G, ∑ b : G, f' ![g, a, g * b] = ∑ b : G, f' ![g, a, b] := fun a =>
      Equiv.sum_comp (Equiv.mulLeft g) fun b => f' ![g, a, b]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, e₁, e₂, e₃, sub_self, zero_add,
      Finset.sum_const, Finset.card_univ]
    simp only [Fintype.card_multiplicative, ZMod.card]
    exact (map_sum (nsmulAddMonoidHom (α := Additive (ZMod 7)ˣ) 3) (fun a : G => f' ![g, a, g])
      Finset.univ).symm
  have hval : ∑ a : G, ∑ b : G, carryCochain ![g, a, g, b] =
      Additive.ofMul (Units.mk0 (2 : ZMod 7) (by decide)) := by decide
  have hd : ∀ a b : G, carryCochain ![g, a, g, b] =
      f' ![a, g, b] - f' ![g * a, g, b] + f' ![g, a * g, b] - f' ![g, a, g * b] + f' ![g, a, g] :=
    fun a b => (congrFun h1 ![g, a, g, b]).symm.trans (d_three_apply f' g a g b)
  simp only [hd] at hval
  rw [hsum] at hval
  have hcube : ∀ q : (ZMod 7)ˣ, q ^ 3 ≠ Units.mk0 (2 : ZMod 7) (by decide) := by decide
  exact hcube (Additive.toMul (∑ a : G, f' ![g, a, g])) (congrArg Additive.toMul hval)

/-- The class differs from its opposite. -/
theorem neg_carryClass_ne : -carryClass ≠ carryClass := by
  intro h
  refine π_carryCochain_ne_zero ?_
  have h₂ : carryClass + carryClass = 0 := (congrArg (· + carryClass) h).symm.trans
    (neg_add_cancel _)
  have h₃ : carryClass + carryClass + carryClass = 0 := by
    rw [carryClass, ← map_add, ← map_add]
    refine (congrArg _ ?_).trans (map_zero _)
    apply (ModuleCat.mono_iff_injective (iCocycles (unitsModule (ZMod 7) G) 4)).1 inferInstance
    rw [map_add, map_add, map_zero, iCocycles_mk]
    funext v
    change carryCochain v + carryCochain v + carryCochain v = 0
    have h3 : ∀ x : (ZMod 3), root (Multiplicative.ofAdd x) * root (Multiplicative.ofAdd x) *
        root (Multiplicative.ofAdd x) = 1 := by decide
    exact congrArg Additive.ofMul (h3 _)
  rwa [h₂, zero_add] at h₃

end TensorCat.CyclicLift

end
