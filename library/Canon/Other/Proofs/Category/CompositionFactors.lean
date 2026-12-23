import Canon.Other.Proofs.Category.Semisimple
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.Data.Multiset.Count

/-!
# Composition factors of objects of finite length

The simple quotients of a Jordan–Hölder series of an object of an abelian category are recorded
as a list of isomorphism classes, starting from the top of the series. Two such lists of the same
object are permutations of each other (the Jordan–Hölder theorem), so an object of finite length
has a well-defined multiset of composition factors, and these add up along short exact sequences.

## Main definitions

* `Canon.HasCompositionFactors l X`
* `Canon.compositionFactors X`

## Main results

* `Canon.HasCompositionFactors.perm`: the Jordan–Hölder theorem.
* `Canon.exists_hasCompositionFactors`: objects of finite length have composition series.
* `Canon.compositionFactors_of_epi`: the composition factors add up along short exact sequences.
-/

open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable section

namespace Canon

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- `l` lists the successive quotients of a Jordan–Hölder series of `X`, top first: `X` is zero
when `l` is empty, and otherwise `X` maps onto the simple object of the first class with a kernel
which has the remaining classes as quotients.


-/
def HasCompositionFactors : List (SimpleClass C) → C → Prop
  | [], X => IsZero X
  | s :: l, X => ∃ q : X ⟶ s.rep, Epi q ∧ HasCompositionFactors l (kernel q)

namespace HasCompositionFactors

/-- Isomorphic objects have the same composition series. -/
theorem of_iso {l : List (SimpleClass C)} {X Y : C} (h : HasCompositionFactors l X) (e : X ≅ Y) :
    HasCompositionFactors l Y := by
  induction l generalizing X Y with
  | nil => exact IsZero.of_iso h e.symm
  | cons s l ih =>
    obtain ⟨q, _, hk⟩ := h
    exact ⟨e.inv ≫ q, inferInstance, ih hk (kernelIsIsoComp e.inv q).symm⟩

/-- A surjection onto a simple object with kernel of given factors adds one factor. -/
theorem cons_of_epi {l : List (SimpleClass C)} {X S : C} [Simple S] (q : X ⟶ S) [Epi q]
    (h : HasCompositionFactors l (kernel q)) :
    HasCompositionFactors (SimpleClass.mk S :: l) X :=
  ⟨q ≫ (SimpleClass.rep_mk S).some.inv, inferInstance, h.of_iso (kernelCompMono _ _).symm⟩

/-- A simple object has the series with itself as only quotient. -/
theorem singleton (S : C) [Simple S] : HasCompositionFactors [SimpleClass.mk S] S :=
  cons_of_epi (𝟙 S) (isZero_kernel_of_mono (𝟙 S))

/-- A simple quotient of `X` is one of its factors, and the other factors are those of the
kernel. -/
theorem exists_perm_cons {l : List (SimpleClass C)} {X T : C} [Simple T]
    (h : HasCompositionFactors l X) (p : X ⟶ T) [Epi p] :
    ∃ l', HasCompositionFactors l' (kernel p) ∧ l.Perm (SimpleClass.mk T :: l') := by
  induction l generalizing X T with
  | nil => exact absurd (IsZero.of_epi p h) (Simple.not_isZero T)
  | cons s l ih =>
    obtain ⟨q, _, hk⟩ := h
    have hp : p ≠ 0 := fun h0 =>
      Simple.not_isZero T (IsZero.of_epi_eq_zero p h0)
    by_cases hqp : kernel.ι q ≫ p = 0
    · let hc := Abelian.epiIsCokernelOfKernel (f := q) _ (kernelIsKernel q)
      obtain ⟨r, hr⟩ : ∃ r, q ≫ r = p :=
        ⟨hc.desc (CokernelCofork.ofπ p hqp), hc.fac _ WalkingParallelPair.one⟩
      subst hr
      have : IsIso r := isIso_of_hom_simple (fun h0 => hp (by rw [h0, comp_zero]))
      refine ⟨l, hk.of_iso (kernelCompMono q r).symm, List.Perm.of_eq ?_⟩
      rw [List.cons_eq_cons, ← SimpleClass.mk_rep s, SimpleClass.mk_eq_mk_iff]
      exact ⟨⟨asIso r⟩, rfl⟩
    · have : Epi (kernel.ι q ≫ p) := epi_of_nonzero_to_simple hqp
      obtain ⟨l', hl', hperm⟩ := ih hk (kernel.ι q ≫ p)
      have hg : kernel.ι p ≫ q ≠ 0 := fun h0 => by
        let hc := Abelian.epiIsCokernelOfKernel (f := p) _ (kernelIsKernel p)
        obtain ⟨r, hr⟩ : ∃ r, p ≫ r = q :=
          ⟨hc.desc (CokernelCofork.ofπ q h0), hc.fac _ WalkingParallelPair.one⟩
        have hr0 : r ≠ 0 := fun e => Simple.not_isZero s.rep
          (IsZero.of_epi_eq_zero q (by rw [← hr, e, comp_zero]))
        have := isIso_of_hom_simple hr0
        exact hqp (by rw [← cancel_mono r, Category.assoc, hr, kernel.condition, zero_comp])
      have : Epi (kernel.ι p ≫ q) := epi_of_nonzero_to_simple hg
      let e : kernel (kernel.ι q ≫ p) ≅ kernel (kernel.ι p ≫ q) :=
        { hom := kernel.lift _ (kernel.lift p (kernel.ι _ ≫ kernel.ι q) (by simp)) (by simp)
          inv := kernel.lift _ (kernel.lift q (kernel.ι _ ≫ kernel.ι p) (by simp)) (by simp)
          hom_inv_id := by
            rw [← cancel_mono (kernel.ι _), ← cancel_mono (kernel.ι q)]
            simp
          inv_hom_id := by
            rw [← cancel_mono (kernel.ι _), ← cancel_mono (kernel.ι p)]
            simp }
      exact ⟨s :: l', ⟨kernel.ι p ≫ q, inferInstance, hl'.of_iso e⟩,
        (hperm.cons s).trans (List.Perm.swap _ _ _)⟩

/-- The Jordan–Hölder theorem: two composition series of an object have the same factors with the
same multiplicities. -/
theorem perm {l l' : List (SimpleClass C)} {X : C} (h : HasCompositionFactors l X)
    (h' : HasCompositionFactors l' X) : l.Perm l' := by
  induction l generalizing l' X with
  | nil =>
    cases l' with
    | nil => exact List.Perm.nil
    | cons t l' =>
      obtain ⟨q, _, -⟩ := h'
      exact absurd (IsZero.of_epi q h) (Simple.not_isZero t.rep)
  | cons s l ih =>
    obtain ⟨q, _, hk⟩ := h
    obtain ⟨l'', hl'', hperm⟩ := h'.exists_perm_cons q
    rw [SimpleClass.mk_rep] at hperm
    exact ((ih hk hl'').cons s).trans hperm.symm

/-- The factors of an extension are those of the two ends together. -/
theorem append {lY lK : List (SimpleClass C)} {X Y : C} (p : X ⟶ Y) [Epi p]
    (hK : HasCompositionFactors lK (kernel p)) (hY : HasCompositionFactors lY Y) :
    HasCompositionFactors (lY ++ lK) X := by
  induction lY generalizing X Y with
  | nil =>
    obtain rfl : p = 0 := hY.eq_of_tgt _ _
    exact hK.of_iso kernelZeroIsoSource
  | cons s l ih =>
    obtain ⟨q, _, hk⟩ := hY
    let π : kernel (p ≫ q) ⟶ kernel q :=
      kernel.lift q (kernel.ι _ ≫ p) (by rw [Category.assoc, kernel.condition])
    have hw : pullback.snd (kernel.ι q) p ≫ p ≫ q = 0 := by
      rw [← pullback.condition_assoc, kernel.condition, comp_zero]
    have hπ : kernel.lift (p ≫ q) (pullback.snd (kernel.ι q) p) hw ≫ π =
        pullback.fst (kernel.ι q) p := by
      rw [← cancel_mono (kernel.ι q)]
      simp [π, pullback.condition]
    have : Epi π := epi_of_epi_fac hπ
    have hπι : π ≫ kernel.ι q = kernel.ι (p ≫ q) ≫ p := kernel.lift_ι _ _ _
    let e : kernel p ≅ kernel π :=
      { hom := kernel.lift π (kernel.lift (p ≫ q) (kernel.ι p) (by simp)) (by
          rw [← cancel_mono (kernel.ι q), Category.assoc, hπι]; simp)
        inv := kernel.lift p (kernel.ι π ≫ kernel.ι (p ≫ q)) (by
          rw [Category.assoc, ← hπι, kernel.condition_assoc, zero_comp])
        hom_inv_id := by rw [← cancel_mono (kernel.ι p)]; simp
        inv_hom_id := by
          rw [← cancel_mono (kernel.ι π), ← cancel_mono (kernel.ι (p ≫ q))]
          simp }
    exact ⟨p ≫ q, inferInstance, ih π (hK.of_iso e) hk⟩

end HasCompositionFactors

variable [∀ X : C, IsArtinianObject X] [∀ X : C, IsNoetherianObject X]

/-- Every object of finite length has a composition series. -/
theorem exists_hasCompositionFactors (X : C) : ∃ l, HasCompositionFactors l X := by
  suffices h : ∀ Y : Subobject X, ∃ l, HasCompositionFactors l (cokernel Y.arrow) by
    obtain ⟨l, hl⟩ := h ⊥
    exact ⟨l, hl.of_iso (cokernelIsoOfEq Subobject.bot_arrow ≪≫ cokernelZeroIsoTarget)⟩
  intro Y
  induction Y using WellFoundedGT.induction with
  | _ Y ih =>
    by_cases hQ : IsZero (cokernel Y.arrow)
    · exact ⟨[], hQ⟩
    · let j := simpleSubobjectArrow hQ
      let p := cokernel.π j
      let g := cokernel.π Y.arrow ≫ p
      have hle : Y ≤ Subobject.mk (kernel.ι g) :=
        Subobject.le_mk_of_comm (kernel.lift g Y.arrow (by simp [g])) (by simp)
      have hlt : Y < Subobject.mk (kernel.ι g) := by
        refine lt_of_le_of_ne hle fun heq => ?_
        have hker : kernel.ι g ≫ cokernel.π Y.arrow = 0 := by
          rw [← cancel_epi (Subobject.underlyingIso (kernel.ι g)).hom, comp_zero,
            Subobject.underlyingIso_hom_comp_eq_mk_assoc, ← heq, cokernel.condition]
        have hj : j = 0 := by
          have hw : pullback.snd j (cokernel.π Y.arrow) ≫ g = 0 := by
            simp [g, ← pullback.condition_assoc, p]
          rw [← cancel_epi (pullback.fst j (cokernel.π Y.arrow)), comp_zero, pullback.condition,
            ← kernel.lift_ι g _ hw, Category.assoc, hker, comp_zero]
        exact id_nonzero (simpleSubobject hQ) (by rw [← cancel_mono j, hj]; simp)
      obtain ⟨l, hl⟩ := ih _ hlt
      let hg := Abelian.epiIsCokernelOfKernel (f := g) _ (kernelIsKernel g)
      let e : cokernel (Subobject.mk (kernel.ι g)).arrow ≅ cokernel j :=
        cokernelIsoOfEq (Subobject.underlyingIso_hom_comp_eq_mk (kernel.ι g)).symm ≪≫
          cokernelEpiComp _ _ ≪≫ (cokernelIsCokernel _).coconePointUniqueUpToIso hg
      exact ⟨_, HasCompositionFactors.append p ((HasCompositionFactors.singleton
        (simpleSubobject hQ)).of_iso
          ((Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel j)).conePointUniqueUpToIso
            (limit.isLimit (parallelPair p 0)))) (hl.of_iso e)⟩

/-- The composition factors of an object of finite length: the classes of the quotients of a
Jordan–Hölder series, with multiplicities. They do not depend on the series, by
`HasCompositionFactors.perm`.


-/
def compositionFactors (X : C) : Multiset (SimpleClass C) :=
  ↑(exists_hasCompositionFactors X).choose

/-- The composition factors can be read off any composition series. -/
theorem HasCompositionFactors.compositionFactors_eq {l : List (SimpleClass C)} {X : C}
    (h : HasCompositionFactors l X) : compositionFactors X = ↑l :=
  Multiset.coe_eq_coe.mpr ((exists_hasCompositionFactors X).choose_spec.perm h)

/-- Isomorphic objects have the same composition factors. -/
theorem compositionFactors_congr {X Y : C} (e : X ≅ Y) :
    compositionFactors X = compositionFactors Y :=
  (((exists_hasCompositionFactors Y).choose_spec).of_iso e.symm).compositionFactors_eq

/-- A zero object has no composition factors. -/
theorem compositionFactors_of_isZero {X : C} (h : IsZero X) : compositionFactors X = 0 :=
  HasCompositionFactors.compositionFactors_eq (l := []) h

/-- The only composition factor of a simple object is itself. -/
theorem compositionFactors_simple (X : C) [Simple X] :
    compositionFactors X = {SimpleClass.mk X} :=
  (HasCompositionFactors.singleton X).compositionFactors_eq

/-- Composition factors add up along an epimorphism and its kernel. -/
theorem compositionFactors_of_epi {X Y : C} (p : X ⟶ Y) [Epi p] :
    compositionFactors X = compositionFactors Y + compositionFactors (kernel p) :=
  (HasCompositionFactors.append p (exists_hasCompositionFactors (kernel p)).choose_spec
    (exists_hasCompositionFactors Y).choose_spec).compositionFactors_eq

/-- Composition factors add up along short exact sequences. -/
theorem compositionFactors_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    compositionFactors S.X₂ = compositionFactors S.X₁ + compositionFactors S.X₃ := by
  have := hS.epi_g
  have := hS.mono_f
  let e : S.X₁ ≅ kernel S.g := hS.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)
  rw [compositionFactors_of_epi S.g, add_comm, compositionFactors_congr e]

/-- Composition factors add up along binary direct sums. -/
theorem compositionFactors_biprod (X Y : C) :
    compositionFactors (X ⊞ Y) = compositionFactors X + compositionFactors Y :=
  compositionFactors_shortExact
    (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- Composition factors add up along finite direct sums. -/
theorem compositionFactors_biproduct {J : Type} [Fintype J] (f : J → C) :
    compositionFactors (⨁ f) = ∑ j, compositionFactors (f j) := by
  classical
  revert f
  refine Fintype.induction_empty_option (P := fun J _ => ∀ f : J → C,
    compositionFactors (⨁ f) = ∑ j, compositionFactors (f j)) ?_ ?_ ?_ J
  · intro α β _ e ih f
    let := Fintype.ofEquiv β e.symm
    rw [compositionFactors_congr ((biproduct.whiskerEquiv (f := fun a => f (e a)) (g := f) e
      fun _ => Iso.refl _).symm), ih]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro f
    rw [compositionFactors_of_isZero ((IsZero.iff_id_eq_zero _).mpr
      (biproduct.hom_ext _ _ fun j => j.elim))]
    simp
  · intro α _ ih f
    let e : ⨁ f ≅ f none ⊞ ⨁ fun a => f (some a) :=
      { hom := biprod.lift (biproduct.π f none) (biproduct.lift fun a => biproduct.π f (some a))
        inv := biproduct.lift fun j => match j with
          | none => biprod.fst
          | some a => biprod.snd ≫ biproduct.π (fun a => f (some a)) a
        hom_inv_id := biproduct.hom_ext _ _ fun j => by cases j <;> simp
        inv_hom_id := by ext <;> simp }
    rw [compositionFactors_congr e, compositionFactors_biprod, ih, Fintype.sum_option]

/-- A property of objects of finite length holds everywhere if it holds for zero objects and
passes from the kernel of an epimorphism onto a simple object to its source. -/
theorem induction_simple_quotient {P : C → Prop} (zero : ∀ {Z : C}, IsZero Z → P Z)
    (step : ∀ {X S : C} [Simple S] (p : X ⟶ S) [Epi p], P (kernel p) → P X) (X : C) : P X := by
  obtain ⟨l, hl⟩ := exists_hasCompositionFactors X
  induction l generalizing X with
  | nil => exact zero hl
  | cons s l ih =>
    obtain ⟨q, _, hk⟩ := hl
    exact step q (ih _ hk)

end Canon
