import Canon.Lemmas.RingTheory.CentralQuotientExt.Deformation
import Canon.Lemmas.RingTheory.CentralQuotientExt.Dimension
import Canon.Lemmas.RingTheory.RegularQuotientExt.Iterate
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Projective dimension over a quotient by a central regular family

Let `H` be the quotient of an algebra `A` by members of a central regular family. A module over `H`
which deforms in the direction of each member has no larger projective dimension over `H` than over
`A`. A cyclic module of finite projective dimension over `H` has a projective dimension over `A`
which is larger by at least the number of members.

## Main results

* `CentralRegular.hasProjectiveDimensionLT_of_deformation`
* `CentralRegular.hasProjectiveDimensionLT_of_card`
-/

universe u

open CategoryTheory

namespace IsCentralQuotient

variable {A B : Type u} [Ring A] [Ring B] {π : A →+* B} {f : A} (h : IsCentralQuotient π f)

include h in
/-- A projective module over the quotient has projective dimension at most one over the ring. -/
private theorem hasProjectiveDimensionLT_two (X : ModuleCat.{u} B) [Projective X] :
    HasProjectiveDimensionLT ((ModuleCat.restrictScalars π).obj X) 2 := by
  let M : ModuleCat.{u} A := (ModuleCat.restrictScalars π).obj X
  let F : ModuleCat.{u} A := ModuleCat.of A (M →₀ A)
  have hF : Projective F := ModuleCat.projective_of_categoryTheory_projective F
  let q : F ⟶ M := ModuleCat.ofHom (Y := M) (Finsupp.linearCombination A id)
  have hq : Function.Surjective q := Finsupp.linearCombination_id_surjective A M
  let r : h.reduce.obj F ⟶ X := h.reduceDesc q
  have hepi : Epi r := (ModuleCat.epi_iff_surjective r).2 fun x =>
    ⟨h.mkClass F (hq x).choose, (hq x).choose_spec⟩
  have hr : Retract X (h.reduce.obj F) :=
    ⟨Projective.factorThru (𝟙 X) r, r, Projective.factorThru_comp _ _⟩
  have hS : (ShortComplex.mk (ModuleCat.ofHom (h.smulHom F)) (h.reduceMk F) (by
      ext x
      exact h.mkClass_eq_zero_iff.2 ⟨_, rfl⟩)).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
        fun y => h.mkClass_eq_zero_iff
    · exact (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun x hx =>
        Finsupp.ext fun i => h.regular _ (DFunLike.congr_fun hx i))
    · exact (ModuleCat.epi_iff_surjective _).2 (h.mkClass_surjective F)
  have := hS.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance
  exact (hr.map (ModuleCat.restrictScalars π)).hasProjectiveDimensionLT 2

include h in
/-- A module of finite projective dimension over the quotient has finite projective dimension over
the ring. -/
private theorem hasProjectiveDimensionLT_restrictScalars {X : ModuleCat.{u} B} {m : ℕ}
    (hX : HasProjectiveDimensionLT X (m + 1)) :
    HasProjectiveDimensionLT ((ModuleCat.restrictScalars π).obj X) (m + 2) := by
  induction m generalizing X with
  | zero =>
    have := projective_iff_hasProjectiveDimensionLT_one.2 hX
    exact h.hasProjectiveDimensionLT_two X
  | succ m ih =>
    have hS := X.shortExact_projectiveShortComplex
    have h₂ := h.hasProjectiveDimensionLT_two X.projectiveShortComplex.X₂
    exact (hS.map_of_exact (ModuleCat.restrictScalars π)).hasProjectiveDimensionLT_X₃ (m + 2)
      (ih (hS.hasProjectiveDimensionLT_X₁ (m + 1) inferInstance hX))
      (@hasProjectiveDimensionLT_of_ge _ _ _ _ 2 (m + 3) (by omega) h₂)

end IsCentralQuotient

namespace CentralRegular

variable {k : Type u} [Field k] {A H : Type u} [Ring A] [Algebra k A] [Ring H] [Algebra k H]
  {ι : Type*} [DecidableEq ι] {f : ι → Subalgebra.center k A} {π : A →ₐ[k] H} {s : Finset ι}

omit [DecidableEq ι] in
/-- The case of no member. -/
private theorem hasProjectiveDimensionLT_empty (h : IsQuotientBy f π ∅) {X : ModuleCat.{u} H}
    {n : ℕ} (hX : HasProjectiveDimensionLT ((ModuleCat.restrictScalars π.toRingHom).obj X) n) :
    HasProjectiveDimensionLT X n := by
  have hbij : Function.Bijective π := ⟨(injective_iff_map_eq_zero π).2 fun a ha => by
    simpa [centralSpan] using (h.ker_iff a).1 ha, h.surjective⟩
  have : (ModuleCat.restrictScalars.{u} π.toRingHom).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (RingEquiv.ofBijective π hbij)
  refine .mk fun i hi Y e => ?_
  exact ((ModuleCat.restrictScalars π.toRingHom).mapExt_bijective_of_preservesProjectiveObjects
    X Y i).1 ((Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ n hi).trans
      (Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ n hi).symm)

/-- The quotient by one more member is a central quotient. -/
private theorem isCentralQuotient_insert {i : ι} (hreg : IsRegularFamily f)
    (h : IsQuotientBy f π (insert i s)) (hi : i ∉ s) :
    IsCentralQuotient (lift h (Finset.subset_insert i s)).toRingHom
      (Ideal.Quotient.mk (centralSpan f s) (f i)) := by
  have key (t : Finset ι) (hsub : t ⊆ insert i s) (ht : (insert i s).erase i = t) :
      IsCentralQuotient (lift h hsub).toRingHom (Ideal.Quotient.mk (centralSpan f t) (f i)) := by
    subst ht
    exact isCentralQuotient_lift hreg h (Finset.mem_insert_self i s)
  exact key s _ (Finset.erase_insert hi)

/-- A module over the quotient by some members of the family that deforms in the direction of each
of them has no larger projective dimension there than over the ring. -/
theorem hasProjectiveDimensionLT_of_deformation (hreg : IsRegularFamily f)
    (h : IsQuotientBy f π s) {X : ModuleCat.{u} H}
    (hdef : ∀ i ∈ s, ∃ (Y : ModuleCat.{u} A)
      (j : (ModuleCat.restrictScalars π.toRingHom).obj X ⟶ Y)
      (p : Y ⟶ (ModuleCat.restrictScalars π.toRingHom).obj X), Function.Injective j ∧
      Function.Surjective p ∧ Function.Exact j p ∧ (∀ y : Y, (f i : A) • y = j (p y)) ∧
      ∀ l ∈ s, l ≠ i → ∀ y : Y, (f l : A) • y = 0) {n : ℕ}
    (hX : HasProjectiveDimensionLT ((ModuleCat.restrictScalars π.toRingHom).obj X) (n + 1)) :
    HasProjectiveDimensionLT X (n + 1) := by
  induction s using Finset.induction_on generalizing H with
  | empty => exact hasProjectiveDimensionLT_empty h hX
  | insert a t ha ih =>
    have hts : t ⊆ insert a t := Finset.subset_insert a t
    let ψ := (lift h hts).toRingHom
    have hX' : HasProjectiveDimensionLT ((ModuleCat.restrictScalars ψ).obj X) (n + 1) :=
      ih (π := Ideal.Quotient.mkₐ k (centralSpan f t)) (isQuotientBy_mk t)
        (X := (ModuleCat.restrictScalars ψ).obj X) (fun i hi => by
          obtain ⟨Y, j, p, hj, hp, hjp, hf, hY⟩ := hdef i (hts hi)
          exact ⟨Y, j, p, hj, hp, hjp, hf, fun l hl => hY l (hts hl)⟩) hX
    obtain ⟨Y, j, p, hj, hp, hjp, hf, hY⟩ := hdef a (Finset.mem_insert_self a t)
    have htor : Module.IsTorsionBySet A Y (centralSpan f t) := by
      rintro y ⟨r, hr⟩
      change r • y = 0
      induction hr using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨l, hl, rfl⟩ := hr
        exact hY l (hts hl) (fun e => ha (e ▸ hl)) y
      | zero => exact zero_smul A y
      | add r r' _ _ hr hr' => rw [add_smul, hr, hr', add_zero]
      | smul c r _ hr => rw [smul_assoc, hr, smul_zero]
    let : Module (A ⧸ centralSpan f t) Y := htor.module
    let j' : (ModuleCat.restrictScalars ψ).obj X ⟶ ModuleCat.of (A ⧸ centralSpan f t) Y :=
      ModuleCat.ofHom (X := (ModuleCat.restrictScalars ψ).obj X)
        { toFun := j
          map_add' := map_add j.hom
          map_smul' := fun q x => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
            exact j.hom.map_smul r x }
    let p' : ModuleCat.of (A ⧸ centralSpan f t) Y ⟶ (ModuleCat.restrictScalars ψ).obj X :=
      ModuleCat.ofHom (Y := (ModuleCat.restrictScalars ψ).obj X)
        { toFun := p
          map_add' := map_add p.hom
          map_smul' := fun q y => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
            exact p.hom.map_smul r y }
    exact (isCentralQuotient_insert hreg h ha).hasProjectiveDimensionLT_of_deformation j' p' hj hp
      hjp hf (hasProjectiveDimensionLT_of_ge _ (n + 1) (n + 2) (by omega))

/-- **Length over the quotient by a central regular family**: a cyclic module of finite projective
dimension over the quotient has a projective dimension over the ring that is larger by at least the
number of members. -/
theorem hasProjectiveDimensionLT_of_card (hreg : IsRegularFamily f) (h : IsQuotientBy f π s)
    {X : ModuleCat.{u} H} (g : ModuleCat.of H H ⟶ X) [Epi g] {m : ℕ}
    (hfin : HasProjectiveDimensionLT X m) {n : ℕ}
    (hX : HasProjectiveDimensionLT ((ModuleCat.restrictScalars π.toRingHom).obj X)
      (n + s.card + 1)) :
    HasProjectiveDimensionLT X (n + 1) := by
  induction s using Finset.induction_on generalizing H m n with
  | empty => exact hasProjectiveDimensionLT_empty h hX
  | insert a t ha ih =>
    have hts : t ⊆ insert a t := Finset.subset_insert a t
    let ψ := (lift h hts).toRingHom
    have hψ := isCentralQuotient_insert hreg h ha
    have := epi_ringMap_comp g ψ hψ.surjective
    have hfin' : HasProjectiveDimensionLT ((ModuleCat.restrictScalars ψ).obj X) (m + 2) :=
      hψ.hasProjectiveDimensionLT_restrictScalars (hasProjectiveDimensionLT_of_ge X m _ (by omega))
    rw [Finset.card_insert_of_notMem ha, show n + (t.card + 1) + 1 = n + 1 + t.card + 1 by omega]
      at hX
    exact hψ.hasProjectiveDimensionLT g hfin
      (ih (π := Ideal.Quotient.mkₐ k (centralSpan f t)) (isQuotientBy_mk t)
        (X := (ModuleCat.restrictScalars ψ).obj X)
        (ModuleCat.ringMap ψ ≫ (ModuleCat.restrictScalars ψ).map g) hfin' hX)

end CentralRegular
