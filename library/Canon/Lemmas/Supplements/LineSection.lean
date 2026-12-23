/-
Elements of the determinant lines of surfaces with finitely many marked points.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.AbsoluteLine
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Degree
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.FiniteResolution
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Powers

/-!
# Orientations as elements of determinant lines

An orientation of the cohomology of a space `S` relative to a finite set `A` of closed points gives
a generator of the determinant line of the pair, by the exact sequence of the pair.

## Main definitions

* `Supplements.lineSection`: the generator.

## Main results

* `Supplements.pull_lineSection`: maps that are bijective on cohomology respect it.
* `Supplements.eulerChar_of_finite`: the Euler characteristic of a resolution.
-/

open Set Function Module AlgebraicTopology DetCohomology StatementNotions.OpenModuli

universe u v

noncomputable section

namespace Supplements

section Discrete

variable {W : Type u} [TopologicalSpace W] [DiscreteTopology W]

/-- The paths of a discrete space are constant, so its cocycles vanish. -/
instance {C : Set W} : Subsingleton (relCocycles C) := by
  refine subsingleton_of_forall_eq 0 fun c => Subtype.ext (funext fun x => funext fun y =>
    funext fun p => ?_)
  have hp : ∀ t, p t = x := fun t =>
    (PreconnectedSpace.constant inferInstance p.continuous (y := 0)).trans p.source
  obtain rfl : x = y := (hp 1).symm.trans p.target
  obtain rfl : p = Path.refl x := Path.ext (funext hp)
  exact c.2.refl x

/-- A discrete space has no cohomology in degree `1`. -/
instance {C : Set W} : Subsingleton (relativeCohomology ℤ W ℤ C 1) :=
  (relH1Equiv C).toEquiv.subsingleton

variable (W) in
/-- The cohomology of a discrete space in degree `0` consists of all functions. -/
def h0EquivFun : relativeCohomology ℤ W ℤ ∅ 0 ≃ₗ[ℤ] (W → ℤ) :=
  (relH0Equiv ∅).trans
    { toFun f := f.1.1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun f := ⟨⟨f, fun _ h => h.elim⟩, Subsingleton.elim _ _⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The cochains of a finite discrete space have a free resolution. -/
theorem nonempty_res_of_discrete [Finite W] {C : Set W} : Nonempty (Res (relCoboundary C)) := by
  have : IsAddTorsionFree (relFunctions C) :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.1 inferInstance
  exact nonempty_res_of_finite

end Discrete

variable {S T : Type u} [TopologicalSpace S] [T1Space S] [TopologicalSpace T] [T1Space T]
  {A : Set S} {B : Set T} (K : Type v) [CommRing K] (d : ℤ)

/-- The determinant line of a space with finitely many marked points is the line of its cohomology
relative to them. -/
theorem exists_relativeEquiv_of_finite (hA : A.Finite) (hr : Nonempty (Res (relCoboundary A))) :
    ∃ e : surfaceLine K d A ≃ₗ[K] pairLine K d A,
      ∀ s t, surfaceLine.IsRelative s t ↔ e s = t := by
  obtain ⟨Y, _, j, rfl⟩ : ∃ (Y : Type u) (_ : TopologicalSpace Y) (j : C(Y, S)),
      A = ∅ ∪ range j :=
    ⟨A, inferInstance, ⟨Subtype.val, continuous_subtype_val⟩, by simp⟩
  have := hA.to_subtype
  have h : IsShortExact (tripleLeft ∅ j) (tripleRight ∅ j) :=
    isShortExact_triple_of_surjective (fun m => ⟨⟨extend Subtype.val m.1 0, fun _ h => h.elim⟩,
      Subtype.ext (funext fun x => Subtype.val_injective.extend_apply _ _ x)⟩)
        fun c => ⟨0, Subsingleton.elim _ _⟩
  exact exists_relativeEquiv_of_isShortExact K d h (Orientation.nonempty_of_res hr.some).some
    (Orientation.nonempty_of_res nonempty_res_of_discrete.some).some (.empty _)

/-- The element of the `d`-th power of the line `det (H⁰(S) ⊕ H⁰(A)) ⊗ (det H¹(S))⁻¹` that an
orientation of the cohomology of `S` relative to the finite set `A` gives. -/
def lineSection (hA : A.Finite) (o : Orientation (relCoboundary A)) : surfaceLine K d A :=
  (exists_relativeEquiv_of_finite K d hA o.nonempty_res).choose.symm (o.toPair.power K d)

variable {K d}

/-- It corresponds to the power of the orientation in the line of relative cohomology. -/
theorem isRelative_iff_eq_lineSection (hA : A.Finite) {o : Orientation (relCoboundary A)}
    {s : surfaceLine K d A} :
    surfaceLine.IsRelative s (o.toPair.power K d) ↔ s = lineSection K d hA o :=
  ((exists_relativeEquiv_of_finite K d hA o.nonempty_res).choose_spec s _).trans
    (LinearEquiv.eq_symm_apply _).symm

variable (K d)

/-- The opposite orientation gives the element times `(-1) ^ d`. -/
theorem lineSection_neg (hA : A.Finite) (o : Orientation (relCoboundary A)) :
    lineSection K d hA (-o) = ((d.negOnePow : ℤ) : K) • lineSection K d hA o := by
  rw [lineSection, Orientation.toPair_neg, PairOrientation.power_neg, map_smul]
  rfl

/-- An orientation gives a generator. -/
theorem bijective_smul_lineSection (hA : A.Finite) (o : Orientation (relCoboundary A)) :
    Bijective fun r : K => r • lineSection K d hA o := by
  obtain ⟨_, _, ⟨b⟩, ⟨c⟩⟩ := o.nonempty_res.elim exists_bases
  let e := (exists_relativeEquiv_of_finite K d hA o.nonempty_res).choose
  have he : ∀ r : K, r • lineSection K d hA o = e.symm (r • o.toPair.power K d) :=
    fun r => (map_smul e.symm r _).symm
  refine ⟨fun r r' h => PairOrientation.eq_of_smul_power_eq (o := o.toPair) (d := d)
    (e.symm.injective ((he r).symm.trans (h.trans (he r')))) b c, fun s => ⟨_, (he _).trans
      ((LinearEquiv.symm_apply_eq _).2 (o.toPair.eq_smul_power (e s) b c).symm)⟩⟩

/-- Maps that are bijective on cohomology respect these elements. -/
theorem pull_lineSection (hA : A.Finite) (hB : B.Finite) {f : C(S, T)} {h : MapsTo f A B}
    (hf : IsLineIso f h) (hq : (relRestrict f h).IsQuis) (o : Orientation (relCoboundary B)) :
    surfaceLine.pull f h hf (lineSection K d hB o) = lineSection K d hA (o.map hq) := by
  refine (isRelative_iff_eq_lineSection hA).1 ?_
  rw [← Orientation.pull_toPair (bijective_map_of_isQuis hq) hq]
  exact ((isRelative_iff_eq_lineSection hB).2 rfl).pull hf (bijective_map_of_isQuis hq)

/-- The Euler characteristic of a resolution. -/
theorem eulerChar_of_finite (hA : A.Finite) (a : Res (relCoboundary A)) :
    (finrank ℤ (relativeCohomology ℤ S ℤ ∅ 0) - finrank ℤ (relativeCohomology ℤ S ℤ ∅ 1) -
      A.ncard : ℤ) = a.1.cx.rk₀ - a.1.cx.rk₁ := by
  obtain ⟨e, he⟩ := exists_relativeEquiv_of_finite ℤ 0 hA ⟨a⟩
  obtain ⟨p, q, r, u, x, x', y, z, z', -⟩ := (he 0 _).2 rfl
  have := hA.to_subtype
  have := Fintype.ofFinite A
  have hk := (h0EquivFun A).finrank_eq
  rw [finrank_eq_card_basis y, finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card (α := A),
    Nat.card_coe_set_eq] at hk
  rw [← eulerChar_eq_of_res, eulerChar, ← (relH0Equiv A).finrank_eq, ← (relH1Equiv A).finrank_eq,
    finrank_eq_card_basis x, finrank_eq_card_basis x', finrank_eq_card_basis z,
    finrank_eq_card_basis z', ← hk]
  simp only [Fintype.card_fin]
  push_cast
  ring

omit [T1Space S] [T1Space T]

/-- A homeomorphism of pairs is bijective on the cohomology of the pair. -/
theorem isQuis_homeomorph (f : S ≃ₜ T) (h : f '' A = B) :
    (relRestrict (f : C(S, T)) (mapsTo_iff_image_subset.2 h.le)).IsQuis :=
  isQuis_relRestrict (f := (f : C(S, T))) f.isOpenEmbedding f.surjective fun x => by
    rw [← h]
    exact f.injective.mem_set_image.symm

/-- A homeomorphism of pairs is bijective on the groups in the lines. -/
theorem isLineIso_homeomorph (f : S ≃ₜ T) (h : f '' A = B) :
    IsLineIso (f : C(S, T)) (mapsTo_iff_image_subset.2 h.le) := by
  refine ⟨bijective_map_of_isQuis (isQuis_homeomorph (A := ∅) f (image_empty f)), ?_⟩
  subst h
  exact bijective_map_of_isQuis (isQuis_homeomorph (A := ∅) (f.image A) (image_empty _)) 0 two_pos

end Supplements
