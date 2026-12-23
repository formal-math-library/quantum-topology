import Canon.Bridge.Proofs.InfinityCat.IndCompletion.CompactArrows
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ExtendedColimits
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.SatakeTheory.CardinalFilteredColimits

/-!
# Pointwise extensions from compact values are `κ`-continuous

Let `f : C ⟶ S` be fully faithful with `κ`-compact values and let `K` be a map out of its collage
given by colimit cocones at the vertices of `S`.  The arrows from a `κ`-compact object into the
values of a small `κ`-filtered colimit cocone are weakly equivalent to those into the whole cone,
and pointwise left extensions preserve such cocones.  So the restriction of `K` to `S` is
`κ`-continuous.

See more: Lurie, *Higher topos theory*, Lemma 5.3.5.8.

## Main results

* `SatakeTheory.IndCompletion.isWeakEquivalence_vertexFibreMap`
* `SatakeTheory.IndCompletion.isCardinalContinuous_inclBase_comp`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open SSet.arrowsInto InfinityCat
open SSet.mapCollage (IsSource inclBase)
open InfinityCat.KanExtensions (IsExtendedAt)

noncomputable section

namespace SatakeTheory.IndCompletion

variable {κ : Cardinal.{w}} {C P K : SSet.{u}} [SSet.Quasicategory P]

/-- The arrows from a compact value of `j` into a small filtered colimit diagram are weakly
equivalent to those into the cone. -/
theorem isWeakEquivalence_vertexFibreMap (hκ : Cardinal.aleph0 ≤ κ) (j : C ⟶ P)
    (hKs : ∀ n, Small.{w} (K.obj n)) (hK : SSet.IsCardinalFiltered.{w} κ K)
    {k : K ⊗ Δ[1] ⟶ P} {x : P _⦋0⦌} (hk : InfinityCat.IsColimitCocone k x)
    (c : (Δ[0] : SSet.{u}) ⟶ C)
    (hc : SSet.IsCardinalCompact.{w} κ ((c ≫ j).app _ (stdSimplex.obj₀Equiv.symm 0))) :
    Canon.IsWeakEquivalence (vertexFibreMap
      (reindex (j := j) (t := cone.desc k x hk.choose) (cone.base K) rfl) (reindex_src _ _) c) := by
  obtain ⟨c₀, rfl⟩ : ∃ c₀, c = SSet.const c₀ :=
    ⟨SSet.yonedaEquiv c, (SSet.yonedaEquiv.symm_apply_apply c).symm.trans
      (altSliceOver.yonedaEquiv_symm_eq_const _)⟩
  let a : P _⦋0⦌ := j.app _ c₀
  have ha : SSet.IsCardinalCompact.{w} κ a := by
    rwa [SSet.const_comp, SSet.const_app_vertex] at hc
  let t := cone.desc k x hk.choose
  let p : comma (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P) t ⟶ cone K := comma.toProd _ _ ≫ snd _ _
  have hp : leftFibrations p := leftFibrations_comma_const_snd a t
  -- compactness, on the cylinder
  obtain ⟨d, hd, hdx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ k) k x rfl hk.choose
  have hleg := (isWeakEquivalence_legArrows_iff a k d hd).1
    (ha K hKs _ d hK (InfinityCat.IsColimitCocone.sset (by rw [hd, hdx]; exact hk)))
  let f : K ⟶ (Δ[0] : SSet.{u}) ⊗ K := lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K)
  have : IsIso f := ⟨snd _ _, lift_snd _ _,
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [f])⟩
  have hcyl := isWeakEquivalence_pullback_fst_comma_of_iso f a _ hleg
  rw [show f ▷ Δ[1] ≫ snd Δ[0] K ▷ Δ[1] ≫ k = k by
    rw [← comp_whiskerRight_assoc, lift_snd, id_whiskerRight, Category.id_comp]] at hcyl
  obtain ⟨r, hr⟩ := exists_isPullback_comma_snd a t (cone.body K) (cone.body_desc k x hk.choose)
  have hbody : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p (cone.body K)) ι₀) := by
    let z' := comma.toProd (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P) k ≫ snd _ _
    let ψ : pullback (pullback.snd p (cone.body K)) (ι₀ : K ⟶ _) ⟶ pullback z' ι₀ :=
      pullback.map _ _ _ _ hr.isoPullback.inv (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hr.isoPullback_inv_snd.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    have : IsIso ψ := pullback.map_isIso _ _ _ _ _ _ _ _ _
    rw [show pullback.fst (pullback.snd p (cone.body K)) ι₀ =
      ψ ≫ pullback.fst z' ι₀ ≫ hr.isoPullback.hom by
        rw [pullback.lift_fst_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      (hcyl.comp (HigherCat.isWeakEquivalence_of_isIso _))
  have hKc : HigherCat.IsWeakEquivalence (toUnit K) := by
    have h := CobordismProgram.isWeakEquivalence_of_sSet
      (isContractible_of_finite_nullhomotopic (hK.exists_homotopy_const hκ))
    rw [toUnit_unique (toUnit K) (stdSimplex.isTerminalObj₀.from K ≫ toUnit _)]
    exact h.comp Eventual.isWeakEquivalence_toUnit_point
  obtain ⟨k₀⟩ := hK.nonempty_vertex hκ
  have hbase := cone.isWeakEquivalence_base hp hKc k₀ hbody
  obtain ⟨e, he⟩ := exists_iso_comma j t c₀
  have sq : IsPullback (pullback.fst p (cone.base K) ≫ e.hom) (pullback.snd p (cone.base K))
      (fibreTgt j t (SSet.const c₀)) (cone.base K) :=
    (IsPullback.of_hasPullback p (cone.base K)).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp [he, p, a]) (by simp)
  let i := (isPullback_vertexFibreMap j t (cone.base K) c₀).isoIsPullback _ _ sq
  rw [HigherCat.Bridge.isWeakEquivalence_iff,
    show vertexFibreMap (reindex (j := j) (t := t) (cone.base K) rfl) (reindex_src _ _)
        (SSet.const c₀) = i.hom ≫ pullback.fst p (cone.base K) ≫ e.hom from
      ((isPullback_vertexFibreMap j t (cone.base K) c₀).isoIsPullback_hom_fst _ _ sq).symm]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (hbase.comp (HigherCat.isWeakEquivalence_of_isIso _))

variable {S D : SSet.{u}} [SSet.Quasicategory C] [SSet.Quasicategory S] [SSet.Quasicategory D]

/-- The restriction to the base of a map out of the collage of a fully faithful functor with
`κ`-compact values, given by colimit cocones at the vertices of the base, is `κ`-continuous. -/
theorem isCardinalContinuous_inclBase_comp (hκ : Cardinal.aleph0 ≤ κ) {f : C ⟶ S}
    (hf : InfinityCat.IsFullyFaithful f) (hc : ∀ x, SSet.IsCardinalCompact.{w} κ (f.app _ x))
    (G : SSet.mapCollage f ⟶ D)
    (hG : ∀ d, IsExtendedAt (IsSource f) G ((inclBase f).app _ d)) :
    IsCardinalContinuous κ (inclBase f ≫ G) := by
  intro L hL p c hL' hcol
  refine (mapsToColimit_iff_isColimitCocone _ c).2 (isColimitCocone_iff_isColimitCylinder.2 ?_)
  refine SSet.isColimitCylinder_comp_of_pointwise f (inclBase f ≫ G) (ι₁_coconeCylinder c)
    (KanExtensions.isColimitCylinder_cyl_comp_inclBase hf G hG _)
    (fun v ↦ KanExtensions.isColimitCylinder_cyl_comp_inclBase hf G hG _) (fun s ↦ ?_)
  exact isWeakEquivalence_vertexFibreMap hκ f hL hL' (x := coconeApex c)
    (isColimitCocone_of_sset hcol) s (hc _)

end SatakeTheory.IndCompletion

end
