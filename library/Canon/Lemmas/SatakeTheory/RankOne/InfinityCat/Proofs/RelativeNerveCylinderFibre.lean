import Canon.Lemmas.InfinityCat.CylinderEndFibre
import Canon.Lemmas.InfinityCat.RelativeNerveReindex
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Proofs.RelativeNerveSectionsEquivalence

/-!
# The fibre of restriction to the end of a cylinder of strict diagrams

Let `ρ : J ⥤ I` retract two functors `π₀, π₁ : I ⥤ J` that are the ends of a cylinder `q`, and let
`η : P ⟶ ρ ⋙ P₁` be a levelwise Kan fibration of diagrams of Kan complexes, an equivalence at the
end.  Over a section of a kernel `G` of `η` at the start, the sections of `P` over the cylinder
with a given end form a connected space as soon as the sections of `G` are connected.

## Main results

* `InfinityCat.RelativeNerve.reindex_nerveMapNat`
* `InfinityCat.RelativeNerve.isWeakEquivalence_postcomp_reindex`
* `InfinityCat.RelativeNerve.subsingleton_π₀_fibre_kernel`
* `InfinityCat.RelativeNerve.subsingleton_π₀_fibre_cylinder_end`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen InfinityCat.Monadicity

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.mapOver

open _root_.InfinityCat.mapOver

/-- Over a constant cylinder restriction to the end is a weak equivalence. -/
theorem isWeakEquivalence_precomp_constantCylinder {A C Y : SSet.{u}} {r : Y ⟶ C}
    (hr : leftFibrations r) {b : A ⟶ C} {p : A ⊗ Δ[1] ⟶ C} (hp : fst A Δ[1] ≫ b = p) :
    HigherCat.IsWeakEquivalence (precomp ι₁ (rfl : ι₁ ≫ p = _) r) := by
  subst hp
  have : Mono (ι₀ : A ⟶ A ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₀_fst _)
  have h₀ : ι₀ ≫ fst A Δ[1] ≫ b = b := ι₀_fst_assoc _ _
  have h₁ : ι₁ ≫ fst A Δ[1] ≫ b = b := ι₁_fst_assoc _ _
  have hι₀ := hr.isWeakEquivalence_precomp ι₀ (InfinityCat.leftAnodyne_ι₀ A) h₀
  let c := precomp (fst A Δ[1]) (rfl : fst A Δ[1] ≫ b = _) r
  have hc₀ : c ≫ precomp ι₀ h₀ r = 𝟙 _ := by
    rw [SSet.ArrowRetraction.precomp_comp]
    exact SSet.ArrowRetraction.precomp_id r _ _ (ι₀_fst _)
  have hc : HigherCat.IsWeakEquivalence c :=
    hι₀.of_comp_right (hc₀ ▸ HigherCat.isWeakEquivalence_id _)
  have hc₁ : c ≫ precomp ι₁ h₁ r = 𝟙 _ := by
    rw [SSet.ArrowRetraction.precomp_comp]
    exact SSet.ArrowRetraction.precomp_id r _ _ (ι₁_fst _)
  have hι₁ : HigherCat.IsWeakEquivalence (precomp ι₁ h₁ r) :=
    hc.of_comp_left (hc₁ ▸ HigherCat.isWeakEquivalence_id _)
  convert hι₁ using 1 <;> first | rw [h₁] | rfl

end SatakeTheory.RankOne.InfinityCat.mapOver

namespace SatakeTheory.RankOne.InfinityCat.RelativeNerve

open _root_.InfinityCat _root_.InfinityCat.RelativeNerve
open Export (relativeNerve)

variable {I J : Type u} [SmallCategory I] [SmallCategory J] {P Q : J ⥤ SSet.{u}} (π : I ⥤ J)

/-- The map to the restricted relative nerve is natural in the diagram. -/
theorem reindex_nerveMapNat (η : P ⟶ Q) :
    reindex π P ≫ nerveMapNat η = nerveMapNat (Functor.whiskerLeft π η) ≫ reindex π Q := by
  have hP : reindex π P ≫ Export.relativeNerve.proj P =
      Export.relativeNerve.proj (π ⋙ P) ≫ nerveMap π := reindex_proj π P
  have hη : (nerveMapNat (Functor.whiskerLeft π η) ≫ reindex π Q) ≫ Export.relativeNerve.proj Q =
      Export.relativeNerve.proj (π ⋙ P) ≫ nerveMap π := by
    rw [Category.assoc, reindex_proj, nerveMapNat_proj_assoc]
  refine Monadicity.hom_ext (b := Export.relativeNerve.proj (π ⋙ P) ≫ nerveMap π)
    (by rw [Category.assoc, nerveMapNat_proj, hP]) hη fun k a => ?_
  refine (Family.ofHom_nerveMapNat η (reindex π P) hP k a).trans ?_
  refine Eq.trans ?_ (ofHom_comp_reindex π Q (nerveMapNat (Functor.whiskerLeft π η))
    (nerveMapNat_proj _) hη k a).symm
  refine Eq.trans ?_ ((family_val_congr (Category.id_comp (nerveMapNat _)).symm
    (nerveMapNat_proj _) (by rw [Category.id_comp, nerveMapNat_proj]) a).trans
    (Family.ofHom_nerveMapNat (Functor.whiskerLeft π η) (𝟙 _) (Category.id_comp _) k a)).symm
  refine congrArg ((η.app _).app (op k)) ?_
  exact (family_val_congr (Category.id_comp (reindex π P)).symm hP
    (by rw [Category.id_comp, hP]) a).trans
      (ofHom_comp_reindex π P (𝟙 _) (Category.id_comp _) _ k a)

/-- Composition with a map of diagrams that is levelwise a weak equivalence along `π` is one on
maps over the nerve of `π`. -/
theorem isWeakEquivalence_postcomp_reindex (η : P ⟶ Q) (hP : ∀ i, KanComplex (P.obj i))
    (hQ : ∀ i, KanComplex (Q.obj i))
    (h : ∀ i, HigherCat.IsWeakEquivalence (η.app (π.obj i)))
    {L : SSet.{u}} (v : L ⟶ nerve I) {b : L ⟶ nerve J} (hb : v ≫ nerveMap π = b) :
    HigherCat.IsWeakEquivalence (mapOver.postcomp b (nerveMapNat η) (nerveMapNat_proj η)) := by
  subst hb
  let eP := mapOverIsoOfIsPullback (isPullback_reindex π P) v
  let eQ := mapOverIsoOfIsPullback (isPullback_reindex π Q) v
  have hn : eP.hom ≫ mapOver.postcomp _ (nerveMapNat η) (nerveMapNat_proj η) =
      mapOver.postcomp v (nerveMapNat (Functor.whiskerLeft π η)) (nerveMapNat_proj _) ≫
        eQ.hom := by
    apply mapOver.hom_ext
    simp only [eP, eQ, mapOverIsoOfIsPullback, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_curry_ev, mapOver.whiskerLeft_postcomp_ev]
    rw [reassoc_of% (mapOver.whiskerLeft_postcomp_ev v (nerveMapNat (Functor.whiskerLeft π η))
        (nerveMapNat_proj _)), ← reindex_nerveMapNat, ← Category.assoc,
      mapOver.whiskerLeft_curry_ev, Category.assoc]
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso eP.hom) ?_
  rw [hn]
  exact (Monadicity.isWeakEquivalence_postcomp_nerveMapNat (α := Functor.whiskerLeft π η)
    (fun i => hP _) (fun i => hQ _) h v).comp (HigherCat.isWeakEquivalence_of_isIso eQ.hom)

variable (η : P ⟶ Q) {G : I ⥤ SSet.{u}} (α : G ⟶ π ⋙ P)
  (hker : ∀ i n (x : (P.obj (π.obj i)).obj n) (g : (G.obj i).obj n),
    (η.app (π.obj i)).app n x = (η.app (π.obj i)).app n ((α.app i).app n g) →
      ∃ g', (α.app i).app n g' = x)
  (hconst : ∀ i n (g g' : (G.obj i).obj n),
    (η.app (π.obj i)).app n ((α.app i).app n g) = (η.app (π.obj i)).app n ((α.app i).app n g'))
  (hα : ∀ i n, Function.Injective ((α.app i).app n))
  (g : nerve I ⟶ relativeNerve G) (hg : g ≫ Export.relativeNerve.proj G = 𝟙 _)
  (hG : ∀ a : (∂Δ[1] : SSet.{u}) ⟶ mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj G),
    ∃ τ, ∂Δ[1].ι ≫ τ = a)

include hker hconst hα hg hG in
/-- **The fibre over a section of the kernel is connected** when the sections of the kernel are. -/
theorem subsingleton_π₀_fibre_kernel {b : nerve I ⟶ nerve J} (hb : b = nerveMap π)
    (y : Δ[0] ⟶ mapOver b (Export.relativeNerve.proj Q))
    (hy : (nerve I ◁ y) ≫ mapOver.ev _ _ =
      fst _ _ ≫ g ≫ nerveMapNat α ≫ reindex π P ≫ nerveMapNat η) :
    Subsingleton (π₀ (pullback (mapOver.postcomp b (nerveMapNat η) (nerveMapNat_proj η)) y)) := by
  subst hb
  let D := mapOver.postcomp (nerveMap π) (nerveMapNat η) (nerveMapNat_proj η)
  let qG := Export.relativeNerve.proj G
  have hC : (mapOver.ev (𝟙 (nerve I)) qG ≫ nerveMapNat α ≫ reindex π P) ≫
      Export.relativeNerve.proj P = fst _ _ ≫ nerveMap π := by
    simp only [Category.assoc, reindex_proj, nerveMapNat_proj_assoc]
    rw [← Category.assoc, mapOver.ev_comp, Category.comp_id]
  let C := mapOver.curry (nerveMap π) (Export.relativeNerve.proj P) _ hC
  have hCD : C ≫ D = stdSimplex.isTerminalObj₀.from _ ≫ y := by
    apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_postcomp_ev,
      ← Category.assoc, mapOver.whiskerLeft_curry_ev, MonoidalCategory.whiskerLeft_comp,
      Category.assoc (nerve I ◁ _), hy, whiskerLeft_fst_assoc]
    simp only [Category.assoc, reindex_nerveMapNat]
    simp only [← Category.assoc]
    refine congrArg (· ≫ reindex π Q) ?_
    simp only [Category.assoc]
    exact comp_nerveMapNat_nerveMapNat_eq α (Functor.whiskerLeft π η) hconst
      (mapOver.ev_comp (𝟙 (nerve I)) qG) (by rw [Category.assoc, hg])
  let L := pullback.lift C (stdSimplex.isTerminalObj₀.from _) hCD
  have hL : ∀ v : (pullback D y) _⦋0⦌, ∃ w, L.app _ w = v := fun v => by
    let z := SSet.yonedaEquiv.symm v
    let s := (nerve I ◁ (z ≫ pullback.fst D y)) ≫ mapOver.ev _ _
    have hs : s ≫ Export.relativeNerve.proj P = fst _ _ ≫ nerveMap π := by
      simp only [s, Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
    let s' := (isPullback_reindex π P).lift s (fst _ _) hs
    have hzy : z ≫ pullback.fst D y ≫ D = y := by
      rw [pullback.condition, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (z ≫ pullback.snd D y) (𝟙 _), Category.id_comp]
    have hsη : s ≫ nerveMapNat η =
        fst _ _ ≫ g ≫ nerveMapNat α ≫ reindex π P ≫ nerveMapNat η := by
      rw [← hy, ← hzy]
      simp only [s, D, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        mapOver.whiskerLeft_postcomp_ev]
    obtain ⟨g', hg', hg'p⟩ := exists_comp_nerveMapNat α (Functor.whiskerLeft π η) hker hα
      (s := s') (g := fst (nerve I) Δ[0] ≫ g) ((isPullback_reindex π P).lift_snd _ _ _)
      (by rw [Category.assoc, hg, Category.comp_id]) (by
        refine (isPullback_reindex π Q).hom_ext ?_ ?_
        · simp only [Category.assoc, ← reindex_nerveMapNat]
          rw [← Category.assoc, IsPullback.lift_fst]
          exact hsη
        · simp only [Category.assoc, nerveMapNat_proj]
          rw [IsPullback.lift_snd, hg, Category.comp_id])
    let m := mapOver.curry (𝟙 (nerve I)) qG g' (by rw [hg'p, Category.comp_id])
    refine ⟨SSet.yonedaEquiv m, ?_⟩
    have hm : m ≫ L = z := by
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, pullback.lift_fst]
      apply mapOver.hom_ext
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
        ← Category.assoc, mapOver.whiskerLeft_curry_ev, ← Category.assoc, hg']
      exact (isPullback_reindex π P).lift_fst _ _ _
    rw [← SSet.yonedaEquiv_comp, hm, Equiv.apply_symm_apply]
  refine ⟨fun a a' => ?_⟩
  induction a with | mk v => ?_
  induction a' with | mk v' => ?_
  obtain ⟨w, rfl⟩ := hL v
  obtain ⟨w', rfl⟩ := hL v'
  obtain ⟨e, rfl, rfl⟩ : ∃ e : (∂Δ[1] : SSet.{u}) ⟶ _,
      e.app _ (boundaryVertex 0 0) = w ∧ e.app _ (boundaryVertex 0 1) = w' :=
    exists_boundary_one w w'
  obtain ⟨E⟩ := (boundary_one_extension_iff e).1 (hG e)
  exact SSet.π₀.sound (E.map L)

end SatakeTheory.RankOne.InfinityCat.RelativeNerve

namespace SatakeTheory.RankOne.InfinityCat.RelativeNerve

open _root_.InfinityCat _root_.InfinityCat.RelativeNerve
open Export (relativeNerve)

variable {I J : Type u} [SmallCategory I] [SmallCategory J] {P : J ⥤ SSet.{u}}
  {P₁ : I ⥤ SSet.{u}} (ρ : J ⥤ I) (η : P ⟶ ρ ⋙ P₁) (π₀' π₁' : I ⥤ J)
  {q : nerve I ⊗ Δ[1] ⟶ nerve J} (hq₀ : ι₀ ≫ q = nerveMap π₀') (hq₁ : ι₁ ≫ q = nerveMap π₁')
  (hρ : q ≫ nerveMap ρ = fst _ _)
  (hP : ∀ j, KanComplex (P.obj j)) (hP₁ : ∀ i, KanComplex (P₁.obj i))
  (hη : ∀ j, Fibration (η.app j))
  (hend : ∀ i, HigherCat.IsWeakEquivalence (η.app (π₁'.obj i)))
  {G : I ⥤ SSet.{u}} (α : G ⟶ π₀' ⋙ P)
  (hker : ∀ i n (x : (P.obj (π₀'.obj i)).obj n) (g : (G.obj i).obj n),
    (η.app (π₀'.obj i)).app n x = (η.app (π₀'.obj i)).app n ((α.app i).app n g) →
      ∃ g', (α.app i).app n g' = x)
  (hconst : ∀ i n (g g' : (G.obj i).obj n),
    (η.app (π₀'.obj i)).app n ((α.app i).app n g) = (η.app (π₀'.obj i)).app n ((α.app i).app n g'))
  (hα : ∀ i n, Function.Injective ((α.app i).app n))
  (g : nerve I ⟶ relativeNerve G) (hg : g ≫ Export.relativeNerve.proj G = 𝟙 _)
  (hG : ∀ a : (∂Δ[1] : SSet.{u}) ⟶ mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj G),
    ∃ τ, ∂Δ[1].ι ≫ τ = a)

include hq₀ hq₁ hρ hP hP₁ hη hend hker hconst hα hg hG in
/-- **The fibre of restriction to the end of the cylinder is connected** at the sections whose
image in `P₁` is that of the kernel. -/
theorem subsingleton_π₀_fibre_cylinder_end
    (x : Δ[0] ⟶ mapOver (ι₁ ≫ q) (Export.relativeNerve.proj P))
    (hx : (nerve I ◁ x) ≫ mapOver.ev _ _ ≫ nerveMapNat η ≫ reindex ρ P₁ =
      fst _ _ ≫ g ≫ nerveMapNat α ≫ reindex π₀' P ≫ nerveMapNat η ≫ reindex ρ P₁) :
    Subsingleton (π₀ (pullback
      (mapOver.precomp ι₁ (rfl : ι₁ ≫ q = _) (Export.relativeNerve.proj P)) x)) := by
  let qY := Export.relativeNerve.proj (ρ ⋙ P₁)
  let sq := isPullback_reindex ρ P₁
  let j := g ≫ nerveMapNat α ≫ reindex π₀' P ≫ nerveMapNat η ≫ reindex ρ P₁
  have hh₀ : nerveMap π₀' ≫ nerveMap ρ = 𝟙 _ := by
    rw [← hq₀, Category.assoc, hρ, ι₀_fst]
  have hj : j ≫ Export.relativeNerve.proj P₁ = 𝟙 _ := by
    simp only [j, Category.assoc, reindex_proj, nerveMapNat_proj_assoc]
    rw [← Category.assoc (reindex π₀' P), reindex_proj, Category.assoc, nerveMapNat_proj_assoc,
      ← Category.assoc g, hg, Category.id_comp]
    exact hh₀
  let Ψ : nerve I ⊗ Δ[1] ⟶ relativeNerve (ρ ⋙ P₁) :=
    sq.lift (fst _ _ ≫ j) q (by rw [Category.assoc, hj, Category.comp_id, hρ])
  have hΨ : Ψ ≫ qY = q := sq.lift_snd _ _ _
  let w := mapOver.curry q qY (fst _ Δ[0] ≫ Ψ) (by rw [Category.assoc, hΨ])
  have hY : HigherCat.IsWeakEquivalence (mapOver.precomp ι₁ (rfl : ι₁ ≫ q = _) qY) := by
    have h := mapOver.isWeakEquivalence_precomp_constantCylinder
      (r := Export.relativeNerve.proj P₁) (leftFibrations_proj P₁ hP₁)
      (p := q ≫ nerveMap ρ) (b := 𝟙 _) (by rw [Category.comp_id, hρ])
    refine (HigherCat.isWeakEquivalence_of_isIso
      (mapOverIsoOfIsPullback sq (ι₁ ≫ q)).hom).of_comp_right ?_
    rw [mapOverIsoOfIsPullback_precomp sq ι₁ (rfl : ι₁ ≫ q = _)]
    refine (HigherCat.isWeakEquivalence_of_isIso (mapOverIsoOfIsPullback sq q).hom).comp ?_
    convert h using 1 <;> first | simp only [Category.assoc] | rfl
  refine mapOver.subsingleton_π₀_fibre_end (nerveMapNat η) (nerveMapNat_proj η) q
    (leftFibrations_proj P hP) (leftFibrations_proj _ fun j => hP₁ _)
    (leftFibrations_nerveMapNat η hη) hY
    (isWeakEquivalence_postcomp_reindex π₁' η hP (fun j => hP₁ _) hend (𝟙 _)
      (by rw [Category.id_comp, hq₁])) w ?_ x ?_
  · refine subsingleton_π₀_fibre_kernel π₀' η α hker hconst hα g hg hG hq₀ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, whiskerRight_fst_assoc]
    refine congrArg (fst _ _ ≫ ·) (sq.hom_ext ?_ ?_)
    · rw [Category.assoc, sq.lift_fst, ι₀_fst_assoc]
      simp only [j, Category.assoc]
    · rw [Category.assoc, hΨ, hq₀]
      simp only [Category.assoc, nerveMapNat_proj, reindex_proj, nerveMapNat_proj_assoc]
      rw [← Category.assoc, hg, Category.id_comp]
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_postcomp_ev,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, whiskerRight_fst_assoc]
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, sq.lift_fst,
        ι₁_fst_assoc]
      exact hx
    · simp only [Category.assoc, hΨ, qY, nerveMapNat_proj, mapOver.ev_comp,
        whiskerLeft_fst_assoc]

end SatakeTheory.RankOne.InfinityCat.RelativeNerve

end
