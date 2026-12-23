import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.LiftedPoints
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SmoothDetection

/-!
# Crystals are seen at fields if points have models of finite type

Let the points of a prestack in groupoids come, smooth locally, from points over algebras of finite
type. Then a crystal is zero if every point over a field has an extension under which it vanishes.

## Main results

* `MainEquivalence.isSeenAtFields_of_models`: the criterion.
-/

universe u

open CategoryTheory Limits Opposite DerivedGeometry LanglandsSpectral SatakeTheory.OneLabel
open SatakeTheory (HoCrystals)
open SatakeTheory.MainEquivalence (exists_common_field exists_hom_of_map reached_pointsTo)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}

/-- **Crystals are seen at fields** if points come, smooth locally, from points over algebras of
finite type. -/
theorem isSeenAtFields_of_models (hP : HoldsSmoothLocally fun b : P.obj =>
    ∃ x : P.obj, Algebra.FiniteType k (P.p.obj x) ∧ Nonempty (x ⟶ b)) : IsSeenAtFields P := by
  intro C hC
  suffices key : ∀ x : P.obj, Algebra.FiniteType k (P.p.obj x) →
      IsZero ((crystalPullback (pointsTo x)).obj C) from
    (LanglandsTheory.isZero_iff_forall_homologyVanishes _).2 fun y n a =>
      forall_homologyVanishes_of_smooth_locally (𝟙 _) C.as.as y (fun z _ _ p => by
        obtain ⟨b, m, ⟨x, hx, ⟨f⟩⟩, hm, hp⟩ := hP z p
        exact ⟨b, m, hm, hp, fun y' ⟨g⟩ n a => zeroOver_reached (key x hx) y'
          (reached_pointsTo (f ≫ g)) n a⟩) n a
  intro x _
  refine isZero_of_zeroOver (G := coyoneda.obj (op (P.p.obj x))) (fun A _ b => ?_)
    (V := {c | ∃ b, ZeroOver {c | Nonempty (b ⟶ c)} C ∧ Nonempty (b ⟶ pointLift x c)})
    (fun b q => ?_) fun y ⟨b, hb, hy⟩ n => ?_
  · exact ⟨⟨b.hom.range, (Subalgebra.fg_iff_finiteType _).2
      (.of_surjective _ b.hom.rangeRestrict_surjective)⟩, CommAlgCat.ofHom b.hom.rangeRestrict, rfl⟩
  · obtain ⟨b, l, -, hl⟩ := SatakeTheory.Tori.holdsSmoothLocally_true b q
    refine ⟨b, l, ⟨b.2, fun L _ _ w => ?_⟩, hl⟩
    obtain ⟨a, m, ha, i, hm⟩ := exists_hom_of_map (a := x)
      (P := fun {R} g => IsField R ∧ ∃ i : R →ₐ[k] L, i.comp g.hom = w.hom)
      (g := w) ⟨Field.toIsField L, AlgHom.id k L, rfl⟩
    obtain ⟨b₁, hb₁, ⟨n⟩, hC₁⟩ := hC a ha
    let := ha.toField
    let := hb₁.toField
    obtain ⟨L', _, _, g, r, hr⟩ := exists_common_field (i := i) i.toRingHom.injective
      (j := (P.p.map n).hom) (P.p.map n).hom.toRingHom.injective
    have e : P.p.map (m ≫ n) ≫ CommAlgCat.ofHom r = w ≫ CommAlgCat.ofHom g := by
      ext z
      rw [P.p.map_comp]
      exact (AlgHom.congr_fun hr _).symm.trans (congrArg g (AlgHom.congr_fun hm z))
    refine ⟨L', inferInstance, inferInstance, g,
      fun c f ι hc => ⟨b₁, mem_zeroCrystals_iff.1 hC₁, ?_⟩⟩
    have hc' : c.2 = (P.p.map (m ≫ n) ≫ CommAlgCat.ofHom r) ≫ ι :=
      f.2.symm.trans (hc.trans (congrArg (· ≫ ι) e.symm))
    obtain ⟨θ, -, -⟩ := P.exists_factor (m ≫ n) (pointLiftHom x c)
      (CommAlgCat.ofHom r ≫ ι ≫ eqToHom (obj_pointLift x c).symm)
      ((map_pointLiftHom x c).trans (congrArg (· ≫ eqToHom _) hc'))
    exact ⟨θ⟩
  · refine (homologyVanishes_crystalPullback_iff (pointsTo x) C y n).2 (hb _ ?_ n)
    rw [LanglandsTheory.classicalPointAt_dgPointsMap]
    exact hy

end MainEquivalence
