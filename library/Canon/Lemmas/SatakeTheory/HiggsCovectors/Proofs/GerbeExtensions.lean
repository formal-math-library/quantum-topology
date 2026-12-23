import Canon.Lemmas.LanglandsStatement.SquareRootGerbe.Covectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.ReductionForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CovectorExtensions

/-!
# Extensions of covectors of the gerbe of square roots

The gerbe of square roots of a line is étale: square roots lift along surjective maps of local
rings.  So a covector of the prestack extends another one if it does so on the gerbe.

## Main results

* `LanglandsStatement.SquareRootPoint.exists_hom_of_surjective`: lifts of square roots.
* `LanglandsStatement.isExtension_of_pullback`: extensions of covectors.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement

section Lifts

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Square roots lift** along surjective maps of local rings. -/
theorem SquareRootPoint.exists_hom_of_surjective {y : SquareRootPoint L}
    [IsLocalRing (X.p.obj y.point)] {w : X.obj} [IsLocalRing (X.p.obj w)] {m : w ⟶ y.point}
    (hm : Function.Surjective (X.p.map m).hom) :
    ∃ (e : L.module w) (he : Submodule.span (X.p.obj w) {e} = ⊤) (μ : ofGenerator w e he ⟶ y),
      μ.point = m := by
  obtain ⟨e, he⟩ := exists_span_eq_top (R := X.p.obj w) (M := L.module w)
  obtain ⟨δ, hδ⟩ := exists_span_eq_top (R := X.p.obj y.point) (M := y.root)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
    (span_map_eq_top m he ▸ Submodule.mem_top (x := y.square δ δ))
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1
    (span_square_eq_top hδ ▸ Submodule.mem_top (x := L.map m e))
  obtain ⟨r, rfl⟩ := hm r
  have hu : IsUnit ((X.p.map m).hom r) := IsUnit.of_mul_eq_one_right s
    (smul_left_injective_of_span_eq_top (span_map_eq_top m he) (by rw [mul_smul, hr, hs, one_smul]))
  have hl : IsLocalHom (X.p.map m).hom.toRingHom := Function.Surjective.isLocalHom _ hm
  obtain ⟨μ, hμ, -⟩ := exists_hom_ofGenerator (e := r • e)
    (he := by rw [Submodule.span_singleton_smul_eq (hl.map_nonunit r hu), he]) y m δ hδ
    (by rw [L.map_smul, hr])
  exact ⟨_, _, μ, hμ⟩

/-- Maps of points are maps of the charts of the gerbe with trivial roots. -/
theorem SquareRootPoint.exists_hom_map {w x : X.obj} (m : w ⟶ x) {e : L.module w}
    (he : Submodule.span (X.p.obj w) {e} = ⊤) : ∃ μ : ofGenerator w e he ⟶
      ofGenerator x (L.map m e) (span_map_eq_top m he), μ.point = m := by
  obtain ⟨μ, hμ, -⟩ := exists_hom_ofGenerator (he := he)
    (ofGenerator x (L.map m e) (span_map_eq_top m he)) m (1 : X.p.obj x) Ideal.span_singleton_one
    ((congrArg (· • L.map m e) (one_mul (1 : X.p.obj x))).trans (one_smul _ _))
  exact ⟨μ, hμ⟩

end Lifts

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Extensions of covectors** on the gerbe are extensions on the prestack. -/
theorem isExtension_of_pullback {x y : (squareRootGerbe L).obj} [IsLocalRing (X.p.obj x.point)]
    {m : x ⟶ y} {ξ : Covector (X := X) x.point} {ζ : Covector (X := X) y.point}
    (h : (ξ.pullback (squareRootGerbeProj L) (x := x)).IsExtension m
      (ζ.pullback (squareRootGerbeProj L) (x := y))) : ξ.IsExtension m.point ζ := by
  intro w g D E hE
  obtain ⟨v, n, g', e, rfl, he, hg⟩ := exists_deformation g fun _ : PUnit => D
  have hl : IsLocalHom (X.p.map g').hom.toRingHom := ⟨fun a ha => (MulEquiv.isUnit_map e).1
    (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ((hg a) ▸ ha))⟩
  have hv : IsLocalRing (X.p.obj v) := (X.p.map g').hom.toRingHom.domain_isLocalRing
  obtain ⟨D', hD'⟩ := exists_tangentVector_eq_snd hg .unit
  obtain ⟨a, ha, μ, rfl⟩ := SquareRootPoint.exists_hom_of_surjective (surjective_of_eq_fst hg)
  let E' : tangentVectors (X.p.map (μ.point ≫ m.point)).hom :=
    ⟨(X.p.map m.point).hom.toLinearMap ∘ₗ D'.1, fun a b =>
      (congrArg (X.p.map m.point).hom (D'.2 a b)).trans (by
        rw [Functor.map_comp, map_add, map_mul, map_mul]
        rfl)⟩
  have h1 : ξ.toFun (n ≫ μ.point) D = ξ.toFun μ.point D' := ξ.toFun_eq n rfl fun a => by
    rw [hD', he]
    simp
  have h2 : ζ.toFun ((n ≫ μ.point) ≫ m.point) E = ζ.toFun (μ.point ≫ m.point) E' :=
    ζ.toFun_eq n (Category.assoc _ _ _).symm fun a => by
      rw [hE]
      refine congrArg (X.p.map m.point).hom ((hD' _).trans ?_)
      rw [he]
      simp
  rw [h1, h2]
  exact h μ D' E' fun _ => rfl

/-- **Covectors of the gerbe** at points over fields are pullbacks. -/
theorem exists_pullback_eq [CharZero k] {x : (squareRootGerbe L).obj}
    (hx : IsField (X.p.obj x.point)) (ξ : Covector x) :
    ∃ η : Covector (X := X) x.point, η.pullback (squareRootGerbeProj L) (x := x) = ξ := by
  obtain ⟨η, hη⟩ := exists_covector_point hx ξ
  exact ⟨η, Covector.toFun_injective (funext fun w => funext fun g => LinearMap.ext fun D =>
    hη g D)⟩

end LanglandsStatement

end
