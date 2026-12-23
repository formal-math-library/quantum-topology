import Canon.Lemmas.SatakeTheory.Values.Proofs.LiftedCharts
import Canon.Lemmas.SatakeTheory.Values.RationalPoints

/-!
# Supports of crystals along maps of prestacks

A crystal supported in a set `Z` of rational points has no values over the generic points of
points over domains of finite type that avoid `Z`.  So supports pass to pullbacks, and a crystal
is supported in `Z` as soon as each such point lifts, after an extension of the domain, to the
source of a pullback with a support that the lift avoids.

## Main results

* `SatakeTheory.homologyVanishes_of_isSupportedIn`: values over generic points;
* `SatakeTheory.isSupportedIn_pullback`: supports of pullbacks;
* `SatakeTheory.isSupportedIn_of_lifts`: supports are seen after pullback.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsTheory.CrystalPoint

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {P' P : ClassicalPrestack k}

/-- **A crystal supported in `Z` has no values over the generic points of points that avoid
`Z`.** -/
theorem homologyVanishes_of_isSupportedIn [IsAlgClosed k]
    {F : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {Z : Set P.obj} (hF : IsSupportedIn P F Z)
    {a : P.obj} [IsDomain (P.p.obj a)] [Algebra.FiniteType k (P.p.obj a)]
    (hfin : HasFiniteRationalFibres P a) (hZ : AvoidsPoints P a Z) {w : CrystalPoint P}
    (hw : IsField w.alg) (φ : a ⟶ w.pt) (hφ : Function.Injective (P.p.map φ).hom) (n : ℤ) :
    ∀ i, ((valueTuple P.deRham F (dgPoint w)).obj i).toDGModule.HomologyVanishes n := by
  obtain ⟨g, hg, hsmooth⟩ := exists_ne_zero_and_smooth_away (k := k) (P.p.obj a)
  have hle : Submonoid.powers (g * 1) ≤ nonZeroDivisors (P.p.obj a) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (by simpa using hg)
  obtain ⟨b, m, ε, hm⟩ := exists_pushforward a
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (P.p.obj a) (Localization.Away (g * 1))))
  let εa := CommAlgCat.algEquivOfIso ε
  have hm' : ∀ x, εa ((P.p.map m).hom x) = algebraMap _ (Localization.Away (g * 1)) x :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hm)
  have := hsmooth 1
  have : Algebra.Smooth k (P.p.obj b) := Algebra.Smooth.of_equiv εa.symm
  have : IsDomain (Localization.Away (g * 1)) := IsLocalization.isDomain_localization hle
  have : IsDomain (P.p.obj b) := εa.toMulEquiv.isDomain _
  have : Epi (P.p.map m) := ⟨fun {C} u v h => (cancel_epi ε.inv).1 (CommAlgCat.hom_ext
    (IsLocalization.algHom_ext (Submonoid.powers (g * 1)) (AlgHom.ext fun x => by
      show u.hom (εa.symm (algebraMap _ _ x)) = v.hom (εa.symm (algebraMap _ _ x))
      rw [← hm' x, εa.symm_apply_apply]
      exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h) x)))⟩
  let _ : Field w.alg := hw.toField
  have hpt : w.pt = ClassicalPrestack.classicalPointAt (dgPoint w) :=
    (congrArg nerveEquiv (classicalPoints_dgPoint w)).symm
  let e := eqToIso w.p_pt ≪≫ resolvedReductionOfReduced (k := k) w.alg
  let γ : P.p.obj a →ₐ[k] w.alg := (P.p.map φ ≫ e.hom).hom
  have hγ : Function.Injective γ := (CommAlgCat.algEquivOfIso e).injective.comp hφ
  have hunit : ∀ t : Submonoid.powers (g * 1), IsUnit (γ t.1) := fun t =>
    isUnit_iff_ne_zero.2 fun h0 =>
      nonZeroDivisors.ne_zero (hle t.2) (hγ (h0.trans (map_zero _).symm))
  let χ : Localization.Away (g * 1) →ₐ[k] w.alg := IsLocalization.liftAlgHom hunit
  have hχ : ∀ t, χ (algebraMap _ _ t) = γ t := IsLocalization.lift_eq hunit
  have hχinj : Function.Injective χ := (IsLocalization.lift_injective_iff hunit).2 fun x t =>
    ⟨fun h => congrArg _ (IsLocalization.injective (Localization.Away (g * 1)) hle h),
      fun h => congrArg _ (hγ h)⟩
  obtain ⟨ψ, ⟨hψ, -⟩, -⟩ := P.existsUnique_factor m φ (ε.hom ≫ CommAlgCat.ofHom χ ≫ e.inv) (by
    rw [reassoc_of% hm, ← Category.assoc, Iso.comp_inv_eq]
    exact CommAlgCat.hom_ext (AlgHom.ext hχ))
  refine forall_homologyVanishes_of_fieldChart F (Z := Z) (fun d z _ hz hav => hF d z hz hav n)
    (hasFiniteRationalFibres_of_epi m hfin)
    (fun b hb hb' => ⟨fun ψ => (hZ b hb hb').false (m ≫ ψ)⟩)
    (isFieldAlgebra_resolvedAlgebra w.alg) (algebra_dgPoint w) (ψ ≫ eqToHom hpt) ?_
  rw [P.p.map_comp, eqToHom_map, hψ]
  exact (CommAlgCat.algEquivOfIso (e.symm ≪≫ eqToIso (congrArg P.p.obj hpt))).injective.comp
    (hχinj.comp εa.injective)

variable (Φ : P'.toBasedCategory ⥤ᵇ P.toBasedCategory)

/-- **Supports pass to pullbacks** along maps that keep finite rational fibres. -/
theorem isSupportedIn_pullback [IsAlgClosed k]
    (hΦ : ∀ a : P'.obj, HasFiniteRationalFibres P' a → HasFiniteRationalFibres P (Φ.obj a))
    {F : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {Z : Set P.obj} {Z' : Set P'.obj}
    (hZ : ∀ (b' : P'.obj), ∀ b ∈ Z, Nonempty (P.p.obj b ≅ CommAlgCat.of k k) →
      Nonempty (Φ.obj b' ≅ b) → b' ∈ Z')
    (hF : IsSupportedIn P F Z) :
    IsSupportedIn P' ((underlyingPullback (ClassicalPrestack.deRhamMap Φ)).app _ F) Z' := by
  refine (isSupportedIn_iff _ Z').2 fun z hs hd hfin hav n =>
    homologyVanishes_pullback_deRhamMap Φ ((isSupportedIn_iff F Z).1 hF ((mapPoints Φ).obj z) hs hd
      (hΦ _ hfin) (fun b hb ⟨e⟩ => ⟨fun ψ => ?_⟩) n)
  obtain ⟨b', m, j, -⟩ := exists_hom_of_hom_obj Φ ψ
  exact (hav b' (hZ b' b hb ⟨e⟩ ⟨j⟩) ⟨eqToIso (Φ.w_obj b').symm ≪≫ P.p.mapIso j ≪≫ e⟩).false m

/-- **Supports are seen after pullback**: it is enough that each point over a domain of finite type
with finite rational fibres that avoids `Z` lifts, after an extension of the domain, to a source of
a pullback and avoids its support there, or sees no values. -/
theorem isSupportedIn_of_lifts [IsAlgClosed k] (F : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌)
    {Z : Set P.obj} (hlift : ∀ a : P.obj, IsDomain (P.p.obj a) → Algebra.FiniteType k (P.p.obj a) →
      HasFiniteRationalFibres P a → AvoidsPoints P a Z →
      (∀ (w : CrystalPoint P) (φ : a ⟶ w.pt), IsField w.alg →
        Function.Injective (P.p.map φ).hom → ∀ n i,
          ((valueTuple P.deRham F (dgPoint w)).obj i).toDGModule.HomologyVanishes n) ∨
      ∃ (P' : ClassicalPrestack k) (Φ : P'.toBasedCategory ⥤ᵇ P.toBasedCategory) (Z' : Set P'.obj)
        (a' : P'.obj) (m : a ⟶ Φ.obj a'), IsDomain (P'.p.obj a') ∧
        Algebra.FiniteType k (P'.p.obj a') ∧ HasFiniteRationalFibres P' a' ∧
        AvoidsPoints P' a' Z' ∧ Function.Injective (P.p.map m).hom ∧
        IsSupportedIn P' ((underlyingPullback (ClassicalPrestack.deRhamMap Φ)).app _ F) Z') :
    IsSupportedIn P F Z := by
  refine (isSupportedIn_iff F Z).2 fun z hs hd hfin hav n => ?_
  have : IsNoetherianRing z.alg := Algebra.FiniteType.isNoetherianRing k _
  refine homologyVanishes_of_fieldPoints F (m := n - 1) (fun v ⟨ψ⟩ hv j _ => ?_) (by omega)
  obtain ⟨a, m₀, φ, hsurj, hφ, -⟩ := exists_image_factor ψ
  have : Epi (P.p.map m₀) := ⟨fun {C} u v huv => CommAlgCat.hom_ext
    ((AlgHom.cancel_right hsurj).1 (congrArg CommAlgCat.Hom.hom huv))⟩
  let _ : Field v.alg := hv.toField
  let e := CommAlgCat.algEquivOfIso
    (eqToIso v.p_pt ≪≫ resolvedReductionOfReduced (k := k) v.alg)
  have hdom : IsDomain (P.p.obj a) := (e.injective.comp hφ).isDomain
    (e.toAlgHom.comp (P.p.map φ).hom).toRingHom
  have hft : Algebra.FiniteType k (P.p.obj a) := by
    have : Algebra.FiniteType k (P.p.obj z.pt) :=
      Algebra.FiniteType.equiv inferInstance (CommAlgCat.algEquivOfIso
        (eqToIso z.p_pt ≪≫ resolvedReductionOfReduced (k := k) z.alg)).symm
    exact this.of_surjective (P.p.map m₀).hom hsurj
  obtain hdead | ⟨P', Φ, Z', a', m, hdom', hft', hfin', hZ', hm, hF⟩ := hlift a hdom hft
    (hasFiniteRationalFibres_of_epi m₀ hfin)
    fun b hb hb' => ⟨fun χ => (hav b hb hb').false (m₀ ≫ χ)⟩
  · exact hdead v φ hv hφ j
  obtain ⟨w, χ, hw, hχ, hvw⟩ := exists_fieldPoint_of_lift Φ F hv φ hφ m hm
  exact hvw j (homologyVanishes_of_isSupportedIn hF hfin' hZ' hw χ hχ j)

end SatakeTheory

end
