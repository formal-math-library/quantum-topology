import Canon.Lemmas.EtaleDuality.Orthogonal
import Canon.Lemmas.WeightDuality.SmallAdjunction
import Canon.Lemmas.WeightDuality.TerminalRestriction

/-!
# Maps of complexes on small étale sites

Let `N` be a complex of sheaves on the charts of a quotient stack, such that the sections of its
cohomology sheaves over a scheme of level `i` are determined by its small étale site. Then a map
from the restriction of `N` to this scheme to a complex `M` comes from a map of complexes on the
small étale site, and it vanishes near a point if this map does.

## Main results

* `WeightDuality.exists_map_of_isTerminal`: maps of complexes on a smaller site.
* `WeightDuality.exists_isEtale_comp_eq_zero`: maps that vanish near a point.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory WebsterWilliamson EtaleDuality

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace WeightDuality

section

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R]

theorem extendedRestriction_map_comp_fromRestriction {c c' : C} (t : c' ⟶ c) :
    (extendedRestriction J R).map t ≫ fromRestriction J R c = fromRestriction J R c' := by
  have h {c b : C} (f : b ⟶ c) (N : Sheaf J (ModuleCat.{0} R)) (s : N.obj.obj (op b)) :
      restrictedApp (restrictedMapsEquiv c N N ((fromRestriction J R c).app N)) f s = s :=
    congrArg (fun β ↦ restrictedApp β f s) (LinearEquiv.apply_symm_apply _ _)
  exact NatTrans.ext (funext fun N ↦ extendedRestriction_hom_ext fun {b} f s ↦
    (restrictedApp_extendedRestriction_map_app t ((fromRestriction J R c).app N) f s).trans
      ((h (f ≫ t) N s).trans (h f N s).symm))

variable [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]

variable (J R) in
/-- The map from the restriction of a complex to an object, extended by zero, to the complex. -/
def derivedFromRestriction (c : C) : ((extendedRestriction J R).obj c).mapDerivedPlus ⟶ 𝟭 _ :=
  NatTrans.mapDerivedPlus (fromRestriction J R c) ≫ (Functor.mapDerivedPlusId _).hom

theorem mapDerivedPlus_comp_derivedFromRestriction {c c' : C} (t : c' ⟶ c) :
    NatTrans.mapDerivedPlus ((extendedRestriction J R).map t) ≫ derivedFromRestriction J R c =
      derivedFromRestriction J R c' := by
  rw [derivedFromRestriction, ← Category.assoc, ← mapDerivedPlus_comp,
    extendedRestriction_map_comp_fromRestriction]
  rfl

theorem isIso_derivedFromRestriction {c : C} (hc : IsTerminal c) :
    IsIso (derivedFromRestriction J R c) := by
  have := isIso_fromRestriction (J := J) (R := R) hc
  have : IsIso (NatTrans.mapDerivedPlus (fromRestriction J R c)) :=
    inferInstanceAs (IsIso (NatIso.mapDerivedPlus (asIso (fromRestriction J R c))).hom)
  exact IsIso.comp_isIso

end

section

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  [EssentiallySmall.{0} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D} (v : C ⥤ D)
  [v.IsContinuous J K] [v.IsCocontinuous J K] {R : Type} [CommRing R]
  [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]
  [HasDerivedCategory (Sheaf K (ModuleCat.{0} R))]
  [PreservesFiniteLimits (v.sheafPullback (ModuleCat.{0} R) J K)]

/-- Let `c` be a terminal object of a smaller site. A map from the restriction of a complex to the
image of `c` gives a map of complexes on the smaller site, and it is zero where this map is zero. -/
theorem exists_map_of_isTerminal {N M : Plus (Sheaf K (ModuleCat.{0} R))}
    (hN : ∀ (n : ℤ) (c : C), IsInducedOver v c ((Plus.homologyFunctor _ n).obj N)) {c : C}
    (hc : IsTerminal c)
    (f : ((extendedRestriction K R).obj (v.obj c)).mapDerivedPlus.obj N ⟶ M) :
    ∃ g : (siteRestriction J K v R).mapDerivedPlus.obj N ⟶
        (siteRestriction J K v R).mapDerivedPlus.obj M,
      ∀ (c' : C) (t : c' ⟶ c), ((extendedRestriction J R).obj c').mapDerivedPlus.map g = 0 →
        (NatTrans.mapDerivedPlus ((extendedRestriction K R).map (v.map t))).app N ≫ f = 0 := by
  have := isIso_derivedFromRestriction (J := J) (R := R) hc
  let φ := (derivedFromRestriction J R c).app ((siteRestriction J K v R).mapDerivedPlus.obj N)
  refine ⟨inv φ ≫ restrictMap f, fun c' t h ↦ eq_zero_of_restrictMap (J := J) _ (hN · c') ?_⟩
  have h₁ := congr_app (mapDerivedPlus_comp_derivedFromRestriction (J := J) (R := R) t)
    ((siteRestriction J K v R).mapDerivedPlus.obj N)
  have h₂ : (derivedFromRestriction J R c').app _ ≫ inv φ ≫ restrictMap f = 0 :=
    ((derivedFromRestriction J R c').naturality (inv φ ≫ restrictMap f)).symm.trans
      ((congrArg (· ≫ _) h).trans zero_comp)
  rw [← h₁] at h₂
  refine (mapDerivedPlus_comp_restrictMap f t).symm.trans (Eq.trans ?_ h₂)
  exact ((Category.assoc _ φ _).trans (congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc φ _))).symm

end

/-- If maps of complexes of étale sheaves vanish near a point, then every map is zero on an affine
étale neighbourhood. -/
theorem exists_affineEtale_pull_map_eq_zero {R : Type} [CommRing R] {X : Scheme.{0}} {x : X}
    {K M : EtaleComplex R X} (h : EtaleComplex.VanishNear x K M) (g : K ⟶ M) :
    ∃ c : X.AffineEtale, x ∈ Set.range c.hom ∧ (EtaleComplex.pull R c.hom).map g = 0 := by
  obtain ⟨W, w, _, z, hz, hg⟩ := EtaleComplex.exists_pull_map_eq_zero_of_pull
    (w := 𝟙 X) (y := x) (y' := x) rfl (h (𝟙 X) x rfl ((EtaleComplex.pull R (𝟙 X)).map g))
  obtain ⟨A, a, _, ⟨y, hy⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (U := ⊤) (x := z) trivial
  suffices h : (EtaleComplex.pull R (a ≫ w)).map g = 0 from
    ⟨.mk (a ≫ w), ⟨y, by rw [← hz, ← hy]; rfl⟩, h⟩
  refine zero_of_comp_mono ((EtaleComplex.pullComp (κ := R) (rfl : a ≫ w = _)).hom.app M) ?_
  rw [NatTrans.naturality]
  exact (congrArg (_ ≫ (EtaleComplex.pull R a).map ·) hg).trans
    ((congrArg _ (Functor.map_zero _ _ _)).trans comp_zero)

open QuotientStack LisseEtale EtaleDuality.AffineEtale

theorem exists_isTerminal_affineEtale (A : CommRingCat.{0}) :
    ∃ c : (Spec A).AffineEtale, Nonempty (IsTerminal c) :=
  ⟨.mk (𝟙 _), ⟨IsTerminal.ofUniqueHom (fun U ↦ homMk (Spec.preimage U.hom)
      ((Category.comp_id _).trans (Spec.map_preimage U.hom)))
    fun U m ↦ hom_ext (Spec.map_injective (((Category.comp_id _).symm.trans
      (specMap_ringMap m)).trans (Spec.map_preimage U.hom).symm))⟩⟩

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R] {p : LisseEtale S F} {i : ℕ}
  {N M : Plus (Charts.WeilSheaf S F R)}

/-- A map from the restriction of a complex to a scheme vanishes near a point, if the maps on the
small étale site of the scheme vanish near the point. -/
theorem exists_isEtale_comp_eq_zero
    (hN : ∀ n c, IsInducedOver (smallCharts p i) c ((Plus.homologyFunctor _ n).obj N))
    {x : p.spectrum} (h : EtaleComplex.VanishNear x ((toSmall p i R).mapDerivedPlus.obj N)
      ((toSmall p i R).mapDerivedPlus.obj M))
    (f : ((derivedRestriction _ R).obj (p.toChart i)).obj N ⟶ M) :
    ∃ (q : LisseEtale S F) (a : q ⟶ p), IsEtale a ∧
      (x : PrimeSpectrum p.ring) ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) ∧
        ((derivedRestriction _ R).map (chartMap a (le_refl i))).app N ≫ f = 0 := by
  let J := Scheme.AffineEtale.topology p.spectrum
  let : HasDerivedCategory (Sheaf J (ModuleCat.{0} R)) := .standard _
  have : PreservesFiniteLimits ((smallCharts p i).sheafPullback (ModuleCat.{0} R) J
      (etaleTopology S F)) := by
    obtain ⟨P, hP⟩ := exists_isConservativeFamilyOfPoints S F
    exact preservesFiniteLimits_sheafPullback_comp (ofSmall p) (charts S F i)
      coverPreserving_ofSmall hP
  obtain ⟨c, ⟨hc⟩⟩ := exists_isTerminal_affineEtale (.of p.ring)
  let b (c : p.spectrum.AffineEtale) : (smallCharts p i).obj c ⟶ p.toChart i :=
    chartMap ((ofSmall p).obj c).hom (le_refl i)
  obtain ⟨g, hg⟩ := exists_map_of_isTerminal (J := J) (smallCharts p i) hN hc
    (((derivedRestriction _ R).map (b c)).app N ≫ f)
  let E := (Scheme.AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)).functor
  let e := (siteRestriction J (etaleTopology S F) (smallCharts p i) R).mapDerivedPlusComp E
  obtain ⟨d, hd, h⟩ := exists_affineEtale_pull_map_eq_zero
    ((h.of_iso_left (e.app N)).of_iso_right (e.app M)) (E.mapDerivedPlus.map g)
  have h₁ := hg d (hc.from d) (extendedRestriction_map_eq_zero d h)
  refine ⟨_, ((ofSmall p).obj d).hom, isEtale_ofSmall_hom d, ?_, ?_⟩
  · rwa [← specMap_algebraMap] at hd
  · have h₂ : (smallCharts p i).map (hc.from d) ≫ b c = b d :=
      (chartMap_comp _ _ (le_refl i) (le_refl i)).trans
        (congrArg (chartMap · (le_refl i)) (Over.w ((ofSmall p).map (hc.from d))))
    have h₃ := congr_app ((derivedRestriction (etaleTopology S F) R).map_comp
      ((smallCharts p i).map (hc.from d)) (b c)) N
    rw [h₂] at h₃
    exact (congrArg (· ≫ f) h₃).trans ((Category.assoc _ _ _).trans h₁)

end WeightDuality
