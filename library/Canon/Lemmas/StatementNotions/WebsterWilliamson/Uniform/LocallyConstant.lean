import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantConstructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.StratumSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Constructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Strata

/-!
# Complexes that are constructible along the strata

The constant sheaves on the closures of the strata of the stack of a closed braid generate complexes
whose cohomology sheaves are locally constant on the strata.

## Main definitions

* `WebsterWilliamson.strataSystem`: the Weil systems that are locally constant on the strata.
* `WebsterWilliamson.strataComplex`: the complexes on the charts with such cohomology.

## Main results

* `WebsterWilliamson.isLocallyConstantOn_of_strataSystem`: their cohomology sheaves.
* `WebsterWilliamson.strataComplex_constant`: the constant sheaves on the closures of the strata.
-/

open CategoryTheory Limits Opposite DerivedCategory ZeroObject StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {p : LisseEtale S F}

/-- A sheaf that is constant over a locally closed subset is locally constant on it. -/
theorem IsConstantOver.isLocallyConstantOn {Z W : Set (PrimeSpectrum p.ring)} (hZ : IsClosed Z)
    (hW : IsOpen W) (hK : IsConstantOver (Z ∩ W) K) : Weil.IsLocallyConstantOn K (Z ∩ W) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have le {q : LisseEtale S F} {T T' : PrimeSpectrum q.ring} (f : q ⟶ p) (h : T ≤ T')
      (hT : Weil.spectrumMap f T ∈ Z) : Weil.spectrumMap f T' ∈ Z :=
    (hZ.preimage (Weil.spectrumMap f).continuous).stableUnderSpecialization
      ((PrimeSpectrum.le_iff_specializes _ _).1 h) hT
  intro P hP
  obtain ⟨P₀, g, hg, hP₀, hP₀'⟩ := exists_point hW hP.2
  obtain ⟨h₀, Q, a, σ, -, hσ⟩ := hK P₀ g hg ⟨hZ.stableUnderSpecialization
    ((PrimeSpectrum.le_iff_specializes _ _).1 hP₀') hP.1, hP₀⟩
  let f : Q.scheme ⟶ p := a.1 ≫ g
  have hf : IsEtale f := a.2.1.comp hg
  refine ⟨Q.scheme, f, hf, (Weil.isOpenMap_spectrumMap hf).isOpen_range.stableUnderGeneralization
    ((PrimeSpectrum.le_iff_specializes _ _).1 hP₀') ⟨Q.prime, spectrumMap_prime a g⟩,
      LinearMap.range σ.hom, .of_surjective _ σ.hom.surjective_rangeRestrict,
        fun r b hb t T hT ↦ ?_⟩
  let W' := Weil.spectrumMap (b ≫ f) ⁻¹' W
  have hW' : IsOpen W' := hW.preimage (Weil.spectrumMap (b ≫ f)).continuous
  have key {U : Set (PrimeSpectrum r.ring)} (hU : IsOpen U) (hTU : T ∈ U) :
      ∃ (P' : GeometricPoint S F) (c : P'.scheme ⟶ r), IsEtale c ∧ Weil.spectrumMap c P'.prime ∈ U ∧
        T ≤ Weil.spectrumMap c P'.prime ∧ IsIso (σ ≫ (valueTrans (c ≫ b)).app K) := by
    obtain ⟨P', c, hc, h, h'⟩ := exists_point (hU.inter hW') ⟨hTU, hT.2⟩
    exact ⟨P', c, hc, h.1, h', hσ P' _ ⟨le (b ≫ f) h' hT.1, h.2⟩⟩
  have hv {P' : GeometricPoint S F} (c : P'.scheme ⟶ r) (x) :
      (σ ≫ (valueTrans (c ≫ b)).app K) x = germ K (𝟙 P') (K.obj.map c.op (K.obj.map b.op (σ x))) :=
    congrArg (germ K (𝟙 P')) congr($(K.obj.map_comp b.op c.op) (σ x))
  obtain ⟨P', c, hc, -, hTP, hP'⟩ := key isOpen_univ trivial
  obtain ⟨x, hx⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 hP').2
    (germ K (𝟙 P') (K.obj.map c.op t))
  have hx' : Weil.VanishesAt K (t - K.obj.map b.op (σ x)) T := by
    refine (isOpen_setOf_vanishesAt _).stableUnderGeneralization
      ((PrimeSpectrum.le_iff_specializes _ _).1 hTP) (Weil.vanishesAt_of_map hc
        ((germ_eq_zero_iff K (𝟙 P') _).1 ?_))
    rw [map_sub, map_sub, ← hx, ← hv, sub_self]
  refine ⟨⟨σ x, x, rfl⟩, hx', ?_⟩
  rintro ⟨_, y, rfl⟩ hy
  have hxy : Weil.VanishesAt K (K.obj.map b.op (σ (x - y))) T := by
    have h := (Weil.vanishing K T).sub_mem hy hx'
    rwa [sub_sub_sub_cancel_left, ← map_sub, ← map_sub] at h
  obtain ⟨P', c, hc, h, -, hP'⟩ := key (isOpen_setOf_vanishesAt _) hxy
  have h₁ := (hv c (x - y)).trans ((germ_eq_zero_iff K (𝟙 P') _).2 (Weil.vanishesAt_map c h))
  have h₂ := ((ConcreteCategory.isIso_iff_bijective _).1 hP').1 (h₁.trans (map_zero _).symm)
  exact Subtype.ext (congrArg σ (sub_eq_zero.1 h₂).symm)

end

open Weil

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

theorem exists_stratum_eq {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (x : (braidStack w k).Points A) (J : Finset (Fin w.length)) :
    ∃ Z W : Set (PrimeSpectrum A), IsClosed Z ∧ IsOpen W ∧
      {P | ∀ a, braidStack.entry a x ∈ P.asIdeal ↔ a ∈ J} = Z ∩ W := by
  refine ⟨PrimeSpectrum.zeroLocus ((fun a ↦ braidStack.entry a x) '' J), ⋂ a : {a // a ∉ J},
    PrimeSpectrum.basicOpen (braidStack.entry a.1 x), PrimeSpectrum.isClosed_zeroLocus _,
      isOpen_iInter_of_finite fun a ↦ (PrimeSpectrum.basicOpen _).isOpen, ?_⟩
  ext P
  simp only [Set.mem_ofPred_eq, PrimeSpectrum.mem_zeroLocus, Set.mem_inter_iff,
    Set.image_subset_iff, Set.mem_iInter, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  exact ⟨fun h ↦ ⟨fun a ha ↦ (h a).2 ha, fun a ha ↦ a.2 ((h a).1 ha)⟩,
    fun h a ↦ ⟨fun ha ↦ by_contra fun h' ↦ h.2 ⟨a, h'⟩ ha, fun ha ↦ h.1 ha⟩⟩

variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F]

theorem mem_stratum_iff [Algebra.IsSeparable k F] {P : GeometricPoint (braidStack w k) F}
    {p : LisseEtale (braidStack w k) F} (f : P.scheme ⟶ p) {J : Finset (Fin w.length)} :
    spectrumMap f P.prime ∈ {T | ∀ a, braidStack.entry a p.point ∈ T.asIdeal ↔ a ∈ J} ↔
      ∀ a, P.point ∉ (braidStack.letter w k a).openPart.1 F ↔ a ∈ J := by
  refine forall_congr' fun a ↦ iff_congr ?_ Iff.rfl
  rw [← mapPoint_mem_iff f]
  exact isUnit_iff_ne_zero.not_left.symm

variable [Fintype k] [IsAlgClosure k F] {R : Type} [CommRing R]

variable (w k F R) in
/-- The Weil systems that are locally constant on the strata of the stack of a closed braid. -/
def strataSystem : ObjectProperty (WeilSystem (braidStack w k) F R) := fun V ↦
  ∀ (m : ℕᵒᵖ) (p : LisseEtale (braidStack w k) F) (J : Finset (Fin w.length)),
    IsConstantOver {P | ∀ a, braidStack.entry a p.point ∈ P.asIdeal ↔ a ∈ J} ((member m).obj V)

instance : (strataSystem w k F R).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun m _ _ ↦ isConstantOver_of_isZero fun P _ _ ↦
    (memberStalk P.toPoint m).map_isZero (isZero_zero _)⟩

instance [IsNoetherianRing R] : IsClosedUnderExact (strataSystem w k F R) where
  prop_of_exact e₁ e₂ e₃ h₁ h₂ h₄ h₅ m p J :=
    IsClosedUnderExact.prop_of_exact (e₁.map (member m)) (e₂.map (member m)) (e₃.map (member m))
      (h₁ m p J) (h₂ m p J) (h₄ m p J) (h₅ m p J)

theorem strataSystem_cokernel {V : WeilSystem (braidStack w k) F R} (hV : strataSystem w k F R V)
    (a : Fin w.length) : strataSystem w k F R ((cokernel (Adjunction.ofIsRightAdjoint
      (restriction F (braidStack.letter w k a).openPart R)).counit).obj V) := fun m p J ↦ by
  let adj := Adjunction.ofIsRightAdjoint (restriction F (braidStack.letter w k a).openPart R)
  by_cases ha : a ∈ J
  · refine IsConstantOver.of_isIso (hV m p J) ((member m).map ((cokernel.π adj.counit).app V))
      fun P f hf ↦ isIso_memberStalk_cokernel_π (((mem_stratum_iff f).1 hf a).2 ha) V m
  · exact isConstantOver_of_isZero fun P f hf ↦ isZero_map_cokernel _ (memberStalk P.toPoint m)
      (isIso_memberStalk_counit (not_not.1 fun h ↦ ha (((mem_stratum_iff f).1 hf a).1 h)) V m)

/-- The cohomology sheaves of such a complex are locally constant on the strata. -/
theorem isLocallyConstantOn_of_strataSystem {K : Plus (WeilSystem (braidStack w k) F R)}
    (hK : cohomologyProperty (strataSystem w k F R) K) (j : ℤ) (m : ℕᵒᵖ)
    (p : LisseEtale (braidStack w k) F) (J : Finset (Fin w.length)) :
    Weil.IsLocallyConstantOn (((Plus.homologyFunctor _ j).obj K).obj.a.obj m)
      {P | ∀ a, braidStack.entry a p.point ∈ P.asIdeal ↔ a ∈ J} := by
  obtain ⟨Z, W, hZ, hW, h⟩ := exists_stratum_eq p.point J
  have := hK j m p J
  rw [h] at this ⊢
  exact this.isLocallyConstantOn hZ hW

open Charts

variable (w k F R) in
/-- The complexes on the charts whose cohomology is locally constant on the strata. -/
def strataComplex : ObjectProperty (Plus (WeilSheaf (braidStack w k) F R)) :=
  (cohomologyProperty (strataSystem w k F R)).inverseImage (toSystem _ F R).mapDerivedPlus

variable [IsNoetherianRing R]

instance : (strataComplex w k F R).IsTriangulated :=
  inferInstanceAs (ObjectProperty.inverseImage _ _).IsTriangulated

instance : (strataComplex w k F R).IsClosedUnderIsomorphisms :=
  inferInstanceAs (ObjectProperty.inverseImage _ _).IsClosedUnderIsomorphisms

/-- The constant sheaves on the closures of the strata are locally constant on the strata. -/
theorem strataComplex_constant {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} [∀ m, Finite (M.obj m)] (θ : Aut M)
    (S : Finset (Fin w.length)) : strataComplex w k F R
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ (braidStack.letter w k '' S))) := by
  obtain ⟨e⟩ := nonempty_foldr_closedPart_constant_iso (k := k) (F := F) θ S
  refine (cohomologyProperty (strataSystem w k F R)).prop_of_iso e.symm ?_
  unfold Weil.closureComplex
  induction (List.finRange w.length).filter (· ∈ S) with
  | cons a _ h =>
    exact fun j ↦ ObjectProperty.prop_of_iso _
      (nonempty_homology_closedPart_iso (braidStack.letter w k a).openPart _ j).some.symm
        (strataSystem_cokernel (h j) a)
  | nil =>
    exact prop_homologyFunctor_obj (P := strataSystem w k F R) le_rfl
      (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _ fun m p J ↦
        (Weil.isLocallyConstantOn_constantSheaf (M.obj m) _).isConstantOver
          fun f ↦ Weil.isInverseImage_constantSheaf _ f))

end WebsterWilliamson
