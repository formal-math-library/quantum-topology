import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.DegreeOneFunctions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Edges
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorArrows

/-!
# Functions on the local systems of isogenous tori

The functions of degree one on the local systems of a torus are the characters, with scalars in the
functions of degree one in rank one: each character gives a function, the functions of a basis form
one, and they are additive.  The characters of an isogenous torus have finite index, so their
functions span too.  As all functions are generated in degree one, each function comes from one on
the local systems of the isogenous torus.

## Main definitions and results

* `SatakeTheory.MainEquivalence.characterFunction`: the function of a character.
* `SatakeTheory.MainEquivalence.span_characterFunction`: the functions of a basis.
* `SatakeTheory.MainEquivalence.characterFunction_add`: they are additive.
* `SatakeTheory.MainEquivalence.surjective_inverseImage_map_torus`: isogenies.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, p. 13.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry SSet InfinityCat InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsSpectral.RK1
open AddMonoidAlgebra (mapDomainBialgHom mapDomainBialgHom_comp mapDomainBialgHom_id
  domCongrBialgEquiv)
open SatakeTheory.Tori hiding unitSheaf

/-- Vectors seen by functionals in a space with few generators: they span the space, and the
functionals separate its points. -/
theorem Submodule.span_eq_top_of_dual {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {r : ℕ} {v : Fin r → V} (hv : Submodule.span K (Set.range v) = ⊤)
    {y : Fin r → V} {c : Fin r → V →ₗ[K] W} {w : W} (hw : w ≠ 0)
    (hc : ∀ i j, c i (y j) = if i = j then w else 0) :
    Submodule.span K (Set.range y) = ⊤ ∧ ∀ x, (∀ i, c i x = 0) → x = 0 := by
  have h : ∀ (a : Fin r → K) i, c i (∑ j, a j • y j) = a i • w := fun a i => by
    simp [hc]
  have hy : LinearIndependent K y := Fintype.linearIndependent_iff.2 fun a ha i => by
    have := h a i
    rw [ha, map_zero] at this
    exact (smul_eq_zero.1 this.symm).resolve_right hw
  have : Module.Finite K V := ⟨⟨(Set.finite_range v).toFinset, by simpa using hv⟩⟩
  have hs := hy.span_eq_top_of_card_eq_finrank' (le_antisymm hy.fintype_card_le_finrank (by
    rw [← finrank_top K V, ← hv]
    exact finrank_range_le_card v))
  refine ⟨hs, fun x hx => ?_⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hs ▸ Submodule.mem_top (x := x))
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(smul_eq_zero.1 ((h a i).symm.trans (hx i))).resolve_right hw, zero_smul]

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

section

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves
  hasShift_hoSheaves hasZeroObject_hoSheaves additive_shift_hoSheaves pretriangulated_hoSheaves
  moduleDegreeOne divisionRingScalars

/-- Restriction of functions of all degrees is onto, if it is so in degree one. -/
theorem surjective_hoPullback_shift {W V : Prestack k} {p : W ⟶ V} {d : ℕ}
    (h : FunctionsInDegreeOne W d) (h₁ : Function.Surjective (pullDegreeOne p)) (n : ℤ) :
    Function.Surjective ((hoPullback p).map : ((hoPullback (toPoint V)).obj
      ((unitSheaf (point k))⟦n⟧) ⟶ (hoPullback (toPoint V)).obj (unitSheaf (point k))) → _) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_hoPullback p
  obtain ⟨_, _⟩ := exists_isTriangulated_hoPullback (toPoint V)
  let P := hoPullback (toPoint V)
  let u := unitSheaf (point k)
  have e : hoPullback (toPoint W) = P ⋙ hoPullback p := by
    rw [← hoPullback_comp, toPoint_ext (p ≫ toPoint V) (toPoint W)]
  have s₁ : Function.Surjective
      ((hoPullback p).map : (unitSheaf V ⟶ P.obj (u⟦(-1 : ℤ)⟧)) → _) := fun y => by
    obtain ⟨x, hx⟩ := h₁ (eqToHom (hoPullback_obj_unitSheaf p).symm ≫ y ≫
      eqToHom (hoPullback_obj_base (toPoint_ext (p ≫ toPoint V) (toPoint W)) _))
    refine ⟨x, (cancel_mono (eqToHom (hoPullback_obj_base (toPoint_ext (p ≫ toPoint V)
      (toPoint W)) _))).1 ((cancel_epi (eqToHom (hoPullback_obj_unitSheaf p).symm)).1 ?_)⟩
    exact hx
  have s₂ := surjective_map_shift ((hoPullback p).surjective_map_of_iso
    (eqToIso (hoPullback_obj_unitSheaf (toPoint V)).symm) (Iso.refl _) s₁) 1
  have s₃ := (hoPullback p).surjective_map_of_iso (Iso.refl _)
    ((shiftFunctor _ (1 : ℤ)).mapIso ((P.commShiftIso (-1 : ℤ)).app u) ≪≫
      (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (neg_add_cancel 1)).app _) s₂
  exact (hoPullback p).surjective_map_of_iso ((P.commShiftIso n).app u).symm (Iso.refl _)
    (GeneratedInDegreeOne.surjective_map (show GeneratedInDegreeOne _ u d from e ▸ h) s₃ n)

section Induced

variable {H H₁ H₂ : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] {B B₁ B₂ : Prestack k} {η : classifyingPoints k H ⟶ B.obj}
  {η₁ : classifyingPoints k H₁ ⟶ B₁.obj} {η₂ : classifyingPoints k H₂ ⟶ B₂.obj}
  (X : Over (Spec (CommRingCat.of k)))

/-- **Functions along a homomorphism**: the restriction along the induced maps of local systems. -/
def inducedDegreeOne (h : IsClassifyingStack k H η) (h₁ : IsClassifyingStack k H₁ η₁)
    (π : H₁ →ₐc[k] H) : DegreeOneFunctions (localSystems X B₁) →ₗ[Scalars k]
      DegreeOneFunctions (localSystems X B) :=
  pullDegreeOne (localSystemsMap X (LanglandsTheory.exists_inducedMap h h₁ π).choose)

variable {X} (h : IsClassifyingStack k H η) (h₁ : IsClassifyingStack k H₁ η₁)
  (h₂ : IsClassifyingStack k H₂ η₂)

/-- The restrictions along all induced maps agree. -/
theorem pullDegreeOne_localSystemsMap {π : H₁ →ₐc[k] H} {q : B ⟶ B₁}
    (hq : IsInducedClassifyingMap π η η₁ q) :
    pullDegreeOne (localSystemsMap X q) = inducedDegreeOne X h h₁ π := by
  obtain ⟨-, H, h₀, h₁, h, -⟩ := areNaturallyEquivalentOver_localSystemsMap X
    (areNaturallyEquivalentOver_of_induced h h₁ hq
      (LanglandsTheory.exists_inducedMap h h₁ π).choose_spec)
  exact LinearMap.ext fun e => pointClassPullback_eq_of_homotopy H h₀ h₁
    (h.trans (congrArg (_ ≫ ·) (Hom.points_proj _))) e

/-- Functions along composites. -/
theorem inducedDegreeOne_comp (π : H₁ →ₐc[k] H) (ρ : H₂ →ₐc[k] H₁) :
    inducedDegreeOne X h h₂ (π.comp ρ) =
      inducedDegreeOne X h h₁ π ∘ₗ inducedDegreeOne X h₁ h₂ ρ := by
  rw [← pullDegreeOne_localSystemsMap h h₂ (isInducedClassifyingMap_comp
    (LanglandsTheory.exists_inducedMap h h₁ π).choose_spec
    (LanglandsTheory.exists_inducedMap h₁ h₂ ρ).choose_spec), localSystemsMap_comp,
    pullDegreeOne_comp]
  rfl

/-- Functions along the identity. -/
theorem inducedDegreeOne_id : inducedDegreeOne X h h (.id k H) = .id := by
  rw [← pullDegreeOne_localSystemsMap h h (isInducedClassifyingMap_id η), localSystemsMap_id,
    pullDegreeOne_id]

end Induced

variable {X : Over (Spec (CommRingCat.of k))} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
  {BM BN Z : Prestack k} {ηM : classifyingPoints k (AddMonoidAlgebra k M) ⟶ BM.obj}
  {ηN : classifyingPoints k (AddMonoidAlgebra k N) ⟶ BN.obj}
  {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  (hM : IsClassifyingStack k (AddMonoidAlgebra k M) ηM)
  (hN : IsClassifyingStack k (AddMonoidAlgebra k N) ηN)
  (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
  (y : DegreeOneFunctions (localSystems X Z))

/-- **The function of a character**, from one function in rank one. -/
def characterFunction (m : M) : DegreeOneFunctions (localSystems X BM) :=
  inducedDegreeOne X hM hζ (mapDomainBialgHom k (zmultiplesHom M m)) y

/-- Functions of characters are natural. -/
theorem inducedDegreeOne_characterFunction (g : N →+ M) (n : N) :
    inducedDegreeOne X hM hN (mapDomainBialgHom k g) (characterFunction hN hζ y n) =
      characterFunction hM hζ y (g n) := by
  have e : g.comp (zmultiplesHom N n) = zmultiplesHom M (g n) := by ext; simp
  rw [characterFunction, characterFunction, ← e, mapDomainBialgHom_comp,
    inducedDegreeOne_comp hM hN hζ, LinearMap.comp_apply]

/-- Functions of characters at a coordinate one. -/
theorem inducedDegreeOne_eq_self {c : M →+ ℤ} {m : M} (h : c m = 1) :
    inducedDegreeOne X hζ hM (mapDomainBialgHom k c) (characterFunction hM hζ y m) = y := by
  have e : c.comp (zmultiplesHom M m) = .id ℤ := by ext; simpa
  rw [characterFunction, ← LinearMap.comp_apply, ← inducedDegreeOne_comp, ← mapDomainBialgHom_comp,
    e, mapDomainBialgHom_id, inducedDegreeOne_id hζ, LinearMap.id_apply]

variable {y} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- Functions of characters at a coordinate zero. -/
theorem inducedDegreeOne_eq_zero {c : M →+ ℤ} {m : M} (h : c m = 0) :
    inducedDegreeOne X hζ hM (mapDomainBialgHom k c) (characterFunction hM hζ y m) = 0 := by
  obtain ⟨B, η, -, hη, -⟩ := exists_classifyingStack_point k (AddMonoidAlgebra k (Fin 0 → ℤ))
    (isEquivalence_toAnimated k)
  obtain ⟨v, hv⟩ := exists_span_eq_top (functionsInDegreeOne_localSystems X hη (.refl k _))
  have h₀ (x : DegreeOneFunctions (localSystems X B)) : x = 0 := by
    have h : x ∈ Submodule.span (Scalars k) (Set.range v) := hv ▸ Submodule.mem_top
    simpa using h
  have e : c.comp (zmultiplesHom M m) = (0 : (Fin 0 → ℤ) →+ ℤ).comp 0 := by ext; simpa
  rw [characterFunction, ← LinearMap.comp_apply, ← inducedDegreeOne_comp, ← mapDomainBialgHom_comp,
    e, mapDomainBialgHom_comp, inducedDegreeOne_comp hζ hη hζ, LinearMap.comp_apply,
    h₀ (inducedDegreeOne X hη hζ _ _), map_zero]

/-- **The functions of a basis span**, and the coordinates separate functions. -/
theorem span_characterFunction (hy : y ≠ 0) {r : ℕ} (b : Module.Basis (Fin r) ℤ M) :
    Submodule.span (Scalars k) (Set.range fun j => characterFunction hM hζ y (b j)) = ⊤ ∧
      ∀ x, (∀ i, inducedDegreeOne X hζ hM (mapDomainBialgHom k (b.coord i).toAddMonoidHom) x = 0) →
        x = 0 := by
  obtain ⟨v, hv⟩ := exists_span_eq_top (functionsInDegreeOne_localSystems X hM
    (domCongrBialgEquiv k k b.equivFun.toAddEquiv))
  refine Submodule.span_eq_top_of_dual hv hy fun i j => ?_
  split_ifs with h
  · exact inducedDegreeOne_eq_self hM hζ y (by simp [h])
  · exact inducedDegreeOne_eq_zero hM hζ (by simp [h])

/-- **Functions of characters are additive.** -/
theorem characterFunction_add (hy : y ≠ 0) (a b : M) : characterFunction hM hζ y (a + b) =
    characterFunction hM hζ y a + characterFunction hM hζ y b := by
  let L := ULift.{u} (Fin 2 → ℤ)
  obtain ⟨B, η, -, hη, -⟩ := exists_classifyingStack_point k (AddMonoidAlgebra k L)
    (isEquivalence_toAnimated k)
  let v : Module.Basis (Fin 2) ℤ L := (Pi.basisFun ℤ (Fin 2)).map ULift.moduleEquiv.symm
  have h : characterFunction hη hζ y (v 0 + v 1) =
      characterFunction hη hζ y (v 0) + characterFunction hη hζ y (v 1) :=
    sub_eq_zero.1 ((span_characterFunction hη hζ hy v).2 _ fun i => by
      have h₀ : v.coord i (v 0 + v 1) = 1 := by fin_cases i <;> simp
      rw [map_sub, map_add, inducedDegreeOne_eq_self hη hζ y h₀]
      fin_cases i
      · rw [inducedDegreeOne_eq_self hη hζ y (by simp), inducedDegreeOne_eq_zero hη hζ (by simp),
          add_zero, sub_self]
      · rw [inducedDegreeOne_eq_zero hη hζ (by simp), inducedDegreeOne_eq_self hη hζ y (by simp),
          zero_add, sub_self])
  have := congrArg (inducedDegreeOne X hM hη (mapDomainBialgHom k
    (v.constr ℤ ![a, b]).toAddMonoidHom)) h
  rw [map_add, inducedDegreeOne_characterFunction, inducedDegreeOne_characterFunction,
    inducedDegreeOne_characterFunction] at this
  simpa using this

/-- **Functions of degree one along an isogeny.** -/
theorem surjective_inducedDegreeOne [Module.Free ℤ M] [Module.Finite ℤ M] (g : N →+ M)
    [Finite (M ⧸ g.range)] :
    Function.Surjective (inducedDegreeOne X hM hN (mapDomainBialgHom k g)) := by
  obtain ⟨Z, ζ, -, hζ, -⟩ :=
    exists_classifyingStack_point k (AddMonoidAlgebra k ℤ) (isEquivalence_toAnimated k)
  have := nontrivial_degreeOneFunctions_localSystems X hζ
  obtain ⟨y, hy⟩ := exists_ne (0 : DegreeOneFunctions (localSystems X Z))
  let Y : M →+ DegreeOneFunctions (localSystems X BM) :=
    .mk' (characterFunction hM hζ y) (characterFunction_add hM hζ hy)
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← (span_characterFunction hM hζ hy (Module.finBasis ℤ M)).1, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  let m := Module.finBasis ℤ M j
  let n := Nat.card (M ⧸ g.range)
  obtain ⟨f, hf⟩ : n • m ∈ g.range := (QuotientAddGroup.eq_zero_iff _).1 (by
    rw [QuotientAddGroup.mk_nsmul, card_nsmul_eq_zero'])
  have hn : (n : Scalars k) ≠ 0 := natCast_scalars_ne_zero k Nat.card_pos.ne'
  have h : (n : Scalars k) • characterFunction hM hζ y m = inducedDegreeOne X hM hN
      (mapDomainBialgHom k g) (characterFunction hN hζ y f) := by
    rw [inducedDegreeOne_characterFunction, hf, Nat.cast_smul_eq_nsmul]
    exact (map_nsmul Y n m).symm
  exact ⟨(n : Scalars k)⁻¹ • characterFunction hN hζ y f, by
    rw [map_smul, ← h, inv_smul_smul₀ hn]⟩

end

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Functions on the local systems of a torus** come from those of an isogenous torus. -/
theorem surjective_inverseImage_map_torus {M N : Type u} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] [AddCommGroup N] {g : N →+ M} (hfin : Finite (M ⧸ g.range))
    {BM BN : Prestack k} {ηM : classifyingPoints k (AddMonoidAlgebra k M) ⟶ BM.obj}
    {ηN : classifyingPoints k (AddMonoidAlgebra k N) ⟶ BN.obj}
    (hM : IsClassifyingStack k (AddMonoidAlgebra k M) ηM)
    (hN : IsClassifyingStack k (AddMonoidAlgebra k N) ηN) {q : BM ⟶ BN}
    (hq : IsInducedClassifyingMap (AddMonoidAlgebra.mapDomainBialgHom k g) ηM ηN q)
    (K : StableHomotopy (isStableCategory_qcoh (point k))) :
    Function.Surjective fun x : (inverseImage (toPoint (localSystems X BN))).obj K ⟶
        (inverseImage (toPoint _)).obj (hoObj (structureSheaf (point k))) =>
      (inverseImage (localSystemsMap X q)).map x := by
  have := quasicategory_dgAlgebra k
  obtain ⟨O, rfl, hs, ⟨ρ, hρ⟩, hc, hgen, hsh⟩ :=
    exists_scalars_structureSheaf_point (isCoCartesianFamily_moduleFamilyProj k)
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (point k))) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh (point k))) := hs
  obtain ⟨J, n, i, ⟨hi⟩⟩ := exists_isColimit_shifts
    (C := StableHomotopy (isStableCategory_qcoh (point k))) hρ hc hgen hsh K
  have hp {W V : Prestack k} (f : W ⟶ V) :
      PreservesColimitsOfShape (Discrete J) (inverseImage f) :=
    FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _)
      (preservesSmallColimits_underlyingPullback_field f) J
  have h₁ := hp (toPoint (localSystems X BN))
  have h₂ := hp (localSystemsMap X q)
  exact surjective_map_of_isColimit (inverseImage (toPoint (localSystems X BN)))
    (inverseImage (localSystemsMap X q)) hi fun j => surjective_hoPullback_shift
      (functionsInDegreeOne_localSystems X hM
        (domCongrBialgEquiv k k (Module.finBasis ℤ M).equivFun.toAddEquiv))
      (pullDegreeOne_localSystemsMap hM hN hq ▸ surjective_inducedDegreeOne hM hN g) (n j)

end SatakeTheory.MainEquivalence
