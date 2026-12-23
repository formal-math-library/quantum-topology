import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.ClosedLifts
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.KernelPoints
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.ReductionImages
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.ReductionPoints
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointsAbove
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.IsogenyPush

/-!
# Characters of the centre and lifts of local systems

Let `G₁ ⟶ G₂` be an isogeny of pinned groups whose kernel `F` lies in the centre, and let `e₁` and
`e₂` be the left adjoints of Langlands functors.  Inverse images of crystals, and of sheaves along
the map of the dual groups, compare them.  A character of the centre of `G₁` *lives* at a local
system if its part of the vacuum object has maps to the values there.

## Main results

* `SatakeTheory.MainEquivalence.exists_reduction_of_not_isKilledAt`: if a character that `F` does not
  see lives at a local system, the local system lifts to the dual group of `G₂`.
* `SatakeTheory.MainEquivalence.mem_range_of_not_isKilledAt`: if the left adjoints are bijective on
  sections at a local system and at a lift of it, only characters that `F` does not see live there.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory SSet InfinityCat DerivedGeometry Limits
  DerivedGeometry.Prestack ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra
  SatakeTheory.CoarseFunctor AlgebraicGeometry.SchemeTorsor
open scoped MonObj IsMulCommutative
open _root_.MainEquivalence (IsIsogeny)

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

section Centre

variable {C : Type*} [Category* C] {k : Type*} [Field k] [Preadditive C] [Linear k C]

/-- The average of the elements of a group fixes the maps that they fix. -/
theorem comp_centreAverage_eq [CharZero k] [IsIdempotentComplete C] {F : Type*} [Group F] [Finite F]
    (ρ : F →* CatCenter C) {M N : C} {a : M ⟶ N} (h : ∀ z, (ρ z).app M ≫ a = a) :
    a ≫ (centreAverage k ρ).app N = a := by
  rw [← fixedPartπ_ι]
  exact comp_fixedPartπ_ι k ρ fun z => ((ρ z).naturality a).trans (h z)

/-- A group acts on its isotypic parts by their characters. -/
theorem app_comp_centreAverage {F : Type*} [CommGroup F] [Finite F] (ρ : F →* CatCenter C)
    (χ : F →* kˣ) (M : C) (z : F) : (ρ z).app M ≫ (centreAverage k (twistAction ρ χ)).app M =
      (χ z : k) • (centreAverage k (twistAction ρ χ)).app M := by
  have h := congrArg (fun β : CatCenter C => β.app M)
    ((mul_comm _ _).trans (centreAverage_mul k (twistAction ρ χ) z))
  simp only [CatCenter.mul_app, twistAction_app, Linear.smul_comp] at h
  exact (inv_smul_eq_iff₀ (χ z).ne_zero).1 h

end Centre

section Adjunctions

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] {e : A ⥤ B}
  {q : A ⥤ A'} {e' : A' ⥤ B'} {O E : A} {w : O ⟶ E}

/-- Maps on which an element of the centre acts by a scalar vanish where it acts trivially. -/
theorem map_map_eq_zero_of_smul {k : Type*} [Field k] [Preadditive B] [Linear k B] [Preadditive B']
    {p : B' ⥤ B} [p.Additive] {v : e ⟶ q ⋙ e' ⋙ p} (hv : p.IsUniversalArrowTo (v.app O))
    {β : CatCenter B} (hβ : ∀ M, β.app (p.obj M) = 𝟙 _) {c : k} (hc : c ≠ 1)
    (hw : β.app (e.obj O) ≫ e.map w = c • e.map w) : e'.map (q.map w) = 0 := by
  have h₁ : c • (e.map w ≫ v.app E) = e.map w ≫ v.app E := by
    rw [← Linear.smul_comp, ← hw, Category.assoc]
    exact (β.naturality (e.map w ≫ v.app E)).symm.trans
      ((congrArg (_ ≫ ·) (hβ _)).trans (Category.comp_id _))
  have h₂ : (c - 1) • (e.map w ≫ v.app E) = 0 := by rw [sub_smul, one_smul, h₁, sub_self]
  refine (hv _).1 (((v.naturality w).symm.trans
    ((smul_eq_zero.1 h₂).resolve_left (sub_ne_zero.2 hc))).trans ?_)
  simp

/-- Maps to a direct image are zero if their inverse images vanish under a functor that is injective
on maps to the object. -/
theorem eq_zero_of_map_map_eq_zero [Preadditive A] [Preadditive A'] [Preadditive B'] [e'.Additive]
    {q' : A' ⥤ A} [q.Additive] (adj : q ⊣ q') (h : e'.map (q.map w) = 0) {M : A'} (m : E ≅ q'.obj M)
    (hM : ∀ a : q.obj O ⟶ M, e'.map a = 0 → a = 0) : w = 0 := by
  have h₁ : (adj.homEquiv O M).symm (w ≫ m.hom) = 0 := hM _ (by
    rw [adj.homEquiv_naturality_left_symm, e'.map_comp, h, zero_comp])
  refine (cancel_mono m.hom).1 ((adj.homEquiv O M).symm.injective (h₁.trans ?_))
  rw [zero_comp]
  exact (adj.homAddEquiv O M).symm.map_zero.symm

end Adjunctions

theorem pointCharacter_zero {k A : Type u} [Field k] [AddCommGroup A] :
    pointCharacter (k := k) (0 : A) = 1 := by
  ext z
  rw [val_pointCharacter, ← AddMonoidAlgebra.one_def, map_one, MonoidHom.one_apply, Units.val_one]

variable {k : Type u} [Field k]

/-- Inverse images of sheaves on perfect stacks have right adjoints. -/
theorem exists_hoPull_adjunction [CharZero k] {Y Z : Prestack k} (hY : IsPerfectArtinStack Y)
    (hZ : IsPerfectArtinStack Z) (q : Z ⟶ Y) : ∃ q', Nonempty (hoPull q ⊣ q') := by
  obtain ⟨R, ⟨adj⟩⟩ := IsCompactlyGenerated.exists_adjunction
    (K := ⟨QCoh Y, (isStableCategory_qcoh Y).quasicategory⟩)
    (L := ⟨QCoh Z, (isStableCategory_qcoh Z).quasicategory⟩) hY.2.1 hZ.2.1
    ⟨underlyingPullback q⟩ (preservesSmallColimits_underlyingPullback_field q)
  exact ⟨_, ⟨adj.homotopyCategoryAdjunction⟩⟩

variable [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H₁ H₂ Λ₁ Λ₂ Hd₁ Hd₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂]
  [CommRing Hd₁] [HopfAlgebra k Hd₁] [Algebra.FiniteType k Hd₁] [ConnectedSpace (PrimeSpectrum Hd₁)]
  [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {φ : H₂ →ₐc[k] H₁} {g : Λ₂ →+ Λ₁}
  (h : IsIsogeny P₁ P₂ φ g) (hs : P₁.simpleRoots ⊆ g.range)
  (hj : SchemeTorsor.IsCentralPoint (kernelInclusion P₁ g))
  (hZ : SchemeTorsor.IsCentralPoint (centreMap P₁))
  (hd₁ : IsReductive k Hd₁) (hd₂ : IsReductive k Hd₂) {φd : Hd₁ →ₐc[k] Hd₂}
  {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂} {r : D₂.BG ⟶ D₁.BG}
  (hr : IsInducedClassifyingMap φd D₂.η D₁.η r) {p : D₂.Crystals ⥤ D₁.Crystals}
  {v : D₁.e ⟶ hoPull (localSystemsMap X r) ⋙ D₂.e ⋙ p}
  {f₁ : Over.mk (nerveMap (localSystemAlgebras X Hd₁) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D₁.LS.obj} (hf₁ : IsLocalSystemDictionary D₁.η f₁) [Finite (CentrePoints P₁)]

include h hs hd₁ hd₂ hr hf₁

/-- **A local system at which a character of a quotient of `G` lives** lifts to the dual group of
the quotient. -/
theorem exists_reduction_of_not_isKilledAt [p.Additive]
    {t : hoPull (localSystemsMap X r) ⋙ D₂.e ⋙ p ⟶ D₁.e}
    (ht : ∀ E, v.app E ≫ t.app E = (centreAverage k (centralAction hj fun z =>
      bunCentre_mem_lineStabiliser hj z D₁.isDetLine)).app (D₁.e.obj E))
    {A : LocalSystemPoint X ((Spec (.of Hd₁)).asOver (Spec (.of k)))} (hA : IsClosedPoint A)
    {y : Λ₂} (hy : ¬ D₁.IsKilledAt f₁ (D₁.projector hZ (centreCharacter P₁ (g y))) A) :
    ∃ a : Reduction φd X, IsClosedPoint a.bundle ∧ Nonempty (A ⟶ a.bundle) := by
  by_contra hcon
  have : Algebra.Smooth k Hd₁ := hd₁.1
  have := h.finite_quotient
  have := finite_points (k := k) (Λ₁ ⧸ g.range)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D₁.L) (hD := isStableCategory_qcoh D₁.LS)
    D₁.preservesSmallColimits
  let := D₁.adj.leftAdjointCommShift ℤ
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D₂.L) (hD := isStableCategory_qcoh D₂.LS)
    D₂.preservesSmallColimits
  have := D₂.adj.left_adjoint_additive
  have hLS := isPerfectArtinStack_localSystems (X := X) hd₁ D₁.isClassifyingStack
  refine hy fun N hN i a => ?_
  -- the inverse image is zero
  have hq : IsZero ((hoPull (localSystemsMap X r)).obj (N⟦i⟧)) := by
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
      (hC := isStableCategory_qcoh D₁.LS) (hD := isStableCategory_qcoh D₂.LS)
      (preservesSmallColimits_underlyingPullback_field (localSystemsMap X r))
    refine .of_iso (Functor.map_isZero (shiftFunctor _ i) ?_)
      ((hoPull (localSystemsMap X r)).commShiftIso i |>.app N)
    by_contra hN'
    obtain ⟨K, ζ, hK, hζ, ⟨e⟩⟩ := exists_fieldPoint_of_not_isZero hLS.1.2.1 _ hN hN'
    obtain ⟨a, ha, ⟨m⟩⟩ := exists_reduction_of_edge hd₁ D₁.isClassifyingStack D₂.isClassifyingStack
      hf₁ hr hK hζ e
    exact hcon (exists_reduction_of_isField hd₂ ha hA m)
  have hv₀ : v.app (N⟦i⟧) = 0 := by
    have h₀ := (D₂.e.map_isZero hq).eq_of_src (𝟙 _) 0
    have h₁ := congrArg (v.app (N⟦i⟧) ≫ p.map ·) h₀
    simpa using h₁
  have ha := comp_centreAverage_eq (k := k) (centralAction hj fun z =>
        bunCentre_mem_lineStabiliser hj z D₁.isDetLine)
    (a := (D₁.projector hZ (centreCharacter P₁ (g y)) ≫ a) ≫ (D₁.e.commShiftIso i).inv.app N)
    fun z => by
      obtain ⟨z', hz, e⟩ := exists_centralAction_eq D₁ hs hj hZ z
      have h₁ : centreCharacter P₁ (g y) z' = 1 := by
        have h₂ : (g y : Λ₁ ⧸ g.range) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).2 (AddMonoidHom.mem_range.2 ⟨y, rfl⟩)
        rw [hz, h₂, pointCharacter_zero, MonoidHom.one_apply]
      have h₂ := app_comp_centreAverage (k := k) (D₁.centreAction hZ) (centreCharacter P₁ (g y))
        D₁.vacuum z'
      rw [h₁, Units.val_one, one_smul] at h₂
      rw [e, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun b => (b ≫ a) ≫ _) h₂
  have h' : (centreAverage k (centralAction hj fun z =>
        bunCentre_mem_lineStabiliser hj z D₁.isDetLine)).app (D₁.e.obj (N⟦i⟧)) = 0 := by
    rw [← ht, hv₀, zero_comp]
  exact (cancel_mono _).1 ((ha.symm.trans ((congrArg (_ ≫ ·) h').trans comp_zero)).trans
    zero_comp.symm)

variable
  {f₂ : Over.mk (nerveMap (localSystemAlgebras X Hd₂) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D₂.LS.obj} (hf₂ : IsLocalSystemDictionary D₂.η f₂)

include hf₂

/-- **At a local system with a lift** only characters of the quotient live, if the left adjoints are
bijective on the sections at both. -/
theorem mem_range_of_not_isKilledAt [p.Additive] (hv : p.IsUniversalArrowTo (v.app D₁.unit))
    (hp : ∀ M z, (centralAction hj (fun z => bunCentre_mem_lineStabiliser hj z D₁.isDetLine) z).app
      (p.obj M) = 𝟙 _) {a : Reduction φd X} (ha : IsField a.bundle.toBunPoint.algebra)
    (hu₁ : HasUnitAt D₁.e f₁ a.bundle) (hu₂ : HasUnitAt D₂.e f₂ a.small) {x : Λ₁}
    (hx : ¬ D₁.IsKilledAt f₁ (D₁.projector hZ (centreCharacter P₁ x)) a.bundle) : x ∈ g.range := by
  by_contra hxg
  have : Algebra.Smooth k Hd₁ := hd₁.1
  have : Algebra.Smooth k Hd₂ := hd₂.1
  have := h.finite_quotient
  -- a point of the kernel at which the character is not trivial
  obtain ⟨z, hz⟩ : ∃ z, pointCharacter (k := k) (x : Λ₁ ⧸ g.range) z ≠ 1 := by
    by_contra! hz
    exact hxg ((QuotientAddGroup.eq_zero_iff x).1 (eq_zero_of_pointCharacter_eq_one
      (MonoidHom.ext hz)))
  obtain ⟨z', hz', e⟩ := exists_centralAction_eq D₁ hs hj hZ z
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D₁.L) (hD := isStableCategory_qcoh D₁.LS)
    D₁.preservesSmallColimits
  let := D₁.adj.leftAdjointCommShift ℤ
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D₂.L) (hD := isStableCategory_qcoh D₂.LS)
    D₂.preservesSmallColimits
  have := D₂.adj.left_adjoint_additive
  have := D₁.adj.left_adjoint_additive
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh D₁.LS)
    (hD := isStableCategory_qcoh D₂.LS)
    (preservesSmallColimits_underlyingPullback_field (localSystemsMap X r))
  obtain ⟨q', ⟨adj⟩⟩ := exists_hoPull_adjunction
    (isPerfectArtinStack_localSystems (X := X) hd₁ D₁.isClassifyingStack)
    (isPerfectArtinStack_localSystems (X := X) hd₂ D₂.isClassifyingStack) (localSystemsMap X r)
  let := adj.rightAdjointCommShift ℤ
  refine hx fun N hN i b => ?_
  obtain ⟨w, hw⟩ := (hu₁ N hN i).2
    ((D₁.projector hZ (centreCharacter P₁ x) ≫ b) ≫ (D₁.e.commShiftIso i).inv.app N)
  have hb : (centralAction hj (fun z => bunCentre_mem_lineStabiliser hj z D₁.isDetLine) z).app
      (D₁.e.obj D₁.unit) ≫ D₁.e.map w = (centreCharacter P₁ x z' : k) • D₁.e.map w := by
    have h₂ := congrArg (fun c => (c ≫ b) ≫ (D₁.e.commShiftIso i).inv.app N)
      (app_comp_centreAverage (k := k) (D₁.centreAction hZ) (centreCharacter P₁ x) D₁.vacuum z')
    rw [hw, e, ← Category.assoc, ← Category.assoc]
    refine h₂.trans ?_
    rw [Linear.smul_comp, Linear.smul_comp]
    rfl
  have h₃ := map_map_eq_zero_of_smul hv (fun M => hp M z)
    (fun h₅ => hz (by rw [← hz']; exact Units.ext h₅)) hb
  obtain ⟨M, hM, ⟨m⟩⟩ := exists_pointImages_small hd₁ D₁.isClassifyingStack hr hf₁ hf₂ hd₂
    D₂.isClassifyingStack a ha adj hN
  have hO : D₂.unit = (hoPull (localSystemsMap X r)).obj D₁.unit := (hoPull_obj_unitObject _).symm
  have hw₀ := eq_zero_of_map_map_eq_zero adj h₃ (M := M⟦i⟧)
    ((shiftFunctor _ i).mapIso m ≪≫ ((q'.commShiftIso i).app M).symm) fun c hc =>
      (cancel_epi (eqToHom hO)).1 (((hu₂ M hM i).1 ((D₂.e.map_comp _ _).trans ((congrArg (_ ≫ ·)
        hc).trans (comp_zero.trans (D₂.e.map_zero _ _).symm)))).trans comp_zero.symm)
  have h₄ := hw.symm.trans ((congrArg D₁.e.map hw₀).trans (D₁.e.map_zero _ _))
  exact (cancel_mono _).1 (h₄.trans zero_comp.symm)

end SatakeTheory.MainEquivalence

end
