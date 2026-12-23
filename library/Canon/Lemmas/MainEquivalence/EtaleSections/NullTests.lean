import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.EtaleLift.CotangentTests
import Canon.Lemmas.MainEquivalence.EtaleSections.UniversalSquares

/-!
# Null tests from injective transport

Let `f` be a left fibration over points of dg algebras.  A cell extension that carries a universal
point of `f` under a point over `R` passes the tests of étaleness when transport of `f` is injective
along nil-thickenings: the maps to a split square-zero extension are separated by the projection.

## Main results

* `MainEquivalence.nullTests_of_isTransportInjective`
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SimplicialCategory SSet
open InfinityCat CoherentNerve TrivSqZeroExt CommDGAlgCat DerivedGeometry DirectSum

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k]

/-- The projection from a resolution of a split square-zero extension is surjective on `H₀`, with a
nil kernel there. -/
theorem mapZeroHomology_resolution {B Z Y : CommDGAlgCat.{u} k} {q : Z ⟶ Y} {p : Y ⟶ B} {h : B ⟶ Z}
    (hker : ∀ a, q.hom.toAlgHom a = 0 → Z.obj.d a = 0 →
      ∃ c, q.hom.toAlgHom c = 0 ∧ Z.obj.d c = a)
    (hp : ∀ x y, p.hom.toAlgHom x = 0 → p.hom.toAlgHom y = 0 → x * y = 0)
    (hh : h ≫ q ≫ p = 𝟙 B) :
    Function.Surjective (mapZeroHomology (q ≫ p)) ∧
      ∀ x, mapZeroHomology (q ≫ p) x = 0 → IsNilpotent x := by
  have hs : ∀ b, p.hom.toAlgHom (q.hom.toAlgHom (h.hom.toAlgHom b)) = b := fun b =>
    congrArg (fun f : B ⟶ B => f.hom.toAlgHom b) hh
  constructor
  · intro b
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := B.zeroBoundaries) b
    exact ⟨Z.toZeroHomology (zeroCyclesMap h z), congrArg B.toZeroHomology (Subtype.ext (hs z.1))⟩
  · intro x hx
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := Z.zeroBoundaries) x
    obtain ⟨b, hb, hbz⟩ := Ideal.Quotient.eq_zero_iff_mem.1
      (show B.toZeroHomology (zeroCyclesMap (q ≫ p) z) = 0 from hx)
    let e : zeroCycles Z := ⟨Z.obj.d (h.hom.toAlgHom b), by
      simpa using Z.obj.d_mem (h.hom.map_mem hb), Z.obj.d_d _⟩
    have he : Z.toZeroHomology e = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 ⟨h.hom.toAlgHom b, h.hom.map_mem hb, rfl⟩
    have hw : p.hom.toAlgHom (q.hom.toAlgHom (z - e).1) = 0 := by
      show p.hom.toAlgHom (q.hom.toAlgHom (z.1 - Z.obj.d (h.hom.toAlgHom b))) = 0
      rw [map_sub, map_sub, q.hom.map_d, p.hom.map_d, hs, hbz]
      exact sub_self _
    obtain ⟨c, -, hc⟩ := hker ((z - e) * (z - e)).1
      ((map_mul q.hom.toAlgHom _ _).trans (hp _ _ hw hw)) ((z - e) * (z - e)).2.2
    refine ⟨2, ?_⟩
    have hz : Ideal.Quotient.mk Z.zeroBoundaries z = Z.toZeroHomology (z - e) := by
      rw [map_sub, he, sub_zero]
      rfl
    rw [hz, pow_two, ← map_mul]
    refine Ideal.Quotient.eq_zero_iff_mem.2 ⟨(decompose Z.obj.deg c 1).1,
      (decompose Z.obj.deg c 1).2, ?_⟩
    rw [CommDGAlgCat.d_decompose, hc, sub_self]
    exact decompose_of_mem_same _ ((z - e) * (z - e)).2.1

variable [Algebra ℚ k] {R : SemifreeObj k} (E : CellExtension R.1) {T : Type u} [CommRing T]
  [Algebra k T] {ε : E.total.obj.carrier →ₐ[k] T}
  (hε₀ : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ E.total.obj.deg n, ε x = 0)
  (hεd : ∀ x, ε (E.total.obj.d x) = 0) {S H : SSet.{u + 1}} {q : S ⟶ DGAlgebra k} {f : H ⟶ S}
  (hf : leftFibrations f) {s : S _⦋0⦌} {L : nerve (Under R) ⟶ underObjects (𝟙 S) s}
  (hL : L ≫ underArrow s ≫ (ihom Δ[1]).map q =
    nerveMap (underToArrow R) ≫ strictArrows (SemifreeObj k))
  {c : (underObjects f s) _⦋0⦌} (hc : IsStronglyInitial c)
  (hcL : (underObjects.toArrowsUnder f s).app _ c = L.app _ (ComposableArrows.mk₀
    (Under.mk (homOfMap E.incl : R ⟶ E.semifreeTotal))))
  (hinj : ∀ ⦃X Y : Under R⦄ (π : X ⟶ Y) (p : X.right.1 ⟶ Y.right.1), π.right = homOfMap p →
    Function.Surjective (mapZeroHomology p) → (∀ x, mapZeroHomology p x = 0 → IsNilpotent x) →
    IsTransportInjective f ((underObjects.base (𝟙 S) s).app _ ((nerve.edgeMk π).map L).edge))

include hf hL hc hcL hinj

/-- **The homotopy of a test from injective transports.** -/
theorem exists_path_testHom_of_isTransportInjective [Quasicategory S]
    {N : Type u} [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
    [IsScalarTower k T N] {j : ℤ} (hj : 0 ≤ j) {D : E.total.obj.carrier →ₗ[k] N}
    (hD : IsDerivationInto E.incl ε D j) (hDd : ∀ x, D (E.total.obj.d x) = 0) :
    ∃ H : E.total ⟶ PathForms.obj (squareZeroShift k T N j),
      E.incl ≫ H = E.incl ≫ testHom hε₀ hεd hD hDd ≫ PathForms.const _ ∧
        (∀ x, (PathForms.eval _ 0).hom.toAlgHom (H.hom.toAlgHom x) =
          (inl (ε x) : TrivSqZeroExt T N)) ∧
        H ≫ PathForms.eval _ 1 = testHom hε₀ hεd hD hDd := by
  let B : SemifreeObj k := E.semifreeTotal
  let A := augmentedShift N j hε₀ hεd
  let s₀ := augmentedShiftBase (ε := ε) (N := N) (j := j) hε₀ hεd
  let s₁ := testSection hε₀ hεd hD hDd
  let Y := squareZeroShift k T N j
  let g : A ⟶ Y := augmentedShiftMap N j hε₀ hεd
  have hR : ∀ m : ℤ, m < 0 → ∀ a ∈ R.1.obj.deg m, a = 0 := fun m hm a ha =>
    (FreeGenerators.nonempty_of_isSemifree R.2).some.eq_zero_of_neg hm ha
  have hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.1.obj.deg m, a = 0 := fun m hm a ha =>
    (FreeGenerators.nonempty_of_isSemifree B.2).some.eq_zero_of_neg hm ha
  have hA : ∀ m : ℤ, m < 0 → ∀ a ∈ A.obj.deg m, a = 0 := fun m hm a ha =>
    TrivSqZeroExt.ext (hB m hm _ ha.1) (ha.2 (by omega))
  let Z : SemifreeObj k := ⟨semifreeResolution A, isSemifree_semifreeResolution A⟩
  let r : Z.1 ⟶ A := resolutionProj A
  have hsurj := surjective_resolutionProj A hA
  have hker := resolutionProj_exists_primitive A
  obtain ⟨ρ, hρ⟩ := exists_map_over (X := R) (Y := Z) hsurj hker (E.incl ≫ s₀)
  have lift : ∀ F : E.total ⟶ A, E.incl ≫ F = E.incl ≫ s₀ →
      ∃ h : B.1 ⟶ Z.1, E.incl ≫ h = ρ ∧ h ≫ r = F := fun F hF =>
    E.hasSectionLifts hR r
      (fun m b hb => CellExtension.Factorization.exists_proj_eq (fromGround A) hA m b hb)
      (fun m a ha h₁ h₂ => CellExtension.Factorization.exists_primitive (fromGround A)
        groundAlgebra_deg_eq_zero m a ha h₁ h₂) ρ F (hρ.trans hF.symm)
  obtain ⟨h₀, h₀R, h₀r⟩ := lift s₀ rfl
  obtain ⟨h₁, h₁R, h₁r⟩ := lift s₁ (comp_testSection hε₀ hεd hD hDd)
  let p : Z.1 ⟶ B.1 := r ≫ augmentedShiftFst hε₀ hεd
  have h₀p : h₀ ≫ p = 𝟙 B.1 := by
    rw [← Category.assoc, h₀r]
    exact augmentedShiftBase_fst hε₀ hεd
  have h₁p : h₁ ≫ p = 𝟙 B.1 := by
    rw [← Category.assoc, h₁r]
    exact testSection_fst hε₀ hεd hD hDd
  obtain ⟨hs, hn⟩ := mapZeroHomology_resolution hker
    (augmentedShiftFst_mul_eq_zero hε₀ hεd) h₀p
  have hw : ∀ {h : B.1 ⟶ Z.1}, E.incl ≫ h = ρ → homOfMap (X := R) (Y := B) E.incl ≫
      homOfMap (X := B) (Y := Z) h = homOfMap (X := R) (Y := Z) ρ := fun {h} hh =>
    (homOfMap_comp (X := R) (Y := B) (Z := Z) E.incl h).symm.trans (congrArg homOfMap hh)
  have hp : ∀ {h : B.1 ⟶ Z.1}, h ≫ p = 𝟙 B.1 →
      homOfMap (X := B) (Y := Z) h ≫ homOfMap (X := Z) (Y := B) p = 𝟙 B := fun {h} hh =>
    (homOfMap_comp (X := B) (Y := Z) (Z := B) h p).symm.trans
      ((congrArg homOfMap hh).trans homOfMap_id)
  obtain ⟨a, b, ha, hb, hab⟩ := exists_squareClass_eq_of_sections hf hL hc hcL (hw h₀R) (hw h₁R)
    (hp h₀p) (hp h₁p) fun π hπ => hinj π p hπ hs hn
  have hg : (E.incl ≫ s₀) ≫ g = E.incl ≫ testHom hε₀ hεd hD hDd := by
    rw [← testSection_map hε₀ hεd hD hDd, ← comp_testSection hε₀ hεd hD hDd, Category.assoc]
  obtain ⟨K, hKR, hK₀, hK₁⟩ := exists_path_of_squareClass (B := B) E.incl (r ≫ g) (ρ := ρ)
    (E.fibration_mapsPrecomp_incl hR Y) (fun v => exists_eq_const_of_map_base hR
      (v ≫ (tensorFormsHom (ρ ≫ r ≫ g)).app (op ⦋1⦌)) (by
        have hb : (ρ ≫ r ≫ g) ≫ squareZeroShiftBase k T N j = ρ ≫ r ≫ g := by
          rw [← Category.assoc, hρ, hg]
          refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun r => ?_))
          show (squareZeroShiftBase k T N j).hom.toAlgHom
            ((testHom hε₀ hεd hD hDd).hom.toAlgHom (E.incl.hom.toAlgHom r)) =
            (testHom hε₀ hεd hD hDd).hom.toAlgHom (E.incl.hom.toAlgHom r)
          rw [testHom_apply, hD.map_image, squareZeroShiftBase_apply]
          simp
          rfl
        exact (Category.assoc _ _ _).trans (congrArg (v ≫ ·)
          ((congrArg (fun f : tensorForms R.1 ⟶ tensorForms Y => f.app (op ⦋1⦌))
            (tensorFormsHom_comp (ρ ≫ r ≫ g) (squareZeroShiftBase k T N j))).symm.trans
            (congrArg (fun f : R.1 ⟶ Y => (tensorFormsHom f).app (op ⦋1⦌)) hb))))) a b ha hb hab
  have hr₁ : h₁ ≫ r ≫ g = testHom hε₀ hεd hD hDd := by
    rw [← Category.assoc, h₁r]
    exact testSection_map hε₀ hεd hD hDd
  refine ⟨K, hKR.trans (congrArg (E.incl ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) hr₁))), fun x => ?_, hK₁.trans hr₁⟩
  refine (congrArg (fun f : E.total ⟶ Y => f.hom.toAlgHom x) (hK₀.trans ?_)).trans
    (augmentedShiftBase_map_apply hε₀ hεd x)
  rw [← Category.assoc, h₀r]

include hε₀ hεd in
/-- **Tests are null when transports along nil-thickenings are injective.** -/
theorem nullTests_of_isTransportInjective [Quasicategory S] {j : ℤ} (hj : 0 ≤ j) :
    NullTests E.incl ε j :=
  nullTests_of_homotopy (E.eq_zero_of_neg fun _ hm _ ha =>
      (FreeGenerators.nonempty_of_isSemifree R.2).some.eq_zero_of_neg hm ha) hε₀ hεd
    fun _ _ _ _ _ _ _ _ hD hDd =>
      exists_path_testHom_of_isTransportInjective E hε₀ hεd hf hL hc hcL hinj hj hD hDd

end MainEquivalence
