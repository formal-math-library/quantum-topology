import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasPoint
import Canon.Lemmas.MainEquivalence.DeepBundles.DoubleCosets

/-!
# Bundles of unipotent radicals without automorphisms

Let `F` be a torsor of the torus of a Borel subgroup on a smooth projective curve such that the
lines of the positive roots have no global sections.  Then `Bun_{N,F}` is an affine space: the
category of its points over algebras has an initial object, over a polynomial algebra.

## Main results

* `ClassicalLanglands.CurveBridge.ker_lineDifference_eq_bot`: no sections on two charts.
* `LanglandsStatement.BunUnipotentPoint.exists_isInitial`: the affine space.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open TopologicalSpace ClassicalLanglands HopfAlgebra BunUnipotent

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (L : X.Modules)
  {U₀ U₁ : X.Opens} {e₀ : Γ(L, U₀)} {e₁ : Γ(L, U₁)} {t : Γ(X, U₀ ⊓ U₁)}

/-- If a module with frames on two opens has no global sections, no functions on the opens give
one. -/
theorem eq_zero_of_frames (hcov : U₀ ⊔ U₁ = ⊤) (he₀ : L.IsTrivializingSection e₀)
    (he₁ : L.IsTrivializingSection e₁)
    (ht : L.presheaf.map (homOfLE inf_le_right).op e₁ =
      t • L.presheaf.map (homOfLE inf_le_left).op e₀) (hL : ∀ s : Γ(L, ⊤), s = 0)
    {x : Γ(X, U₀)} {y : Γ(X, U₁)} (hxy : X.presheaf.map (homOfLE inf_le_left).op x =
      t * X.presheaf.map (homOfLE inf_le_right).op y) : x = 0 ∧ y = 0 := by
  let F : TopCat.Sheaf Ab.{u} X := ⟨L.presheaf, L.isSheaf⟩
  have hglue : L.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op (x • e₀) =
      L.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op (y • e₁) := by
    rw [L.map_smul, L.map_smul, ht, hxy, mul_comm, mul_smul]
  let σ : ∀ b : Bool, Γ(L, bif b then U₀ else U₁) := fun b ↦ match b with
    | true => x • e₀
    | false => y • e₁
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' (fun b : Bool ↦ bif b then U₀ else U₁) ⊤
    (fun b ↦ homOfLE le_top) (by rw [iSup_bool_eq]; exact hcov.ge) σ (fun a b ↦ by
      cases a <;> cases b
      · rfl
      · have h := congrArg (L.presheaf.map (homOfLE (inf_comm U₁ U₀).le).op) hglue.symm
        rw [L.map_map_apply, L.map_map_apply] at h
        exact h
      · exact hglue
      · rfl)
  have h0 : ∀ {U : X.Opens} {e : Γ(L, U)}, L.IsTrivializingSection e → ∀ z : Γ(X, U),
      z • e = 0 → z = 0 := fun {U e} he z hz ↦ (he U le_rfl).1 (by
    have h : L.presheaf.map (homOfLE (le_refl U)).op e = e :=
      ConcreteCategory.congr_hom (L.presheaf.map_id (op U)) e
    simp only [h, hz, zero_smul])
  exact ⟨h0 he₀ x ((hs true).symm.trans (by rw [hL s]; exact map_zero _)),
    h0 he₁ y ((hs false).symm.trans (by rw [hL s]; exact map_zero _))⟩

/-- If a module with frames on two opens has no global sections, its difference map is
injective. -/
theorem ker_lineDifference_eq_bot (hcov : U₀ ⊔ U₁ = ⊤) (he₀ : L.IsTrivializingSection e₀)
    (he₁ : L.IsTrivializingSection e₁)
    (ht : L.presheaf.map (homOfLE inf_le_right).op e₁ =
      t • L.presheaf.map (homOfLE inf_le_left).op e₀) (hL : ∀ s : Γ(L, ⊤), s = 0) :
    LinearMap.ker (lineDifference (R₀ := chartAlg f U₀) (R₁ := chartAlg f U₁)
      (R := chartAlg f (U₀ ⊓ U₁)) (chartAlgRes f inf_le_left) (chartAlgRes f inf_le_right) t) =
      ⊥ :=
  LinearMap.ker_eq_bot'.2 fun ⟨_, _⟩ h ↦
    have h := eq_zero_of_frames L hcov he₀ he₁ ht hL
      (sub_eq_zero.1 ((sub_eq_add_neg _ _).trans h))
    Prod.ext h.1 h.2

end ClassicalLanglands.CurveBridge

namespace BunUnipotent

open AlgebraicGeometry.SplitTorus ClassicalLanglands.CurveBridge

/-- A free extension by no variables is an isomorphism. -/
theorem IsFreeExtension.isIso {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} {j : A ⟶ B}
    {x : Fin 0 → B} (h : IsFreeExtension j x) : IsIso j := by
  obtain ⟨r, ⟨hr, -⟩, -⟩ := h A (𝟙 A) Fin.elim0
  refine ⟨r, hr, (h B j x).unique ⟨?_, fun t ↦ t.elim0⟩ ⟨Category.comp_id j, fun t ↦ t.elim0⟩⟩
  rw [reassoc_of% hr]

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor (scheme k M) C} {U₀ U₁ : C.left.Opens}

/-- Sections of a torus torsor on two affine charts give frames of the line of a character. -/
theorem TwoCharts.exists_frames (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
    (c : TwoCharts M C F (chartAlg C.hom U₀) (chartAlg C.hom U₁) (chartAlg C.hom (U₀ ⊓ U₁))
      (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right))
    (hc₀ : c.chart₀ = chartι h₀) (hc₁ : c.chart₁ = chartι h₁) (χ : M) :
    let L := F.associatedBundle (FDComod.character k χ)
    ∃ (e₀ : Γ(L, U₀)) (e₁ : Γ(L, U₁)), L.IsTrivializingSection e₀ ∧ L.IsTrivializingSection e₁ ∧
      L.presheaf.map (homOfLE inf_le_right).op e₁ =
        (show Γ(C.left, U₀ ⊓ U₁) from c.point (Multiplicative.ofAdd χ)) •
          L.presheaf.map (homOfLE inf_le_left).op e₀ := by
  have h := exists_characterFrames F (openToChart h₀ ≫ c.sect₀) (openToChart h₁ ≫ c.sect₁)
    ((Category.assoc _ _ _).trans ((congrArg (openToChart h₀ ≫ ·)
      (c.sect₀_proj.trans hc₀)).trans (openToChart_chartι h₀)))
    ((Category.assoc _ _ _).trans ((congrArg (openToChart h₁ ≫ ·)
      (c.sect₁_proj.trans hc₁)).trans (openToChart_chartι h₁)))
    (openToChart h₀₁ ≫ charPoint c.point)
    ((openToChart_chartRes_assoc h₁ h₀₁ inf_le_right c.sect₁).symm.trans
      ((openToChart h₀₁ ≫= c.transition).trans ((comp_lift_assoc _ _ _ _).trans
        (congrArg (fun z ↦ lift z _ ≫ F.act)
          (openToChart_chartRes_assoc h₀ h₀₁ inf_le_left c.sect₀))))) χ
  rw [charFun_openToChart h₀₁] at h
  exact h

end BunUnipotent

namespace LanglandsStatement.BunUnipotentPoint

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CharZero k] [Algebra.FiniteType k H]

/-- **`Bun_{N,F}` is an affine space** if the lines of the positive roots have no sections. -/
theorem exists_isInitial [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k (A := H))
    (P : BorelTorus k H X) (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    (F : SchemeTorsor P.torusGroup C)
    (hF : ∀ α ∈ P.positiveRoots,
      ∀ s : Γ(F.associatedBundle (FDComod.character k α), ⊤), s = 0) :
    ∃ (n : ℕ) (a₀ : BunUnipotentPoint P C F),
      a₀.borel.algebra = CommAlgCat.of k (MvPolynomial (Fin n) k) ∧ Nonempty (IsInitial a₀) := by
  classical
  have : IsIntegral C.left := CurveBridge.isIntegral C.hom
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  let _ := HasDerivedCategory.standard C.left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  obtain ⟨U₀, U₁, h₀, h₁, hcov, h₀₁, _, c, hc₀, hc₁⟩ :=
    BunUnipotent.exists_curveTwoCharts (k := k) (C := C) F
  obtain ⟨d, hd⟩ := BunUnipotent.TwoCharts.exists_characterDegree h₀ h₁ h₀₁ hcov c hc₀ hc₁
  obtain ⟨n, hN⟩ := P.exists_hasAtlas_radicalCospan hG _ _ c.point (fun α hα ↦ by
    obtain ⟨e₀, e₁, he₀, he₁, ht⟩ := c.exists_frames h₀ h₁ h₀₁ hc₀ hc₁ α
    exact CurveBridge.ker_lineDifference_eq_bot C.hom _ hcov he₀ he₁ ht (hF α hα))
    (fun α _ ↦ (hd α).2.2.2.1)
  obtain ⟨π⟩ := P.nonempty_presentation_of_twoCharts hG c
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨a₀, ha₀, hpairs⟩ := exists_atlas hA hinj hr c π hN
  have key : ∀ a : BunUnipotentPoint P C F, Nonempty (Unique (a₀ ⟶ a)) := fun a ↦ by
    obtain ⟨b, m₁, m₀, x, hx, hu⟩ := hpairs a
    have : IsIso ((toAlgebra P C F).map m₁) := hx.isIso
    have : IsIso m₁ :=
      have := isStronglyCocartesian m₁
      Functor.IsStronglyCocartesian.isIso_of_base_isIso (toAlgebra P C F)
        ((toAlgebra P C F).map m₁) m₁
    refine ⟨⟨⟨m₀ ≫ inv m₁⟩, fun f ↦ ?_⟩⟩
    obtain ⟨t, ⟨h₁, rfl⟩, -⟩ := hu (𝟙 a) f
    rw [(IsIso.eq_inv_of_hom_inv_id h₁ : t = inv m₁)]
    rfl
  exact ⟨n, a₀, ha₀, ⟨IsInitial.ofUnique (h := fun a ↦ (key a).some) a₀⟩⟩

end LanglandsStatement.BunUnipotentPoint

end
