import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Support
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateSupport
import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.SupportCover
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Direct images of objects supported on a subscheme closed over the target

Let `m : P ⟶ Q` be smooth and let `Z` be closed in `P` and in `Q`. For `N` supported on `Z` a map
`η : 𝟭 ⟶ m^! m_*` which is non-zero at direct images of points identifies maps out of `m_* N` with
maps into extraordinary inverse images. Over an affine open of `Q` the part of `Z` lies in an
affine open of `P`, which is closed in a product with affine space over `Q` so that this part lies
on a section; there both sides are maps out of the inverse image along the section, and these
agree because they agree at points.

## Main results

* `SatakeTheory.TraceOperations.bijective_diagonalUnit_comp`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : SmoothVariety k}

/-- Points with the same image are equal. -/
theorem point_ext_pointImage {x y : point ⟶ X} (h : pointImage x = pointImage y) : x = y := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  refine ext_of_apply_closedPoint_eq X.obj.hom (Over.w x.hom) (Over.w y.hom) ?_
  exact ((congrArg (toSchemeHom x) (Subsingleton.elim _ _)).trans h).trans
    (congrArg (toSchemeHom y) (Subsingleton.elim _ _))

/-- **An affine open of the source as a closed subvariety with a section.** If the part of `Z`
over an affine open `W` lies in an affine open `Ω`, then `Ω` is closed in a variety over `W` with a
section through the points of `Z`. -/
theorem exists_embedding_section (m : X ⟶ Y) {Z : Scheme.{u}} (i : Z ⟶ X.obj.left)
    [IsClosedImmersion (i ≫ toSchemeHom m)] (W : Y.obj.left.Opens) (hW : IsAffineOpen W)
    (Ω : X.obj.left.Opens) (hΩ : IsAffineOpen Ω) (hΩW : Ω ≤ toSchemeHom m ⁻¹ᵁ W)
    (hZ : i ⁻¹ᵁ Ω = (i ≫ toSchemeHom m) ⁻¹ᵁ W) :
    ∃ (R : SmoothVariety k) (r : R ⟶ restrictOpen Y W) (s : restrictOpen Y W ⟶ R)
      (e : restrictOpen X Ω ⟶ R), IsClosedImmersion (toSchemeHom e) ∧ s ≫ r = 𝟙 _ ∧
      e ≫ r = restrictHom m W Ω hΩW ∧
      ∀ x : point ⟶ restrictOpen X Ω, pointImage (x ≫ openInclusion X Ω) ∈ Set.range i →
        x ≫ e = (x ≫ restrictHom m W Ω hΩW) ≫ s := by
  have hΩ' : IsAffine Ω.toScheme := hΩ
  have hW' : IsAffine W.toScheme := hW
  let f : Ω.toScheme ⟶ Spec (.of k) := Ω.ι ≫ X.obj.hom
  have hX := X.property.1
  have hft : f.appTop.hom.FiniteType :=
    HasRingHomProperty.appTop @LocallyOfFiniteType f inferInstance
  let := f.appTop.hom.toAlgebra
  obtain ⟨S, hS⟩ := (show Algebra.FiniteType Γ(Spec (.of k), ⊤) Γ(Ω.toScheme, ⊤) from hft).1
  let n : Type u := ↥S
  let A : SmoothVariety k :=
    ⟨Over.mk (𝔸(n; Spec (.of k)) ↘ Spec (.of k)),
      (AffineSpace.smoothOfRelativeDimension_over n (Spec (.of k))).smooth _ _,
      inferInstanceAs (IsSeparated (𝔸(n; Spec (.of k)) ↘ Spec (.of k))),
      inferInstanceAs (QuasiCompact (𝔸(n; Spec (.of k)) ↘ Spec (.of k)))⟩
  let v : n → Γ(Ω.toScheme, ⊤) := Subtype.val
  let a : restrictOpen X Ω ⟶ A :=
    ObjectProperty.homMk (Over.homMk (AffineSpace.homOfVector f v)
      (AffineSpace.homOfVector_over f v))
  have ha : IsClosedImmersion (toSchemeHom a) := by
    change IsClosedImmersion (AffineSpace.homOfVector f v)
    refine IsClosedImmersion.of_surjective_of_isAffine _ fun x => ?_
    have hx : x ∈ Algebra.adjoin Γ(Spec (.of k), ⊤) (S : Set Γ(Ω.toScheme, ⊤)) := hS ▸ trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact ⟨_, AffineSpace.homOfVector_appTop_coord f v ⟨x, hx⟩⟩
    | algebraMap c =>
      refine ⟨(𝔸(n; Spec (.of k)) ↘ Spec (.of k)).appTop c, ?_⟩
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, AffineSpace.homOfVector_over]
      rfl
    | add x y _ _ hx hy =>
      obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy; exact ⟨x + y, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy; exact ⟨x * y, map_mul _ _ _⟩
  -- the coordinates of the part of `Z` extend to `W`
  let V : Z.Opens := (i ≫ toSchemeHom m) ⁻¹ᵁ W
  let c : V.toScheme ⟶ Ω.toScheme := i.resLE Ω V hZ.ge
  let g : V.toScheme ⟶ W.toScheme := (i ≫ toSchemeHom m) ∣_ W
  have hg : IsClosedImmersion g := IsZariskiLocalAtTarget.restrict ‹_› W
  choose w hw using fun j : n =>
    (IsClosedImmersion.isAffine_surjective_of_isAffine g).2 (c.appTop (v j))
  let b : restrictOpen Y W ⟶ A :=
    ObjectProperty.homMk (Over.homMk (AffineSpace.homOfVector (W.ι ≫ Y.obj.hom) w)
      (AffineSpace.homOfVector_over _ w))
  have hcg : g ≫ toSchemeHom b = c ≫ toSchemeHom a := by
    change g ≫ AffineSpace.homOfVector _ w = c ≫ AffineSpace.homOfVector f v
    refine (AffineSpace.comp_homOfVector _ _ _).trans
      ((congrArg₂ AffineSpace.homOfVector ?_ (funext hw)).trans
        (AffineSpace.comp_homOfVector _ _ _).symm)
    calc g ≫ W.ι ≫ Y.obj.hom = (g ≫ W.ι) ≫ Y.obj.hom := (Category.assoc _ _ _).symm
      _ = V.ι ≫ i ≫ toSchemeHom m ≫ Y.obj.hom := by
        rw [morphismRestrict_ι, Category.assoc, Category.assoc]
      _ = (c ≫ Ω.ι) ≫ X.obj.hom := by
        rw [Scheme.Hom.resLE_comp_ι, Category.assoc, Over.w m.hom]
      _ = c ≫ f := Category.assoc _ _ _
  let mΩ := restrictHom m W Ω hΩW
  obtain ⟨e, he₁, he₂⟩ := exists_lift (toPoint A) (toPoint (restrictOpen Y W)) a mΩ
    ((eq_toPoint _).trans (eq_toPoint _).symm)
  obtain ⟨s, hs₁, hs₂⟩ := exists_lift (toPoint A) (toPoint (restrictOpen Y W)) b (𝟙 _)
    ((eq_toPoint _).trans (eq_toPoint _).symm)
  refine ⟨_, pullbackSnd (toPoint A) (toPoint (restrictOpen Y W)), s, e, ?_, hs₂, he₂, ?_⟩
  · have : IsClosedImmersion (toSchemeHom e ≫
        toSchemeHom (pullbackFst (toPoint A) (toPoint (restrictOpen Y W)))) := by
      rw [show toSchemeHom e ≫ toSchemeHom (pullbackFst (toPoint A)
        (toPoint (restrictOpen Y W))) = toSchemeHom a from congrArg toSchemeHom he₁]
      exact ha
    exact IsClosedImmersion.of_comp _
      (toSchemeHom (pullbackFst (toPoint A) (toPoint (restrictOpen Y W))))
  · rintro x ⟨z, hz⟩
    have hzΩ : z ∈ i ⁻¹ᵁ Ω :=
      (show i z ∈ Ω from hz.symm ▸ (toSchemeHom x default).2)
    let z' : V.toScheme := ⟨z, hZ.le hzΩ⟩
    have hp : c z' = pointImage x := Ω.ι.isOpenEmbedding.injective <|
      (congrArg (fun φ : V.toScheme ⟶ X.obj.left => φ z')
        (Scheme.Hom.resLE_comp_ι i hZ.ge)).trans hz
    have hq : g z' = toSchemeHom mΩ (pointImage x) := W.ι.isOpenEmbedding.injective <| by
      refine (congrArg (fun φ : V.toScheme ⟶ Y.obj.left => φ z')
        (morphismRestrict_ι (i ≫ toSchemeHom m) W)).trans ?_
      refine Eq.trans (congrArg (toSchemeHom m) hz) ?_
      exact (congrArg (fun φ : Ω.toScheme ⟶ Y.obj.left => φ (pointImage x))
        (congrArg toSchemeHom (restrictHom_comp m W Ω hΩW))).symm
    have hxa : x ≫ a = (x ≫ mΩ) ≫ b := point_ext_pointImage <|
      ((congrArg (toSchemeHom a) hp).symm.trans
        (congrArg (fun φ : V.toScheme ⟶ A.obj.left => φ z') hcg).symm).trans
          (congrArg (toSchemeHom b) hq)
    exact pullbackVariety_hom_ext
      (by rw [Category.assoc, he₁, Category.assoc, hs₁, hxa])
      (by rw [Category.assoc, he₂, Category.assoc, hs₂, Category.comp_id])

namespace TraceOperations

variable {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ]
  [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : TraceOperations H) {P Q : SmoothVariety k}

omit [IsAlgClosed k] in
/-- An object with zero fibres outside an open is the direct image of its restriction. -/
theorem isIso_openUnit_of_points {U : P.obj.left.Opens} {M : H P}
    (h : ∀ x : point ⟶ P, pointImage x ∉ U → IsZero ((O.pull x).obj M)) :
    IsIso ((O.openAdj (openInclusion P U)).unit.app M) := by
  obtain ⟨K, κ, δ, hT, hK, hx⟩ := O.exists_supportPart U M
  refine (Triangle.isZero₁_iff_isIso₂ _ hT).1 (O.isZero_of_point K fun x => ?_)
  by_cases hxU : pointImage x ∈ U
  · exact O.isZero_pull_of_vanishesOn hK x hxU
  · have := hx x hxU
    exact (h x hxU).of_iso (asIso ((O.pull x).map κ))

omit [IsAlgClosed k] in
/-- No maps from an object vanishing on an open to one with zero fibres outside it. -/
theorem hom_eq_zero_of_points {U : P.obj.left.Opens} {N M : H P} (hN : O.vanishesOn P U N)
    (h : ∀ x : point ⟶ P, pointImage x ∉ U → IsZero ((O.pull x).obj M)) (f : N ⟶ M) : f = 0 := by
  have := O.isIso_openUnit_of_points h
  rw [← cancel_mono ((O.openAdj (openInclusion P U)).unit.app M), zero_comp]
  apply ((O.openAdj (openInclusion P U)).homEquiv _ _).symm.injective
  exact hN.eq_of_src _ _

omit [IsAlgClosed k] in
/-- Maps out of an object supported outside `U` are determined on an open `Ω`, if the target has
zero fibres outside both. -/
theorem bijective_pull_map {U Ω : P.obj.left.Opens} {N M : H P} (hN : O.vanishesOn P U N)
    (h : ∀ x : point ⟶ P, pointImage x ∉ Ω → pointImage x ∉ U → IsZero ((O.pull x).obj M)) :
    Function.Bijective fun f : N ⟶ M => (O.pull (openInclusion P Ω)).map f := by
  obtain ⟨K, κ, δ, hT, hK, hx⟩ := O.exists_supportPart Ω M
  have hK' : ∀ x : point ⟶ P, pointImage x ∉ U → IsZero ((O.pull x).obj K) := fun x hxU => by
    by_cases hxΩ : pointImage x ∈ Ω
    · exact O.isZero_pull_of_vanishesOn hK x hxΩ
    · have := hx x hxΩ
      exact (h x hxΩ hxU).of_iso (asIso ((O.pull x).map κ))
  have hK₁ : ∀ x : point ⟶ P, pointImage x ∉ U → IsZero ((O.pull x).obj (K⟦(1 : ℤ)⟧)) :=
    fun x hxU => ((shiftFunctor (H point) (1 : ℤ)).map_isZero (hK' x hxU)).of_iso
      (((O.pull x).commShiftIso (1 : ℤ)).app K)
  let adj := O.openAdj (openInclusion P Ω)
  have hu : Function.Bijective fun f : N ⟶ M => f ≫ adj.unit.app M := by
    refine ⟨fun f g e => sub_eq_zero.1 ?_, fun g => ?_⟩
    · obtain ⟨t, ht⟩ : ∃ t : N ⟶ K, f - g = t ≫ κ :=
        Triangle.coyoneda_exact₂ _ hT (f - g) (by
          change (f - g) ≫ adj.unit.app M = 0
          rw [Preadditive.sub_comp, show f ≫ adj.unit.app M = g ≫ adj.unit.app M from e,
            sub_self])
      rw [ht, O.hom_eq_zero_of_points hN hK' t, zero_comp]
    · obtain ⟨t, ht⟩ : ∃ t : N ⟶ M, g = t ≫ adj.unit.app M :=
        Triangle.coyoneda_exact₂ _ (rot_of_distTriang _ hT) g
          (O.hom_eq_zero_of_points hN hK₁ (g ≫ δ))
      exact ⟨t, ht.symm⟩
  have e : (fun f : N ⟶ M => (O.pull (openInclusion P Ω)).map f) =
      (adj.homEquiv _ _).symm ∘ fun f => f ≫ adj.unit.app M := by
    funext f
    refine (adj.homEquiv _ _).eq_symm_apply.2 ?_
    exact (adj.homEquiv_unit _ _ _).trans (adj.unit.naturality f).symm
  rw [e]
  exact (adj.homEquiv _ _).symm.bijective.comp hu

omit [IsAlgClosed k] in
/-- Inverse image along a closed immersion on maps out of an object supported on it. -/
theorem bijective_pull_map_of_isIso_counit (g : P ⟶ Q) [hg : IsClosedImmersion (toSchemeHom g)]
    {A B : H Q} [IsIso ((O.closedAdj g hg).counit.app A)] :
    Function.Bijective fun f : A ⟶ B => (O.pull g).map f := by
  let adj := O.closedAdj g hg
  have : (fun f : A ⟶ B => (O.pull g).map f) =
      adj.homEquiv _ _ ∘ fun f => adj.counit.app A ≫ f := by
    funext f
    simp [adj, Adjunction.homEquiv_unit]
  rw [this]
  refine (adj.homEquiv _ _).bijective.comp ?_
  exact ⟨fun f f' h => (cancel_epi (adj.counit.app A)).1 h,
    fun f => ⟨inv (adj.counit.app A) ≫ f, IsIso.hom_inv_id_assoc _ f⟩⟩

/-- **The statement over an affine open of the target**, given the section. -/
theorem bijective_diagonalUnit_comp_open (m : P ⟶ Q) (d : ℕ)
    [hm : SmoothOfRelativeDimension d (toSchemeHom m)]
    (η : 𝟭 (H P) ⟶ O.push m ⋙ O.pull m)
    (hη : ∀ (x : point ⟶ P) (K : H point), ¬ IsZero K → η.app ((O.push x).obj K) ≠ 0)
    {Z : Scheme.{u}} (i : Z ⟶ P.obj.left) [IsClosedImmersion (i ≫ toSchemeHom m)]
    {U : P.obj.left.Opens} (hU : (U : Set P.obj.left)ᶜ = Set.range i)
    {W : Q.obj.left.Opens} {Ω : P.obj.left.Opens} (hΩW : Ω ≤ toSchemeHom m ⁻¹ᵁ W)
    (hZ : i ⁻¹ᵁ Ω = (i ≫ toSchemeHom m) ⁻¹ᵁ W) {R : SmoothVariety k}
    (r : R ⟶ restrictOpen Q W) (s : restrictOpen Q W ⟶ R) (e : restrictOpen P Ω ⟶ R)
    [he : IsClosedImmersion (toSchemeHom e)] (hs : s ≫ r = 𝟙 _)
    (her : e ≫ r = restrictHom m W Ω hΩW)
    (hsec : ∀ x : point ⟶ restrictOpen P Ω, pointImage (x ≫ openInclusion P Ω) ∈ Set.range i →
      x ≫ e = (x ≫ restrictHom m W Ω hΩW) ≫ s)
    {N : H P} (hN : O.vanishesOn P U N) (B : H (restrictOpen Q W)) :
    Function.Bijective fun ψ : (O.push m).obj N ⟶ (O.push (openInclusion Q W)).obj B =>
      η.app N ≫ (O.pull m).map ψ := by
  have hsc : IsClosedImmersion (toSchemeHom s) := isClosedImmersion_of_comp_eq_id hs
  have : Smooth (toSchemeHom m) := SmoothOfRelativeDimension.smooth d _
  let j := openInclusion P Ω
  let jW := openInclusion Q W
  let adjW := O.openAdj jW
  let adjE := O.closedAdj e he
  let G : H P ⥤ H (restrictOpen Q W) := O.pull j ⋙ O.push e ⋙ O.pull s
  let F : H P ⥤ H (restrictOpen Q W) := O.push m ⋙ O.pull jW
  -- membership of the image of a point in `Z`
  have mem : ∀ {x : P.obj.left}, x ∉ U → x ∈ Set.range i := fun hx => hU ▸ hx
  have mem' : ∀ {x : P.obj.left}, x ∈ Set.range i → x ∉ U := fun hx => by
    rw [← hU] at hx; exact hx
  have hover : ∀ {x : P.obj.left}, x ∈ Set.range i → toSchemeHom m x ∈ W → x ∈ Ω := by
    rintro _ ⟨z, rfl⟩ h
    exact hZ.ge h
  have hmid : ∀ (x : point ⟶ restrictOpen P Ω), (x ≫ j) ≫ m =
      (x ≫ restrictHom m W Ω hΩW) ≫ jW := fun x => by
    rw [Category.assoc, Category.assoc, restrictHom_comp]
  -- the comparison map
  let e₁ : O.pull m ⋙ O.pull j ≅ (O.pull jW ⋙ O.pull r) ⋙ O.pull e :=
    (O.nonempty_pullComp_eq j m (h := restrictHom m W Ω hΩW ≫ jW)
      (restrictHom_comp m W Ω hΩW).symm).some ≪≫
      (O.pullComp (restrictHom m W Ω hΩW) jW).some.symm ≪≫
      Functor.isoWhiskerLeft _ (O.nonempty_pullComp_eq e r her).some.symm ≪≫
      (Functor.associator _ _ _).symm
  let e₂ : O.pull r ⋙ O.pull s ≅ 𝟭 _ :=
    (O.nonempty_pullComp_eq s r hs).some ≪≫ (O.pull_id _).some
  let a : G ⟶ F :=
    { app := fun M => (O.pull s).map ((adjE.homEquiv _ _).symm
        ((O.pull j).map (η.app M) ≫ e₁.hom.app ((O.push m).obj M))) ≫
          e₂.hom.app ((O.pull jW).obj ((O.push m).obj M))
      naturality := fun M M' f => by
        have h₁ : (O.pull j).map f ≫ (O.pull j).map (η.app M') ≫
            e₁.hom.app ((O.push m).obj M') =
            ((O.pull j).map (η.app M) ≫ e₁.hom.app ((O.push m).obj M)) ≫
              (O.pull e).map ((O.pull r).map ((O.pull jW).map ((O.push m).map f))) := by
          rw [Category.assoc]
          refine ((Functor.map_comp_assoc _ _ _ _).symm.trans ?_).trans
            (congrArg (_ ≫ ·) (e₁.hom.naturality ((O.push m).map f)))
          exact ((congrArg (fun t => (O.pull j).map t ≫ _) (η.naturality f)).trans
            (Functor.map_comp_assoc _ _ _ _))
        have h₂ := e₂.hom.naturality ((O.pull jW).map ((O.push m).map f))
        simp only [G, F, Functor.comp_map, Functor.id_map] at h₂ ⊢
        rw [← Functor.map_comp_assoc, ← Adjunction.homEquiv_naturality_left_symm, h₁,
          Adjunction.homEquiv_naturality_right_symm, Functor.map_comp_assoc]
        erw [h₂]
        rw [Category.assoc] }
  -- fibres of the two sides
  have hG : ∀ (y : point ⟶ restrictOpen Q W) (M : H P),
      (∀ x : point ⟶ restrictOpen P Ω, x ≫ e = y ≫ s → IsZero ((O.pull (x ≫ j)).obj M)) →
        IsZero ((O.pull y).obj (G.obj M)) := fun y M hM => by
    refine IsZero.of_iso ?_ ((O.pullComp y s).some.app ((O.push e).obj ((O.pull j).obj M)))
    by_cases hy : pointImage (y ≫ s) ∈ Set.range (toSchemeHom e)
    · obtain ⟨x, hx⟩ := exists_point_lift e (y ≫ s) hy
      exact (hM x hx).of_iso (((O.nonempty_pullComp_eq x e hx).some.app _).symm ≪≫
        (O.pull x).mapIso (asIso (adjE.unit.app _)).symm ≪≫ (O.pullComp x j).some.app M)
    · exact O.isZero_pull_of_vanishesOn (U := ⟨(Set.range (toSchemeHom e))ᶜ,
        (toSchemeHom e).isClosedEmbedding.isClosed_range.isOpen_compl⟩)
        (O.isZero_pull_push e he _ rfl _) _ hy
  -- the map is a composite with the comparison map
  have hL : ∀ {N : H P}, O.vanishesOn P U N → ∀ B : H (restrictOpen Q W),
      ∃ L : (N ⟶ (O.pull m).obj ((O.push jW).obj B)) → (G.obj N ⟶ B), Function.Bijective L ∧
        ∀ ψ : (O.push m).obj N ⟶ (O.push jW).obj B,
          L (η.app N ≫ (O.pull m).map ψ) = a.app N ≫ (adjW.homEquiv _ _).symm ψ := by
    intro N hN B
    have : IsIso ((O.closedAdj s hsc).counit.app ((O.push e).obj ((O.pull j).obj N))) := by
      refine O.isIso_counit_app_of_points s fun z hz => ?_
      by_cases hze : pointImage z ∈ Set.range (toSchemeHom e)
      · obtain ⟨x, hx⟩ := exists_point_lift e z hze
        refine IsZero.of_iso ?_ (((O.nonempty_pullComp_eq x e hx).some.app _).symm ≪≫
          (O.pull x).mapIso (asIso (adjE.unit.app _)).symm ≪≫ (O.pullComp x j).some.app N)
        refine O.isZero_pull_of_vanishesOn hN _ (by_contra fun hxU => hz ?_)
        rw [← hx, hsec x (mem hxU)]
        exact ⟨_, rfl⟩
      · exact O.isZero_pull_of_vanishesOn (U := ⟨(Set.range (toSchemeHom e))ᶜ,
          (toSchemeHom e).isClosedEmbedding.isClosed_range.isOpen_compl⟩)
          (O.isZero_pull_push e he _ rfl _) _ hze
    have hM : ∀ x : point ⟶ P, pointImage x ∉ Ω → pointImage x ∉ U →
        IsZero ((O.pull x).obj ((O.pull m).obj ((O.push jW).obj B))) := fun x hxΩ hxU =>
      (O.isZero_pull_push_openInclusion B (x ≫ m)
        fun h => hxΩ (hover (mem hxU) h)).of_iso ((O.pullComp x m).some.app _)
    refine ⟨fun φ => (O.pull s).map ((adjE.homEquiv _ _).symm
      ((O.pull j).map φ ≫ e₁.hom.app ((O.push jW).obj B))) ≫
        e₂.hom.app ((O.pull jW).obj ((O.push jW).obj B)) ≫ adjW.counit.app B, ?_, fun ψ => ?_⟩
    · have h₁ := (O.bijective_pull_map_of_isIso_counit s
        (A := (O.push e).obj ((O.pull j).obj N))
        (B := (O.pull r).obj ((O.pull jW).obj ((O.push jW).obj B)))).comp
        ((adjE.homEquiv _ _).symm.bijective.comp
          ((show Function.Bijective fun t : (O.pull j).obj N ⟶ _ =>
              t ≫ e₁.hom.app ((O.push jW).obj B) from
            ⟨fun t t' h => (cancel_mono _).1 h, fun t => ⟨t ≫ e₁.inv.app _, by simp⟩⟩).comp
            (O.bijective_pull_map (Ω := Ω) hN hM)))
      refine Function.Bijective.comp (g := fun t : G.obj N ⟶ _ =>
        t ≫ e₂.hom.app ((O.pull jW).obj ((O.push jW).obj B)) ≫ adjW.counit.app B) ?_
        (f := fun φ => (O.pull s).map ((adjE.homEquiv _ _).symm
          ((O.pull j).map φ ≫ e₁.hom.app ((O.push jW).obj B)))) ?_
      · exact ⟨fun t t' h => (cancel_mono _).1 h,
          fun t => ⟨t ≫ inv (e₂.hom.app _ ≫ adjW.counit.app B), by simp⟩⟩
      · exact h₁
    · have h₁ : (O.pull j).map (η.app N ≫ (O.pull m).map ψ) ≫ e₁.hom.app _ =
          ((O.pull j).map (η.app N) ≫ e₁.hom.app ((O.push m).obj N)) ≫
            (O.pull e).map ((O.pull r).map ((O.pull jW).map ψ)) := by
        rw [Functor.map_comp_assoc, Category.assoc]
        exact congrArg (_ ≫ ·) (e₁.hom.naturality ψ)
      have h₂ := e₂.hom.naturality ((O.pull jW).map ψ)
      simp only [Functor.comp_map, Functor.id_map] at h₂
      show (O.pull s).map ((adjE.homEquiv _ _).symm _) ≫ _ ≫ _ = _
      rw [h₁, Adjunction.homEquiv_naturality_right_symm, Functor.map_comp_assoc,
        reassoc_of% h₂, Adjunction.homEquiv_counit adjW]
      exact (Category.assoc _ _ _).symm
  suffices IsIso (a.app N) by
    obtain ⟨L, hL₁, hL₂⟩ := hL hN B
    refine (Function.Bijective.of_comp_iff' hL₁ _).1 ?_
    convert ((asIso (a.app N)).homCongr (Iso.refl B)).symm.bijective.comp
      (adjW.homEquiv _ _).symm.bijective using 1
    funext ψ
    simp [hL₂]
  refine O.isIso_of_point _ fun y => ?_
  let q := y ≫ jW
  let T₀ : O.push m ⋙ O.pull q ≅ O.pull (pullbackFst m q) ⋙ O.push (pullbackSnd m q) :=
    (O.nonempty_baseChange (pullbackFst m q) (pullbackSnd m q) m q d
      (isPullback_pullbackVariety m q)).some
  let T : F ⋙ O.pull y ≅ O.pull (pullbackFst m q) ⋙ O.push (pullbackSnd m q) :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (O.pullComp y jW).some ≪≫ T₀
  have hq : pointImage q ∈ W := (toSchemeHom y default).2
  have hV : ∀ v : point ⟶ pullbackVariety m q, (v ≫ pullbackFst m q) ≫ m = q := fun v => by
    rw [Category.assoc, pullback_condition, ← Category.assoc,
      (eq_toPoint (v ≫ pullbackSnd m q)).trans (eq_toPoint (𝟙 point)).symm, Category.id_comp]
  by_cases hx : ∃ x : point ⟶ restrictOpen P Ω, x ≫ e = y ≫ s ∧
      pointImage (x ≫ j) ∈ Set.range i
  swap
  · have h₁ : IsZero ((O.pull y).obj (G.obj N)) := hG y N fun x hxe =>
      O.isZero_pull_of_vanishesOn hN _ (by_contra fun h => hx ⟨x, hxe, mem h⟩)
    have h₂ : IsZero ((O.pull y).obj (F.obj N)) := by
      refine IsZero.of_iso ?_ (T.app N)
      refine (O.push _).map_isZero (O.isZero_of_point _ fun v => ?_)
      refine IsZero.of_iso ?_ ((O.pullComp v (pullbackFst m q)).some.app N)
      refine O.isZero_pull_of_vanishesOn hN _ (by_contra fun hvU => hx ?_)
      let x₁ := v ≫ pullbackFst m q
      have hx₁ : pointImage x₁ ∈ Ω :=
        hover (mem hvU) ((congrArg pointImage (hV v)).symm ▸ hq :)
      obtain ⟨x, hx'⟩ := exists_lift_openInclusion x₁ hx₁
      have hZx : pointImage (x ≫ j) ∈ Set.range i := hx'.symm ▸ mem hvU
      refine ⟨x, ?_, hZx⟩
      rw [hsec x hZx]
      refine congrArg (· ≫ s) (point_ext_pointImage (W.ι.isOpenEmbedding.injective ?_))
      exact congrArg pointImage (((hmid x).symm.trans (congrArg (· ≫ m) hx')).trans (hV v))
    exact ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩
  obtain ⟨x₀, hxe, hxZ⟩ := hx
  let x := x₀ ≫ j
  have hxy : x₀ ≫ restrictHom m W Ω hΩW = y := by
    rw [← her, ← Category.assoc, hxe, Category.assoc, hs, Category.comp_id]
  have hxq : x ≫ m = q := (hmid x₀).trans (congrArg (· ≫ jW) hxy)
  have huniq : ∀ x' : point ⟶ P, pointImage x' ∈ Set.range i → x' ≫ m = q → x' = x := by
    rintro x' ⟨z', hz'⟩ hx'
    obtain ⟨z, hz⟩ := hxZ
    refine point_ext_pointImage (hz'.symm.trans ((congrArg i ?_).trans hz))
    refine (i ≫ toSchemeHom m).isClosedEmbedding.injective ?_
    exact ((congrArg (toSchemeHom m) hz').trans
      (congrArg pointImage (hx'.trans hxq.symm))).trans (congrArg (toSchemeHom m) hz).symm
  -- reduce to the direct image of a point
  let c := (O.closedAdj x inferInstance).counit.app N
  have hc : IsIso ((O.pull x).map c) :=
    IsIso.of_isIso_fac_left (hh := inferInstanceAs (IsIso (𝟙 ((O.pull x).obj N))))
      ((O.closedAdj x inferInstance).right_triangle_components N)
  let TG : G ⋙ O.pull y ≅ O.pull x :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((O.nonempty_pullComp_eq y s rfl).some ≪≫
        (O.nonempty_pullComp_eq x₀ e hxe).some.symm) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (asIso adjE.unit).symm _ ≪≫ Functor.leftUnitor _) ≪≫
    (O.pullComp x₀ j).some
  have hGc : IsIso ((O.pull y).map (G.map c)) := (NatIso.isIso_map_iff TG c).2 hc
  have hFc : IsIso ((O.pull y).map (F.map c)) := by
    refine (NatIso.isIso_map_iff T c).2 ?_
    have : IsIso ((O.pull (pullbackFst m q)).map c) := by
      refine O.isIso_of_point _ fun v => ?_
      refine (NatIso.isIso_map_iff (O.pullComp v (pullbackFst m q)).some c).2 ?_
      by_cases hv : v ≫ pullbackFst m q = x
      · rw [hv]; exact hc
      · refine ⟨0, IsZero.eq_of_src ?_ _ _, IsZero.eq_of_src ?_ _ _⟩
        · refine O.isZero_pull_of_vanishesOn (U := ⟨(Set.range (toSchemeHom x))ᶜ,
            (toSchemeHom x).isClosedEmbedding.isClosed_range.isOpen_compl⟩)
            (O.isZero_pull_push x inferInstance _ rfl _) _ ?_
          rintro ⟨p, hp⟩
          refine hv (point_ext_pointImage (hp.symm.trans ?_))
          exact congrArg (toSchemeHom x) (Subsingleton.elim p default)
        · exact O.isZero_pull_of_vanishesOn hN _
            (by_contra fun h => hv (huniq _ (mem h) (hV v)))
    exact inferInstanceAs (IsIso ((O.push _).map ((O.pull (pullbackFst m q)).map c)))
  suffices IsIso ((O.pull y).map (a.app ((O.push x).obj ((O.pull x).obj N)))) by
    have h : (O.pull y).map (G.map c) ≫ (O.pull y).map (a.app N) =
        (O.pull y).map (a.app ((O.push x).obj ((O.pull x).obj N))) ≫ (O.pull y).map (F.map c) :=
      ((O.pull y).map_comp _ _).symm.trans
        ((congrArg (O.pull y).map (a.naturality c)).trans ((O.pull y).map_comp _ _))
    exact IsIso.of_isIso_fac_left h
  -- on direct images of a point
  let T₁ : H point ⥤ H point := O.push x ⋙ G ⋙ O.pull y
  let T₂ : H point ⥤ H point := O.push x ⋙ F ⋙ O.pull y
  let τ : T₁ ⟶ T₂ := Functor.whiskerLeft (O.push x) (Functor.whiskerRight a (O.pull y))
  let t₁ : T₁ ≅ 𝟭 _ :=
    Functor.isoWhiskerLeft _ TG ≪≫ (asIso (O.closedAdj x inferInstance).unit).symm
  let t₂ : T₂ ≅ 𝟭 _ :=
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (O.pullComp y jW).some) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (O.nonempty_pushComp_eq x m hxq).some _ ≪≫
      (asIso (O.closedAdj q inferInstance).unit).symm
  suffices τ.shiftInvertible ((O.pull x).obj N) from
    (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorZero (H point) ℤ).app _)).1 (this 0)
  refine O.prop_point _ (fun n => ?_) _
  let M := (O.push x).obj (O.unitObject⟦n⟧)
  have hne : τ.app (O.unitObject⟦n⟧) ≠ 0 := by
    intro h0
    have hMG : IsIso ((O.closedAdj y inferInstance).counit.app (G.obj M)) := by
      refine O.isIso_counit_app_of_points y fun y' hy' => hG y' M fun x' hx' => ?_
      refine O.isZero_pull_of_vanishesOn (U := ⟨(Set.range (toSchemeHom x))ᶜ,
        (toSchemeHom x).isClosedEmbedding.isClosed_range.isOpen_compl⟩)
        (O.isZero_pull_push x inferInstance _ rfl _) _ fun ⟨p, hp⟩ => hy' ⟨default, ?_⟩
      obtain rfl : x' = x₀ := point_ext_pointImage (Ω.ι.isOpenEmbedding.injective
        (hp.symm.trans (congrArg (toSchemeHom x) (Subsingleton.elim p default))))
      have : y' = y := by
        rw [← Category.comp_id y', ← hs, ← Category.assoc, ← hx', hxe, Category.assoc, hs,
          Category.comp_id]
      rw [this]
    have ha0 : a.app M = 0 := by
      rw [← cancel_epi ((O.closedAdj y inferInstance).counit.app (G.obj M)), comp_zero]
      apply ((O.closedAdj y inferInstance).homEquiv _ _).injective
      rw [Adjunction.homEquiv_naturality_right,
        show (O.pull y).map (a.app M) = 0 from h0, comp_zero, Adjunction.homEquiv_unit,
        Functor.map_zero, comp_zero]
    have hMU : O.vanishesOn P U M := O.vanishesOn_push_point x (mem' hxZ) _
    have hu : IsIso (adjW.unit.app ((O.push m).obj M)) := by
      refine O.isIso_openUnit_of_points fun y' hy' => ?_
      refine IsZero.of_iso ?_ ((O.pull y').mapIso
        ((O.nonempty_pushComp_eq x m hxq).some.app (O.unitObject⟦n⟧)))
      refine O.isZero_pull_of_vanishesOn (U := ⟨(Set.range (toSchemeHom q))ᶜ,
        (toSchemeHom q).isClosedEmbedding.isClosed_range.isOpen_compl⟩)
        (O.isZero_pull_push q inferInstance _ rfl _) _ fun ⟨p, hp⟩ => hy' ?_
      rw [← hp, Subsingleton.elim p default]
      exact hq
    obtain ⟨L, hL₁, hL₂⟩ := hL hMU (F.obj M)
    have hz : η.app M ≫ (O.pull m).map (adjW.unit.app ((O.push m).obj M)) =
        η.app M ≫ (O.pull m).map 0 :=
      hL₁.1 (by rw [hL₂, hL₂, ha0, zero_comp, zero_comp])
    rw [Functor.map_zero, comp_zero] at hz
    refine hη x (O.unitObject⟦n⟧) (fun h => O.not_isZero_unitObject ?_)
      ((cancel_mono ((O.pull m).map (adjW.unit.app _))).1 (hz.trans zero_comp.symm))
    exact ((shiftFunctor (H point) (-n)).map_isZero h).of_iso
      ((shiftFunctorCompIsoId (H point) n (-n) (add_neg_cancel n)).app O.unitObject).symm
  have := O.isIso_of_ne_zero n (t₁.inv.app _ ≫ τ.app (O.unitObject⟦n⟧) ≫ t₂.hom.app _)
    fun h => hne (by rwa [← cancel_mono (t₂.hom.app _), ← cancel_epi (t₁.inv.app _), zero_comp,
      comp_zero])
  have h : τ.app (O.unitObject⟦n⟧) = t₁.hom.app _ ≫
      (t₁.inv.app _ ≫ τ.app (O.unitObject⟦n⟧) ≫ t₂.hom.app _) ≫ t₂.inv.app _ := by simp
  rw [h]
  infer_instance

/-- **Direct images of objects supported on a subscheme closed over the target are left adjoint to
extraordinary inverse images**, through any map which is non-zero at points. -/
theorem bijective_diagonalUnit_comp (m : P ⟶ Q) (n : ℕ)
    [hm : SmoothOfRelativeDimension n (toSchemeHom m)]
    (η : 𝟭 (H P) ⟶ O.push m ⋙ O.pull m)
    (hη : ∀ (x : point ⟶ P) (K : H point), ¬ IsZero K → η.app ((O.push x).obj K) ≠ 0)
    {Z : Scheme.{u}} (i : Z ⟶ P.obj.left) [IsClosedImmersion (i ≫ toSchemeHom m)]
    {U : P.obj.left.Opens} (hU : (U : Set P.obj.left)ᶜ = Set.range i) (N : H P)
    (hN : O.vanishesOn P U N) (B : H Q) :
    Function.Bijective fun ψ : (O.push m).obj N ⟶ B => η.app N ≫ (O.pull m).map ψ := by
  let Φ (B : H Q) (ψ : (O.push m).obj N ⟶ B) : N ⟶ (O.pull m).obj B :=
    η.app N ≫ (O.pull m).map ψ
  let Good : ObjectProperty (H Q) := fun B => ∀ c : ℤ, Function.Bijective (Φ (B⟦c⟧))
  have zero : ∀ B : H Q, Φ B 0 = 0 := fun B => by simp [Φ]
  have natural : ∀ {B B' : H Q} (f : B ⟶ B') (ψ : (O.push m).obj N ⟶ B),
      Φ B' (ψ ≫ f) = Φ B ψ ≫ (O.pull m).map f := fun f ψ => by
    simp [Φ]
  have iso : ∀ {B B' : H Q}, (B ≅ B') → Function.Bijective (Φ B) → Function.Bijective (Φ B') :=
    fun {B B'} ε h => by
    refine (Function.Bijective.of_comp_iff _
      ((Iso.refl _).homCongr ε).bijective).1 ?_
    convert ((Iso.refl _).homCongr ((O.pull m).mapIso ε)).bijective.comp h using 1
    funext ψ
    simp [natural]
  -- extensions
  have five : ∀ S ∈ distTriang (H Q), Function.Bijective (Φ S.invRotate.obj₁) →
      Function.Bijective (Φ S.obj₁) → Function.Bijective (Φ S.obj₃) →
      Function.Bijective (Φ S.rotate.obj₃) → Function.Bijective (Φ S.obj₂) := by
    intro S hS b₀ b₁ b₃ b₄
    refine ⟨fun ψ ψ' e => sub_eq_zero.1 ?_, fun g => ?_⟩
    · have hd : Φ S.obj₂ (ψ - ψ') = 0 := by
        simp only [Φ, Functor.map_sub, Preadditive.comp_sub] at e ⊢
        rw [e, sub_self]
      obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₂ _ hS (ψ - ψ') (b₃.1 (by
        rw [natural, hd, zero_comp]
        exact (zero _).symm))
      obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _
        ((O.pull m).map_distinguished _ (inv_rot_of_distTriang _ hS)) (Φ S.obj₁ t)
        ((natural S.mor₁ t).symm.trans ((congrArg (Φ S.obj₂) ht.symm).trans hd))
      obtain ⟨g, rfl⟩ := b₀.2 g
      have htg : t = g ≫ S.invRotate.mor₁ :=
        b₁.1 (hg.trans (natural S.invRotate.mor₁ g).symm)
      rw [ht, htg]
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (g ≫ ·)
        (comp_distTriang_mor_zero₁₂ _ (inv_rot_of_distTriang _ hS))).trans comp_zero
    · obtain ⟨t, ht⟩ := b₃.2 (g ≫ (O.pull m).map S.mor₂)
      have ht₃ : t ≫ S.mor₃ = 0 := b₄.1 (by
        refine (natural S.mor₃ t).trans ?_
        rw [ht, Category.assoc, ← Functor.map_comp, comp_distTriang_mor_zero₂₃ _ hS,
          Functor.map_zero, comp_zero]
        exact (zero _).symm)
      obtain ⟨t, rfl⟩ : ∃ t' : (O.push m).obj N ⟶ S.obj₂, t = t' ≫ S.mor₂ :=
        Triangle.coyoneda_exact₂ _ (rot_of_distTriang _ hS) t ht₃
      obtain ⟨g', hg'⟩ := Triangle.coyoneda_exact₂ _ ((O.pull m).map_distinguished _ hS)
        (g - Φ S.obj₂ t) (by
          change (g - Φ S.obj₂ t) ≫ (O.pull m).map S.mor₂ = 0
          rw [Preadditive.sub_comp, ← ht, natural, sub_self])
      obtain ⟨g', rfl⟩ := b₁.2 g'
      refine ⟨t + g' ≫ S.mor₁, ?_⟩
      have h : Φ S.obj₂ (t + g' ≫ S.mor₁) = Φ S.obj₂ t + Φ S.obj₂ (g' ≫ S.mor₁) := by
        simp [Φ]
      rw [h, natural]
      exact (congrArg (fun a => Φ S.obj₂ t + a) hg'.symm).trans (add_sub_cancel _ _)
  have ext : ∀ T ∈ distTriang (H Q), Good T.obj₁ → Good T.obj₃ → Good T.obj₂ :=
    fun T hT h₁ h₃ c => five _ (Triangle.shift_distinguished T hT c)
      (iso ((shiftFunctorAdd' (H Q) c (-1) (c + -1) rfl).app T.obj₃) (h₃ (c + -1))) (h₁ c) (h₃ c)
      (iso ((shiftFunctorAdd' (H Q) c 1 (c + 1) rfl).app T.obj₁) (h₁ (c + 1)))
  -- a finite cover by good opens
  have hcov : ∀ q : Q.obj.left, ∃ W : Q.obj.left.Opens, q ∈ W ∧
      ∀ B : H (restrictOpen Q W), Function.Bijective (Φ ((O.push (openInclusion Q W)).obj B)) := by
    intro q
    obtain ⟨W, Ω, hqW, hW, hΩ, hΩW, hZ⟩ :=
      exists_isAffineOpen_preimage_subset (toSchemeHom m) i q
    obtain ⟨R, r, s, e, he, hs, her, hsec⟩ := exists_embedding_section m i W hW Ω hΩ hΩW hZ
    exact ⟨W, hqW, fun B =>
      O.bijective_diagonalUnit_comp_open m n η hη i hU hΩW hZ r s e hs her hsec hN B⟩
  choose W hqW hW using hcov
  have : CompactSpace Q.obj.left := by
    have := Q.property.2.2
    exact QuasiCompact.compactSpace_of_compactSpace Q.obj.hom
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun q => (W q : Set Q.obj.left))
    (fun q => (W q).isOpen) fun q _ => Set.mem_iUnion.2 ⟨q, hqW q⟩
  suffices key : ∀ (S : Finset Q.obj.left) (B : H Q),
      (∀ y : point ⟶ Q, (∀ q ∈ S, pointImage y ∉ W q) → IsZero ((O.pull y).obj B)) → Good B by
    refine iso ((shiftFunctorZero (H Q) ℤ).app B) (key S B (fun y hy => ?_) 0)
    obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.1 (hS (Set.mem_univ (pointImage y)))
    exact (hy q hq hyq).elim
  intro S
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro B hB c
    have hB' : IsZero (B⟦c⟧) :=
      (shiftFunctor (H Q) c).map_isZero (O.isZero_of_point B fun y => hB y (by simp))
    exact ⟨fun _ _ _ => hB'.eq_of_tgt _ _,
      fun g => ⟨0, ((O.pull m).map_isZero hB').eq_of_tgt _ _⟩⟩
  | insert q S _ ih =>
    intro B hB
    obtain ⟨K, κ, δ, hT, hK, hx⟩ := O.exists_supportPart (W q) B
    refine ext _ hT (ih K fun y hy => ?_) fun c =>
      iso (((O.push (openInclusion Q (W q))).commShiftIso c).app _) (hW q _)
    by_cases hyq : pointImage y ∈ W q
    · exact O.isZero_pull_of_vanishesOn hK y hyq
    · have := hx y hyq
      exact (hB y (fun q' hq' => (Finset.mem_insert.1 hq').elim (fun h => h ▸ hyq) (hy q'))).of_iso
        (asIso ((O.pull y).map κ))

end TraceOperations

end SatakeTheory
