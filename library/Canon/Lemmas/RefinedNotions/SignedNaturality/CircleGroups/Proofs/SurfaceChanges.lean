/-
Changes of the paths of two families of circles over marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.LowerSurfaces
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.PathChanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.SmallerData

/-!
# Changes of paths over marked surfaces

The signed strips between two regular paths over a marked surface are an isomorphism of the groups
of the paths.  A change of the upper or of the lower circles followed by such an isomorphism is a
change of the circles for the other path.

## Main definitions

* `RefinedNotions.SignedNaturality.IsSurfaceRegular`: the regular paths of the data of a diagram.
* `RefinedNotions.SignedNaturality.IsSurfaceChange`: the isomorphisms.

## Main results

* `RefinedNotions.SignedNaturality.exists_isSurfaceChange`: they exist.
* `RefinedNotions.SignedNaturality.IsSurfaceChange.exists_isPathChange`: the strips on another basis.
* `RefinedNotions.SignedNaturality.IsSurfaceUpperHom.comp_change`,
  `RefinedNotions.SignedNaturality.IsSurfaceLowerHom.comp_change`: composites.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Of the families that count only those of the strips matter. -/
theorem strips_classTwist_congr {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Circle → S} {W : C(S, Circle)}
    {A B : Set (Fin d → Circle → S)} (ha : a ∈ A ↔ a ∈ B) (hb : b ∈ A ↔ b ∈ B)
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (z : S)
    (x x' : FloerAnalysis.Degeneration.Gen a b) :
    strips (classTwist W A) K z x x' = strips (classTwist W B) K z x x' := by
  unfold strips
  split_ifs with h
  · exact finsum_congr fun t => congrArg (fun ε : ℤˣ => (ε * _ : ℤ)) (disc_classTwist_congr ha hb _)
  · rfl

section Diagram

variable {D : PointedDiagram} {X : MarkedSurface D.Surface}

/-- The metric over a marked surface depends on the metric of the data only. -/
theorem metric_markedData_congr {A B : AnalyticData D} (h : A.metric = B.metric) :
    (markedData X A).metric = (markedData X B).metric :=
  eq_metric_markedData fun x v w => (metric_markedData X A x v w).trans (by rw [h])

/-- The data `A` over the marked surface `X`. -/
abbrev surfaceData (X : MarkedSurface D.Surface) (A : AnalyticData D) :
    MultiAnalyticData (markedMulti (twoFamilies D) X) :=
  markedMultiData X (twoFamiliesData A)

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The path `P` over a marked surface is regular for the data `A`. -/
abbrev IsSurfaceRegular (A : AnalyticData D) (P : SurfacePath D X) : Prop :=
  (surfaceData X A).IsRegularPath 3 0 1 (by decide) P

/-- The map of the signed strips of the paths `K t` over a marked surface, on the generators in
`S`. -/
def surfaceStrips (D : PointedDiagram) (W : C(D.Surface, Circle)) (m : Fin D.k)
    (S : Set D.Generator) {X : MarkedSurface D.Surface} (K : ℝ → SurfacePath D X) :
    (S →₀ ℤ) →ₗ[ℤ] (S →₀ ℤ) :=
  matrixMap fun x y : S => strips (classTwist (W.comp (X.map.symm.toHomeomorph :
    C(X.Carrier, D.Surface))) {(markedDiagram D X).lower}) K ((markedDiagram D X).w m)
      (markedGenerator D X x.1) (markedGenerator D X y.1)

/-- Over a marked surface the morphism `φ` is the class of the signed strips of a regular family of
paths from `P` to `Q`, for the data `A`. -/
def IsSurfaceChange (W : C(D.Surface, Circle)) (m : Fin D.k) (S : Set D.Generator)
    (A : AnalyticData D) (P Q : SurfacePath D X)
    (φ : (surfaceComplex D W m S P).group ⟶ (surfaceComplex D W m S Q).group) : Prop :=
  ∃ K, IsRegularJoining (surfaceData X A) 0 1 (by decide) P Q K ∧
    ∃ h : (surfaceComplex D W m S P).IsMap (surfaceComplex D W m S Q) (surfaceStrips D W m S K),
      φ = ClassComplex.hom _ h

end Diagram

section Pair

variable {N : ℕ} {M : MultiDiagram N} {i j : Fin N} {hij : i ≠ j} {Δ : MultiAnalyticData M}
  {A : AnalyticData (M.pair i j hij)} {X : MarkedSurface M.Surface}

/-- Nearly symmetric paths of the data of a pair, for data with a smaller open set. -/
theorem isNearlySymmetricPathFor_of_pair (hg : Δ.metric = A.metric)
    (hV : Δ.nearDiagonal ⊆ A.nearDiagonal) {P : MarkedPath (M := M) X}
    (h : IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (surfaceData (D := M.pair i j hij) X A).nearDiagonal
      (surfaceData (D := M.pair i j hij) X A).metric P) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData X Δ).nearDiagonal
      (markedMultiData X Δ).metric P := by
  have e : (markedMultiData X Δ).metric = (surfaceData (D := M.pair i j hij) X A).metric :=
    (markedMetric_eq X Δ hij).trans ((metric_markedData_congr (D := M.pair i j hij)
      (A := Δ.pairData i j hij) hg).trans (markedMetric_eq (M := twoFamilies (M.pair i j hij)) X
        (twoFamiliesData A) (i := 0) (j := 1) (by decide)).symm)
  rw [e]
  exact FarFloer.Sutured.isNearlySymmetricPathFor_mono (markedMultiData X Δ).data_conditions.2.1
    (image_mono hV) h

variable {W : C(M.Surface, Circle)} {T : Set (Fin N)} {m : Fin M.k} {S : Set (M.Generator i j)}

/-- The map `W` to the circle on the marked surface `X`: the edges on the families in `T` count. -/
abbrev sideTwist (W : C(M.Surface, Circle)) (T : Set (Fin N)) (X : MarkedSurface M.Surface) :
    ClassCharacter X.Carrier M.d :=
  classTwist (W.comp (X.map.symm.toHomeomorph : C(X.Carrier, M.Surface)))
    ((markedMulti M X).curve '' T)

/-- The entries of the strips of two families of which only the first one counts. -/
theorem stripMap_image_apply (hi : i ∈ T) (hj : j ∉ T) (K : ℝ → MarkedPath (M := M) X) (x v : S) :
    stripMap (D := markedMulti M X) (sideTwist W T X) m K (markedPoint M X i j '' S)
        (.single ((markedPoint M X i j).image S x) 1) ((markedPoint M X i j).image S v) =
      surfaceStrips (M.pair i j hij) W m S K (.single x 1) v := by
  have : Finite (M.Generator i j) := (M.pair i j hij).finite_generator
  have : Finite ((markedMulti M X).Generator i j) :=
    ((markedMulti M X).pair i j hij).finite_generator
  have hc := injective_curve (markedMulti M X)
  have h₁ : (markedMulti M X).curve i ∈ (markedMulti M X).curve '' T ↔
      (markedMulti M X).curve i ∈ {(markedDiagram (M.pair i j hij) X).lower} :=
    iff_of_true (mem_image_of_mem _ hi) (mem_singleton_iff.2 rfl)
  have h₂ : (markedMulti M X).curve j ∈ (markedMulti M X).curve '' T ↔
      (markedMulti M X).curve j ∈ {(markedDiagram (M.pair i j hij) X).lower} :=
    iff_of_false (fun h => hj (hc.mem_set_image.1 h)) fun h => hij (hc (mem_singleton_iff.1 h)).symm
  refine (matrixMap_single_apply _ _ _ _).trans (Eq.trans ?_ (matrixMap_single_apply _ _ _ _).symm)
  exact congrArg (1 * ·) (strips_classTwist_congr h₁ h₂ _ _ _ _)

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Regular paths of a pair** are regular for data with a smaller open set. -/
theorem IsSurfaceRegular.of_pair (hg : Δ.metric = A.metric) (hV : Δ.nearDiagonal ⊆ A.nearDiagonal)
    {P : MarkedPath (M := M) X} (h : IsSurfaceRegular (D := M.pair i j hij) A P) :
    (markedMultiData X Δ).IsRegularPath 3 i j hij P :=
  ⟨isNearlySymmetricPathFor_of_pair hg hV h.path,
    fun _ x y u hu hne => h.regular h.path x y u hu hne,
    fun _ x y u hu hne => h.regular_reverse (isNearlySymmetricPathFor_reverse _ h.path) x y u hu
      hne⟩

variable {f : Flavour}

/-- Regular families of paths of a pair are regular for data with a smaller open set. -/
theorem IsRegularJoining.of_pair (hg : Δ.metric = A.metric) (hV : Δ.nearDiagonal ⊆ A.nearDiagonal)
    {P Q : MarkedPath (M := M) X} {K : ℝ → MarkedPath (M := M) X} (h : IsRegularJoining
      (surfaceData (D := M.pair i j hij) X A) 0 1 (by decide) P Q K) :
    IsRegularJoining (markedMultiData X Δ) i j hij P Q K :=
  ⟨IsSurfaceRegular.of_pair hg hV h.bot, IsSurfaceRegular.of_pair hg hV h.top, h.joins,
    fun t => isNearlySymmetricPathFor_of_pair hg hV (h.isPath t), h.regular⟩

/-- **The strips on another basis.** -/
theorem IsSurfaceChange.exists_isPathChange (hk : M.k = 1)
    (hS : IsDiscSetting ((markedMulti M X).pair i j hij) f (markedPoint M X i j '' S))
    (hg : Δ.metric = A.metric) (hV : Δ.nearDiagonal ⊆ A.nearDiagonal) (hi : i ∈ T) (hj : j ∉ T)
    {P Q : MarkedPath (M := M) X} {φ : (surfaceComplex (M.pair i j hij) W m S P).group ⟶
      (surfaceComplex (M.pair i j hij) W m S Q).group}
    (hφ : IsSurfaceChange (D := M.pair i j hij) W m S A P Q φ) :
    ∃ (ψ : (SignRule.pathComplex (D := markedMulti M X) (sideRule W T X) m P
        (markedPoint M X i j '' S)).group ⟶ (SignRule.pathComplex (D := markedMulti M X)
          (sideRule W T X) m Q (markedPoint M X i j '' S)).group),
      IsPathChange (D := markedMulti M X) (sideTwist W T X) (markedMultiData X Δ) m hij P Q ψ ∧
        φ ≫ ClassComplex.hom _ (isCarriedBy_surfaceComplex hij hi hj Q S).isMap =
          ClassComplex.hom _ (isCarriedBy_surfaceComplex hij hi hj P S).isMap ≫ ψ := by
  obtain ⟨K, hK, h, rfl⟩ := hφ
  have hK' := IsRegularJoining.of_pair (Δ := Δ) hg hV hK
  have hm := IsRegularJoining.isMap_stripMap (D := markedMulti M X) (m := m)
    (χ := sideTwist W T X) hK' hk hS
  exact ⟨_, ⟨K, hK', hm, rfl⟩, (isCarriedBy_surfaceComplex hij hi hj P S).hom_comp_hom_of
    (isCarriedBy_surfaceComplex hij hi hj Q S) (fun x v => (stripMap_image_apply hi hj K x v).trans
      (one_mul _).symm) (fun _ v _ => ((markedPoint M X i j).image S).surjective v) h hm⟩

end Pair

section Corner

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {hij : i ≠ j}
  {hjl : j ≠ l} {hil : i ≠ l} {W : C(M.Surface, Circle)} {T : Set (Fin N)} {m : Fin M.k}
  {X : MarkedSurface M.Surface} {Δ : MultiAnalyticData M} {A : AnalyticData (M.pair i l hil)}
  {S₃ : Set (M.Generator i l)} {R R' : MarkedPath (M := M) X}
  (hg : Δ.metric = A.metric) (hV : Δ.nearDiagonal ⊆ A.nearDiagonal) (hi : i ∈ T) (hl : l ∉ T)
  {ψ : (surfaceComplex (M.pair i l hil) W m S₃ R).group ⟶
    (surfaceComplex (M.pair i l hil) W m S₃ R').group}
  (hψ : IsSurfaceChange (D := M.pair i l hil) W m S₃ A R R' ψ)
include hg hV hi hl hψ

/-- **The other path at the top**, for changes of the upper circles. -/
theorem IsSurfaceUpperHom.comp_change {S₁ : Set (M.Generator i j)} {P : MarkedPath (M := M) X}
    (H : IsUpperCorner (markedMulti M X) m (markedPoint M X i j '' S₁) (markedPoint M X i l '' S₃))
    (hP : (markedMultiData X Δ).IsRegularPath 3 i j hij P)
    {φ : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (hφ : IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ P R φ) :
    IsSurfaceUpperHom W T m hij hjl hil S₁ S₃ Δ P R' (φ ≫ ψ) := by
  obtain ⟨φ', h, h', hφ', e⟩ := hφ
  obtain ⟨ψ', hψ', e'⟩ := IsSurfaceChange.exists_isPathChange (M := M) (Δ := Δ) H.product.one
    H.product.top hg hV hi hl hψ
  refine ⟨_, h, isCarriedBy_surfaceComplex hil hi hl R' S₃, SignRule.IsUpperHom.comp_change
    (D := markedMulti M X) H.product hP hφ' hψ', ?_⟩
  rw [Category.assoc, e', ← Category.assoc, e, Category.assoc]
  rfl

/-- **The other path at the top**, for changes of the lower circles. -/
theorem IsSurfaceLowerHom.comp_change {S₂ : Set (M.Generator j l)} {Q : MarkedPath (M := M) X}
    (H : IsLowerCorner (markedMulti M X) m (markedPoint M X j l '' S₂) (markedPoint M X i l '' S₃))
    (hQ : (markedMultiData X Δ).IsRegularPath 3 j l hjl Q)
    {φ : (surfaceComplex (M.pair j l hjl) W m S₂ Q).group ⟶
      (surfaceComplex (M.pair i l hil) W m S₃ R).group}
    (hφ : IsSurfaceLowerHom W T m hij hjl hil S₂ S₃ Δ Q R φ) :
    IsSurfaceLowerHom W T m hij hjl hil S₂ S₃ Δ Q R' (φ ≫ ψ) := by
  obtain ⟨φ', h, h', hφ', e⟩ := hφ
  obtain ⟨ψ', hψ', e'⟩ := IsSurfaceChange.exists_isPathChange (M := M) (Δ := Δ) H.product.one
    H.product.top hg hV hi hl hψ
  refine ⟨_, h, isCarriedBy_surfaceComplex hil hi hl R' S₃, SignRule.IsLowerHom.comp_change
    (D := markedMulti M X) H.product hQ hφ' hψ', ?_⟩
  rw [Category.assoc, e', ← Category.assoc, e, Category.assoc]
  rfl

end Corner

section Diagram

variable {D : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {X : MarkedSurface D.Surface}
  {A : AnalyticData D} {f : Flavour} {S : Set D.Generator}

/-- The signed strips of a regular family of paths are a map of the complexes. -/
theorem isMap_surfaceStrips (hk : D.k = 1) (hS : IsDiscSetting D f S) (W : C(D.Surface, Circle))
    (m : Fin D.k) {P Q : SurfacePath D X} {K : ℝ → SurfacePath D X}
    (hK : IsRegularJoining (surfaceData X A) 0 1 (by decide) P Q K) :
    (surfaceComplex D W m S P).IsMap (surfaceComplex D W m S Q) (surfaceStrips D W m S K) := by
  have hm := IsRegularJoining.isMap_stripMap (D := markedMulti (twoFamilies D) X) (m := m)
    (χ := sideTwist (M := twoFamilies D) W {0} X) hK hk (isDiscSetting_marked X hS)
  have hj : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by simp
  have h := fun P => isCarriedBy_surfaceComplex (M := twoFamilies D) (W := W) (m := m) (i := 0)
    (j := 1) (X := X) (by decide) (mem_singleton _) hj P S
  exact (h P).isMap_of (h Q) (fun x v => (stripMap_image_apply (M := twoFamilies D) (i := 0)
    (j := 1) (hij := by decide) (mem_singleton _) hj K x v).trans (one_mul _).symm)
    (fun _ v _ => ((markedGenerator D X).image S).surjective v) hm

/-- **Any two regular paths** have the isomorphism of a change. -/
theorem exists_isSurfaceChange (hk : D.k = 1) (hS : IsDiscSetting D f S) (W : C(D.Surface, Circle))
    (m : Fin D.k) {P Q : SurfacePath D X} (hP : IsSurfaceRegular A P) (hQ : IsSurfaceRegular A Q) :
    ∃ φ, IsSurfaceChange W m S A P Q φ :=
  let ⟨K, hK⟩ := exists_isRegularJoining hP hQ
  ⟨_, K, hK, isMap_surfaceStrips hk hS W m hK, rfl⟩

/-- Changes of paths are isomorphisms. -/
theorem IsSurfaceChange.isIso (hk : D.k = 1) (hS : IsDiscSetting D f S) {W : C(D.Surface, Circle)}
    {m : Fin D.k} {P Q : SurfacePath D X}
    {φ : (surfaceComplex D W m S P).group ⟶ (surfaceComplex D W m S Q).group}
    (hφ : IsSurfaceChange W m S A P Q φ) : IsIso φ := by
  have hj : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by simp
  have hS' := isDiscSetting_marked X hS
  obtain ⟨ψ, hψ, e⟩ := IsSurfaceChange.exists_isPathChange (M := twoFamilies D) (i := 0) (j := 1)
    (hij := by decide) (Δ := twoFamiliesData A) hk hS' rfl subset_rfl (mem_singleton _) hj hφ
  have h := fun P => (isCarriedBy_surfaceComplex (M := twoFamilies D) (W := W) (m := m) (i := 0)
    (j := 1) (X := X) (by decide) (mem_singleton _) hj P S).isIso_hom
      ((markedGenerator D X).image S).surjective
  have := IsPathChange.isIso (D := markedMulti (twoFamilies D) X) (i := 0) (j := 1)
    (hij := by decide) hk hS' hψ
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ (h Q) (@IsIso.comp_isIso _ _ _ _ _ _ _ (h P) this)
    e

end Diagram

end RefinedNotions.SignedNaturality
