/-
The Floer groups over the integers of vertices as homology of signed complexes.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.VertexComplex
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedBridge
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.GenericNeck
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.CarriedComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CircleComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnGroups
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.TamedLabels

/-!
# The signed complexes of vertices

The circles of a vertex, its path and the generators of a `Spin^c` structure have a signed complex
with the absolute signs.  For a system of orientations that is the absolute one up to signs of the
generators the Floer group over the integers is the homology of this complex.

## Main definitions

* `RefinedNotions.SignedNaturality.pathCount`, `RefinedNotions.SignedNaturality.officialCount`: the signed
  numbers of discs of a path and of a vertex.
* `RefinedNotions.SignedNaturality.ownComplex`: the signed complex of a vertex.
* `RefinedNotions.SignedNaturality.circleIso`, `RefinedNotions.SignedNaturality.ownIso`: the Floer groups
  of a path and of a vertex are the homology of the signed complexes.

## Main results

* `RefinedNotions.SignedNaturality.IsAbsolute.pathCount_eq`: the signed numbers of discs for a system
  with the absolute signs.
* `RefinedNotions.SignedNaturality.IsAbsoluteFor.exists_isAbsolute`: the signs of the generators for a
  map to the circle with the trivial class.
* `RefinedNotions.SignedNaturality.officialHom_comp_ownIso`: isomorphisms of Floer groups that are
  given by a matrix.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Bruschlinsky
open FloerAnalysis.Orientation FarFloer.Signs FurtherTheory.FloerNaturality StatementNotions
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Degeneration (Gen Cls)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **The signs of discs** of a system with the absolute signs. -/
theorem HasAbsoluteSigns.diskSign_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Circle → S} {ha : IsSmoothFamily a}
    {hb : IsSmoothFamily b} {hab : Crosses a b}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {o : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b))} {χ : ClassCharacter S d}
    {G : Set (Gen a b)} {ε : Gen a b → ℤˣ} (h : HasAbsoluteSigns ha hb hab o χ G ε)
    (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJ : J ∈ 𝒥) {x y : Gen a b}
    (hx : x ∈ G) (hy : y ∈ G) (t : Degeneration.Disc a b J x y) :
    o.diskSign (x := x) (y := y) J t.1.1 t.2.1 =
      (ε x * ε y : ℤˣ) * ((absoluteRule S d).twist χ).disc t := by
  have h₀ : (absoluteRule S d).disc t =
      (discOrientation ha hb hab).diskSign (x := x) (y := y) J t.1.1 t.2.1 := dif_pos ⟨ha, hb, hab⟩
  have h₁ : HasSignRatio (restrictPaths (discOrientation ha hb hab) h𝒥) o (x := x) (y := y) t.1.1
      (ε x * ε y * χ.disc t.1.1) := fun J r hJ hr β hβ => h x hx y hy t.1.1 J hJ r β hr hβ
  rw [diskSign_eq_mul_of_hasSignRatio h₁ J t.2.1, SignRule.twist_disc, h₀, Units.val_mul, mul_assoc]
  exact congrArg (_ * ·) (congrArg (_ * ·) (diskSign_eq_of_sign_eq (o := discOrientation ha hb hab)
    (o' := restrictPaths _ h𝒥) (x := x) (y := y) (h𝒥 J hJ) hJ (fun _ _ _ _ => rfl) t.2.1))

/-- A surface marked by itself has its own tuples of points. -/
theorem symmetricHomeomorph_refl {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} (x : SymmetricProductSpace S d) :
    SymFamily.symmetricHomeomorph (MarkedSurface.refl S).map x = x := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact SymFamily.symmetricMap_mk _ p

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}

variable (n o) in
/-- The signed numbers of discs of the vertex `n` for the path `J` and the system `o`. -/
abbrev pathCount (J : n.diagram.StructurePath) (x y : n.diagram.spinGenerators s) : ℤ → ℤ :=
  AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ n.diagram.lower)
    (range ∘ n.diagram.upper) n.diagram.basepoint J x.1.1 y.1.1
    fun φ O => CoherentOrientation.diskSign o J φ O

variable (n o) in
/-- The signed numbers of discs of the vertex `n` for the system `o`. -/
abbrev officialCount (x y : n.diagram.spinGenerators s) : ℤ → ℤ :=
  pathCount n o n.path x y

/-- There are finitely many generators. -/
theorem finite_spinGenerators (hd : 0 < n.diagram.genus + 1 - 1) :
    Finite (n.diagram.spinGenerators s) :=
  have := (AnalyticBridge.pointed n.diagram hd).finite_generator
  inferInstanceAs (Finite {x : (AnalyticBridge.pointed n.diagram hd).Generator |
    x ∈ n.diagram.spinGenerators s})

variable {χ : ClassCharacter n.diagram.Surface (n.diagram.genus + 1 - 1)}
  {ε η : n.diagram.Generator → ℤˣ}

/-- The paths of the data of a diagram are tamed. -/
theorem isTamedPath_data (hd : 0 < n.diagram.genus + 1 - 1) {J : n.diagram.StructurePath}
    (hJ : (AnalyticBridge.data n.diagram hd).IsPath J) :
    IsTamedPath (torus (range ∘ n.diagram.lower)) (torus (range ∘ n.diagram.upper)) J :=
  isTamedPath_of_isPath (A := AnalyticBridge.data n.diagram hd) hJ

/-- **The numbers of discs** of a system with the absolute signs, for a path whose discs of low
index are regular. -/
theorem IsAbsolute.pathCount_eq [Fact (1 ≤ (3 : ℝ≥0∞))]
    (h : IsAbsolute o χ (n.diagram.spinGenerators s) ε) (hd : 0 < n.diagram.genus + 1 - 1)
    {J : n.diagram.StructurePath} (hJ : (AnalyticBridge.data n.diagram hd).IsPath J)
    (hlow : IsLowRegular (D := AnalyticBridge.pointed n.diagram hd) 3 (n.diagram.spinGenerators s)
      J) (x y : n.diagram.spinGenerators s) : pathCount n o J x y 0 = (ε x.1 * ε y.1 : ℤˣ) *
      ((absoluteRule n.diagram.Surface (n.diagram.genus + 1 - 1)).twist χ).discCount
        n.diagram.basepoint J x.1 y.1 := by
  obtain ⟨l, w, hw⟩ := (AnalyticBridge.data n.diagram hd).exists_range_eq_marked
  refine (integralHomology_count_eq_weightCount o J (fun x y ⟨⟨φ, _⟩, _, u, hu, _⟩ n hn =>
      GLUA.isClassMultiplicity_nonneg (AnalyticBridge.data _ hd).toNearlySymmetricData hJ hu
        ((AnalyticBridge.pointed _ hd).w_notMem (0 : Fin 1)) hn)
      ((AnalyticBridge.pointed _ hd).w_notMem (0 : Fin 1))
    (hlow.finite_levelDisc (by norm_num) ENNReal.ofNat_ne_top hJ rfl
      (fun a ha b hab => (isClassClosed_spinGenerators hd s a b hab).1 ha) hw
        (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor hd n.isAdmissible) (0 : Fin 1)
          x.2 y.2 0)).trans ?_
  refine Eq.trans (finsum_congr ?_) (mul_finsum _ _).symm
  intro t
  exact HasAbsoluteSigns.diskSign_eq h (fun _ => isTamedPath_data hd) hJ x.2 y.2 t.1

/-- The signs of the generators are determined up to one sign. -/
theorem IsAbsolute.mul_eq_mul (h : IsAbsolute o χ (n.diagram.spinGenerators s) ε)
    (h' : IsAbsolute o χ (n.diagram.spinGenerators s) η) (hd : 0 < n.diagram.genus + 1 - 1)
    {x y : n.diagram.Generator} (hx : x ∈ n.diagram.spinGenerators s)
    (hy : y ∈ n.diagram.spinGenerators s) : ε x * η x = ε y * η y :=
  (SpinClass.joined_of_mem_spinGenerators n.diagram hx hy).elim fun φ =>
    HasAbsoluteSigns.mul_eq_mul h h' n.mem_generic.1 (isTamedPath_data hd n.mem_generic.1) hx hy φ

/-- **Systems with the absolute signs** are, up to signs of the generators, the absolute one twisted
by a map to the circle with the trivial class. -/
theorem IsAbsoluteFor.exists_isAbsolute (h : IsAbsoluteFor s o) (hd : 0 < n.diagram.genus + 1 - 1)
    {W : C(n.diagram.Surface, Circle)} (hW : cls W = 0) :
    ∃ ε, IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε := by
  obtain ⟨ε, h⟩ := h
  let D := AnalyticBridge.pointed n.diagram hd
  obtain ⟨μ, hμ⟩ := exists_disc_classTwist_of_even D.isCurveFamily_lower D.isCurveFamily_upper
    (fun l _ => by rw [hW, map_zero]; exact Even.zero) (mem_singleton _) (upper_notMem D)
  exact ⟨ε * μ, HasAbsoluteSigns.mul_of_disc_eq h fun φ => by rw [hμ φ, Int.units_mul_self]; rfl⟩

section Hat

variable {G G' : Type} {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
  {F : (G × Flavour.hat.levels →₀ ℤ) →ₗ[ℤ] (G' × Flavour.hat.levels →₀ ℤ)}
  {e : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
  (h : InducesOnHomology F e)

include h

/-- A map of the hat flavour that is induced on homology commutes with the differentials. -/
theorem differential_hatChains_of_inducesOnHomology (t : G →₀ ℤ) :
    (hatComplex c').differential (hatChains G' (F ((hatChains G).symm t))) =
      hatChains G' (F ((hatChains G).symm ((hatComplex c).differential t))) := by
  refine (congrArg (fun v => hatChains G' (levelDifferential c' _ v))
    ((hatChains G').symm_apply_apply _)).trans ?_
  refine Eq.trans ?_
    (congrArg (fun v => hatChains G' (F v)) ((hatChains G).symm_apply_apply _)).symm
  exact congrArg (hatChains G') (LinearMap.congr_fun h.1 _).symm

/-- So it is a map of complexes with one class. -/
theorem isMap_of_inducesOnHomology : (hatComplex c).IsMap (hatComplex c')
    ((hatChains G').toLinearMap ∘ₗ F ∘ₗ (hatChains G).symm.toLinearMap) := by
  have key := differential_hatChains_of_inducesOnHomology h
  refine ⟨⟨fun _ _ => trivial, fun {s} _ hs => ?_, ?_⟩, fun _ _ _ => trivial⟩
  · exact (key s).trans ((congrArg (fun v => hatChains G' (F ((hatChains G).symm v))) hs).trans
      (LinearMap.map_zero ((hatChains G').toLinearMap ∘ₗ F ∘ₗ (hatChains G).symm.toLinearMap)))
  · rintro _ - - ⟨t, rfl⟩
    exact ⟨_, key t⟩

end Hat

/-- **Maps of Floer groups that are given by a matrix**, for complexes that are carried to parts of
others: the morphism there with this matrix, up to the signs of the generators. -/
theorem map_comp_hatIso_inv_comp_hom {G G' : Type} [Finite G'] {c : G → G → ℤ → ℤ}
    {c' : G' → G' → ℤ → ℤ} {b : G → G' → ℤ → ℤ}
    {e : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
    (he : InducesOnHomology (levelMap b Flavour.hat.levels) e) {C C' : ClassComplex}
    {ι : G → C.basis} {ι' : G' → C'.basis} {ε : G → ℤˣ} {ε' : G' → ℤˣ}
    (k : (hatComplex c).IsCarriedBy C ι ε) (k' : (hatComplex c').IsCarriedBy C' ι' ε')
    {f : (C.basis →₀ ℤ) →ₗ[ℤ] (C'.basis →₀ ℤ)} (hf : C.IsMap C' f) (μ : ℤˣ)
    (h₁ : ∀ x y, f (Finsupp.single (ι x) 1) (ι' y) = μ * (ε x * ε' y) * b x y 0)
    (h₂ : ∀ x v, f (Finsupp.single (ι x) 1) v ≠ 0 → ∃ y, ι' y = v) :
    SignedGroup.map e.toAddMonoidHom ≫ (hatIso c').inv ≫ ClassComplex.hom _ k'.isMap =
      (hatIso c).inv ≫ ClassComplex.hom _ k.isMap ≫ ClassComplex.hom f hf := by
  have hF := isMap_of_inducesOnHomology he
  have e₁ : SignedGroup.map e.toAddMonoidHom ≫ (hatIso c').inv =
      (hatIso c).inv ≫ ClassComplex.hom _ hF := (CommSq.mk (hom_comp_hatIso he hF)).vert_inv.w
  have e₂ := k.hom_comp_eq k' hF hf (μ := fun _ => μ) (fun _ _ _ => rfl) fun s _ =>
    ⟨0, (map_zero _).trans (sub_eq_zero.2 (ClassComplex.apply_signedChains (μ := fun _ => μ)
      k'.injective (fun x y => (h₁ x y).trans (congrArg (_ * ·) (hatChains_levelMap b x y).symm))
        h₂ s)).symm⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (CategoryStruct.comp · _) e₁).trans
    ((Category.assoc _ _ _).trans ?_))
  exact congrArg (CategoryStruct.comp _) e₂

section Complex

variable (hd : 0 < n.diagram.genus + 1 - 1)

/-- Over its own surface a diagram has its own generators. -/
theorem markedGenerator_own (x : (AnalyticBridge.pointed n.diagram hd).Generator) :
    markedGenerator (AnalyticBridge.pointed n.diagram hd) (ownSurface n hd) x = x :=
  Subtype.ext (symmetricHomeomorph_refl x.1)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (W : C(n.diagram.Surface, Circle))

/-- **The signed complex** of a vertex. -/
abbrev ownComplex : ClassComplex :=
  circleComplex (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) (ownPath n hd)

variable {j : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
  (FloerAnalysis.Isotopy.isDiagramFamily_lower _) (FloerAnalysis.Isotopy.isDiagramFamily_upper _)
  (AnalyticBridge.pointed n.diagram hd).crosses (ownSurface n hd)}

variable (j) in
/-- The differential of the signed complex of a path for the circles of a vertex. -/
theorem differential_circleComplex_own (x y : n.diagram.spinGenerators s) :
    (circleComplex (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) j).differential
        (Finsupp.single x 1) y = ((absoluteRule n.diagram.Surface (n.diagram.genus + 1 - 1)).twist
      (classTwist W {n.diagram.lower})).discCount n.diagram.basepoint j.2.1 x.1 y.1 := by
  have : Finite (circleComplex (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) j).basis :=
    finite_spinGenerators (n := n) hd
  refine (matrixMap_single_apply _ _ _ _).trans ((one_mul _).trans ?_)
  exact congrArg₂ (((absoluteRule n.diagram.Surface (n.diagram.genus + 1 - 1)).twist
    (classTwist W {n.diagram.lower})).discCount n.diagram.basepoint j.2.1)
      (markedGenerator_own hd x.1) (markedGenerator_own hd y.1)

variable {W}

/-- **The complex of the numbers of discs of a path** is its signed complex, up to the signs of the
generators. -/
theorem IsAbsolute.isCarriedBy_circleComplex
    (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
    (hj : (AnalyticBridge.data n.diagram hd).IsPath j.2.1)
    (hlow : IsLowRegular (D := AnalyticBridge.pointed n.diagram hd) 3 (n.diagram.spinGenerators s)
      j.2.1) : (hatComplex (pathCount n o j.2.1)).IsCarriedBy
        (circleComplex (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) j) (fun x => x)
          fun x => ε x.1 where
  injective _ _ h := h
  classes_iff {x y} := iff_of_true (by
    have h : joinedPoints (AnalyticBridge.pointed n.diagram hd).lower
        (AnalyticBridge.pointed n.diagram hd).upper x.1 y.1 :=
      SpinClass.joined_of_mem_spinGenerators n.diagram x.2 y.2
    exact (congrArg₂ (joinedPoints (AnalyticBridge.pointed n.diagram hd).lower
      (AnalyticBridge.pointed n.diagram hd).upper) (markedGenerator_own hd x.1)
        (markedGenerator_own hd y.1)).mpr h) trivial
  exists_eq {x v} _ := ⟨v, rfl⟩
  entry x y := by
    have := finite_spinGenerators (n := n) hd
    refine (differential_circleComplex_own hd W j x y).trans ?_
    refine Eq.trans ?_ (congrArg (_ * ·) ((hatChains_levelMap (pathCount n o j.2.1) x y).trans
      (h.pathCount_eq hd hj hlow x y))).symm
    rw [← mul_assoc, ← Units.val_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

/-- **The Floer group of a path** for the circles of a vertex is the homology of its signed complex.
-/
def circleIso (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
    (hj : (AnalyticBridge.data n.diagram hd).IsPath j.2.1)
    (hlow : IsLowRegular (D := AnalyticBridge.pointed n.diagram hd) 3 (n.diagram.spinGenerators s)
      j.2.1) :
    SignedGroup.ofGroup (n.diagram.integralHomology o j.2.1 .hat (n.diagram.spinGenerators s)) ≅
      (circleComplex (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) j).group :=
  (hatIso (pathCount n o j.2.1)).symm ≪≫
    @asIso _ _ _ _ _ ((h.isCarriedBy_circleComplex hd hj hlow).isIso_hom fun x => ⟨x, rfl⟩)

/-- **The complex of the official counts** is the signed complex of the vertex. -/
theorem IsAbsolute.isCarriedBy
    (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε) :
    (hatComplex (officialCount n o)).IsCarriedBy (ownComplex hd W) (fun x => x) fun x => ε x.1 :=
  h.isCarriedBy_circleComplex hd (j := ownPath n hd) n.mem_generic.1
    (Placement.isLowRegular_of_mem_genericPaths hd n.mem_generic _)

/-- **The Floer group of a vertex** is the homology of its signed complex. -/
def ownIso (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε) :
    officialGroup n o ≅ (ownComplex hd W).group :=
  circleIso hd (j := ownPath n hd) h n.mem_generic.1
    (Placement.isLowRegular_of_mem_genericPaths hd n.mem_generic _)

/-- It does not depend on the signs of the generators. -/
theorem ownIso_eq
    (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
    (h' : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) η) :
    ownIso hd h = ownIso hd h' :=
  Iso.ext (congrArg ((hatIso (officialCount n o)).inv ≫ ·) ((h.isCarriedBy hd).hom_eq
    (h'.isCarriedBy hd) fun x y _ => h.mul_eq_mul h' hd x.2 y.2))

section Maps

variable {hd' : 0 < n'.diagram.genus + 1 - 1} {W' : C(n'.diagram.Surface, Circle)}
  {ε' : n'.diagram.Generator → ℤˣ}
  (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
  (h' : IsAbsolute o' (classTwist W' {n'.diagram.lower}) (n'.diagram.spinGenerators s) ε')
  {c : n.diagram.spinGenerators s → n'.diagram.spinGenerators s → ℤ → ℤ}
  {f : (n.diagram.spinGenerators s →₀ ℤ) →ₗ[ℤ] (n'.diagram.spinGenerators s →₀ ℤ)}

/-- **Maps of Floer groups that are given by a matrix** are the morphisms of the signed complexes
with this matrix, up to the signs of the generators. -/
theorem map_comp_circleIso
    {j' : CirclePath (E := AnalyticBridge.pointed n'.diagram hd') (spinTuples s n'.diagram)
      (FloerAnalysis.Isotopy.isDiagramFamily_lower _)
      (FloerAnalysis.Isotopy.isDiagramFamily_upper _)
      (AnalyticBridge.pointed n'.diagram hd').crosses (ownSurface n' hd')} {hj hlow hj' hlow'}
    {e : n.diagram.integralHomology o j.2.1 .hat (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' j'.2.1 .hat (n'.diagram.spinGenerators s)}
    (he : InducesOnHomology (levelMap c Flavour.hat.levels) e)
    (hf : (circleComplex (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) j).IsMap
      (circleComplex (E := AnalyticBridge.pointed n'.diagram hd') W' (0 : Fin 1) j') f) (μ : ℤˣ)
    (hc : ∀ x y, f (Finsupp.single x 1) y = μ * (ε x.1 * ε' y.1) * c x y 0) :
    SignedGroup.map e.toAddMonoidHom ≫ (circleIso hd' h' hj' hlow').hom =
      (circleIso hd h hj hlow).hom ≫ ClassComplex.hom f hf := by
  have := finite_spinGenerators (n := n') hd'
  exact (map_comp_hatIso_inv_comp_hom he (h.isCarriedBy_circleComplex hd hj hlow)
    (h'.isCarriedBy_circleComplex hd' hj' hlow') hf μ hc fun _ v _ => ⟨v, rfl⟩).trans
      (Category.assoc _ _ _).symm

/-- So are isomorphisms of the Floer groups of vertices. -/
theorem officialHom_comp_ownIso {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : InducesOnHomology (levelMap c Flavour.hat.levels) e.toLinearMap)
    (hf : (ownComplex hd W).IsMap (ownComplex hd' W') f) (μ : ℤˣ)
    (hc : ∀ x y, f (Finsupp.single x 1) y = μ * (ε x.1 * ε' y.1) * c x y 0) :
    officialHom e ≫ (ownIso hd' h').hom = (ownIso hd h).hom ≫ ClassComplex.hom f hf :=
  map_comp_circleIso hd (j := ownPath n hd) (j' := ownPath n' hd') h h' he hf μ hc

end Maps

end Complex

end RefinedNotions.SignedNaturality
