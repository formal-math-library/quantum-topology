import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.ShiftTransformations

/-!
# Connecting maps of suspension squares

A suspension square of a stable infinity-category gives an isomorphism from its last corner to the
shift of its first corner in the homotopy category. It is natural for transformations of squares,
and functors that preserve small colimits carry these maps to each other.

## Main definition and results

* `SatakeTheory.StableHomotopy.connecting`: the connecting map of a suspension square.
* `SatakeTheory.StableHomotopy.ofEdge_comp_connecting`: transformations of squares.
* `SatakeTheory.StableHomotopy.map_ofEdge`, `SatakeTheory.StableHomotopy.map_connecting`: functors.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityFoundations InfinityCat

noncomputable section

namespace SatakeTheory.StableHomotopy

variable {C D : SSet.{u}} (hC : IsStableCategory C) (hD : IsStableCategory D)

/-- The object of the homotopy category given by a vertex. -/
def ofVertex (x : C _⦋0⦌) : StableHomotopy hC :=
  hoObj x

/-- The map of the homotopy category given by an edge. -/
def ofEdge {x y : C _⦋0⦌} (e : Edge x y) : ofVertex hC x ⟶ ofVertex hC y :=
  Truncated.HomotopyCategory.homMk e.toTruncated

variable {K K' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}

section

variable (hK : diagramVertex K ∈ (suspensionDiagrams C).obj (op ⦋0⦌)) {x y : C _⦋0⦌}
  (hx : K.app _ (unitSquareVertex 0 0) = x) (hy : K.app _ (unitSquareVertex 1 1) = y)

include hx hy in
/-- A suspension square identifies its last corner with the shift of its first corner. -/
theorem exists_connecting : ∃ s : ofVertex hC y ⟶ (ofVertex hC x)⟦(1 : ℤ)⟧,
    letI := suspensionHasShift hC
    HEq s ((suspensionShiftIso hC).inv.app (hoObj ⟨diagramVertex K, hK⟩)) := by
  subst hx hy
  exact ⟨_, HEq.rfl⟩

/-- The map from the last corner of a suspension square to the shift of the first. -/
def connecting : ofVertex hC y ⟶ (ofVertex hC x)⟦(1 : ℤ)⟧ :=
  (exists_connecting hC hK hx hy).choose

/-- The connecting map between the corners themselves. -/
theorem connecting_rfl : letI := suspensionHasShift hC
    connecting hC hK rfl rfl = (suspensionShiftIso hC).inv.app (hoObj ⟨diagramVertex K, hK⟩) :=
  eq_of_heq (exists_connecting hC hK rfl rfl).choose_spec

instance : IsIso (connecting hC hK hx hy) := by
  subst hx hy
  rw [connecting_rfl]
  let := suspensionHasShift hC
  exact ((suspensionShiftIso hC).symm.app (hoObj ⟨diagramVertex K, hK⟩)).isIso_hom

end

/-- Connecting maps are natural for transformations of suspension squares. -/
theorem ofEdge_comp_connecting (hK : diagramVertex K ∈ (suspensionDiagrams C).obj (op ⦋0⦌))
    (hK' : diagramVertex K' ∈ (suspensionDiagrams C).obj (op ⦋0⦌))
    (H : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H = K) (h₁ : ι₁ ≫ H = K')
    {x y x' y' : C _⦋0⦌} (hx : K.app _ (unitSquareVertex 0 0) = x)
    (hy : K.app _ (unitSquareVertex 1 1) = y) (hx' : K'.app _ (unitSquareVertex 0 0) = x')
    (hy' : K'.app _ (unitSquareVertex 1 1) = y') (a : Edge x x') (b : Edge y y')
    (ha : a.edge = yonedaEquiv (lift (SSet.const (unitSquareVertex 0 0)) (𝟙 Δ[1]) ≫ H))
    (hb : b.edge = yonedaEquiv (lift (SSet.const (unitSquareVertex 1 1)) (𝟙 Δ[1]) ≫ H)) :
    ofEdge hC b ≫ connecting hC hK' hx' hy' =
      connecting hC hK hx hy ≫ (ofEdge hC a)⟦(1 : ℤ)⟧' := by
  subst hx hy hx' hy'
  let := suspensionHasShift hC
  obtain ⟨E, hE⟩ := exists_edge_of_homotopy H h₀ h₁
  let E' : Edge (X := (suspensionDiagrams C : SSet.{u})) ⟨diagramVertex K, hK⟩
      ⟨diagramVertex K', hK'⟩ :=
    Edge.mk ⟨E.edge, mem_fullSubcomplex_of_edge (P := {F | IsCoexactTriangle C F ∧
        IsZeroVertex C (squareCorner C F 1 0)}) E ((vertex_mem_fullSubcomplex_iff_pred _ _).1 hK)
          ((vertex_mem_fullSubcomplex_iff_pred _ _).1 hK')⟩
      (Subtype.ext E.src_eq) (Subtype.ext E.tgt_eq)
  have h := (suspensionShiftIso hC).inv.naturality
    (Truncated.HomotopyCategory.homMk E'.toTruncated)
  have hs : (hoFunctor.map (suspensionSource C)).toFunctor.map
      (Truncated.HomotopyCategory.homMk E'.toTruncated) =
        Truncated.HomotopyCategory.homMk a.toTruncated :=
    (Truncated.mapHomotopyCategory_homMk _ _).trans (congrArg
      (fun d => Truncated.HomotopyCategory.homMk d) (Truncated.Edge.ext ((hE _).trans ha.symm)))
  have ht : (hoFunctor.map (suspensionTarget C)).toFunctor.map
      (Truncated.HomotopyCategory.homMk E'.toTruncated) =
        Truncated.HomotopyCategory.homMk b.toTruncated :=
    (Truncated.mapHomotopyCategory_homMk _ _).trans (congrArg
      (fun d => Truncated.HomotopyCategory.homMk d) (Truncated.Edge.ext ((hE _).trans hb.symm)))
  unfold ofEdge
  rw [← hs, ← ht, connecting_rfl, connecting_rfl]
  exact h

/-- The value of a functor on the object of a vertex. -/
def mapVertex (F : C ⟶ D) {x : C _⦋0⦌} {x' : D _⦋0⦌} (h : F.app _ x = x') :
    (map hC hD F).obj (ofVertex hC x) ≅ ofVertex hD x' :=
  eqToIso (congrArg (ofVertex hD) h)

/-- The value of a functor on the map of an edge. -/
theorem map_ofEdge (F : C ⟶ D) {x y : C _⦋0⦌} {x' y' : D _⦋0⦌} (hx : F.app _ x = x')
    (hy : F.app _ y = y') {e : Edge x y} {e' : Edge x' y'} (he : F.app _ e.edge = e'.edge) :
    (map hC hD F).map (ofEdge hC e) ≫ (mapVertex hC hD F hy).hom =
      (mapVertex hC hD F hx).hom ≫ ofEdge hD e' := by
  subst hx hy
  obtain rfl : e.map F = e' := Edge.ext he
  exact (Category.comp_id _).trans ((Truncated.mapHomotopyCategory_homMk _ _).trans
    (Category.id_comp _).symm)

/-- A functor that preserves small colimits carries connecting maps to connecting maps. -/
theorem map_connecting [UnivLE.{w, u}] {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{w} F)
    {K' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D} (hKF : K ≫ F = K')
    (hK : diagramVertex K ∈ (suspensionDiagrams C).obj (op ⦋0⦌))
    (hK' : diagramVertex K' ∈ (suspensionDiagrams D).obj (op ⦋0⦌))
    {x y : C _⦋0⦌} (hx : K.app _ (unitSquareVertex 0 0) = x)
    (hy : K.app _ (unitSquareVertex 1 1) = y) {x' y' : D _⦋0⦌} (hx' : F.app _ x = x')
    (hy' : F.app _ y = y') (hx'' : K'.app _ (unitSquareVertex 0 0) = x')
    (hy'' : K'.app _ (unitSquareVertex 1 1) = y') :
    letI := commShift hC hD hF
    (map hC hD F).map (connecting hC hK hx hy) ≫
        ((map hC hD F).commShiftIso (1 : ℤ)).hom.app (ofVertex hC x) ≫
          (mapVertex hC hD F hx').hom⟦(1 : ℤ)⟧' =
      (mapVertex hC hD F hy').hom ≫ connecting hD hK' hx'' hy'' := by
  have := hC.quasicategory
  have := hD.quasicategory
  let := suspensionHasShift hC
  let := suspensionHasShift hD
  subst hKF hx hy hx' hy'
  obtain ⟨h, h', he⟩ := exists_isSuspensionShift_commShift (hC := hC) (hD := hD) hF
  have h₀ := he (hoObj ⟨diagramVertex K, hK⟩)
  have e : (hoFunctor.map (suspensionDiagramsMap h h')).toFunctor.obj
      (hoObj ⟨diagramVertex K, hK⟩) =
        hoObj (X := (suspensionDiagrams D : SSet.{u})) ⟨diagramVertex (K ≫ F), hK'⟩ :=
    congrArg (hoObj (X := (suspensionDiagrams D : SSet.{u})))
      (Subtype.ext (ihom_map_app_diagramVertex _ F))
  have key : ∀ (a b : hoFunctor.obj (suspensionDiagrams D : SSet.{u})) (h : a = b),
      (suspensionShiftIso hD).inv.app a = eqToHom (congrArg _ h) ≫
        (suspensionShiftIso hD).inv.app b ≫
          (shiftFunctor (hoFunctor.obj D) (1 : ℤ)).map (eqToHom (congrArg _ h.symm)) := by
    rintro a _ rfl
    simp
  have conj : ∀ {X X' Y Y' : hoFunctor.obj D} (t : X ⟶ Y⟦(1 : ℤ)⟧) (p : X = X') (q : X' = X)
      (r : Y = Y') (s : Y' = Y), eqToHom p ≫ (eqToHom q ≫ t ≫
        (shiftFunctor (hoFunctor.obj D) (1 : ℤ)).map (eqToHom r)) ≫
          (shiftFunctor (hoFunctor.obj D) (1 : ℤ)).map (eqToHom s) = t := by
    rintro X _ Y _ t rfl _ rfl _
    simp
  rw [key _ _ e] at h₀
  have h₁ := connecting_rfl hD hK'
  rw [connecting_rfl]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h₁.symm)
  exact ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.comp_id _))).trans (h₀.trans (conj _ _ _ _ _))).trans (Category.id_comp _).symm

end SatakeTheory.StableHomotopy

end
