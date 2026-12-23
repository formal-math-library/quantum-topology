import Canon.Lemmas.CategoryTheory.NatTransCommShiftOne
import Canon.Lemmas.InfinityCat.CompactObjects.SuspensionCompact
import Canon.Lemmas.InfinityCat.HoTwoCells
import Canon.Lemmas.SatakeTheory.MainEquivalence.StableShift

/-!
# Naturality of the compatibility with shifts

The last corner of a suspension square of a stable infinity-category is the shift of the first, and
the way in which a functor that preserves small colimits commutes with the shift is determined by
its values on suspension squares.  So equivalent functors are isomorphic compatibly with the
shifts, and the compatibility of a composite is the composite of the compatibilities.

## Main definitions

* `SatakeTheory.StableHomotopy.suspensionIso`: the last corner of a suspension square as a shift.

## Main results

* `SatakeTheory.StableHomotopy.component_comp_suspensionIso`: maps of suspension squares.
* `SatakeTheory.StableHomotopy.map_suspensionIso`: images of suspension squares.
* `SatakeTheory.StableHomotopy.exists_iso_commShift`: equivalent functors.
* `SatakeTheory.StableHomotopy.commShift_comp`: composites.
-/

universe w u

open CategoryTheory Simplicial SSet InfinityCat Opposite MonoidalCategory InfinityFoundations
open InfinityCat.MapEdge (component mapEdge)

noncomputable section

namespace SatakeTheory.StableHomotopy

/-- A natural square, up to identifications of its objects. -/
theorem square_conj {A B : Type*} [Category* A] [Category* B] (S : A ⥤ B)
    {a a₁ a₂ a₃ : A} {b b₁ b₂ b₃ : B} {P : b₁ ⟶ b₂} {Q : a₁ ⟶ a₂} {p : b = b₁} {p' : b₂ = b₃}
    {q : a = a₁} {q' : a₂ = a₃} {Y' : b₃ ⟶ S.obj a₃} {Y : b ⟶ S.obj a}
    (key : (eqToHom p ≫ P ≫ eqToHom p') ≫ Y' = Y ≫ S.map (eqToHom q ≫ Q ≫ eqToHom q')) :
    P ≫ eqToHom p' ≫ Y' ≫ S.map (eqToHom q'.symm) =
      (eqToHom p.symm ≫ Y ≫ S.map (eqToHom q)) ≫ S.map Q := by
  subst p p' q q'
  simpa using key

variable {C D E : SSet.{u}} (hC : IsStableCategory C)

/-- The last corner of a suspension square is the shift of the first. -/
def suspensionIso {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hz : diagramVertex z ∈ (suspensionDiagrams C).obj (op ⦋0⦌)) :
    (hoObj (z.app _ (unitSquareVertex 1 1)) : StableHomotopy hC) ≅
      (shiftFunctor (StableHomotopy hC) (1 : ℤ)).obj (hoObj (z.app _ (unitSquareVertex 0 0))) :=
  eqToIso (congrArg hoObj (evalAt_app_diagramVertex z _).symm) ≪≫
    (suspensionShiftIso hC).symm.app (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, hz⟩) ≪≫
    (shiftFunctor (StableHomotopy hC) (1 : ℤ)).mapIso
      (eqToIso (congrArg hoObj (evalAt_app_diagramVertex z _)))

theorem suspensionIso_hom {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hz : diagramVertex z ∈ (suspensionDiagrams C).obj (op ⦋0⦌)) : (suspensionIso hC hz).hom =
      eqToHom (congrArg hoObj (evalAt_app_diagramVertex z _).symm) ≫
        (suspensionShiftIso hC).inv.app (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, hz⟩) ≫
        (shiftFunctor (StableHomotopy hC) (1 : ℤ)).map
          (eqToHom (congrArg hoObj (evalAt_app_diagramVertex z _))) :=
  rfl

/-- Equal squares have the same identification. -/
theorem suspensionIso_congr {z z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (h : z = z')
    (hz : diagramVertex z ∈ (suspensionDiagrams C).obj (op ⦋0⦌))
    (hz' : diagramVertex z' ∈ (suspensionDiagrams C).obj (op ⦋0⦌)) :
    (suspensionIso hC hz).hom =
      eqToHom (congrArg (fun z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
        (hoObj (z.app _ (unitSquareVertex 1 1)) : StableHomotopy hC)) h) ≫
          (suspensionIso hC hz').hom ≫ (shiftFunctor (StableHomotopy hC) (1 : ℤ)).map
            (eqToHom (congrArg (fun z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
              (hoObj (z.app _ (unitSquareVertex 0 0)) : StableHomotopy hC)) h.symm)) := by
  subst h
  exact ((Category.id_comp _).trans ((congrArg ((suspensionIso hC hz).hom ≫ ·)
    ((shiftFunctor (StableHomotopy hC) (1 : ℤ)).map_id _)).trans (Category.comp_id _))).symm

/-- A map of suspension squares is compatible with the identification of the last corners with the
shifts of the first. -/
theorem component_comp_suspensionIso {z z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hz : diagramVertex z ∈ (suspensionDiagrams C).obj (op ⦋0⦌))
    (hz' : diagramVertex z' ∈ (suspensionDiagrams C).obj (op ⦋0⦌))
    (H : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H = z) (h₁ : ι₁ ≫ H = z') :
    (show (hoObj (z.app _ (unitSquareVertex 1 1)) : StableHomotopy hC) ⟶
        hoObj (z'.app _ (unitSquareVertex 1 1)) from
      edgeHoClass (component H h₀ h₁ (unitSquareVertex 1 1))) ≫ (suspensionIso hC hz').hom =
      (suspensionIso hC hz).hom ≫ (shiftFunctor (StableHomotopy hC) (1 : ℤ)).map
        (edgeHoClass (component H h₀ h₁ (unitSquareVertex 0 0))) := by
  have := hC.quasicategory
  let c : Edge (diagramVertex z) (diagramVertex z') := mapEdge H h₀ h₁
  let c' : Edge (X := (suspensionDiagrams C : SSet.{u})) ⟨_, hz⟩ ⟨_, hz'⟩ :=
    Edge.mk ⟨c.edge, edge_mem_fullSubcomplex_of_mem
      (P := {F | IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)}) c
      ((vertex_mem_fullSubcomplex_iff_pred _ _).1 hz)
      ((vertex_mem_fullSubcomplex_iff_pred _ _).1 hz')⟩
    (Subtype.ext c.src_eq) (Subtype.ext c.tgt_eq)
  have key := (suspensionShiftIso hC).inv.naturality (edgeHoClass c')
  simp only [Functor.comp_map] at key
  rw [hoFunctor_map_edgeHoClass (suspensionTarget C) c'
      (component H h₀ h₁ (unitSquareVertex 1 1)) (evalAt_app_mapEdge H h₀ h₁ _),
    hoFunctor_map_edgeHoClass (suspensionSource C) c'
      (component H h₀ h₁ (unitSquareVertex 0 0)) (evalAt_app_mapEdge H h₀ h₁ _)] at key
  rw [suspensionIso_hom, suspensionIso_hom]
  exact square_conj (shiftFunctor (StableHomotopy hC) (1 : ℤ)) key

variable {hC} {hD : IsStableCategory D} {hE : IsStableCategory E}

/-- A functor that preserves small colimits keeps the identification of the last corner of a
suspension square with the shift of the first. -/
theorem map_suspensionIso [UnivLE.{w, u}] {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{w} F)
    {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hz : diagramVertex z ∈ (suspensionDiagrams C).obj (op ⦋0⦌))
    (hz' : diagramVertex (z ≫ F) ∈ (suspensionDiagrams D).obj (op ⦋0⦌)) :
    letI := commShift (hC := hC) (hD := hD) hF
    (map hC hD F).map (suspensionIso hC hz).hom ≫
        ((map hC hD F).commShiftIso (1 : ℤ)).hom.app (hoObj (z.app _ (unitSquareVertex 0 0))) =
      (suspensionIso hD hz').hom := by
  have := hC.quasicategory
  have := hD.quasicategory
  let := suspensionHasShift hC
  let := suspensionHasShift hD
  have hF₂ := (preservesSmallColimits_iff F).1 hF (Λ[2, 0] : SSet.{u}) fun _ => inferInstance
  have hF₀ : ∀ x, IsZeroVertex C x → IsZeroVertex D (F.app _ x) :=
    fun _ hx => isZeroVertex_app_of_preservesSmallColimits hF hD.exists_zero hx
  have spec := exists_shiftOneIso hF₂ hF₀ (suspensionShiftIso hC) (suspensionShiftIso hD)
    hC.exists_zero (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hC) _)
  have hout : (hoFunctor.map (suspensionDiagramsMap hF₂ hF₀)).toFunctor.obj
      (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, hz⟩) =
        hoObj (X := (suspensionDiagrams D : SSet.{u})) ⟨_, hz'⟩ :=
    congrArg (hoObj (X := (suspensionDiagrams D : SSet.{u})))
      (Subtype.ext (ihom_map_app_diagramVertex _ F))
  have key : ∀ (a b : hoFunctor.obj (suspensionDiagrams D : SSet.{u})) (h : a = b),
      (suspensionShiftIso hD).inv.app b = eqToHom (congrArg _ h.symm) ≫
        (suspensionShiftIso hD).inv.app a ≫ eqToHom (congrArg _ h) := by
    rintro a _ rfl
    simp
  refine Eq.trans (congrArg (fun i => _ ≫ i.hom.app _)
    (Functor.CommShift.ofOne_commShiftIso_one spec.choose)) ?_
  have h := map_connecting _ _ _ spec.choose (𝟙 _)
    (congrArg hoObj (evalAt_app_diagramVertex z (unitSquareVertex 1 1)).symm) _
    (congrArg hoObj (evalAt_app_diagramVertex z (unitSquareVertex 0 0)))
    (spec.choose_spec (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, hz⟩))
    (congrArg _ hout) _ (key _ _ hout)
    (congrArg hoObj (evalAt_app_diagramVertex (z ≫ F) (unitSquareVertex 1 1)).symm)
    (congrArg hoObj (evalAt_app_diagramVertex (z ≫ F) (unitSquareVertex 0 0)))
  rw [Category.id_comp, CategoryTheory.Functor.map_id] at h
  exact h.trans (Category.id_comp _)

/-- A compatibility with shifts, up to identifications of objects. -/
private theorem map_conj {A B : Type*} [Category* A] [Category* B] {sA : A ⥤ A} {sB : B ⥤ B}
    {F : A ⥤ B} (e : sA ⋙ F ⟶ F ⋙ sB) {x x' y y' : A} {u u' v v' : B} {s : x ⟶ sA.obj y}
    {s' : u ⟶ sB.obj v} {p' : F.obj x = u} {q' : v = F.obj y}
    (key : F.map s ≫ e.app y = eqToHom p' ≫ s' ≫ sB.map (eqToHom q')) (p : x' = x) (q : y = y')
    (a : F.obj x' = u') (b : u' = u) (c : v = v') (d : v' = F.obj y') :
    F.map (eqToHom p ≫ s ≫ sA.map (eqToHom q)) ≫ e.app y' =
      eqToHom a ≫ (eqToHom b ≫ s' ≫ sB.map (eqToHom c)) ≫ sB.map (eqToHom d) := by
  subst p q b c
  simpa using key

/-- The identification of corners and its image, up to identifications of objects. -/
theorem map_suspensionIso_conj [UnivLE.{w, u}] {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{w} F)
    {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D} (h : z ≫ F = z')
    (hz : diagramVertex z ∈ (suspensionDiagrams C).obj (op ⦋0⦌))
    (hz' : diagramVertex z' ∈ (suspensionDiagrams D).obj (op ⦋0⦌))
    {x y : StableHomotopy hC} {x' y' : StableHomotopy hD}
    (p : x = hoObj (z.app _ (unitSquareVertex 1 1)))
    (q : hoObj (z.app _ (unitSquareVertex 0 0)) = y) (a : (map hC hD F).obj x = x')
    (p' : x' = hoObj (z'.app _ (unitSquareVertex 1 1)))
    (q' : hoObj (z'.app _ (unitSquareVertex 0 0)) = y') (b : y' = (map hC hD F).obj y) :
    letI := commShift (hC := hC) (hD := hD) hF
    (map hC hD F).map (eqToHom p ≫ (suspensionIso hC hz).hom ≫
        (shiftFunctor (StableHomotopy hC) (1 : ℤ)).map (eqToHom q)) ≫
        ((map hC hD F).commShiftIso (1 : ℤ)).hom.app y =
      eqToHom a ≫ (eqToHom p' ≫ (suspensionIso hD hz').hom ≫
        (shiftFunctor (StableHomotopy hD) (1 : ℤ)).map (eqToHom q')) ≫
          (shiftFunctor (StableHomotopy hD) (1 : ℤ)).map (eqToHom b) := by
  let := commShift (hC := hC) (hD := hD) hF
  exact map_conj ((map hC hD F).commShiftIso (1 : ℤ)).hom
    ((map_suspensionIso (hC := hC) (hD := hD) hF hz (h ▸ hz')).trans
      (suspensionIso_congr hD h (h ▸ hz') hz')) p q a p' q' b

/-- Transformations that agree at the first corners of suspension squares are equal. -/
theorem natTrans_ext {A : Type*} [Category* A] {F G : StableHomotopy hC ⥤ A} {τ τ' : F ⟶ G}
    (h : ∀ (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C),
      diagramVertex z ∈ (suspensionDiagrams C).obj (op ⦋0⦌) →
        τ.app (hoObj (z.app _ (unitSquareVertex 0 0))) =
          τ'.app (hoObj (z.app _ (unitSquareVertex 0 0)))) : τ = τ' := by
  ext X
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  obtain ⟨z, hz, rfl⟩ := (exists_suspensionSquare_corner hC x).1
  exact h z hz

/-- **Equivalent functors are isomorphic compatibly with the shifts.** -/
theorem exists_iso_commShift [UnivLE.{w, u}] {F G : C ⟶ D}
    (hF : SSet.PreservesSmallColimits.{w} F) (hG : SSet.PreservesSmallColimits.{w} G)
    (h : AreNaturallyEquivalent F G) :
    letI := commShift (hC := hC) (hD := hD) hF
    letI := commShift (hC := hC) (hD := hD) hG
    ∃ i : map hC hD F ≅ map hC hD G, NatTrans.CommShift i.hom ℤ := by
  have := hC.quasicategory
  have := hD.quasicategory
  let := commShift (hC := hC) (hD := hD) hF
  let := commShift (hC := hC) (hD := hD) hG
  obtain ⟨H, H₀, H₁, hH⟩ := h
  let F' : (⟨C, inferInstance⟩ : QCat.{u}) ⟶ ⟨D, inferInstance⟩ := ObjectProperty.homMk F
  let G' : (⟨C, inferInstance⟩ : QCat.{u}) ⟶ ⟨D, inferInstance⟩ := ObjectProperty.homMk G
  let τ : map hC hD F ⟶ map hC hD G := TwoCells.homotopyNatTrans (f := F') (g := G') H H₀ H₁
  have hτ : ∀ X, IsIso (τ.app X) := fun X => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    exact (MapEdge.isInvertibleTransformation_iff H H₀ H₁).1 hH x
  have : IsIso τ := NatIso.isIso_of_isIso_app τ
  refine ⟨asIso τ, .of_one ⟨natTrans_ext fun z hz => ?_⟩⟩
  have hcomp : ∀ p, component ((z ▷ Δ[1]) ≫ H) (by rw [← H₀]; rfl : ι₀ ≫ _ = z ≫ F)
      (by rw [← H₁]; rfl : ι₁ ≫ _ = z ≫ G) p = component H H₀ H₁ (z.app _ p) := fun p =>
    Edge.ext (congrArg SSet.yonedaEquiv (by
      rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, const_comp]))
  have key := component_comp_suspensionIso hD (comp_mem_suspensionDiagrams hC hD hF hz)
    (comp_mem_suspensionDiagrams hC hD hG hz) ((z ▷ Δ[1]) ≫ H) (by rw [← H₀]; rfl)
    (by rw [← H₁]; rfl)
  rw [hcomp, hcomp] at key
  have hF' := map_suspensionIso (hC := hC) (hD := hD) hF hz
    (comp_mem_suspensionDiagrams hC hD hF hz)
  have hG' := map_suspensionIso (hC := hC) (hD := hD) hG hz
    (comp_mem_suspensionDiagrams hC hD hG hz)
  refine (cancel_epi ((map hC hD F).mapIso (suspensionIso hC hz)).hom).1 ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hF').trans
    ((key.symm.trans (congrArg (_ ≫ ·) hG'.symm)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (τ.naturality (suspensionIso hC hz).hom).symm).trans
        (Category.assoc _ _ _)))))

/-- **The compatibility of a composite with the shifts.** -/
theorem commShift_comp [UnivLE.{w, u}] {F : C ⟶ D} {G : D ⟶ E}
    (hF : SSet.PreservesSmallColimits.{w} F) (hG : SSet.PreservesSmallColimits.{w} G)
    (hFG : SSet.PreservesSmallColimits.{w} (F ≫ G)) :
    letI := commShift (hC := hC) (hD := hD) hF
    letI := commShift (hC := hD) (hD := hE) hG
    letI := commShift (hC := hC) (hD := hE) hFG
    NatTrans.CommShift (eqToHom (map_comp (hC := hC) (hD := hD) (hE := hE) F G)) ℤ := by
  let := commShift (hC := hC) (hD := hD) hF
  let := commShift (hC := hD) (hD := hE) hG
  let := commShift (hC := hC) (hD := hE) hFG
  have happ : ∀ X, (eqToHom (map_comp (hC := hC) (hD := hD) (hE := hE) F G)).app X = 𝟙 _ :=
    fun X => (eqToHom_app _ _).trans (eqToHom_refl _ _)
  refine .of_one ⟨natTrans_ext fun z hz => ?_⟩
  have hzF := comp_mem_suspensionDiagrams hC hD hF hz
  have hF' := map_suspensionIso (hC := hC) (hD := hD) hF hz hzF
  have hG' := map_suspensionIso (hC := hD) (hD := hE) hG hzF
    (comp_mem_suspensionDiagrams hD hE hG hzF)
  have hFG' := map_suspensionIso (hC := hC) (hD := hE) hFG hz
    (comp_mem_suspensionDiagrams hC hE hFG hz)
  let x : StableHomotopy hC := hoObj (z.app _ (unitSquareVertex 0 0))
  let s := shiftFunctor (StableHomotopy hE) (1 : ℤ)
  have h₁ : ((map hC hE (F ≫ G)).commShiftIso (1 : ℤ)).hom.app x ≫ s.map ((eqToHom
      (map_comp (hC := hC) (hD := hD) (hE := hE) F G)).app x) =
        ((map hC hE (F ≫ G)).commShiftIso (1 : ℤ)).hom.app x := by
    refine (congrArg (fun t => ((map hC hE (F ≫ G)).commShiftIso (1 : ℤ)).hom.app x ≫ s.map t)
      (happ x)).trans ?_
    exact (congrArg (_ ≫ ·) (s.map_id _)).trans (Category.comp_id _)
  have h₂ : (eqToHom (map_comp (hC := hC) (hD := hD) (hE := hE) F G)).app
      ((shiftFunctor (StableHomotopy hC) (1 : ℤ)).obj x) ≫
        ((map hC hD F ⋙ map hD hE G).commShiftIso (1 : ℤ)).hom.app x =
      (map hD hE G).map (((map hC hD F).commShiftIso (1 : ℤ)).hom.app x) ≫
        ((map hD hE G).commShiftIso (1 : ℤ)).hom.app ((map hC hD F).obj x) :=
    (congrArg (· ≫ _) (happ _)).trans
      ((Category.id_comp _).trans (Functor.commShiftIso_comp_hom_app _ _ _ _))
  have h₃ : (map hC hE (F ≫ G)).map (suspensionIso hC hz).hom =
      (map hD hE G).map ((map hC hD F).map (suspensionIso hC hz).hom) := by
    have h := (eqToHom (map_comp (hC := hC) (hD := hD) (hE := hE) F G)).naturality
      (suspensionIso hC hz).hom
    exact (Category.comp_id _).symm.trans (((congrArg (_ ≫ ·) (happ _)).symm.trans h).trans
      ((congrArg (· ≫ _) (happ _)).trans (Category.id_comp _)))
  refine (cancel_epi ((map hC hE (F ≫ G)).mapIso (suspensionIso hC hz)).hom).1 ?_
  refine (congrArg (_ ≫ ·) h₁).trans (Eq.trans ?_ ((congrArg (_ ≫ ·) h₂).trans
    (congrArg (· ≫ _) h₃)).symm)
  refine hFG'.trans (hG'.symm.trans ?_)
  refine (congrArg (· ≫ _) ((congrArg (map hD hE G).map hF'.symm).trans
    ((map hD hE G).map_comp _ _))).trans ?_
  exact Category.assoc ((map hD hE G).map ((map hC hD F).map (suspensionIso hC hz).hom))
    ((map hD hE G).map (((map hC hD F).commShiftIso (1 : ℤ)).hom.app x))
    (((map hD hE G).commShiftIso (1 : ℤ)).hom.app ((map hC hD F).obj x))

end SatakeTheory.StableHomotopy

end
