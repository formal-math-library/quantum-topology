/-
The states of marked spheres and the mapping cylinders of twists and half twists.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Readout.Moves
import Canon.Lemmas.DefectTQFT.RT.IsModular
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.BallState

/-!
# Spaces of standard spheres as spaces of morphisms

The space of a standard sphere with coloured points is the space of morphisms from the unit into the
word of the colours.  The vector of a morphism is that of the solid ball with this morphism on a
coupon.  The twist at a point acts by the twist of its colour and the half twist of two neighbours
by their braiding.

## Main definitions and results

* `RefinedNotions.InvariantStates.colouredSphere`: the standard sphere with coloured points.
* `RefinedNotions.InvariantStates.ballState`: the vector of the solid ball with a coupon.
* `RefinedNotions.InvariantStates.exists_reading`: the spaces as spaces of morphisms.
-/

open BordismB BordismB.MarkedSurface CategoryTheory MonoidalCategory DGGPR Set Function
open BordismPresentation.ModularFunctor FarTopology.ConformalBlocks
open FarTopology.ConformalBlocks.Skein
open DefectTQFT.MappingCylinder
open TensorCat (tensorWord braidAt twistAt)
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace RefinedNotions.InvariantStates

/-- Isotopic diffeomorphisms of a marked surface have the same mapping cylinders between its
decorations. -/
theorem isMappingCylinder_of_isotopic {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    [RightRigidCategory C] {S : MarkedSurface} {δ : SurfaceDecoration S} {a b : S.points → C}
    {s t : Set S.points} {h h' : Morphism.MarkedDiffeo S S} (hiso : Morphism.Isotopic h h')
    {M : DecoratedCobordism (δ.decorate a s) (δ.decorate b t)}
    (hM : M.IsMappingCylinder h.1) : M.IsMappingCylinder h'.1 := by
  obtain ⟨F, hF, rfl, rfl⟩ := hiso
  let H (t : ℝ) : Morphism.MarkedDiffeo S S :=
    ⟨(F 0).1.symm.trans (F t).1, (F 0).2.symm.trans (F t).2⟩
  have hfix (t : ℝ) (y : S.points) : (H t).1 y = y := by
    have hiso : Morphism.Isotopic (F 0) (F t) :=
      ⟨fun u => F (u * t), hF.comp ((((contDiff_id.mul contDiff_const).contMDiff).comp
        contMDiff_fst).prodMk contMDiff_snd), congrArg F (zero_mul t), congrArg F (one_mul t)⟩
    have hx : (F 0).1.symm y ∈ S.points := ((F 0).2.symm.apply_mem_points_iff _).2 y.2
    exact (hiso.apply_eq hx).symm.trans ((F 0).1.apply_symm_apply _)
  have key := trans_isotopy hM (fun t => (H t).1)
    (hF.comp (contMDiff_fst.prodMk ((F 0).1.symm.contMDiff.comp contMDiff_snd)))
    (fun x => (F 0).1.apply_symm_apply x) ?_ ?_
  · have e : (F 0).1.trans (H 1).1 = (F 1).1 :=
      Diffeomorph.ext fun x => congrArg (F 1).1 ((F 0).1.symm_apply_apply x)
    exact e ▸ key
  · rintro t q ⟨y, -, rfl⟩
    exact hfix t y
  · rintro t q ⟨y, -, rfl⟩
    exact exists_pos_mfderiv_vec_eq δ (H t) y (hfix t y)

open ParametrizedSurface (StandardSphere Morphism IsDiscHomeo DiscHomeo)

variable {C : Type 1} {m : ℕ}

/-- The standard sphere with points of given colours. -/
abbrev colouredSphere (δ : SurfaceDecoration (standardSphere (m + 1))) (c : Fin (m + 1) → C) :
    DecoratedSurface C :=
  δ.decorate (fun p => c ((standardNumbering (m + 1)).symm p)) univ

variable [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ}

/-- The vector of the solid ball with the coupon `u` to a word with entries. -/
def ballState (Z : DefectTQFT.RTTheory ℂ θ r) (M₀ : CGP.UnitBall.Model) {L : List C}
    (u : 𝟙_ C ⟶ tensorWord L) : Z.obj (faceSphere (RibbonDiagramB.boundary (wordRow L))) :=
  DefectTQFT.fillingVector Z.map Z.unit (drawnBall M₀
    (couponDrawing (RibbonDiagramB.id (wordRow L)) (u ≫ eqToHom (obj_wordRow L).symm)))

/-- **The space of a coloured sphere is a space of morphisms**, on which balls, twists and half
twists are coupons, twists of colours and braidings. -/
theorem exists_reading (Z : DefectTQFT.RTTheory ℂ θ r) (M₀ : CGP.UnitBall.Model)
    (δ : SurfaceDecoration (standardSphere (m + 1))) :
    ∃ R : ∀ c : Fin (m + 1) → C,
        (𝟙_ C ⟶ tensorWord (List.ofFn fun k : Fin (m + 1) => c k.rev)) ≃ₗ[ℂ]
          Z.obj (colouredSphere δ c),
      (∃ g : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (standardSphere (m + 1)).surface.carrier, ∀ c : Fin (m + 1) → C,
        (∃ K : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary (wordRow
          (List.ofFn fun k : Fin (m + 1) => c k.rev)))) (colouredSphere δ c),
            K.IsMappingCylinder g) ∧
        ∀ K : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary (wordRow
          (List.ofFn fun k : Fin (m + 1) => c k.rev)))) (colouredSphere δ c),
            K.IsMappingCylinder g → ∀ u, R c u = (Z.map K).hom (ballState Z M₀ u)) ∧
      (∀ (c : Fin (m + 1) → C) (j : Fin m) (A : List C) (X : C) (B : List C)
          (hs : (List.ofFn fun k : Fin (m + 1) => c k.rev) = A ++ X :: B)
          (_ : A.length = m - 1 - (j : ℕ))
          (M : DecoratedCobordism (colouredSphere δ c) (colouredSphere δ c)),
          M.IsMappingCylinder (pointTurn (m + 1) j.succ 1).1 → ∀ u,
        (Z.map M).hom (R c u) = R c (u ≫ eqToHom (congrArg tensorWord hs) ≫
          twistAt θ A X B ≫ eqToHom (congrArg tensorWord hs.symm))) ∧
      ∀ (hn : 2 ≤ m + 1) (c c' : Fin (m + 1) → C) (i : Fin (m - 1)) (A : List C) (X Y : C)
          (B : List C) (_ : ∀ a, c' (_root_.Equiv.swap (leftMark i).succ
            ((leftMark i).succ + 1) a) = c a)
          (hs : (List.ofFn fun k : Fin (m + 1) => c k.rev) = A ++ X :: Y :: B)
          (ht : A ++ Y :: X :: B = List.ofFn fun k : Fin (m + 1) => c' k.rev)
          (_ : A.length = m - 2 - (i : ℕ))
          (M : DecoratedCobordism (colouredSphere δ c) (colouredSphere δ c')),
          M.IsMappingCylinder (halfTurn (m + 1) hn (leftMark i).succ).1 → ∀ u,
        (Z.map M).hom (R c u) = R c' (u ≫ eqToHom (congrArg tensorWord hs) ≫
          braidAt A X Y B ≫ eqToHom (congrArg tensorWord ht)) := by
  have hθ := Z.isModular
  have hr := Z.sq_eq_premodularDim
  obtain ⟨rigid⟩ := hθ.1.1.rigid
  obtain ⟨ab, rfl⟩ := hθ.1.1.abelian
  have := hθ.1.1.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hθ.1.1.monoidalLinear
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let _ := @Fintype.ofFinite _ hθ.2.1
  have hG := Z.isGraphTQFT
  obtain ⟨Th, Inv, e₁, hT, he, -, hη⟩ := exists_graphTheory_of_isGraphTQFT hθ hr hG
  obtain ⟨F, P, hP, -, -, hloc, f, hf, hfd, hfk, hΦ⟩ := exists_standardStructure (m + 1)
  have hev : RespectsEval θ Th := hT.respectsEval hθ
  have hproj : AllProjective C := allProjective hθ
  have hS : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      (standardSphere (m + 1)).surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  let col (c : Fin (m + 1) → C) (p : (standardSphere (m + 1)).points) : C :=
    c ((standardNumbering (m + 1)).symm p)
  choose B hB using fun c => F.exists_cylinder_symm δ (col c)
  choose A hA using fun c => F.exists_cylinder δ (col c)
  have hAB := fun c => F.map_comp_cylinders hG.1 δ (col c) (hA c) (hB c)
  have hw (c : Fin (m + 1) → C) : (List.ofFn fun k => col c (P.order k)) =
      List.ofFn fun k : Fin (m + 1) => c k.rev := by
    refine congrArg List.ofFn (funext fun k => congrArg c ?_)
    rw [hP, _root_.Equiv.symm_apply_apply]
  let iB (c) : Z.obj (F.model.decorate (col c)) ≅ Z.obj (colouredSphere δ c) :=
    ⟨Z.map (B c), Z.map (A c), (hAB c).2, (hAB c).1⟩
  let R₀ (c) : (𝟙_ C ⟶ tensorWord (List.ofFn fun k => col c (P.order k))) ≃ₗ[ℂ]
      Z.obj (colouredSphere δ c) :=
    (LinearEquiv.ofBijective _ (F.bijective_readVec hθ hr hT M₀ hev hproj P (col c))).trans
      ((e₁ _).trans (iB c).toLinearEquiv)
  let R (c) : (𝟙_ C ⟶ tensorWord (List.ofFn fun k : Fin (m + 1) => c k.rev)) ≃ₗ[ℂ]
      Z.obj (colouredSphere δ c) :=
    (Linear.homCongr ℂ (Iso.refl _) (eqToIso (congrArg tensorWord (hw c).symm))).trans (R₀ c)
  have hR₀ (c u) : R₀ c u = (Z.map (B c)).hom (e₁ _ (F.readVec M₀ hev hproj P (col c) u)) := rfl
  have hRu (c u) : R c u = R₀ c (u ≫ eqToHom (congrArg tensorWord (hw c).symm)) := by
    simp [R, Linear.homCongr_apply]
  have hmove {c c' : Fin (m + 1) → C}
      {d : MarkedSurface.Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))}
      {M : DecoratedCobordism (colouredSphere δ c) (colouredSphere δ c')}
      (hM : M.IsMappingCylinder d.1) {f : Morphism F.parametrized F.parametrized}
      (hfw : f.weight = 0) {h : DiscHomeo f.perm} (hh : Quot.mk _ h = f.isotopyClass)
      (hrep : F.model.Represents F.model h d.1) (hc : ∀ i, col c i = col c' (f.perm i))
      {u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => col c (P.order k))}
      {v : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => col c' (P.order k))}
      (key : Th.functor.map (cylinderMor (wordModel P) (wordModel P) f (col c'))
            (placedVec M₀ hev hproj P (fun i => col c' (f.perm i)) _
              (boundary_wordRow_ofFn P fun i => col c' (f.perm i))
              (u ≫ eqToHom (congrArg tensorWord
                (congrArg List.ofFn (funext fun k => hc (P.order k)))))) =
          placedVec M₀ hev hproj P (col c') _ (boundary_wordRow_ofFn P (col c')) v) :
      (Z.map M).hom (R₀ c u) = R₀ c' v := by
    rw [hR₀, hR₀]
    exact F.map_cylinder_readVec hG.1 he M₀ hev hproj hS P f hfw hh d.2.1 hrep δ (col c) (col c')
      hc hM (hB c) (hB c') u v key
  have hn₀ : m + 1 ≠ 0 := Nat.succ_ne_zero m
  refine ⟨R, ?_, fun c j A X D hs hlen M hM u => ?_,
    fun hn c c' i A X Y D hl hs ht hlen M hM u => ?_⟩
  · obtain ⟨g, hg⟩ := exists_map_ball hG.1 he hη M₀ hev hproj F P hn₀ δ hS
    refine ⟨g, fun c => ?_⟩
    obtain ⟨hK, h⟩ := hg (col c) _ (hw c).symm
    refine ⟨hK, fun K hKc u => ?_⟩
    rw [hRu, hR₀]
    exact h K hKc (B c) (hB c) u
  · obtain ⟨d, hiso, H, hHb, hH0, hH1, -, hH⟩ := exists_pointTurn_model hf hfd hfk hΦ hloc j
    obtain ⟨f', g', h', hrep, hfw, hg', hτ, hh', hR', -⟩ := F.exists_morphism_of_homotopy P d
      (_root_.Equiv.refl _) H hHb hH1 fun t a w hw => hH t a w hw
    have hc (x) : col c x = col c (f'.perm x) := by
      obtain ⟨k, rfl⟩ := P.order.surjective x
      rw [hτ]
      rfl
    have hturn : P.IsTurnAt A.length g' := fun z =>
      (hg' _).trans ((hH0 z).trans (by rw [hlen]; rfl))
    have hcw := (congrArg List.ofFn (funext fun k => (hc (P.order k)).symm)).trans
      ((hw c).trans hs)
    rw [hRu, hRu]
    refine hmove (isMappingCylinder_of_isotopic hiso hM) hfw hh' hR' hc ?_
    refine ((congrArg (Th.functor.map _) (placedVec_eq_wordVec M₀ hev hproj P
      (fun i => col c (f'.perm i)) hn₀ _)).trans ?_).trans
        (placedVec_eq_wordVec M₀ hev hproj P (col c) hn₀ _).symm
    refine (map_cylinderMor_twist M₀ hev hproj P A X D f' hrep hfw hturn (col c) hn₀ hcw
      (hs.symm.trans (hw c).symm) _).trans
        (congrArg (fun w => wordVec P (col c) M₀ hev hproj hn₀ w) ?_)
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  · obtain ⟨d, hiso, H, hHb, hH0, hH1, -, hH⟩ := exists_halfTurn_model hf hfd hfk hΦ hloc hn i
    have hp : m - 2 - (i : ℕ) + 1 < m + 1 := by have := i.isLt; omega
    obtain ⟨f', g', h', hrep, hfw, hg', hτ, hh', hR', -⟩ := F.exists_morphism_of_homotopy P d
      (_root_.Equiv.swap (⟨m - 2 - (i : ℕ), by omega⟩ : Fin (m + 1)) ⟨m - 2 - (i : ℕ) + 1, hp⟩)
      H hHb hH1 fun t a w hw => by
        have h := hH t a w hw
        rw [← val_swap_succ hp] at h
        exact h
    have hc (x) : col c x = col c' (f'.perm x) := by
      obtain ⟨k, rfl⟩ := P.order.surjective x
      have h₁ : (⟨m - 2 - (i : ℕ), by omega⟩ : Fin (m + 1)).rev = (leftMark i).succ + 1 :=
        Fin.ext (by
          rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp [leftMark]; omega))]
          simp [leftMark, Fin.val_rev]
          omega)
      have h₂ : (⟨m - 2 - (i : ℕ) + 1, hp⟩ : Fin (m + 1)).rev = (leftMark i).succ :=
        Fin.ext (by
          simp [leftMark, Fin.val_rev]
          omega)
      rw [hτ, hP, hP]
      show c ((standardNumbering (m + 1)).symm _) = c' ((standardNumbering (m + 1)).symm _)
      rw [_root_.Equiv.symm_apply_apply, _root_.Equiv.symm_apply_apply,
        Fin.rev_injective.map_swap, h₁, h₂, _root_.Equiv.swap_comm, hl]
    have htw : P.IsHalfTwistAt P A.length g' := fun z =>
      (hg' _).trans ((hH0 z).trans (by rw [hlen]; rfl))
    have hcw := (congrArg List.ofFn (funext fun k => (hc (P.order k)).symm)).trans
      ((hw c).trans hs)
    rw [hRu, hRu]
    refine hmove (isMappingCylinder_of_isotopic hiso hM) hfw hh' hR' hc ?_
    refine ((congrArg (Th.functor.map _) (placedVec_eq_wordVec M₀ hev hproj P
      (fun i => col c' (f'.perm i)) hn₀ _)).trans ?_).trans
        (placedVec_eq_wordVec M₀ hev hproj P (col c') hn₀ _).symm
    refine (map_cylinderMor_braiding M₀ hev hproj P P A X Y D f' hrep hfw htw (col c') hn₀ hcw
      (ht.trans (hw c').symm) _).trans
        (congrArg (fun w => wordVec P (col c') M₀ hev hproj hn₀ w) ?_)
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

end RefinedNotions.InvariantStates
