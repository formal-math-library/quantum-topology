import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CommutatorIntegrals
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.DiagonalClass
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.AffineCoefficients
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SecondPoints
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.PrestackProducts

/-!
# The class of a point of a curve

The class of the diagonal of a curve restricts to the pairs with a given second point.  This is the
class of the point.  Its crystal has no fibres at the other points of the curve.  So the class kills
the maps of sheaves that vanish over an open part that contains the point.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsSeenOver`: maps that are seen over an open part of the curve.
* `SatakeTheory.MainEquivalence.IsDiagonalClass.isPointClass`: points have classes.
* `SatakeTheory.MainEquivalence.exists_isPointClass`: they are seen over open parts.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry SSet DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory.Tori Functor.LaxMonoidal
open LanglandsTheory.CrystalPoint (schemePrestack openDeRham)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours

/-- A map `u` from the unit to a crystal on the curve **is seen over `W`** if it kills the maps of
sheaves over the curve that vanish over `W`. -/
def IsSeenOver {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
    (W : X.left.Opens) {J : Type u} (j : J) {P : sheafColours (tuplesDeRham X J)}
    (u : 𝟙_ _ ⟶ P) : Prop :=
  ∀ {Z Z' : Prestack k} {p : Z ⟶ tuplesDeRham X J} {a : Z' ⟶ _} {i : Z' ⟶ Z},
    IsPullback (Hom.points a) (Hom.points i) (Hom.points (openDeRham W))
      (Hom.points (p ≫ entryPoint X j)) →
    ∀ {F G : sheafColours Z} {g : F ⟶ G}, (colourPullback i).map g = 0 →
      g ≫ (ρ_ G).inv ≫ G ◁ (ε (colourPullback p) ≫ (colourPullback p).map u) = 0

/-- Maps that are seen over a part are seen over larger ones. -/
theorem IsSeenOver.mono {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
    {V W : X.left.Opens} (h : V ≤ W) {J : Type u} {j : J} {P : sheafColours (tuplesDeRham X J)}
    {u : 𝟙_ _ ⟶ P} (hu : IsSeenOver V j u) : IsSeenOver W j u := by
  intro Z Z' p a i sq F G g hg
  have hV : leftFibrations (Hom.points (openDeRham V)) :=
    (InfinityCat.IsDiscreteLeftFibration.of_comp (isDiscreteLeftFibration_functorDeRham _)
      ((Hom.points_proj (openDeRham V)).symm ▸
        isDiscreteLeftFibration_functorDeRham _)).leftFibrations
  obtain ⟨q, hq, -⟩ := openOver_lift W (openι V) (by simpa using h)
  have hq' : (schemeDeRham k).map q ≫ openDeRham W = openDeRham V :=
    ((schemeDeRham k).map_comp q (openι W)).symm.trans (congrArg _ hq)
  obtain ⟨t, -, ht⟩ := exists_hom_of_isPullback sq (strictPullback.snd _ _ hV ≫ _)
    (strictPullback.fst _ _ hV) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hq').trans
      (strictPullback.condition _ _ hV).symm))
  have := additive_colourPullback t
  have hg' : (colourPullback (t ≫ i)).map g = 0 := by
    rw [Functor.congr_hom (colourPullback_comp (rfl : t ≫ i = _)) g, Functor.comp_map, hg, Functor.map_zero,
      Limits.zero_comp, Limits.comp_zero]
  exact hu (strictPullback.isPullback_points _ _ hV).flip (ht ▸ hg')

section Diagonal

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Pairs on the diagonal have equal points. -/
theorem tuplesDiagonal_diagonal (i : Labels.{u} 1) :
    (tuplesDiagonal X fun _ : Labels.{u} 1 => (⟨0⟩ : Labels.{u} 0)) ≫
      (tuplesDiagonal X fun _ : Labels.{u} 0 => i) = 𝟙 _ :=
  (tuplesDiagonal_comp X _ _).symm.trans ((congrArg (tuplesDiagonal X)
    (funext fun ⟨_⟩ => congrArg ULift.up (Subsingleton.elim (α := Fin 1) _ _))).trans
      (tuplesDiagonal_id X))

variable [CharZero k] {T : sheafColours (tuplesDeRham X (Labels.{u} 1))}
  {H ℓ : sheafColours (point k)} {τ : 𝟙_ _ ⟶ T} {χ : T ⟶ (constantColour _).obj ℓ}
  {h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H} {c : ℓ ⟶ H}

/-- The coefficients of the class of the diagonal are not zero. -/
theorem IsDiagonalClass.not_isZero (hτ : IsDiagonalClass τ χ h c) (hτ' : τ ≠ 0) :
    ¬ Limits.IsZero ℓ := by
  intro hℓ
  have := additive_colourPullback (toPoint (tuplesDeRham X (Labels.{u} 1)))
  have := additive_colourPullback (tuplesDiagonal X fun _ : Labels.{u} 1 => (⟨0⟩ : Labels.{u} 0))
  have := hτ.isIso_onDiagonal
  have hT : Limits.IsZero ((onDiagonal X).obj T) :=
    ((onDiagonal X).map_isZero ((constantColour _).map_isZero hℓ)).of_iso
      (asIso ((onDiagonal X).map χ))
  have h₁ : 𝟙 T = 0 := (hτ.isUniversalArrowTo_id T).1 (hT.eq_of_src _ _)
  exact hτ' ((Category.comp_id τ).symm.trans (h₁ ▸ Limits.comp_zero))

variable [IsSmoothProjectiveCurve X.hom]

/-- **The class of a point of a curve** is the class of the diagonal on the pairs with this second
point. -/
theorem IsDiagonalClass.isPointClass (hτ : IsDiagonalClass τ χ h c) (hℓ : ¬ Limits.IsZero ℓ)
    {r : tuplesDeRham X PUnit.{u + 1} ⟶ tuplesDeRham X (Labels.{u} 0)} [IsIso r]
    {z : point k ⟶ tuplesDeRham X PUnit.{u + 1}}
    {s : tuplesDeRham X PUnit.{u + 1} ⟶ tuplesDeRham X (Labels.{u} 1)}
    (h₀ : s ≫ tuplesDiagonal X (fun _ : Labels.{u} 0 => (⟨0⟩ : Labels.{u} 1)) = r)
    (h₁ : s ≫ tuplesDiagonal X (fun _ : Labels.{u} 0 => (⟨1⟩ : Labels.{u} 1)) =
      toPoint _ ≫ z ≫ r) :
    IsPointClass z (ε (colourPullback s) ≫ (colourPullback s).map τ)
      ((colourPullback s).map χ ≫ eqToHom (colourPullback_constantColour s ℓ)) := by
  have sq := isPullback_section_diagonal (isPullback_pairs X) (tuplesDiagonal_diagonal ⟨0⟩)
    (tuplesDiagonal_diagonal ⟨1⟩) h₀ h₁
  refine ⟨isUniversalArrowTo_section (isUniversallyLeftAdjointable_diagonal X)
    (isDiscreteLeftFibration_tuplesDiagonal X _).leftFibrations sq hτ.isUniversalArrowTo_id, ?_,
      fun h₂ => ?_⟩
  · obtain ⟨e, -, -⟩ := exists_colourPullback_square
      (show (z ≫ r) ≫ tuplesDiagonal X _ = z ≫ s from
        ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w))
    have := hτ.isIso_onDiagonal
    have : IsIso ((colourPullback z).map ((colourPullback s).map χ)) :=
      (NatIso.isIso_map_iff e χ).1 (inferInstanceAs (IsIso ((colourPullback (z ≫ r)).map
        ((onDiagonal X).map χ))))
    rw [Functor.map_comp]
    infer_instance
  · obtain ⟨x, hx, hx'⟩ := hτ.exists_integral
    have h₃ : (colourPullback s).map (τ ≫ χ) = 0 := by
      rw [Category.assoc] at h₂
      have h₃ := (cancel_epi _).1 (h₂.trans Limits.comp_zero.symm)
      rw [← Category.assoc, ← Functor.map_comp] at h₃
      exact (cancel_mono _).1 (h₃.trans Limits.zero_comp.symm)
    have h₄ : (colourPullback (inv r ≫ s)).map (τ ≫ χ) = 0 := by
      have := additive_colourPullback (inv r)
      rw [Functor.congr_hom (colourPullback_comp (rfl : inv r ≫ s = _)) (τ ≫ χ), Functor.comp_map, h₃,
        Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
    rw [← hx'] at h₄
    refine map_integral_ne_zero (ζ := z ≫ r) ?_ ?_ hτ.isUniversalArrowTo hx hℓ h₄
    · rw [Category.assoc, h₀, IsIso.inv_hom_id]
    · rw [Category.assoc, h₁, ← Category.assoc, toPoint_ext (inv r ≫ toPoint _) (toPoint _)]

end Diagonal

/-- **Over each open part of a curve there is a point with a class** that is seen over this part. -/
theorem exists_isPointClass {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (W : X.left.Opens)
    [Nonempty W] {ℓ : sheafColours (point k)} (i : Nonempty (ℓ ≅ (toColours _).obj
      ((hoObj (structureSheaf (point k)) :
        StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧))) :
    ∃ (z : point k ⟶ tuplesDeRham X PUnit.{u + 1})
      (G : sheafColours (tuplesDeRham X PUnit.{u + 1})) (τ : 𝟙_ _ ⟶ G)
      (χ : G ⟶ (constantColour _).obj ℓ), IsPointClass z τ χ ∧ IsSeenOver W PUnit.unit τ := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨T, τ, χ, H, h, c, hτ⟩ := exists_isDiagonalClass (X := X) i
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  have : SmoothOfRelativeDimension 1 X.hom := inferInstance
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsProper X.hom := inferInstance
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  let X' : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨X, ‹_›, inferInstanceAs (IsSeparated X.hom), inferInstanceAs (QuasiCompact X.hom)⟩
  -- a point of the part, and an affine part around it
  obtain ⟨y, hyW, hy⟩ := nonempty_inter_closedPoints (Set.nonempty_coe_sort.1 ‹Nonempty W›)
    W.isOpen.isLocallyClosed
  obtain ⟨V, hV, hyV, hVW⟩ := exists_isAffineOpen_mem_and_subset hyW
  let x (v : X.left) (hv : IsClosed {v}) : CoarseFunctor.smoothPoint k ⟶ X' :=
    ObjectProperty.homMk (Over.homMk (pointOfClosedPoint X.hom v hv)
      (pointOfClosedPoint_comp X.hom v hv))
  obtain ⟨s', hs'⟩ := exists_toPoint_comp_eq_id k
  let z : point k ⟶ (schemePrestack X).deRham := s' ≫ (schemeDeRham k).map (x y hy).hom
  have hz : toPoint _ ≫ z = (schemeDeRham k).map (x y hy).hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs').trans (Category.id_comp _))
  -- its class
  let e : tuplesDeRham X PUnit.{u + 1} ⟶ (schemePrestack X).deRham := entryPoint X PUnit.unit
  have : IsIso e := isIso_entryPoint_default X
  let r : tuplesDeRham X PUnit.{u + 1} ⟶ tuplesDeRham X (Labels.{u} 0) :=
    tuplesDiagonal X fun _ => PUnit.unit
  have : IsIso r := ⟨tuplesDiagonal X fun _ => ⟨0⟩, (tuplesDiagonal_comp X _ _).symm.trans
    (tuplesDiagonal_id X), (tuplesDiagonal_comp X _ _).symm.trans ((congrArg (tuplesDiagonal X)
      (funext fun ⟨_⟩ => congrArg ULift.up (Subsingleton.elim (α := Fin 1) _ _))).trans
        (tuplesDiagonal_id X))⟩
  obtain ⟨s, hs, hs'⟩ := exists_hom_of_isPullback (f := toPoint _) (g := toPoint _)
    (isPullback_pairs X) (inv e ≫ r) (toPoint _ ≫ z ≫ inv e ≫ r) (toPoint_ext _ _)
  refine ⟨z ≫ inv e, (colourPullback (e ≫ s)).obj T, _, _,
    hτ.isPointClass (hτ.not_isZero (hτ.ne_zero i)) (r := r) (s := e ≫ s) ?_ ?_,
      IsSeenOver.mono hVW fun {Z Z' p a i} sq {F G g} hg => ?_⟩
  · rw [Category.assoc, hs, IsIso.hom_inv_id_assoc]
  · rw [Category.assoc, hs', ← Category.assoc, toPoint_ext (e ≫ toPoint _) (toPoint _),
      Category.assoc]
  -- the crystal has no fibres at the other points
  have : (pullbackColourMap hm z).IsRightAdjoint :=
    isRightAdjoint_colourPullback hm (isUniversallyLeftAdjointable_of_point (X := X') z).1
  let adj := Adjunction.ofIsRightAdjoint (pullbackColourMap hm z)
  have : IsIso ((adj.homEquiv _ _).symm (𝟙 ((colourPullback z).obj ((colourPullback s).obj T)))) :=
    (adj.isUniversalArrowTo_iff _).1 (isUniversalArrowTo_section
      (isUniversallyLeftAdjointable_diagonal X)
        (isDiscreteLeftFibration_tuplesDiagonal X _).leftFibrations
          (isPullback_section_diagonal (isPullback_pairs X) (tuplesDiagonal_diagonal ⟨0⟩)
            (tuplesDiagonal_diagonal ⟨1⟩) hs hs') hτ.isUniversalArrowTo_id)
  let θ : (colourPullback p).obj ((colourPullback (e ≫ s)).obj T) =
      (colourPullback (p ≫ e)).obj ((colourPullback s).obj T) :=
    colourPullback_obj_eq (Category.assoc _ _ _).symm T
  have := additive_colourPullback i
  have h₁ {N : sheafColours Z} (f : G ⟶ N) : (colourPullback i).map (g ≫ f) = 0 := by
    rw [Functor.map_comp, hg, Limits.zero_comp]
  refine (cancel_mono (G ◁ eqToHom θ)).1 (map_injective_of_forall_isZero (X := X') (hm := hm) hV
    (fun v hv => ?_) sq F G ?_)
  · have hv' : IsClosed {v} := (ClassicalLanglands.CurveBridge.eq_genericPoint_or_isClosed X.hom
      v).resolve_left fun h => hv (h ▸ ((genericPoint_spec X.left).mem_open_set_iff V.2).2
        ⟨y, trivial, hyV⟩)
    have : LocallyOfFiniteType (CoarseFunctor.smoothPoint k).obj.hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of k))))
    refine ⟨x v hv', pointOfClosedPoint_apply X.hom v hv' _, (isZero_obj_of_notMem (X := X') hz adj
      (x v hv').hom ?_ _).of_iso ((pullbackColourMap hm _).mapIso (asIso ((adj.homEquiv _ _).symm
        (𝟙 ((colourPullback z).obj ((colourPullback s).obj T))))).symm)⟩
    rintro ⟨w, hw⟩
    have h : v = y := (pointOfClosedPoint_apply X.hom v hv' w).symm.trans
      (hw.trans (pointOfClosedPoint_apply X.hom y hy _))
    exact hv (h ▸ hyV)
  · rw [Category.assoc, Limits.zero_comp]
    exact (h₁ _).trans ((colourPullback i).map_zero _ _).symm

end SatakeTheory.MainEquivalence
