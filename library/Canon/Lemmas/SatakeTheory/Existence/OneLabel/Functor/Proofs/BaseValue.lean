import Canon.Lemmas.CategoryTheory.StableSystem.ExtendHom
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibrePoints
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineClasses
import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.SectionBijective
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.IdleValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.UnitValue
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.AffineDetermined

/-!
# The value at the trivial loop

A crystal on the lattice ambient without maps from the crystal of the trivial loop has no homology
in degree zero at this point: by Kashiwara's theorem this is a matter of crystals on the point.  So
the crystals of stable systems without maps from the unit have none at the points whose loop is an
arc.

## Main results

* `SatakeTheory.homologyVanishes_of_hom_structureSheaf`: crystals on the point;
* `SatakeTheory.bijective_crystalPullback_of_isClosedImmersion`: maps of crystals and closed
  subschemes;
* `SatakeTheory.OneLabel.LatticeCrystals.homologyVanishes_toCrystals_zero`: stable systems.
-/

noncomputable section

universe u v w x y

open CategoryTheory Opposite AlgebraicGeometry LanglandsStatement LanglandsTheory DerivedGeometry
  InfinityCat SSet Simplicial
open DerivedGeometry.Prestack (valueTuple dgPoints)
open LanglandsTheory.CrystalPoint (dgPoint schemePrestack algebra_dgPoint)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The de Rham space of a final scheme is the point. -/
theorem isIso_proj_deRham_of_isTerminal {X : Over (Spec (CommRingCat.of k))}
    (hX : Limits.IsTerminal X) : IsIso (schemePrestack X).deRham.proj := by
  let e := (Prestack.schemeDeRham k).mapIso (hX.uniqueUpToIso Over.mkIdTerminal)
  have := Prestack.isIso_proj_schemeDeRham_final (k := k)
  have : IsIso (Prestack.Hom.points e.hom) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map e.hom))
  have h : Prestack.Hom.points e.hom ≫ _ = (schemePrestack X).deRham.proj :=
    Prestack.Hom.points_proj e.hom
  rw [← h]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ this ‹_›

/-- **Crystals on the point** without maps from the structure sheaf have no homology in degree
zero. -/
theorem homologyVanishes_of_hom_structureSheaf {X : Over (Spec (CommRingCat.of k))}
    (hX : Limits.IsTerminal X) {K : OneLabel.Crystals (schemePrestack X)}
    [h : Subsingleton ((SSet.hoObj (Prestack.structureSheaf (schemePrestack X).deRham) :
      OneLabel.Crystals (schemePrestack X)) ⟶ K)] {z : CrystalPoint (schemePrestack X)}
    (hz : IsField z.alg) (a) :
    ((valueTuple (schemePrestack X).deRham K.as.as (dgPoint z)).obj
      a).toDGModule.HomologyVanishes 0 := by
  let Z := (schemePrestack X).deRham
  have := isIso_proj_deRham_of_isTerminal hX
  let g := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ (.of k k))
  have hg : Z.proj.app _ ((inv Z.proj).app _ g) = g := by
    rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id]
    rfl
  obtain ⟨b, hb, hb'⟩ := Tori.exists_dgPoint_of_isStronglyInitial (S := Z)
    ((isStronglyInitial_app_iff_of_isIso Z.proj _).1 (hg.symm ▸
      isStronglyInitial_ofAlgebraFunctor_ground k)) hg
  let _ : Preadditive (Prestack.qcohHo.obj (op Z)) :=
    hoPreadditive (Prestack.isStableCategory_qcoh Z)
  have hU : Prestack.HasUnitValue hb' (SSet.hoObj (Prestack.structureSheaf Z)) :=
    ⟨eqToIso (congrArg SSet.hoObj (Prestack.pointValue_structureSheaf hb')) ≪≫ unitShiftZeroIso⟩
  have h₀ := (forall_hom_eq_zero_iff hb' hb hU (M := K)).1 fun x => h.elim _ _
  obtain ⟨e⟩ := hb.nonempty_edge (dgPoint z)
  let _ : Field z.alg := hz.toField
  refine (forall_homologyVanishes_iff_of_fieldEdge K.as.as e hb' (algebra_dgPoint z)
    (isFieldAlgebra_resolvedAlgebra k) (isFieldAlgebra_resolvedAlgebra z.alg) 0).1 ?_ a
  exact (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes 0)
    (Prestack.valueTuple_eq_pointValue hb' K.as.as)).mpr fun _ => h₀

/-- **Pullback to a closed subscheme** is bijective on maps out of crystals that vanish off it. -/
theorem bijective_crystalPullback_of_isClosedImmersion {X Y : Over (Spec (CommRingCat.of k))}
    (g : X ⟶ Y) [IsClosedImmersion g.left] [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    [QuasiCompact Y.hom] {M : OneLabel.Crystals (schemePrestack Y)}
    (hM : OneLabel.ZeroOver (Kashiwara.avoiding (schemePrestack Y)
      (Set.range (ClassicalPrestack.ofFunctorMap
        ((Scheme.schemePoints (CommRingCat.of k)).map g)).obj)) M)
    (N : OneLabel.Crystals (schemePrestack Y)) :
    Function.Bijective ((OneLabel.crystalPullback (ClassicalPrestack.ofFunctorMap
      ((Scheme.schemePoints (CommRingCat.of k)).map g))).map : (M ⟶ N) → _) := by
  have hc := Kashiwara.cutOut_pointRange Y.hom
    g.left.isClosedEmbedding.isClosed_range.isOpen_compl
  refine hc.bijective_map_sheafPullback _ (fun z _ => ?_)
    (fun z z' _ => bijective_map_ofFunctorMap _ (fun A a b h => ?_) z z') (fun b hb hred => ?_)
    (OneLabel.mem_zeroCrystals_iff.2 fun y hy => hM y fun b f hb hbg => ?_) N
  · rintro _ ⟨y, rfl⟩
    exact fun h => h ⟨(z.2 : _ ⟶ X).left y, rfl⟩
  · have : Mono g := Over.mono_of_mono_left _
    exact (cancel_mono g).1 h
  · have : AlgebraicGeometry.IsReduced
        (unop ((algSpec (CommRingCat.of k)).rightOp.obj b.1)).left :=
      have : _root_.IsReduced b.1 := hred
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of b.1)))
    obtain ⟨t, ht⟩ := exists_lift_over_of_range_subset g b.2 (hb.trans_eq (compl_compl _))
    exact ⟨((Scheme.schemePoints (CommRingCat.of k)).obj X).elementsMk b.1 t,
      ⟨eqToHom (Sigma.ext rfl (heq_of_eq ht))⟩⟩
  · obtain ⟨z, rfl⟩ := hbg
    have : Nontrivial z.1 := hb
    let q : PrimeSpectrum z.1 := Nonempty.some inferInstance
    exact hy (ClosedSupport.pointRange_subset f ⟨q, rfl⟩) ⟨(z.2 : _ ⟶ X).left q, rfl⟩

namespace OneLabel

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {C : ℕ → Type w} [∀ n, Category.{x} (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  {P : ∀ n, ObjectProperty (C n)} {hP : ∀ n M, P n M → P (n + 1) ((F n).obj M)}

/-- The points of the trivial loop correspond to each other. -/
theorem mapPoints_basePoint (n : ℕ) :
    (CrystalPoint.mapPoints (windowInclusion ρ n)).obj (basePoint ρ n) = basePoint ρ (n + 1) := by
  have e : loopPointOver ((hasLevel_zero_one ((resolvedReduction k).obj (.of k k))).of_zero n) ≫
      ρ.ambientInclusion n k = loopPointOver ((hasLevel_zero_one _).of_zero (n + 1)) :=
    loopPointOver_ambientInclusion _
  exact congrArg (fun p => (⟨.of k k, ⟨_, p⟩, rfl⟩ : CrystalPoint (windowPoints ρ (n + 1)))) e

namespace LatticeCrystals

variable (L : LatticeCrystals ρ hP) {M : C 0} (hM : P 0 M)
  (hO : Nonempty ((L.crystal 0).obj ⟨M, hM⟩ ≅
    SSet.hoObj (Prestack.structureSheaf (windowPoints ρ 0).deRham)))

include hO in
/-- **Crystals without maps from the unit** have no homology in degree zero at the base point. -/
theorem homologyVanishes_basePoint (n : ℕ) {K : Crystals (windowPoints ρ n)}
    (h : Subsingleton ((L.crystal n).obj ⟨_, imageAt_mem hP hM n⟩ ⟶ K)) :
    ∀ a, ((valueTuple (windowPoints ρ n).deRham K.as.as (dgPoint (basePoint ρ n))).obj
      a).toDGModule.HomologyVanishes 0 := by
  induction n with
  | zero =>
    have : Subsingleton ((L.crystal 0).obj ⟨M, hM⟩ ⟶ K) := h
    have : Subsingleton (SSet.hoObj (Prestack.structureSheaf (windowPoints ρ 0).deRham) ⟶ K) :=
      (hO.some.homCongr (Iso.refl K)).symm.subsingleton
    exact homologyVanishes_of_hom_structureSheaf (ρ.isTerminalAmbientZero k)
      (Field.toIsField k)
  | succ n ih =>
    have := ρ.isProper_latticeAmbient (n + 1) k
    have := ρ.isClosedImmersion_ambientInclusion n k
    let U : (P n).FullSubcategory := ⟨_, imageAt_mem hP hM n⟩
    have hb := bijective_crystalPullback_of_isClosedImmersion (ρ.ambientInclusion n k)
      (L.zeroOver n U) K
    have : Subsingleton ((L.crystal (n + 1)).obj ((nextLevel hP n).obj U) ⟶ K) := h
    have h' : Subsingleton ((crystalPullback (windowInclusion ρ n)).obj
        ((L.crystal (n + 1)).obj ((nextLevel hP n).obj U)) ⟶
          (crystalPullback (windowInclusion ρ n)).obj K) := hb.2.subsingleton
    have h₀ := ih (K := (crystalPullback (windowInclusion ρ n)).obj K)
      (@Equiv.subsingleton _ _ (((L.iso n).app U).homCongr (Iso.refl _)) h')
    have e := CrystalPoint.valueTuple_pullback_deRhamMap (windowInclusion ρ n) K.as.as
      (basePoint ρ n)
    rw [mapPoints_basePoint] at e
    exact e ▸ h₀

section Systems

variable {R : Type y} [CommRing R] [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)]
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {A : (eventually R F P).FullSubcategory} {n : ℕ}

/-- A system that comes from the lowest level does so at all higher ones. -/
theorem nonempty_iso_imageAt (h : LevelFunctors.start A ≤ n)
    (e : StableSystem.obj A.obj n ≅ imageAt F M n) {N : ℕ} (hN : n ≤ N) :
    Nonempty (StableSystem.obj A.obj N ≅ imageAt F M N) := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨e⟩
  | succ N hN ih => exact ⟨(StableSystem.iso A.obj N (LevelFunctors.start_le (h.trans hN))).symm ≪≫
      (F N).mapIso ih.some⟩

include hO in
/-- **Systems without maps from the unit** give crystals without homology in degree zero at the
points whose loop is an arc. -/
theorem homologyVanishes_toCrystals_zero [∀ n, (F n).Faithful] [∀ n, (L.crystal n).Full]
    (h : LevelFunctors.start A ≤ n) (e : StableSystem.obj A.obj n ≅ imageAt F M n)
    {B : (eventually R F P).FullSubcategory} [Subsingleton (A ⟶ B)] {I : Type v}
    {T : ClassicalPrestack k} {ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I} {i j : I}
    {z : CrystalPoint T} (hz : ofLevel ℓ ρ 0 i j z.pt) :
    ∀ a, ((valueTuple T.deRham ((L.toCrystals ℓ i j R).obj B).as.as (dgPoint z)).obj
      a).toDGModule.HomologyVanishes 0 := by
  let N := max n (LevelFunctors.start B)
  have hA : LevelFunctors.start A ≤ N := h.trans (le_max_left _ _)
  have hB : LevelFunctors.start B ≤ N := le_max_right _ _
  obtain ⟨e'⟩ := nonempty_iso_imageAt (M := M) h e (le_max_left n (LevelFunctors.start B))
  have h₁ : Subsingleton (StableSystem.obj A.obj N ⟶ StableSystem.obj B.obj N) :=
    ⟨fun f g => StableSystemCat.extendHom_injective (R := R) (LevelFunctors.start_le hA)
      (LevelFunctors.start_le hB) (congrArg (fun φ : A ⟶ B => φ.hom)
        (Subsingleton.elim (ObjectProperty.homMk _) (ObjectProperty.homMk _)))⟩
  refine L.homologyVanishes_toCrystals_of_basePoint hB (L.homologyVanishes_basePoint hM hO N
    ⟨fun f g => ?_⟩) hz
  obtain ⟨f, rfl⟩ := (L.crystal N).map_surjective f
  obtain ⟨g, rfl⟩ := (L.crystal N).map_surjective g
  refine congrArg _ (ObjectProperty.hom_ext _ ((cancel_epi e'.hom).1 (Subsingleton.elim _ _)))

end Systems

end LatticeCrystals

end OneLabel

end SatakeTheory
