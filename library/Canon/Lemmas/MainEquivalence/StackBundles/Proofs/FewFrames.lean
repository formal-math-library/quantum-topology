import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PrincipalCover
import Canon.Lemmas.MainEquivalence.StackBundles.DualFrames
import Canon.Lemmas.MainEquivalence.StackBundles.FrameCoordinates
import Canon.Lemmas.MainEquivalence.StackBundles.Proofs.CompactElements
import Canon.Lemmas.MainEquivalence.StackBundles.SmoothElements

/-!
# Compact crystals on the frames of a vector bundle

Let a vector bundle `K` lie inside a vector bundle `V`.  Where some of the coordinates of a frame of
`V` are coordinates of `K`, the bundle `K` has a frame.  So if the frames of `K`, with an element of
a functor `G`, are covered by retracts of one smooth chart `p`, then the frames of `V` with an
element of `G` are covered by retracts of smooth charts over `p`, and a crystal is compact on them
if it is compact at the points smooth over `p`.

## Main results

* `LanglandsStatement.StackBundle.factorsFiniteSums_frames`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)
open SatakeTheory.MainEquivalence

noncomputable section

namespace LanglandsStatement.StackBundle

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {a r : ℕ}
  (K : StackBundle X a) (V : StackBundle X r) {G : X.obj ⥤ Type u} (hG : HasSmoothElements G)
  {E : ∀ x : X.obj, K.module x →ₗ[X.p.obj x] V.module x}
  (hE : ∀ {x y : X.obj} (f : x ⟶ y) (v : K.module x), E y (K.map f v) = V.map f (E x v))
  (hE' : ∀ x : X.obj, IsField (X.p.obj x) → Function.Injective (E x))

include hG hE hE'

/-- **Compact crystals on the frames of a vector bundle** that contains one whose frames are covered
by retracts of one smooth chart. -/
theorem factorsFiniteSums_frames {ι : Type*} [Finite ι]
    {f : ι → ∀ x : X.obj, K.frames.obj x → G.obj x → X.p.obj x}
    (hf : ∀ i {x y : X.obj} (g : x ⟶ y) v e,
      f i y (K.frames.map g v) (G.map g e) = (X.p.map g).hom (f i x v e))
    (hcov : ∀ x : X.obj, IsField (X.p.obj x) → ∀ v e, ∃ i, f i x v e ≠ 0)
    {p : X.obj} {w : K.frames.obj p} (s : ∀ i x v e, IsUnit (f i x v e) → (p ⟶ x))
    (hs : ∀ i {x y : X.obj} (g : x ⟶ y) v e hx hy,
      s i x v e hx ≫ g = s i y (K.frames.map g v) (G.map g e) hy)
    (hw : ∀ i x v e h, K.frames.map (s i x v e h) w = v)
    {M : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hM : ∀ {z : X.obj} (m : p ⟶ z), (X.p.map m).hom.toRingHom.Smooth →
      factorsFiniteSums.{u} _ ((chartRestriction z).obj M)) :
    factorsFiniteSums.{u} _
      ((pullbackCrystals (elementsProj X (FunctorToTypes.prod V.frames G))).obj M) := by
  let F := FunctorToTypes.prod V.frames G
  let Y := elementsPrestack X F
  let K' : StackBundle Y a := K.onElements F
  let ξ (j : Fin a → Fin r) (y : Y.obj) : K'.module y →ₗ[Y.p.obj y] Fin a → Y.p.obj y :=
    coordinatesIn (V := V) (x := y.1) (E y.1) y.2.1 j
  have hξ (j : Fin a → Fin r) {x y : Y.obj} (g : x ⟶ y) (v : K'.module x) :
      ξ j y (K'.map g v) = (Y.p.map g).hom ∘ ξ j x v :=
    coordinatesIn_map K V hE g.1 x.2.1 (congrArg Prod.fst g.2) j v
  have hO (j : Fin a → Fin r) {x y : Y.obj} (g : x ⟶ y) (hx : Function.Surjective (ξ j x)) :
      Function.Surjective (ξ j y) := K'.surjective_of_hom (hξ j) g hx
  choose S hS using fun j => K'.exists_cutOut_surjective (hξ j)
  refine factorsFiniteSums_of_openCover (O := fun j y => Function.Surjective (ξ j y)) hO hS
    (fun y hy => exists_surjective_coordinatesIn K V hy (hE' y.1 hy) y.2.1) fun j => ?_
  obtain ⟨v, hv, hv'⟩ := K'.exists_dualFrame (hξ j)
  obtain ⟨b, m, e, hm, hu⟩ := V.hasSmoothElements_frames.prod hG p
  let d : X.p.obj b := Matrix.det fun i => coordinatesIn (E b) e.1 j (K.map m (w.1 i))
  obtain ⟨c, n, κ, hn⟩ := X.exists_lift_iso b
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj b) (Localization.Away d)))
  have := epi_of_isLocalization d κ hn
  have hmn {y : X.obj} (t : c ⟶ y) (ht : (X.p.map t).hom.toRingHom.Smooth) :
      (X.p.map (m ≫ n ≫ t)).hom.toRingHom.Smooth := by
    rw [Functor.map_comp, Functor.map_comp, hn]
    exact hm.comp (((RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away d)).comp
      (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso κ).bijective)).comp ht)
  let z : Y.obj := ⟨c, F.map n e⟩
  have hd {y : X.obj} (t : b ⟶ y) : (X.p.map t).hom d =
      Matrix.det fun i => coordinatesIn (E y) (F.map t e).1 j (K.map (m ≫ t) (w.1 i)) := by
    refine ((X.p.map t).hom.map_det _).trans (congrArg Matrix.det (funext fun i => ?_))
    rw [K.map_comp]
    exact (coordinatesIn_map K V hE t e.1 rfl j _).symm
  have hz : Function.Surjective (ξ j z) := by
    refine (span_det_eq_top_iff (ξ j z)).1 (Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span ⟨fun i => K.map (m ≫ n) (w.1 i), (hd n).symm⟩) ?_)
    exact (exists_comp_eq_iff d κ hn n).1 ⟨𝟙 c, Category.comp_id n⟩
  let Z := ClassicalPrestack.restrictPoints Y _ (hO j)
  let f' (i : ι) (y : Z.obj) : Z.p.obj y := f i y.obj.1 (v y.obj y.property) y.obj.2.2
  have key (i : ι) (y : Z.obj) (hy : IsUnit (f' i y)) :
      ∃! t : c ⟶ y.obj.1, m ≫ n ≫ t = s i _ _ _ hy ∧ F.map (n ≫ t) e = y.obj.2 := by
    obtain ⟨t₀, ⟨h₁, h₂⟩, h₃⟩ := hu (s i _ _ _ hy) y.obj.2
    obtain ⟨t, rfl⟩ := (exists_comp_eq_iff d κ hn t₀).2 (by
      have h : (fun i => coordinatesIn (E y.obj.1) (F.map t₀ e).1 j (K.map (m ≫ t₀) (w.1 i))) =
          (1 : Matrix (Fin a) (Fin a) (X.p.obj y.obj.1)) := by
        rw [h₁, h₂]
        refine funext fun l => Eq.trans ?_ (funext fun _ => Matrix.one_eq_pi_single.symm)
        exact (congrArg (ξ j y.obj) (congrFun (congrArg Subtype.val (hw i _ _ _ hy)) l)).trans
          (hv y.obj y.property l)
      rw [hd, h, Matrix.det_one]
      exact isUnit_one)
    exact ⟨t, ⟨h₁, h₂⟩, fun t' ht' => (cancel_epi n).1 (h₃ _ ht')⟩
  choose t ht ht' using key
  have hv'' {x y : Z.obj} (g : x ⟶ y) : K.frames.map g.hom.1 (v x.obj x.property) =
      v y.obj y.property ∧ G.map g.hom.1 x.obj.2.2 = y.obj.2.2 :=
    ⟨hv' g.hom _ _, congrArg Prod.snd g.hom.2⟩
  refine factorsFiniteSums_of_principalCover (X := Z) (f := f') (p := ⟨z, hz⟩) (fun i x y g => ?_)
    (fun y hy => hcov y.obj.1 hy _ _)
    (fun i y hy => ObjectProperty.homMk (CategoryOfElements.homMk _ _ (t i y hy) ?_))
    (fun i x y hx hy g => ?_) fun {y} g hg => ?_
  · refine (hf i g.hom.1 _ _).symm.trans ?_
    rw [(hv'' g).1, (hv'' g).2]
  · exact (ConcreteCategory.congr_hom (F.map_comp n (t i y hy)) e).symm.trans (ht i y hy).2
  · have h : s i _ _ _ hx ≫ g.hom.1 = s i _ _ _ hy := (hs i g.hom.1 _ _ hx (by
      rw [(hv'' g).1, (hv'' g).2]
      exact hy)).trans (by congr 1; exacts [(hv'' g).1, (hv'' g).2])
    refine ObjectProperty.hom_ext _ (CategoryOfElements.ext _ _ _
      (ht' i y hy (t i x hx ≫ g.hom.1) ⟨?_, ?_⟩))
    · rw [← h, ← (ht i x hx).1]
      simp only [Category.assoc]
    · rw [← Category.assoc, F.map_comp]
      exact (congrArg (F.map g.hom.1) (ht i x hx).2).trans g.hom.2
  · exact factorsFiniteSums_chartRestriction_elements (hO j) y (hM _ (hmn g.hom.1 hg))

end LanglandsStatement.StackBundle

end
