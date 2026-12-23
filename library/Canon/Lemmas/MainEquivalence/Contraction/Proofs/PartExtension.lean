import Canon.Lemmas.MainEquivalence.Contraction.Proofs.StratumExtension
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AddedRoots
import Canon.Lemmas.MainEquivalence.UniversalPoints.CoveredStratum
import Canon.Lemmas.MainEquivalence.UniversalPoints.KernelAutomorphisms
import Canon.Lemmas.MainEquivalence.UniversalPoints.LinesOverParts
import Canon.Lemmas.MainEquivalence.UniversalPoints.ZeroSections

/-!
# Half-twisted crystals extend from Levi bundles

Let `B`, `P` and `M` be the prestacks of bundles for a reductive group, for a parabolic subgroup and
for its Levi subgroup, and `Q` that for the opposite parabolic subgroup. Over a part of `M` where
the points of `P` are slices of a part of `B`, the points of a stratum of `B` are those of `M` with
contractible automorphisms that come from `Q`. So half-twisted crystals on this part of `M` have
direct images on `B`.

## Main results

* `SatakeTheory.MainEquivalence.exists_pullHalfTwisted_iso_of_parts`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (avoiding)
open SatakeTheory (CoversLocus)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

/-- A cover of a stratum in a part of a prestack. -/
theorem coversLocus_of_restrictPointsLift {k : Type u} [CommRing k] {B E : ClassicalPrestack k}
    {U W : ObjectProperty B.obj} (hW : ∀ {a b : B.obj}, (a ⟶ b) → W a → W b)
    {Φ : E.toBasedCategory ⥤ᵇ B.toBasedCategory} (h : ∀ e, W (Φ.obj e))
    (hΦ : CoversLocus (restrictPointsLift (hP := hW) Φ h)
      (avoiding (restrictPoints B W hW) {b | U b.obj})) :
    CoversLocus Φ (avoiding B {a | U a} ∩ {a | W a}) where
  mem b hb := ⟨fun c m hc => hΦ.mem b hb ⟨c, hW m (h b)⟩ (W.homMk m) hc, h b⟩
  exists_smooth a ha hred 𝔭 := by
    obtain ⟨b, m, hm⟩ := hΦ.exists_smooth ⟨a, ha.2⟩ (fun c m => ha.1 c.obj m.hom) hred 𝔭
    exact ⟨b, m.hom, hm⟩

/-- The points with the automorphisms that a morphism kills, without these automorphisms. -/
def toKernelAutomorphismsIso {k : Type u} [CommRing k] {V E M B : ClassicalPrestack k}
    {z : V.toBasedCategory ⥤ᵇ E.toBasedCategory} {q : E.toBasedCategory ⥤ᵇ M.toBasedCategory}
    {p : E.toBasedCategory ⥤ᵇ B.toBasedCategory} {J : V.toBasedCategory ⥤ᵇ B.toBasedCategory}
    (α : z.comp p ≅ J) : (toWithAutomorphisms (kernelAutomorphisms z q)).comp
      ((fromKernelAutomorphisms z q).comp p) ≅ J :=
  let i := (BasedNatTrans.forgetful _ _).mapIso α
  BasedNatIso.mkNatIso (NatIso.ofComponents i.app fun {_ b} f =>
    (congrArg (fun m => p.map m ≫ i.hom.app b) (Category.comp_id (z.map f))).trans
      (i.hom.naturality f)) fun a => α.hom.isHomLift' a

variable {k : Type u} [Field k] [CharZero k] {B P M Q M' : ClassicalPrestack k}
  {p : P.toBasedCategory ⥤ᵇ B.toBasedCategory} {q : P.toBasedCategory ⥤ᵇ M.toBasedCategory}
  {U W : ObjectProperty B.obj} {T T₀ : ObjectProperty M.obj} {L : StackLine B}

/-- **Half-twisted crystals extend from the Levi bundles of a stratum.** -/
theorem exists_pullHalfTwisted_iso_of_parts (hT : ∀ {a b : M.obj}, (a ⟶ b) → T a → T b)
    (hT₀ : ∀ {a b : M.obj}, (a ⟶ b) → T₀ a → T₀ b) (hTT : ∀ x, T₀ x → T x)
    (hcov : ∀ a : M.obj, T a → IsReduced (M.p.obj a) → ∀ 𝔭 : PrimeSpectrum (M.p.obj a),
      ∃ (b : M.obj) (m : a ⟶ b), T₀ b ∧ (M.p.map m).hom.toRingHom.Smooth ∧
        𝔭 ∈ Set.range (PrimeSpectrum.comap (M.p.map m).hom.toRingHom))
    (hW : B.IsOpenPart W) (h : ∀ y, T₀ (q.obj y) → W (p.obj y)) (hU : B.IsOpenPart U)
    (hX : ∀ a : B.obj, IsReduced (B.p.obj a) →
      ∃ x : B.obj, Algebra.FiniteType k (B.p.obj x) ∧ Nonempty (x ⟶ a))
    -- slices
    (hM : ∀ x : M.obj, T₀ x → ∃ S : SliceChart p q U, T₀ S.base ∧ Nonempty (S.base ⟶ x))
    {z : M.toBasedCategory ⥤ᵇ P.toBasedCategory} (β : z.comp q ≅ BasedFunctor.id M.toBasedCategory)
    (hz : ∀ x : M.obj, T₀ x → U (p.obj (z.obj x)) → Subsingleton (M.p.obj x))
    (hB : ∀ a : B.obj, W a → IsReduced (B.p.obj a) → ∀ 𝔭 : PrimeSpectrum (B.p.obj a),
      ∃ (y : B.obj) (m : a ⟶ y), (B.p.map m).hom.toRingHom.Smooth ∧
        𝔭 ∈ Set.range (PrimeSpectrum.comap (B.p.map m).hom.toRingHom) ∧
        ((∃ x, W x ∧ U x ∧ Nonempty (x ⟶ y)) ∨
          ∃ x : P.obj, T₀ (q.obj x) ∧ Nonempty (p.obj x ⟶ y)))
    -- automorphisms
    {p' : Q.toBasedCategory ⥤ᵇ B.toBasedCategory} {q' : Q.toBasedCategory ⥤ᵇ M'.toBasedCategory}
    {z' : M.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    (hq' : ∀ a b : M.obj, Function.Bijective fun f : a ⟶ b => q'.map (z'.map f))
    (α : z'.comp p' ≅ z.comp p) {N' : StackLine M'} (e' : (N'.pullback q').Iso (L.pullback p'))
    (hp' : ∀ a b : M.obj, T₀ a → T₀ b → IsReduced (M.p.obj b) →
      Function.Bijective (p'.map : (z'.obj a ⟶ z'.obj b) → _))
    (c₀ : ∀ b : (restrictPoints M T₀ hT₀).obj, M.p.obj b.obj →
      (kernelAutomorphisms ((restrictPointsι M T₀ hT₀).comp z') q').obj b →*
        (kernelAutomorphisms ((restrictPointsι M T₀ hT₀).comp z') q').obj b)
    (hc₀ : ∀ {a b : (restrictPoints M T₀ hT₀).obj} (f : a ⟶ b) (t : M.p.obj a.obj)
      (n : (kernelAutomorphisms ((restrictPointsι M T₀ hT₀).comp z') q').obj a),
      (kernelAutomorphisms ((restrictPointsι M T₀ hT₀).comp z') q').map f (c₀ a t n) =
        c₀ b ((M.p.map f.hom).hom t)
          ((kernelAutomorphisms ((restrictPointsι M T₀ hT₀).comp z') q').map f n))
    (h₀ : ∀ b n, c₀ b 0 n = 1) (h₁ : ∀ b n, c₀ b 1 n = n)
    {J : (restrictPoints M T hT).toBasedCategory ⥤ᵇ B.toBasedCategory}
    (α' : (restrictPointsι M T hT).comp (z'.comp p') ≅ J)
    (K : StableHomotopy (isStableCategory_halfTwisted (L.pullback J))) :
    ∃ A, ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj A) ∧
      Nonempty ((pullHalfTwisted J (.refl _)).obj A ≅ K) ∧
        ∀ A', ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj A') →
          Function.Bijective ((pullHalfTwisted J (.refl (L.pullback J))).map : (A' ⟶ A) → _) := by
  let ζ := (restrictPointsι M T₀ hT₀).comp z'
  let i := restrictPointsMono hT hT₀ hTT
  have hW' (x : M.obj) (hx : T₀ x) : W (p'.obj (z'.obj x)) :=
    hW.of_hom (α.inv.toNatTrans.app x) (h _ (hT₀ (β.inv.toNatTrans.app x) hx))
  let Φ : (withAutomorphisms (kernelAutomorphisms ζ q')).toBasedCategory ⥤ᵇ B.toBasedCategory :=
    (fromKernelAutomorphisms ζ q').comp p'
  have hff (a b : (withAutomorphisms (kernelAutomorphisms ζ q')).obj)
      (hb : IsReduced ((withAutomorphisms (kernelAutomorphisms ζ q')).p.obj b)) :
      Function.Bijective (Φ.map : (a ⟶ b) → _) := by
    have h₁ (a b : (restrictPoints M T₀ hT₀).obj) :
        Function.Bijective fun f : a ⟶ b => q'.map (ζ.map f) :=
      (hq' a.obj b.obj).comp ⟨fun _ _ => T₀.hom_ext, fun f => ⟨T₀.homMk f, rfl⟩⟩
    exact (hp' _ _ a.point.property b.point.property hb).comp
      (bijective_map_fromKernelAutomorphisms h₁ a b)
  have := isEquivalence_pullbackCrystals_squareRoot c₀ hc₀ h₀ h₁ (K := L.pullback Φ)
    fun b n s => map_kernelAutomorphism_eq e' b n s
  let α₁ : ζ.comp p' ≅ (restrictPointsι M T₀ hT₀).comp (z.comp p) :=
    Bicategory.whiskerLeftIso (B := BasedCategory (CommAlgCat k)) (restrictPointsι M T₀ hT₀) α
  let α₂ : ζ.comp p' ≅ i.comp J :=
    Bicategory.whiskerLeftIso (B := BasedCategory (CommAlgCat k)) i α'
  refine exists_pullHalfTwisted_iso_of_stratum (hU.cutOut hX) (hW.cutOut hX) (z := i)
    ⟨fun _ _ => trivial, fun x _ hx 𝔭 => ?_⟩ (fun _ _ _ =>
      ⟨fun _ _ h => T₀.hom_ext (congrArg (·.hom) h), fun f => ⟨T₀.homMk f.hom, rfl⟩⟩)
    (toKernelAutomorphismsIso (z := ζ) (q := q') α₂)
    (coversLocus_of_restrictPointsLift hW.of_hom (fun a => hW' _ a.point.property) ?_) hff K
  · obtain ⟨y, m, hy, hm⟩ := hcov x.obj x.property hx 𝔭
    exact ⟨⟨y, hy⟩, T.homMk m, hm⟩
  refine coversLocus_of_toWithAutomorphisms (fun m => hU.of_hom m.hom)
    (coversLocus_of_sliceChart (fun m => hU.of_hom m.hom) (fun x => ?_) (overPartSectionIso hT₀ β)
      fun x => hz x.obj x.property) (p := overPartToWhole hT₀ hW.of_hom h) (fun a ha 𝔭 => ?_)
    (N := kernelAutomorphisms ζ q') (restrictPointsIso hW.of_hom (toKernelAutomorphismsIso α₁))
  · obtain ⟨S, hS, ⟨f⟩⟩ := hM x.obj x.property
    exact ⟨S.restrict hT₀ hW.of_hom h hS, ⟨T₀.homMk f⟩⟩
  · obtain ⟨y, m, hm, h𝔭, h'⟩ := hB a.obj a.property ha 𝔭
    exact ⟨⟨y, hW.of_hom m a.property⟩, W.homMk m, hm, h𝔭, h'.imp
      (fun ⟨x, hx, hx', ⟨f⟩⟩ => ⟨⟨x, hx⟩, hx', ⟨W.homMk f⟩⟩)
        fun ⟨x, hx, ⟨f⟩⟩ => ⟨⟨x, hx⟩, ⟨W.homMk f⟩⟩⟩

end SatakeTheory.MainEquivalence

end
