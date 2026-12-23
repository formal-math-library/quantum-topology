import Canon.DerivedGeometry.IntegralTransforms
import Canon.Lemmas.InfinityCat.PathFibreProduct.LoopsOfPoint
import Canon.Lemmas.MainEquivalence.AffineMaps.ComponentDescent
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.PulledFunctions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.AffineBaseChange

/-!
# Families whose functions are pulled back from a family of finite type

Let `Y ⟶ V` and `Z ⟶ W` be affine families, the second one of finite type, and let `S` be an
affine prestack with maps to `V` and `W`.  If all functions on the base change of `Y` to `S` are
pulled back from the base change of `Z` to `S`, along a map over `S`, then the base change of `Y`
to `S` is of finite type over `S`: its algebra is a quotient on `π₀` of an algebra of finite type.

## Main results

* `MainEquivalence.isStronglyInitial_ofStrict`: strict fibre products along left fibrations.
* `MainEquivalence.finiteType_of_pullFunction`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack InfinityCat Simplicial Limits SSet
  SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

section Strict

open InfinityCat.pathFibreProduct

variable {B : SSet.{u}} [Quasicategory B] {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V)

/-- An initial point of the strict fibre product along a left fibration gives one of the fibre
product by paths. -/
theorem isStronglyInitial_ofStrict (hX : leftFibrations X.hom) (hU : leftFibrations U.hom)
    (hV : leftFibrations V.hom) (hf : leftFibrations f.left)
    {v : (Limits.pullback f.left g.left : SSet.{u}) _⦋0⦌} (hv : IsStronglyInitial v) :
    IsStronglyInitial ((ofStrict f g).left.app _ v) := by
  obtain ⟨r, -, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, ⟨Ψ, hΨ₀, hΨ₁, hΨ⟩⟩ := exists_strictification f g hf
  have hS : leftFibrations (strict f g).hom := by
    have h : leftFibrations (Limits.pullback.snd f.left g.left ≫ U.hom) :=
      MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (MorphismProperty.of_isPullback
        (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback f.left g.left) hf) hU
    rwa [← Over.w g, ← pullback.condition_assoc, Over.w f] at h
  have hP := pathFibreProduct.leftFibrations_hom f g hX hU hV
  have := hS.innerFibration
  have := hP.innerFibration
  have := quasicategory_of_innerFibration (pathFibreProduct f g).hom
  have h : IsEquivalence (ofStrict f g).left :=
    ⟨quasicategory_of_innerFibration (strict f g).hom, this, r.left,
      hS.areNaturallyEquivalent_of_homotopy Φ hΦ hΦ₀ hΦ₁,
      (hP.areNaturallyEquivalent_of_homotopy Ψ hΨ hΨ₀ hΨ₁).symm⟩
  exact h.isStronglyInitial_app hv

omit [Quasicategory B] in
/-- The comparison from the strict fibre product keeps the second point. -/
theorem ofStrict_snd : (ofStrict f g).left ≫ (pathFibreProduct.snd f g).left =
    Limits.pullback.snd f.left g.left :=
  (lift_projections _ _ _).2.1

end Strict

variable {k : Type u} [Field k] [CharZero k] {Y Z V W S : Prestack k} {a : Y ⟶ V} {s : S ⟶ V}
  {f : Z ⟶ W} {t : S ⟶ W}

/-- **Families whose functions are pulled back from a family of finite type** are of finite
type. -/
theorem finiteType_of_pullFunction (hl : leftFibrations (Hom.points a))
    (hf : leftFibrations (Hom.points f))
    (ha : IsAffineMorphismWith W.proj {e | (animatedAlgebras.piZeroMap e).FiniteType}
      (Hom.points f)) {g : fibreProduct a s ⟶ fibreProduct f t}
    (hg : g ≫ fibreProduct.snd f t = fibreProduct.snd a s)
    (h : ∀ b : End (unitObject (fibreProduct a s)), ∃ a', pullFunction g a' = b)
    {i : S.points _⦋0⦌} (hi : IsStronglyInitial i)
    {v : (Limits.pullback (Hom.points a) (Hom.points s) : SSet.{u + 1}) _⦋0⦌}
    (hv : IsStronglyInitial v)
    (e : Edge i ((Limits.pullback.snd (Hom.points a) (Hom.points s)).app _ v)) :
    (animatedAlgebras.piZeroMap (S.proj.app _ e.edge)).FiniteType := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Z
  have := pointSlice.quasicategory_base W
  have := pointSlice.quasicategory_base S
  have hcomp := piZeroMap_δ_one (k := k) (P := fun f => f.FiniteType)
    RingHom.finiteType_respectsIso RingHom.finiteType_stableUnderComposition
  have hinv {a b : (animatedAlgebras k) _⦋0⦌} (e : Edge a b) (he : IsInvertibleEdge e) :=
    piZeroMap_of_isInvertibleEdge (k := k) (P := fun f => f.FiniteType)
      RingHom.finiteType_respectsIso (fun R _ => RingHom.FiniteType.id R) e he
  have hc := isStronglyInitial_ofStrict a.hom s.hom Y.property S.property V.property hl hv
  have := quasicategory_of_leftFibrations
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) (Hom.points f) (Hom.points t) hf)
  have hpt : IsAffineMorphismWith S.proj {e | (animatedAlgebras.piZeroMap e).FiniteType}
      (Limits.pullback.snd (Hom.points f) (Hom.points t)) :=
    isAffineMorphismWith_of_isPullback (F := 𝟙 _) hcomp hinv W.property S.property hf ha
      (Hom.points_proj t) (IsPullback.of_hasPullback _ _) fun a =>
        ⟨_, _, Hom.points (pointSlice.toBase S a), altSlice.forget _,
          altSlice.postcomp (Hom.points t) (const_comp _ _), pointSlice.identityPoint S a,
          pointSlice.leftFibrations_points S a, altSlice.leftFibrations_forget _,
          altSlice.postcomp_forget _ _, isEquivalence_slice_map t a,
          HomInitial.isStronglyInitial_identity a, pointSlice.toBase_identityPoint S a⟩
  obtain ⟨d, β, hd, hβ⟩ := hpt.exists_edge_pullback hcomp hinv S.property
    (MorphismProperty.rlp_of_isIso leftHornInclusions (𝟙 S.points)) hi
  have hd' := isStronglyInitial_ofStrict f.hom t.hom Z.property S.property W.property hf
    ((isStronglyInitial_app_iff_of_isIso (Limits.pullback.snd (𝟙 S.points) _) d).2 hd)
  obtain ⟨ε⟩ := hd'.nonempty_edge ((Hom.points g).app _
    ((pathFibreProduct.ofStrict a.hom s.hom).left.app _ v))
  have h₁ : (Hom.points (fibreProduct.snd f t)).app _
      ((pathFibreProduct.ofStrict f.hom t.hom).left.app _
        ((Limits.pullback.snd (𝟙 S.points) _).app _ d)) =
        (Limits.pullback.fst (𝟙 S.points) _).app _ d :=
    congrArg (fun m => m.app _ d) ((congrArg (Limits.pullback.snd (𝟙 S.points) _ ≫ ·)
      (ofStrict_snd f.hom t.hom)).trans (pullback.condition.symm.trans (Category.comp_id _)))
  have h₂ : (Hom.points (fibreProduct.snd f t)).app _ ((Hom.points g).app _
      ((pathFibreProduct.ofStrict a.hom s.hom).left.app _ v)) =
        (Limits.pullback.snd (Hom.points a) (Hom.points s)).app _ v :=
    (congrArg (fun m => (Hom.points m).app _ _) hg).trans
      (congrArg (fun m => m.app _ v) (ofStrict_snd a.hom s.hom))
  obtain ⟨σ⟩ := hi.nonempty_compStruct β ((ε.map (Hom.points (fibreProduct.snd f t))).ofEq h₁ h₂) e
  have h := hcomp (σ.map S.proj).simplex
    ((congrArg (fun z => (animatedAlgebras.piZeroMap z).FiniteType) (σ.map S.proj).d₂).mpr hβ)
    ((congrArg (fun z => (animatedAlgebras.piZeroMap z).FiniteType) ((σ.map S.proj).d₀.trans
      (congrArg (fun m => m.app _ ε.edge) (Hom.points_proj (fibreProduct.snd f t))))).mpr
      (RingHom.FiniteType.of_surjective _ (surjective_piZeroMap_of_pullFunction h hc ε)))
  rwa [(σ.map S.proj).d₁] at h

end MainEquivalence
