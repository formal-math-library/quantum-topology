import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Bridge.Proofs.InfinityCat.PathObjectLocalization.CoreEquivalence
import Canon.Lemmas.Checks.PointedMorita.ShapeZero
import Canon.Lemmas.HigherCat.AlgDeltaUnique
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Objects
import Canon.Lemmas.InfinityCat.Proofs.MapsOverSquares
import Canon.Lemmas.InfinityCat.Proofs.MapsOverTrivialFibrations
import Canon.Lemmas.Supplements.MoritaObjects.Basic
import Canon.Lemmas.PointedMorita.PointedMaps

/-!
# The objects of a Morita category are algebras

The composite algebras of the shape `([0], …, [0])` in the first power of a symmetric monoidal
infinity-category are, by evaluation at the identity of `⟨1⟩`, the algebras with `n` compatible
multiplications.

## Main results

* `Supplements.exists_isEquivalence_compositeAlg_zero`: the equivalence.
* `Supplements.exists_isWeakEquivalence_core_algebraSections`: the space of objects.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat Limits ComparisonTheorems.TCPresentation Checks.PointedMorita

noncomputable section

namespace Supplements

variable {n : ℕ}

/-- The constant map from an object is a map from it. -/
theorem toOver_comp_overProj (I : Fin n → SimplexCategory) :
    NDelta.toOver.{u} I ≫ NDelta.overProj I = 𝟙 _ :=
  rfl

/-- The constant maps to `([0], …, [0])` are all maps to it. -/
theorem overProj_comp_toOver_zero (n : ℕ) :
    NDelta.overProj.{u} (fun _ : Fin n => ⦋0⦌) ≫ NDelta.toOver _ = 𝟙 _ := by
  have := NDelta.isIso_overProj_zero.{u} n
  rw [← cancel_mono (NDelta.overProj.{u} (fun _ : Fin n => ⦋0⦌)), Category.assoc, Category.id_comp]
  exact Category.comp_id _

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- Evaluation at the identity of `⟨1⟩`. -/
theorem evalOne_eq (q : V ⟶ NFin.{u}) (n : ℕ) : evalOne q n = (deltaPower q n (1 : ℕ)).ι ≫
    fst _ _ ≫ SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _))) :=
  (InfinityCat.comp_evalAt ((deltaPower q n (1 : ℕ)).ι ≫ fst _ _) _).symm

variable (hq : IsSymmetricMonoidal q)
  (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)

include hq hg

/-- With good relative tensor products the composite algebras of the shape `([0], …, [0])` in the
first power are the maps over the base that send inert edges to coCartesian edges. -/
theorem isComposite_zero_iff
    {A : NDelta.over.{u} (fun _ : Fin n => ⦋0⦌) ⟶ (deltaPower q n (1 : ℕ) : SSet.{u})}
    (hA : A ≫ deltaPower.proj q n (1 : ℕ) = NDelta.overProj _) :
    DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ)) (fun _ => ⦋0⦌) A ↔
      ∀ e, NDelta.IsInertEdge e →
        IsCoCartesianEdge q ((NDelta.toOver _ ≫ A ≫ evalOne q n).app _ e) := by
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} n)
  obtain ⟨e, he, het, hr⟩ := exists_evaluation_deltaPower_one hq.isCoCartesianFibration sq
  have hp := isDeltaMonoidal_of_isPullback_cut sq hq
  refine Iff.trans ⟨fun h => h.2.2.1, isComposite_of_le_one (he ▸ isDeltaMonoidal_comp_of_rlp hr hp)
    (fun k D r hk => hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_comp hr hp
      (fun _ _ hk' => hg _ _ (.of_isUnderlyingMonoidal ⟨_, sq⟩ hk')) (he ▸ hk)) fun _ =>
        Nat.zero_le _⟩ ?_
  have hA' : NDelta.overProj.{u} (fun _ : Fin n => ⦋0⦌) ≫ NDelta.toOver _ ≫ A ≫ e = A ≫ e := by
    rw [← Category.assoc, overProj_comp_toOver_zero, Category.id_comp]
  have h (x : (NDelta.{u} n) _⦋1⦌) : IsCoCartesianEdge q
      ((NDelta.toOver (fun _ => ⦋0⦌) ≫ A ≫ evalOne q n).app _ x) ↔
        IsCoCartesianEdge (pullback.snd q (NDelta.cut n))
          ((NDelta.toOver (fun _ => ⦋0⦌) ≫ A ≫ e).app _ x) := by
    rw [← Straightening.isCoCartesianEdge_app_iff_of_isPullback hq.isCoCartesianFibration sq,
      evalOne, ← het]
    rfl
  rw [← he, isDeltaAlg_comp_iff_of_rlp hr, ← hA', isDeltaAlg_overProj_zero_comp_iff]
  refine ⟨fun hx x hi => (h x).2 (hx.2 x (isCoCartesianEdge_id x) hi),
    fun hx => ⟨?_, fun x _ hi => (h x).1 (hx x hi)⟩⟩
  rw [Category.assoc, Category.assoc, he, hA]
  rfl

/-- With good relative tensor products the composite algebras of the shape `([0], …, [0])` in the
first power are the maps over the base that send inert edges to coCartesian edges. -/
theorem compositeAlg_zero_eq :
    compositeAlg (deltaPower.proj q n (1 : ℕ)) (fun _ => ⦋0⦌) =
      mapsOver (NDelta.overProj fun _ => ⦋0⦌) (deltaPower.proj q n (1 : ℕ))
        {A | ∀ e, NDelta.IsInertEdge e →
          IsCoCartesianEdge q ((NDelta.toOver _ ≫ A ≫ evalOne q n).app _ e)} := by
  have key {Δ : SimplexCategoryᵒᵖ} {x : ((ihom (NDelta.over.{u} fun _ : Fin n => ⦋0⦌)).obj
      (deltaPower q n (1 : ℕ) : SSet.{u})).obj Δ} (hx : x ∈ (fibre ((ihom _).map
        (deltaPower.proj q n (1 : ℕ))) (homVertexEquiv _ _ (NDelta.overProj _))).obj Δ)
      (v : ⦋0⦌ ⟶ Δ.unop) := isComposite_zero_iff hq hg (by
        have := (fibre ((ihom _).map (deltaPower.proj q n (1 : ℕ)))
          (homVertexEquiv _ _ (NDelta.overProj _))).map v.op hx
        rw [← homVertexEquiv_symm_ihom_map, (vertex_mem_fibre_iff _ _ _).1 this,
          Equiv.symm_apply_apply])
  exact le_antisymm (fun Δ x hx => ⟨hx.1.1, fun v => (key hx.1.1 v).1 (hx.2 v)⟩) fun Δ x hx =>
    ⟨⟨hx.1, fun v => ((key hx.1 v).2 (hx.2 v)).2.2.1⟩, fun v => (key hx.1 v).2 (hx.2 v)⟩

/-- **The composite algebras of the shape `([0], …, [0])`** in the first power are, by evaluation
at the identity, the algebras with `n` compatible multiplications. -/
theorem exists_isEquivalence_compositeAlg_zero :
    ∃ ω : (compositeAlg (deltaPower.proj q n (1 : ℕ)) (fun _ => ⦋0⦌) : SSet.{u}) ⟶
        (algebraSections ⟨V, q, hq⟩ n : SSet.{u}),
      ω ≫ (algebraSections ⟨V, q, hq⟩ n).ι =
        (compositeAlg _ _).ι ≫ ihomMap (NDelta.toOver _) (evalOne q n) ∧ IsEquivalence ω := by
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} n)
  obtain ⟨e, he, het, hr⟩ := exists_evaluation_deltaPower_one hq.isCoCartesianFibration sq
  have het' : evalOne q n = e ≫ pullback.fst _ _ := het.symm
  have := Operators.quasicategory_total ⟨V, q, hq⟩
  have : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (e ≫ pullback.snd q (NDelta.cut.{u} n)) :=
    (isDeltaMonoidal_comp_of_rlp hr (isDeltaMonoidal_of_isPullback_cut sq hq)).1.1
  let F := NDelta.toOver.{u} fun _ : Fin n => ⦋0⦌
  let S : Set (NDelta.over.{u} (fun _ : Fin n => ⦋0⦌) ⟶ V) :=
    {A | ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge q ((F ≫ A).app _ e)}
  have hF : F ≫ NDelta.overProj _ ≫ NDelta.cut n = NDelta.cut n := by
    rw [← Category.assoc, toOver_comp_overProj, Category.id_comp]
  let ρ : (mapsOver (NDelta.overProj _ ≫ NDelta.cut n) q S : SSet.{u}) ⟶
      (algebraSections ⟨V, q, hq⟩ n : SSet.{u}) :=
    mapsOverMap (A' := {A | ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge q (A.app _ e)}) F (𝟙 V) hF
      (Category.id_comp q) fun A hA => by rwa [Category.comp_id]
  have hρ : IsEquivalence ρ := isEquivalence_mapsOverMap_of_inverse (toOver_comp_overProj _)
    (overProj_comp_toOver_zero n) fun A hA => by
      change ∀ e, _ → IsCoCartesianEdge q ((F ≫ NDelta.overProj _ ≫ A).app _ e)
      rwa [← Category.assoc, toOver_comp_overProj, Category.id_comp]
  obtain ⟨ω, hω, hω'⟩ := exists_trivialFibrations_mapsOver sq hr
    (NDelta.overProj.{u} fun _ : Fin n => ⦋0⦌) S
  have := quasicategory_mapsOver (NDelta.overProj.{u} (fun _ : Fin n => ⦋0⦌) ≫ NDelta.cut n) q S
  have := quasicategory_mapsOver (NDelta.overProj.{u} (fun _ : Fin n => ⦋0⦌))
    (e ≫ pullback.snd q (NDelta.cut.{u} n)) {a | a ≫ e ≫ pullback.fst _ _ ∈ S}
  rw [compositeAlg_zero_eq hq hg, ← he, het']
  refine ⟨ω ≫ ρ, ?_, .comp (isEquivalence_of_trivialFibration _ fun n =>
    hω' _ (MorphismProperty.monomorphisms.infer_property _)) hρ⟩
  have hρι : ρ ≫ (algebraSections ⟨V, q, hq⟩ n).ι = (mapsOver _ q S).ι ≫ ihomMap F (𝟙 V) := rfl
  rw [Category.assoc, hρι, reassoc_of% hω, ihomMap, CategoryTheory.Functor.map_id, Category.comp_id,
    (MonoidalClosed.pre F).naturality]
  rfl

/-- **The space of objects of the composite algebras** in the first power is that of the algebras
with `n` compatible multiplications. -/
theorem exists_isWeakEquivalence_core_algebraSections
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {ι : Y ⟶ gammaAmbient V n}
    (hι : IsAlgGammaEmbedding q ι) {K : Fin (n + 1) → SimplexCategory} (hK : K = fun _ => ⦋0⦌) :
    ∃ w : (Y.obj (1 : ℕ)).obj (op K) ⟶
        (InfinityCat.core (algebraSections ⟨V, q, hq⟩ n : SSet.{u}) : SSet.{u}),
      HigherCat.IsWeakEquivalence w ∧ ∀ {B : SSet.{u}} (P : V ⟶ B),
        (ι.app (1 : ℕ)).app (op K) ≫ algValue P n K =
          w ≫ (InfinityCat.core _).ι ≫ (algebraSections _ n).ι ≫ (ihom _).map P := by
  subst hK
  obtain ⟨ω, hω, hω'⟩ := exists_isEquivalence_compositeAlg_zero (n := n) hq hg
  let R := compositeAlg (deltaPower.proj q n (1 : ℕ)) (fun _ => ⦋0⦌)
  let E := ihom (Δ[0] : SSet.{u})
  let i := (ihom (NDelta.over.{u} fun _ : Fin n => ⦋0⦌)).map (deltaPower q n (1 : ℕ)).ι
  have : Mono i := (ihom _).map_mono _
  have : Mono (R.ι ≫ i) := mono_comp _ _
  have := E.map_mono (R.ι ≫ i)
  let c := (InfinityCat.core (E.obj (R : SSet.{u}))).ι ≫ E.map (R.ι ≫ i)
  have hc : Mono c := mono_comp _ _
  have hr : Subcomplex.range ((ι.app (1 : ℕ)).app (op fun _ => ⦋0⦌)) = Subcomplex.range c :=
    (hι (1 : ℕ) fun _ => ⦋0⦌).2.trans
      (Subcomplex.range_comp ((InfinityCat.core _).ι ≫ E.map R.ι) (E.map i)).symm
  have := (hι (1 : ℕ) fun _ => ⦋0⦌).1
  obtain ⟨θ, hθ⟩ := @exists_iso_comp_eq_of_range_eq _ _ _ ((ι.app (1 : ℕ)).app _) c this hc hr
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  have hv : IsIso (SSet.evalAt (R : SSet.{u}) v) :=
    isIso_evalAt_of_isTerminal stdSimplex.isTerminalObj₀ _ _
  have : Quasicategory (R : SSet.{u}) := hω'.1
  refine ⟨θ.hom ≫ coreMap (SSet.evalAt (R : SSet.{u}) v ≫ ω),
    (HigherCat.isWeakEquivalence_of_isIso θ.hom).comp ((HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_coreMap_of_isEquivalence ((isEquivalence_of_isIso _).comp hω'))),
    fun P => ?_⟩
  have e₁ : i ≫ (MonoidalClosed.pre (NDelta.toOver fun _ => ⦋0⦌)).app _ ≫
      (ihom _).map (fst _ _ ≫ SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _))) ≫ P) =
        ihomMap (NDelta.toOver _) (evalOne q n) ≫ (ihom _).map P := by
    rw [evalOne_eq]
    rfl
  have e₂ : E.map (R.ι ≫ i) ≫ algValue P n (fun _ => ⦋0⦌) =
      (SSet.evalAt (R : SSet.{u}) v ≫ ω) ≫ (algebraSections _ n).ι ≫ (ihom _).map P :=
    (congrArg (fun t => SSet.evalAt (R : SSet.{u}) v ≫ R.ι ≫ t) e₁).trans
      (congrArg (fun t => SSet.evalAt (R : SSet.{u}) v ≫ t ≫ (ihom _).map P) hω).symm
  rw [← hθ]
  exact congrArg (fun t => θ.hom ≫ (InfinityCat.core _).ι ≫ t) e₂

end Supplements

end
