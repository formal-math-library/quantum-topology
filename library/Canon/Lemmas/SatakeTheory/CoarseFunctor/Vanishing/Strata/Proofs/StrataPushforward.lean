import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.StratumCounits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.StrataDetection

/-!
# Exactness of pushforward for degrees read on the strata

Let `B` be the classifying stack of a connected reductive group, `p` the projection of the spread
prestack `B_{X^J}` to the tuples of points and `V` a family of vector bundles on `B`.  We compare a
sheaf `M` on the spread prestack and the crystal `p_* (V ⊗ M)`, with degrees read on the strata.
The crystal is connective on the strata if `M` is, since invariants are a direct summand over tuples
of distinct points; it receives no maps from crystals that are connective on the strata if `M`
receives none from such sheaves.

## Main results

* `SatakeTheory.CoarseFunctor.strataConnective_of_couniversal`: connective sheaves.
* `SatakeTheory.CoarseFunctor.subsingleton_of_couniversal`: sheaves in positive degrees.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {J : Type u}

/-- **Tensor products** with connective sheaves keep the sheaves that are connective on the
strata. -/
theorem strataConnective.tensor {Y : Prestack k} {q : Y ⟶ tuplesDeRham X J}
    {Z : qcohHo.obj (op Y)} (hZ : strataConnective q Z) {c : SheafClasses Y}
    (hc : c ∈ connectiveClasses Y) :
    strataConnective q ((tensorClass c).obj Z) := fun _ _ hf _ g t ht => by
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso g c
  exact (connectiveHo _).prop_of_iso (κ.app Z).symm
    (connectiveHo_tensorClass (pullbackClass_mem_connectiveClasses g hc) (hZ hf g t ht))

variable [Fintype J] {B : Prestack k} {v : J → SheafClasses B}
  {E : qcohHo.obj (op (tuplesDeRham X J))} {M : qcohHo.obj (op (spreadPrestack X B J))}
  {a : (spreadFunctor X v).obj E ⟶ M}
  (ha : ∀ N, Function.Bijective fun φ : N ⟶ E => (spreadFunctor X v).map φ ≫ a)

include ha

/-- **Pushforward and positive degrees.** -/
theorem subsingleton_of_couniversal (hv : ∀ i, v i ∈ connectiveClasses B)
    (hM : ∀ Z, strataConnective (spreadProj X B J) Z → Subsingleton (Z ⟶ M))
    {N : qcohHo.obj (op (tuplesDeRham X J))} (hN : strataConnective (𝟙 _) N) :
    Subsingleton (N ⟶ E) :=
  have : Subsingleton ((spreadFunctor X v).obj N ⟶ M) :=
    hM _ ((hN.pullback (spreadProj X B J) (Category.comp_id _)).tensor (Submonoid.prod_mem _
      fun i _ => pullbackClass_mem_connectiveClasses (entryValue X B i) (hv i)))
  (ha N).injective.subsingleton

variable [IsAlgClosed k] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] [Nonempty J]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k H ⟶ B.obj}

/-- **Pushforward and connective sheaves.** -/
theorem strataConnective_of_couniversal (hη : IsClassifyingStack k H η)
    (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X B))
    (hv : ∀ i, v i ∈ codualClasses B) (hM : strataConnective (spreadProj X B J) M) :
    strataConnective (𝟙 _) E := by
  obtain ⟨-, w, -⟩ := LanglandsTheory.exists_trivialLocalSystem X η
  obtain ⟨c, hc, ⟨A⟩⟩ : ∃ c ∈ connectiveClasses (spreadPrestack X B J),
      Nonempty (tensorClass (spreadClass X v) ⊣ tensorClass c) := by
    obtain ⟨o, o', ⟨_⟩, h, e⟩ : spreadClass X v ∈ codualClasses _ :=
      Submonoid.prod_mem _ fun i _ => pullbackClass_mem_codualClasses (entryValue X B i) (hv i)
    exact e ▸ ⟨_, h, nonempty_adjunction_tensorClass o o'⟩
  let b := A.homEquiv ((sheafPullback (spreadProj X B J)).obj E) M a
  have hb (Z) : Function.Bijective fun φ : Z ⟶ E =>
      (sheafPullback (spreadProj X B J)).map φ ≫ b := by
    convert (A.homEquiv _ _).bijective.comp (ha Z) using 2 with φ
    exact (A.homEquiv_naturality_left _ a).symm
  intro K f hf T g t ht
  have : Finite K := .of_surjective f hf
  have := isSplitMono_counit_stratum hη hH hL hf b hb
  let j := distinctSpreadInclusion X B K ≫ spreadDiagonal X B f
  have h₁ : connectiveHo _ ((sheafPullback j).obj ((sheafPullback (spreadProj X B J)).obj E)) :=
    (connectiveHo _).prop_of_retract (Retract.mk ((sheafPullback j).map b)
      (retraction ((sheafPullback j).map b)) (IsSplitMono.id _))
        (strataConnective_spreadProj_iff.1 (hM.tensor hc) f hf)
  obtain ⟨s, hs⟩ := exists_section_distinctSpreadProj (J := K)
    (s := prod.lift (toPoint _ ≫ w) (𝟙 _) ≫ restrictToTuple X B K) ((Category.assoc _ _ _).trans
      ((congrArg _ (restrictToTuple_comp_spreadProj X B K)).trans (prod.lift_snd _ _)))
  have e : j ≫ spreadProj X B J = distinctSpreadProj X B K ≫ distinctInclusion X K ≫
      tuplesDiagonal X f := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (isPullback_distinct_surjective X hf).w.symm)
  have e' : sheafPullback g = (sheafPullback (spreadProj X B J) ⋙ sheafPullback j) ⋙
      sheafPullback (t ≫ s) := by
    rw [← sheafPullback_comp, ← sheafPullback_comp, e, Category.assoc, reassoc_of% hs, ht,
      Category.comp_id]
  have h₂ := connectiveHo_pullback (t ≫ s) h₁
  exact (congrArg (fun F : _ ⥤ _ => connectiveHo T (F.obj E)) e').mpr h₂

end SatakeTheory.CoarseFunctor

end
