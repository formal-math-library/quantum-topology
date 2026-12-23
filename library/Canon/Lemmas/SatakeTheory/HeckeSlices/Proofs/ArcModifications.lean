import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ConstantDiscs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.RegluedDiscs
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.AdaptedReductions
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LoopFrames

/-!
# Modifications that differ by an arc

Two deformations of a modification, with the same deformation of the target, may differ by an arc of
the group.  A covector has the same value at their sources if its residue form vanishes on the
conjugate arcs.

## Main results

* `SatakeTheory.HeckeSlices.deformationValue_eq_add_pointForm`: the change of the value for a small
  loop.
* `SatakeTheory.HeckeSlices.deformationValue_eq_of_arc`: the case of an arc.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {R K : CommAlgCat.{u} k} {x : specOver R ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)}
  {σ : DiscFrame hV hs hx P}

variable (hV hs hx) in
/-- The cover over an algebra under the parameters is that of the point. -/
def paramCoverHom (f : (R : Type u) →ₐ[k] K) : DiscCover.Hom (𝟙 _)
    (pointCover (R := K) (le_preimage_paramTuple hx f) hV hs) (paramCover hV hs hx f) where
  off := oneRelabel _
  disc := 𝟙 _
  punctured := 𝟙 _
  off_comp := (graphsComplementRelabel_ι (oneLabel _) _).trans (Category.comp_id _).symm
  disc_comp := (Category.id_comp _).trans (Category.comp_id _).symm
  punctured_comp_toOff := Category.id_comp _
  punctured_comp_toDisc := (Category.id_comp _).trans (Category.comp_id _).symm

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] in
/-- The conjugate of an arc that is `1` modulo `ε`. -/
theorem exists_conj_toLoopGroup_eq {a : ArcGroup k H (dual K)}
    (ha : pointsMap k H (PowerSeries.mapAlgHom (dualπ K).hom) a = 1) (g : LoopGroup k H K) :
    ∃ v : tangentSpace k H (PowerSeries K),
      smallPoint (CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom (dualι K).hom))
          (laurentConst_eps_mul_eps K) (tangentAdjoint g⁻¹
            (tangentBaseChange (LaurentSeries.ofPowerSeriesAlgHom k K) v)) =
        (pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι K).hom) g)⁻¹ *
          ArcGroup.toLoopGroup k H (dual K) a *
            pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι K).hom) g := by
  obtain ⟨v, rfl⟩ := exists_smallPoint_eq _ (C_eps_mul_C_eps K) (mapAlgHom_dualι_comp K)
    (mapAlgHom_eps K) (bijective_dualLift_powerSeries (mapAlgHom_dualι_comp K)) ha
  have h := pointsMap_smallPoint_eq (CommAlgCat.ofHom (PowerSeries.mapAlgHom (dualι K).hom))
    (C_eps_mul_C_eps K) (he' := laurentConst_eps_mul_eps K)
    (i := CommAlgCat.ofHom (LaurentSeries.ofPowerSeriesAlgHom k K))
    (j := CommAlgCat.ofHom (LaurentSeries.ofPowerSeriesAlgHom k (dual K)))
    (CommAlgCat.hom_ext (ofPowerSeriesAlgHom_mapAlgHom k (dualι K))) rfl v
  refine ⟨v, (smallPoint_tangentAdjoint _ _ _ _).trans ?_⟩
  rw [map_inv, inv_inv]
  exact congrArg (fun z ↦ _ * z * _) h.symm

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] in
/-- A constant loop in the closed fibre. -/
theorem puncturedDiscOverMap_loopSection_dualι (g : LoopGroup k H K) :
    puncturedDiscOverMap (dualπ K) ≫ loopSection k H (dual K)
      (pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι K).hom) g) = loopSection k H K g := by
  have h₁ : (LaurentSeries.mapCoeffAlgHom (dualπ K).hom).comp
      (LaurentSeries.mapCoeffAlgHom (dualι K).hom) = AlgHom.id k (LaurentSeries K) :=
    AlgHom.ext fun a ↦ HahnSeries.ext (funext fun n ↦ rfl)
  have h₃ : pointsMap k H (AlgHom.id k (LaurentSeries K)) g = g :=
    Points.toAlgHom_injective (AlgHom.ext fun _ ↦ rfl)
  refine (puncturedDiscOverMap_loopSection k H (dualπ K) _).trans (congrArg (loopSection k H K) ?_)
  exact (pointsMap_pointsMap _ _ _).trans ((congrArg (pointsMap k H · g) h₁).trans h₃)

/-- The sources of two modifications that differ by a small loop. -/
theorem deformationValue_eq_add_pointForm {M : Modification K (oneTuple x) P} {g : LoopGroup k H K}
    {τ : discOver k K ⟶ M.source.tot} (hτ : IsLoopFrame σ M g τ)
    {M₁ M₂ : Modification (dual K) (oneTuple x) P} (h : M₁.map = M₂.map)
    {τ₁ : discOver k (dual K) ⟶ M₁.source.tot} (h₁ : IsLoopFrame σ M₁
      (pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι K).hom) g) τ₁)
    {τ₂ : discOver k (dual K) ⟶ M₂.source.tot} {v : tangentSpace k H (LaurentSeries K)}
    (h₂ : IsLoopFrame σ M₂ (pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι K).hom) g *
      smallPoint (CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom (dualι K).hom))
          (laurentConst_eps_mul_eps K) v) τ₂)
    (hp₁ : (dualπ K).hom.comp M₁.map = M.map)
    (n₁ : MapOver (X ◁ testHom (dualπ K)) M.source M₁.source)
    (hn₁ : M.off.hom ≫ n₁.hom = (offMap (oneTuple x) P hp₁).hom ≫ M₁.off.hom)
    (hp₂ : (dualπ K).hom.comp M₂.map = M.map)
    (n₂ : MapOver (X ◁ testHom (dualπ K)) M.source M₂.source)
    (hn₂ : M.off.hom ≫ n₂.hom = (offMap (oneTuple x) P hp₂).hom ≫ M₂.off.hom)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) (bunPoint K M.source)) :
    deformationValue ξ n₂ = deformationValue ξ n₁ +
      pointForm hV hs (le_preimage_paramTuple hx M.map) hτ.comp_proj ξ v := by
  obtain ⟨f, N₁, o₁⟩ := M₁
  obtain ⟨_, N₂, o₂⟩ := M₂
  subst h
  obtain ⟨m, hm, hm'⟩ := exists_thick_hom hV hs (le_preimage_paramTuple hx M.map)
    (le_preimage_paramTuple hx f) (H := H) (paramTuple_comp (x := oneTuple x) hp₁ ⟨⟩).symm
  let C := pointCover (R := K) (le_preimage_paramTuple hx M.map) hV hs
  let m₁ := m.comp (paramCoverHom hV hs hx f) (Category.id_comp _)
  let l := paramCoverHom hV hs hx M.map
  have hv := DiscCover.closed_loop (C := C) (laurentConst K) (𝟙 _)
    (pointCover_puncι_snd hV hs (le_preimage_paramTuple hx M.map)) v
  have h₃ := CommSq.mk (offFrame_offMap σ (M := ⟨f, N₁, o₁⟩) hp₁)
  refine DiscCover.deformationValue_eq_add_loopValue_of_off m₁ hτ.comp_proj ξ (l := l.off)
    (l.off_comp.trans (Category.comp_id _)) (c₀ := loopSection k H K g) ?_ (offFrame_proj σ M) ?_
    (offFrame_proj σ ⟨f, N₁, o₁⟩)
    (c₁ := loopSection k H (dual K)
      (pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι K).hom) g))
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans hm)
    h₃ ?_
    (c := loopSection k H (dual K) (smallPoint
      (CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom (dualι K).hom))
          (laurentConst_eps_mul_eps K) v)) hv ?_ (loopSection_mul k H (dual K) _ _)
    (gluedSource (hx := hx) ⟨f, N₁, o₁⟩ h₁.comp_proj ?_)
    (gluedSource (hx := hx) ⟨f, N₂, o₂⟩ h₂.comp_proj ?_) n₁ n₂ hn₁ hn₂
  · refine graphsComplement.hom_ext ?_
    refine (Category.assoc _ _ _).trans ((congrArg (l.off ≫ ·)
      (complementMap_ι (oneTuple x) hp₁)).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) l.off_comp).trans ?_)
    refine Eq.trans ?_ (congrArg (C.closed.off ≫ ·) m₁.off_comp).symm
    rw [Category.comp_id, Category.comp_id]
    exact C.closed.off_comp.symm
  · exact (act_lift_mapOver M.off _ _).trans hτ.comp_eq.symm
  · exact puncturedDiscOverMap_loopSection_dualι g
  · exact (Category.assoc _ _ _).trans
      ((congrArg (m.punctured ≫ ·) (Category.id_comp _)).trans (hm' v))
  · exact (act_lift_mapOver o₁ _ _).trans h₁.comp_eq.symm
  · exact (act_lift_mapOver o₂ _ _).trans h₂.comp_eq.symm

/-- **Modifications that differ by an arc** have the same value of a covector whose residue form
vanishes on the conjugate arcs. -/
theorem deformationValue_eq_of_arc {M : Modification K (oneTuple x) P} {g : LoopGroup k H K}
    {τ : discOver k K ⟶ M.source.tot} (hτ : IsLoopFrame σ M g τ) {a : ArcGroup k H (dual K)}
    (ha : pointsMap k H (PowerSeries.mapAlgHom (dualπ K).hom) a = 1)
    {M₁ M₂ : Modification (dual K) (oneTuple x) P} (h : M₁.map = M₂.map)
    (h₁ : modificationClass σ M₁ = loopTorsorClass k H (dual K)
      (pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι K).hom) g))
    (h₂ : modificationClass σ M₂ = loopTorsorClass k H (dual K) (ArcGroup.toLoopGroup k H _ a *
      pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι K).hom) g))
    (hp₁ : (dualπ K).hom.comp M₁.map = M.map)
    (n₁ : MapOver (X ◁ testHom (dualπ K)) M.source M₁.source)
    (hn₁ : M.off.hom ≫ n₁.hom = (offMap (oneTuple x) P hp₁).hom ≫ M₁.off.hom)
    (hp₂ : (dualπ K).hom.comp M₂.map = M.map)
    (n₂ : MapOver (X ◁ testHom (dualπ K)) M.source M₂.source)
    (hn₂ : M.off.hom ≫ n₂.hom = (offMap (oneTuple x) P hp₂).hom ≫ M₂.off.hom)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) (bunPoint K M.source))
    (hξ : ∀ v : tangentSpace k H (PowerSeries K), pointForm hV hs
      (le_preimage_paramTuple hx M.map) hτ.comp_proj ξ (tangentAdjoint g⁻¹
        (tangentBaseChange (LaurentSeries.ofPowerSeriesAlgHom k K) v)) = 0) :
    deformationValue ξ n₂ = deformationValue ξ n₁ := by
  obtain ⟨τ₁, hτ₁⟩ := (exists_isLoopFrame_iff σ M₁).2 h₁
  obtain ⟨v, hv⟩ := exists_conj_toLoopGroup_eq ha g
  obtain ⟨τ₂, hτ₂⟩ := (exists_isLoopFrame_iff σ M₂).2 h₂
  rw [← mul_inv_cancel_left (pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι K).hom) g)
    (ArcGroup.toLoopGroup k H _ a * _), ← mul_assoc _⁻¹, ← hv] at hτ₂
  exact (deformationValue_eq_add_pointForm hτ h hτ₁ hτ₂ hp₁ n₁ hn₁ hp₂ n₂ hn₂ ξ).trans
    ((congrArg (_ + ·) (hξ v)).trans (add_zero _))

end SatakeTheory.HeckeSlices
