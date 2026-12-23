import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Translation
import Canon.Lemmas.MainEquivalence.Kernels.LoopActions
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.IdleLoops

/-!
# Pairs of translates of points of the affine Grassmannian

A loop over the ground ring translates the points of the affine Grassmannian.  The pairs of the
translate of a point and this point are a section of the second projection from pairs to points,
and over a field they are a cut-out locus.

## Main definitions and results

* `SatakeTheory.OneLabel.groundTranslate`: translations of framed chains.
* `SatakeTheory.OneLabel.translatePair`: the pairs of translates.
* `SatakeTheory.OneLabel.nonempty_translatePair_hom_iff`: the pairs under them.
* `SatakeTheory.OneLabel.cutOut_translatePair`: they are cut out.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry HopfAlgebra LanglandsStatement
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.Kashiwara (CutOut avoiding)
open SatakeTheory.MainEquivalence (timesMap deRhamMap_timesMap_comp)

namespace SatakeTheory.OneLabel

private theorem mul_inv_mul_mem {G G' : Type*} [Group G] [Group G'] (φ : G →* G') (S : Subgroup G')
    {a v : G} {a' v' : G'} (hv : φ v = v') (h : a'⁻¹ * φ a ∈ S) : (v' * a')⁻¹ * φ (v * a) ∈ S := by
  have e : (v' * a')⁻¹ * φ (v * a) = a'⁻¹ * φ a := by
    rw [map_mul, hv]
    group
  exact e ▸ h

private theorem inv_mul_mul_mem {G G' : Type*} [Group G] [Group G'] (φ : G →* G') (S : Subgroup G')
    {p v : G} {a b v' : G'} (hv : φ v = v') (ha : a⁻¹ * φ (v * p) ∈ S) (hb : b⁻¹ * φ p ∈ S) :
    a⁻¹ * (v' * b) ∈ S := by
  have e : a⁻¹ * (v' * b) = a⁻¹ * φ (v * p) * (b⁻¹ * φ p)⁻¹ := by
    rw [map_mul, hv]
    group
  exact e ▸ mul_mem ha (inv_mem hb)

section

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- Loops over the ground ring on two discs. -/
theorem loops_constantLoop {R S : CommAlgCat.{u} k} (f : R ⟶ S) (g : LoopGroup k H k) :
    (DiscChange.ofUnit f 1).loops H (constantLoop k H R g) = constantLoop k H S g :=
  (DiscChange.loops_ofUnit_one f _).trans (map_constantLoop k H f g)

/-- **Translations of framed chains** by loops over the ground ring, one for each bundle. -/
def groundTranslate {n : ℕ} (v : Fin n → LoopGroup k H k) :
    (framedChains k H n).toBasedCategory ⥤ᵇ (framedChains k H n).toBasedCategory where
  toFunctor :=
    { obj := fun P : FramedChain k H n => (⟨P.base, fun i =>
        constantLoop k H P.base (v i) * P.loop i⟩ : FramedChain k H n)
      map := fun {P Q : FramedChain k H n} (f : FramedChain.Hom P Q) => (⟨f.base, fun i =>
        mul_inv_mul_mem _ _ (loops_constantLoop f.base (v i)) (f.isArc i)⟩ :
        FramedChain.Hom ⟨P.base, fun i => constantLoop k H P.base (v i) * P.loop i⟩
          ⟨Q.base, fun i => constantLoop k H Q.base (v i) * Q.loop i⟩) }
  w := rfl

variable (g : LoopGroup k H k)

/-- **The pairs** of the translate of a point and this point. -/
def translatePair :
    (framedChains k H 1).toBasedCategory ⥤ᵇ (framedChains k H 2).toBasedCategory where
  toFunctor :=
    { obj := fun P : FramedChain k H 1 => (⟨P.base,
        Fin.cons (constantLoop k H P.base g * P.loop 0) P.loop⟩ : FramedChain k H 2)
      map := fun {P Q : FramedChain k H 1} (f : FramedChain.Hom P Q) => (⟨f.base, fun i =>
        Fin.cases (mul_inv_mul_mem _ _ (loops_constantLoop f.base g) (f.isArc 0)) f.isArc i⟩ :
        FramedChain.Hom ⟨P.base, Fin.cons (constantLoop k H P.base g * P.loop 0) P.loop⟩
          ⟨Q.base, Fin.cons (constantLoop k H Q.base g * Q.loop 0) Q.loop⟩) }
  w := rfl

/-- The first point of a pair of translates. -/
theorem deRhamMap_translatePair_first (Z : ClassicalPrestack k) :
    deRhamMap (timesMap (translatePair g) Z) ≫
      deRhamMap (timesMap (framedRestrict k H ![(0 : Fin 2)]) Z) =
        deRhamMap (timesMap (groundTranslate fun _ => g) Z) := by
  refine (deRhamMap_timesMap_comp _ _ Z).trans (congrArg (fun F => deRhamMap (timesMap F Z)) ?_)
  refine framed_ext fun P : FramedChain k H 1 => ?_
  refine congrArg (FramedChain.mk P.base) (funext fun i => ?_)
  obtain rfl := Subsingleton.elim i 0
  rfl

/-- The second point of a pair of translates. -/
theorem deRhamMap_translatePair_second (Z : ClassicalPrestack k) :
    deRhamMap (timesMap (translatePair (H := H) g) Z) ≫
      deRhamMap (timesMap (framedRestrict k H ![(1 : Fin 2)]) Z) = 𝟙 _ := by
  refine (deRhamMap_timesMap_comp _ _ Z).trans (congrArg deRhamMap
    (a₂ := BasedFunctor.id ((framedChains k H 1).prod Z).toBasedCategory) ?_)
  refine prod_ext (framed_ext fun P => ?_) rfl
  refine congrArg (FramedChain.mk (FramedChain.base P.fst)) (funext fun i => ?_)
  obtain rfl := Subsingleton.elim i 0
  rfl

theorem bijective_translatePair_map (P Q : (framedChains k H 1).obj) :
    Function.Bijective ((translatePair g).map : (P ⟶ Q) → _) :=
  ⟨fun _ _ h => FramedChain.Hom.ext (congrArg (framedChains k H 2).p.map h), fun f => ⟨
    (⟨(framedChains k H 2).p.map f, fun i => FramedChain.Hom.isArc f i.succ⟩ : FramedChain.Hom P Q),
    rfl⟩⟩

/-- **The pairs under the pairs of translates.** -/
theorem nonempty_translatePair_hom_iff {Q : FramedChain k H 2} :
    (∃ P, Nonempty ((translatePair g).obj P ⟶ (Q : (framedChains k H 2).obj))) ↔
      (Q.loop 0)⁻¹ * (constantLoop k H Q.base g * Q.loop 1) ∈
        (ArcGroup.toLoopGroup k H Q.base).range := by
  constructor
  · rintro ⟨P, ⟨f⟩⟩
    exact inv_mul_mul_mem _ _ (loops_constantLoop (FramedChain.Hom.base f) g)
      (FramedChain.Hom.isArc f 0) (FramedChain.Hom.isArc f 1)
  · intro h
    let P : FramedChain k H 1 := ⟨Q.base, fun _ => Q.loop 1⟩
    have e (l : LoopGroup k H Q.base) : (DiscChange.ofUnit (𝟙 Q.base) 1).loops H l = l := by
      rw [DiscChange.ofUnit_id_one, DiscChange.loops_id]
    refine ⟨P, ⟨(⟨𝟙 Q.base, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ :
      FramedChain.Hom ((translatePair g).obj P) Q)⟩⟩
    · exact (congrArg (_ * · ∈ _) (e _)).mpr h
    · refine (congrArg (_ * · ∈ _) (e _)).mpr ?_
      exact (inv_mul_cancel (Q.loop 1)).symm ▸ one_mem _

end

/-- **The pairs of translates are cut out.** -/
theorem cutOut_translatePair {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) (g : LoopGroup k H k) :
    CutOut (framedChains k H 2) {Q | ∃ P, Nonempty ((translatePair g).obj P ⟶ Q)}
      (avoiding _ {Q | ∃ P, Nonempty ((translatePair g).obj P ⟶ Q)}) := by
  have h : {Q | ofLevel ((groundTranslate ![1, g]).comp (lastPair k H)) ρ 0 0 1 Q} =
      {Q | ∃ P, Nonempty ((translatePair g).obj P ⟶ Q)} := Set.ext fun (Q : FramedChain k H 2) => by
    refine hasLevel_zero_iff.trans (Iff.trans ?_ (nonempty_translatePair_hom_iff g).symm)
    have e : constantLoop k H Q.base 1 * Q.loop 0 = Q.loop 0 :=
      (congrArg (· * Q.loop 0) (map_one _)).trans (one_mul _)
    exact iff_of_eq (congrArg (fun a => a⁻¹ * (constantLoop k H Q.base g * Q.loop 1) ∈ _) e)
  exact h ▸ cutOut_ofLevel _ ρ 0 0 1

end SatakeTheory.OneLabel

end
