/-
Change of coefficients of SLn skein algebras as ring homomorphisms.
-/
import Canon.Lemmas.Skein.SLnSkein.VertexSign

/-!
# Change of coefficients as a ring homomorphism

A homomorphism of the rings of coefficients carrying the parameter to the parameter induces a
semilinear ring homomorphism of the stated `SLₙ` skein algebras and of the algebras of closed
webs, a web going to its class.  Ring homomorphisms out of the stated algebra are determined by
their values on scalars and on webs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- A ring homomorphism out of a free algebra from one of coefficients and values of generators. -/
theorem exists_freeAlgebra_semilinearLift {R R' X B : Type*} [CommRing R] [CommRing R'] [Ring B]
    [Algebra R' B] (f : R →+* R') (φ : X → B) :
    ∃ g : FreeAlgebra R X →+* B,
      (∀ r, g (algebraMap R _ r) = algebraMap R' B (f r)) ∧ ∀ x, g (FreeAlgebra.ι R x) = φ x := by
  let _ : Algebra R B := Algebra.compHom B f
  exact ⟨(FreeAlgebra.lift R φ).toRingHom, fun r => (FreeAlgebra.lift R φ).commutes r,
    fun x => FreeAlgebra.lift_ι_apply φ x⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {n : ℕ} {o : Manifold.Orientation I S} {R R' : Type*} [CommRing R] [CommRing R']

namespace StatedSLnSkein

/-- Change of coefficients of the stated skein algebra. -/
theorem exists_baseChange (f : R →+* R') {v : Rˣ} {v' : R'ˣ}
    (hv : Units.map (f : R →* R') v = v') :
    ∃ β : StatedSLnSkein n o R v →+* StatedSLnSkein n o R' v',
      (∀ r, β (algebraMap R _ r) = algebraMap R' _ (f r)) ∧
      ∀ W, β (mk o R v W) = mk o R' v' W := by
  subst hv
  obtain ⟨g, hgr, hg⟩ := exists_freeAlgebra_semilinearLift f (mk o R' (Units.map (f : R →* R') v))
  have key : ∀ x y, statedSLnSkeinRel n o R' (Units.map (f : R →* R') v) x y →
      RingQuot.mkAlgHom R' (statedSLnSkeinRel n o R' (Units.map (f : R →* R') v)) x =
        RingQuot.mkAlgHom R' _ y :=
    fun x y h => RingQuot.mkAlgHom_rel R' h
  let β : StatedSLnSkein n o R v →+* StatedSLnSkein n o R' (Units.map (f : R →* R') v) :=
    RingQuot.lift ⟨g, fun {x y} h => by
      rcases h with ⟨W, W', hi, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨W₁, W₂, W, hW, rfl, rfl⟩
      · rw [hg, hg]
        exact key _ _ (.inl ⟨W, W', hi, rfl, rfl⟩)
      · have hc' : Finsupp.mapRange.addMonoidHom f.toAddMonoidHom c ∈
            FramedWeb.interiorRelators n o (Units.map (f : R →* R') v ^ 2) ∪
              FramedWeb.wallRelators n o (Units.map (f : R →* R') v) := by
          rw [← map_pow, FramedWeb.interiorRelators_map, FramedWeb.wallRelators_map,
            ← Set.image_union]
          exact ⟨c, hc, rfl⟩
        rw [map_zero]
        refine Eq.trans ?_ ((key _ _ (.inr (.inl ⟨_, hc', rfl, rfl⟩))).trans (map_zero _))
        rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
          Finsupp.mapRange.addMonoidHom_apply,
          Finsupp.sum_mapRange_index (h := fun W r => r • FreeAlgebra.ι R' W) (hf := map_zero _)
            fun W => zero_smul R' _]
        simp only [Finsupp.sum, map_sum, map_smul]
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [Algebra.smul_def, map_mul, hgr, hg, ← Algebra.smul_def]
        rfl
      · rw [hg, map_one]
        exact (key _ _ (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)
      · rw [map_mul, hg, hg, hg]
        exact (map_mul _ _ _).symm.trans (key _ _ (.inr (.inr (.inr ⟨W₁, W₂, W, hW, rfl, rfl⟩))))⟩
  have hlift : ∀ x, β (RingQuot.mkRingHom (statedSLnSkeinRel n o R v) x) = g x :=
    fun x => RingQuot.lift_mkRingHom_apply _ _ _
  have hmk : ∀ x, RingQuot.mkAlgHom R (statedSLnSkeinRel n o R v) x =
      RingQuot.mkRingHom (statedSLnSkeinRel n o R v) x := fun x => by
    rw [← RingQuot.mkAlgHom_coe R]
    rfl
  refine ⟨β, fun r => ?_, fun W => ?_⟩
  · refine (congrArg β ((RingQuot.mkAlgHom R (statedSLnSkeinRel n o R v)).commutes r).symm).trans ?_
    rw [hmk, hlift, hgr]
  · rw [mk, hmk, hlift, hg]

/-- Ring homomorphisms out of the stated skein algebra that agree on scalars and webs agree. -/
theorem ringHom_ext {v : Rˣ} {A : Type*} [Semiring A] {φ ψ : StatedSLnSkein n o R v →+* A}
    (hr : ∀ r, φ (algebraMap R _ r) = ψ (algebraMap R _ r))
    (hW : ∀ W, φ (mk o R v W) = ψ (mk o R v W)) : φ = ψ := by
  refine RingHom.ext fun x => ?_
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective R (statedSLnSkeinRel n o R v) x
  induction z with
  | grade0 r =>
    exact (congrArg φ ((RingQuot.mkAlgHom R _).commutes r)).trans
      ((hr r).trans (congrArg ψ ((RingQuot.mkAlgHom R _).commutes r)).symm)
  | grade1 W => exact hW W
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

end StatedSLnSkein

namespace SLnSkeinAlgebra

/-- Change of coefficients of the skein algebra of closed webs. -/
theorem exists_baseChange (f : R →+* R') {p : Rˣ} {p' : R'ˣ}
    (hp : Units.map (f : R →* R') p = p') :
    ∃ β : SLnSkeinAlgebra n o R p →+* SLnSkeinAlgebra n o R' p',
      (∀ r, β (algebraMap R _ r) = algebraMap R' _ (f r)) ∧
      ∀ W, β (mk o R p W) = mk o R' p' W := by
  subst hp
  obtain ⟨g, hgr, hg⟩ := exists_freeAlgebra_semilinearLift f (mk o R' (Units.map (f : R →* R') p))
  have key : ∀ x y, slnSkeinRel n o R' (Units.map (f : R →* R') p) x y →
      RingQuot.mkAlgHom R' (slnSkeinRel n o R' (Units.map (f : R →* R') p)) x =
        RingQuot.mkAlgHom R' _ y :=
    fun x y h => RingQuot.mkAlgHom_rel R' h
  let β : SLnSkeinAlgebra n o R p →+* SLnSkeinAlgebra n o R' (Units.map (f : R →* R') p) :=
    RingQuot.lift ⟨g, fun {x y} h => by
      rcases h with ⟨W, W', hi, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨W₁, W₂, W, hW, rfl, rfl⟩
      · rw [hg, hg]
        exact key _ _ (.inl ⟨W, W', hi, rfl, rfl⟩)
      · have hc' : (c.mapRange f (map_zero f)).mapDomain Subtype.val ∈
            FramedWeb.interiorRelators n o (Units.map (f : R →* R') p) := by
          rw [FramedWeb.interiorRelators_map, Finsupp.mapDomain_mapRange _ _ _ (map_zero f)
            (map_add f)]
          exact ⟨_, hc, rfl⟩
        rw [map_zero]
        refine Eq.trans ?_ ((key _ _ (.inr (.inl ⟨_, hc', rfl, rfl⟩))).trans (map_zero _))
        rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
          Finsupp.sum_mapRange_index (h := fun W r => r • FreeAlgebra.ι R' W) fun W => zero_smul R' _]
        simp only [Finsupp.sum, map_sum, map_smul]
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [Algebra.smul_def, map_mul, hgr, hg, ← Algebra.smul_def]
        rfl
      · rw [hg, map_one]
        exact (key _ _ (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)
      · rw [map_mul, hg, hg, hg]
        exact (map_mul _ _ _).symm.trans (key _ _ (.inr (.inr (.inr ⟨W₁, W₂, W, hW, rfl, rfl⟩))))⟩
  have hlift : ∀ x, β (RingQuot.mkRingHom (slnSkeinRel n o R p) x) = g x :=
    fun x => RingQuot.lift_mkRingHom_apply _ _ _
  have hmk : ∀ x, RingQuot.mkAlgHom R (slnSkeinRel n o R p) x =
      RingQuot.mkRingHom (slnSkeinRel n o R p) x := fun x => by
    rw [← RingQuot.mkAlgHom_coe R]
    rfl
  refine ⟨β, fun r => ?_, fun W => ?_⟩
  · refine (congrArg β ((RingQuot.mkAlgHom R (slnSkeinRel n o R p)).commutes r).symm).trans ?_
    rw [hmk, hlift, hgr]
  · rw [mk, hmk, hlift, hg]

end SLnSkeinAlgebra

end Skein
