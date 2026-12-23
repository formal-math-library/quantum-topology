import Canon.Lemmas.LanglandsTheory.GraphUnion.Cofinal
import Canon.Lemmas.LanglandsSpectral.HK.DiscBandFunctions
import Canon.Lemmas.MainEquivalence.Isogeny.IntegralLifting
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Functions on a disc are integrally closed in those off the points

Over a reduced algebra the ideal of the graphs of points of a smooth curve is in the formal disc a
product of radical ideals, one for each point, and off the graphs it is invertible.  So functions
off the graphs that are integral over the functions on the disc are functions on the disc.

## Main results

* `MainEquivalence.isIntegrallyClosedIn_functions`
* `MainEquivalence.isIso_fromNormalization_functionsTestHom`
-/

noncomputable section

universe u v

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open BeilinsonDrinfeldGrassmannian (IsBandIdeal)
open Scheme (IdealSheafData)

namespace MainEquivalence

variable {S K : Type u} [CommRing S] [CommRing K] [Algebra S K]

variable (K) in
/-- The integral elements that the ideal multiplies into the ring are in the ring. -/
def ReachesIntegral (I : Ideal S) : Prop :=
  ∀ z : K, IsIntegral S z → (∀ t ∈ I, t • z ∈ (algebraMap S K).range) → z ∈ (algebraMap S K).range

/-- Products of such ideals are ones. -/
theorem ReachesIntegral.mul {I J : Ideal S} (hI : ReachesIntegral K I) (hJ : ReachesIntegral K J) :
    ReachesIntegral K (I * J) := fun z hz h =>
  hJ z hz fun j hj => hI (j • z) (hz.smul j) fun i hi => by
    rw [← mul_smul]
    exact h _ (Ideal.mul_mem_mul hi hj)

/-- Integral elements that a radical factor of an invertible ideal multiplies into the ring are in
the ring. -/
theorem reachesIntegral_of_isRadical {R : Type u} [CommRing R] [Algebra R S] {I P J : Ideal S}
    (hI : IsBandIdeal R K I) (hP : P.IsRadical) (h : P * J = I) : ReachesIntegral K P := by
  intro z hz hz'
  -- the multiples are in the radical ideal
  have key : ∀ s ∈ P, ∃ a ∈ P, algebraMap S K a = s • z := fun s hs => by
    obtain ⟨a, ha⟩ := hz' s hs
    refine ⟨a, ?_, ha⟩
    obtain ⟨p, hp, hpz⟩ := hz
    refine hP ⟨p.natDegree, Ideal.mem_of_dvd _ (Polynomial.dvd_pow_natDegree_of_eval₂_eq_zero
      hI.injective hp s a z hpz (by rw [ha, Algebra.smul_def])) hs⟩
  have key' : ∀ s ∈ I, ∃ a ∈ I, algebraMap S K a = s • z := fun s hs => by
    rw [← h] at hs
    induction hs using Submodule.mul_induction_on' with
    | mem_mul_mem m hm n hn =>
      obtain ⟨a, ha, haz⟩ := key m hm
      refine ⟨a * n, h ▸ Ideal.mul_mem_mul ha hn, ?_⟩
      rw [map_mul, haz, mul_comm m n, mul_smul, mul_comm, ← Algebra.smul_def]
    | add x hx y hy h₁ h₂ =>
      obtain ⟨a, ha, haz⟩ := h₁
      obtain ⟨b, hb, hbz⟩ := h₂
      exact ⟨a + b, add_mem ha hb, by rw [map_add, haz, hbz, add_smul]⟩
  obtain ⟨m, t, q, ht, hq, h1⟩ := hI.exists_inverse_family 1
  rw [pow_one] at ht hq
  have hsum : ∑ j, (t j • z) * q j = z := by
    simp only [Algebra.smul_def, mul_right_comm _ z, ← Finset.sum_mul, h1, one_mul]
  rw [← hsum]
  refine sum_mem fun j _ => ?_
  obtain ⟨a, ha, haz⟩ := key' _ (ht j)
  rw [← haz]
  exact hq j a ha

/-- **The functions are integrally closed in those off a divisor** that is a product of reduced
ones. -/
theorem isIntegrallyClosedIn_of_isRadical {R S₀ : Type u} {ι : Type v} [CommRing R] [Algebra R S]
    [CommRing S₀] [Fintype ι] {e : S₀ →+* S} (he : Function.Bijective e) {I : Ideal S₀}
    (hI : IsBandIdeal R K (I.map e)) (P : ι → Ideal S₀) (hP : ∀ i, (P i).IsRadical)
    (h : ∏ i, P i = I) : IsIntegrallyClosedIn S K := by
  classical
  have h₁ (i) : ReachesIntegral K ((P i).map e) := by
    refine reachesIntegral_of_isRadical hI ?_ (J := (∏ j ∈ Finset.univ.erase i, P j).map e) ?_
    · exact (show (P i).comap (RingEquiv.ofBijective e he).symm = (P i).map e from
        Ideal.comap_symm _) ▸ (hP i).comap _
    · rw [← Ideal.map_mul, Finset.mul_prod_erase _ P (Finset.mem_univ i), h]
  have h₀ : ReachesIntegral K (1 : Ideal S) := fun z _ hz => one_smul S z ▸ hz 1 (by simp)
  have h₂ : ReachesIntegral K (I.map e) := by
    rw [← h, ← Ideal.mapHom_apply, map_prod]
    exact Finset.prod_induction _ (ReachesIntegral K) (fun _ _ => ReachesIntegral.mul) h₀
      fun i _ => h₁ i
  have h₃ (N : ℕ) : ReachesIntegral K ((I.map e) ^ N) := by
    induction N with
    | zero => exact h₀
    | succ N ih => exact pow_succ (I.map e) N ▸ ih.mul h₂
  refine isIntegrallyClosedIn_iff.2 ⟨hI.injective, fun {x} hx => ?_⟩
  obtain ⟨N, hN⟩ := hI.exists_pow_mul_mem x
  exact h₃ N x hx fun t ht => Algebra.smul_def t x ▸ hN t ht

section Graphs

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι] [IsProper X.hom]
  [IsAffine S.left]

/-- **The ideal of the graphs in the disc** is the product of those of the points. -/
theorem prod_pointDiscIdeal (x : ι → (S ⟶ X)) : ∏ i, pointDiscIdeal x i = discKer x 0 := by
  classical
  refine le_antisymm (prod_pointDiscIdeal_le x) ?_
  have key : ∀ {Z : Scheme.{u}} [IsAffine Z] (f : Z ⟶ pullback X.hom S.hom) (s : Finset ι),
      ∏ i ∈ s, ((pullback.lift (x i).left (𝟙 S.left) (by simp) :
          S.left ⟶ pullback X.hom S.hom).ker.comap f).ideal ⟨⊤, isAffineOpen_top Z⟩ =
        ((∏ i ∈ s, (pullback.lift (x i).left (𝟙 S.left) (by simp) :
          S.left ⟶ pullback X.hom S.hom).ker : (pullback X.hom S.hom).IdealSheafData).comap f).ideal
            ⟨⊤, isAffineOpen_top Z⟩ := fun f s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, IdealSheafData.comap_mul, ih]
      rfl
  have h (n) : discKer x 0 ≤ (∏ i, pointDiscIdeal x i) ⊔ discKer x n := by
    have := Ideal.comap_map_of_surjective _ (surjective_discRestrict x n) (∏ i, pointDiscIdeal x i)
    rw [← RingHom.ker_eq_comap_bot] at this
    refine le_trans ?_ this.le
    rw [← Ideal.map_le_iff_le_comap, map_discKer_zero]
    refine le_of_eq ((key (Z := (graphsNeighbourhood x).obj n) (graphsIdeal x ^ (n + 1)).subschemeι
      Finset.univ).symm.trans (Eq.trans ?_ (map_prod (Ideal.mapHom (discRestrict x n)) _ _).symm))
    exact Finset.prod_congr rfl fun i _ => (map_discRestrict_pointDiscIdeal x i n).symm
  refine (h (Fintype.card ι)).trans (sup_le le_rfl ?_)
  rw [discKer_eq_pow]
  exact (Ideal.pow_le_pow_right (Nat.le_succ _)).trans ((Ideal.pow_right_mono
    (LanglandsTheory.GraphUnion.discKer_zero_le_iInf x) _).trans
      (LanglandsTheory.GraphUnion.iInf_pow_le_prod _))

/-- **The ideal of a point is radical** over a reduced scheme. -/
theorem isRadical_pointDiscIdeal [IsReduced S.left] (x : ι → (S ⟶ X)) (i : ι) :
    (pointDiscIdeal x i).IsRadical := by
  refine Ideal.IsRadical.comap _ ?_
  let Z := (graphsNeighbourhood x).obj 0
  let j : Z ⟶ pullback X.hom S.hom := (graphsIdeal x ^ (0 + 1)).subschemeι
  let γ : S.left ⟶ pullback X.hom S.hom := pullback.lift (x i).left (𝟙 S.left) (by simp)
  have : IsClosedImmersion γ := isClosedImmersion_graph (x i)
  have : IsClosedImmersion j :=
    inferInstanceAs (IsClosedImmersion (graphsIdeal x ^ (0 + 1)).subschemeι)
  have hle : j.ker ≤ γ.ker := by
    rw [show j.ker = graphsIdeal x ^ (0 + 1) from IdealSheafData.ker_subschemeι _, zero_add,
      pow_one]
    exact graphsIdeal_le_ker x i
  let γ' : S.left ⟶ Z := IsClosedImmersion.lift j γ hle
  have hγ : γ' ≫ j = γ := IsClosedImmersion.lift_fac j γ hle
  have hp : IsPullback γ' (𝟙 S.left) j γ := by
    have h := (IsPullback.of_vert_isIso (⟨by simp⟩ : CommSq γ' (𝟙 S.left) (𝟙 Z) γ')).paste_horiz
      (IsKernelPair.id_of_mono j)
    rwa [Category.comp_id, hγ] at h
  have h : (γ.ker.comap j).ideal ⟨⊤, isAffineOpen_top Z⟩ = RingHom.ker γ'.appTop.hom := by
    rw [← IdealSheafData.ker_fst_of_isClosedImmersion, ← hp.isoPullback_inv_fst,
      Scheme.Hom.ker_comp_of_isIso, Scheme.Hom.ker_apply]
    rfl
  have h' : ((γ.ker.comap j).ideal ⟨⊤, isAffineOpen_top Z⟩).IsRadical := by
    rw [h, RingHom.ker_eq_comap_bot]
    exact Ideal.isRadical_bot.comap _
  exact h'

end Graphs

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D : PuncturedDiscData X}

/-- **Functions on a disc are integrally closed in those off its points**, over a reduced
algebra. -/
theorem isIntegrallyClosedIn_functions [_root_.IsReduced D.algebra] (hD : D.punctured = ∅)
    (f : D ⟶ punctureAll D) (hf : f.map = 𝟙 D.algebra) :
    letI := (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toAlgebra
    IsIntegrallyClosedIn (PuncturedDiscData.functionsFunctor.obj D : Type u)
      (PuncturedDiscData.functionsFunctor.obj (punctureAll D) : Type u) := by
  let := (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toAlgebra
  have : IsReduced (testScheme D.algebra).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of D.algebra)))
  exact isIntegrallyClosedIn_of_isRadical (bijective_toPuncturedAt hD) (isBandIdeal_graphs hD f hf)
    (pointDiscIdeal D.tuple) (isRadical_pointDiscIdeal D.tuple) (prod_pointDiscIdeal D.tuple)

/-- The disc is its own normalisation off its points, over a reduced algebra. -/
theorem isIso_fromNormalization_functionsTestHom [_root_.IsReduced D.algebra]
    (hD : D.punctured = ∅) (f : D ⟶ punctureAll D) (hf : f.map = 𝟙 D.algebra) :
    IsIso (Scheme.Hom.fromNormalization (functionsTestHom X f).left) :=
  isIso_fromNormalization_SpecMap
    (CommRingCat.ofHom (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom)
    (isIntegrallyClosedIn_functions hD f hf)

end MainEquivalence
