/-
Top generators over the integers as highest classes of the torsion generators.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.TorsionBlock
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.BlockMap
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.LevelTops
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedTopCorner

/-!
# Top generators over the integers

A chain that represents a top generator over the integers is a cycle of torsion generators with the
highest class, and its part of level zero is a graded top of the signed counts of discs that avoid
the basepoint.

## Main results

* `RefinedNotions.SignedNaturality.exists_isTopCycle_of_isIntegralTopGenerator`: the highest class.
* `RefinedNotions.SignedNaturality.isGradedTop_of_isIntegralTopGenerator`: the part of level zero.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower
open FarFloer.ContactIndependence FurtherTheory.FloerNaturality
open FurtherProofs.ContactClass (discCount)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {z : S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {o : CoherentOrientation (nearlySymmetricFor V g) (torus a) (torus b)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **The highest class of the torsion generators.**  A top generator over the integers is a chain
on the set `T` of torsion generators, which has the highest class of the counts between these, and
no multiple of it bounds. -/
theorem exists_isTopCycle_of_isIntegralTopGenerator [Finite ↥(torus a ∩ torus b)]
    {T : Set ↥(torus a ∩ torus b)} (hT : ∀ y, y ∈ T ↔ IsTorsionGenerator a b z y)
    (hS : RespectsBlock (discCount a b z o J) T T)
    (hsq : convolve (discCount a b z o J) (discCount a b z o J) = 0)
    {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ℤ} (hθ : IsIntegralTopGenerator a b z B o J θ) :
    ∃ (M : ↥(torus a ∩ torus b) → ℤ) (e : ℤ) (u : T × ↥(Iic (0 : ℤ)) →₀ ℤ),
      IsTorsionDegree a b z M ∧ ofBlock T (Iic 0) u = θ ∧
      IsGradedBy (restrictCoeff (discCount a b z o J) T T) (fun x => M x.1) ∧
      convolve (restrictCoeff (discCount a b z o J) T T)
        (restrictCoeff (discCount a b z o J) T T) = 0 ∧
      IsTopCycle (restrictCoeff (discCount a b z o J) T T) (fun x => M x.1) (Iic 0) e u ∧
      ∀ k : ℤ, k • u ∈ LinearMap.range (levelDifferential (restrictCoeff
        (discCount a b z o J) T T) (Iic 0)) → k = 0 := by
  obtain ⟨-, -, M, e, hM, hθ, hθ0, hθr, huniq, habove⟩ := hθ
  have hof : ∀ {k : ℤ} {u : T × ↥(Iic (0 : ℤ)) →₀ ℤ},
      u ∈ degreeChains ℤ (Iic 0) (fun x : T => M x.1) k →
        IsHomogeneousTorsionChain a b z M k (ofBlock _ _ u) := fun {k u} hu p hp => by
    classical
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
    exact ⟨(hT _).1 q.1.2, by_contra fun hne =>
      Finsupp.mem_support_iff.1 hq ((Finsupp.mem_supported' _ _).1 hu q hne)⟩
  have hd := levelDifferential_ofBlock (L := Iic (0 : ℤ)) hS
  have hr := ofBlock_mem_range_iff (L := Iic (0 : ℤ)) hS
  have h0 : ∀ u, signedNonPositiveDifferential a b z o J (ofBlock _ _ u) = 0 ↔
      levelDifferential (restrictCoeff (discCount a b z o J) T T) (Iic 0) u = 0 := fun u =>
    ⟨fun h => ofBlock_injective (((hd u).symm.trans h).trans (map_zero _).symm),
      fun h => (hd u).trans ((congrArg _ h).trans (map_zero _))⟩
  obtain ⟨u, rfl⟩ : ∃ u, ofBlock T (Iic 0) u = θ := by
    refine ⟨toBlock _ _ θ, Finsupp.ext fun p => ?_⟩
    by_cases hp : p.1 ∈ T
    · exact Finsupp.mapDomain_apply (Subtype.val_injective.prodMap Function.injective_id) _
        ((⟨p.1, hp⟩ : T), p.2)
    · have h0 : θ p = 0 := by_contra fun hne =>
        hp ((hT _).2 (hθ p (Finsupp.mem_support_iff.2 hne)).1)
      refine (Finsupp.mapDomain_of_notMem_range _ p ?_).trans h0.symm
      rintro ⟨q, rfl⟩
      exact hp q.1.2
  have hu : u ∈ degreeChains ℤ (Iic 0) (fun x : T => M x.1) e :=
    (Finsupp.mem_supported' _ _).2 fun p hp => by_contra fun hne => hp (hθ (p.1.1, p.2)
      (Finsupp.mem_support_iff.2 ((DFunLike.congr_fun (toBlock_ofBlock _ u) p).trans_ne hne))).2
  have hfree : ∀ k : ℤ, k • u ∈ LinearMap.range (levelDifferential (restrictCoeff
      (discCount a b z o J) T T) (Iic 0)) → k = 0 := fun k hk =>
    hθr k (by rw [← map_smul]; exact (hr _).2 hk)
  have H : IsGradedBy (restrictCoeff (discCount a b z o J) T T) fun x => M x.1 := {
    eq_zero_of_neg := fun x y n hn => if_pos hn
    degree_eq := fun x y n hne => by
      unfold restrictCoeff discCount AnalyticDiagram.integralHomology.count at hne
      split_ifs at hne with hn
      · exact absurd rfl hne
      obtain ⟨φ, hφ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
      split_ifs at hφ with hc
      · have := hM x.1 y.1 ((hT _).1 x.2) ((hT _).1 y.2) φ 1 n ((hc.1 1).2 rfl) ((hc.2 n).2 rfl)
        omega
      · exact absurd rfl hφ }
  refine ⟨M, e, u, hM, rfl, H, funext₃ fun x y n =>
    (FloerTheory.NegativeDefinite.convolve_subtype (fun x hx y _ _ hy => .inl fun k =>
      by_contra fun hne => hy ((hS x y k hne).1 hx)) x y n).trans (congrFun₃ hsq x.1 y.1 n),
    ⟨hu, (h0 u).1 hθ0, fun h => one_ne_zero (hfree 1 (by rwa [one_smul])), fun v hv hv0 => ?_,
      fun k hk v hv hv0 => (hr v).1 (habove k _ hk (hof hv) ((h0 v).2 hv0))⟩, hfree⟩
  obtain ⟨r, hr'⟩ := huniq _ (hof hv) ((h0 v).2 hv0)
  exact ⟨r, (hr _).1 (by rwa [map_sub, map_smul])⟩

/-- **The part of level zero** of a top generator over the integers is a graded top of the counts
between the set `T` of torsion generators. -/
theorem isGradedTop_of_isIntegralTopGenerator [Finite ↥(torus a ∩ torus b)]
    {T : Set ↥(torus a ∩ torus b)} (hT : ∀ y, y ∈ T ↔ IsTorsionGenerator a b z y)
    (hS : RespectsBlock (discCount a b z o J) T T)
    (hsq : convolve (discCount a b z o J) (discCount a b z o J) = 0)
    {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ℤ} (hθ : IsIntegralTopGenerator a b z B o J θ)
    {t : T →₀ ℤ} (ht : ∀ x, t x = θ (x.1, ⟨0, mem_Iic.2 le_rfl⟩)) :
    ∃ (M : ↥(torus a ∩ torus b) → ℤ) (e : ℤ), IsTorsionDegree a b z M ∧
      IsGradedTop (matrixMap fun x y : T => discCount a b z o J x.1 y.1 0) (fun x => M x.1) e
        t := by
  obtain ⟨M, e, u, hM, rfl, H, hcc, hu, hfree⟩ :=
    exists_isTopCycle_of_isIntegralTopGenerator hT hS hsq hθ
  have hs := isSummable_of_finite H.finite (Iic (0 : ℤ))
  have hz : levelMap (0 : T → T → ℤ → ℤ) (Iic (0 : ℤ)) = 0 :=
    Finsupp.lhom_ext fun p r => by simp [levelMap]
  have hsq' := LinearMap.congr_fun (levelMap_comp H.eq_zero_of_neg H.eq_zero_of_neg hs hs
    (isSummable_of_finite (fun x y => by simp [hcc]) _))
  rw [hcc, hz] at hsq'
  exact ⟨M, e, hM, isGradedTop_of_levels H hsq' hu hfree fun x =>
    (ht x).trans (DFunLike.congr_fun (toBlock_ofBlock _ u) (x, _))⟩

end RefinedNotions.SignedNaturality

end
