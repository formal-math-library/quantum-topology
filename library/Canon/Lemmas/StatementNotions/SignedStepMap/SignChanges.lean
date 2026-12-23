/-
Systems of orientations that differ by signs at the generators, and their isomorphisms.
-/
import Canon.Lemmas.FurtherTheory.OrientationSystems.Homology
import Canon.Lemmas.StatementNotions.SignedPerturbation.MatchedGenerators
import Canon.Lemmas.StatementNotions.SignedStepMap.Parity

/-!
# Changes of the signs of the generators

On joined generators two systems of orientations differ by signs of the generators exactly when they
are equivalent, and the signs are determined up to a common one.  The map `x ↦ ε x x` is then an
isomorphism of the two complexes over the integers: Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Lemma 4.16.

## Main results

* `StatementNotions.exists_differBySigns_iff`: the systems that differ by signs of the generators.
* `StatementNotions.DifferBySigns.eq_or_eq_neg`: the signs are determined up to a common one.
* `StatementNotions.DifferBySigns.exists_equiv`: the isomorphism.
-/

open FarFloer.ContactIndependence FurtherTheory.OrientationSystems FloerAnalysis HeegaardFloer Set

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace StatementNotions

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D : AnalyticDiagram X.orientation} {o o' : D.Orientations} {G : Set D.Generator}
  {ε ε' : D.Generator → ℤˣ}

section PositiveGenus

variable (hg : 0 < D.genus)
include hg

/-- On a diagram of positive genus systems differ by the signs when their ratios are those. -/
theorem differBySigns_iff : DifferBySigns o o' G ε ↔
    ∀ x ∈ G, ∀ y ∈ G, ∀ φ : DiskClass D x y, ratio o o' φ = ε x * ε y := by
  refine ⟨fun h x hx y hy φ => ratio_eq hg fun J r hJ hr b hb => h x hx y hy φ J r b hJ hr hb,
    fun h x hx y hy φ J r b hJ hr hb => ?_⟩
  rw [hasSignRatio_ratio hg o o' φ J r hJ hr b hb, h x hx y hy φ]

variable (hjoin : ∀ x ∈ G, ∀ y ∈ G, Nonempty (DiskClass D x y))
include hjoin

/-- **Systems that differ by signs of the generators** are those that are equivalent, when the
generators are joined. -/
theorem exists_differBySigns_iff : (∃ ε, DifferBySigns o o' G ε) ↔ D.AreEquivalent o o' G := by
  simp only [differBySigns_iff hg]
  exact ⟨fun ⟨ε, h⟩ => (areEquivalent_iff_ratio hg).2 fun x hx φ =>
    (h x hx x hx φ).trans (Int.units_mul_self _), exists_signs_of_areEquivalent hg hjoin⟩

/-- **The signs are determined** up to a common one. -/
theorem DifferBySigns.eq_or_eq_neg (h : DifferBySigns o o' G ε) (h' : DifferBySigns o o' G ε') :
    EqOn ε' ε G ∨ EqOn ε' (-ε) G := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact .inl (eqOn_empty _ _)
  have key : ∀ y ∈ G, ε x * ε y = ε' x * ε' y := fun y hy => by
    obtain ⟨φ⟩ := hjoin x hx y hy
    rw [← (differBySigns_iff hg).1 h x hx y hy φ, (differBySigns_iff hg).1 h' x hx y hy φ]
  have dec : ∀ a b a' b' : ℤˣ, a * b = a' * b' → (a' = a → b' = b) ∧ (a' = -a → b' = -b) := by
    decide
  rcases (by decide : ∀ a a' : ℤˣ, a' = a ∨ a' = -a) (ε x) (ε' x) with h0 | h0
  · exact .inl fun y hy => (dec _ _ _ _ (key y hy)).1 h0
  · exact .inr fun y hy => (dec _ _ _ _ (key y hy)).2 h0

end PositiveGenus

/-- The signs of the discs in systems that differ by signs. -/
theorem DifferBySigns.diskSign (h : DifferBySigns o o' G ε) {x y : D.Generator} (hx : x ∈ G)
    (hy : y ∈ G) (J : D.StructurePath) (φ : DiskClass D x y)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)) :
    CoherentOrientation.diskSign o' J φ O =
      (ε x * ε y : ℤˣ) * CoherentOrientation.diskSign o J φ O := by
  have key : ∀ {o o' : D.Orientations} {n : ℤ}, DifferBySigns o o' G ε →
      CoherentOrientation.HasDiskSign o J φ O n →
      CoherentOrientation.HasDiskSign o' J φ O ((ε x * ε y : ℤˣ) * n) := by
    rintro o o' n h ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, rfl⟩
    exact ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, h x hx y hy φ J r b hJ hr.1 hb⟩
  have h' : DifferBySigns o' o G ε := fun x hx y hy φ J r b hJ hr hb => by
    rw [h x hx y hy φ J r b hJ hr hb, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul]
  by_cases hn : ∃ n, CoherentOrientation.HasDiskSign o J φ O n
  · obtain ⟨n, hn⟩ := hn
    rw [Orientation.diskSign_eq o hn, Orientation.diskSign_eq o' (key h hn)]
  · have hn' : ∀ n, ¬ CoherentOrientation.HasDiskSign o' J φ O n := fun n hn' =>
      hn ⟨_, key h' hn'⟩
    push Not at hn
    simp [CoherentOrientation.diskSign, hn, hn']

/-- The coefficients of the differentials in systems that differ by signs. -/
theorem DifferBySigns.diskCoefficient (h : DifferBySigns o o' G ε) (J : D.StructurePath) (x y : G)
    (n : ℤ) : StepParity.diskCoefficient o' J G x y n =
      (ε x.1 * ε y.1 : ℤˣ) * StepParity.diskCoefficient o J G x y n := by
  simp only [StepParity.diskCoefficient, AnalyticDiagram.integralHomology.count]
  split_ifs
  · simp
  · rw [mul_finsum]
    refine finsum_congr fun φ => ?_
    split_ifs
    · rw [mul_finsum_mem]
      exact finsum_congr fun O => finsum_congr fun _ => h.diskSign x.2 y.2 J φ O
    · simp

/-- **The isomorphism** `x ↦ ε x x` of the groups of each flavour for two systems that differ by
signs. -/
theorem DifferBySigns.exists_equiv (h : DifferBySigns o o' G ε) (J : D.StructurePath)
    (f : Flavour) :
    ∃ e : D.integralHomology o J f G ≃ₗ[ℤ[X]] D.integralHomology o' J f G,
      IsInducedBySignedRelation (fun x y => x = y) (fun x _ => ε x) o o' f J J G G
        e.toLinearMap := by
  let F := levelMap (signedPointCoefficient (fun x y : G => x.1.1 = y.1.1) fun x _ => ε x.1)
    f.levels
  have hF : ∀ p r, F (.single p r) = .single p (r * (ε p.1.1 : ℤ)) := fun p r => by
    refine (Finsupp.linearCombination_single _ _ _).trans ?_
    rw [finsum_eq_single _ p, Finsupp.smul_single, smul_eq_mul]
    · simp [signedPointCoefficient]
    · rintro ⟨y, j⟩ hne
      rw [Finsupp.single_eq_zero]
      exact if_neg fun h0 => hne (Prod.ext (Subtype.ext (Subtype.ext h0.2.symm))
        (Subtype.ext (sub_eq_zero.1 h0.1).symm))
  have hinv : Function.Involutive F := LinearMap.congr_fun (f := F ∘ₗ F) (g := .id)
    (Finsupp.lhom_ext fun p r => by
      rw [LinearMap.comp_apply, hF, hF, mul_assoc, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, mul_one, LinearMap.id_apply])
  refine exists_equiv_inducesOnHomology (.ofInvolutive F hinv) ?_ ?_ <;>
    refine Finsupp.lhom_ext fun p r => ?_ <;>
    change F (Finsupp.linearCombination _ _ _) = Finsupp.linearCombination _ _ (F _) <;>
    rw [hF, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul, mul_smul]
  · rw [smul_finsum]
    refine congrArg (r • ·) ((AddEquiv.map_finsum
      (LinearEquiv.ofInvolutive F hinv).toAddEquiv _).trans (finsum_congr fun q => ?_))
    refine (hF q _).trans ?_
    rw [Finsupp.smul_single, smul_eq_mul]
    congr 1
    refine Eq.trans ?_ (congrArg _ (h.diskCoefficient J p.1 q.1 _).symm)
    rw [← mul_assoc, ← Units.val_mul, ← mul_assoc, Int.units_mul_self, one_mul, mul_comm]
  · refine congrArg (r • ·) ?_
    split_ifs
    · rw [hF, one_mul, Finsupp.smul_single, smul_eq_mul, mul_one]
    · rw [map_zero, smul_zero]

end StatementNotions

end
