/-
The count of a pair of generators all of whose counted classes have one domain.
-/
import Canon.Lemmas.Sutured.CappedDiagram.ClassTransfer

/-!
# Counts of a single domain

Let every class that a balanced diagram counts between two generators, and that has discs, have one
domain.  If on the capped surface the classes of the extended domain have index one and an odd
number of discs in all, the count is one.

## Main results

* `Sutured.BalancedDiagram.Capping.diskCount_eq_one`
-/

noncomputable section

open Set Metric Function SymmetricProductSpace HeegaardFloer FloerAnalysis
open Manifold3 (circleSet)
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram.Capping

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface] {K : Set D.Surface}
  (C : D.Capping K) {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- **One domain, an odd count.** -/
theorem diskCount_eq_one (hK : IsCompact K)
    (hVK : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal)
    (hout : ∀ p ∉ K, p ∉ circleSet D.lower ∪ circleSet D.upper → p ∈ D.outerRegions)
    (J : T.Path) {x y : D.Generator} (hfin : C.FiniteCounted (C.pushPath J.1) x y)
    {f : D.Surface → ℤ}
    (hdom : ∀ φ, D.IsCounted x y φ → (unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty →
      ∀ g, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g →
        ∀ p ∉ circleSet D.lower ∪ circleSet D.upper, g p = f p)
    (hμ : ∀ ψ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
        (C.generatorEquiv x).1 (C.generatorEquiv y).1,
      IsDomain (range ∘ C.lower) (range ∘ C.upper) ψ (C.extend f) →
        ∀ μ, IsMaslovIndex (range ∘ C.lower) (range ∘ C.upper) ψ μ ↔ μ = 1)
    (hodd : Odd (⋃ (ψ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
        (C.generatorEquiv x).1 (C.generatorEquiv y).1)
        (_ : IsDomain (range ∘ C.lower) (range ∘ C.upper) ψ (C.extend f)),
      unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) (C.pushPath J.1) (torus (range ∘ C.lower))
        (torus (range ∘ C.upper)) (C.generatorEquiv x).1 (C.generatorEquiv y).1 ψ).ncard) :
    diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1 x.1 y.1
      (D.IsCounted x y) = 1 := by
  obtain ⟨e⟩ := Stab.nonempty_sigma_equiv (J := C.pushPath J.1)
    (C.IsCountedHat (x := (C.generatorEquiv x).1) (y := (C.generatorEquiv y).1))
  rw [← C.diskCount_eq hK hVK hout J x y hfin]
  refine (HatDifferential.diskCount_eq_natCard hfin).trans
    ((congrArg Nat.cast (Nat.card_congr e)).trans ?_)
  rw [Nat.card_coe_set_eq, ZMod.natCast_eq_one_iff_odd]
  refine (congrArg (fun s => Odd (Set.ncard s)) ?_).mpr hodd
  ext O
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ψ, hψc, hO⟩
    refine ⟨ψ, ?_, hO⟩
    obtain ⟨O₀, ⟨φ, ⟨-, hφ⟩, hO₀⟩, rfl⟩ :=
      (C.bijOn_image_pushDisk hK hVK hout J x y).surjOn ⟨ψ, hψc, hO⟩
    obtain ⟨g, hg⟩ := exists_isDomain φ
    have hgf := hdom φ hφ ⟨O₀, hO₀⟩ g hg
    obtain ⟨u, ⟨-, hu, rfl, hol⟩, rfl⟩ := hO₀
    have hus := C.forall_mem_source hVK hout J hu hol hφ
    obtain ⟨v, ⟨-, hv, rfl, -⟩, hOv⟩ := hO
    have hv0 : IsTranslate v v := ⟨0, by simp, fun z z' hz => by
      congr 1
      exact Subtype.ext (by simpa using hz.symm)⟩
    obtain ⟨w, hw, hwv⟩ := (Set.ext_iff.1 hOv v).2 hv0
    have hws := Stab.forall_mem_of_isTranslate (U := C.map.source) hus hw
    obtain ⟨c, hc, hcw⟩ := hw
    have heq : w = u.comp (diskTranslation c hc) := ContinuousMap.ext fun z =>
      hcw z _ ((eq_diskTranslation_iff hc z _).1 rfl)
    have hwW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 w :=
      heq ▸ hu.comp_diskTranslation hc
    have hgw : IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨w, hwW⟩) g := by
      subst heq
      rwa [hu.whitneyClass_mk_comp_diskTranslation hc]
    intro q hq n
    obtain ⟨g', hg'⟩ := exists_isDomain (Quot.mk _ ⟨v, hv⟩ :
      WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
        (C.generatorEquiv x).1 (C.generatorEquiv y).1)
    rw [hg' q hq n]
    have hq' := C.domain_image_eq hwW hws (fun z => by rw [← hwv]; exact Stab.pushDisk_apply hws z)
      hv hgw hg' hq
    suffices C.extend g q = C.extend f q by rw [hq', this]
    by_cases hqt : q ∈ C.map.target
    · rw [← C.map.right_inv hqt, C.extend_map g (C.map.map_target hqt),
        C.extend_map f (C.map.map_target hqt)]
      refine hgf _ ?_
      have := (Sheet.mem_offCurves_iff C.carriesCurves (C.map.map_target hqt)).2
        ((C.map.right_inv hqt).symm ▸ hq)
      simpa [offCurves, curveUnion, circleSet] using this
    · rw [C.extend_of_notMem g hqt, C.extend_of_notMem f hqt]
  · rintro ⟨ψ, hψ, hO⟩
    refine ⟨ψ, ⟨(hμ ψ hψ 1).2 rfl, fun μ h => (hμ ψ hψ μ).1 h, fun i n => ?_⟩, hO⟩
    rw [Matrix.cons_val_fin_one]
    have hb : C.base ∈ offCurves (range ∘ C.lower) (range ∘ C.upper) := by
      simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
      exact ⟨fun k => (C.base_off k).1, fun k => (C.base_off k).2⟩
    exact (hψ C.base hb n).trans (by rw [C.extend_of_notMem f C.base_notMem])

end Sutured.BalancedDiagram.Capping

end
