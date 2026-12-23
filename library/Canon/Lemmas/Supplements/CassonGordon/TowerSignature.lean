/-
An isotropic half from dual pairs in a tower of covers.
-/
import Canon.Lemmas.TopologicalTheories.CG.Lifts.Transfer
import Canon.Lemmas.TopologicalTheories.CG.Piece.ClassesSignature

/-!
# An isotropic half from dual pairs in a tower

Let a space `X` with a free action of a commutative group `Γ` map openly and equivariantly, along a
homomorphism onto a finite group `G`, into an invariant open set `U` of a closed oriented
4-manifold, the fibres lying in orbits of the kernel.  Cocycles of `X` with compact support that are
dual to cycles and vanish on all translates of these cycles have transfers to `U`, which are
orthogonal to all translates of each other.  The pairings of the transfers with the images of cycles
of `X` are the values at `χ` of elements of `ℤ[Γ]`, so if the determinant of these does not vanish
there the weighted signature of `U` is the unweighted one.

## Main results

* `Supplements.exists_isotropic_of_tower`: the classes and their pairings.
* `Supplements.signatureOn_weighted_classesIn_eq_self_of_tower`: the weighted signature.
-/

open AlgebraicTopology FarTopology.CG Set Topology
open Finsupp (linearCombination)

noncomputable section

namespace Supplements

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  {O : singularChain Y 4 → Y → Prop} {G : Type} [CommGroup G] [Fintype G] [MulAction G Y]
  [ContinuousConstSMul G Y] {U : Set Y} {χ : G →* Circle} {g₀ : G}
  {X : Type} [TopologicalSpace X] [T2Space X] {Γ : Type} [CommGroup Γ] [MulAction Γ X]
  [ContinuousConstSMul Γ X] {π : Γ →* G} {r : C(X, Y)} {n : ℕ}
  {K : Fin n → Set X} {ψ : Fin n → singularCochain X ℤ 2} {a : Fin n → singularChain X 2}
  (hO : IsOrientation O) (hrU : ∀ x, r x ∈ U) (hπ : Function.Surjective π)
  (hreq : ∀ (h : Γ) x, r (h • x) = π h • r x) (hopen : IsOpenMap r)
  (hfib : ∀ x x', r x = r x' → ∃ h, π h = 1 ∧ h • x = x')
  (hfree : ∀ x : X, ∃ V ∈ 𝓝 x, ∀ h : Γ, ((h • ·) '' V ∩ V).Nonempty → h = 1)
  (hψ : ∀ i, IsDualPair (K i) (ψ i) (a i))
  (hψa : ∀ i j (h : Γ), linearCombination ℤ (ψ i) (translate h 2 (a j)) = 0)

include hreq hopen hfib hfree in
omit [T2Space Y] [CompactSpace Y] [Fintype G] [ContinuousConstSMul G Y] [T2Space X] in
/-- The map is a covering of its image, with the kernel of the homomorphism as its group. -/
theorem isQuotientCoveringMap_ker : IsQuotientCoveringMap (rangeFactorization r) π.ker where
  toIsQuotientMap := (hopen.subtype_mk mem_range_self).isQuotientMap
    (r.continuous.subtype_mk _) rangeFactorization_surjective
  continuous_const_smul h := continuous_const_smul h.1
  apply_eq_iff_mem_orbit {x x'} := by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨g, hg, hgx⟩ := hfib x' x (congrArg Subtype.val h).symm
      exact ⟨⟨g, hg⟩, hgx⟩
    · rintro ⟨g, rfl⟩
      refine Subtype.ext ((hreq g.1 x').trans ?_)
      rw [MonoidHom.mem_ker.1 g.2, one_smul]
      rfl
  disjoint x := by
    obtain ⟨V, hV, h⟩ := hfree x
    exact ⟨V, hV, fun g hg => Subtype.ext (h g.1 hg)⟩

include hO hrU hπ hreq hopen hfib hfree hψ hψa in
/-- **The transferred classes.**  They are orthogonal to all their translates, and their pairings at
a character are values of elements of `ℤ[Γ]`. -/
theorem exists_isotropic_of_tower :
    ∃ (φ : Fin n → singularCochain Y ℚ 2) (hφ : ∀ i, φ i ∈ compactSupportCocycles U 2),
      (∀ i j g, Oriented.selfPairing hO (k := 2) rfl (cocycleClass (hφ i).2)
        (cohomologyRep G Y 2 g (cocycleClass (hφ j).2)) = 0) ∧
      ∀ i (z : singularChain X 2), singularChainBoundary X 2 z = 0 → ∀ f : MonoidAlgebra ℤ Γ,
        (∀ h : Γ, f.coeff h = linearCombination ℤ (ψ i) (translate h⁻¹ 2 z)) →
        ∑ g, (χ g : ℂ) * (linearCombination ℤ (φ i)
            (translate g⁻¹ 2 (singularChainPush 2 r z)) : ℂ) =
          MonoidAlgebra.lift ℤ ℂ Γ ((Circle.coeHom.comp χ).comp π) f := by
  classical
  have hcov := isQuotientCoveringMap_ker hreq hopen hfib hfree
  have hU : IsOpen (range r) := hopen.isOpen_range
  choose Ψ hΨ using fun i => exists_isTransfer hcov hU (hψ i).isCompact (hψ i).isVanishingOn
    (hψ i).singularCoboundary_eq_zero
  have hdual := fun i => (hψ i).transfer hcov hU (hΨ i)
  have hΨz : ∀ i, singularCoboundary ℚ Y ℚ 2 (ratCochain (Ψ i)) = 0 := fun i => by
    rw [← ratCochain_singularCoboundary, (hdual i).singularCoboundary_eq_zero]
    exact funext fun _ => Int.cast_zero
  -- the values on the images of cycles
  have hval : ∀ i (h : Γ) (z : singularChain X 2), singularChainBoundary X 2 z = 0 →
      linearCombination ℤ (Ψ i) (translate (π h) 2 (singularChainPush 2 r z)) =
        ∑ᶠ g : π.ker, linearCombination ℤ (ψ i) (translate (g.1 * h) 2 z) := fun i h z hz => by
    have h1 : translate (π h) 2 (singularChainPush 2 r z) =
        singularChainPush 2 r (translate h 2 z) := by
      rw [← singularChainPush_comp, ← singularChainPush_comp]
      exact congrArg (fun f => singularChainPush 2 f z)
        (ContinuousMap.ext fun x => (hreq h x).symm)
    rw [h1, ((hΨ i).linearCombination_push hcov hU (hψ i).isCompact (hψ i).isVanishingOn
      (hψ i).singularCoboundary_eq_zero (singularChainBoundary_translate h hz)).2]
    refine finsum_congr fun g => ?_
    rw [← singularChainPush_comp]
    exact congrArg (fun f => linearCombination ℤ (ψ i) (singularChainPush 2 f z))
      (ContinuousMap.ext fun x => (mul_smul g.1 h x).symm)
  have hφ : ∀ i, ratCochain (Ψ i) ∈ compactSupportCocycles U 2 := fun i =>
    mem_compactSupportCocycles.2 ⟨⟨_, (hdual i).isCompact, image_subset_iff.2 fun x _ => hrU x,
      (hdual i).isVanishingOn.ratCochain⟩, hΨz i⟩
  refine ⟨fun i => ratCochain (Ψ i), hφ, fun i j g => ?_, fun i z hz f hf => ?_⟩
  · obtain ⟨h, rfl⟩ := hπ g
    obtain ⟨u, hu⟩ := (hdual i).exists_cupPairing_eq O hO
    rw [(Oriented.selfPairing_isSymm hO rfl even_two).eq]
    refine (hu (singularCochainMap ℚ ℚ 2 ((Homeomorph.smul (π h)⁻¹ : Y ≃ₜ Y) : C(Y, Y))
      (ratCochain (Ψ j))) ?_).trans ?_
    · rw [← singularCochainMap_singularCoboundary, hΨz, map_zero]
    · rw [linearCombination_singularCochainMap_eq, linearCombination_ratCochain, ← map_inv,
        hval _ _ _ (hψ i).singularChainBoundary_eq_zero]
      simp only [hψa, finsum_zero, Int.cast_zero, mul_zero]
  · have hsum : ∀ g : G, linearCombination ℤ (Ψ i) (translate g⁻¹ 2 (singularChainPush 2 r z)) =
        ∑ h ∈ f.coeff.support with π h = g, f.coeff h := fun g => by
      obtain ⟨h, rfl⟩ := hπ g
      rw [← map_inv, hval i _ z hz, ← finsum_mem_eq_sum_of_inter_support_eq (s := {x | π x = π h})
        f.coeff (Set.ext fun x => by simp [and_comm]), ← finsum_set_coe_eq_finsum_mem]
      refine finsum_eq_of_bijective (fun g : π.ker => ⟨h * g.1⁻¹, ?_⟩) ⟨fun g g' hg => Subtype.ext
        (inv_injective (mul_left_cancel (Subtype.ext_iff.1 hg))), fun x => ⟨⟨x.1⁻¹ * h, ?_⟩,
          Subtype.ext (by simp)⟩⟩ fun g => ?_
      · show π (h * g.1⁻¹) = π h
        rw [map_mul, map_inv, MonoidHom.mem_ker.1 g.2, inv_one, mul_one]
      · rw [MonoidHom.mem_ker, map_mul, map_inv, show π x.1 = π h from x.2, inv_mul_cancel]
      · rw [hf, mul_inv_rev, inv_inv]
    simp only [linearCombination_ratCochain, hsum]
    rw [show MonoidAlgebra.lift ℤ ℂ Γ ((Circle.coeHom.comp χ).comp π) f =
      f.coeff.sum fun h a => a • (χ (π h) : ℂ) from MonoidAlgebra.lift_apply _ _, Finsupp.sum,
      ← Finset.sum_fiberwise _ π]
    refine Finset.sum_congr rfl fun g _ => ?_
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [(Finset.mem_filter.1 hh).2, zsmul_eq_mul, mul_comm]

variable {ι : Type*} [Fintype ι]

include hO hrU hπ hreq hopen hfib hfree hψ hψa in
/-- **The weighted signature from a tower.**  If the pairings of the cocycles with cycles of the
tower are elements of `ℤ[Γ]` whose determinant does not vanish at the character, the weight sees
nothing. -/
theorem signatureOn_weighted_classesIn_eq_self_of_tower
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : Y ≃ₜ Y) : C(Y, Y)) O O) (hU : IsOpen U)
    (hinv : ∀ g : G, ∀ x ∈ U, g • x ∈ U) (hχ : (χ g₀ : ℂ) ^ 2 ≠ 1)
    (c : ι → singularChain Y 2) (hc : ∀ l, singularChainBoundary Y 2 (c l) = 0)
    (hgen : ∀ a : singularCochain Y ℝ 2, IsVanishingOn (singularCoboundary ℝ Y ℝ 2 a) U →
      (∀ l g, linearCombination ℤ a (translate (G := G) g 2 (c l)) = 0) →
      ∀ z ∈ singularChainsIn Y U 2, singularChainBoundary Y 2 z = 0 →
        ∑ g, (χ g : ℂ).re * linearCombination ℤ a (translate g 2 z) = 0)
    (hcard : Fintype.card ι ≤ 2 * n) (z : Fin n → singularChain X 2)
    (hz : ∀ j, singularChainBoundary X 2 (z j) = 0)
    (F : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ Γ))
    (hF : ∀ i j (h : Γ), (F i j).coeff h = linearCombination ℤ (ψ i) (translate h⁻¹ 2 (z j)))
    (hdet : MonoidAlgebra.lift ℤ ℂ Γ ((Circle.coeHom.comp χ).comp π) F.det ≠ 0)
    {q₁ : MonoidAlgebra ℚ G} (he₁ : q₁.mapDomain (·⁻¹) = q₁)
    (hq₁ : ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (C : LinearMap.BilinForm ℝ W) (σ : Representation ℝ G W), C.IsSymm →
      (∀ g x y, C (σ g x) (σ g y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (σ.asAlgebraHom
            (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q₁))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χ σ 1)) :
    let B := Oriented.selfPairing hO (k := 2) rfl
    (B.weighted (cohomologyRep G Y 2) q₁).signatureOn (classesIn U 2) =
      B.signatureOn (classesIn U 2) := by
  obtain ⟨φ, hφ, hiso, hval⟩ :=
    exists_isotropic_of_tower (χ := χ) hO hrU hπ hreq hopen hfib hfree hψ hψa
  refine signatureOn_weighted_classesIn_eq_self hO hg hU hinv hχ c hc hgen hcard hφ hiso
    (fun e he => ?_) he₁ hq₁
  set L := MonoidAlgebra.lift ℤ ℂ Γ ((Circle.coeHom.comp χ).comp π)
  have hM : ∀ i j, ∑ g, (χ g : ℂ) * (linearCombination ℤ (φ i)
      (translate g⁻¹ 2 (singularChainPush 2 r (z j))) : ℂ) = L (F i j) := fun i j =>
    hval i (z j) (hz j) (F i j) (hF i j)
  obtain ⟨j, hj⟩ : ∃ j, ∑ i, e i * L (F i j) ≠ 0 := by
    by_contra! h
    refine he (Matrix.eq_zero_of_vecMul_eq_zero (M := F.map L) ?_ (funext h))
    rw [show (F.map L).det = L F.det from (RingHom.map_det L.toRingHom F).symm]
    exact hdet
  set s := ∑ i, e i * L (F i j) with hs
  have hzU : ∀ g : G, translate g 2 (singularChainPush 2 r (z j)) ∈ singularChainsIn Y U 2 :=
    fun g => singularChainPush_mem_singularChainsIn 2 _ (S := U) (fun y hy => hinv g y hy)
      (singularChainPush_mem_singularChainsIn_of_forall 2 r hrU _)
  have hcyc : ∀ g : G,
      singularChainBoundary Y 2 (translate g 2 (singularChainPush 2 r (z j))) = 0 := fun g =>
    singularChainBoundary_translate g (by
      rw [singularChainBoundary_singularChainPush, hz j, map_zero])
  have hshift : ∀ g₁ : G, ∑ i, e i * ∑ g, (χ g : ℂ) * (linearCombination ℤ (φ i)
      (translate g⁻¹ 2 (translate g₁ 2 (singularChainPush 2 r (z j)))) : ℂ) = χ g₁ * s :=
    fun g₁ => by
    rw [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hM i j, mul_left_comm, Finset.mul_sum (a := (χ g₁ : ℂ))]
    refine congrArg _ (Fintype.sum_equiv (Equiv.mulRight g₁⁻¹) _ _ fun g => ?_)
    rw [Equiv.coe_mulRight, ← mul_assoc, ← Circle.coe_mul, ← map_mul, mul_comm g₁,
      inv_mul_cancel_right]
    refine congrArg (fun q : ℚ => (χ g : ℂ) * q) ?_
    rw [← singularChainPush_comp]
    refine congrArg (fun f => linearCombination ℤ (φ i) (singularChainPush 2 f _))
      (ContinuousMap.ext fun x => ?_)
    show g⁻¹ • g₁ • x = (g * g₁⁻¹)⁻¹ • x
    rw [← mul_smul, mul_inv_rev, inv_inv, mul_comm g₁]
  by_cases hre : s.re = 0
  · refine ⟨_, hzU g₀, hcyc g₀, ?_⟩
    rw [hshift, Complex.mul_re, hre, mul_zero, zero_sub, neg_ne_zero]
    refine mul_ne_zero (fun him => hχ ?_) fun him => hj (Complex.ext hre him)
    have hn : Complex.normSq (χ g₀ : ℂ) = 1 := Circle.normSq_coe _
    rw [Complex.normSq_apply, him, mul_zero, add_zero] at hn
    exact Complex.ext (by simp [pow_two, him, hn]) (by simp [pow_two, him])
  · refine ⟨_, hzU 1, hcyc 1, ?_⟩
    rwa [hshift, map_one, Circle.coe_one, one_mul]

end Supplements
