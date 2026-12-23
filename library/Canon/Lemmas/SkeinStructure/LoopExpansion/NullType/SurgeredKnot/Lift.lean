/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Clasper.DualSurgery
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.IsPass
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SmallBall
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.Sphere

/-!
# Knots in the result of a surgery as knots off the cores

A surgery of the 3-sphere along framed solid tori with result the 3-sphere identifies the knots
off the cores with the knots off the new cores. The knot in the surgered sphere determines the
knot off the cores up to isotopy off them and passes: a turn round a new core pulls back to a
pass.

## Main results

* `SkeinStructure.NullType.eq_of_isotopicB_regluing`: a function of knots off the cores invariant
  under isotopy off them and under passes takes the same value at knots whose images are isotopic.
* `SkeinStructure.NullType.exists_image_isotopicB_mem`: every knot of the surgered sphere is
  isotopic to the image of a knot inside any given open set off the cores.
-/

open Set Metric Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.NullType

variable {ι : Type*} {o o' : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {κ ν : ι → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The complement of the new cores is open and carries a smooth inverse of the map of a surgery
to the complement of the cores. -/
theorem exists_inverse_regluing (h : Clasper.IsFramedSurgery o κ o' f ν) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsOpen (Clasper.GraphClasper.tubeCores ν)ᶜ ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ g (Clasper.GraphClasper.tubeCores ν)ᶜ ∧
        (∀ p ∉ Clasper.GraphClasper.tubeCores κ, g (f p) = p) ∧
        ∀ y ∉ Clasper.GraphClasper.tubeCores ν,
          g y ∉ Clasper.GraphClasper.tubeCores κ ∧ f (g y) = y := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨g, hg, hκ', hregluing⟩ := h.exists_isFramedSurgery_dual
  have hcores : Clasper.GraphClasper.tubeCores (fun x => ν x ∘ Clasper.halfDisc) =
      Clasper.GraphClasper.tubeCores ν := by
    simp [Clasper.GraphClasper.tubeCores, Clasper.halfDisc]
  rw [← hcores]
  refine ⟨g, hκ'.isCompact_tubeCores.isClosed.isOpen_compl, hregluing.1, hg, fun y hy => ?_⟩
  rw [hcores, ← mem_compl_iff, ← h.image_compl_tubeCores_eq] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  rw [hg p hp]
  exact ⟨hp, rfl⟩

/-- A knot off the new cores is the image of a knot off the cores. -/
theorem exists_link_image_eq (h : Clasper.IsFramedSurgery o κ o' f ν)
    {k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hk : IsOffCores ν k) :
    ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsOffCores κ K ∧ ∀ t, f (K 0 t) = k 0 t := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨g, -, hgs, -, hfg⟩ := exists_inverse_regluing h
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => g (k 0 t) :=
    hgs.comp_contMDiff (k.contMDiff 0) hk
  have hopen : IsOpen (Clasper.GraphClasper.tubeCores κ)ᶜ :=
    h.1.isCompact_tubeCores.isClosed.isOpen_compl
  refine ⟨{ toFun := fun _ t => g (k 0 t)
            contMDiff' := fun _ => hsm
            periodic' := fun _ t => congrArg g (k.periodic 0 t)
            mfderiv_ne_zero' := fun _ t h0 => ?_
            injective' := fun i j s t hst =>
              ⟨Subsingleton.elim i j, (k.injective (i := 0) (j := 0) ?_).2⟩ },
    fun t => (hfg _ (hk t)).1, fun t => (hfg _ (hk t)).2⟩
  · refine k.mfderiv_ne_zero 0 t ?_
    have hf : MDifferentiableAt (𝓡 3) (𝓡 3) f (g (k 0 t)) :=
      (h.2.1.contMDiffAt (hopen.mem_nhds (hfg _ (hk t)).1)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp t hf (hsm.mdifferentiableAt (by simp))
    rw [show f ∘ (fun u => g (k 0 u)) = k 0 from funext fun u => (hfg _ (hk u)).2] at hcomp
    rw [hcomp, h0, ContinuousLinearMap.comp_zero]
    rfl
  · rw [← (hfg _ (hk s)).2, ← (hfg _ (hk t)).2, hst]

/-- A turn round a new core pulls back to a pass. -/
theorem isPass_of_isTurn_image (h : Clasper.IsFramedSurgery o κ o' f ν)
    {k k' K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsOffCores κ K) (hK' : IsOffCores κ K') (he : ∀ t, f (K 0 t) = k 0 t)
    (he' : ∀ t, f (K' 0 t) = k' 0 t) (hturn : IsTurn ν (k 0) (k' 0)) : IsPass κ K K' := by
  obtain ⟨hκ, -, hinj, -, -, -, -, -, -, hswap⟩ := h
  obtain ⟨x, θ, φ, l, r, a, b, ε, hε, hl, hlπ, hr, hr1, hab, hb, hin, hout⟩ := hturn
  have key : ∀ p ∉ Clasper.GraphClasper.tubeCores κ,
      ∀ s θ' : ℝ, f p = ν x (φ + l * s, (r : ℂ) * Circle.exp θ') →
        p = κ x (θ', (r : ℂ) * Circle.exp (-φ + -l * s)) := by
    intro p hp s θ' hfp
    refine hinj hp (hκ.notMem_tubeCores x _ ?_ ?_) ?_
    · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
    · rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
      exact hr1.le
    · rw [hfp, Circle.coe_exp, Circle.coe_exp, hswap x θ' _ r ⟨hr, hr1⟩]
      exact congrArg (ν x) (Prod.ext (by ring) rfl)
  refine ⟨x, θ, -φ, -l, r, a, b, ε, hε, neg_ne_zero.2 hl, by rwa [abs_neg], hr, hr1, hab, hb,
    fun t ht => ?_, fun t ht => ?_⟩
  · exact ⟨key _ (hK t) _ _ ((he t).trans (hin t ht).1),
      key _ (hK' t) _ _ ((he' t).trans (hin t ht).2)⟩
  · refine ⟨hinj (hK' t) (hK t) (by rw [he, he', (hout t ht).1]), fun y hy => ?_⟩
    obtain ⟨⟨s, w⟩, ⟨-, hw⟩, hsw⟩ := hy
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hK t (mem_iUnion.2 ⟨y, s, hsw⟩)
    have hwr : ‖w‖ ≤ r := mem_closedBall_zero_iff.1 hw
    refine (hout t ht).2 y ⟨(-Complex.arg w, (‖w‖ : ℂ) * Complex.exp ((s : ℂ) * Complex.I)),
      ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
        mul_one, norm_norm]
      exact hwr
    · rw [← he t, ← hsw, ← hswap y s (Complex.arg w) ‖w‖ ⟨norm_pos_iff.2 hw0, hwr.trans_lt hr1⟩,
        Complex.norm_mul_exp_arg_mul_I]

/-- **Knots with isotopic images differ by isotopies off the cores and passes.** A function of
knots off the cores that is invariant under isotopy off them and under passes takes the same
value at two knots whose images in the surgered sphere are isotopic. -/
theorem eq_of_isotopicB_regluing (h : Clasper.IsFramedSurgery o κ o' f ν) {α : Type*}
    {F : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → α}
    (hiso : ∀ K K', IsotopicOff κ K K' → F K = F K')
    (hpass : ∀ K K', IsOffCores κ K → IsOffCores κ K' → IsPass κ K K' → F K = F K')
    {K₀ K₁ k₀ k₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h₀ : IsOffCores κ K₀) (h₁ : IsOffCores κ K₁) (he₀ : ∀ t, k₀ 0 t = f (K₀ 0 t))
    (he₁ : ∀ t, k₁ 0 t = f (K₁ 0 t)) (hk : k₀.IsotopicB k₁) : F K₀ = F K₁ := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Finite ι := h.1.1
  obtain ⟨g, -, hgs, hgf, -⟩ := exists_inverse_regluing h
  choose! pull hpull using fun k (hk : IsOffCores ν k) => exists_link_image_eq h hk
  have hg : ∀ k, IsOffCores ν k → ∀ t, pull k 0 t = g (k 0 t) := fun k hk t => by
    rw [← (hpull k hk).2 t, hgf _ ((hpull k hk).1 t)]
  have hoff : ∀ {K k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      IsOffCores κ K → (∀ t, k 0 t = f (K 0 t)) → IsOffCores ν k := fun {K k} hK he t => by
    rw [he, ← mem_compl_iff, ← h.image_compl_tubeCores_eq]
    exact mem_image_of_mem f (hK t)
  have hback : ∀ {K k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      IsOffCores κ K → (∀ t, k 0 t = f (K 0 t)) → pull k = K := fun {K k} hK he =>
    Knot.Link.ext fun i t => by rw [Subsingleton.elim i 0, hg k (hoff hK he), he, hgf _ (hK t)]
  have key := eq_of_isotopicB_tubes (ν := ν) (Φ := fun k => F (pull k)) h.2.2.2.2.1
    (fun x p hp => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.2.2.2.2.1 x p hp))
    h.2.2.2.2.2.2.1 ?_ ?_ (hoff h₀ he₀) (hoff h₁ he₁) hk
  · simpa only [hback h₀ he₀, hback h₁ he₁] using key
  · rintro k k' ⟨G, hG, rfl, rfl, hGoff⟩
    refine hiso _ _ ⟨fun u => pull (G u), ?_, rfl, rfl, fun u => (hpull _ (hGoff u)).1⟩
    exact (hgs.comp_contMDiff hG fun p => hGoff p.1 p.2).congr
      fun p => hg _ (hGoff p.1) p.2
  · exact fun k k' hk hk' ht => hpass _ _ (hpull k hk).1 (hpull k' hk').1
      (isPass_of_isTurn_image h (hpull k hk).1 (hpull k' hk').1 (hpull k hk).2 (hpull k' hk').2 ht)

/-- Every knot of the surgered sphere is isotopic to the image of a knot inside any given
non-empty open set off the cores. -/
theorem exists_image_isotopicB_mem (h : Clasper.IsFramedSurgery o κ o' f ν)
    {B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hB : IsOpen B) (hne : B.Nonempty)
    (hBoff : ∀ p ∈ B, p ∉ Clasper.GraphClasper.tubeCores κ)
    (k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ K k' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∀ t, K 0 t ∈ B) ∧ (∀ t, k' 0 t = f (K 0 t)) ∧ k.IsotopicB k' := by
  obtain ⟨g, hopen, hgs, hgf, hfg⟩ := exists_inverse_regluing h
  obtain ⟨p, hp⟩ := hne
  have hW : IsOpen ((Clasper.GraphClasper.tubeCores ν)ᶜ ∩ g ⁻¹' B) :=
    hgs.continuousOn.isOpen_inter_preimage hopen hB
  have hpW : f p ∈ (Clasper.GraphClasper.tubeCores ν)ᶜ ∩ g ⁻¹' B := by
    refine ⟨?_, ?_⟩
    · rw [← h.image_compl_tubeCores_eq]
      exact mem_image_of_mem f (hBoff p hp)
    · rwa [mem_preimage, hgf p (hBoff p hp)]
  obtain ⟨k', hk', hmem⟩ := exists_isotopicB_mem k hW ⟨f p, hpW⟩
  obtain ⟨K, hK, hfK⟩ := exists_link_image_eq h (k := k') fun t => (hmem 0 t).1
  refine ⟨K, k', fun t => ?_, fun t => (hfK t).symm, hk'⟩
  rw [← hgf _ (hK t), hfK t]
  exact (hmem 0 t).2

end SkeinStructure.NullType

end
