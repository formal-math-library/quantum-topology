/-
The common rim of two caps in a three-manifold is bicollared.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Punctured
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Collars of rims

A ball contains a product region at its rim.  Two closed sets of a three-manifold that
meet in one sphere and contain product regions there give an open bicollar of the sphere, which
separates when the two sets cover the manifold.

* `NecksCaps.IsBallWith.exists_collar`.
* `NecksCaps.exists_bicollar`: the bicollar.
-/

open Set Metric Topology

noncomputable section

namespace NecksCaps

variable {X : Type*} [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K A : Set X}

/-- A ball contains a product region at its rim. -/
theorem IsBallWith.exists_collar [FiniteDimensional ℝ F] [T2Space X] (h : IsBallWith F K A) :
    ∃ L B, IsProductBetween (sphere (0 : F) 1) L A B ∧ L ⊆ K := by
  obtain ⟨b, hb, rfl, rfl⟩ := h
  have : ProperSpace F := FiniteDimensional.proper_real F
  have hn : ∀ q : sphere (0 : F) 1 × Icc (0 : ℝ) 1,
      ‖(1 - (q.2 : ℝ) / 2) • (q.1 : F)‖ = 1 - (q.2 : ℝ) / 2 := fun q => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 q.1.2, mul_one,
      Real.norm_of_nonneg (by linarith [q.2.2.2])]
  let σ : sphere (0 : F) 1 × Icc (0 : ℝ) 1 → closedBall (0 : F) 1 := fun q =>
    ⟨(1 - (q.2 : ℝ) / 2) • (q.1 : F), mem_closedBall_zero_iff.2 (by
      rw [hn]; linarith [q.2.2.1])⟩
  have hσ : Continuous σ := Continuous.subtype_mk (by fun_prop) _
  have hσi : Function.Injective σ := fun p q h => by
    have h' := congrArg Subtype.val h
    have hnn := congrArg norm h'
    simp only [σ, hn] at hnn
    have h2 : (p.2 : ℝ) = q.2 := by linarith
    simp only [σ, h2] at h'
    exact Prod.ext (Subtype.ext (smul_right_injective F
      (show 1 - (q.2 : ℝ) / 2 ≠ 0 by linarith [q.2.2.2]) h')) (Subtype.ext h2)
  refine ⟨range (b ∘ σ), _, ⟨b ∘ σ, hb.comp (hσ.isClosedEmbedding hσi).isEmbedding, rfl, ?_, rfl⟩,
    range_comp_subset_range _ _⟩
  exact congrArg range (funext fun θ => congrArg b (Subtype.ext (by
    show (1 - (0 : ℝ) / 2) • (θ : F) = θ
    simp)))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [T2Space X]

omit [T2Space X] in
/-- Two closed sets meeting in one sphere, each with a product region at it, give a bicollar. -/
theorem exists_bicollar {L C D B B' : Set X} (hKL : K ∩ L = A)
    (hC : IsProductBetween (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) C A B) (hCK : C ⊆ K)
    (hD : IsProductBetween (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) D A B') (hDL : D ⊆ L) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X, IsOpenEmbedding c ∧
      range (fun v => c (v, 0)) = A ∧ (∀ v t, 0 < t → c (v, t) ∈ K \ A) ∧
      ∀ v t, t < 0 → c (v, t) ∈ L \ A := by
  obtain ⟨e, he, rfl, rfl, rfl⟩ := hC
  obtain ⟨g, hg, rfl, hA, rfl⟩ := hD
  set i₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  let a := (he.comp (isEmbedding_prodMkLeft i₀)).toHomeomorph
  let d := (hg.comp (isEmbedding_prodMkLeft i₀)).toHomeomorph
  let η := a.trans ((Homeomorph.setCongr hA.symm).trans d.symm)
  have hη : ∀ θ, g (η θ, i₀) = e (θ, i₀) := fun θ =>
    congrArg Subtype.val (d.apply_symm_apply (Homeomorph.setCongr hA.symm (a θ)))
  let σ : ℝ → Icc (0 : ℝ) 1 := fun t => ⟨|t| / (1 + |t|), by positivity,
    (div_le_one (by positivity)).2 (by linarith)⟩
  have hσ : Continuous σ :=
    (continuous_abs.div (continuous_const.add continuous_abs) fun t => (show (0 : ℝ) < 1 + |t| by positivity).ne').subtype_mk _
  have hσ0 : σ 0 = i₀ := Subtype.ext (show |(0 : ℝ)| / (1 + |(0 : ℝ)|) = 0 by simp)
  have hσi : ∀ s t, σ s = σ t → |s| = |t| := fun s t h => by
    have h' : |s| / (1 + |s|) = |t| / (1 + |t|) := congrArg Subtype.val h
    field_simp at h'
    linarith
  have hσz : ∀ t, σ t = i₀ → t = 0 := fun t h =>
    abs_eq_zero.1 ((hσi t 0 (h.trans hσ0.symm)).trans abs_zero)
  let c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X := fun p =>
    if 0 ≤ p.2 then e (p.1, σ p.2) else g (η p.1, σ p.2)
  have hce : ∀ v t, 0 ≤ t → c (v, t) = e (v, σ t) := fun v t ht => if_pos ht
  have hcg : ∀ v t, t ≤ 0 → c (v, t) = g (η v, σ t) := fun v t ht => by
    rcases ht.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · rw [h, hce v 0 le_rfl, hσ0, hη]
  have hc : Continuous c := by
    refine continuous_if_le continuous_const continuous_snd
      (he.continuous.comp (continuous_fst.prodMk (hσ.comp continuous_snd))).continuousOn
      (hg.continuous.comp ((η.continuous.comp continuous_fst).prodMk
        (hσ.comp continuous_snd))).continuousOn fun p hp => ?_
    rw [← hp, hσ0]
    exact (hη p.1).symm
  have hpos : ∀ v t, 0 < t → c (v, t) ∈ K \ range fun θ => e (θ, i₀) := fun v t ht => by
    rw [hce v t ht.le]
    refine ⟨hCK (mem_range_self _), fun ⟨θ, hθ⟩ => ?_⟩
    exact ht.ne' (hσz t (congrArg Prod.snd (he.injective hθ)).symm)
  have hneg : ∀ v t, t < 0 → c (v, t) ∈ L \ range fun θ => e (θ, i₀) := fun v t ht => by
    rw [hcg v t ht.le]
    refine ⟨hDL (mem_range_self _), fun ⟨θ, hθ⟩ => ?_⟩
    exact ht.ne (hσz t (congrArg Prod.snd (hg.injective (((hη θ).trans hθ)))).symm)
  have hci : Function.Injective c := by
    rintro ⟨v, s⟩ ⟨w, t⟩ h
    rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
    · rw [hce v s hs, hce w t ht] at h
      have h' := he.injective h
      have e₁ : v = w := (congrArg Prod.fst h' :)
      have e₂ := hσi s t (congrArg Prod.snd h')
      rw [abs_of_nonneg hs, abs_of_nonneg ht] at e₂
      rw [e₁, e₂]
    · rcases hs.eq_or_lt with rfl | hs
      · rw [hce v 0 le_rfl, hσ0, ← hη, hcg w t ht] at h
        have h' := hg.injective h
        rw [η.injective (congrArg Prod.fst h'), hσz t (congrArg Prod.snd h').symm]
      · rcases ht.eq_or_lt with rfl | ht
        · exact absurd (hce w 0 le_rfl ▸ hσ0.symm ▸ mem_range_self w) (h ▸ (hpos v s hs).2)
        · have hm : c (v, s) ∈ K ∩ L := ⟨(hpos v s hs).1, h ▸ (hneg w t ht).1⟩
          exact absurd (hKL.subset hm) (hpos v s hs).2
    · rcases ht.eq_or_lt with rfl | ht
      · rw [hce w 0 le_rfl, hσ0, ← hη, hcg v s hs] at h
        have h' := hg.injective h
        rw [η.injective (congrArg Prod.fst h'), hσz s (congrArg Prod.snd h')]
      · rcases hs.eq_or_lt with rfl | hs
        · exact absurd (hce v 0 le_rfl ▸ hσ0.symm ▸ mem_range_self v) (h.symm ▸ (hpos w t ht).2)
        · have hm : c (w, t) ∈ K ∩ L := ⟨(hpos w t ht).1, h.symm ▸ (hneg v s hs).1⟩
          exact absurd (hKL.subset hm) (hpos w t ht).2
    · rw [hcg v s hs, hcg w t ht] at h
      have h' := hg.injective h
      have e₁ : η v = η w := (congrArg Prod.fst h' :)
      have e₂ := hσi s t (congrArg Prod.snd h')
      rw [abs_of_nonpos hs, abs_of_nonpos ht, neg_inj] at e₂
      rw [η.injective e₁, e₂]
  refine ⟨c, .of_continuous_injective_isOpenMap hc hci ?_, ?_, hpos, hneg⟩
  · exact Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin (2 + 1)))
      (F := EuclideanSpace ℝ (Fin 3)) rfl continuous_id Function.injective_id
      (fun p => TopManifold.exists_chart_prod
        ⟨chartAt (EuclideanSpace ℝ (Fin 2)) p.1, mem_chart_source _ p.1⟩
        ⟨((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
          (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph).toOpenPartialHomeomorph, trivial⟩)
      (fun q => ⟨chartAt _ q, mem_chart_source _ q⟩) hc hci
  · exact congrArg range (funext fun v => by rw [hce v 0 le_rfl, hσ0])

end NecksCaps

end
