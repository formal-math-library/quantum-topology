/-
Square coordinates about a disc of the boundary.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.BoundaryMove
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.PlaneDisc
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.PolygonRound
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscNeighbourhood
import Canon.Lemmas.Jordan.ArcChain

/-!
# Square coordinates about a disc of the boundary

A disc of the boundary of a polyhedral 3-manifold, with rim in a polyhedral graph, is the middle
half of a piecewise-affine square of the boundary, inside any neighbourhood, and two arcs making
its rim are the left and the right half of the rim of the middle square.

## Main results

* `Manifold3.Hyperbolisation.exists_discFrame`: the square.
-/

open Set Function Topology Filter Metric Geometry Geometry.SimplicialComplex Canon TopManifold

namespace Manifold3.Hyperbolisation

/-- Two arcs making the middle square are carried to its left and right halves by a bijection of
the square which keeps the middle square. -/
theorem exists_halves {α δ : Set (Fin 2 → ℝ)} {a b : Fin 2 → ℝ} (hα : Jordan.IsArc α a b)
    (hδ : Jordan.IsArc δ a b) (hun : α ∪ δ = sphere 0 (1 / 2)) (hint : α ∩ δ = {a, b}) :
    ∃ Φ, IsPiecewiseAffineBijOn Φ (plBall 2) (plBall 2) ∧
      Φ '' closedBall 0 (1 / 2) = closedBall 0 (1 / 2) ∧
      Φ '' {x ∈ sphere 0 (1 / 2) | x 0 ≤ 0} = δ ∧ Φ '' {x ∈ sphere 0 (1 / 2) | 0 ≤ x 0} = α ∧
      Φ ![0, -1 / 2] = a ∧ Φ ![0, 1 / 2] = b := by
  classical
  have hhalf : closedBall (0 : Fin 2 → ℝ) (1 / 2) ⊆ plBall 2 :=
    plBall_eq_closedBall 2 ▸ closedBall_subset_closedBall (by norm_num)
  have hss : sphere (0 : Fin 2 → ℝ) (1 / 2) ⊆ plBall 2 := sphere_subset_closedBall.trans hhalf
  -- the rim of the middle square in the edges of a complex
  let hf : (Fin 2 → ℝ) →ᴬ[ℝ] Fin 2 → ℝ :=
    ((1 / 2 : ℝ) • ContinuousAffineMap.id ℝ (Fin 2 → ℝ))
  have hhf : ∀ x, hf x = (1 / 2 : ℝ) • x := fun x => by simp [hf]
  have hscale : hf '' plBall 2 = closedBall 0 (1 / 2) ∧ hf '' plSphere 1 = sphere 0 (1 / 2) := by
    rw [plBall_eq_closedBall, plSphere_eq_sphere, image_congr fun x _ => hhf x,
      image_congr fun x _ => hhf x, image_smul, image_smul,
      smul_closedBall' (by norm_num : (1 / 2 : ℝ) ≠ 0), smul_sphere' (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    norm_num
  have hfi : Injective hf := fun x y h => by
    rw [hhf, hhf] at h
    exact smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h
  obtain ⟨S, hS, hsides⟩ := MarkedSphere.exists_sides
  obtain ⟨Q, hQ, hQs⟩ := Ends.exists_complex_plBall 2
  obtain ⟨K, hK, -, hseg⟩ := NormalSurfaces.Conjugacy.exists_subdivision_edges hQ
    (S.image fun p => (hf p.1, hf p.2)) fun p hp => by
      obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 hp
      rw [hQs]
      exact (convex_plBall 2).segment_subset
        (hhalf (hscale.1 ▸ mem_image_of_mem hf (hS p hp').1))
        (hhalf (hscale.1 ▸ mem_image_of_mem hf (hS p hp').2))
  have hedge : sphere 0 (1 / 2) ⊆ NormalSurfaces.Conjugacy.edgeUnion K := by
    rw [← hscale.2]
    refine (image_mono hsides).trans ?_
    rw [image_iUnion₂]
    refine iUnion₂_subset fun p hp => ?_
    rw [show hf '' segment ℝ p.1 p.2 = segment ℝ (hf p.1) (hf p.2) from
      image_segment ℝ (hf : (Fin 2 → ℝ) →ᵃ[ℝ] Fin 2 → ℝ) p.1 p.2]
    exact hseg _ (Finset.mem_image_of_mem _ hp)
  have hpar : ∀ {A : Set (Fin 2 → ℝ)} {p q : Fin 2 → ℝ}, Jordan.IsArc A p q →
      A ⊆ sphere 0 (1 / 2) →
      ∃ P, IsPiecewiseAffineBijOn P (Icc (0 : ℝ) 1) A ∧ P 0 = p ∧ P 1 = q := by
    intro A p q hA hAs
    obtain ⟨γ, hγ, hγi, rfl, rfl, rfl⟩ := hA
    exact NormalSurfaces.Conjugacy.exists_bijOn_Icc hK one_pos hγ hγi (hAs.trans hedge)
  -- the halves
  set u : Fin 2 → ℝ := ![0, -1 / 2]
  set v : Fin 2 → ℝ := ![0, 1 / 2]
  have hmodel : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      Jordan.IsArc {x ∈ sphere (0 : Fin 2 → ℝ) (1 / 2) | 0 ≤ ε * x 0} u v := by
    intro ε hε
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    let γ : ℝ → Fin 2 → ℝ := fun t =>
      ![ε * min (1 / 2) (1 - |2 * t - 1|), max (-(1 / 2)) (min (1 / 2) (2 * t - 1))]
    refine ⟨γ, (Continuous.finCons (by fun_prop) (Continuous.finCons (by fun_prop)
      continuous_const)).continuousOn, fun s hs t ht h => ?_, ?_, ?_, ?_⟩
    · have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      have h0' := mul_left_cancel₀ hε0 h0
      have hrec : ∀ c ∈ Icc (-1 : ℝ) 1, c = max (-(1 / 2)) (min (1 / 2) c) +
          2 * max (-(1 / 2)) (min (1 / 2) c) * (1 / 2 - min (1 / 2) (1 - |c|)) := fun c hc => by
        rcases le_or_gt (1 / 2) c with hc' | hc'
        · rw [min_eq_left hc', max_eq_right (by norm_num), abs_of_nonneg (by linarith),
            min_eq_right (by linarith)]
          ring
        rcases le_or_gt c (-(1 / 2)) with hc'' | hc''
        · rw [min_eq_right hc'.le, max_eq_left hc'', abs_of_nonpos (by linarith),
            min_eq_right (by linarith)]
          ring
        · rw [min_eq_right hc'.le, max_eq_right hc''.le,
            min_eq_left (by linarith [abs_lt.2 ⟨hc'', hc'⟩])]
          ring
      have hs' := hrec (2 * s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ht' := hrec (2 * t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [h1, h0', ← ht'] at hs'
      linarith
    · ext x
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have habs : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        have hm : 0 ≤ min (1 / 2) (1 - |2 * t - 1|) := le_min (by norm_num) (by linarith)
        refine ⟨mem_sphere_zero_iff_norm.2 (le_antisymm
          ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_) ?_), ?_⟩
        · fin_cases i
          · simp only [γ, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs,
              abs_mul, hεabs, one_mul, abs_of_nonneg hm]
            exact min_le_left _ _
          · simp [γ, abs_le]
        · by_cases h : |2 * t - 1| ≤ 1 / 2
          · refine le_trans ?_ (norm_le_pi_norm _ (0 : Fin 2))
            simp only [γ, Matrix.cons_val_zero, Real.norm_eq_abs, abs_mul, hεabs, one_mul,
              min_eq_left (show (1 / 2 : ℝ) ≤ 1 - |2 * t - 1| by linarith)]
            norm_num
          · refine le_trans ?_ (norm_le_pi_norm _ (1 : Fin 2))
            simp only [γ, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs]
            rw [not_le, lt_abs] at h
            rcases h with h | h
            · rw [min_eq_left h.le, max_eq_right (by norm_num)]; norm_num
            · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; norm_num
        · simp only [γ, Matrix.cons_val_zero, ← mul_assoc, hε2, one_mul]
          exact hm
      · rintro ⟨hx, hx0⟩
        rw [mem_sphere_zero_iff_norm] at hx
        have hb0 := abs_le.1 ((norm_le_pi_norm x 0).trans hx.le)
        have hb1 := abs_le.1 ((norm_le_pi_norm x 1).trans hx.le)
        set r := ε * x 0
        have hr : r ≤ 1 / 2 := by
          rcases hε with rfl | rfl <;> simp only [r] <;> linarith [hb0.1, hb0.2]
        have hxr : x 0 = ε * r := by simp only [r, ← mul_assoc, hε2, one_mul]
        have hcases : r = 1 / 2 ∨ x 1 = 1 / 2 ∨ x 1 = -(1 / 2) := by
          by_contra! hne
          have : ‖x‖ < 1 / 2 := (pi_norm_lt_iff (by norm_num)).2 fun i => by
            rw [Real.norm_eq_abs, abs_lt]
            fin_cases i
            · show -(1 / 2) < x 0 ∧ x 0 < 1 / 2
              have := lt_of_le_of_ne hr hne.1
              rcases hε with rfl | rfl <;> constructor <;> simp only [r] at * <;> linarith
            · exact ⟨lt_of_le_of_ne hb1.1 (Ne.symm hne.2.2), lt_of_le_of_ne hb1.2 hne.2.1⟩
          linarith
        rcases hcases with h | h | h
        · refine ⟨(x 1 + 1) / 2, ⟨by linarith [hb1.1], by linarith [hb1.2]⟩, funext fun i => ?_⟩
          have hs : 2 * ((x 1 + 1) / 2) - 1 = x 1 := by ring
          fin_cases i
          · simp only [γ, Fin.zero_eta, Matrix.cons_val_zero, hs, hxr, h]
            rw [min_eq_left (by linarith [abs_le.2 hb1])]
          · simp only [γ, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hs]
            rw [min_eq_right hb1.2, max_eq_right hb1.1]
        · refine ⟨1 - r / 2, ⟨by linarith, by linarith⟩, funext fun i => ?_⟩
          have hs : 2 * (1 - r / 2) - 1 = 1 - r := by ring
          fin_cases i
          · simp only [γ, Fin.zero_eta, Matrix.cons_val_zero, hs, hxr]
            rw [abs_of_nonneg (by linarith), sub_sub_cancel, min_eq_right hr]
          · simp only [γ, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hs, h]
            rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
        · refine ⟨r / 2, ⟨by linarith, by linarith⟩, funext fun i => ?_⟩
          have hs : 2 * (r / 2) - 1 = r - 1 := by ring
          fin_cases i
          · simp only [γ, Fin.zero_eta, Matrix.cons_val_zero, hs, hxr]
            rw [abs_of_nonpos (by linarith), show 1 - -(r - 1) = r by ring, min_eq_right hr]
          · simp only [γ, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hs, h]
            rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · funext i
      fin_cases i <;> norm_num [γ, u]
    · funext i
      fin_cases i <;> norm_num [γ, v]
  set L := {x ∈ sphere (0 : Fin 2 → ℝ) (1 / 2) | x 0 ≤ 0}
  set Rh := {x ∈ sphere (0 : Fin 2 → ℝ) (1 / 2) | 0 ≤ x 0}
  have hL : Jordan.IsArc L u v := by simpa [L] using hmodel (-1) (.inr rfl)
  have hR : Jordan.IsArc Rh u v := by simpa [Rh] using hmodel 1 (.inl rfl)
  have hLR : L ∪ Rh = sphere 0 (1 / 2) := Subset.antisymm (union_subset (sep_subset _ _)
    (sep_subset _ _)) fun x hx => (le_total (x 0) 0).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩
  have hLRi : L ∩ Rh ⊆ {u, v} := fun x ⟨⟨hx, h1⟩, _, h2⟩ => by
    rw [mem_sphere_zero_iff_norm] at hx
    have h0 : x 0 = 0 := le_antisymm h1 h2
    have hb := norm_le_pi_norm x 1
    rw [hx, Real.norm_eq_abs] at hb
    rcases hb.eq_or_lt with h | h
    · rcases eq_or_eq_neg_of_abs_eq h with h | h
      · exact .inr (funext fun i => by fin_cases i <;> simp [v, h0, h])
      · exact .inl (funext fun i => by fin_cases i <;> norm_num [u, h0, h])
    · have : ‖x‖ < 1 / 2 := (pi_norm_lt_iff (by norm_num)).2 fun i => by
        fin_cases i
        · simp [h0]
        · simpa using h
      linarith
  have hmap : ∀ {A : Set (Fin 2 → ℝ)} {B : Set (Fin 2 → ℝ)}, Jordan.IsArc A u v →
      A ⊆ sphere 0 (1 / 2) → Jordan.IsArc B a b → B ⊆ sphere 0 (1 / 2) →
      ∃ f, IsPiecewiseAffineBijOn f A B ∧ f u = a ∧ f v = b := by
    intro A B hA hAs hB hBs
    obtain ⟨P, hP, hP0, hP1⟩ := hpar hA hAs
    obtain ⟨P', hP', hP'0, hP'1⟩ := hpar hB hBs
    obtain ⟨P₁, hP₁, hinv⟩ := (MarkedSphere.IsConvexUnion.of_convex (convex_Icc (0 : ℝ) 1)
      isCompact_Icc).exists_inverse hP
    refine ⟨P' ∘ P₁, hP'.comp hP₁, ?_, ?_⟩
    · rw [comp_apply, ← hP0, hinv.1 (left_mem_Icc.2 zero_le_one), hP'0]
    · rw [comp_apply, ← hP1, hinv.1 (right_mem_Icc.2 zero_le_one), hP'1]
  obtain ⟨fL, hfL, hLu, hLv⟩ := hmap hL (sep_subset _ _) hδ (hun ▸ subset_union_right)
  obtain ⟨fR, hfR, hRu, hRv⟩ := hmap hR (sep_subset _ _) hα (hun ▸ subset_union_left)
  have hagree : EqOn fL fR (L ∩ Rh) := fun x hx => by
    rcases hLRi hx with rfl | rfl
    exacts [hLu.trans hRu.symm, hLv.trans hRv.symm]
  obtain ⟨φ, hφ, hφL, hφR⟩ := IsPiecewiseAffineBijOn.exists_union
    hL.isCompact.isClosed hR.isCompact.isClosed hfL hfR hagree fun y hy => by
      have hy' : y ∈ ({a, b} : Set (Fin 2 → ℝ)) := hint ▸ ⟨hy.2, hy.1⟩
      rcases hy' with rfl | rfl
      exacts [⟨u, ⟨hL.left_mem, hR.left_mem⟩, hLu⟩, ⟨v, ⟨hL.right_mem, hR.right_mem⟩, hLv⟩]
  rw [hLR, union_comm δ α, hun] at hφ
  -- inside
  have hcell : Ends.IsPLCell 1 (closedBall (0 : Fin 2 → ℝ) (1 / 2)) (sphere 0 (1 / 2)) :=
    ⟨hf, hscale.1 ▸ .of_affine hf hfi.injOn.bijOn_image, hscale.2⟩
  have h0 : (0 : Fin 2 → ℝ) ∈ closedBall (0 : Fin 2 → ℝ) (1 / 2) ∧
      (0 : Fin 2 → ℝ) ∉ sphere (0 : Fin 2 → ℝ) (1 / 2) := by simp
  obtain ⟨gi, hgi, hgφ, -⟩ := hcell.exists_extend hcell hφ h0.1 h0.2 h0.1 h0.2
  -- outside
  obtain ⟨σ, τ, hσ, hτ, hinv, hσ0, hnorm⟩ :=
    Ends.exists_shell_chart (m := 1) (ε := 1 / 2) (by norm_num) (by norm_num)
  set Z : Set ((Fin 2 → ℝ) × ℝ) := plSphere 1 ×ˢ Icc 0 (1 - 1 / 2)
  let dbl : (Fin 2 → ℝ) →ᴬ[ℝ] Fin 2 → ℝ := (2 : ℝ) • ContinuousAffineMap.id ℝ (Fin 2 → ℝ)
  let m : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y => dbl (φ (hf y))
  have hm : IsPiecewiseAffineBijOn m (plSphere 1) (plSphere 1) := by
    have h1 : IsPiecewiseAffineBijOn dbl (sphere 0 (1 / 2)) (plSphere 1) := by
      refine .of_affine dbl ?_
      refine InvOn.bijOn (f' := hf) ⟨fun x _ => by simp [dbl, hhf, smul_smul],
        fun x _ => by simp [dbl, hhf, smul_smul]⟩ (fun x hx => ?_) fun x hx => ?_
      · rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]
        rw [mem_sphere_zero_iff_norm] at hx
        simp [dbl, norm_smul, hx]
      · exact hscale.2 ▸ mem_image_of_mem hf hx
    exact h1.comp (hφ.comp (.of_affine hf (hscale.2 ▸ hfi.injOn.bijOn_image)))
  let go : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => σ (m (τ x).1, (τ x).2)
  have hgo : IsPiecewiseAffineBijOn go (Ends.cubeShell 1 (1 / 2)) (Ends.cubeShell 1 (1 / 2)) := by
    have hmid : IsPiecewiseAffineBijOn (fun p : (Fin 2 → ℝ) × ℝ => (m p.1, p.2)) Z Z := by
      refine ⟨(hm.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap _)
          fun p hp => hp.1).prodMk (isPiecewiseAffineOn_continuousAffineMap
            (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap _),
        fun p hp => ⟨hm.bijOn.mapsTo hp.1, hp.2⟩, fun p hp q hq h => ?_, fun p hp => ?_⟩
      · exact Prod.ext (hm.bijOn.injOn hp.1 hq.1 (congrArg Prod.fst h))
          (congrArg Prod.snd h :)
      · obtain ⟨y, hy, he⟩ := hm.bijOn.surjOn hp.1
        exact ⟨(y, p.2), ⟨hy, hp.2⟩, Prod.ext he rfl⟩
    exact hσ.comp (hmid.comp hτ)
  have hsh : ∀ x ∈ Ends.cubeShell 1 (1 / 2), ‖x‖ = 1 / 2 → go x = φ x := fun x hx hn => by
    have hz := hτ.bijOn.mapsTo hx
    have h2 : (τ x).2 = 0 := by
      have := hnorm _ hz
      rw [hinv.2 hx, hn] at this
      linarith
    have hxy : x = hf (τ x).1 := by
      conv_lhs => rw [← hinv.2 hx, ← Prod.mk.eta (p := τ x), h2, hσ0 _ hz.1, ← hhf]
    simp only [go, h2]
    rw [hσ0 _ (hm.bijOn.mapsTo hz.1)]
    show (1 / 2 : ℝ) • dbl (φ (hf (τ x).1)) = φ x
    rw [← hxy]
    simp [dbl, smul_smul]
  obtain ⟨Φ, hΦ, hΦi, hΦo⟩ := IsPiecewiseAffineBijOn.exists_union isClosed_closedBall
    Ends.isCompact_cubeShell.isClosed hgi hgo
    (fun x hx => by
      have hn : ‖x‖ = 1 / 2 := le_antisymm (mem_closedBall_zero_iff.1 hx.1) hx.2.1
      rw [hsh x hx.2 hn, hgφ (mem_sphere_zero_iff_norm.2 hn)])
    fun y hy => by
      have hn : ‖y‖ = 1 / 2 := le_antisymm (mem_closedBall_zero_iff.1 hy.1) hy.2.1
      obtain ⟨x, hx, he⟩ := hφ.bijOn.surjOn (mem_sphere_zero_iff_norm.2 hn)
      have hxn := mem_sphere_zero_iff_norm.1 hx
      exact ⟨x, ⟨sphere_subset_closedBall hx, hxn.ge, by rw [hxn]; norm_num⟩,
        (hgφ hx).trans he⟩
  have hcov : closedBall (0 : Fin 2 → ℝ) (1 / 2) ∪ Ends.cubeShell 1 (1 / 2) = plBall 2 := by
    ext x
    simp only [plBall_eq_closedBall, mem_union, mem_closedBall_zero_iff, Ends.cubeShell,
      mem_ofPred_eq]
    exact ⟨fun h => h.elim (fun h => h.trans (by norm_num)) (·.2),
      fun h => (le_total ‖x‖ (1 / 2)).imp id fun h' => ⟨h', h⟩⟩
  rw [hcov] at hΦ
  have hΦs : EqOn Φ φ (sphere 0 (1 / 2)) := fun x hx =>
    (hΦi (sphere_subset_closedBall hx)).trans (hgφ hx)
  refine ⟨Φ, hΦ, by rw [hΦi.image_eq, hgi.bijOn.image_eq], ?_, ?_, ?_, ?_⟩
  · rw [(hΦs.mono (sep_subset _ _)).image_eq, hφL.image_eq, hfL.bijOn.image_eq]
  · rw [(hΦs.mono (sep_subset _ _)).image_eq, hφR.image_eq, hfR.bijOn.image_eq]
  · rw [hΦs hL.left_mem.1, hφL hL.left_mem, hLu]
  · rw [hΦs hL.right_mem.1, hφL hL.right_mem, hLv]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Square coordinates about a disc of the boundary.** A disc with rim in a polyhedral graph is
the middle half of a square in any neighbourhood, and two arcs making its rim are the halves of
the rim of the middle square. -/
theorem exists_discFrame {A : Set E} (hA : IsCompactPolyhedron A)
    (hM : IsTopologicalManifold 3 A) {G : ℂ → E} (hG : ContinuousOn G (closedBall 0 1))
    (hGi : InjOn G (closedBall 0 1)) (hGA : MapsTo G (closedBall 0 1) (setBoundary A))
    {Γ : Set E} (hΓ : IsPolyhedralGraph Γ) {α δ : Set E} {a b : E} (hα : Jordan.IsArc α a b)
    (hδ : Jordan.IsArc δ a b) (hrim : G '' sphere 0 1 = α ∪ δ) (hint : α ∩ δ = {a, b})
    (hrimΓ : G '' sphere 0 1 ⊆ Γ) {U : Set E} (hU : IsOpen U)
    (hGU : MapsTo G (closedBall 0 1) U) :
    ∃ j : (Fin 2 → ℝ) → E, IsPiecewiseAffineBijOn j (plBall 2) (j '' plBall 2) ∧
      j '' plBall 2 ⊆ setBoundary A ∩ U ∧ j '' closedBall 0 (1 / 2) = G '' closedBall 0 1 ∧
      j '' {x ∈ sphere 0 (1 / 2) | x 0 ≤ 0} = δ ∧ j '' {x ∈ sphere 0 (1 / 2) | 0 ≤ x 0} = α ∧
      j ![0, -1 / 2] = a ∧ j ![0, 1 / 2] = b := by
  classical
  set B := setBoundary A
  obtain ⟨K, hK, hKB⟩ := CommonTriangulation.isCompactPolyhedron_boundary hA hM
  have hKB : K.space = B := hKB
  have hB2 := isTopologicalManifold_setBoundary hM
  have := hB2.t2Space
  have := hB2.secondCountableTopology
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  let g : ℂ → B := fun z => if h : G z ∈ B then ⟨G z, h⟩ else ⟨G 0, hGA h0⟩
  have hgv : ∀ z ∈ closedBall (0 : ℂ) 1, (g z : E) = G z := fun z hz => by
    simp [g, dif_pos (hGA hz)]
  have hg : IsDiscMap g := ⟨IsInducing.subtypeVal.continuousOn_iff.2 (hG.congr hgv),
    fun z hz w hw h => hGi hz hw (by rw [← hgv z hz, ← hgv w hw, h])⟩
  obtain ⟨Ψ, hΨ, hgΨ, hΨU⟩ := hg.exists_isOpenEmbedding_plane (hasPlaneCharts_setBoundary hM)
    (hU.preimage continuous_subtype_val) (by
      rintro _ ⟨z, hz, rfl⟩
      show (g z : E) ∈ U
      exact hgv z hz ▸ hGU hz)
  set e : ℂ → E := Subtype.val ∘ Ψ
  have hpre : IsCompact (Ψ ⁻¹' (g '' closedBall 0 1)) :=
    hΨ.isInducing.isCompact_preimage' hg.isCompact_image hgΨ
  obtain ⟨R, hR⟩ := hpre.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨j₀, hj₀, hj₀e, hj₀D⟩ := exists_polygon_round hK
    (hB2.of_homeomorph (Homeomorph.setCongr hKB.symm)) (IsEmbedding.subtypeVal.comp hΨ.isEmbedding)
    (by rw [hKB]; rintro _ ⟨w, rfl⟩; exact (Ψ w).2)
    (by
      let k := Homeomorph.setCongr hKB
      convert hΨ.isOpen_range.preimage k.continuous using 1
      ext q
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨w, Subtype.ext hw⟩
      · rintro ⟨w, hw⟩
        exact ⟨w, congrArg Subtype.val hw⟩) R
  have hN : j₀ '' plBall 2 ⊆ B ∩ U := fun y hy => by
    obtain ⟨w, rfl⟩ := hj₀e hy
    exact ⟨(Ψ w).2, hΨU (mem_range_self w)⟩
  have hDN : MapsTo G (closedBall 0 1) (j₀ '' ball 0 1) := fun z hz => by
    obtain ⟨w, hw⟩ := hgΨ (mem_image_of_mem g hz)
    refine hj₀D ⟨w, hR (show Ψ w ∈ _ from hw ▸ mem_image_of_mem g hz), ?_⟩
    simp only [comp_apply, hw, hgv z hz]
  obtain ⟨p, hp, hinv⟩ :=
    (MarkedSphere.IsConvexUnion.of_convex (convex_plBall 2) (isCompact_plBall 2)).exists_inverse hj₀
  have hball : ball (0 : Fin 2 → ℝ) 1 ⊆ plBall 2 := plBall_eq_closedBall 2 ▸ ball_subset_closedBall
  have hGN : MapsTo G (closedBall 0 1) (j₀ '' plBall 2) := fun z hz => image_mono hball (hDN hz)
  obtain ⟨h, hh, hhs⟩ := MarkedSphere.exists_homeomorph_disc_square
  have hhm : MapsTo h.symm (plBall 2) (closedBall 0 1) := fun x hx => by
    rw [← hh] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rwa [h.symm_apply_apply]
  set G' : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => p (G (h.symm x))
  have hG' : ContinuousOn G' (plBall 2) := hp.isPiecewiseAffineOn.1.comp
    (hG.comp h.symm.continuous.continuousOn hhm) fun x hx => hGN (hhm hx)
  have hG'i : InjOn G' (plBall 2) := fun x hx y hy e => h.symm.injective (hGi (hhm hx) (hhm hy)
    (hp.bijOn.injOn (hGN (hhm hx)) (hGN (hhm hy)) e))
  have hG'm : MapsTo G' (plBall 2) (ball 0 1) := fun x hx => by
    obtain ⟨y, hy, he⟩ := hDN (hhm hx)
    show p _ ∈ _
    rw [← he, hinv.1 (hball hy)]
    exact hy
  have hNp : IsCompactPolyhedron (j₀ '' plBall 2) := GluingSpines.isCompactPolyhedron_image
    ((Ends.exists_complex_plBall 2).elim fun Q hQ => ⟨Q, hQ⟩) hj₀.isPiecewiseAffineOn
  set Γ' := p '' (Γ ∩ j₀ '' plBall 2)
  have hΓ' : IsPolyhedralGraph Γ' := (hΓ.mono (CommonTriangulation.isCompactPolyhedron_inter
    hΓ.1 hNp) inter_subset_left).image hNp inter_subset_right hp.isPiecewiseAffineOn
  have hG'rim : G' '' plSphere 1 = p '' (α ∪ δ) := by
    rw [← hhs, ← hrim, image_image, image_image]
    exact image_congr fun z _ => by simp [G']
  have hsub : α ∪ δ ⊆ j₀ '' plBall 2 :=
    hrim ▸ (image_mono sphere_subset_closedBall).trans hGN.image_subset
  obtain ⟨j₁, hj₁, hj₁b, hj₁D, hj₁s⟩ := exists_square_around hG' hG'i hG'm hΓ'
    ((image_mono inter_subset_right).trans hp.bijOn.mapsTo.image_subset)
    (hG'rim ▸ image_mono (subset_inter (hrim ▸ hrimΓ) hsub))
  -- the arcs in the square
  set j₂ := j₀ ∘ j₁
  have hj₂ : IsPiecewiseAffineBijOn j₂ (plBall 2) (j₂ '' plBall 2) := by
    rw [image_comp]
    exact (show IsPiecewiseAffineBijOn j₀ (j₁ '' plBall 2) (j₀ '' (j₁ '' plBall 2)) from
      ⟨hj₀.isPiecewiseAffineOn.mono (hj₁b.trans hball),
        (hj₀.bijOn.injOn.mono (hj₁b.trans hball)).bijOn_image⟩).comp hj₁
  obtain ⟨q, hq, hqinv⟩ :=
    (MarkedSphere.IsConvexUnion.of_convex (convex_plBall 2) (isCompact_plBall 2)).exists_inverse hj₂
  have hback : ∀ s ⊆ j₀ '' plBall 2, j₀ '' (p '' s) = s := fun s hs => by
    rw [image_image, image_congr fun y hy => hinv.2 (hs hy), image_id']
  have hj₂s : j₂ '' sphere 0 (1 / 2) = α ∪ δ := by rw [image_comp, hj₁s, hG'rim, hback _ hsub]
  have hj₂D : j₂ '' closedBall 0 (1 / 2) = G '' closedBall 0 1 := by
    rw [image_comp, hj₁D, show G' '' plBall 2 = p '' (G '' closedBall 0 1) by
      rw [← hh, image_image, image_image]; exact image_congr fun z _ => by simp [G'],
      hback _ hGN.image_subset]
  have hs : sphere (0 : Fin 2 → ℝ) (1 / 2) ⊆ plBall 2 := plBall_eq_closedBall 2 ▸
    sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hqarc : ∀ {T : Set E}, Jordan.IsArc T a b → T ⊆ α ∪ δ →
      Jordan.IsArc (q '' T) (q a) (q b) := by
    rintro _ ⟨γ, hγ, hγi, rfl, rfl, rfl⟩ hT
    have hTN : γ '' Icc 0 1 ⊆ j₂ '' plBall 2 := (hT.trans hj₂s.ge).trans (image_mono hs)
    exact ⟨q ∘ γ, hq.isPiecewiseAffineOn.1.comp hγ fun t ht => hTN (mem_image_of_mem γ ht),
      fun t ht t' ht' e => hγi ht ht' (hq.bijOn.injOn (hTN (mem_image_of_mem γ ht))
        (hTN (mem_image_of_mem γ ht')) e), image_comp q γ _, rfl, rfl⟩
  have hT : ∀ T ⊆ α ∪ δ, T ⊆ j₂ '' plBall 2 := fun T h => (h.trans hj₂s.ge).trans (image_mono hs)
  have hun : q '' α ∪ q '' δ = sphere 0 (1 / 2) := by
    rw [← image_union, ← hj₂s, image_image, image_congr fun x hx => hqinv.1 (hs hx), image_id']
  obtain ⟨Φ, hΦ, hΦb, hΦL, hΦR, hΦa, hΦb'⟩ := exists_halves (hqarc hα subset_union_left)
    (hqarc hδ subset_union_right) hun (by
      rw [← hq.bijOn.injOn.image_inter (hT _ subset_union_left) (hT _ subset_union_right), hint,
        image_pair])
  have hTb : ∀ T ⊆ α ∪ δ, j₂ '' (q '' T) = T := fun T h => by
    rw [image_image, image_congr fun y hy => hqinv.2 (hT T h hy), image_id']
  refine ⟨j₂ ∘ Φ, by rw [image_comp, hΦ.bijOn.image_eq]; exact hj₂.comp hΦ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_comp, hΦ.bijOn.image_eq, image_comp]
    exact (image_mono (hj₁b.trans hball)).trans hN
  · rw [image_comp, hΦb, hj₂D]
  · rw [image_comp, hΦL, hTb _ subset_union_right]
  · rw [image_comp, hΦR, hTb _ subset_union_left]
  · rw [comp_apply, hΦa, hqinv.2 (hT _ subset_union_left hα.left_mem)]
  · rw [comp_apply, hΦb', hqinv.2 (hT _ subset_union_left hα.right_mem)]

end Manifold3.Hyperbolisation
