import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.LabelledRim
import Canon.Other.Proofs.Lemmas.Manifold.PL.PolygonExtend
import Mathlib.Tactic.Linarith

/-!
# The square and the model polygons

Every model polygon is the piecewise-affine image of the square, sphere to rim: a median halves a
triangle, which is how one more vertex is inserted.
-/

open Set
open Canon.TriangleSurface

namespace Canon

/-- The sides of a model polygon. -/
def modelRim (S : Finset ℝ) : Set (Fin 2 → ℝ) :=
  {z | ∃ a b, IsCyclicSide S a b ∧ z ∈ segment ℝ (parabolaVertex a) (parabolaVertex b)}

/-- A map which is affine on a segment maps it onto the segment of the images. -/
theorem image_segment_of_lineMap {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {f : E → F} {x y : E} {X Y : F}
    (h : ∀ θ ∈ Icc (0 : ℝ) 1, f (AffineMap.lineMap x y θ) = AffineMap.lineMap X Y θ) :
    f '' segment ℝ x y = segment ℝ X Y := by
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap, image_image]
  exact image_congr h

/-- The affine parametrisation of a triangle by one half of the standard simplex, read in the
triangle on three points of the parabola. -/
theorem IsPiecewiseAffineBijOn.halfTriangle {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {i j : Fin 3} (hij : i ≠ j) {p : Fin 3 → Fin 2 → ℝ}
    (hp : AffineIndependent ℝ p) :
    IsPiecewiseAffineBijOn (simplexMap p ∘ edgeStretch i j ∘ parabolaWeights a b c)
      (modelPolygon {a, b, c} ∩ parabolaWeights a b c ⁻¹' edgePiece i j)
      (convexHull ℝ (range p)) :=
  IsPiecewiseAffineBijOn.comp_parabolaWeights hab hac hbc (fun _ h ↦ h.1)
    (IsPiecewiseAffineBijOn.of_stretch (bijOn_edgeStretch hij) hp)

/-- A polygon is carried onto the polygon with one more vertex between the first two, rim onto
rim. -/
theorem exists_bijOn_insert_vertex {S : Finset ℝ} {a q b o : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (ho : o ∈ S) (haq : a < q) (hqb : q < b) (hbo : b < o)
    (hS : ∀ c ∈ S, c = a ∨ b ≤ c ∧ c ≤ o) :
    ∃ ψ, IsPiecewiseAffineBijOn ψ (modelPolygon S) (modelPolygon ↑(insert q S)) ∧
      ψ '' modelRim S = modelRim (insert q S) := by
  have hab : a < b := haq.trans hqb
  have hao : a < o := hab.trans hbo
  let W := parabolaWeights a b o
  have hW := bijOn_parabolaWeights hab.ne hao.ne hbo.ne
  let F₀ := simplexMap ![parabolaVertex q, parabolaVertex b, parabolaVertex o]
  let F₁ := simplexMap ![parabolaVertex a, parabolaVertex q, parabolaVertex o]
  have f₀ := IsPiecewiseAffineBijOn.halfTriangle hab.ne hao.ne hbo.ne (i := 0) (j := 1) (by decide)
    (affineIndependent_parabola hqb.ne (hqb.trans hbo).ne hbo.ne)
  have f₁ := IsPiecewiseAffineBijOn.halfTriangle hab.ne hao.ne hbo.ne (i := 1) (j := 0) (by decide)
    (affineIndependent_parabola haq.ne hao.ne (hqb.trans hbo).ne)
  rw [range_parabola, ← modelPolygon] at f₀ f₁
  have hN : ∀ i j, IsClosed (modelPolygon {a, b, o} ∩ W ⁻¹' edgePiece i j) := fun i j ↦
    (isClosed_modelPolygon (Set.toFinite _)).inter ((isClosed_edgePiece i j).preimage W.continuous)
  obtain ⟨g, hg, hg₀, hg₁⟩ := IsPiecewiseAffineBijOn.exists_union (hN 0 1) (hN 1 0) f₀ f₁
    (fun z ⟨⟨_, h₀⟩, ⟨_, h₁⟩⟩ ↦ by
      have e : W z 0 = W z 1 := le_antisymm h₀.2 h₁.2
      show F₀ (edgeStretch 0 1 (W z)) = F₁ (edgeStretch 1 0 (W z))
      funext k
      fin_cases k <;>
        simp [F₀, F₁, Fin.sum_univ_three, edgeStretch_apply, parabolaVertex, e])
    (by
      intro z hz
      obtain ⟨s, hs, rfl⟩ : z ∈ AffineMap.lineMap (parabolaVertex q) (parabolaVertex o) ''
          Icc (0 : ℝ) 1 := by
        rw [← segment_eq_image_lineMap]; exact (modelPolygon_four haq hqb hbo).2 hz
      obtain ⟨x, hx, hxw⟩ := hW.surjOn
        (show ![(1 - s) / 2, (1 - s) / 2, s] ∈ stdSimplex ℝ (Fin 3) from
          ⟨fun i ↦ by fin_cases i <;> simp <;> linarith [hs.1, hs.2],
            by simp [Fin.sum_univ_three]⟩)
      refine ⟨x, ⟨⟨hx, hW.mapsTo hx, ?_⟩, hx, hW.mapsTo hx, ?_⟩, ?_⟩
      · show parabolaWeights a b o x 0 ≤ parabolaWeights a b o x 1
        simp [hxw]
      · show parabolaWeights a b o x 1 ≤ parabolaWeights a b o x 0
        simp [hxw]
      · show F₀ (edgeStretch 0 1 (parabolaWeights a b o x)) = _
        rw [hxw]
        funext k
        fin_cases k <;> simp [F₀, Fin.sum_univ_three, edgeStretch_apply, parabolaVertex,
          AffineMap.lineMap_apply_module] <;> first | ring1 | (left; ring1))
  have hhalf : modelPolygon {a, b, o} ∩ W ⁻¹' edgePiece 0 1 ∪
      modelPolygon {a, b, o} ∩ W ⁻¹' edgePiece 1 0 = modelPolygon {a, b, o} := by
    rw [← inter_union_distrib_left, ← preimage_union, inter_eq_left]
    exact fun z hz ↦ (le_total (W z 0) (W z 1)).imp (fun h ↦ ⟨hW.mapsTo hz, h⟩)
      fun h ↦ ⟨hW.mapsTo hz, h⟩
  rw [hhalf] at hg
  have hline : ∀ (i j : Fin 3) (θ : ℝ), θ ∈ Icc (0 : ℝ) 1 →
      AffineMap.lineMap (![parabolaVertex a, parabolaVertex b, parabolaVertex o] i)
        (![parabolaVertex a, parabolaVertex b, parabolaVertex o] j) θ ∈ modelPolygon {a, b, o} := by
    intro i j θ hθ
    rw [modelPolygon, ← range_parabola]
    exact (convex_convexHull ℝ _).lineMap_mem
      (subset_convexHull ℝ (range ![parabolaVertex a, parabolaVertex b, parabolaVertex o])
        (mem_range_self i))
      (subset_convexHull ℝ (range ![parabolaVertex a, parabolaVertex b, parabolaVertex o])
        (mem_range_self j)) hθ
  -- the values on the three sides of the triangle
  have hbo_val : ∀ θ ∈ Icc (0 : ℝ) 1,
      g (AffineMap.lineMap (parabolaVertex b) (parabolaVertex o) θ) =
        AffineMap.lineMap (parabolaVertex b) (parabolaVertex o) θ := by
    intro θ hθ
    have hz := hline 1 2 θ hθ
    have hw := parabolaWeights_lineMap hab.ne hao.ne hbo.ne 1 2 θ
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.tail_cons,
      Matrix.head_cons] at hz hw
    refine (hg₀ ⟨hz, hW.mapsTo hz, ?_⟩).trans ?_
    · show parabolaWeights a b o _ 0 ≤ parabolaWeights a b o _ 1
      rw [hw]; simp [AffineMap.lineMap_apply_module, hθ.2]
    show F₀ (edgeStretch 0 1 (parabolaWeights a b o _)) = _
    rw [hw]
    funext k
    fin_cases k <;> simp [F₀, Fin.sum_univ_three, edgeStretch_apply, parabolaVertex,
      AffineMap.lineMap_apply_module]
  have hao_val : ∀ θ ∈ Icc (0 : ℝ) 1,
      g (AffineMap.lineMap (parabolaVertex a) (parabolaVertex o) θ) =
        AffineMap.lineMap (parabolaVertex a) (parabolaVertex o) θ := by
    intro θ hθ
    have hz := hline 0 2 θ hθ
    have hw := parabolaWeights_lineMap hab.ne hao.ne hbo.ne 0 2 θ
    simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.tail_cons,
      Matrix.head_cons] at hz hw
    refine (hg₁ ⟨hz, hW.mapsTo hz, ?_⟩).trans ?_
    · show parabolaWeights a b o _ 1 ≤ parabolaWeights a b o _ 0
      rw [hw]; simp [AffineMap.lineMap_apply_module, hθ.2]
    show F₁ (edgeStretch 1 0 (parabolaWeights a b o _)) = _
    rw [hw]
    funext k
    fin_cases k <;> simp [F₁, Fin.sum_univ_three, edgeStretch_apply, parabolaVertex,
      AffineMap.lineMap_apply_module]
  have hab_val₁ : ∀ θ ∈ Icc (0 : ℝ) 1,
      g (AffineMap.lineMap (parabolaVertex a) (parabolaVertex b) (θ / 2)) =
        AffineMap.lineMap (parabolaVertex a) (parabolaVertex q) θ := by
    intro θ hθ
    have hz := hline 0 1 (θ / 2) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hw := parabolaWeights_lineMap hab.ne hao.ne hbo.ne 0 1 (θ / 2)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hz hw
    refine (hg₁ ⟨hz, hW.mapsTo hz, ?_⟩).trans ?_
    · show parabolaWeights a b o _ 1 ≤ parabolaWeights a b o _ 0
      rw [hw]; simp [AffineMap.lineMap_apply_module]; linarith [hθ.2]
    show F₁ (edgeStretch 1 0 (parabolaWeights a b o _)) = _
    rw [hw]
    funext k
    fin_cases k <;> simp [F₁, Fin.sum_univ_three, edgeStretch_apply, parabolaVertex,
      AffineMap.lineMap_apply_module] <;> ring
  have hab_val₂ : ∀ θ ∈ Icc (0 : ℝ) 1,
      g (AffineMap.lineMap (parabolaVertex a) (parabolaVertex b) ((1 + θ) / 2)) =
        AffineMap.lineMap (parabolaVertex q) (parabolaVertex b) θ := by
    intro θ hθ
    have hz := hline 0 1 ((1 + θ) / 2) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hw := parabolaWeights_lineMap hab.ne hao.ne hbo.ne 0 1 ((1 + θ) / 2)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hz hw
    refine (hg₀ ⟨hz, hW.mapsTo hz, ?_⟩).trans ?_
    · show parabolaWeights a b o _ 0 ≤ parabolaWeights a b o _ 1
      rw [hw]; simp [AffineMap.lineMap_apply_module]; linarith [hθ.1]
    show F₀ (edgeStretch 0 1 (parabolaWeights a b o _)) = _
    rw [hw]
    funext k
    fin_cases k <;> simp [F₀, Fin.sum_univ_three, edgeStretch_apply, parabolaVertex,
      AffineMap.lineMap_apply_module] <;> ring
  have hid : IsPiecewiseAffineBijOn id (modelPolygon ((S : Set ℝ) \ {a}))
      (modelPolygon ((S : Set ℝ) \ {a})) :=
    IsPiecewiseAffineBijOn.of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _)
  have hfin := S.finite_toSet
  have hins := modelPolygon_insert (S := (S : Set ℝ)) ha hb ho haq hqb hbo hS
  have hfirst := modelPolygon_first (S := (S : Set ℝ)) ha hb ho hab hbo hS
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := IsPiecewiseAffineBijOn.exists_union
    (isClosed_modelPolygon (hfin.subset fun _ h ↦ h.1)) (isClosed_modelPolygon (Set.toFinite _))
    hid hg
    (fun z hz ↦ by
      have hz' := hfirst.2 hz
      rw [segment_eq_image_lineMap] at hz'
      obtain ⟨θ, hθ, rfl⟩ := hz'
      exact (hbo_val θ hθ).symm)
    (fun z hz ↦ ⟨z, ⟨hz.1, by
      have hz' := hins.2 hz
      rw [← modelPolygon_pair] at hz'
      exact modelPolygon_mono (by simp) hz'⟩, rfl⟩)
  rw [← hins.1, ← hfirst.1, ← Finset.coe_insert] at hψ
  refine ⟨ψ, hψ, ?_⟩
  have hiff : ∀ {c d}, IsCyclicSide (insert q S) c d ↔
      c = a ∧ d = q ∨ c = q ∧ d = b ∨ IsCyclicSide S c d ∧ ¬ (c = a ∧ d = b) :=
    fun {c d} ↦ isCyclicSide_insert_iff ha hb ho haq hqb hbo fun x hx ↦ (hS x hx).imp_right And.left
  have hseg : ∀ {x y : ℝ} {θ : ℝ}, θ ∈ Icc (0 : ℝ) 1 →
      AffineMap.lineMap (parabolaVertex x) (parabolaVertex y) θ ∈
        segment ℝ (parabolaVertex x) (parabolaVertex y) := fun {x y θ} hθ ↦ by
    rw [segment_eq_image_lineMap]; exact ⟨θ, hθ, rfl⟩
  -- the other sides stay where they are
  have hfix : ∀ c d, IsCyclicSide S c d → ¬ (c = a ∧ d = b) →
      EqOn ψ id (segment ℝ (parabolaVertex c) (parabolaVertex d)) := by
    intro c d hcd hne z hz
    rcases hS c hcd.1 with rfl | hc
    · rcases hcd.2.2.2 with hx | hx
      · refine absurd ⟨rfl, ?_⟩ hne
        refine ((hx b hb).resolve_left hab.not_ge).antisymm ?_
        exact ((hS d hcd.2.1).resolve_left hcd.2.2.1.ne').1
      · obtain rfl : d = o := le_antisymm ((hS d hcd.2.1).resolve_left hcd.2.2.1.ne').2 (hx o ho).2
        rw [segment_eq_image_lineMap] at hz
        obtain ⟨θ, hθ, rfl⟩ := hz
        exact (hψ₂ (hline 0 2 θ hθ)).trans (hao_val θ hθ)
    · refine hψ₁ ?_
      rw [← modelPolygon_pair] at hz
      refine modelPolygon_mono ?_ hz
      rintro x (rfl | rfl)
      · exact ⟨hcd.1, (hab.trans_le hc.1).ne'⟩
      · exact ⟨hcd.2.1, ((hab.trans_le hc.1).trans hcd.2.2.1).ne'⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, ⟨c, d, hcd, hz⟩, rfl⟩
    by_cases hne : c = a ∧ d = b
    · obtain ⟨rfl, rfl⟩ := hne
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨θ, hθ, rfl⟩ := hz
      rw [hψ₂ (show AffineMap.lineMap (parabolaVertex c) (parabolaVertex d) θ ∈ _ from
        hline 0 1 θ hθ)]
      rcases le_total θ (1 / 2) with h | h
      · refine ⟨c, q, hiff.2 (Or.inl ⟨rfl, rfl⟩), ?_⟩
        have h2 : (2 * θ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith⟩
        have hv := hab_val₁ (2 * θ) h2
        rw [show 2 * θ / 2 = θ by ring] at hv
        rw [hv]
        exact hseg h2
      · refine ⟨q, d, hiff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
        have h2 : (2 * θ - 1) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hθ.2]⟩
        have hv := hab_val₂ (2 * θ - 1) h2
        rw [show (1 + (2 * θ - 1)) / 2 = θ by ring] at hv
        rw [hv]
        exact hseg h2
    · exact ⟨c, d, hiff.2 (Or.inr (Or.inr ⟨hcd, hne⟩)), by rw [hfix c d hcd hne hz]; exact hz⟩
  · have hside : IsCyclicSide S a b :=
      ⟨ha, hb, hab, Or.inl fun x hx ↦ (hS x hx).imp (fun e ↦ e.le) And.left⟩
    rintro z ⟨c, d, hcd, hz⟩
    rcases hiff.1 hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hcd, hne⟩
    · rw [segment_eq_image_lineMap] at hz
      obtain ⟨θ, hθ, rfl⟩ := hz
      have hθ' : θ / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      exact ⟨_, ⟨c, b, hside, hseg hθ'⟩, (hψ₂ (hline 0 1 _ hθ')).trans (hab_val₁ θ hθ)⟩
    · rw [segment_eq_image_lineMap] at hz
      obtain ⟨θ, hθ, rfl⟩ := hz
      have hθ' : (1 + θ) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      exact ⟨_, ⟨a, d, hside, hseg hθ'⟩, (hψ₂ (hline 0 1 _ hθ')).trans (hab_val₂ θ hθ)⟩
    · exact ⟨z, ⟨c, d, hcd, hz⟩, hfix c d hcd hne hz⟩

/-- The map of the square onto a triangle which is affine on both sides of a diagonal and takes
one of the other corners to the middle of a side, in weights. -/
noncomputable def squareWeights (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(1 - min ((x 0 + 1) / 2) ((x 1 + 1) / 2) + ((x 1 + 1) / 2 - (x 0 + 1) / 2)) / 2,
    (1 - min ((x 0 + 1) / 2) ((x 1 + 1) / 2) - ((x 1 + 1) / 2 - (x 0 + 1) / 2)) / 2,
    min ((x 0 + 1) / 2) ((x 1 + 1) / 2)]

/-- The square is the piecewise-affine preimage of the simplex under the weights. -/
theorem isPiecewiseAffineBijOn_squareWeights :
    IsPiecewiseAffineBijOn squareWeights (plBall 2) (stdSimplex ℝ (Fin 3)) := by
  refine ⟨?_, fun x hx ↦ ⟨fun i ↦ ?_, ?_⟩, fun x _ y _ h ↦ ?_, fun w hw ↦ ?_⟩
  · let u : Fin 2 → (Fin 2 → ℝ) →ᴬ[ℝ] ℝ := fun i ↦ (1 / 2 : ℝ) •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (Fin 2 → ℝ) 1)
    let one : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ (Fin 2 → ℝ) 1
    let e : Fin 3 → ℝ →L[ℝ] (Fin 3 → ℝ) := fun i ↦
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single i 1)
    let piece : ((Fin 2 → ℝ) →ᴬ[ℝ] ℝ) → (Fin 2 → ℝ) →ᴬ[ℝ] (Fin 3 → ℝ) := fun m ↦
      (e 0).toContinuousAffineMap.comp ((1 / 2 : ℝ) • (one - m + (u 1 - u 0))) +
        (e 1).toContinuousAffineMap.comp ((1 / 2 : ℝ) • (one - m - (u 1 - u 0))) +
        (e 2).toContinuousAffineMap.comp m
    have hpiece : ∀ (m : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ) x, m x = min ((x 0 + 1) / 2) ((x 1 + 1) / 2) →
        squareWeights x = piece m x := by
      intro m x hm
      funext i
      fin_cases i <;> simp [piece, e, u, one, squareWeights, hm] <;> ring
    have hc : IsClosed (plBall 2) := by
      simp only [plBall, ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i).abs continuous_const
    have hcover : plBall 2 = plBall 2 ∩ {x | x 0 ≤ x 1} ∪ plBall 2 ∩ {x | x 1 ≤ x 0} := by
      rw [← inter_union_distrib_left]
      exact (inter_eq_left.2 fun x _ ↦ le_total (x 0) (x 1)).symm
    rw [hcover]
    refine IsPiecewiseAffineOn.union
      (hc.inter (isClosed_le (continuous_apply 0) (continuous_apply 1)))
      (hc.inter (isClosed_le (continuous_apply 1) (continuous_apply 0)))
      ((isPiecewiseAffineOn_continuousAffineMap (piece (u 0)) _).congr fun x hx ↦ hpiece _ x ?_)
      ((isPiecewiseAffineOn_continuousAffineMap (piece (u 1)) _).congr fun x hx ↦ hpiece _ x ?_)
    · rw [min_eq_left (by linarith [hx.2.out])]
      simp [u]; ring
    · rw [min_eq_right (by linarith [hx.2.out])]
      simp [u]; ring
  · have h₀ := abs_le.1 (hx 0)
    have h₁ := abs_le.1 (hx 1)
    fin_cases i <;> simp [squareWeights] <;>
      rcases min_cases ((x 0 + 1) / 2) ((x 1 + 1) / 2) with ⟨e, he⟩ | ⟨e, he⟩ <;>
      (try simp only [e]) <;> (try constructor) <;> linarith
  · simp [squareWeights, Fin.sum_univ_three]
    ring
  · have e₀ := congrFun h 0
    have e₁ := congrFun h 1
    have e₂ := congrFun h 2
    simp [squareWeights] at e₀ e₁ e₂
    have hd : x 1 - x 0 = y 1 - y 0 := by linarith
    rcases min_cases ((x 0 + 1) / 2) ((x 1 + 1) / 2) with ⟨e, he⟩ | ⟨e, he⟩ <;>
      rcases min_cases ((y 0 + 1) / 2) ((y 1 + 1) / 2) with ⟨e', he'⟩ | ⟨e', he'⟩ <;>
      rw [e, e'] at e₂ <;> funext i <;> fin_cases i <;> simp <;> linarith
  · have h0 := hw.1 0
    have h1 := hw.1 1
    have h2 := hw.1 2
    have hs := hw.2
    rw [Fin.sum_univ_three] at hs
    rcases le_total (w 1) (w 0) with h | h
    · refine ⟨![2 * w 2 - 1, 2 * (w 2 + (w 0 - w 1)) - 1], fun i ↦ ?_, ?_⟩
      · fin_cases i <;> simp [abs_le] <;> constructor <;> linarith
      · funext i
        fin_cases i <;> simp [squareWeights] <;> (try rw [min_eq_left (by linarith)]) <;> linarith
    · refine ⟨![2 * (w 2 + (w 1 - w 0)) - 1, 2 * w 2 - 1], fun i ↦ ?_, ?_⟩
      · fin_cases i <;> simp [abs_le] <;> constructor <;> linarith
      · funext i
        fin_cases i <;> simp [squareWeights] <;> (try rw [min_eq_right (by linarith)]) <;> linarith

/-- The sphere corresponds to the weights with a zero. -/
theorem mem_plSphere_iff_squareWeights {x : Fin 2 → ℝ} (hx : x ∈ plBall 2) :
    x ∈ plSphere 1 ↔ ∃ i, squareWeights x i = 0 := by
  have h₀ := abs_le.1 (hx 0)
  have h₁ := abs_le.1 (hx 1)
  refine ⟨fun ⟨_, i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨hx, ?_⟩⟩
  · rcases eq_or_eq_neg_of_abs_eq hi with e | e <;> fin_cases i <;> simp at e
    · exact ⟨0, by simp [squareWeights]; rcases min_cases ((x 0 + 1) / 2) ((x 1 + 1) / 2) with
        ⟨e', he⟩ | ⟨e', he⟩ <;> rw [e'] <;> linarith⟩
    · exact ⟨1, by simp [squareWeights]; rcases min_cases ((x 0 + 1) / 2) ((x 1 + 1) / 2) with
        ⟨e', he⟩ | ⟨e', he⟩ <;> rw [e'] <;> linarith⟩
    · exact ⟨2, by simp [squareWeights]; rw [min_eq_left (by linarith)]; linarith⟩
    · exact ⟨2, by simp [squareWeights]; rw [min_eq_right (by linarith)]; linarith⟩
  · fin_cases i <;> simp [squareWeights] at hi <;>
      rcases min_cases ((x 0 + 1) / 2) ((x 1 + 1) / 2) with ⟨e, he⟩ | ⟨e, he⟩ <;> rw [e] at hi
    · exact ⟨0, by rw [show x 0 = 1 by linarith, abs_one]⟩
    · exact ⟨0, by rw [show x 0 = 1 by linarith, abs_one]⟩
    · exact ⟨1, by rw [show x 1 = 1 by linarith, abs_one]⟩
    · exact ⟨1, by rw [show x 1 = 1 by linarith, abs_one]⟩
    · exact ⟨0, by rw [show x 0 = -1 by linarith, abs_neg, abs_one]⟩
    · exact ⟨1, by rw [show x 1 = -1 by linarith, abs_neg, abs_one]⟩

/-- The square is carried onto every model polygon with at least three vertices, sphere onto
rim. -/
theorem exists_bijOn_square_modelPolygon {S : Finset ℝ} (hS : 3 ≤ S.card) :
    ∃ ψ, IsPiecewiseAffineBijOn ψ (plBall 2) (modelPolygon S) ∧ ψ '' plSphere 1 = modelRim S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  subst hn
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  set a := S.min' hne
  set o := S.max' hne
  have ha : a ∈ S := S.min'_mem hne
  have ho : o ∈ S := S.max'_mem hne
  have hao : a < o := Finset.min'_lt_max'_of_card S (by omega)
  obtain ⟨q, hqo', hq, hnext⟩ := exists_next ha ho hao
  have hqo : q < o := by
    refine hqo'.lt_of_ne fun e ↦ ?_
    have : S ⊆ {a, o} := fun x hx ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact (hnext x hx).imp (fun h ↦ h.antisymm (S.min'_le x hx))
        fun h ↦ (S.le_max' x hx).antisymm (e.symm.le.trans h)
    have := (Finset.card_le_card this).trans Finset.card_le_two
    omega
  obtain ⟨b, hbo, hb, hnext'⟩ := exists_next hq.2.1 ho hqo
  have hsplit : ∀ x ∈ S, x = a ∨ x = q ∨ b ≤ x := fun x hx ↦ by
    rcases hnext x hx with h | h
    · exact Or.inl (h.antisymm (S.min'_le x hx))
    · rcases hnext' x hx with h' | h'
      exacts [Or.inr (Or.inl (h'.antisymm h)), Or.inr (Or.inr h')]
  rcases hbo.eq_or_lt with hbo | hbo
  · -- a triangle
    have hS3 : S = {a, q, o} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hx ↦ (hsplit x hx).imp_right (Or.imp_right fun h ↦
        (S.le_max' x hx).antisymm (hbo.symm.le.trans h)), ?_⟩
      rintro (rfl | rfl | rfl)
      exacts [ha, hq.2.1, ho]
    have hq' : a < q := hq.2.2.1
    have hj := (IsPiecewiseAffineBijOn.of_affine _ (bijOn_simplexMap
      (affineIndependent_parabola hq'.ne hao.ne hqo.ne))).comp isPiecewiseAffineBijOn_squareWeights
    rw [range_parabola, ← modelPolygon] at hj
    have hcoe : (↑S : Set ℝ) = {a, q, o} := by rw [hS3]; simp
    refine ⟨_, hcoe.symm ▸ hj, ?_⟩
    let p := ![parabolaVertex a, parabolaVertex q, parabolaVertex o]
    -- the sides are the pairs of numbers
    have hside : ∀ {c d}, IsCyclicSide S c d ↔ c ∈ S ∧ d ∈ S ∧ c < d := fun {c d} ↦ by
      refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, fun ⟨hc, hd, hcd⟩ ↦ ⟨hc, hd, hcd, ?_⟩⟩
      rw [hS3] at hc hd ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd ⊢
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
        first
          | (exfalso; linarith)
          | (left; rintro x (rfl | rfl | rfl) <;> first | (left; linarith) | (right; linarith))
          | (right; rintro x (rfl | rfl | rfl) <;> constructor <;> linarith)
    have hedge : ∀ (i : Fin 3) (w : Fin 3 → ℝ), w ∈ stdSimplex ℝ (Fin 3) → w i = 0 →
        simplexMap p w ∈ modelRim S := by
      intro i w hw hi
      have hs := hw.2
      rw [Fin.sum_univ_three] at hs
      fin_cases i <;> simp at hi
      · refine ⟨q, o, hside.2 ⟨hq.2.1, ho, hqo⟩, ?_⟩
        exact ⟨w 1, w 2, hw.1 1, hw.1 2, by linarith, by simp [p, Fin.sum_univ_three, hi]⟩
      · refine ⟨a, o, hside.2 ⟨ha, ho, hao⟩, ?_⟩
        exact ⟨w 0, w 2, hw.1 0, hw.1 2, by linarith, by simp [p, Fin.sum_univ_three, hi]⟩
      · refine ⟨a, q, hside.2 ⟨ha, hq.2.1, hq'⟩, ?_⟩
        exact ⟨w 0, w 1, hw.1 0, hw.1 1, by linarith, by simp [p, Fin.sum_univ_three, hi]⟩
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := (mem_plSphere_iff_squareWeights hx.1).1 hx
      exact hedge i _ (isPiecewiseAffineBijOn_squareWeights.bijOn.mapsTo hx.1) hi
    · rintro z ⟨c, d, hcd, hz⟩
      have hidx : ∀ y ∈ S, ∃ i, p i = parabolaVertex y := by
        intro y hy
        rw [hS3] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
      obtain ⟨i, hi⟩ := hidx c hcd.1
      obtain ⟨k, hk⟩ := hidx d hcd.2.1
      obtain ⟨m, hmi, hmk⟩ := (by decide : ∀ i k : Fin 3, ∃ m, m ≠ i ∧ m ≠ k) i k
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨θ, hθ, rfl⟩ := hz
      obtain ⟨x, hx, hxw⟩ := isPiecewiseAffineBijOn_squareWeights.bijOn.surjOn
        ((convex_stdSimplex ℝ (Fin 3)).lineMap_mem (single_mem_stdSimplex ℝ i)
          (single_mem_stdSimplex ℝ k) hθ)
      refine ⟨x, (mem_plSphere_iff_squareWeights hx).2 ⟨m, ?_⟩, ?_⟩
      · rw [hxw]; simp [AffineMap.lineMap_apply_module, hmi, hmk]
      · rw [Function.comp_apply, hxw, simplexMap_lineMap]
        exact congr_arg₂ (fun u v ↦ AffineMap.lineMap u v θ) hi hk
  · -- one vertex less
    have hqS : q ∈ S := hq.2.1
    have hqne : ∀ {x}, x ∈ S → x ≠ q → x ∈ S.erase q := fun hx h ↦ Finset.mem_erase.2 ⟨h, hx⟩
    have hqb : q < b := hb.2.2.1
    have haq : a < q := hq.2.2.1
    have hcard : 3 ≤ (S.erase q).card := by
      rw [Nat.succ_le_iff, Finset.two_lt_card_iff]
      exact ⟨a, b, o, hqne ha haq.ne, hqne hb.2.1 hqb.ne', hqne ho hqo.ne',
        (haq.trans hqb).ne, hao.ne, hbo.ne⟩
    obtain ⟨ψ, hψ, hψr⟩ := ih _ (Finset.card_erase_lt_of_mem hqS) hcard rfl
    obtain ⟨χ, hχ, hχr⟩ := exists_bijOn_insert_vertex (hqne ha haq.ne)
      (hqne hb.2.1 hqb.ne') (hqne ho hqo.ne') haq hqb hbo fun x hx ↦ by
        obtain ⟨hxq, hx⟩ := Finset.mem_erase.1 hx
        exact (hsplit x hx).imp_right fun h ↦ ⟨h.resolve_left hxq, S.le_max' x hx⟩
    rw [Finset.insert_erase hqS] at hχ hχr
    exact ⟨χ ∘ ψ, hχ.comp hψ, by rw [image_comp, hψr, hχr]⟩

end Canon
