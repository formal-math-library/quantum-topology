/-
The strips of a supporting open book give a basis of arcs of its abstract open book.
-/
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.Existence
import Canon.Lemmas.StatementNotions.ContactElement.BookDiagram
import Canon.Lemmas.StatementNotions.ContactElement.Proofs.BookPresentation
import Canon.Lemmas.StatementNotions.ContactElement.Proofs.BookStrips

/-!
# Bases of arcs from strips

The squares about the arcs of a supporting open book are positive in the page, since they run with
the binding at one end.  So the arcs are a basis for the abstract open book, and the diagram of the
open book is the diagram of this basis.

## Main results

* `StatementNotions.AbstractOpenBook.exists_isDiagram_of_isSupportingOpenBook`
-/

open Set Function Topology FarFloer.Contact FurtherProofs.ContactClass
open scoped Manifold unitInterval ContDiff

noncomputable section

namespace StatementNotions.AbstractOpenBook

/-- An immersed square in a surface is positive, or becomes so when its second coordinate is
turned. -/
theorem preserves_or_flip {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
    [IsManifold (𝓡∂ 2) ∞ P] (o : Manifold.Orientation (𝓡∂ 2) P) {N : I × I → P}
    (hN : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ N)
    (hNb : ∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) N p)) :
    ((Manifold.Orientation.icc 0 1).prod (Manifold.Orientation.icc 0 1)).Preserves o N ∨
      ((Manifold.Orientation.icc 0 1).prod (Manifold.Orientation.icc 0 1)).Preserves o
        (N ∘ Prod.map id BordismB.intervalFlip) := by
  have hprop : ∀ o' : Manifold.Orientation (𝓡∂ 2) P,
      ((Manifold.Orientation.icc 0 1).prod (Manifold.Orientation.icc 0 1)).PreservesAt o' N 0 →
      ((Manifold.Orientation.icc 0 1).prod (Manifold.Orientation.icc 0 1)).Preserves o' N :=
    fun o' h p => h.of_isPreconnected isPreconnected_univ
      (fun x _ => (hN x).of_le (by simp)) (fun x _ => hNb x) (mem_univ _) (mem_univ p)
  rcases Manifold.Orientation.preservesAt_or_neg
    ((Manifold.Orientation.icc 0 1).prod (Manifold.Orientation.icc 0 1)) o (hNb 0) with h | h
  · exact Or.inl (hprop o h)
  · refine Or.inr fun p => ?_
    have h1 := Manifold.Orientation.PreservesAt.prodMap (f := id) (g := BordismB.intervalFlip)
      ((Manifold.Orientation.icc 0 1).preservesAt_id p.1) (BordismB.reverses_intervalFlip p.2)
      mdifferentiableAt_id (BordismB.intervalFlip.mdifferentiable (by simp) _)
    rw [Manifold.Orientation.prod_neg] at h1
    exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_left_iff.2 (hprop _ h _)) h1
      (hN.mdifferentiable (by simp) _)
      (mdifferentiableAt_id.prodMap (BordismB.intervalFlip.mdifferentiable (by simp) _))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- A curve in a link that runs with a component does not run against one. -/
theorem not_strictAntiOn {j k : Fin n} {φ ψ : ℝ → ℝ} (hφ : StrictMonoOn φ (Icc 0 1))
    (h : ∀ u : I, L j (φ u) = L k (ψ u)) : ¬StrictAntiOn ψ (Icc 0 1) := fun hψ => by
  have h1 : ∀ u : I, ∃ m : ℤ, φ u - ψ u = m * (2 * Real.pi) := fun u => (L.injective (h u)).2
  choose m hm using h1
  have hmono : StrictMono m := fun u v huv => by
    have h2 := hφ u.2 v.2 huv
    have h3 := hψ u.2 v.2 huv
    have h4 : (m u : ℝ) * (2 * Real.pi) < m v * (2 * Real.pi) := by
      rw [← hm, ← hm]
      linarith
    exact_mod_cast lt_of_mul_lt_mul_right h4 (by positivity)
  have := Set.Icc.infinite (zero_lt_one (α := ℝ))
  exact not_finite_iff_infinite.2 this (Finite.of_injective
    (fun u : I => (⟨m u, hmono.monotone u.2.1, hmono.monotone u.2.2⟩ : Icc (m 0) (m 1)))
    fun u v h => hmono.injective (congrArg Subtype.val h))

/-- At the end `1` the square runs with the binding. -/
theorem exists_pageSquare_one {ρ : M → ℂ} {T : Knot.Tube L} {δ : ℝ} {d : ℕ} {F : Fin d → ℝ × ℝ → M}
    (h : IsStripSystem ρ T δ F) (i : Fin d) (c : ℝ) :
    ∃ (j : Fin n) (φ : ℝ → ℝ), StrictMono φ ∧ ∀ u : I, pageSquare c (F i) (1, u) = L j (φ u) := by
  obtain ⟨j, t, k, m, hk, -, -, he⟩ := h.exists_end_one i
  refine ⟨j, fun u => t + k * stripHeight (squareHeight c u), fun u v huv => ?_, fun u => ?_⟩
  · have := strictMono_stripHeight (show squareHeight c u < squareHeight c v by
      rw [squareHeight, squareHeight]
      linarith)
    have := mul_lt_mul_of_pos_left this hk
    linarith
  · rw [pageSquare, Set.Icc.coe_one, he 1 ⟨by linarith [h.pos], le_rfl⟩ _
      (squareCoord_mem c (1, u)).2, sub_self, mul_zero, neg_zero, Complex.ofReal_zero, T.core]

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M]

/-- **The diagram of an abstract open book.**  An open book that supports a contact structure comes
from an abstract one with a basis of arcs and a diagram. -/
theorem exists_isDiagram_of_isSupportingOpenBook {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ρ : M → ℂ}
    (hL : Manifold3.IsSupportingOpenBook o α L ρ) :
    ∃ (B : AbstractOpenBook) (D : HeegaardFloer.AnalyticDiagram (-o)) (x : D.Generator),
      B.IsDiagram o α D x := by
  obtain ⟨T, H, δ, c, D, F, x, p, -, -, hHs, hHa, hH, hHT, hD, -, hx, hp⟩ := exists_bookDiagram hL
  obtain ⟨B, j, hje, hjs, hji, hjr, hjb, hlift, hq⟩ := exists_supports hL hHs hHa hH
  have hc := hD.abs_lt
  have hK : IsHalfTurn ρ T (H Real.pi) := by
    refine ⟨fun y hy hρ => ?_, fun y hy hy' => ?_, fun i p hp => ?_⟩
    · refine (hH.2.2.2 _ y hy).trans ?_
      rw [hρ, Circle.coe_exp, Complex.exp_pi_mul_I]
      norm_num
    · exact hy ((H Real.pi).injective (hH.2.2.1 _ _ hy') ▸ hy')
    · rw [hHT i p hp, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]
  obtain ⟨N, hN, hNd, hNs⟩ := exists_squares hD.isStripSystem hK hjs hjr hjb
    (fun hg => contMDiffOn_univ.1 (hlift (contMDiffOn_univ.2 hg))) c
  let q : B.Page × I → M := fun y => H (2 * Real.pi * y.2 - Real.pi) (j y.1)
  obtain ⟨m, hm⟩ : ∃ m : I, (m : ℝ) = 1 / 2 := ⟨⟨1 / 2, by constructor <;> norm_num⟩, rfl⟩
  have hqm : (fun y => q (y, m)) = j := funext fun y => by
    show H (2 * Real.pi * m - Real.pi) (j y) = j y
    rw [hm, show 2 * Real.pi * (1 / 2) - Real.pi = 0 by ring]
    exact hH.2.1 _
  have hqL : ∀ x (t : I), q (x, t) ∈ ⋃ i, range (L i) ↔ x ∈ (𝓡∂ 2).boundary B.Page := fun x t =>
    (turn_mem_iff hH _ _).trans (hjb ▸ Iff.rfl)
  have hjρ : ∀ x ∈ (𝓡∂ 2).interior B.Page, j x ∉ (⋃ i, range (L i)) ∧ ρ (j x) = -1 := fun x hx => by
    have h1 : j x ∉ ⋃ i, range (L i) := fun h => by
      rw [← ModelWithCorners.compl_boundary, hjb] at hx
      exact hx h
    exact ⟨h1, (hjr.le (mem_range_self x)).resolve_left h1⟩
  have hqρ : ∀ x ∈ (𝓡∂ 2).interior B.Page, ∀ t : I, ρ (q (x, t)) = Circle.exp (2 * Real.pi * t) :=
    fun x hx t => angle_turn hH (hjρ x hx).1 (hjρ x hx).2 t
  obtain ⟨hqq, hB, hqs, hqi, hqo, -⟩ := id hq
  have hNo : ∀ i, ((Manifold.Orientation.icc 0 1).prod (Manifold.Orientation.icc 0 1)).Preserves
      B.orientation (N i) := fun i => by
    obtain ⟨hs, hi, hb, hbd⟩ := hNs i
    refine (preserves_or_flip B.orientation hs hb).resolve_right fun hf => ?_
    obtain ⟨⟨k, φ, hφ, hφL⟩, -⟩ := exists_strictMonoOn_and_strictAntiOn hqs hqi hqo hL hqL hqρ
      (hs.comp (contMDiff_id.prodMap BordismB.intervalFlip.contMDiff)) hf fun p => hbd _
    obtain ⟨k', ψ, hψ, hψL⟩ := exists_pageSquare_one hD.isStripSystem i c
    exact not_strictAntiOn (L := L) (j := k) (k := k') (ψ := fun u => ψ (1 - u)) hφ
      (fun u => (hφL u).symm.trans (((hB _ _).2 (.rel _ _ (.boundary _ ((hbd _).2 (Or.inr rfl))
        0 m))).trans ((congrFun hqm _).trans ((congrFun (hN i) _).trans
          (hψL (BordismB.intervalFlip u)))))) fun u _ v _ huv => hψ (sub_lt_sub_left huv 1)
  have hja : ∀ i, j '' (N i '' {p | (p.2 : ℝ) = 1 / 2}) = levelArc (F i) c := fun i => by
    rw [← image_comp, hN, pageSquare_middle]
  have hjb' : ∀ i, j '' (N i '' {p | (p.2 : ℝ) = squareClimb c p.1}) = climbingArc (F i) :=
    fun i => by rw [← image_comp, hN, pageSquare_graph hc]
  have hint : ({q | ρ q = -1} \ ⋃ i, range (L i)) = j '' (𝓡∂ 2).interior B.Page := by
    refine Subset.antisymm (fun y hy => ?_) ?_
    · obtain ⟨x, rfl⟩ := hjr.ge (Or.inr hy.1)
      refine ⟨x, ?_, rfl⟩
      rw [← ModelWithCorners.compl_boundary, hjb]
      exact hy.2
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(hjρ x hx).2, (hjρ x hx).1⟩
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩ := squareClimb_spec hc
  refine ⟨B, D, x, q, fun i => N i '' {p | (p.2 : ℝ) = 1 / 2},
    fun i => N i '' {p | (p.2 : ℝ) = squareClimb c p.1},
    fun i => N i '' {p | (p.2 : ℝ) ∈ uIcc (1 / 2) (squareClimb c p.1)}, p, hq,
    ⟨?_, N, fun _ => squareClimb c, hNd, fun i => ⟨(hNs i).1, (hNs i).2.1, hNo i, (hNs i).2.2.2,
      hf1, hf2, hf3, hf4, ⟨_, hf5, hf6, hf7⟩, rfl, rfl, rfl⟩⟩,
    hD.upperBody_eq.trans (upperHalf_eq hqq.surjective hB hqL hqρ),
    hD.lowerBody_eq.trans (lowerHalf_eq hqq.surjective hB hqL hqρ), fun i => ?_, fun i => ?_, ?_,
    fun i => ?_, hx⟩
  · have hA : (({q | ρ q = -1} \ ⋃ i, range (L i)) \ ⋃ i, levelArc (F i) c) =
        j '' ((𝓡∂ 2).interior B.Page \ ⋃ i, N i '' {p | (p.2 : ℝ) = 1 / 2}) := by
      rw [image_sdiff hje.injective, image_iUnion, hint, iUnion_congr hja]
    exact hD.nonempty_disc.map fun h =>
      (hje.homeomorphImage _).trans ((Homeomorph.setCongr hA.symm).trans h)
  · rw [← turnedBack_eq (K := H Real.pi) hm (H Real.pi).injective fun y => ?_, hqm, hja]
    · exact hD.range_upper i
    · refine (hHa _ _ _).symm.trans (congrArg (fun t => H t (j y)) ?_)
      rw [hm, Set.Icc.coe_zero]
      ring
  · rw [← turned_eq (K := H Real.pi) hm fun y => ?_, hqm, hjb']
    · exact hD.range_lower i
    · refine (hHa _ _ _).symm.trans (congrArg (fun t => H t (j y)) ?_)
      rw [hm, Set.Icc.coe_one]
      ring
  · obtain ⟨y, hy, hyw⟩ := hint.le hD.basepoint_mem.1
    refine ⟨(y, m), ⟨⟨hy, fun h => hD.basepoint_mem.2 ?_⟩, hm⟩, (congrFun hqm y).trans hyw⟩
    obtain ⟨i, z, -, rfl⟩ := mem_iUnion.1 h
    rw [← hyw]
    exact mem_iUnion.2 ⟨i, range_pageSquare_subset hc (F i) ⟨z, (congrFun (hN i) z).symm⟩⟩
  · have hz : ((m : ℝ)) = squareClimb c (crossTime c) := hm.trans ((hf7 _ hf5).2 rfl).symm
    refine ⟨(N i (⟨crossTime c, hf5⟩, m), m), ⟨⟨⟨_, hm, rfl⟩, ⟨_, hz, rfl⟩⟩, hm⟩, ?_⟩
    refine ((congrFun hqm _).trans (congrFun (hN i) _)).trans (Eq.trans ?_ (hp i).symm)
    rw [pageSquare, hm, squareHeight_half]

end StatementNotions.AbstractOpenBook
