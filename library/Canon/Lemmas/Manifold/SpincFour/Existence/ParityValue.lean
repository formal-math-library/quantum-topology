/-
The integral that gives the parity of the product of the sign with a torsion class.
-/
import Canon.Lemmas.Manifold.SpincFour.Existence.NerveEvaluation
import Mathlib.Data.ZMod.Basic

/-!
# The parity of a product as an integral

Over a cover by small sets let `n` be an integral cocycle with the parity of a mod two cocycle
`ε` on a region `W`, and `x₂` an integral cocycle of the class of `x` that vanishes at the points
outside a part of `W`.  The product `n ∪ x₂` is then a top cocycle on the nerve, its value on a
small fundamental cycle is the integral of the wedge of the two forms, and modulo two it is the
value of `ε ∪ x`.

## Main results

* `CechDeRham.coboundary_mul_two`: the coboundary of a product of two two-cochains.
* `CechDeRham.Retract.exists_parity_value`: the integral and its parity.
-/

open Set Metric AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace CechDeRham

/-- The coboundary of a two-cochain on a quadruple. -/
theorem coboundary_four {X R : Type*} [CommRing R] (f : (Fin 3 → X) → R) (p q r s : X) :
    coboundary f ![p, q, r, s] =
      f ![q, r, s] - f ![p, r, s] + f ![p, q, s] - f ![p, q, r] := by
  refine (Fin.sum_univ_four _).trans ?_
  rw [show Fin.removeNth (0 : Fin 4) ![p, q, r, s] = ![q, r, s] by funext i; fin_cases i <;> rfl,
    show Fin.removeNth (1 : Fin 4) ![p, q, r, s] = ![p, r, s] by funext i; fin_cases i <;> rfl,
    show Fin.removeNth (2 : Fin 4) ![p, q, r, s] = ![p, q, s] by funext i; fin_cases i <;> rfl,
    show Fin.removeNth (3 : Fin 4) ![p, q, r, s] = ![p, q, r] by funext i; fin_cases i <;> rfl]
  simp [pow_succ]
  ring

/-- The coboundary of a product of two two-cochains pulled back by two maps. -/
theorem coboundary_mul_two {X Y Z R : Type*} [CommRing R] (c : (Fin 3 → Y) → R)
    (e : (Fin 3 → Z) → R) (a : X → Y) (b : X → Z) (v : Fin 6 → X) :
    coboundary (fun w : Fin 5 → X =>
        c ![a (w 0), a (w 1), a (w 2)] * e ![b (w 2), b (w 3), b (w 4)]) v =
      coboundary c ![a (v 0), a (v 1), a (v 2), a (v 3)] * e ![b (v 3), b (v 4), b (v 5)] +
        c ![a (v 0), a (v 1), a (v 2)] *
          coboundary e ![b (v 2), b (v 3), b (v 4), b (v 5)] := by
  have c6 : ∀ f : (Fin 5 → X) → R, coboundary f v = f ![v 1, v 2, v 3, v 4, v 5] -
      f ![v 0, v 2, v 3, v 4, v 5] + f ![v 0, v 1, v 3, v 4, v 5] -
      f ![v 0, v 1, v 2, v 4, v 5] + f ![v 0, v 1, v 2, v 3, v 5] -
      f ![v 0, v 1, v 2, v 3, v 4] := fun f => by
    refine (Fin.sum_univ_six _).trans ?_
    rw [show Fin.removeNth (0 : Fin 6) v = ![v 1, v 2, v 3, v 4, v 5] by
        funext i; fin_cases i <;> rfl,
      show Fin.removeNth (1 : Fin 6) v = ![v 0, v 2, v 3, v 4, v 5] by
        funext i; fin_cases i <;> rfl,
      show Fin.removeNth (2 : Fin 6) v = ![v 0, v 1, v 3, v 4, v 5] by
        funext i; fin_cases i <;> rfl,
      show Fin.removeNth (3 : Fin 6) v = ![v 0, v 1, v 2, v 4, v 5] by
        funext i; fin_cases i <;> rfl,
      show Fin.removeNth (4 : Fin 6) v = ![v 0, v 1, v 2, v 3, v 5] by
        funext i; fin_cases i <;> rfl,
      show Fin.removeNth (5 : Fin 6) v = ![v 0, v 1, v 2, v 3, v 4] by
        funext i; fin_cases i <;> rfl]
    simp [pow_succ]
    ring
  rw [c6, coboundary_four, coboundary_four]
  simp
  ring

namespace Retract

open Manifold

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]

/-- **The parity as an integral.**  Let `n` be an integral cocycle over `W` with the parity of `ε`
and `x₂` one cohomologous to `x` which vanishes at the points outside `K ⊆ W`, on a partition with
small supports.  On fine fundamental cycles the integral of the wedge of their forms is an
integer, congruent modulo two to the value of `ε ∪ x`. -/
theorem exists_parity_value (R : Retract 4 M) (o : Manifold.Orientation (𝓡 4) M) {δ : ℝ}
    (hδ : 0 < δ) {ε : (Fin 3 → M) → ZMod 2} (hε : ∀ v, R.Near δ v → coboundary ε v = 0)
    {x : (Fin 3 → M) → ℤ} (hx : ∀ v, R.Near δ v → coboundary x v = 0)
    {ι : Type*} [Fintype ι] {B : ι → Set M} {pt q : ι → M} {σ : ι → M → ℝ}
    (hσ : IsPartition (𝓡 4) σ) (hσB : ∀ i, tsupport (σ i) ⊆ B i)
    (hB : ∀ i, ∀ y ∈ B i,
      dist (R.emb y) (R.emb (pt i)) < δ / 8 ∧ dist (R.emb y) (R.emb (q i)) < δ / 8)
    {W K : Set M} (hKW : K ⊆ W) {n x₂ : (Fin 3 → ι) → ℤ}
    (hpar : ∀ (v : Fin 3 → ι) (p : M), p ∈ W → (∀ i, p ∈ B (v i)) →
      (n v : ZMod 2) = ε (pt ∘ v))
    (hn : ∀ (v : Fin 4 → ι) (p : M), p ∈ W → (∀ i, p ∈ B (v i)) → coboundary n v = 0)
    (hx₂ : ∀ (v : Fin 4 → ι) (p : M), (∀ i, p ∈ B (v i)) → coboundary x₂ v = 0)
    {h : (Fin 2 → ι) → ℤ}
    (hclass : ∀ (v : Fin 3 → ι) (p : M), (∀ i, p ∈ B (v i)) →
      x₂ v = x (q ∘ v) + coboundary h v)
    (hoff : ∀ (v : Fin 3 → ι) (p : M), (∀ i, p ∈ B (v i)) → p ∉ K → x₂ v = 0) :
    ∃ η, 0 < η ∧ ∀ z : singularChain M 4, IsFundamentalCycle o z →
      (∀ τ ∈ z.support, R.IsSmallSimplex η τ) →
        ∃ N : ℤ, integral (𝓡 4) o (wedgeForms (cochainForm (𝓡 4) σ 2 fun v => (n v : ℝ))
            (cochainForm (𝓡 4) σ 2 fun v => (x₂ v : ℝ))) = N ∧
          (N : ZMod 2) = Finsupp.linearCombination ℤ
            (toSingular (k := 4) (cupTwo ε fun v => (x v : ZMod 2))) z := by
  classical
  have hP := hσ.mul (𝓡 4)
  set Φ : (Fin 5 → ι × ι) → ℤ := fun v =>
    n ![(v 0).1, (v 1).1, (v 2).1] * x₂ ![(v 2).2, (v 3).2, (v 4).2] with hΦ
  have hΦc : ∀ v : Fin 6 → ι × ι,
      (∃ y, ∀ i, y ∈ tsupport fun p => σ (v i).1 p * σ (v i).2 p) → coboundary Φ v = 0 := by
    rintro v ⟨y, hy⟩
    have h1 : ∀ i, y ∈ B (v i).1 := fun i => hσB _ (mem_tsupport_of_mul (hy i)).1
    have h2 : ∀ i, y ∈ B (v i).2 := fun i => hσB _ (mem_tsupport_of_mul (hy i)).2
    rw [hΦ, coboundary_mul_two n x₂ Prod.fst Prod.snd v,
      hx₂ ![(v 2).2, (v 3).2, (v 4).2, (v 5).2] y fun i => by fin_cases i <;> exact h2 _,
      mul_zero, add_zero]
    by_cases hyK : y ∈ K
    · rw [hn ![(v 0).1, (v 1).1, (v 2).1, (v 3).1] y (hKW hyK)
        fun i => by fin_cases i <;> exact h1 _, zero_mul]
    · rw [hoff ![(v 3).2, (v 4).2, (v 5).2] y (fun i => by fin_cases i <;> exact h2 _) hyK,
        mul_zero]
  obtain ⟨η₀, hη₀, u, hself, hcommon, hint⟩ := exists_integral_cochainForm_eq (m := 3) R o hP Φ hΦc
  set η := min η₀ (δ / 8) with hη
  have hηδ : η ≤ δ / 8 := min_le_right _ _
  have hηpos : 0 < η := lt_min hη₀ (by linarith)
  refine ⟨η, hηpos, fun z hz hzs =>
    ⟨Finsupp.linearCombination ℤ (toSingular (k := 4) fun v => Φ (u ∘ v)) z, ?_, ?_⟩⟩
  · rw [← hint z hz fun τ hτ => (hzs τ hτ).mono (min_le_left _ _)]
    have he : ∀ y, ∀ v : Fin 4 → ι, (∀ i, y ∈ tsupport (σ (v i))) →
        coboundary (fun w => (x₂ w : ℝ)) v = 0 := fun y v hv => by
      refine (map_coboundary (Int.castRingHom ℝ) x₂ v).symm.trans ?_
      rw [hx₂ v y fun i => hσB _ (hv i), map_zero]
    rw [← cochainForm_mul_cup hσ (fun v => (n v : ℝ)) (fun v => (x₂ v : ℝ)) he]
    exact congrArg (fun c => integral (𝓡 4) o (cochainForm (𝓡 4) _ 4 c))
      (funext fun v => (Int.cast_mul _ _).symm)
  -- modulo two
  set f : M → ι := fun p => (u p).1 with hf
  set g : M → ι := fun p => (u p).2 with hg
  have hpt : ∀ {k : ℕ} (v : Fin k → M), R.Near η v →
      ∃ y, ∀ i, y ∈ B (f (v i)) ∧ y ∈ B (g (v i)) := fun {k} v hv => by
    obtain ⟨y, hy⟩ := hcommon k v (hv.mono (min_le_left _ _))
    exact ⟨y, fun i => ⟨hσB _ (mem_tsupport_of_mul (hy i)).1, hσB _ (mem_tsupport_of_mul (hy i)).2⟩⟩
  have hown : ∀ p, p ∈ B (f p) ∧ p ∈ B (g p) := fun p =>
    ⟨hσB _ (mem_tsupport_of_mul (hself p)).1, hσB _ (mem_tsupport_of_mul (hself p)).2⟩
  have hmove : ∀ (G : M → M), (∀ p, dist (R.emb p) (R.emb (G p)) < δ / 8) →
      ∀ {k l : ℕ} (v : Fin k → M), R.Near η v → ∀ w : Fin l → M,
        (∀ i, ∃ j, w i = v j ∨ w i = G (v j)) → R.Near δ w := by
    intro G hG k l v hv w hw i i'
    have hd : ∀ i, ∃ j, dist (R.emb (w i)) (R.emb (v j)) < δ / 8 := fun i => by
      obtain ⟨j, hj | hj⟩ := hw i
      · exact ⟨j, by rw [hj, dist_self]; linarith⟩
      · exact ⟨j, by rw [hj, dist_comm]; exact hG _⟩
    obtain ⟨j, hj⟩ := hd i
    obtain ⟨j', hj'⟩ := hd i'
    calc dist (R.emb (w i)) (R.emb (w i'))
        ≤ dist (R.emb (w i)) (R.emb (v j)) + dist (R.emb (v j)) (R.emb (v j')) +
            dist (R.emb (v j')) (R.emb (w i')) := dist_triangle4 _ _ _ _
      _ < δ := by
        rw [dist_comm (R.emb (v j'))]
        linarith [hv j j']
  set xc : (Fin 3 → M) → ZMod 2 := fun v => (x v : ZMod 2) with hxc
  have hxcc : ∀ v, R.Near δ v → coboundary xc v = 0 := fun v hv =>
    (map_coboundary (Int.castRingHom (ZMod 2)) x v).symm.trans (by rw [hx v hv, map_zero])
  set a : (Fin 3 → M) → ZMod 2 := fun v => ε ((pt ∘ f) ∘ v) with ha
  set b : (Fin 3 → M) → ZMod 2 := fun v => (x₂ (g ∘ v) : ZMod 2) with hb
  have hGa : ∀ p, dist (R.emb p) (R.emb ((pt ∘ f) p)) < δ / 8 := fun p => (hB _ p (hown p).1).1
  have hGb : ∀ p, dist (R.emb p) (R.emb ((q ∘ g) p)) < δ / 8 := fun p => (hB _ p (hown p).2).2
  have hac : ∀ v, R.Near η v → coboundary a v = 0 := fun v hv => by
    rw [ha, coboundary_comp]
    exact hε _ (hmove _ hGa v hv _ fun i => ⟨i, Or.inr rfl⟩)
  have hbc : ∀ v, R.Near η v → coboundary b v = 0 := fun v hv => by
    obtain ⟨y, hy⟩ := hpt v hv
    refine (map_coboundary (Int.castRingHom (ZMod 2)) (fun w => x₂ (g ∘ w)) v).symm.trans ?_
    rw [coboundary_comp, hx₂ (g ∘ v) y fun i => (hy i).2, map_zero]
  have hεη : ∀ v, R.Near η v → coboundary ε v = 0 := fun v hv => hε v (hv.mono (by linarith))
  have hxη : ∀ v, R.Near η v → coboundary xc v = 0 := fun v hv => hxcc v (hv.mono (by linarith))
  have haε : ∀ v, R.Near η v → (a - ε) v = coboundary (prism id (pt ∘ f) 2 ε) v := fun v hv => by
    have h0 : prism id (pt ∘ f) (2 + 1) (coboundary ε) v = 0 :=
      prism_eq_zero _ _ fun w hw => hε w (hmove _ hGa v hv w hw)
    have hp := coboundary_prism id (pt ∘ f) ε v
    rw [h0, add_zero] at hp
    exact hp.symm
  have hbx : ∀ v, R.Near η v → (b - xc) v = coboundary
      (prism id (q ∘ g) 2 xc + fun w => (h (g ∘ w) : ZMod 2)) v := fun v hv => by
    obtain ⟨y, hy⟩ := hpt v hv
    have h0 : prism id (q ∘ g) (2 + 1) (coboundary xc) v = 0 :=
      prism_eq_zero _ _ fun w hw => hxcc w (hmove _ hGb v hv w hw)
    have hp := coboundary_prism id (q ∘ g) xc v
    rw [h0, add_zero] at hp
    have hh : coboundary (fun w => (h (g ∘ w) : ZMod 2)) v = ((coboundary h (g ∘ v) : ℤ) : ZMod 2) :=
      ((map_coboundary (Int.castRingHom (ZMod 2)) (fun w => h (g ∘ w)) v).symm.trans (by
        rw [coboundary_comp]; rfl))
    rw [coboundary_add, Pi.add_apply, hp, hh, Pi.sub_apply, hb]
    simp only [hclass (g ∘ v) y fun i => (hy i).2, Int.cast_add, hxc]
    rw [Function.id_comp, Function.comp_assoc]
    abel
  obtain ⟨ea, hea, hea'⟩ := R.exists_cocycle_eq_toSingular hηpos a hac
  obtain ⟨eb, heb, heb'⟩ := R.exists_cocycle_eq_toSingular hηpos b hbc
  obtain ⟨eε, heε, heε'⟩ := R.exists_cocycle_eq_toSingular hηpos ε hεη
  obtain ⟨ex, hex, hex'⟩ := R.exists_cocycle_eq_toSingular hηpos xc hxη
  have hdA := R.mem_coboundaries_of_eq_coboundary (k := 1) hηpos haε (Submodule.sub_mem _ hea heε)
    fun τ hτ => by rw [Pi.sub_apply, hea' τ hτ, heε' τ hτ]; rfl
  have hdB := R.mem_coboundaries_of_eq_coboundary (k := 1) hηpos hbx (Submodule.sub_mem _ heb hex)
    fun τ hτ => by rw [Pi.sub_apply, heb' τ hτ, hex' τ hτ]; rfl
  have hz0 := IsFundamentalCycle.boundary_eq_zero hz
  set μm := LinearMap.mul (ZMod 2) (ZMod 2)
  have hdiff : cochainCup μm 2 2 ea eb - cochainCup μm 2 2 eε ex ∈
      singularCoboundariesB (ZMod 2) M (ZMod 2) 4 := by
    rw [show cochainCup μm 2 2 ea eb - cochainCup μm 2 2 eε ex =
      cochainCup μm 2 2 (ea - eε) eb + cochainCup μm 2 2 eε (eb - ex) by
      rw [map_sub, LinearMap.sub_apply, map_sub]; abel]
    exact Submodule.add_mem _ (cochainCup_mem_singularCoboundaries_left _ hdA heb)
      (cochainCup_mem_singularCoboundaries_right _ heε hdB)
  obtain ⟨ζ, hζ⟩ := mem_singularCoboundaries_succ_iff.1 hdiff
  have heq : Finsupp.linearCombination ℤ (cochainCup μm 2 2 ea eb) z =
      Finsupp.linearCombination ℤ (cochainCup μm 2 2 eε ex) z := by
    rw [← sub_eq_zero, ← linearCombination_sub_fun, ← hζ, linearCombination_singularCoboundary_eq,
      hz0, map_zero]
  rw [← R.linearCombination_cupTwo heε' hex' hzs, ← heq, R.linearCombination_cupTwo hea' heb' hzs]
  refine (linearCombination_comp_addMonoidHom (Int.castAddHom (ZMod 2)) _ z).symm.trans ?_
  refine R.linearCombination_congr_small (fun τ hτ => ?_) hzs
  set v : Fin 5 → M := fun i => SingularSimplex.toMap τ (stdSimplex.vertex i) with hv
  obtain ⟨y, hy⟩ := hpt v hτ.near
  show ((Φ (u ∘ v) : ℤ) : ZMod 2) = cupTwo a b v
  simp only [hΦ, cupTwo, ha, hb, comp_vec_three, Function.comp_apply, Int.cast_mul]
  by_cases hyK : y ∈ K
  · rw [hpar ![(u (v 0)).1, (u (v 1)).1, (u (v 2)).1] y (hKW hyK)
      fun i => by fin_cases i <;> exact (hy _).1]
    simp only [hf, hg, comp_vec_three]
  · rw [hoff ![(u (v 2)).2, (u (v 3)).2, (u (v 4)).2] y (fun i => by fin_cases i <;> exact (hy _).2)
      hyK]
    simp only [Int.cast_zero, mul_zero]

end Retract

end CechDeRham
