/-
Givental's action on the smooth curves.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Facts

/-!
# Givental's action on the smooth curves

Push-forwards from graphs with edges vanish on the smooth curves, so there `RΘ` is the term of
the one graph without edges, `Θ` with `R⁻¹(ψ)` on the legs.

## Main definitions

* `StableMappingClass.Recon.smoothGraph g n h`: the graph without edges.

## Main results

* `StableMappingClass.Recon.eq_smoothGraph`: it is the only numbered graph without edges.
* `StableMappingClass.Recon.IntersectionFacts.eq_of_isPushforward_smoothGraph`: its push-forward.
* `StableMappingClass.Recon.IntersectionFacts.pullback_action`: the restriction of `RΘ`.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- The stable graph with one vertex and no edges. -/
def smoothGraph (g n : ℕ) (h : 2 < 2 * g + n) : StableGraph g n where
  numVertices := 1
  numEdges := 0
  genus _ := g
  endVertex e := e.elim0
  legVertex _ := 0
  numVertices_pos := one_pos
  connected v w := by rw [Subsingleton.elim v w]; exact Relation.EqvGen.refl w
  genus_eq := by simp
  stable v := by simpa [Subsingleton.elim v 0] using h

/-- The slots of the graph without edges are the legs in their order. -/
theorem slots_smoothGraph {g n : ℕ} (h : 2 < 2 * g + n)
    (w : Fin (smoothGraph g n h).numVertices) :
    (smoothGraph g n h).slots w = (List.finRange n).map Sum.inl := by
  obtain rfl : w = ⟨0, one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
  simp [StableGraph.slots, smoothGraph]
  exact List.append_nil _

/-- Its vertex has the valence `n`. -/
theorem valence_smoothGraph {g n : ℕ} (h : 2 < 2 * g + n)
    (w : Fin (smoothGraph g n h).numVertices) : (smoothGraph g n h).valence w = n := by
  rw [StableGraph.valence, slots_smoothGraph]
  simp [smoothGraph]

/-- The slot at a place of its vertex is that leg. -/
theorem slot_smoothGraph {g n : ℕ} (h : 2 < 2 * g + n)
    (w : Fin (smoothGraph g n h).numVertices) (a : Fin ((smoothGraph g n h).valence w)) :
    (smoothGraph g n h).slot w a = Sum.inl (Fin.cast (valence_smoothGraph h w) a) := by
  simp only [StableGraph.slot, List.get_eq_getElem, slots_smoothGraph h w, List.getElem_map,
    List.getElem_finRange]
  rfl

/-- A numbered stable graph without edges is the graph without edges. -/
theorem eq_smoothGraph {g n : ℕ} (h : 2 < 2 * g + n) (Γ : StableGraph g n)
    (hΓ : Γ.numEdges = 0) : Γ = smoothGraph g n h := by
  obtain ⟨Vn, E, gen, ev, lv, hpos, hconn, hgen, hst⟩ := Γ
  simp only at hΓ
  subst hΓ
  have hV : ∀ v w : Fin Vn, v = w := fun v w => by
    induction hconn v w with
    | rel x y hxy => exact hxy.choose.elim0
    | refl x => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain rfl : Vn = 1 := by
    by_contra hne
    simpa using congrArg Fin.val (hV ⟨0, hpos⟩ ⟨1, by omega⟩)
  obtain rfl : gen = fun _ => g := funext fun w => by
    rw [Subsingleton.elim w 0]
    simpa using hgen
  exact StableGraph.ext rfl rfl HEq.rfl (heq_of_eq (funext fun e => e.elim0))
    (heq_of_eq (funext fun _ => Subsingleton.elim _ _))

variable {M : ModuliIntersectionData.{1}}

/-- The push-forward along a map which is the identity of a one-factor product. -/
theorem IntersectionFacts.eq_of_isPushforward_one (H : IntersectionFacts M) {g n : ℕ}
    (h : 2 < 2 * g + n) {ns : Fin 1 → ℕ} (hn : ∀ w, ns w = n) {ι : Type} (s : Fin (ns 0) → ι)
    (s₀ : Fin n → ι) (hs : ∀ a, s a = s₀ (Fin.cast (hn 0) a))
    (ξ : C(∀ w, M.space g (ns w), M.space g n))
    (hξ : ∀ x, HEq (ξ x) (x 0)) (X : ∀ m, (Fin m → ι) → ComplexCohomology (M.space g m))
    {β : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward ξ (M.productIntegral (fun _ : Fin 1 => g) ns) (M.integral g n)
      (ComplexCohomology.pullback ⟨fun x : ∀ w, M.space g (ns w) => x 0, continuous_apply 0⟩
        (X (ns 0) s)) β) :
    β = X n s₀ := by
  obtain rfl : ns = fun _ => n := funext hn
  obtain rfl : s = s₀ := funext hs
  obtain rfl : ξ = ⟨fun x => x 0, continuous_apply 0⟩ :=
    ContinuousMap.ext fun x => eq_of_heq (hξ x)
  refine sub_eq_zero.1 (H.eq_zero_of_integral_mul g n h _ fun y => ?_)
  have key := H.integrates 1 (fun _ => g) (fun _ => n) fun _ => X n s * y
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_singleton, Fin.prod_univ_one, map_mul] at key
  rw [sub_mul, map_sub, hβ y, key, sub_self]

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {η : LinearMap.BilinForm ℂ V} {hη : η.Nondegenerate} {R : RMatrix η} {Θ Ω : M.ClassFamily V}

/-- **The push-forward from the graph without edges** is `Θ` with `R⁻¹(ψ)` on the legs. -/
theorem IntersectionFacts.eq_of_isPushforward_smoothGraph (H : IntersectionFacts M) {g n : ℕ}
    (h : 2 < 2 * g + n) (v : Fin n → V) {β : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward (M.glueGraph (smoothGraph g n h))
      (M.productIntegral (smoothGraph g n h).genus (smoothGraph g n h).valence) (M.integral g n)
      (M.graphTerm hη R (Module.finBasis ℂ V) Θ (smoothGraph g n h) v) β) :
    β = ∑ k : Fin n → Fin (3 * g + n - 2),
      Θ g n (fun a => R.invCoeff (k a) (v a)) * psiProduct M fun a => (k a : ℕ) := by
  let w₀ : Fin (smoothGraph g n h).numVertices := ⟨0, one_pos⟩
  let X : ∀ m, (Fin m → (smoothGraph g n h).Slot) → ComplexCohomology (M.space g m) :=
    fun m s => ∑ k : (smoothGraph g n h).Slot → Fin (3 * g + n - 2),
      Θ g m (fun a => Sum.elim (fun l => R.invCoeff (k (.inl l)) (v l)) (fun _ => 0) (s a)) *
        psiProduct M fun a => (k (s a) : ℕ)
  have hterm : M.graphTerm hη R (Module.finBasis ℂ V) Θ (smoothGraph g n h) v =
      ComplexCohomology.pullback
        ⟨fun x : ∀ w, M.space ((smoothGraph g n h).genus w) ((smoothGraph g n h).valence w) => x w₀,
          continuous_apply w₀⟩ (X _ ((smoothGraph g n h).slot w₀)) := by
    refine Eq.trans ?_ (map_sum (ComplexCohomology.pullback _) _ _).symm
    rw [graphTerm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_eq_single fun p => Fin.elim0 (show Fin 0 from p.1)]
    · rw [show (∏ e : Fin (smoothGraph g n h).numEdges, _ : ℂ) = 1 from
        Finset.prod_eq_one fun e _ => Fin.elim0 (show Fin 0 from e), one_smul]
      show (List.ofFn fun w : Fin 1 => _).prod = _
      rw [List.ofFn_succ, List.ofFn_zero, List.prod_singleton]
      refine congrArg _ (congrArg₂ (· * ·) (congrArg _ (funext fun a => ?_)) rfl)
      refine Eq.trans (congrArg _ (slot_smoothGraph h w₀ a)) ?_
      exact (congrArg (Sum.elim (fun l => R.invCoeff (k (.inl l)) (v l)) fun _ => 0)
        (slot_smoothGraph h w₀ a)).symm
    · intro i hi
      exact absurd (funext fun p => Fin.elim0 (show Fin 0 from p.1)) hi
  have key := hβ
  rw [hterm] at key
  have e := H.eq_of_isPushforward_one (ns := (smoothGraph g n h).valence) h (valence_smoothGraph h)
    ((smoothGraph g n h).slot w₀)
    Sum.inl (slot_smoothGraph h w₀) (M.glueGraph (smoothGraph g n h))
    (fun x => H.glueGraph_of_noEdge g n (smoothGraph g n h) rfl x) X key
  refine e.trans ?_
  exact Fintype.sum_equiv
    ⟨fun k a => k (Sum.inl a), fun k => Sum.elim k fun p => Fin.elim0 (show Fin 0 from p.1),
      fun k => funext fun s => by
        rcases s with a | p
        · rfl
        · exact Fin.elim0 (show Fin 0 from p.1),
      fun _ => rfl⟩ _ _ fun _ => rfl

/-- **`RΘ` on the smooth curves.** -/
theorem IntersectionFacts.pullback_action (H : IntersectionFacts M)
    (hΩ : M.IsRMatrixAction hη R Θ Ω) {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) :
    ComplexCohomology.pullback (smoothInclusion M g n) (Ω g n v) =
      ComplexCohomology.pullback (smoothInclusion M g n)
        (∑ k : Fin n → Fin (3 * g + n - 2),
          Θ g n (fun a => R.invCoeff (k a) (v a)) * psiProduct M fun a => (k a : ℕ)) := by
  obtain ⟨β, hβ, hv⟩ := hΩ g n h v _ (Module.finBasis ℂ V)
  rw [hv, map_sum, Finset.sum_eq_single (smoothGraph g n h)]
  rotate_left
  · intro Γ _ hΓ
    rw [map_smul, H.pullback_smoothInclusion_eq_zero g n Γ
      (fun hE => hΓ (eq_smoothGraph h Γ hE)) _ _ (hβ Γ), smul_zero]
  · simp
  have hw : (smoothGraph g n h).weight = 1 := by simp [StableGraph.weight, smoothGraph]
  rw [hw, Rat.cast_one, one_smul]
  exact congrArg _ (H.eq_of_isPushforward_smoothGraph h v (hβ (smoothGraph g n h)))

end StableMappingClass.Recon
