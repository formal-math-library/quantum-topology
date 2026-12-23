/-
The form of a trivalent graph does not depend on the names of the slots.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Faces.BracketTensor
import Canon.Lemmas.Manifold.FormExt

/-!
# The names of the slots of a trivalent graph

A graph with named slots is renamed by a permutation of the three slots at each vertex.  Both the
structure constants at the vertices and the orientation of the space of configurations change by
the sign of the permutation, so the form of the graph stays.

* `StatementNotions.AxelrodSinger.prod_tailSlots_rename`: a product over the edges.
* `StatementNotions.AxelrodSinger.graphForm_rename`: the form of the graph.
-/

open Module Gauge Jacobi.Diagram
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {m : ℕ} {D D' : Jacobi.Diagram (Fin m) Empty}

theorem slotPair_slotPair (D : Jacobi.Diagram (Fin m) Empty) (h : Fin m × Fin 3) :
    D.slotPair (D.slotPair h) = h := by
  simp [slotPair, D.pair_pair]

theorem slotPair_ne (D : Jacobi.Diagram (Fin m) Empty) (h : Fin m × Fin 3) :
    D.slotPair h ≠ h := fun e => by
  refine D.pair_ne (Sum.inl h) ?_
  have := congrArg (Equiv.sumEmpty (Fin m × Fin 3) Empty).symm e
  simpa [slotPair] using this

theorem mem_tailSlots (D : Jacobi.Diagram (Fin m) Empty) (h : Fin m × Fin 3) :
    h ∈ D.tailSlots ↔ toLex h < toLex (D.slotPair h) := by
  simp [tailSlots]

theorem slotPair_mem_tailSlots (D : Jacobi.Diagram (Fin m) Empty) (h : Fin m × Fin 3) :
    D.slotPair h ∈ D.tailSlots ↔ h ∉ D.tailSlots := by
  rw [mem_tailSlots, mem_tailSlots, slotPair_slotPair, not_lt]
  exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle fun e => slotPair_ne D h (toLex.injective e)⟩

/-- A product over the edges stays when the slots at each vertex are renamed, provided that its
factor at an edge from a vertex to itself does not depend on the direction of the edge. -/
theorem prod_tailSlots_rename {e : Equiv.Perm (Fin m × Fin 3)} (he : ∀ h, (e h).1 = h.1)
    (hD : ∀ h, D'.slotPair (e h) = e (D.slotPair h)) {f : Fin m × Fin 3 → ℝ}
    (hf : ∀ h, (D.slotPair h).1 = h.1 → f (D.slotPair h) = f h) :
    ∏ h ∈ D'.tailSlots, f (e.symm h) = ∏ h ∈ D.tailSlots, f h := by
  classical
  have hne : ∀ h ∈ D.tailSlots, e h ∉ D'.tailSlots → (D.slotPair h).1 = h.1 := by
    intro h hh hn
    by_contra hv
    rw [mem_tailSlots, Prod.Lex.toLex_lt_toLex] at hh
    rw [mem_tailSlots, hD, Prod.Lex.toLex_lt_toLex, he, he] at hn
    exact hn (Or.inl (hh.resolve_right fun h' => hv h'.1.symm))
  symm
  refine Finset.prod_bij (fun h _ => if e h ∈ D'.tailSlots then e h else e (D.slotPair h))
    (fun h _ => ?_) (fun h hh k hk hhk => ?_) (fun k hk => ?_) fun h hh => ?_
  · split_ifs with hm
    · exact hm
    · rwa [← hD, slotPair_mem_tailSlots]
  · split_ifs at hhk with h1 h2 h2
    · exact e.injective hhk
    · rw [e.injective hhk, slotPair_mem_tailSlots] at hh
      exact absurd hk hh
    · rw [← e.injective hhk, slotPair_mem_tailSlots] at hk
      exact absurd hh hk
    · exact D.slotPair.injective (e.injective hhk)
  · by_cases hm : e.symm k ∈ D.tailSlots
    · exact ⟨e.symm k, hm, by simp [hk]⟩
    · have hk' : D'.slotPair k = e (D.slotPair (e.symm k)) := by rw [← hD, e.apply_symm_apply]
      refine ⟨D.slotPair (e.symm k), (slotPair_mem_tailSlots D _).2 hm, ?_⟩
      rw [if_neg, slotPair_slotPair, e.apply_symm_apply]
      rw [← hk', slotPair_mem_tailSlots]
      exact not_not.2 hk
  · split_ifs with hm
    · rw [e.symm_apply_apply]
    · rw [e.symm_apply_apply, hf h (hne h hh hm)]

theorem card_tailSlots_rename {e : Equiv.Perm (Fin m × Fin 3)} (he : ∀ h, (e h).1 = h.1)
    (hD : ∀ h, D'.slotPair (e h) = e (D.slotPair h)) :
    D'.tailSlots.card = D.tailSlots.card := by
  have h := prod_tailSlots_rename he hD (f := fun _ => 2) fun _ _ => rfl
  simp only [Finset.prod_const] at h
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast h)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M}
  {B : LinearMap.BilinForm ℝ E} {b : Basis (Fin (finrank ℝ E)) ℝ E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)} {q : M → P.E}

/-- Structure constants that are cyclic change by the sign under a permutation of the three
indices. -/
theorem structureConstant_perm (hcyc : ∀ i j k, structureConstant I (G := G) B b i j k =
    structureConstant I (G := G) B b j k i) (σ : Equiv.Perm (Fin 3))
    (c : Fin 3 → Fin (finrank ℝ E)) :
    structureConstant I (G := G) B b (c (σ 0)) (c (σ 1)) (c (σ 2)) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * structureConstant I (G := G) B b (c 0) (c 1) (c 2) := by
  have hanti : ∀ p k l, structureConstant I (G := G) B b p k l =
      -structureConstant I (G := G) B b p l k := fun p k l => by
    rw [structureConstant_eq, structureConstant_eq,
      (modelBracket_linear I G (b k) (b k) (b l) 1).2.2.2.2, map_neg]
  induction σ using Equiv.Perm.swap_induction_on generalizing c with
  | one => simp
  | swap_mul f x y hxy ih =>
    have h := ih (c ∘ Equiv.swap x y)
    simp only [Function.comp_apply] at h
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, h, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hxy]
    have hs : structureConstant I (G := G) B b (c (Equiv.swap x y 0)) (c (Equiv.swap x y 1))
        (c (Equiv.swap x y 2)) = -structureConstant I (G := G) B b (c 0) (c 1) (c 2) := by
      have h01 := (hcyc (c 1) (c 0) (c 2)).trans (hanti _ _ _) |>.trans
        (congrArg Neg.neg (rfl : structureConstant I (G := G) B b (c 0) (c 1) (c 2) = _))
      have h12 := hanti (c 0) (c 2) (c 1)
      have h02 := (hanti (c 2) (c 1) (c 0)).trans (congrArg Neg.neg (hcyc (c 2) (c 0) (c 1)))
      fin_cases x <;> fin_cases y <;> simp at hxy <;>
        simp [Equiv.swap_apply_def, h01, h12, h02]
    rw [hs]
    push_cast
    ring

omit [IsManifold (𝓡 3) ∞ M] in
/-- The form of a graph does not depend on the names of the slots at the vertices, for a kernel
antisymmetric in its indices at one point. -/
theorem graphForm_rename (hcyc : ∀ i j k, structureConstant I (G := G) B b i j k =
    structureConstant I (G := G) B b j k i)
    (hL : ∀ (y : M) (v w : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      L (q y) (q y) ![(v, v), (w, w)] ζ ξ = -L (q y) (q y) ![(v, v), (w, w)] ξ ζ)
    (σ : Fin m → Equiv.Perm (Fin 3))
    (hD : ∀ h, D'.slotPair (Equiv.prodCongrRight σ h) = Equiv.prodCongrRight σ (D.slotPair h))
    (x : Fin m → M) (w : Fin m × Fin 3 → Fin m → EuclideanSpace ℝ (Fin 3)) :
    graphForm I D' B b L q x w = graphForm I D B b L q x w := by
  set e : Equiv.Perm (Fin m × Fin 3) := Equiv.prodCongrRight σ with hedef
  have he : ∀ h, (e h).1 = h.1 := fun h => rfl
  unfold graphForm
  refine (Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl _)) _).symm.trans
    (Finset.sum_congr rfl fun c _ => ?_)
  have h1 : ∏ v : Fin m, structureConstant I (G := G) B b
      (Equiv.arrowCongr e (Equiv.refl _) c (v, 0)) (Equiv.arrowCongr e (Equiv.refl _) c (v, 1))
      (Equiv.arrowCongr e (Equiv.refl _) c (v, 2)) = ((Equiv.Perm.sign e : ℤ) : ℝ) *
        ∏ v : Fin m, structureConstant I (G := G) B b (c (v, 0)) (c (v, 1)) (c (v, 2)) := by
    rw [hedef, Equiv.Perm.sign_prodCongrRight]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have := structureConstant_perm hcyc (σ v).symm fun i => c (v, i)
    rwa [Equiv.Perm.sign_symm] at this
  have h2 : D'.edgeWedge (fun h => kernelComponent L q
        (b (Equiv.arrowCongr e (Equiv.refl _) c h))
        (b (Equiv.arrowCongr e (Equiv.refl _) c (D'.slotPair h)))) x w =
      ((Equiv.Perm.sign e : ℤ) : ℝ) * D.edgeWedge
        (fun h => kernelComponent L q (b (c h)) (b (c (D.slotPair h)))) x w := by
    let F : Equiv.Perm (Fin m × Fin 3) → Fin m × Fin 3 → ℝ := fun τ h =>
      L (q (x h.1)) (q (x (D.slotPair h).1))
        ![(w (τ h) h.1, w (τ h) (D.slotPair h).1),
          (w (τ (D.slotPair h)) h.1, w (τ (D.slotPair h)) (D.slotPair h).1)]
        (b (c h)) (b (c (D.slotPair h)))
    have hF : ∀ τ h, (D.slotPair h).1 = h.1 → F τ (D.slotPair h) = F τ h := fun τ h hv => by
      simp only [F, slotPair_slotPair, hv]
      have hsw := ContinuousAlternatingMap.vec2_eq_neg_swap (V := E →L[ℝ] E →L[ℝ] ℝ)
        (L (q (x h.1)) (q (x h.1)))
        (w (τ h) h.1, w (τ h) h.1) (w (τ (D.slotPair h)) h.1, w (τ (D.slotPair h)) h.1)
      rw [hL, hsw]
      simp
    have key : ∀ τ : Equiv.Perm (Fin m × Fin 3), ∏ h ∈ D'.tailSlots,
        L (q (x h.1)) (q (x (D'.slotPair h).1))
          ![(w (τ h) h.1, w (τ h) (D'.slotPair h).1),
            (w (τ (D'.slotPair h)) h.1, w (τ (D'.slotPair h)) (D'.slotPair h).1)]
          (b (Equiv.arrowCongr e (Equiv.refl _) c h))
          (b (Equiv.arrowCongr e (Equiv.refl _) c (D'.slotPair h))) =
        ∏ h ∈ D.tailSlots, F (τ * e) h := by
      intro τ
      refine (Finset.prod_congr rfl fun h _ => ?_).trans
        (prod_tailSlots_rename he hD (hF (τ * e)))
      obtain ⟨k, rfl⟩ := e.surjective h
      rw [hD]
      simp only [F, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply,
        Equiv.coe_refl, id, Equiv.Perm.coe_mul, he]
    unfold edgeWedge
    rw [card_tailSlots_rename he hD, mul_left_comm, Finset.mul_sum _ _ ((Equiv.Perm.sign e : ℤ) : ℝ)]
    refine congrArg (HMul.hMul _) (Fintype.sum_equiv (Equiv.mulRight e) _ _ fun τ => ?_)
    refine (congrArg (HMul.hMul _) (key τ)).trans ?_
    refine Eq.trans ?_ (mul_assoc _ _ _)
    refine congrArg (· * ∏ h ∈ D.tailSlots, F (τ * e) h) ?_
    rw [Equiv.coe_mulRight, Equiv.Perm.sign_mul, mul_comm, ← Int.cast_mul, ← Units.val_mul, mul_assoc,
      Int.units_mul_self, mul_one]
  rw [h1, h2]
  have hs : ((Equiv.Perm.sign e : ℤ) : ℝ) * ((Equiv.Perm.sign e : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  linear_combination (∏ v : Fin m, structureConstant I (G := G) B b (c (v, 0)) (c (v, 1))
    (c (v, 2))) * D.edgeWedge (fun h => kernelComponent L q (b (c h)) (b (c (D.slotPair h)))) x w *
      hs

/-- The integral of a graph does not depend on the names of the slots at the vertices. -/
theorem isGraphIntegral_rename [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {r : ℝ} (h : IsGraphIntegral I o D B L r) (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction I G B)
    (hL : ∀ (p : P.E) (v w : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      L p p ![(v, v), (w, w)] ζ ξ = -L p p ![(v, v), (w, w)] ξ ζ)
    (σ : Fin m → Equiv.Perm (Fin 3))
    (hD : ∀ h, D'.slotPair (Equiv.prodCongrRight σ h) = Equiv.prodCongrRight σ (D.slotPair h)) :
    IsGraphIntegral I o D' B L r := by
  refine ⟨h.1, fun b hb q hq => ?_⟩
  have := h.2 b hb q hq
  have hcyc := (Gauge.AxelrodSinger.isBracketTensor_structureConstant hB hinv hb).cycle
  simpa only [graphForm_rename hcyc (fun y => hL (q y)) σ hD] using this

end StatementNotions.AxelrodSinger

end
