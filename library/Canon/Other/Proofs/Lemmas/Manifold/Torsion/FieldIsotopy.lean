import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FieldHomotopy
import Canon.Other.Proofs.Lemmas.Topology.BundleTransport

/-!
# Homotopies of fields follow isotopies

Two fields without zeros off a set `Z` that are homotopic on a set disjoint from `Z` are homotopic
on its image by an isotopy that fixes `Z`. Along a short piece of the isotopy the vectors are
transported between nearby tangent spaces.

## Main results

* `Canon.AreHomotopicOn.image_isotopy`
-/

noncomputable section

open Set Filter Bundle Topology
open scoped Manifold unitInterval

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M]

/-- Homotopies of fields off a set follow an isotopy of the manifold that fixes their zeros. -/
theorem AreHomotopicOn.image_isotopy [T2Space M] [CompactSpace M]
    {u v : ∀ x : M, TangentSpace (𝓡 n) x} {A Z : Set M}
    (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle (𝓡 n) M)) (hu0 : ∀ x ∉ Z, u x ≠ 0)
    (hv : Continuous fun x => (⟨x, v x⟩ : TangentBundle (𝓡 n) M)) (hv0 : ∀ x ∉ Z, v x ≠ 0)
    (φ : C(I × M, M)) (h0 : ∀ x, φ (0, x) = x)
    (hφ : ∀ t, IsHomeomorph fun x => φ (t, x)) (hZ : ∀ t, ∀ z ∈ Z, φ (t, z) = z)
    (hA : Disjoint A Z) (h : AreHomotopicOn A u v) :
    AreHomotopicOn ((fun x => φ (1, x)) '' A) u v := by
  classical
  obtain ⟨T, hT, hid, hne⟩ := exists_transport (V := EuclideanSpace ℝ (Fin n))
    (E := (TangentSpace (𝓡 n) : M → Type _)) (isCompact_univ (X := M))
  have hoff : ∀ r, ∀ a ∈ A, φ (r, a) ∉ Z := fun r a ha hz =>
    Set.disjoint_left.1 hA ha ((hφ r).injective (hZ r _ hz) ▸ hz)
  -- pieces of the isotopy short enough for the transport
  let W : Set (M × M) := interior
    {q | ∀ w : TangentSpace (𝓡 n) q.1, w ≠ 0 → T (⟨q.1, w⟩, q.2) ≠ 0}
  have hW : ∀ t₀ : I, ∀ᶠ z in 𝓝 (t₀, t₀), ∀ a : M, (φ (z.1, a), φ (z.2, a)) ∈ W := fun t₀ => by
    have h := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun (z : I × I) a => (φ (z.1, a), φ (z.2, a)) ∈ W) (x₀ := (t₀, t₀)) fun a _ => by
        refine Continuous.continuousAt (f := fun z : (I × I) × M =>
          (φ (z.1.1, z.2), φ (z.1.2, z.2))) (by fun_prop) |>.preimage_mem_nhds
          (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 ?_))
        exact hne (φ (t₀, a)) trivial
    filter_upwards [h] with z hz a using hz a trivial
  choose U hU hUo hUt using fun t₀ : I => eventually_nhds_iff.1 (hW t₀)
  choose P Q hP hQ htP htQ hPQ using fun t₀ : I => isOpen_prod_iff.1 (hUo t₀) t₀ t₀ (hUt t₀)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set I)) isCompact_univ
    (c := fun t₀ => P t₀ ∩ Q t₀) (fun t₀ => (hP t₀).inter (hQ t₀))
    (fun t _ => mem_iUnion.2 ⟨t, htP t, htQ t⟩)
  have hWδ : ∀ r r' : I, dist r r' < δ → ∀ a, (φ (r, a), φ (r', a)) ∈ W := fun r r' hrr a => by
    obtain ⟨t₀, ht⟩ := hball r trivial
    exact hU t₀ (r, r') (hPQ t₀ ⟨(ht (Metric.mem_ball_self hδ)).1,
      (ht (Metric.mem_ball'.2 hrr)).2⟩) a
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let g : ℕ → I := fun k => projIcc 0 1 zero_le_one (k * (1 / (N + 1)))
  have hmove : ∀ s t : I, dist s t < δ → AreHomotopicOn ((fun x => φ (s, x)) '' A) u v →
      AreHomotopicOn ((fun x => φ (t, x)) '' A) u v := by
    intro s t hst hs
    set A' := (fun x => φ (t, x)) '' A
    let b : A' → M := fun x => (hφ t).homeomorph.symm x
    have hb : Continuous b := (hφ t).homeomorph.symm.continuous.comp continuous_subtype_val
    have hbA : ∀ x, b x ∈ A := fun x => by
      obtain ⟨a, ha, e⟩ := x.2
      show (hφ t).homeomorph.symm x.1 ∈ A
      rw [← e]
      convert ha
      exact (hφ t).homeomorph.symm_apply_apply a
    have hbt : ∀ x, φ (t, b x) = x := fun x => (hφ t).homeomorph.apply_symm_apply x.1
    let r : I → I := fun l => projIcc 0 1 zero_le_one ((1 - (l : ℝ)) * t + l * s)
    have hr : Continuous r :=
      (continuous_projIcc (h := zero_le_one (α := ℝ))).comp (by fun_prop)
    have hrt : ∀ l, dist (r l) t < δ := fun l => by
      refine lt_of_le_of_lt ?_ hst
      have hmem : (1 - (l : ℝ)) * t + l * s ∈ Icc (0 : ℝ) 1 :=
        (convex_Icc 0 1) t.2 s.2 (sub_nonneg.2 l.2.2) l.2.1 (sub_add_cancel _ _)
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [r, projIcc_of_mem zero_le_one hmem]
      rw [show (1 - (l : ℝ)) * t + l * s - t = l * (s - t) by ring, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith [l.2.1], l.2.2⟩)
    -- a field moved back along the piece
    have hback : ∀ w : ∀ x : M, TangentSpace (𝓡 n) x,
        (Continuous fun x => (⟨x, w x⟩ : TangentBundle (𝓡 n) M)) → (∀ x ∉ Z, w x ≠ 0) →
        ∃ w' : ∀ x : M, TangentSpace (𝓡 n) x,
          (∀ x : A', w' x = T (⟨φ (s, b x), w (φ (s, b x))⟩, x)) ∧ AreHomotopicOn A' w w' := by
      intro w hw hw0
      refine ⟨fun x => if hx : x ∈ A' then
        T (⟨φ (s, b ⟨x, hx⟩), w (φ (s, b ⟨x, hx⟩))⟩, x) else w x, fun x => dif_pos x.2, ?_⟩
      refine ⟨fun l x => T (⟨φ (r l, b x), w (φ (r l, b x))⟩, x),
        hT.comp ((hw.comp (φ.continuous.comp ((hr.comp continuous_fst).prodMk
          (hb.comp continuous_snd)))).prodMk
            (continuous_subtype_val.comp continuous_snd)),
        fun l x => ?_, fun x => ?_, fun x => ?_⟩
      · have h := interior_subset (hWδ (r l) t (hrt l) (b x))
        simp only [mem_ofPred_eq, hbt] at h
        exact h _ (hw0 _ (hoff _ _ (hbA x)))
      · have e : φ (r 0, b x) = x := by simp [r, hbt]
        show T (⟨φ (r 0, b x), w (φ (r 0, b x))⟩, (x : M)) = w x
        rw [e]
        exact hid ⟨x, w x⟩ trivial
      · have e : r 1 = s := by simp [r]
        show T (⟨φ (r 1, b x), w (φ (r 1, b x))⟩, (x : M)) = _
        rw [e]
        exact (dif_pos (c := (x : M) ∈ A') (t := fun hx => T (⟨φ (s, b ⟨x, hx⟩),
          w (φ (s, b ⟨x, hx⟩))⟩, (x : M))) x.2).symm
    obtain ⟨u', hu', huu⟩ := hback u hu hu0
    obtain ⟨v', hv', hvv⟩ := hback v hv hv0
    obtain ⟨H, hH, hH0, hHu, hHv⟩ := hs
    let y : A' → (fun x => φ (s, x)) '' A := fun x => ⟨φ (s, b x), b x, hbA x, rfl⟩
    have hy : Continuous y := (φ.continuous.comp (continuous_const.prodMk hb)).subtype_mk _
    refine huu.trans (AreHomotopicOn.trans
      ⟨fun l x => T (⟨(y x : M), H l (y x)⟩, x), hT.comp ((hH.comp (continuous_fst.prodMk
        (hy.comp continuous_snd))).prodMk (continuous_subtype_val.comp continuous_snd)),
        fun l x => ?_, fun x => ?_, fun x => ?_⟩ hvv.symm)
    · have h := interior_subset (hWδ s t hst (b x))
      simp only [mem_ofPred_eq, hbt] at h
      exact h _ (hH0 _ _)
    · dsimp only
      rw [hu', hHu]
    · dsimp only
      rw [hv', hHv]
  have hg : ∀ k, AreHomotopicOn ((fun x => φ (g k, x)) '' A) u v := fun k => by
    induction k with
    | zero =>
      convert h
      simp [g, h0]
    | succ k ih =>
      refine hmove (g k) (g (k + 1)) ?_ ih
      refine lt_of_le_of_lt ?_ hN
      rw [Subtype.dist_eq, Real.dist_eq]
      refine (abs_projIcc_sub_projIcc zero_le_one).trans ?_
      push_cast
      rw [add_mul, one_mul, ← abs_neg, neg_sub, add_sub_cancel_left, abs_of_pos (by positivity)]
  have e : g (N + 1) = 1 := by
    simp only [g]
    push_cast
    rw [mul_one_div, div_self (by positivity)]
    simp
  exact e ▸ hg (N + 1)

end Canon

end
