import Canon.Lemmas.Topology.LoopObstruction
import Canon.Lemmas.Topology.StrataHomotopy

/-!
# A space with a cover in three strata and no second cohomology

Let a simply connected space have a cover in three strata such that, for every finite family of
the sets, a cochain on the incidences of the ranks `0`, `1`, `2` is one of edges up to coboundaries
on each set of rank `2`.  Then a straightened map is null-homotopic: a null-homotopy of the graph
is corrected by loops until it extends over every cone, so the space is compactly null.

* `StrataCover.isCompactlyNull_univ`: the statement.
-/

open Set Topology unitInterval BipartiteRealization

namespace StrataCover

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

/-- Every map of a finite graph into a simply connected space extends to a null-homotopy. -/
theorem exists_nullHomotopy_graph {α β : Type} [Fintype α] [Fintype β] (r : α → β → Prop)
    (b : C(carrier r univ, X)) (x₀ : X) :
    ∃ N : C(I × carrier r univ, X), (∀ z, N (0, z) = b z) ∧ ∀ z, N (1, z) = x₀ := by
  let P : ∀ v : α ⊕ β, Path (b ⟨vertexPoint v, vertexPoint_mem r univ (mem_univ v)⟩) x₀ :=
    fun v => (PathConnectedSpace.joined _ x₀).somePath
  let bottom : ∀ i l (h : r i l),
      Path (b ⟨vertexPoint (.inl i), vertexPoint_mem r univ (mem_univ _)⟩)
        (b ⟨vertexPoint (.inr l), vertexPoint_mem r univ (mem_univ _)⟩) := fun i l h =>
    { toFun := fun t => b ⟨edgePoint i l t, edgePoint_mem r univ h (mem_univ _) (mem_univ _) t⟩
      continuous_toFun := b.continuous.comp ((continuous_edgePoint i l).subtype_mk _)
      source' := by simp only [edgePoint_zero]
      target' := by simp only [edgePoint_one] }
  choose F hF0 hFr hFl hF1 using fun i l (h : r i l) =>
    FactorizationHomology.Bridge.exists_square (bottom := bottom i l h) (right := P (.inr l))
      (left := P (.inl i)) (top := Path.refl x₀) (SimplyConnectedSpace.paths_homotopic _ _)
  obtain ⟨H, hHv, hHe⟩ := exists_continuous_of_edges (Y := I) r univ
    (fun v _ => (P v).toContinuousMap) (fun i l h _ _ => (F i l h).comp .prodSwap)
    (fun i l h _ _ u => hFl i l h u) fun i l h _ _ u => hFr i l h u
  refine ⟨H, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    rcases exists_eq r univ hz with ⟨v, hv, rfl⟩ | ⟨i, l, t, h, ha, hb, rfl⟩
    · rw [hHv v hv]; exact (P v).source
    · rw [hHe i l h ha hb]; exact hF0 i l h t
  · rintro ⟨z, hz⟩
    rcases exists_eq r univ hz with ⟨v, hv, rfl⟩ | ⟨i, l, t, h, ha, hb, rfl⟩
    · rw [hHv v hv]; exact (P v).target
    · rw [hHe i l h ha hb]; exact hF1 i l h t

/-- A null-homotopic map into the loops contracts to the constant loop. -/
theorem exists_contraction {x₀ : X} {Z : Type*} [TopologicalSpace Z]
    (g : C(Z, Path x₀ x₀)) (hg : g.Nullhomotopic) :
    ∃ D : C(I × Z, Path x₀ x₀), (∀ z, D (0, z) = g z) ∧ ∀ z, D (1, z) = Path.refl x₀ := by
  obtain ⟨L, hL⟩ := hg
  obtain ⟨p⟩ := joined_loops L (Path.refl x₀)
  obtain ⟨D⟩ := hL.trans ⟨(⟨⟨fun q => p q.1, by fun_prop⟩, fun _ => p.source, fun _ => p.target⟩ :
    ContinuousMap.Homotopy (ContinuousMap.const Z L) (ContinuousMap.const Z (Path.refl x₀)))⟩
  exact ⟨D.toContinuousMap, D.apply_zero, D.apply_one⟩

omit [SimplyConnectedSpace X] in
/-- A loop in three parts, of which the first does not depend on the last two, gives back its
parts. -/
theorem trans_parts {x₀ b a : X} (S : Path x₀ x₀) (N : Path b x₀) (h : Path b a) (q : Path a x₀) :
    (∀ (u t : I), (t : ℝ) = 5 / 8 + u / 8 → S.trans ((N.symm.trans h).trans q) t = h u) ∧
      (∀ (u t : I), (t : ℝ) = 3 / 4 + u / 4 → S.trans ((N.symm.trans h).trans q) t = q u) ∧
      ∀ t : I, (t : ℝ) ≤ 5 / 8 → S.trans ((N.symm.trans h).trans q) t =
        S.trans ((N.symm.trans N).trans (Path.refl x₀)) t := by
  refine ⟨fun u t ht => ?_, fun u t ht => ?_, fun t ht => ?_⟩
  · have hu := u.2
    rw [Path.trans_apply]
    split_ifs with h1
    · linarith [hu.1]
    rw [Path.trans_apply, dif_pos (show 2 * (t : ℝ) - 1 ≤ 1 / 2 by linarith [hu.2])]
    rw [Path.trans_apply]
    split_ifs with h2
    · have hu0 : u = 0 := Subtype.ext (by
        change 2 * (2 * (t : ℝ) - 1) ≤ 1 / 2 at h2
        simp only [Set.Icc.coe_zero]; linarith [hu.1])
      subst hu0
      rw [h.source]
      refine Eq.trans (congrArg N.symm (Subtype.ext ?_)) N.symm.target
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at ht ⊢
      linarith
    · exact congrArg h (Subtype.ext (show 2 * (2 * (2 * (t : ℝ) - 1)) - 1 = u by linarith))
  · have hu := u.2
    rw [Path.trans_apply]
    split_ifs with h1
    · linarith [hu.1]
    rw [Path.trans_apply]
    split_ifs with h2
    · have hu0 : u = 0 := Subtype.ext (by
        change 2 * (t : ℝ) - 1 ≤ 1 / 2 at h2
        simp only [Set.Icc.coe_zero]; linarith [hu.1])
      subst hu0
      rw [q.source]
      refine Eq.trans (congrArg (N.symm.trans h) (Subtype.ext ?_)) (N.symm.trans h).target
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at ht ⊢
      linarith
    · exact congrArg q (Subtype.ext (show 2 * (2 * (t : ℝ) - 1) - 1 = u by linarith))
  · rw [Path.trans_apply S, Path.trans_apply S]
    split_ifs with h1
    · rfl
    rw [Path.trans_apply, Path.trans_apply, dif_pos (show 2 * (t : ℝ) - 1 ≤ 1 / 2 by linarith),
      dif_pos (show 2 * (t : ℝ) - 1 ≤ 1 / 2 by linarith), Path.trans_apply, Path.trans_apply,
      dif_pos (show 2 * (2 * (t : ℝ) - 1) ≤ 1 / 2 by linarith),
      dif_pos (show 2 * (2 * (t : ℝ) - 1) ≤ 1 / 2 by linarith)]

variable {P₀ P₁ P₂ : Type*}

/-- **Nullity.** A simply connected space with a cover in three strata is compactly null when
every cochain on the incidences of finitely many of the sets is one of edges up to coboundaries
on the sets of rank `2`. -/
theorem isCompactlyNull_univ (𝒱 : StrataCover X P₀ P₁ P₂)
    (hcoch : ∀ (n₀ n₁ n₂ : ℕ) (i₀ : Fin n₀ → P₀) (i₁ : Fin n₁ → P₁) (i₂ : Fin n₂ → P₂),
      Function.Injective i₀ → Function.Injective i₁ → Function.Injective i₂ →
      ∀ (A : Type u) [AddCommGroup A] (k : Fin n₀ → Fin n₁ → Fin n₂ → A),
      ∃ (τ₀ : Fin n₀ → Fin n₂ → A) (τ₁ : Fin n₁ → Fin n₂ → A) (ω : Fin n₀ → Fin n₁ → A),
        ∀ x y c, 𝒱.r₀₁ (i₀ x) (i₁ y) → 𝒱.r₁₂ (i₁ y) (i₂ c) →
          k x y c = ω x y + τ₁ y c - τ₀ x c) :
    IsCompactlyNull (univ : Set X) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  refine ⟨⟨x₀, trivial⟩, fun K _ _ _ f => ?_⟩
  let F : C(K, X) := ⟨fun k => f k, by fun_prop⟩
  obtain ⟨W⟩ := 𝒱.exists_weights F
  obtain ⟨β, a, h, hh0, hh1, hcone⟩ := W.exists_coneForm
  obtain ⟨N, hN0, hN1⟩ := exists_nullHomotopy_graph W.graphRel β x₀
  let q : ∀ c, Path (a c) x₀ := fun c => (PathConnectedSpace.joined (a c) x₀).somePath
  let Np : ∀ z, Path (β z) x₀ := fun z => ⟨⟨fun t => N (t, z), by fun_prop⟩, hN0 z, hN1 z⟩
  let hp : ∀ c (z : carrier W.graphRel (W.below c)),
      Path (β ⟨z, W.carrier_subset z.2⟩) (a c) := fun c z =>
    ⟨⟨fun t => h c (t, z), by fun_prop⟩, hh0 c z, hh1 c z⟩
  have hincl : ∀ c, Continuous fun z : carrier W.graphRel (W.below c) =>
      (⟨z, W.carrier_subset z.2⟩ : carrier W.graphRel univ) := fun c =>
    continuous_subtype_val.subtype_mk _
  let φ : ∀ c, C(carrier W.graphRel (W.below c), Path x₀ x₀) := fun c =>
    ⟨fun z => ((Np ⟨z, W.carrier_subset z.2⟩).symm.trans (hp c z)).trans (q c),
      Path.continuous_uncurry_iff.1 <| Path.trans_continuous_family _
        (Path.trans_continuous_family _
          (Path.symm_continuous_family (fun z : carrier W.graphRel (W.below c) =>
            Np ⟨z, W.carrier_subset z.2⟩)
            (N.continuous.comp (continuous_snd.prodMk ((hincl c).comp continuous_fst))))
          _ ((h c).continuous.comp (continuous_snd.prodMk continuous_fst)))
        _ ((q c).continuous.comp continuous_snd)⟩
  obtain ⟨s, hs⟩ := exists_nullhomotopic_trans W.graphRel W.below φ fun A _ k => by
    obtain ⟨τ₀, τ₁, ω, hk⟩ := hcoch W.n₀ W.n₁ W.n₂ W.idx₀ W.idx₁ W.idx₂ W.injective₀
      W.injective₁ W.injective₂ A k
    exact ⟨τ₀, τ₁, ω, fun x y c hr _ hy => hk x y c hr hy⟩
  let g : ∀ c, C(carrier W.graphRel (W.below c), Path x₀ x₀) := fun c =>
    ⟨fun z => (s ⟨z, W.carrier_subset z.2⟩).trans (φ c z), by fun_prop⟩
  choose D hD0 hD1 using fun c => exists_contraction (g c) (hs c (g c) fun z => rfl)
  -- the corrected null-homotopy of the graph
  let g₀ : C(carrier W.graphRel univ, Path x₀ x₀) :=
    ⟨fun z => (s z).trans (((Np z).symm.trans (Np z)).trans (Path.refl x₀)),
      Path.continuous_uncurry_iff.1 <| Path.trans_continuous_family _
        (Path.continuous_uncurry_iff.2 s.continuous) _ (Path.trans_continuous_family _
          (Path.trans_continuous_family _ (Path.symm_continuous_family Np
            (N.continuous.comp continuous_swap)) _ (N.continuous.comp continuous_swap))
          _ continuous_const)⟩
  let pr : ℝ → I := projIcc 0 1 zero_le_one
  have hpr : Continuous pr := continuous_projIcc
  let N' : C(I × carrier W.graphRel univ, X) :=
    ⟨fun p => g₀ p.2 (pr (5 / 8 * (1 - (p.1 : ℝ)))), by fun_prop⟩
  let ψ : ℝ → I := fun u => pr (3 * u - 1)
  have hψ : Continuous ψ := hpr.comp (by fun_prop)
  let bump : ℝ → I := fun u => pr (min (3 * u) (3 - 3 * u))
  have hbump : Continuous bump := hpr.comp (by fun_prop)
  let T : I → I → I := fun w u =>
    pr ((1 - (w : ℝ)) * (5 / 8 + (u : ℝ) / 8) + (w : ℝ) * (ψ u : ℝ))
  let E : ∀ c, C(I × (I × carrier W.graphRel (W.below c)), X) := fun c =>
    ⟨fun p => D c (p.1 * bump p.2.1, p.2.2) (T p.1 p.2.1), by fun_prop⟩
  have hN'0 : ∀ z, N' (0, z) = β z := fun z => by
    change g₀ z (pr (5 / 8 * (1 - ((0 : I) : ℝ)))) = β z
    have hv : ((pr (5 / 8 * (1 - ((0 : I) : ℝ))) : I) : ℝ) = 5 / 8 := by
      simp [pr, coe_projIcc]; norm_num
    exact ((trans_parts (s z) (Np z) (Np z) (Path.refl x₀)).1 0 _ (by rw [hv]; simp)).trans
      (Np z).source
  have hN'1 : ∀ z, N' (1, z) = x₀ := fun z => by
    change g₀ z (pr (5 / 8 * (1 - ((1 : I) : ℝ)))) = x₀
    rw [show pr (5 / 8 * (1 - ((1 : I) : ℝ))) = 0 from projIcc_of_le_left _ (by simp)]
    exact (g₀ z).source
  have hbump0 : bump 0 = 0 := projIcc_of_le_left _ (by simp)
  have hbump1 : bump 1 = 0 := projIcc_of_le_left _ (by norm_num)
  have hT : ∀ (w u : I), 0 ≤ (1 - (w : ℝ)) * (5 / 8 + (u : ℝ) / 8) + (w : ℝ) * (ψ u : ℝ) ∧
      (1 - (w : ℝ)) * (5 / 8 + (u : ℝ) / 8) + (w : ℝ) * (ψ u : ℝ) ≤ 1 := fun w u => by
    have := w.2; have := u.2; have := (ψ u).2
    constructor
    · exact add_nonneg (mul_nonneg (by linarith [w.2.2]) (by linarith [u.2.1]))
        (mul_nonneg w.2.1 (ψ u).2.1)
    · nlinarith [w.2.1, w.2.2, u.2.2, (ψ u).2.2]
  have hTv : ∀ w u : I, (T w u : ℝ) =
      (1 - (w : ℝ)) * (5 / 8 + (u : ℝ) / 8) + (w : ℝ) * (ψ u : ℝ) := fun w u =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one (hT w u))
  have hpart := fun (c : Fin W.n₂) (z : carrier W.graphRel (W.below c)) =>
    trans_parts (s ⟨z, W.carrier_subset z.2⟩)
    (Np ⟨z, W.carrier_subset z.2⟩) (hp c z) (q c)
  refine (hcone x₀ N' (fun c => (q c).toContinuousMap) E hN'0 hN'1 (fun c => (q c).source)
    (fun c => (q c).target) (fun c u z => ?_) (fun c u z => ?_) (fun c w z => ?_)
    fun c w z => ?_).elim fun L => ?_
  · change D c (0 * bump u, z) (T 0 u) = h c (u, z)
    rw [zero_mul, hD0]
    exact (hpart c z).1 u _ (by rw [hTv]; simp)
  · change D c (1 * bump u, z) (T 1 u) = x₀
    rw [one_mul]
    rcases lt_or_ge (u : ℝ) (1 / 3) with hu | hu
    · have hψ0 : ψ u = 0 := projIcc_of_le_left _ (by linarith)
      rw [show T 1 u = 0 from Subtype.ext (by rw [hTv]; simp [hψ0])]
      exact (D c (bump u, z)).source
    rcases lt_or_ge (2 / 3) (u : ℝ) with hu' | hu'
    · have hψ1 : ψ u = 1 := projIcc_of_right_le _ (by linarith)
      rw [show T 1 u = 1 from Subtype.ext (by rw [hTv]; simp [hψ1])]
      exact (D c (bump u, z)).target
    · have hb : bump u = 1 := projIcc_of_right_le _ (le_min (by linarith) (by linarith))
      rw [hb, hD1]
      rfl
  · change D c (w * bump (0 : I), z) (T w 0) = N' (w, _)
    rw [show bump ((0 : I) : ℝ) = 0 from hbump0, mul_zero, hD0]
    have hv : (T w 0 : ℝ) = 5 / 8 * (1 - (w : ℝ)) := by
      rw [hTv]
      have hψ0 : ψ ((0 : I) : ℝ) = 0 := projIcc_of_le_left _ (by simp)
      rw [hψ0]; simp; ring
    refine ((hpart c z).2.2 _ (by rw [hv]; linarith [w.2.1])).trans ?_
    refine congrArg (g₀ ⟨z, _⟩) (Subtype.ext ?_)
    rw [hv]
    refine (congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨?_, ?_⟩)).symm <;>
      linarith [w.2.1, w.2.2]
  · change D c (w * bump (1 : I), z) (T w 1) = q c w
    rw [show bump ((1 : I) : ℝ) = 0 from hbump1, mul_zero, hD0]
    refine (hpart c z).2.1 w _ ?_
    rw [hTv]
    have hψ1 : ψ ((1 : I) : ℝ) = 1 := projIcc_of_right_le _ (by norm_num)
    rw [hψ1]; simp; ring
  exact ⟨⟨x₀, trivial⟩, ⟨⟨⟨fun p => ⟨L p, trivial⟩, by fun_prop⟩,
    fun k => Subtype.ext (L.apply_zero k), fun k => Subtype.ext (L.apply_one k)⟩⟩⟩

end StrataCover
