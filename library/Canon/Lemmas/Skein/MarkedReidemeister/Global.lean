/-
From families of band germs moving in one fibre chart to families of core systems.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.CoreGerm
import Canon.Lemmas.Skein.Fibred.Invariance
import Canon.Lemmas.Skein.Fibred.Thickening

/-!
# A local-to-global principle for families of core systems

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface, and `S` a
reflexive and transitive relation between systems of curves of `M`.  Suppose that `S` relates the
cores of the two ends of every smooth family of band germs which moves only over the unit disc
of the base chart of a fibre chart and has regular ends.  Then `S` relates the two ends of every
smooth family of core systems whose ends have regular shadows
(`Skein.Fibred.IsCoreFamily.rel_of_forall_isLocalFamily`).

The proof is that of the invariance of the value of a band germ
(`Skein.Fibred.IsGermFamily.isValue_eq`), with the relation in the place of the equality of the
values.  The family of core systems is cut into finitely many families of cores of band germs
(`Skein.Fibred.IsCoreFamily.exists_chain_isGermFamily`), each of these into finitely many
families which move only in one fibre chart (`Skein.Fibred.exists_chain_local_of_isBandGerm`);
one chain of diffeomorphisms of `M`, each obtained from the preceding one by a step supported in
one fibre chart, carries all the junction germs to regular germs
(`Skein.Fibred.exists_chain_diffeomorph_isRegularGerm`); and regular band germs over the two end
systems (`Skein.Fibred.exists_isGermFamily_isRegularGerm`) are followed along the chain of
diffeomorphisms, forwards at the start and backwards at the end.

## Main results

* `Skein.Fibred.IsLocalFamily.reverse`: a family which moves only over a disc, run backwards.
* `Skein.Fibred.rel_of_isBoxStep`: the relation along one step of the chain of diffeomorphisms,
  in both directions.
* `Skein.Fibred.IsCoreFamily.rel_of_forall_isLocalFamily`: the local-to-global principle.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
  {S : (Fin n → ℝ → M) → (Fin n → ℝ → M) → Prop}

omit [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace M] in
/-- A family which moves only over a disc of a chart of the base, run backwards, moves only over
this disc. -/
theorem IsLocalFamily.reverse {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (h : IsLocalFamily p e r G) :
    IsLocalFamily p e r fun u => G (1 - u) := by
  intro i s
  have hmem : ∀ u ∈ Set.Icc (0 : ℝ) 1, 1 - u ∈ Set.Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rcases h i s with h1 | h2
  · refine Or.inl fun u hu => ?_
    filter_upwards [h1 (1 - u) (hmem u hu), h1 1 (Set.right_mem_Icc.2 zero_le_one)] with t ha hb
    show G (1 - u) i (s, t) = G (1 - 0) i (s, t)
    rw [sub_zero, ha, hb]
  · exact Or.inr fun u hu => h2 (1 - u) (hmem u hu)

/-- **The relation along one step of a chain of diffeomorphisms.**  If the relation `S` holds
between the cores of the ends of the families of band germs with regular ends which move only
over the unit disc of one fibre chart, it holds, in both directions, between the cores of the
images of a band germ under two diffeomorphisms which differ by a box step and carry the germ to
regular germs. -/
theorem rel_of_isBoxStep
    (hlocal : ∀ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → M) (G : ℝ → Fin n → ℝ × ℝ → M),
      IsFibreChart o p e ψ → IsGermFamily I G → IsLocalFamily p e 1 G →
      IsRegularGerm o p (G 0) → IsRegularGerm o p (G 1) →
      S (fun i s => G 0 i (s, 0)) fun i s => G 1 i (s, 0))
    {Q : Set F} {κ : Type*} {K U : κ → Set M} {Θ Θ' : M ≃ₘ⟮I, I⟯ M}
    (hstep : IsBoxStep o p Q K U Θ Θ') {g : Fin n → ℝ × ℝ → M}
    (hr : IsRegularGerm o p fun i q => Θ (g i q))
    (hr' : IsRegularGerm o p fun i q => Θ' (g i q)) :
    S (fun i s => Θ (g i (s, 0))) (fun i s => Θ' (g i (s, 0))) ∧
      S (fun i s => Θ' (g i (s, 0))) fun i s => Θ (g i (s, 0)) := by
  obtain ⟨e', ψ', B, φ, hchart, hBc, hBp, hφsm, hφ0, hsupp, -, -, hΘs, -, -⟩ := hstep
  have hl := isLocalFamily_of_support (p := p) (e := e') hr.1 hBc hBp hφ0 hsupp
  have hf0 : (fun i q => φ 0 (Θ (g i q))) = fun i q => Θ (g i q) :=
    funext fun i => funext fun q => hφ0 _
  have hf1 : (fun i q => φ 1 (Θ (g i q))) = fun i q => Θ' (g i q) :=
    funext fun i => funext fun q => (hΘs _).symm
  constructor
  · have hfam := hr.1.isGermFamily_diffeomorph hφsm (τ := fun v => v) contDiff_id
    have h := hlocal e' ψ' _ hchart hfam hl (by rw [hf0]; exact hr) (by rw [hf1]; exact hr')
    have e0 : (fun i s => φ 0 (Θ (g i (s, 0)))) = fun i s => Θ (g i (s, 0)) :=
      funext fun i => funext fun s => hφ0 _
    have e1 : (fun i s => φ 1 (Θ (g i (s, 0)))) = fun i s => Θ' (g i (s, 0)) :=
      funext fun i => funext fun s => (hΘs _).symm
    rw [← e0, ← e1]
    exact h
  · have hfam := hr.1.isGermFamily_diffeomorph hφsm (τ := fun v => 1 - v)
      (contDiff_const.sub contDiff_id)
    have hg0 : (fun i q => φ (1 - 0) (Θ (g i q))) = fun i q => Θ' (g i q) := by
      rw [sub_zero]
      exact hf1
    have hg1 : (fun i q => φ (1 - 1) (Θ (g i q))) = fun i q => Θ (g i q) := by
      rw [sub_self]
      exact hf0
    have h := hlocal e' ψ' _ hchart hfam hl.reverse (by rw [hg0]; exact hr')
      (by rw [hg1]; exact hr)
    have e0 : (fun i s => φ (1 - 0) (Θ (g i (s, 0)))) = fun i s => Θ' (g i (s, 0)) := by
      rw [sub_zero]
      exact funext fun i => funext fun s => (hΘs _).symm
    have e1 : (fun i s => φ (1 - 1) (Θ (g i (s, 0)))) = fun i s => Θ (g i (s, 0)) := by
      rw [sub_self]
      exact funext fun i => funext fun s => hφ0 _
    rw [← e0, ← e1]
    exact h

/-- **The relation along a chain of diffeomorphisms.**  A regular band germ which stays regular
along a chain of box steps starting at the identity is related to its image under the last
diffeomorphism of the chain, in both directions. -/
theorem rel_of_chain_isBoxStep (hrefl : ∀ c, S c c)
    (htrans : ∀ c c' c'', S c c' → S c' c'' → S c c'')
    (hlocal : ∀ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → M) (G : ℝ → Fin n → ℝ × ℝ → M),
      IsFibreChart o p e ψ → IsGermFamily I G → IsLocalFamily p e 1 G →
      IsRegularGerm o p (G 0) → IsRegularGerm o p (G 1) →
      S (fun i s => G 0 i (s, 0)) fun i s => G 1 i (s, 0))
    {Q : Set F} {κ : Type*} {K U : κ → Set M} {L : ℕ} {Θ : ℕ → M ≃ₘ⟮I, I⟯ M}
    (hΘ0 : ∀ x, Θ 0 x = x) (hchain : ∀ m < L, IsBoxStep o p Q K U (Θ m) (Θ (m + 1)))
    {g : Fin n → ℝ × ℝ → M} (hreg : ∀ m ≤ L, IsRegularGerm o p fun i q => Θ m (g i q)) :
    S (fun i s => g i (s, 0)) (fun i s => Θ L (g i (s, 0))) ∧
      S (fun i s => Θ L (g i (s, 0))) fun i s => g i (s, 0) := by
  have key : ∀ m ≤ L, S (fun i s => g i (s, 0)) (fun i s => Θ m (g i (s, 0))) ∧
      S (fun i s => Θ m (g i (s, 0))) fun i s => g i (s, 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hfun : (fun i s => Θ 0 (g i (s, 0))) = fun i s => g i (s, 0) :=
        funext fun i => funext fun s => hΘ0 _
      rw [hfun]
      exact ⟨hrefl _, hrefl _⟩
    | succ m ih =>
      intro hm
      have hm' : m < L := hm
      obtain ⟨h1, h2⟩ := ih hm'.le
      obtain ⟨h3, h4⟩ := rel_of_isBoxStep hlocal (hchain m hm') (hreg m hm'.le) (hreg (m + 1) hm)
      exact ⟨htrans _ _ _ h1 h3, htrans _ _ _ h4 h2⟩
  exact key L le_rfl

/-- **The relation along a chain of families moving in one fibre chart**, carried by a
diffeomorphism.  Let the families of band germs `K 0, …, K (N - 1)` each move in a compact set
`C k` inside an open set `U k` over the unit disc of the base chart of a fibre chart, the end of
each being the start of the next, and let `Θ` be a diffeomorphism of `M` which maps each `C k`
into `U k` and carries the starts of the families, and the end of the last, to regular germs.
Then the cores of the image of the start of `K 0` are related to those of the image of the start
of `K j`, for every `j ≤ N`. -/
theorem rel_of_chain_local (hrefl : ∀ c, S c c)
    (htrans : ∀ c c' c'', S c c' → S c' c'' → S c c'')
    (hlocal : ∀ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → M) (G : ℝ → Fin n → ℝ × ℝ → M),
      IsFibreChart o p e ψ → IsGermFamily I G → IsLocalFamily p e 1 G →
      IsRegularGerm o p (G 0) → IsRegularGerm o p (G 1) →
      S (fun i s => G 0 i (s, 0)) fun i s => G 1 i (s, 0))
    {N : ℕ} {K : ℕ → ℝ → Fin n → ℝ × ℝ → M}
    {e : ℕ → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : ℕ → EuclideanSpace ℝ (Fin 3) → M} {C U : ℕ → Set M}
    (hKstep : ∀ k < N, K k 1 = K (k + 1) 0)
    (hloc : ∀ k < N, IsGermFamily I (K k) ∧ IsFibreChart o p (e k) (ψ k) ∧
      (∀ x ∈ U k, p x ∈ (e k).symm '' Metric.ball 0 1) ∧
      ∀ i s, (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, K k u i (s, t) = K k 0 i (s, t)) ∨
        ∀ u ∈ Set.Icc (0 : ℝ) 1, K k u i (s, 0) ∈ C k)
    {Θ : M ≃ₘ⟮I, I⟯ M} (hsmall : ∀ k < N, Θ '' C k ⊆ U k)
    (hreg : ∀ k ≤ N, IsRegularGerm o p fun i q => Θ (K k 0 i q)) :
    ∀ j ≤ N, S (fun i s => Θ (K 0 0 i (s, 0))) fun i s => Θ (K j 0 i (s, 0)) := by
  intro j
  induction j with
  | zero => exact fun _ => hrefl _
  | succ j ih =>
    intro hj
    have hj' : j < N := hj
    obtain ⟨hfam, hchart, hUp, hor⟩ := hloc j hj'
    have hfam' := IsGermFamily.comp_diffeomorph (G := K j) hfam Θ
    have hor' : ∀ i s, (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t,
        Θ (K j u i (s, t)) = Θ (K j 0 i (s, t))) ∨
        ∀ u ∈ Set.Icc (0 : ℝ) 1, Θ (K j u i (s, 0)) ∈ U j := by
      intro i s
      rcases hor i s with h | h
      · exact Or.inl fun u hu t => congrArg Θ (h u hu t)
      · exact Or.inr fun u hu => hsmall j hj' ⟨_, h u hu, rfl⟩
    have hl := isLocalFamily_of_forall_or (p := p) (e := e j)
      (G := fun u i q => Θ (K j u i q)) hUp hor'
    have hf1 : (fun i q => Θ (K j 1 i q)) = fun i q => Θ (K (j + 1) 0 i q) := by
      rw [hKstep j hj']
    have h := hlocal (e j) (ψ j) _ hchart hfam' hl (hreg j hj'.le)
      (by rw [hf1]; exact hreg (j + 1) hj)
    have e1 : (fun i s => Θ (K j 1 i (s, 0))) = fun i s => Θ (K (j + 1) 0 i (s, 0)) := by
      rw [hKstep j hj']
    rw [← e1]
    exact htrans _ _ _ (ih hj'.le) h

/-- **From one fibre chart to a family of core systems.**  Let `p : M → F` be a fibred map from
an oriented three-manifold and `S` a reflexive and transitive relation between systems of curves
of `M` which holds between the cores of the two ends of every smooth family of band germs with
regular ends that moves only over the unit disc of the base chart of a fibre chart.  Then `S`
holds between the two ends of every smooth family of core systems whose ends have regular
shadows. -/
theorem IsCoreFamily.rel_of_forall_isLocalFamily [T2Space M] [T2Space F]
    (hE : Module.finrank ℝ E = 3) (hp : IsFibred o p) (hrefl : ∀ c, S c c)
    (htrans : ∀ c c' c'', S c c' → S c' c'' → S c c'')
    (hlocal : ∀ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → M) (G : ℝ → Fin n → ℝ × ℝ → M),
      IsFibreChart o p e ψ → IsGermFamily I G → IsLocalFamily p e 1 G →
      IsRegularGerm o p (G 0) → IsRegularGerm o p (G 1) →
      S (fun i s => G 0 i (s, 0)) fun i s => G 1 i (s, 0))
    {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C)
    (h0 : IsRegularOver o p (C 0) Set.univ) (h1 : IsRegularOver o p (C 1) Set.univ) :
    S (C 0) (C 1) := by
  -- if `M` is empty there are no curves
  rcases isEmpty_or_nonempty M with hM | hM
  · have h01 : C 0 = C 1 := funext fun i => funext fun s => (hM.false (C 0 i s)).elim
    rw [h01]
    exact hrefl _
  have hu0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have hu1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  -- regular band germs over the two end systems
  have hend : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsRegularOver o p (C u) Set.univ →
      ∃ g : Fin n → ℝ × ℝ → M, IsRegularGerm o p g ∧ ∀ i s, g i (s, 0) = C u i s := by
    intro u hu hreg
    obtain ⟨d, B, hd, -, hBc, hB⟩ := hC.exists_isBandGerm_near hE hu
    have hb : IsBandGerm I (B u) := hB u hu (by rw [sub_self, abs_zero]; exact hd)
    have hc : (fun i s => B u i (s, 0)) = C u := funext fun i => funext fun s => hBc u i s
    obtain ⟨G', -, -, hg, hG'c⟩ := exists_isGermFamily_isRegularGerm hp hb (by rw [hc]; exact hreg)
    exact ⟨G' 1, hg, fun i s => (hG'c 1 i s).trans (hBc u i s)⟩
  obtain ⟨g₀, hg₀, hg₀c⟩ := hend 0 hu0 h0
  obtain ⟨g₁, hg₁, hg₁c⟩ := hend 1 hu1 h1
  -- the family of core systems as a chain of families of band germs, each cut into families
  -- which move in one fibre chart
  obtain ⟨N, τ, G, hτ0, hτN, -, hG⟩ := hC.exists_chain_isGermFamily hE
  choose Nk K e ψ Cc U hK0 hKstep hKN hloc using fun k : Fin N =>
    exists_chain_local_of_isBandGerm hp (hG k k.2).1.1 (hG k k.2).1.2
  -- all the junction germs and the two end germs
  let g : Bool ⊕ (Σ k : Fin N, Fin (Nk k + 1)) → Fin n → ℝ × ℝ → M :=
    Sum.elim (fun b => cond b g₁ g₀) fun x => K x.1 x.2 0
  have hgerm : ∀ j, IsBandGerm I (g j) := by
    rintro (b | ⟨k, j⟩)
    · cases b
      · exact hg₀.1
      · exact hg₁.1
    · show IsBandGerm I (K k j 0)
      rcases Nat.lt_or_ge (j : ℕ) (Nk k) with hj | hj
      · exact (hloc k j hj).1.2 0 hu0
      · have hjN : (j : ℕ) = Nk k := le_antisymm (Nat.lt_succ_iff.1 j.2) hj
        rw [hjN, hKN]
        exact (hG k k.2).1.2 1 hu1
  -- general position of all of them by one chain of diffeomorphisms
  obtain ⟨L, Θ, hΘ0, hchain, hsmallm, hreg, hkeep⟩ :=
    exists_chain_diffeomorph_isRegularGerm hp (g := g) hgerm
      (Q := ∅) (W := ∅) isClosed_empty le_rfl (fun j => isRegularGermOver_empty o p _)
      (K := fun x : Σ k : Fin N, Fin (Nk k) => Cc x.1 x.2)
      (U := fun x : Σ k : Fin N, Fin (Nk k) => U x.1 x.2)
      (fun x => (hloc x.1 x.2 x.2.2).2.2.1) (fun x => (hloc x.1 x.2 x.2.2).2.2.2.1)
      (fun x => (hloc x.1 x.2 x.2.2).2.2.2.2.1)
  -- along each family of band germs
  have hpiece : ∀ k : Fin N,
      S (fun i s => Θ L (C (τ k) i s)) fun i s => Θ L (C (τ (k + 1)) i s) := by
    intro k
    have h := rel_of_chain_local hrefl htrans hlocal (K := K k) (e := e k) (ψ := ψ k)
      (C := Cc k) (U := U k) (Θ := Θ L) (hKstep k)
      (fun j hj => ⟨(hloc k j hj).1, (hloc k j hj).2.1, (hloc k j hj).2.2.2.2.2.1,
        (hloc k j hj).2.2.2.2.2.2⟩)
      (fun j hj => hsmallm L le_rfl ⟨k, ⟨j, hj⟩⟩)
      (fun j hj => hreg (Sum.inr ⟨k, ⟨j, Nat.lt_succ_of_le hj⟩⟩)) (Nk k) le_rfl
    have e0 : (fun i s => Θ L (K k 0 0 i (s, 0))) = fun i s => Θ L (C (τ k) i s) := by
      funext i s
      rw [hK0, (hG k k.2).2 0 hu0 i s, zero_mul, add_zero]
    have e1 : (fun i s => Θ L (K k (Nk k) 0 i (s, 0))) =
        fun i s => Θ L (C (τ (k + 1)) i s) := by
      funext i s
      rw [hKN, (hG k k.2).2 1 hu1 i s, one_mul, add_sub_cancel]
    rw [e0, e1] at h
    exact h
  have hmid : ∀ k ≤ N, S (fun i s => Θ L (C 0 i s)) fun i s => Θ L (C (τ k) i s) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hτ0]
      exact hrefl _
    | succ k ih =>
      intro hk
      exact htrans _ _ _ (ih (Nat.le_of_succ_le hk)) (hpiece ⟨k, hk⟩)
  -- the two ends
  have hs₀ : S (fun i s => g₀ i (s, 0)) fun i s => Θ L (g₀ i (s, 0)) :=
    (rel_of_chain_isBoxStep hrefl htrans hlocal hΘ0 hchain (g := g₀)
      (hkeep (Sum.inl false) hg₀)).1
  have hs₁ : S (fun i s => Θ L (g₁ i (s, 0))) fun i s => g₁ i (s, 0) :=
    (rel_of_chain_isBoxStep hrefl htrans hlocal hΘ0 hchain (g := g₁)
      (hkeep (Sum.inl true) hg₁)).2
  have e₀ : (fun i s => g₀ i (s, 0)) = C 0 := funext fun i => funext fun s => hg₀c i s
  have e₁ : (fun i s => g₁ i (s, 0)) = C 1 := funext fun i => funext fun s => hg₁c i s
  have e₀' : (fun i s => Θ L (g₀ i (s, 0))) = fun i s => Θ L (C 0 i s) :=
    funext fun i => funext fun s => congrArg (Θ L) (hg₀c i s)
  have e₁' : (fun i s => Θ L (g₁ i (s, 0))) = fun i s => Θ L (C 1 i s) :=
    funext fun i => funext fun s => congrArg (Θ L) (hg₁c i s)
  rw [e₀, e₀'] at hs₀
  rw [e₁, e₁'] at hs₁
  have hm := hmid N le_rfl
  rw [hτN] at hm
  exact htrans _ _ _ (htrans _ _ _ hs₀ hm) hs₁

end Skein.Fibred
