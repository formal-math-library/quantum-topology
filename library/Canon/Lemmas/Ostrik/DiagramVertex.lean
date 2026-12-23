/-
The vertices with trivial twist of a diagram of Coxeter number `k + 2`.
-/
import Canon.Lemmas.Graph.DynkinEigenvector
import Canon.Lemmas.Ostrik.GoodVertex

/-!
# Twist free vertices of a diagram

* `SmallNormGraph.exists_model`: a diagram of Coxeter number `k + 2` is one of the models.
* `SmallNormGraph.not_excluded_of_twistFree`: a diagram with a twist free vertex is neither `E₇`
  nor `D` with an odd index.
* `SmallNormGraph.exists_automorphism_of_twistFree`: two twist free vertices differ by an
  automorphism.
* `SmallNormGraph.exists_twistFree`: a diagram that is not excluded has a twist free vertex, with
  the steps at which its walk returns.
-/

namespace SmallNormGraph

open PointedGraph

variable {V : Type*} {k : ℕ} {G : PointedGraph V}

/-- Adjacency numbers with a base vertex as a pointed graph. -/
def modelGraph {n : ℕ} [NeZero n] (B : Fin n → Fin n → ℕ) (hB : ∀ a b, B a b = B b a) :
    PointedGraph (Fin n) where
  adj := B
  adj_comm := hB
  base := 0

/-- The model behind a graph isomorphic to a diagram. -/
theorem exists_equiv_of_underlyingIsomorphic {n : ℕ} {B : Fin n → Fin n → ℕ} {W : Type*}
    {D : PointedGraph W} (Γ : PointedGraph (Fin n)) (hΓ : Γ.adj = B)
    (hD : Γ.UnderlyingIsomorphic D) (h : G.UnderlyingIsomorphic D) :
    ∃ e : Fin n ≃ V, ∀ a b, G.adj (e a) (e b) = B a b := by
  obtain ⟨f, hf⟩ := hD
  obtain ⟨g, hg⟩ := h
  refine ⟨f.trans g.symm, fun a b => ?_⟩
  rw [← hg, Equiv.trans_apply, Equiv.trans_apply, g.apply_symm_apply, g.apply_symm_apply, hf, hΓ]

/-- The adjacency numbers of a path are symmetric. -/
theorem pathAdj_comm {n : ℕ} (a b : Fin n) : onFin pathAdj n a b = onFin pathAdj n b a := by
  dsimp only [onFin, pathAdj]; split_ifs <;> omega

/-- The adjacency numbers of a fork are symmetric. -/
theorem forkAdj_comm {n : ℕ} (a b : Fin n) : onFin forkAdj n a b = onFin forkAdj n b a := by
  dsimp only [onFin, forkAdj]; split_ifs <;> omega

/-- **A diagram of Coxeter number `k + 2` is one of the models.** -/
theorem exists_model (hG : G.IsADEDiagram (k + 2)) :
    (∃ e : Fin (k + 1) ≃ V, ∀ a b, G.adj (e a) (e b) = onFin pathAdj (k + 1) a b) ∨
    (∃ m, 4 ≤ m ∧ k = 2 * m - 4 ∧ G.UnderlyingIsomorphic (dynkinTypeD m) ∧
      ∃ e : Fin m ≃ V, ∀ a b, G.adj (e a) (e b) = onFin forkAdj m a b) ∨
    (k = 10 ∧ ∃ e : Fin 6 ≃ V, ∀ a b, G.adj (e a) (e b) = onFin (twigAdj 2 5) 6 a b) ∨
    (k = 16 ∧ G.UnderlyingIsomorphic (dynkinTypeE 7) ∧
      ∃ e : Fin 7 ≃ V, ∀ a b, G.adj (e a) (e b) = onFin (twigAdj 2 6) 7 a b) ∨
    (k = 28 ∧ ∃ e : Fin 8 ≃ V, ∀ a b, G.adj (e a) (e b) = onFin (twigAdj 2 7) 8 a b) := by
  have idIso : ∀ {W : Type} (B : W → W → ℕ), Iso B B := fun B => ⟨Equiv.refl _, fun _ _ => rfl⟩
  rcases hG with ⟨n, hn, hh, h⟩ | ⟨m, hm, hh, h⟩ | ⟨hh, h⟩ | ⟨hh, h⟩ | ⟨hh, h⟩
  · obtain rfl : n = k + 1 := by omega
    exact Or.inl (exists_equiv_of_underlyingIsomorphic
      (modelGraph (onFin pathAdj (k + 1)) pathAdj_comm) rfl
      (underlyingIsomorphic_dynkinTypeA hn (idIso _)) h)
  · have : NeZero m := ⟨by omega⟩
    exact Or.inr (Or.inl ⟨m, hm, by omega, h, exists_equiv_of_underlyingIsomorphic
      (modelGraph (onFin forkAdj m) forkAdj_comm) rfl
      (underlyingIsomorphic_dynkinTypeD hm (idIso _)) h⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨by omega, exists_equiv_of_underlyingIsomorphic
      (modelGraph (onFin (twigAdj 2 5) 6) (by decide)) rfl ?_ h⟩))
    refine underlyingIsomorphic_of_iso (idIso _) (Equiv.ofBijective (![4, 3, 2, 1, 0, 5] :
      Fin 6 → Fin (6 - 4 + 2 + 1 + 1)) (by decide)) ?_
    decide
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h, exists_equiv_of_underlyingIsomorphic
      (modelGraph (onFin (twigAdj 2 6) 7) (by decide)) rfl ?_ h⟩)))
    refine underlyingIsomorphic_of_iso (idIso _) (Equiv.ofBijective (![5, 4, 3, 2, 1, 0, 6] :
      Fin 7 → Fin (7 - 4 + 2 + 1 + 1)) (by decide)) ?_
    decide
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, exists_equiv_of_underlyingIsomorphic
      (modelGraph (onFin (twigAdj 2 7) 8) (by decide)) rfl ?_ h⟩)))
    refine underlyingIsomorphic_of_iso (idIso _) (Equiv.ofBijective (![6, 5, 4, 3, 2, 1, 0, 7] :
      Fin 8 → Fin (8 - 4 + 2 + 1 + 1)) (by decide)) ?_
    decide

/-- The index of a diagram of type `D` is an invariant of the diagram. -/
theorem dynkinTypeD_index_eq {m m' : ℕ} (hm : 4 ≤ m) (hm' : 4 ≤ m')
    (h : G.UnderlyingIsomorphic (dynkinTypeD m)) (h' : G.UnderlyingIsomorphic (dynkinTypeD m')) :
    m = m' := by
  obtain ⟨e, -⟩ := h
  obtain ⟨e', -⟩ := h'
  have := Fin.equiv_iff_eq.1 ⟨e.symm.trans e'⟩
  omega

variable [Fintype V] {v w : V} {N N' : ℕ → V → ℕ}

omit [Fintype V] in
/-- The data of a walk seen on a model. -/
theorem twistFree_relabel {n : ℕ} (e : Fin n ≃ V) (ht : TwistFree k N v) :
    TwistFree k (fun t j => N t (e j)) (e.symm v) := by
  intro t hle hne
  simp only [e.apply_symm_apply] at hne
  exact ht t hle hne

/-- **A diagram with a twist free vertex is neither `E₇` nor `D` of odd index.** -/
theorem not_excluded_of_twistFree (hG : G.IsADEDiagram (k + 2)) (hk : 1 ≤ k)
    (hN : IsWalk G.adj v k N) (ht : TwistFree k N v) :
    (¬ ∃ m, 5 ≤ m ∧ Odd m ∧ G.UnderlyingIsomorphic (dynkinTypeD m)) ∧
      ¬ G.UnderlyingIsomorphic (dynkinTypeE 7) := by
  have card : ∀ {n : ℕ} {D : PointedGraph (Fin n)}, G.UnderlyingIsomorphic D →
      Fintype.card V = n := fun {n} _ h => by
    obtain ⟨e, -⟩ := h
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hE : ∀ {n : ℕ} (_ : Fin n ≃ V), Fintype.card V = n := fun e => by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  rcases exists_model hG with ⟨e, he⟩ | ⟨m, hm, hkm, hD, e, he⟩ | ⟨hk', e, he⟩ |
      ⟨hk', -, e, he⟩ | ⟨hk', e, he⟩
  · -- a path has no vertex of valency three
    have deg : ∀ a : Fin (k + 1), ∀ b c d : Fin (k + 1), b ≠ c → b ≠ d → c ≠ d →
        ¬(onFin pathAdj (k + 1) a b ≠ 0 ∧ onFin pathAdj (k + 1) a c ≠ 0 ∧
          onFin pathAdj (k + 1) a d ≠ 0) := fun a b c d hbc hbd hcd hh => by
      obtain ⟨h1, h2, h3⟩ := hh
      simp only [ne_eq, Fin.ext_iff] at hbc hbd hcd
      simp only [onFin, pathAdj, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
        at h1 h2 h3
      omega
    have three : ∀ {p : ℕ} {D : PointedGraph (Fin p)} (a b c d : Fin p),
        G.UnderlyingIsomorphic D → b ≠ c → b ≠ d → c ≠ d →
          D.adj a b ≠ 0 → D.adj a c ≠ 0 → D.adj a d ≠ 0 → False := by
      intro p D a b c d h hbc hbd hcd h1 h2 h3
      obtain ⟨f, hf⟩ := h
      let g : Fin p → Fin (k + 1) := fun i => e.symm (f.symm i)
      have hg : ∀ x y, onFin pathAdj (k + 1) (g x) (g y) = D.adj x y := fun x y => by
        rw [← he, e.apply_symm_apply, e.apply_symm_apply, ← hf, f.apply_symm_apply,
          f.apply_symm_apply]
      have ginj : Function.Injective g := e.symm.injective.comp f.symm.injective
      exact deg (g a) (g b) (g c) (g d) (ginj.ne hbc) (ginj.ne hbd) (ginj.ne hcd)
        ⟨by rwa [hg], by rwa [hg], by rwa [hg]⟩
    refine ⟨?_, fun h => three (3 : Fin 7) 2 4 6 h (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)⟩
    rintro ⟨m, hm, -, h⟩
    obtain ⟨Γ, hΓ, eD⟩ : ∃ Γ : PointedGraph (Fin m),
        Γ.adj = onFin forkAdj m ∧ G.UnderlyingIsomorphic Γ := by
      have : NeZero m := ⟨by omega⟩
      obtain ⟨f, hf⟩ := exists_equiv_of_underlyingIsomorphic
        (modelGraph (onFin forkAdj m) forkAdj_comm) rfl
        (underlyingIsomorphic_dynkinTypeD (by omega) ⟨Equiv.refl _, fun _ _ => rfl⟩) h
      exact ⟨modelGraph (onFin forkAdj m) forkAdj_comm, rfl, f.symm, fun a b =>
        (hf _ _).symm.trans (by rw [f.apply_symm_apply, f.apply_symm_apply])⟩
    refine three (⟨2, by omega⟩ : Fin m) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ eD
      ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (simp only [ne_eq, Fin.ext_iff]; omega)
      | (rw [hΓ]; dsimp only [onFin, forkAdj]; split_ifs <;> omega)
  · subst hkm
    obtain ⟨he2, -⟩ := twistFree_fork hm (hN.relabel e he) (twistFree_relabel e ht)
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨m', hm', hodd, h⟩
      obtain rfl := dynkinTypeD_index_eq hm (by omega) hD h
      exact Nat.not_even_iff_odd.2 hodd he2
    · have h7 := card h
      rw [hE e] at h7
      obtain ⟨r, hr⟩ := he2
      omega
  · refine ⟨?_, fun h => by simpa [hE e] using card h⟩
    rintro ⟨m', hm', hodd, h⟩
    have := card h
    rw [hE e] at this
    obtain ⟨r, hr⟩ := hodd
    omega
  · subst hk'
    exact (not_twistFree_eSeven (hN.relabel e he) (twistFree_relabel e ht)).elim
  · refine ⟨?_, fun h => by simpa [hE e] using card h⟩
    rintro ⟨m', hm', hodd, h⟩
    have := card h
    rw [hE e] at this
    obtain ⟨r, hr⟩ := hodd
    omega

/-- **Two twist free vertices differ by an automorphism of the diagram.** -/
theorem exists_automorphism_of_twistFree (hG : G.IsADEDiagram (k + 2))
    (hN : IsWalk G.adj v k N) (ht : TwistFree k N v)
    (hN' : IsWalk G.adj w k N') (ht' : TwistFree k N' w) :
    ∃ σ : V ≃ V, σ v = w ∧ ∀ a b, G.adj (σ a) (σ b) = G.adj a b := by
  have lift : ∀ {n : ℕ} {B : Fin n → Fin n → ℕ} (e : Fin n ≃ V),
      (∀ a b, G.adj (e a) (e b) = B a b) →
      (∃ τ : Fin n ≃ Fin n, τ (e.symm v) = e.symm w ∧ ∀ a b, B (τ a) (τ b) = B a b) →
      ∃ σ : V ≃ V, σ v = w ∧ ∀ a b, G.adj (σ a) (σ b) = G.adj a b := by
    intro n B e he hτ
    obtain ⟨τ, hτv, hτ⟩ := hτ
    refine ⟨e.symm.trans (τ.trans e), by simp [hτv], fun a b => ?_⟩
    simp only [Equiv.trans_apply]
    rw [he, hτ, ← he, e.apply_symm_apply, e.apply_symm_apply]
  rcases exists_model hG with ⟨e, he⟩ | ⟨m, hm, rfl, -, e, he⟩ | ⟨rfl, e, he⟩ |
      ⟨rfl, -, e, he⟩ | ⟨rfl, e, he⟩
  · refine lift e he ?_
    have hv := twistFree_path (hN.relabel e he) (twistFree_relabel e ht)
    have hw := twistFree_path (hN'.relabel e he) (twistFree_relabel e ht')
    by_cases hvw : e.symm v = e.symm w
    · exact ⟨Equiv.refl _, hvw, fun _ _ => rfl⟩
    · refine ⟨Fin.revPerm, Fin.ext ?_, fun a b => path_rev k a b⟩
      simp only [Fin.ext_iff] at hvw
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
  · refine lift e he ?_
    obtain ⟨-, hv⟩ := twistFree_fork hm (hN.relabel e he) (twistFree_relabel e ht)
    obtain ⟨-, hw⟩ := twistFree_fork hm (hN'.relabel e he) (twistFree_relabel e ht')
    by_cases h4 : m = 4
    · subst h4
      obtain ⟨τ₁, h₁, hτ₁⟩ := forkFour_swap (e.symm v) (fun E => by
        simp only [Fin.ext_iff] at E; omega)
      obtain ⟨τ₂, h₂, hτ₂⟩ := forkFour_swap (e.symm w) (fun E => by
        simp only [Fin.ext_iff] at E; omega)
      refine ⟨τ₁.symm.trans τ₂, by rw [Equiv.trans_apply, ← h₁, τ₁.symm_apply_apply, h₂],
        fun a b => ?_⟩
      rw [Equiv.trans_apply, Equiv.trans_apply, hτ₂, ← hτ₁, τ₁.apply_symm_apply,
        τ₁.apply_symm_apply]
    · exact ⟨Equiv.refl _, Fin.ext (by simp only [Equiv.refl_apply]; omega), fun _ _ => rfl⟩
  · refine lift e he ?_
    obtain ⟨τ, h0, h4, hτ⟩ := eSix_swap
    rcases twistFree_eSix (hN.relabel e he) (twistFree_relabel e ht) with h | h <;>
      rcases twistFree_eSix (hN'.relabel e he) (twistFree_relabel e ht') with h' | h' <;>
      rw [h, h']
    · exact ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩
    · exact ⟨τ, h0, hτ⟩
    · exact ⟨τ, h4, hτ⟩
    · exact ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩
  · exact (not_twistFree_eSeven (hN.relabel e he) (twistFree_relabel e ht)).elim
  · refine lift e he ⟨Equiv.refl _, ?_, fun _ _ => rfl⟩
    rw [twistFree_eEight (hN.relabel e he) (twistFree_relabel e ht),
      twistFree_eEight (hN'.relabel e he) (twistFree_relabel e ht')]
    rfl

/-- The steps at which the walk of a twist free vertex returns, once at each of them, for each
kind of diagram. -/
def ReturnSteps (k : ℕ) (N : ℕ → V → ℕ) (v : V) : Prop :=
  (∀ n ≤ k, (N n v ≠ 0 ↔ n = 0) ∧ N n v ≤ 1) ∨
    (4 ∣ k ∧ 4 ≤ k ∧ ∀ n ≤ k, (N n v ≠ 0 ↔ n = 0 ∨ n = k) ∧ N n v ≤ 1) ∨
    (k = 10 ∧ ∀ n ≤ k, (N n v ≠ 0 ↔ n = 0 ∨ n = 6) ∧ N n v ≤ 1) ∨
    (k = 28 ∧ ∀ n ≤ k, (N n v ≠ 0 ↔ n = 0 ∨ n = 10 ∨ n = 18 ∨ n = 28) ∧ N n v ≤ 1)

/-- **A diagram that is not excluded has a twist free vertex.** -/
theorem exists_twistFree (hG : G.IsADEDiagram (k + 2))
    (hD : ¬ ∃ m, 5 ≤ m ∧ Odd m ∧ G.UnderlyingIsomorphic (dynkinTypeD m))
    (hE : ¬ G.UnderlyingIsomorphic (dynkinTypeE 7)) :
    ∃ v, ∀ N, IsWalk G.adj v k N → TwistFree k N v ∧ ReturnSteps k N v := by
  rcases exists_model hG with ⟨e, he⟩ | ⟨m, hm, rfl, hD', e, he⟩ | ⟨rfl, e, he⟩ |
      ⟨rfl, hE', -⟩ | ⟨rfl, e, he⟩
  · refine ⟨e 0, fun N hN => ?_⟩
    have h := hN.relabel e he
    rw [e.symm_apply_apply] at h
    exact ⟨twistFree_path_zero h, Or.inl (path_end_support h)⟩
  · have he2 : Even m := by
      by_contra hodd
      rcases eq_or_lt_of_le hm with h4 | h4
      · exact hodd (by rw [← h4]; decide)
      · exact hD ⟨m, h4, Nat.not_even_iff_odd.1 hodd, hD'⟩
    obtain ⟨v, hv⟩ : ∃ v : Fin m, (v : ℕ) + 1 = m := ⟨⟨m - 1, by omega⟩, by simp only; omega⟩
    refine ⟨e v, fun N hN => ?_⟩
    have h := hN.relabel e he
    rw [e.symm_apply_apply] at h
    obtain ⟨r, hr⟩ := he2
    exact ⟨twistFree_fork_end hm ⟨r, hr⟩ hv h,
      Or.inr (Or.inl ⟨by omega, by omega, forkLong_support hm hv h⟩)⟩
  · refine ⟨e 0, fun N hN => ?_⟩
    have h := hN.relabel e he
    rw [e.symm_apply_apply] at h
    exact ⟨twistFree_eSix_end h, Or.inr (Or.inr (Or.inl ⟨rfl, eSixEnd_support h⟩))⟩
  · exact (hE hE').elim
  · refine ⟨e 6, fun N hN => ?_⟩
    have h := hN.relabel e he
    rw [e.symm_apply_apply] at h
    exact ⟨twistFree_eEight_end h, Or.inr (Or.inr (Or.inr ⟨rfl, eEightLong_support h⟩))⟩

end SmallNormGraph
