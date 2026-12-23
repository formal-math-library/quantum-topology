/-
Transported signs of glued paths of linear maps, and of paths with constant orientation.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TransportHomotopy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SignAlgebra

/-!
# Transported signs of glued paths

When borders are glued to a fixed one, framing the glued maps with the same relative signs for
late parameters, the glued path transports with the sign of the piece.  When the orientation of a
moving border is locally constant the path transports it to itself.  Exchanging the first two of
three borders gives the sign of exchanging their unknowns and equations.

* `FarTopology.InstantonClosed.relSign_append_swap`.
* `FarTopology.InstantonClosed.eventually_transportSign_glue`.
* `FarTopology.InstantonClosed.transportSign_one_of_locallyConstant`.
-/

open Set Filter Topology
open SingularInstanton (Border relSign TransportSign relSign_comm)

noncomputable section

namespace FarTopology.InstantonClosed

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- A permutation which exchanges two blocks, with its sign. -/
theorem exists_blockSwap (a b : ℕ) : ∃ σ : Equiv.Perm (Fin (b + a)),
    (∀ i : Fin a, σ (Fin.cast (add_comm a b) (Fin.castAdd b i)) = Fin.natAdd b i) ∧
      (∀ i : Fin b, σ (Fin.cast (add_comm a b) (Fin.natAdd a i)) = Fin.castAdd a i) ∧
      (Equiv.Perm.sign σ : ℤ) = (-1) ^ (a * b) := by
  refine ⟨(finRotate (b + a)) ^ b, fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.ext ?_
    rw [FloerAnalysis.Orientation.val_finRotate_pow]
    simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
    rw [Nat.mod_eq_of_lt (by omega), add_comm]
  · refine Fin.ext ?_
    rw [FloerAnalysis.Orientation.val_finRotate_pow]
    simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
    rw [show a + (i : ℕ) + b = (b + a) + i by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [add_comm b a, FloerAnalysis.Orientation.sign_finRotate_pow, mul_comm]

/-- A permutation which exchanges the first two of three blocks, with its sign. -/
theorem exists_blockSwap_append (a b c : ℕ) : ∃ σ : Equiv.Perm (Fin (b + a + c)),
    (∀ i : Fin a, σ (Fin.cast (by rw [add_comm a b]) (Fin.castAdd c (Fin.castAdd b i))) =
        Fin.castAdd c (Fin.natAdd b i)) ∧
      (∀ i : Fin b, σ (Fin.cast (by rw [add_comm a b]) (Fin.castAdd c (Fin.natAdd a i))) =
        Fin.castAdd c (Fin.castAdd a i)) ∧
      (∀ i : Fin c, σ (Fin.cast (by rw [add_comm a b]) (Fin.natAdd (a + b) i)) =
        Fin.natAdd (b + a) i) ∧
      (Equiv.Perm.sign σ : ℤ) = (-1) ^ (a * b) := by
  obtain ⟨σ, h₁, h₂, h₃⟩ := exists_blockSwap a b
  refine ⟨finSumFinEquiv.permCongr (Equiv.sumCongr σ (Equiv.refl _)), fun i => ?_, fun i => ?_,
    fun i => ?_, by simp [h₃]⟩
  · rw [show Fin.cast _ (Fin.castAdd c (Fin.castAdd b i)) =
      Fin.castAdd c (Fin.cast (add_comm a b) (Fin.castAdd b i)) from Fin.ext rfl]
    simp [h₁]
  · rw [show Fin.cast _ (Fin.castAdd c (Fin.natAdd a i)) =
      Fin.castAdd c (Fin.cast (add_comm a b) (Fin.natAdd a i)) from Fin.ext rfl]
    simp only [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
      Sum.map_inl, h₂, finSumFinEquiv_apply_left]
  · rw [show Fin.cast _ (Fin.natAdd (a + b) i) = Fin.natAdd (b + a) i from
      Fin.ext (by simp)]
    simp

/-- **The first two of three borders exchanged.** -/
theorem relSign_append_swap {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u)
    {x y z : Border U T} (h : ((x.append y).append z).IsFraming D U0 T0 Q0) :
    ((y.append x).append z).IsFraming D U0 T0 Q0 ∧
      relSign D (U0 : Set U) T0 Q0 ((x.append y).append z) ((y.append x).append z) =
        (-1) ^ (x.m * y.m + x.n * y.n) := by
  obtain ⟨m, n, ψ, Q, M⟩ := x
  obtain ⟨m', n', φ, R, N⟩ := y
  obtain ⟨m'', n'', χ, S, K⟩ := z
  set L : Border U T := Border.append (Border.append ⟨m', n', φ, R, N⟩ ⟨m, n, ψ, Q, M⟩)
    ⟨m'', n'', χ, S, K⟩
  set L' : Border U T := Border.append (Border.append ⟨m, n, ψ, Q, M⟩ ⟨m', n', φ, R, N⟩)
    ⟨m'', n'', χ, S, K⟩
  have hm : L.m = L'.m := show m' + m + m'' = m + m' + m'' by omega
  have hn : L.n = L'.n := show n' + n + n'' = n + n' + n'' by omega
  obtain ⟨σ, s₁, s₂, s₃, hσ⟩ := exists_blockSwap_append m' m m''
  obtain ⟨π, p₁, p₂, p₃, hπ⟩ := exists_blockSwap_append n' n n''
  have h1 : ∀ j, L.ψ j = L'.ψ (σ (Fin.cast hm j)) := fun j => by
    change Fin (m' + m + m'') at j
    show Fin.append (Fin.append φ ψ) χ j = Fin.append (Fin.append ψ φ) χ (σ (Fin.cast _ j))
    refine Fin.addCases (fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j) (fun j => ?_) j <;>
      simp [s₁, s₂, s₃]
  have h2 : ∀ u i, L.Q u i = L'.Q u (π (Fin.cast hn i)) := fun u i => by
    change Fin (n' + n + n'') at i
    show Fin.append (Fin.append (R u) (Q u)) (S u) i =
      Fin.append (Fin.append (Q u) (R u)) (S u) (π (Fin.cast _ i))
    refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) (fun i => ?_) i <;>
      simp [p₁, p₂, p₃]
  have h3 : ∀ i j, L.M i j = L'.M (π (Fin.cast hn i)) (σ (Fin.cast hm j)) := fun i j => by
    change Fin (n' + n + n'') at i
    change Fin (m' + m + m'') at j
    refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j) (fun j => ?_) j <;>
        simp [L, L', Border.append, Border.M, p₁, p₂, p₃, s₁, s₂, s₃]
  refine ⟨FloerAnalysis.Orientation.isFraming_reindex (f := L) (g := L') ((finCongr hm).trans σ)
    ((finCongr hn).trans π) h1 h2 h3 h, ?_⟩
  rw [relSign_comm hD, FloerAnalysis.Orientation.relSign_reindex hD hm hn σ π h1 h2 h3 h]
  refine (congrArg₂ (· * ·) hπ hσ).trans ?_
  show (-1 : ℤ) ^ (n' * n) * (-1) ^ (m' * m) = (-1) ^ (m * m' + n * n')
  rw [← pow_add, mul_comm n', mul_comm m', add_comm]

/-- **A glued path transports with the sign of its piece.**  Borders of the piece, glued at late
parameters, frame the glued maps continuously and keep their relative signs. -/
theorem eventually_transportSign_glue {U' T' X : Type*} [AddCommGroup U'] [Module ℝ U']
    [AddCommGroup T'] [Module ℝ T'] {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'}
    {Q0' : Set (U' → ℝ)} {l : Filter X} {D₁ : ℝ → U → T} {D : X → ℝ → U' → T'}
    (glue : X → Border U T → Border U' T')
    (hlin : ∀ᶠ x in l, ∀ r ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0' => D x r u)
    (hframe : ∀ g a b, Icc a b ⊆ Icc (0 : ℝ) 1 →
      IsContinuousFraming D₁ (U0 : Set U) T0 Q0 (Icc a b) g →
      ∀ᶠ x in l, IsContinuousFraming (D x) (U0' : Set U') T0' Q0' (Icc a b) (glue x g))
    (hsign : ∀ r ∈ Icc (0 : ℝ) 1, ∀ g g' : Border U T, g.IsFraming (D₁ r) U0 T0 Q0 →
      g'.IsFraming (D₁ r) U0 T0 Q0 → ∀ᶠ x in l,
        relSign (D x r) (U0' : Set U') T0' Q0' (glue x g) (glue x g') =
          relSign (D₁ r) (U0 : Set U) T0 Q0 g g')
    {f₀ f₁ : Border U T} {s : ℤ} (h : TransportSign D₁ (U0 : Set U) T0 Q0 f₀ f₁ s)
    (hf₀ : f₀.IsFraming (D₁ 0) U0 T0 Q0) (hf₁ : f₁.IsFraming (D₁ 1) U0 T0 Q0) :
    ∀ᶠ x in l, TransportSign (D x) (U0' : Set U') T0' Q0' (glue x f₀) (glue x f₁) s := by
  obtain ⟨-, N, r, g, h0, h1, hm, hfr, hc, rfl⟩ := h
  have hr : ∀ i, r i ∈ Icc (0 : ℝ) 1 := SingularInstanton.mem_Icc_of_subdivision h0 h1 hm
  have hsub : ∀ i : Fin (N + 1), Icc (r i.castSucc) (r i.succ) ⊆ Icc 0 1 := fun i =>
    Icc_subset_Icc (hr _).1 (hr _).2
  have hle : ∀ i : Fin (N + 1), r i.castSucc ≤ r i.succ := fun i =>
    hm.monotone (Fin.castSucc_le_succ i)
  have e0 := hfr 0 0 ⟨le_of_eq h0, (hr _).1⟩
  have e1 := hfr (Fin.last N) 1 ⟨(hr _).2, by rw [Fin.succ_last, h1]⟩
  filter_upwards [hlin, eventually_all.2 fun i => hframe _ _ _ (hsub i) ⟨hfr i, hc i⟩,
    hsign 0 ⟨le_rfl, zero_le_one⟩ _ _ hf₀ e0, hsign 1 ⟨zero_le_one, le_rfl⟩ _ _ e1 hf₁,
    eventually_all.2 fun i : Fin N => hsign _ (hr i.succ.castSucc) _ _
      (hfr i.castSucc _ ⟨hle i.castSucc, le_rfl⟩) (hfr i.succ _ ⟨le_rfl, hle i.succ⟩)]
    with x hxl hxf hx0 hx1 hxi
  refine ⟨fun t ht => SingularInstanton.IsLinearOn.of_isLinearMap (hxl t ht), N, r,
    fun i => glue x (g i), h0, h1, hm, fun i t ht => (hxf i).1 t ht, fun i => (hxf i).2, ?_⟩
  rw [hx0, hx1, Finset.prod_congr rfl fun i _ => hxi i]

/-- **A border of locally constant orientation is transported to itself.** -/
theorem transportSign_one_of_locallyConstant {D : ℝ → U → T}
    (hlin : ∀ t ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ g, ∃ S ∈ 𝓝[Icc (0 : ℝ) 1] t,
      IsContinuousFraming D U0 T0 Q0 S g)
    (f : ℝ → Border U T)
    (hf : ∀ σ₀ ∈ Icc (0 : ℝ) 1, ∃ b, ∃ S ∈ 𝓝[Icc (0 : ℝ) 1] σ₀,
      IsContinuousFraming D U0 T0 Q0 S b ∧ ∀ σ ∈ S, (f σ).IsFraming (D σ) U0 T0 Q0 ∧
        relSign (D σ) U0 T0 Q0 (f σ) b = relSign (D σ₀) U0 T0 Q0 (f σ₀) b) :
    TransportSign D U0 T0 Q0 (f 0) (f 1) 1 := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfr : ∀ σ ∈ Icc (0 : ℝ) 1, (f σ).IsFraming (D σ) U0 T0 Q0 := fun σ hσ => by
    obtain ⟨b, S, hS, -, hb⟩ := hf σ hσ
    exact (hb σ (mem_of_mem_nhdsWithin hσ hS)).1
  obtain ⟨v, -, hv⟩ := exists_transportSign_of_local hlin hloc (hfr 0 hI0) (hfr 1 hI1)
  have hself : SingularInstanton.relSign (D 0) (U0 : Set U) T0 Q0 (f 0) (f 0) = 1 :=
    SingularInstanton.relSign_self (hfr 0 hI0) U0.zero_mem T0.zero_mem
      (by simpa using (hlin 0 hI0).map_zero)
  have hconst : TransportSign (fun _ => D 0) (U0 : Set U) T0 Q0 (f 0) (f 0) 1 := by
    refine ⟨fun _ _ => SingularInstanton.IsLinearOn.of_isLinearMap (hlin 0 hI0), 0, ![0, 1],
      fun _ => f 0, rfl, rfl, ?_, fun _ _ _ => hfr 0 hI0,
      fun _ _ _ _ => ⟨continuousOn_const, fun _ _ => continuousOn_const⟩, by simp [hself]⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hmul : ∀ p : ℝ × ℝ, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → p.1 * p.2 ∈ Icc (0 : ℝ) 1 :=
    fun p hp => ⟨mul_nonneg hp.1.1 hp.2.1, mul_le_one₀ hp.1.2 hp.2.1 hp.2.2⟩
  have key := transportSign_eq_of_square (D := fun p : ℝ × ℝ => D (p.1 * p.2))
    (f₀ := fun _ => f 0) (f₁ := f) (s := 1) (s' := v)
    (fun p hp => hlin _ (hmul p hp))
    (fun p hp => by
      obtain ⟨g, S, hS, hg⟩ := hloc _ (hmul p hp)
      refine ⟨g, (fun q : ℝ × ℝ => q.1 * q.2) ⁻¹' S, ?_,
        hg.comp continuous_mul.continuousOn fun _ hq => hq⟩
      exact continuous_mul.continuousWithinAt.tendsto_nhdsWithin hmul hS)
    (fun σ₀ _ => ⟨f 0, univ, univ_mem, ⟨fun _ _ => by simpa using hfr 0 hI0,
      fun _ _ _ => by simpa using ⟨continuous_const, fun _ _ => continuous_const⟩⟩,
      fun σ _ => ⟨by simpa using hfr 0 hI0, by simp⟩⟩)
    (fun σ₀ hσ₀ => by
      obtain ⟨b, S, hS, hbc, hb⟩ := hf σ₀ hσ₀
      refine ⟨b, S ∩ Icc 0 1, inter_mem hS self_mem_nhdsWithin,
        by simpa using hbc.comp (γ := id) continuousOn_id fun σ hσ => hσ.1, fun σ hσ => ?_⟩
      refine ⟨by simpa using (hb σ hσ.1).1, ?_⟩
      have h := (hb σ hσ.1).2
      rw [relSign_comm (hlin σ hσ.2) (f := f σ), relSign_comm (hlin σ₀ hσ₀) (f := f σ₀)] at h
      simpa using h)
    (by simpa using hconst) (by simpa using hv)
  rwa [key]

end FarTopology.InstantonClosed

end
