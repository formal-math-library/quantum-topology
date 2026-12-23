/-
Framings and transported signs along linear equivalences of the spaces of sections.
-/
import Canon.InstantonFloer.Framing
import Canon.Lemmas.InstantonFloer.Framing

/-!
# Borders along linear equivalences

Linear equivalences of the unknowns and of the right-hand sides which carry the admitted sets to
the admitted sets and intertwine two maps carry framings to framings and keep relative signs and
transported signs.

* `FarTopology.InstantonClosed.BorderEquiv`: such a pair of equivalences.
* `BorderEquiv.isFraming_push_iff`, `BorderEquiv.relSign_push`, `BorderEquiv.transportSign_push`.
-/

open Set SingularInstanton

noncomputable section

namespace FarTopology.InstantonClosed

variable {U U' T T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U']
  [AddCommGroup T] [Module ℝ T] [AddCommGroup T'] [Module ℝ T']

/-- Linear equivalences of unknowns and right-hand sides under which admitted unknowns,
right-hand sides and forms correspond. -/
structure BorderEquiv (U0 : Set U) (T0 : Set T) (Q0 : Set (U → ℝ)) (U0' : Set U') (T0' : Set T')
    (Q0' : Set (U' → ℝ)) where
  /-- The equivalence of unknowns. -/
  unknown : U ≃ₗ[ℝ] U'
  /-- The equivalence of right-hand sides. -/
  rhs : T ≃ₗ[ℝ] T'
  mem_unknown : ∀ u, unknown u ∈ U0' ↔ u ∈ U0
  mem_rhs : ∀ w, rhs w ∈ T0' ↔ w ∈ T0
  mem_form : ∀ q : U → ℝ, (fun u => q (unknown.symm u)) ∈ Q0' ↔ q ∈ Q0

namespace BorderEquiv

variable {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)} {U0' : Set U'} {T0' : Set T'}
  {Q0' : Set (U' → ℝ)} (C : BorderEquiv U0 T0 Q0 U0' T0' Q0') {D : U → T} {D' : U' → T'}

/-- The border carried to the other spaces. -/
def push (b : Border U T) : Border U' T' :=
  ⟨b.m, b.n, fun j => C.rhs (b.ψ j), fun u => b.Q (C.unknown.symm u), b.M⟩

variable (hD : ∀ u, D' (C.unknown u) = C.rhs (D u))
include hD

/-- The intertwining read backwards. -/
theorem apply_eq (u' : U') : D' u' = C.rhs (D (C.unknown.symm u')) := by
  rw [← hD, LinearEquiv.apply_symm_apply]

/-- The extended equations correspond. -/
theorem extend_iff {μ ν : ℕ} (ψ : Fin μ → T) (Q : U → Fin ν → ℝ) (M : Matrix (Fin ν) (Fin μ) ℝ)
    (x : U' × (Fin μ → ℝ)) (w : T) (y : Fin ν → ℝ) :
    Border.extend D' (fun j => C.rhs (ψ j)) (fun u => Q (C.unknown.symm u)) M x = (C.rhs w, y) ↔
      Border.extend D ψ Q M (C.unknown.symm x.1, x.2) = (w, y) := by
  simp only [Border.extend, Prod.mk.injEq, C.apply_eq hD, ← map_smul, ← map_sum, ← map_add,
    C.rhs.injective.eq_iff]

/-- Unique solvability corresponds. -/
theorem existsUnique_iff {μ ν : ℕ} (ψ : Fin μ → T) (Q : U → Fin ν → ℝ)
    (M : Matrix (Fin ν) (Fin μ) ℝ) (w : T) (y : Fin ν → ℝ) :
    (∃! x : U' × (Fin μ → ℝ), x.1 ∈ U0' ∧
        Border.extend D' (fun j => C.rhs (ψ j)) (fun u => Q (C.unknown.symm u)) M x =
          (C.rhs w, y)) ↔
      ∃! x : U × (Fin μ → ℝ), x.1 ∈ U0 ∧ Border.extend D ψ Q M x = (w, y) := by
  refine ((C.unknown.toEquiv.prodCongr (Equiv.refl _)).existsUnique_congr ?_).symm
  intro x
  rw [C.extend_iff hD]
  simp [C.mem_unknown]

/-- The solutions correspond. -/
theorem solve_push {μ ν : ℕ} (ψ : Fin μ → T) (Q : U → Fin ν → ℝ) (M : Matrix (Fin ν) (Fin μ) ℝ)
    (w : T) (y : Fin ν → ℝ)
    (h : ∃! x : U × (Fin μ → ℝ), x.1 ∈ U0 ∧ Border.extend D ψ Q M x = (w, y)) :
    Border.solve D' U0' (fun j => C.rhs (ψ j)) (fun u => Q (C.unknown.symm u)) M (C.rhs w, y) =
      (C.unknown (Border.solve D U0 ψ Q M (w, y)).1, (Border.solve D U0 ψ Q M (w, y)).2) := by
  obtain ⟨h1, h2⟩ := Border.solve_spec h.exists
  exact Border.solve_eq ((C.existsUnique_iff hD ψ Q M w y).2 h)
    ⟨(C.mem_unknown _).2 h1, (C.extend_iff hD ψ Q M _ w y).2 (by simpa using h2)⟩

/-- **Framings correspond.** -/
theorem isFraming_push_iff (b : Border U T) :
    (C.push b).IsFraming D' U0' T0' Q0' ↔ b.IsFraming D U0 T0 Q0 := by
  refine and_congr (forall_congr' fun j => C.mem_rhs _)
    (and_congr (forall_congr' fun i => C.mem_form fun u => b.Q u i) (and_congr ?_ (and_congr ?_ ?_)))
  · refine ⟨fun h u hu v hv => ?_, fun h u hu v hv => ?_⟩
    · have h' := h (C.unknown u) ((C.mem_unknown _).2 hu) (C.unknown v) ((C.mem_unknown _).2 hv)
      change b.Q (C.unknown.symm (C.unknown u + C.unknown v)) =
        b.Q (C.unknown.symm (C.unknown u)) + b.Q (C.unknown.symm (C.unknown v)) at h'
      simp only [map_add, LinearEquiv.symm_apply_apply] at h'
      exact h'
    · show b.Q (C.unknown.symm (u + v)) = b.Q (C.unknown.symm u) + b.Q (C.unknown.symm v)
      rw [map_add]
      exact h _ ((C.mem_unknown _).1 (by simpa using hu)) _
        ((C.mem_unknown _).1 (by simpa using hv))
  · refine forall_congr' fun c => ⟨fun h u hu => ?_, fun h u hu => ?_⟩
    · have h' := h (C.unknown u) ((C.mem_unknown _).2 hu)
      change b.Q (C.unknown.symm (c • C.unknown u)) =
        c • b.Q (C.unknown.symm (C.unknown u)) at h'
      simp only [map_smul, LinearEquiv.symm_apply_apply] at h'
      exact h'
    · show b.Q (C.unknown.symm (c • u)) = c • b.Q (C.unknown.symm u)
      rw [map_smul]
      exact h _ ((C.mem_unknown _).1 (by simpa using hu))
  · refine ⟨fun h w hw y => ?_, fun h w hw y => ?_⟩
    · exact (C.existsUnique_iff hD b.ψ b.Q b.M w y).1 (h (C.rhs w) ((C.mem_rhs w).2 hw) y)
    · obtain ⟨w, rfl⟩ := C.rhs.surjective w
      exact (C.existsUnique_iff hD b.ψ b.Q b.M w y).2 (h w ((C.mem_rhs w).1 hw) y)

/-- The comparison matrices correspond. -/
theorem compMatrix_push {μ ν : ℕ} (ψ ψ' : Fin μ → T) (Q Q' : U → Fin ν → ℝ)
    (M M' : Matrix (Fin ν) (Fin μ) ℝ)
    (h : ∀ (w : T) (y : Fin ν → ℝ), ((∃ j, w = ψ j - ψ' j) ∨ w = 0) →
      ∃! x : U × (Fin μ → ℝ), x.1 ∈ U0 ∧ Border.extend D ψ' Q' M' x = (w, y)) :
    Border.compMatrix D' U0' (fun j => C.rhs (ψ j)) (fun j => C.rhs (ψ' j))
        (fun u => Q (C.unknown.symm u)) (fun u => Q' (C.unknown.symm u)) M M' =
      Border.compMatrix D U0 ψ ψ' Q Q' M M' := by
  ext l k
  simp only [Border.compMatrix, Matrix.of_apply]
  rcases k with j | i
  · have hs := C.solve_push hD ψ' Q' M' (ψ j - ψ' j) 0 (h _ _ (.inl ⟨j, rfl⟩))
    rw [map_sub] at hs
    simp only [Sum.elim_inl, hs, LinearEquiv.symm_apply_apply]
  · have hs := C.solve_push hD ψ' Q' M' 0 (Pi.single i (1 : ℝ)) (h _ _ (.inr rfl))
    rw [map_zero] at hs
    simp only [Sum.elim_inr, hs, LinearEquiv.symm_apply_apply]

omit hD in
/-- The vectors of a pushed border brought to a larger level. -/
theorem padψ_push (b : Border U T) (μ : ℕ) :
    (C.push b).padψ μ = fun j => C.rhs (b.padψ μ j) := by
  funext j
  change (if h : (j : ℕ) < b.m then C.rhs (b.ψ ⟨j, h⟩) else 0) =
    C.rhs (if h : (j : ℕ) < b.m then b.ψ ⟨j, h⟩ else 0)
  split <;> simp

variable (hT : ∀ w ∈ T0, ∀ w' ∈ T0, w - w' ∈ T0) (h0 : (0 : T) ∈ T0)
include hT h0

/-- **Relative signs correspond.** -/
theorem relSign_push (f g : Border U T) :
    relSign D' U0' T0' Q0' (C.push f) (C.push g) = relSign D U0 T0 Q0 f g := by
  simp only [relSign]
  by_cases hc : f.IsFraming D U0 T0 Q0 ∧ g.IsFraming D U0 T0 Q0 ∧ f.n + g.m = g.n + f.m
  · rw [if_pos hc, if_pos ⟨(C.isFraming_push_iff hD f).2 hc.1, (C.isFraming_push_iff hD g).2 hc.2.1,
      hc.2.2⟩]
    change (SignType.sign (Border.compMatrix D' U0' ((C.push f).padψ (f.m + g.m))
        ((C.push g).padψ (f.m + g.m)) (fun u => f.padQ (f.n + g.m) (C.unknown.symm u))
        (fun u => g.padQ (f.n + g.m) (C.unknown.symm u)) (f.padM (f.m + g.m) (f.n + g.m))
        (g.padM (f.m + g.m) (f.n + g.m))).det : ℤ) = _
    rw [C.padψ_push, C.padψ_push, C.compMatrix_push hD]
    intro w y hw
    have hψ : ∀ (b : Border U T), b.IsFraming D U0 T0 Q0 → ∀ μ (j : Fin μ), b.padψ μ j ∈ T0 :=
      fun b hb μ j => by
        unfold Border.padψ
        split
        exacts [hb.1 _, h0]
    have hwm : w ∈ T0 := by
      rcases hw with ⟨j, rfl⟩ | rfl
      exacts [hT _ (hψ f hc.1 _ j) _ (hψ g hc.2.1 _ j), h0]
    have key : ∀ μ ν, μ = g.m + f.m → ν = g.n + f.m → ∀ y : Fin ν → ℝ,
        ∃! x : U × (Fin μ → ℝ), x.1 ∈ U0 ∧
          Border.extend D (g.padψ μ) (g.padQ ν) (g.padM μ ν) x = (w, y) := by
      rintro μ ν rfl rfl y
      exact hc.2.1.existsUnique_pad f.m hwm y
    exact key _ _ (by omega) (by omega) y
  · rw [if_neg hc, if_neg fun h => hc
      ⟨(C.isFraming_push_iff hD f).1 h.1, (C.isFraming_push_iff hD g).1 h.2.1, h.2.2⟩]

omit hD in
/-- **Transported signs correspond.** -/
theorem transportSign_push {D : ℝ → U → T} {D' : ℝ → U' → T'}
    (hD : ∀ t u, D' t (C.unknown u) = C.rhs (D t u)) {f₀ f₁ : Border U T} {s : ℤ}
    (h : TransportSign D U0 T0 Q0 f₀ f₁ s) :
    TransportSign D' U0' T0' Q0' (C.push f₀) (C.push f₁) s := by
  obtain ⟨hl, N, r, g, h₀, h₁, hm, hg, hc, hs⟩ := h
  refine ⟨fun t ht => ?_, N, r, fun i => C.push (g i), h₀, h₁, hm,
    fun i t ht => (C.isFraming_push_iff (hD t) _).2 (hg i t ht), fun i w hw y => ?_, ?_⟩
  · obtain ⟨⟨E, hE, hlin⟩, F, hF⟩ := hl t ht
    refine ⟨⟨E.map C.unknown.toLinearMap, ?_, ?_⟩, F.map C.rhs.toLinearMap, ?_⟩
    · ext u'
      obtain ⟨u, rfl⟩ := C.unknown.surjective u'
      simp [C.mem_unknown, ← hE]
    · constructor
      · rintro ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩
        have := congrArg C.rhs (hlin.map_add ⟨u, hu⟩ ⟨v, hv⟩)
        simpa [← map_add, hD] using this
      · rintro c ⟨_, u, hu, rfl⟩
        have := congrArg C.rhs (hlin.map_smul c ⟨u, hu⟩)
        simpa [← map_smul, hD] using this
    · ext w'
      obtain ⟨w, rfl⟩ := C.rhs.surjective w'
      simp [C.mem_rhs, ← hF]
  · obtain ⟨w, rfl⟩ := C.rhs.surjective w
    obtain ⟨c₁, c₂⟩ := hc i w ((C.mem_rhs w).1 hw) y
    have hs' : ∀ t ∈ Icc (r i.castSucc) (r i.succ), _ := fun t ht =>
      C.solve_push (hD t) _ _ _ w y ((hg i t ht).2.2.2.2 w ((C.mem_rhs w).1 hw) y)
    refine ⟨c₁.congr fun t ht => congrArg Prod.snd (hs' t ht), fun q hq => ?_⟩
    have hq' : (fun u => q (C.unknown u)) ∈ Q0 := (C.mem_form _).1 (by simpa using hq)
    exact (c₂ _ hq').congr fun t ht => congrArg (fun x => q x.1) (hs' t ht)
  · simp only [C.relSign_push (hD _) hT h0]
    exact hs

end BorderEquiv

end FarTopology.InstantonClosed
