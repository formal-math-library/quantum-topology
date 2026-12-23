import Mathlib.Topology.Homotopy.HomotopyGroup

open Topology Topology.Homotopy unitInterval

namespace GenLoopComponents

variable {N X : Type*} [TopologicalSpace X] {x : X}

/-- Two generalized loops `p, q : Iᴺ → X` (sending the boundary of the cube to `x`) are homotopic
rel the boundary exactly when they are joined by a path in the generalized loop space `Ωᴺ X`.

See more: May, A Concise Course in Algebraic Topology, Ch. 9 §5; Ch. 9 §1.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
theorem homotopic_iff_joined (p q : Ω^ N X x) : GenLoop.Homotopic p q ↔ Joined p q := by
  constructor
  · rintro ⟨H⟩
    refine ⟨{
      toFun := fun t => ⟨⟨fun v => H (t, v), by fun_prop⟩,
        fun v hv => (H.eq_fst t hv).trans (p.2 v hv)⟩
      continuous_toFun := (ContinuousMap.continuous_of_continuous_uncurry _
        (show Continuous fun r : I × (I^N) => H (r.1, r.2) from H.continuous)).subtype_mk _
      source' := GenLoop.ext _ _ fun v => H.apply_zero v
      target' := GenLoop.ext _ _ fun v => H.apply_one v }⟩
  · rintro ⟨γ⟩
    exact ⟨{
      toFun := fun r => γ r.1 r.2
      continuous_toFun := (γ.continuous.comp continuous_fst).eval continuous_snd
      map_zero_left := fun v => by simp
      map_one_left := fun v => by simp
      prop' := fun t v hv => ((γ t).2 v hv).trans (p.2 v hv).symm }⟩

/-- `πₙ(X, x)` is the set of path components of `ΩⁿX`: the identity of generalized loops induces a
bijection from homotopy classes rel the boundary to path components.

See more: May, A Concise Course in Algebraic Topology, Ch. 9 §5; Ch. 9 §1.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
def equivZerothHomotopy (N : Type*) (X : Type*) [TopologicalSpace X] (x : X) :
    HomotopyGroup N X x ≃ ZerothHomotopy (Ω^ N X x) :=
  Quotient.congr (Equiv.refl _) fun p q => homotopic_iff_joined p q

/-- `equivZerothHomotopy` sends the class of a generalized loop to its path component.

See more: May, A Concise Course in Algebraic Topology, Ch. 9 §5; Ch. 9 §1.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
theorem equivZerothHomotopy_mk (p : Ω^ N X x) :
    equivZerothHomotopy N X x ⟦p⟧ = ZerothHomotopy.mk p :=
  rfl

/-- A homeomorphism `A ≅ B` induces a bijection of path components, `[a] ↦ [e a]`.

Original citation: Hatcher, Algebraic Topology, §4.3.
See more: Etingof, Lie groups and Lie algebras, arXiv:2201.09397.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
def zerothHomotopyCongr {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    ZerothHomotopy A ≃ ZerothHomotopy B :=
  Quotient.congr e.toEquiv fun a b =>
    ⟨fun h => h.map e.continuous, fun h => show Joined a b by
      simpa using h.map e.symm.continuous⟩

/-- A homeomorphism of generalized loop spaces `e : ΩᴹX ≅ ΩᴺY` induces a bijection of homotopy
groups `πₘ(X, x) → πₙ(Y, y)`, `[p] ↦ [e p]`.

Original citation: Hatcher, Algebraic Topology, §4.3.
See more: Etingof, Lie groups and Lie algebras, arXiv:2201.09397.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
def homotopyGroupCongr {M N Y : Type*} [TopologicalSpace Y] {y : Y}
    (e : Ω^ M X x ≃ₜ Ω^ N Y y) : HomotopyGroup M X x ≃ HomotopyGroup N Y y :=
  (equivZerothHomotopy M X x).trans
    ((zerothHomotopyCongr e).trans (equivZerothHomotopy N Y y).symm)

/-- `homotopyGroupCongr e` sends the class of `p` to the class of `e p`.

Original citation: Hatcher, Algebraic Topology, §4.3.
See more: Etingof, Lie groups and Lie algebras, arXiv:2201.09397.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
theorem homotopyGroupCongr_mk {M N Y : Type*} [TopologicalSpace Y] {y : Y}
    (e : Ω^ M X x ≃ₜ Ω^ N Y y) (p : Ω^ M X x) : homotopyGroupCongr e ⟦p⟧ = ⟦e p⟧ :=
  rfl

/-- The loop shift at the constant loop: `πₘ(ΩⁿX, const) ≅ πₘ⊕ₙ(X, x)`, `[p] ↦ [(u, v) ↦ p u v]`,
through the currying homeomorphism `Ωᵐ(ΩⁿX) ≅ Ωᵐ⊕ⁿX`.

See more: Friedl, Algebraic Topology I–VI, Corollary 112.15; iterated form: Miller, Lectures on
Algebraic Topology, after Definition 41.4; Mandell, Operads and operadic algebras in homotopy
theory, arXiv:1912.13047.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
def loopShiftSum (M N : Type*) (X : Type*) [TopologicalSpace X] (x : X) :
    HomotopyGroup M (Ω^ N X x) GenLoop.const ≃ HomotopyGroup (M ⊕ N) X x :=
  homotopyGroupCongr (GenLoop.genLoopGenLoopEquiv x)

/-- The loop shift in degrees: `πₖ(ΩY, const) ≅ πₖ₊₁(Y, y)`, the loop coordinate last.

See more: Friedl, Algebraic Topology I–VI, Corollary 112.15; iterated form: Miller, Lectures on
Algebraic Topology, after Definition 41.4; Mandell, Operads and operadic algebras in homotopy
theory, arXiv:1912.13047.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
def loopShift (k : ℕ) (Y : Type*) [TopologicalSpace Y] (y : Y) :
    HomotopyGroup (Fin k) (Ω^ (Fin 1) Y y) GenLoop.const ≃ HomotopyGroup (Fin (k + 1)) Y y :=
  (loopShiftSum (Fin k) (Fin 1) Y y).trans
    (homotopyGroupCongr (GenLoop.congr y finSumFinEquiv))

/-- The loop shift sends the class of the constant loop to the class of the constant loop.

See more: Friedl, Algebraic Topology I–VI, Corollary 112.15; iterated form: Miller, Lectures on
Algebraic Topology, after Definition 41.4; Mandell, Operads and operadic algebras in homotopy
theory, arXiv:1912.13047.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
theorem loopShift_const (k : ℕ) (Y : Type*) [TopologicalSpace Y] (y : Y) :
    loopShift k Y y ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ :=
  congrArg _ (GenLoop.ext _ _ fun _ => rfl)

/-- A homeomorphism `h : A ≅ B` with `h a = b` carries generalized loops at `a` to generalized loops
at `b`, `p ↦ h ∘ p`: a homeomorphism `ΩᴺA ≅ ΩᴺB`.

Original citation: Hatcher, Algebraic Topology, §4.3.
See more: Wikipedia, Loop space.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
def genLoopHomeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B)
    {a : A} {b : B} (hab : h a = b) : Ω^ N A a ≃ₜ Ω^ N B b where
  toFun p := ⟨(⟨h, h.continuous⟩ : C(A, B)).comp p.1,
    fun v hv => (congrArg h (p.2 v hv)).trans hab⟩
  invFun q := ⟨(⟨h.symm, h.symm.continuous⟩ : C(B, A)).comp q.1, fun v hv =>
    (congrArg h.symm (q.2 v hv)).trans (by rw [← hab, Homeomorph.symm_apply_apply])⟩
  left_inv p := GenLoop.ext _ _ fun v => h.symm_apply_apply (p v)
  right_inv q := GenLoop.ext _ _ fun v => h.apply_symm_apply (q v)
  continuous_toFun :=
    ((ContinuousMap.continuous_postcomp (⟨h, h.continuous⟩ : C(A, B))).comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((ContinuousMap.continuous_postcomp (⟨h.symm, h.symm.continuous⟩ : C(B, A))).comp
      continuous_subtype_val).subtype_mk _

/-- A homeomorphism `h : A ≅ B` with `h a = b` induces a bijection `πₙ(A, a) ≅ πₙ(B, b)`.

Original citation: Hatcher, Algebraic Topology, §4.3.
See more: Wikipedia, Loop space.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
def homotopyGroupOfHomeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (h : A ≃ₜ B) {a : A} {b : B} (hab : h a = b) : HomotopyGroup N A a ≃ HomotopyGroup N B b :=
  homotopyGroupCongr (genLoopHomeomorph h hab)

/-- Pointwise translation of based loops in a topological additive group `G`:
`q ↦ (s ↦ γ(s) + q(s))` for a loop `γ` at `0`, a homeomorphism of `ΩG` taking the constant loop
to `γ`.

Original citation: Hatcher, Algebraic Topology, §4.3.
See more: Wikipedia, Loop space.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
def loopTranslate {G : Type*} [TopologicalSpace G] [AddGroup G] [IsTopologicalAddGroup G]
    (γ : Ω^ (Fin 1) G 0) : Ω^ (Fin 1) G 0 ≃ₜ Ω^ (Fin 1) G 0 where
  toFun q := ⟨⟨fun v => γ.1 v + q.1 v, by fun_prop⟩, fun v hv => by
    simp [GenLoop.boundary γ v hv, GenLoop.boundary q v hv]⟩
  invFun q := ⟨⟨fun v => -γ.1 v + q.1 v, by fun_prop⟩, fun v hv => by
    simp [GenLoop.boundary γ v hv, GenLoop.boundary q v hv]⟩
  left_inv q := GenLoop.ext _ _ fun v => neg_add_cancel_left (γ.1 v) (q.1 v)
  right_inv q := GenLoop.ext _ _ fun v => add_neg_cancel_left (γ.1 v) (q.1 v)
  continuous_toFun := (ContinuousMap.continuous_of_continuous_uncurry _
    (show Continuous fun r : Ω^ (Fin 1) G 0 × (I^(Fin 1)) => γ.1 r.2 + r.1.1 r.2 by
      fun_prop)).subtype_mk _
  continuous_invFun := (ContinuousMap.continuous_of_continuous_uncurry _
    (show Continuous fun r : Ω^ (Fin 1) G 0 × (I^(Fin 1)) => -γ.1 r.2 + r.1.1 r.2 by
      fun_prop)).subtype_mk _

/-- `loopTranslate γ` takes the constant loop to `γ`.

Original citation: Hatcher, Algebraic Topology, §4.3.
See more: Wikipedia, Loop space.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
theorem loopTranslate_const {G : Type*} [TopologicalSpace G] [AddGroup G]
    [IsTopologicalAddGroup G] (γ : Ω^ (Fin 1) G 0) : loopTranslate γ GenLoop.const = γ :=
  GenLoop.ext _ _ fun v => show γ.1 v + 0 = γ.1 v from add_zero _

/-- The loop shift at every basepoint, for a topological additive group `G`:
`πₖ(ΩG, γ) ≅ πₖ₊₁(G, 0)`, by translating `γ` to the constant loop.

See more: Friedl, Algebraic Topology I–VI, Corollary 112.15; iterated form: Miller, Lectures on
Algebraic Topology, after Definition 41.4; Mandell, Operads and operadic algebras in homotopy
theory, arXiv:1912.13047.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
def loopShiftAt {G : Type*} [TopologicalSpace G] [AddGroup G] [IsTopologicalAddGroup G]
    (k : ℕ) (γ : Ω^ (Fin 1) G 0) :
    HomotopyGroup (Fin k) (Ω^ (Fin 1) G 0) γ ≃ HomotopyGroup (Fin (k + 1)) G 0 :=
  (homotopyGroupOfHomeomorph (loopTranslate γ) (loopTranslate_const γ)).symm.trans
    (loopShift k G 0)

/-- Through the loop shift, `πₖ(ΩY, const)` is nontrivial exactly when `πₖ₊₁(Y, y)` is.

See more: Friedl, Algebraic Topology I–VI, Corollary 112.15; iterated form: Miller, Lectures on
Algebraic Topology, after Definition 41.4; Mandell, Operads and operadic algebras in homotopy
theory, arXiv:1912.13047.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
theorem nontrivial_loop_iff (k : ℕ) (Y : Type*) [TopologicalSpace Y] (y : Y) :
    Nontrivial (HomotopyGroup (Fin k) (Ω^ (Fin 1) Y y) GenLoop.const) ↔
      Nontrivial (HomotopyGroup (Fin (k + 1)) Y y) :=
  (loopShift k Y y).nontrivial_congr

end GenLoopComponents
