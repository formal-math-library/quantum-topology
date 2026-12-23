/-
The universal construction of Blanchet, Habegger, Masbaum and Vogel for surfaces with p₁-structure.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.P1.Caps
import Canon.Lemmas.Bordism.P1.DefectIntegral
import Canon.Lemmas.Bordism.P1.LinkTheory
import Canon.Lemmas.Bordism.P1.Proofs.ExchangeInvariant
import Canon.Lemmas.Checks.WRT.Proofs.StateSpace
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.SkeinMap

/-!
# The state spaces of surfaces with `p₁`-structure

The invariant `θ_p` of closed 3-manifolds with `p₁`-structure and a framed link, and the vector
space that the universal construction makes of it for a surface with `p₁`-structure.  At a root of
unity of order `2p` this space is `WRT.StateSpace`, the one of the surface with a Lagrangian
subspace, for every such subspace: the vector of a 3-manifold with `p₁`-structure is a multiple of
that of the 3-manifold with the weight zero.

## Main definitions

* `WRT.IsP1Value p A κ X L z`: the number `z` is the value of `θ_p` on `X` with the link `L`.
* `WRT.P1StateSpace p A κ S`, `WRT.P1StateSpace.mk p A κ M L`: the space of the surface `S`, and the
  vector of a 3-manifold `M` with boundary `S` and a framed link `L`.
* `WRT.P1StateSpace.equiv`: the isomorphism with the space for a Lagrangian subspace.

## Main results

* `WRT.existsUnique_isP1Value`: the invariant has exactly one value.
* `WRT.p1StateKernel_eq_ker`: the same combinations vanish in the two spaces.
-/

open scoped Manifold ContDiff
open BordismB Manifold

noncomputable section

namespace WRT

/-- The number `z` is the value of the quantum invariant `θ_p`, at the unit `A`, of the closed
oriented 3-manifold `X` with `p₁`-structure and the framed link `L` in it: `κ ^ (-h)` times the
value of the manifold without `p₁`-structure, for the Hirzebruch defect `h` of the structure. -/
def IsP1Value (p : ℕ) (A κ : ℂˣ) (X : P1Cobordism P1Surface.empty P1Surface.empty)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.bordism.carrier) (z : ℂ) : Prop :=
  ∃ (h : ℤ) (w : ℂ), X.defect = h ∧ IsExtendedValue p A (X.ext emptyLagr emptyLagr 0) L w ∧
    z = (κ ^ (-h) : ℂˣ) * w

/-- The compact oriented 3-manifolds with boundary `S`, with `p₁`-structure and a framed link. -/
abbrev P1Filling (S : P1Surface) : Type 1 :=
  Σ M : P1Cobordism P1Surface.empty S, Skein.FramedLink (𝓡∂ (2 + 1)) M.bordism.carrier

/-- The number `z` is the value of `θ_p` on a gluing of `M` and `N` along `S`, with the union of the
two framed links. -/
def IsP1GluedValue (p : ℕ) (A κ : ℂˣ) {S : P1Surface} (M : P1Cobordism P1Surface.empty S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.bordism.carrier) (N : P1Cobordism S P1Surface.empty)
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.bordism.carrier) (z : ℂ) : Prop :=
  ∃ (X : P1Cobordism P1Surface.empty P1Surface.empty)
    (LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.bordism.carrier)
    (j₁ : M.bordism.carrier → X.bordism.carrier) (j₂ : N.bordism.carrier → X.bordism.carrier),
    M.IsGluing N X j₁ j₂ ∧ (LX : Set X.bordism.carrier) =
      j₁ '' (L : Set M.bordism.carrier) ∪ j₂ '' (K : Set N.bordism.carrier) ∧
    IsP1Value p A κ X LX z

/-- The formal combinations of 3-manifolds with boundary `S` that `θ_p` cannot tell from zero after
gluing. -/
def p1StateKernel (p : ℕ) (A κ : ℂˣ) (S : P1Surface) : Submodule ℂ (P1Filling S →₀ ℂ) :=
  ⨅ (N : P1Cobordism S P1Surface.empty) (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.bordism.carrier)
    (z : {z : P1Filling S → ℂ // ∀ M, IsP1GluedValue p A κ M.1 M.2 N K (z M)}),
    LinearMap.ker (Finsupp.linearCombination ℂ z.1)

/-- The vector space `V_p(S)` of a surface with `p₁`-structure, given by the universal construction
applied to `θ_p`. -/
def P1StateSpace (p : ℕ) (A κ : ℂˣ) (S : P1Surface) : Type 1 :=
  (P1Filling S →₀ ℂ) ⧸ p1StateKernel p A κ S
deriving AddCommGroup, Module ℂ

/-- The vector `[M, L]` of `V_p(S)`. -/
def P1StateSpace.mk (p : ℕ) (A κ : ℂˣ) {S : P1Surface} (M : P1Cobordism P1Surface.empty S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.bordism.carrier) : P1StateSpace p A κ S :=
  Submodule.Quotient.mk (Finsupp.single (⟨M, L⟩ : P1Filling S) 1)

variable {p : ℕ} {A κ : ℂˣ}

/-- The Hirzebruch defect of a closed manifold is an integer. -/
theorem exists_int_defect_eq (X : P1Cobordism P1Surface.empty P1Surface.empty) :
    ∃ h : ℤ, X.defect = h := by
  obtain ⟨M, _, _, _, _, o, ψ, hψ, hc, hd⟩ := exists_isHirzebruchDefect_comap X.bordism.orientation
  exact (hd X.p1Structure).exists_int_eq

/-- **The invariant `θ_p`** has exactly one value on every closed manifold. -/
theorem existsUnique_isP1Value (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (X : P1Cobordism P1Surface.empty P1Surface.empty)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.bordism.carrier) : ∃! z, IsP1Value p A κ X L z := by
  obtain ⟨h, hh⟩ := exists_int_defect_eq X
  obtain ⟨w, hw, hu⟩ := existsUnique_isExtendedValue hp hA (X.ext emptyLagr emptyLagr 0) L
  refine ⟨_, ⟨h, w, hh, hw, rfl⟩, ?_⟩
  rintro _ ⟨h', w', hh', hw', rfl⟩
  rw [hu w' hw', show h' = h by exact_mod_cast hh'.symm.trans hh]

/-- Scalars that take the action of the weights away, with the powers of `κ` on closed
manifolds. -/
theorem exists_p1Scalars_kappa (hκ : (κ : ℂ) ^ 3 = kappa p A) :
    ∃ C : P1Scalars (kappa p A), ∀ (X : P1Cobordism P1Surface.empty P1Surface.empty) (h : ℤ),
      X.defect = h → C.c X emptyLagr emptyLagr = (κ ^ (-h) : ℂˣ) := by
  obtain ⟨l, hl⟩ : ∃ l, Complex.exp l = κ := ⟨_, Complex.exp_log κ.ne_zero⟩
  obtain ⟨C, hC⟩ := P1Cobordism.exists_p1Scalars_of_caps P1Cobordism.isExchangeInvariant_defect
    (fun S => (nonempty_p1Cobordism_from_empty S).some)
    (fun S => (nonempty_p1Cobordism_to_empty S).some) (3 * l)
  have h3 : Complex.exp (3 * l) = kappa p A := by
    rw [← hκ, ← hl, ← Complex.exp_nat_mul]
    norm_num
  rw [← h3]
  refine ⟨C, fun X h hh => (hC X).trans ?_⟩
  rw [Units.val_zpow_eq_zpow_val, ← hl, ← Complex.exp_int_mul, hh]
  push_cast
  ring_nf

/-- A change of the weight multiplies a value by a power of `κ`. -/
theorem IsExtendedValue.weight_add {E E' : ExtendedSurface} {X : ExtendedBordismB E E'}
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} {z : ℂ} (h : IsExtendedValue p A X L z)
    (hκ : kappa p A ≠ 0) (k : ℤ) :
    IsExtendedValue p A (⟨X.toBordismB, X.weight + k⟩ : ExtendedBordismB E E') L
      (kappa p A ^ k * z) := by
  obtain ⟨hE, hE', n, U, v, h₁, h₂, h₃, h₄, hz⟩ := h
  exact ⟨hE, hE', n, U, v, h₁, h₂, h₃, h₄, by rw [hz, ← mul_assoc, ← zpow_add₀ hκ, add_comm]⟩

/-- The diffeomorphism of two surfaces without points. -/
def emptyDiffeo (M N : BordismB.ClosedOrientedManifold 2) [IsEmpty M.carrier] [IsEmpty N.carrier] :
    M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier :=
  ⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- **Ends without points and weights** change a value on a gluing by a power of `κ`. -/
theorem IsGluedValue.relabel {E E₀ S E' E₀' : ExtendedSurface} [IsEmpty E.surface.carrier]
    [IsEmpty E₀.surface.carrier] [IsEmpty E'.surface.carrier] [IsEmpty E₀'.surface.carrier]
    {M : ExtendedBordismB E S} {L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier}
    {N : ExtendedBordismB S E'} {K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier} {z : ℂ}
    (h : IsGluedValue p A M L N K z) (hκ : kappa p A ≠ 0)
    (f : E₀.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E.surface.carrier)
    (hf : E₀.surface.orientation.Preserves E.surface.orientation f)
    (g : E'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E₀'.surface.carrier)
    (hg : E'.surface.orientation.Preserves E₀'.surface.orientation g) (k l : ℤ) :
    IsGluedValue p A (⟨M.toBordismB.relabelIn f hf, k⟩ : ExtendedBordismB E₀ S) L
      (⟨N.toBordismB.relabelOut g hg, l⟩ : ExtendedBordismB S E₀') K
      (kappa p A ^ (k - M.weight + (l - N.weight)) * z) := by
  obtain ⟨X, LX, j₁, j₂, ⟨hX, β, hβ, hw⟩, hL, hz⟩ := h
  obtain ⟨-, -, n, U, v, h₁, h₂, h₃, h₄, hz⟩ := hz
  refine ⟨⟨(X.toBordismB.relabelIn f hf).relabelOut g hg,
    X.weight + (k - M.weight + (l - N.weight))⟩, LX, j₁, j₂,
    ⟨(hX.relabelIn f hf).relabelOut g hg, β, hβ, ?_⟩, hL, inferInstance, inferInstance, n, U, v,
    h₁, h₂, h₃, h₄, ?_⟩
  · have h₁ : (M.toBordismB.relabelIn f hf).pushLagrangian E₀.lagrangian =
        M.toBordismB.pushLagrangian E.lagrangian :=
      (pullLagrangian_of_isEmpty (M.toBordismB.relabelIn f hf).reverse _).trans
        (pullLagrangian_of_isEmpty M.toBordismB.reverse _).symm
    have h₂ : (N.toBordismB.relabelOut g hg).pullLagrangian E₀'.lagrangian =
        N.toBordismB.pullLagrangian E'.lagrangian :=
      (pullLagrangian_of_isEmpty _ _).trans (pullLagrangian_of_isEmpty N.toBordismB _).symm
    rw [h₁, h₂, hw]
    ring
  · rw [hz, ← mul_assoc, ← zpow_add₀ hκ, add_comm]

open Checks.WRT

variable (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {C : P1Scalars (kappa p A)}
  {S T : P1Surface}

include hp hA

/-- The number of a vector and a bordism to a surface without points. -/
def StateSpace.eval {S : ExtendedSurface} (N : Cofilling S) : StateSpace p A S →ₗ[ℂ] ℂ :=
  (stateKernel p A S).liftQ (Finsupp.linearCombination ℂ (gluedValue hp hA N)) (by
    rw [stateKernel_eq_ker hp hA]
    intro a ha
    have h := LinearMap.congr_fun (LinearMap.mem_ker.1 ha) (Finsupp.single N 1)
    rwa [LinearMap.flip_apply, UniversalConstruction.pairing, Finsupp.linearCombination_single,
      one_smul] at h)

/-- The number of a generator. -/
theorem StateSpace.eval_mk {S E : ExtendedSurface} [IsEmpty E.surface.carrier] (N : Cofilling S)
    (M : ExtendedBordismB E S) (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) :
    StateSpace.eval hp hA N (StateSpace.mk p A M L) =
      gluedValue hp hA N ⟨⟨E, inferInstance⟩, M, L⟩ :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

/-- A vector whose numbers are zero is zero. -/
theorem StateSpace.eq_zero_of_eval {S : ExtendedSurface} {x : StateSpace p A S}
    (h : ∀ N, StateSpace.eval hp hA N x = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  rw [stateKernel_eq_ker hp hA]
  refine LinearMap.mem_ker.2 (Finsupp.lhom_ext fun N c => ?_)
  rw [LinearMap.flip_apply, UniversalConstruction.pairing, Finsupp.linearCombination_single,
    LinearMap.smul_apply]
  exact (congrArg (c • ·) (h N)).trans (smul_zero c)

/-- **An end without points and the weight** change a vector by a power of `κ`. -/
theorem StateSpace.mk_relabelIn {E E₀ S : ExtendedSurface} [IsEmpty E.surface.carrier]
    [IsEmpty E₀.surface.carrier] (M : ExtendedBordismB E S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
    (f : E₀.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E.surface.carrier)
    (hf : E₀.surface.orientation.Preserves E.surface.orientation f) (k : ℤ) :
    StateSpace.mk p A (⟨M.toBordismB.relabelIn f hf, k⟩ : ExtendedBordismB E₀ S) L =
      kappa p A ^ (k - M.weight) • StateSpace.mk p A M L := by
  refine mk_single_eq_smul hp hA fun N => ?_
  have := N.1.2
  have h := ((Checks.WRT.isGluedValue_iff hp hA N ⟨⟨E, inferInstance⟩, M, L⟩ _).2 rfl).relabel
    (Checks.WRT.kappa_ne_zero hp hA) f hf (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) k N.2.1.weight
  rw [sub_self, add_zero] at h
  exact ((Checks.WRT.isGluedValue_iff hp hA N
    ⟨⟨E₀, inferInstance⟩, ⟨M.toBordismB.relabelIn f hf, k⟩, L⟩ _).1 h).symm

variable (C) in
/-- The vector of a filling with `p₁`-structure in the space of the surface with a Lagrangian
subspace. -/
def weightedVector (Λ : S.manifold.Lagr) (M : P1Filling S) : StateSpace p A (S.ext Λ) :=
  C.c M.1 emptyLagr Λ • StateSpace.mk p A (M.1.ext emptyLagr Λ 0) M.2

/-- The vectors of the fillings with `p₁`-structure span. -/
theorem surjective_weightedVector (Λ : S.manifold.Lagr) :
    Function.Surjective (Finsupp.linearCombination ℂ (weightedVector C (p := p) (A := A) Λ)) := by
  have h0 : ∀ x, x ∈ LinearMap.range
      (Finsupp.linearCombination ℂ (weightedVector C (p := p) (A := A) Λ)) := fun x => by
    induction x using FurtherNotions.QuantumAction.stateSpace_induction with
    | zero => exact Submodule.zero_mem _
    | add v w hv hw => exact Submodule.add_mem _ hv hw
    | smul a v hv => exact Submodule.smul_mem _ a hv
    | mk E M K =>
      obtain ⟨⟨_, γ, h₁, h₂⟩, rfl⟩ := FurtherNotions.P1.exists_p1Cobordism (M := P1Surface.empty)
        (N := S) (M.toBordismB.relabelIn (emptyDiffeo P1Surface.empty.manifold E.surface)
          fun x => isEmptyElim x)
      let M₁ : P1Cobordism P1Surface.empty S := ⟨_, γ, h₁, h₂⟩
      refine (Submodule.smul_mem_iff _ (mul_ne_zero (C.c_ne_zero M₁ emptyLagr Λ)
        (zpow_ne_zero (0 - M.weight) (Checks.WRT.kappa_ne_zero hp hA)))).1 ?_
      rw [mul_smul, ← StateSpace.mk_relabelIn hp hA (E₀ := P1Surface.empty.ext emptyLagr) M K
        (emptyDiffeo P1Surface.empty.manifold E.surface) (fun x => isEmptyElim x) 0]
      exact ⟨Finsupp.single ⟨M₁, K⟩ 1,
        (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)⟩
  exact h0

variable (hC : ∀ (X : P1Cobordism P1Surface.empty P1Surface.empty) (h : ℤ),
  X.defect = h → C.c X emptyLagr emptyLagr = (κ ^ (-h) : ℂˣ))

include hC

/-- The value on a gluing, from the scalars of the pieces and the value without `p₁`-structures. -/
theorem IsP1GluedValue.exists_isGluedValue {M : P1Cobordism P1Surface.empty S}
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) M.bordism.carrier} {N : P1Cobordism S P1Surface.empty}
    {K : Skein.FramedLink (𝓡∂ (2 + 1)) N.bordism.carrier} {z : ℂ}
    (h : IsP1GluedValue p A κ M L N K z) (Λ : S.manifold.Lagr) :
    ∃ g, IsGluedValue p A (M.ext emptyLagr Λ 0) L (N.ext Λ emptyLagr 0) K g ∧
      z = C.c M emptyLagr Λ * C.c N Λ emptyLagr * g := by
  obtain ⟨X, LX, j₁, j₂, hX, hL, h, w, hh, hw, rfl⟩ := h
  obtain ⟨β, hβ, -⟩ := Λ.2
  let n : ℤ := 0 + 0 - β.maslovIndexB (M.bordism.pushLagrangian emptyLagr.1) Λ.1
    (N.bordism.pullLagrangian emptyLagr.1)
  have hg : (M.ext emptyLagr Λ 0).IsGluing (N.ext Λ emptyLagr 0) (X.ext emptyLagr emptyLagr n)
      j₁ j₂ := ⟨hX.1, β, hβ, rfl⟩
  have hn := hw.weight_add (Checks.WRT.kappa_ne_zero hp hA) n
  rw [show (X.ext emptyLagr emptyLagr 0).weight + n = n from zero_add n] at hn
  refine ⟨_, ⟨X.ext emptyLagr emptyLagr n, LX, j₁, j₂, hg, hL, hn⟩, ?_⟩
  rw [← hC X h hh, C.gluing ⟨j₁, j₂, hX, hg⟩, mul_assoc]

/-- Every two fillings have exactly one value. -/
theorem isP1GluedValue_iff (M : P1Filling S) (N : P1Cobordism S P1Surface.empty)
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.bordism.carrier) (Λ : S.manifold.Lagr) (z : ℂ) :
    IsP1GluedValue p A κ M.1 M.2 N K z ↔ z = C.c M.1 emptyLagr Λ * C.c N Λ emptyLagr *
      gluedValue hp hA (S := S.ext Λ)
        ⟨⟨P1Surface.empty.ext emptyLagr, inferInstance⟩, N.ext Λ emptyLagr 0, K⟩
        ⟨⟨P1Surface.empty.ext emptyLagr, inferInstance⟩, M.1.ext emptyLagr Λ 0, M.2⟩ := by
  have key : ∀ z, IsP1GluedValue p A κ M.1 M.2 N K z → z = C.c M.1 emptyLagr Λ *
      C.c N Λ emptyLagr * gluedValue hp hA (S := S.ext Λ)
        ⟨⟨P1Surface.empty.ext emptyLagr, inferInstance⟩, N.ext Λ emptyLagr 0, K⟩
        ⟨⟨P1Surface.empty.ext emptyLagr, inferInstance⟩, M.1.ext emptyLagr Λ 0, M.2⟩ := by
    intro z h
    obtain ⟨g, hg, rfl⟩ := h.exists_isGluedValue hp hA hC Λ
    exact congrArg _ ((Checks.WRT.isGluedValue_iff hp hA _ _ _).1 hg)
  refine ⟨key z, ?_⟩
  rintro rfl
  obtain ⟨X, j₁, j₂, hX⟩ := P1CobordismClass.exists_isGluing M.1 N
  obtain ⟨LX, hL⟩ := hX.1.exists_framedLink M.2 K
  obtain ⟨z, hz, -⟩ := existsUnique_isP1Value (κ := κ) hp hA X LX
  exact key z ⟨X, LX, j₁, j₂, hX, hL, hz⟩ ▸ ⟨X, LX, j₁, j₂, hX, hL, hz⟩

/-- **The formal combinations that are divided out** are those that vanish in the space of the
surface with a Lagrangian subspace. -/
theorem p1StateKernel_eq_ker (Λ : S.manifold.Lagr) :
    p1StateKernel p A κ S = LinearMap.ker (Finsupp.linearCombination ℂ (weightedVector C Λ)) := by
  have hev : ∀ (N : Cofilling (S.ext Λ)) (a : P1Filling S →₀ ℂ),
      StateSpace.eval hp hA N (Finsupp.linearCombination ℂ (weightedVector C Λ) a) =
        Finsupp.linearCombination ℂ (fun M : P1Filling S => C.c M.1 emptyLagr Λ *
          gluedValue hp hA N ⟨⟨P1Surface.empty.ext emptyLagr, inferInstance⟩,
            M.1.ext emptyLagr Λ 0, M.2⟩) a := by
    intro N a
    rw [Finsupp.apply_linearCombination]
    congr 2
    funext M
    exact (LinearMap.map_smul _ _ _).trans (congrArg _ (StateSpace.eval_mk hp hA N _ _))
  ext a
  simp only [p1StateKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · rintro h
    refine StateSpace.eq_zero_of_eval hp hA fun N => ?_
    obtain ⟨⟨E', hE'⟩, N, K⟩ := N
    obtain ⟨⟨_, γ, h₁, h₂⟩, rfl⟩ := FurtherNotions.P1.exists_p1Cobordism (M := S) (N := P1Surface.empty)
      (N.toBordismB.relabelOut (emptyDiffeo E'.surface P1Surface.empty.manifold)
        fun x => isEmptyElim x)
    let N₁ : P1Cobordism S P1Surface.empty := ⟨_, γ, h₁, h₂⟩
    let q := C.c N₁ Λ emptyLagr * kappa p A ^ ((0 : ℤ) - 0 + (0 - N.weight))
    have hq : q ≠ 0 :=
      mul_ne_zero (C.c_ne_zero _ _ _) (zpow_ne_zero _ (Checks.WRT.kappa_ne_zero hp hA))
    have h' := h N₁ K ⟨LinearMap.mulLeft ℂ q ∘ fun M => C.c M.1 emptyLagr Λ *
        gluedValue hp hA (S := S.ext Λ) ⟨⟨E', hE'⟩, N, K⟩
          ⟨⟨P1Surface.empty.ext emptyLagr, inferInstance⟩, M.1.ext emptyLagr Λ 0, M.2⟩,
      fun M => (isP1GluedValue_iff hp hA hC M N₁ K Λ _).2 ?_⟩
    · rw [← Finsupp.apply_linearCombination] at h'
      rw [hev]
      exact (mul_eq_zero.1 h').resolve_left hq
    · have hg := IsGluedValue.relabel (E₀ := P1Surface.empty.ext emptyLagr)
        (E₀' := P1Surface.empty.ext emptyLagr) ((Checks.WRT.isGluedValue_iff hp hA ⟨⟨E', hE'⟩, N, K⟩
        ⟨⟨P1Surface.empty.ext emptyLagr, inferInstance⟩, M.1.ext emptyLagr Λ 0, M.2⟩ _).2 rfl)
        (Checks.WRT.kappa_ne_zero hp hA) (Diffeomorph.refl _ _ _)
        (Manifold.Orientation.Preserves.id _) (emptyDiffeo E'.surface P1Surface.empty.manifold)
        (fun x => isEmptyElim x) 0 0
      have hg' := (Checks.WRT.isGluedValue_iff hp hA
        ⟨⟨P1Surface.empty.ext emptyLagr, inferInstance⟩, N₁.ext Λ emptyLagr 0, K⟩
        ⟨⟨P1Surface.empty.ext emptyLagr, inferInstance⟩, M.1.ext emptyLagr Λ 0, M.2⟩ _).1 hg
      rw [← hg', Function.comp_apply, LinearMap.mulLeft_apply]
      simp only [q]
      change _ * kappa p A ^ ((0 : ℤ) - 0 + (0 - N.weight)) * _ =
        _ * (kappa p A ^ ((0 : ℤ) - 0 + (0 - N.weight)) * _)
      ring
  · intro h N K z
    have h' := hev ⟨⟨P1Surface.empty.ext emptyLagr, inferInstance⟩, N.ext Λ emptyLagr 0, K⟩ a
    rw [h, map_zero] at h'
    have hz : z.1 = LinearMap.mulLeft ℂ (C.c N Λ emptyLagr) ∘ fun M => C.c M.1 emptyLagr Λ *
        gluedValue hp hA (S := S.ext Λ)
          ⟨⟨P1Surface.empty.ext emptyLagr, inferInstance⟩, N.ext Λ emptyLagr 0, K⟩
          ⟨⟨P1Surface.empty.ext emptyLagr, inferInstance⟩, M.1.ext emptyLagr Λ 0, M.2⟩ :=
      funext fun M => ((isP1GluedValue_iff hp hA hC M N K Λ _).1 (z.2 M)).trans (by
        rw [Function.comp_apply, LinearMap.mulLeft_apply]
        ring)
    rw [hz, ← Finsupp.apply_linearCombination, ← h', map_zero]

/-- **The space of a surface with `p₁`-structure** is that of the surface with any Lagrangian
subspace. -/
def P1StateSpace.equiv (Λ : S.manifold.Lagr) :
    P1StateSpace p A κ S ≃ₗ[ℂ] StateSpace p A (S.ext Λ) :=
  (Submodule.quotEquivOfEq _ _ (p1StateKernel_eq_ker hp hA hC Λ)).trans
    (LinearMap.quotKerEquivOfSurjective _ (surjective_weightedVector hp hA Λ))

/-- The vector of a filling goes to its vector with the weight zero, times a scalar. -/
theorem P1StateSpace.equiv_mk (Λ : S.manifold.Lagr) (M : P1Cobordism P1Surface.empty S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.bordism.carrier) :
    P1StateSpace.equiv hp hA hC Λ (P1StateSpace.mk p A κ M L) = weightedVector C Λ ⟨M, L⟩ :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

end WRT

end
