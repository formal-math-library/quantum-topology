/-
Two-cocycles of a group acting on a tree under automorphisms that keep the edge orbits.
-/
import Canon.Lemmas.GroupTheory.TreeCocycle
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Automorphisms of groups on trees act trivially on two-cocycles with local primitives

Let `G` act on a tree and let an automorphism `α` be realised by a map `σ` of the vertices which,
on each edge, is the translation by an element `k` that also gives `α` on the elements preserving
the edge. If a rational two-cocycle is a coboundary on the stabilisers of the vertices, then it
and its pull-back along `α` differ by a coboundary: the two systems of primitives on the
stabilisers have the same defects along the edges. For a surface group acting on the tree of a
family of curves this says that `α` keeps the orientation class.

## Main results

* `LowDimensionalTopology.BoundarySign.exists_vertexPrimitive`: primitives on the stabilisers spread
  equivariantly over the vertices.
* `LowDimensionalTopology.BoundarySign.exists_edgeTranslation`: the translations of the edges can be chosen
  equivariantly.
* `LowDimensionalTopology.BoundarySign.exists_primitive_comp_sub`: the difference is a coboundary.
* `LowDimensionalTopology.BoundarySign.exists_primitive_conj_sub`: the same for inner automorphisms.
-/

namespace LowDimensionalTopology.BoundarySign

variable {G : Type*} [Group G]

/-- The identity of a two-cocycle with values in the rationals. -/
def IsTwoCocycle (w : G → G → ℚ) : Prop :=
  ∀ a b c, w a b + w (a * b) c = w b c + w a (b * c)

/-- A primitive of a two-cochain. -/
def IsPrimitive (w : G → G → ℚ) (φ : G → ℚ) : Prop :=
  ∀ a b, φ (a * b) = φ a + φ b + w a b

/-- An inner automorphism changes a two-cocycle by a coboundary. -/
theorem exists_primitive_conj_sub {w : G → G → ℚ} (hw : IsTwoCocycle w) (k : G) :
    ∃ φ, IsPrimitive (fun a b => w (k * a * k⁻¹) (k * b * k⁻¹) - w a b) φ := by
  refine ⟨fun g => w k g - w (k * g * k⁻¹) k, fun a b => ?_⟩
  have h1 := hw k a b
  have h2 := hw (k * a * k⁻¹) k b
  have h3 := hw (k * a * k⁻¹) (k * b * k⁻¹) k
  have e1 : k * a * k⁻¹ * k = k * a := by group
  have e2 : k * b * k⁻¹ * k = k * b := by group
  have e3 : k * a * k⁻¹ * (k * b * k⁻¹) = k * (a * b) * k⁻¹ := by group
  rw [e1] at h2
  rw [e2, e3] at h3
  simp only
  linarith

variable {V : Type*} [MulAction G V]

/-- Primitives on the stabilisers of the vertices spread to a function of a group element and a
vertex with the law of a primitive. -/
theorem exists_vertexPrimitive {w : G → G → ℚ} (hw : IsTwoCocycle w)
    (hloc : ∀ v : V, ∃ φ : G → ℚ,
      ∀ a b, a • v = v → b • v = v → φ (a * b) = φ a + φ b + w a b) :
    ∃ ψ : G → V → ℚ, ∀ g h v, ψ (g * h) v = ψ g (h • v) + ψ h v + w g h := by
  choose φ hφ using hloc
  let r : V → V := fun v => (Quotient.mk (MulAction.orbitRel G V) v).out
  have hex : ∀ v, ∃ a : G, a • r v = v := fun v => by
    obtain ⟨a, ha⟩ := MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel G V) v)
    exact ⟨a⁻¹, inv_smul_eq_iff.2 ha.symm⟩
  choose a ha using hex
  have hr : ∀ (g : G) v, r (g • v) = r v := fun g v =>
    congrArg Quotient.out (Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit v g)))
  let u : G → V → G := fun g v => (a (g • v))⁻¹ * g * a v
  have hu : ∀ g v, u g v • r v = r v := fun g v => by
    simp only [u, mul_smul, ha]
    rw [inv_smul_eq_iff, ← hr g v, ha]
  refine ⟨fun g v => φ (r v) (u g v) + w (a (g • v)) (u g v) - w g (a v), fun g h v => ?_⟩
  have hmul : u (g * h) v = u g (h • v) * u h v := by
    simp only [u, mul_smul]
    group
  have e1 : a (g • h • v) * u g (h • v) = g * a (h • v) := by simp only [u]; group
  have e2 : a (h • v) * u h v = h * a v := by simp only [u]; group
  have h1 := hφ (r v) (u g (h • v)) (u h v) (by rw [← hr h v]; exact hu g (h • v)) (hu h v)
  have h2 := hw (a (g • h • v)) (u g (h • v)) (u h v)
  have h3 := hw g (a (h • v)) (u h v)
  have h4 := hw g h (a v)
  rw [e1] at h2
  rw [e2] at h3
  rw [← hmul] at h1 h2
  simp only [hr h v, mul_smul]
  linarith

variable {T : SimpleGraph V}

/-- Translations of the edges by `σ` that give `α` on the stabilisers of the unordered edges can
be chosen equivariantly and alike for both directions. -/
theorem exists_edgeTranslation (hadj : ∀ (g : G) {x y : V}, T.Adj x y → T.Adj (g • x) (g • y))
    (α : G ≃* G) (σ : V → V) (hσ : ∀ g v, σ (g • v) = α g • σ v)
    (h : ∀ x y, T.Adj x y → ∃ k : G, σ x = k • x ∧ σ y = k • y ∧
      ∀ g : G, s(g • x, g • y) = s(x, y) → α g = k * g * k⁻¹) :
    ∃ k : V → V → G, ∀ x y, T.Adj x y →
      σ x = k x y • x ∧ k y x = k x y ∧ ∀ g, k (g • x) (g • y) = α g * k x y * g⁻¹ := by
  classical
  let R : Setoid (Sym2 V) :=
    { r := fun e e' => ∃ g : G, Sym2.map (g • ·) e = e'
      iseqv :=
        { refl := fun e => ⟨1, by simp⟩
          symm := fun {e e'} ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, Sym2.map_map]; simp⟩
          trans := fun {e e' e''} ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨g' * g, by
            rw [← hg', ← hg, Sym2.map_map]; simp [mul_smul]⟩ } }
  have hmap : ∀ (g : G) (e : Sym2 V), e ∈ T.edgeSet → Sym2.map (g • ·) e ∈ T.edgeSet := by
    intro g e
    induction e using Sym2.ind with
    | h x y => exact fun he => hadj g he
  have hT : ∀ e ∈ T.edgeSet, ∃ k : G, (∀ x ∈ e, σ x = k • x) ∧
      ∀ g : G, Sym2.map (g • ·) e = e → α g = k * g * k⁻¹ := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      obtain ⟨k, h1, h2, h3⟩ := h x y he
      refine ⟨k, fun z hz => ?_, fun g hg => h3 g (by simpa using hg)⟩
      rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption
  choose! k hk₂ hk₃ using hT
  let r : Sym2 V → Sym2 V := fun e => (Quotient.mk R e).out
  have hex : ∀ e, ∃ a : G, Sym2.map (a • ·) (r e) = e := fun e => Quotient.mk_out (s := R) e
  choose a ha using hex
  have hinv : ∀ {c : G} {e e' : Sym2 V}, Sym2.map (c • ·) e' = e →
      Sym2.map (c⁻¹ • ·) e = e' := by
    rintro c e e' rfl
    simp [Sym2.map_map]
  have hr : ∀ e, e ∈ T.edgeSet → r e ∈ T.edgeSet := fun e he => by
    rw [← hinv (ha e)]
    exact hmap _ e he
  refine ⟨fun x y => α (a s(x, y)) * k (r s(x, y)) * (a s(x, y))⁻¹, fun x y hxy => ?_⟩
  have he : s(x, y) ∈ T.edgeSet := hxy
  refine ⟨?_, ?_, fun g => ?_⟩
  · have hx : ((a s(x, y))⁻¹ • x) ∈ r s(x, y) := by
      rw [← hinv (ha s(x, y))]
      exact Sym2.mem_map.2 ⟨x, Sym2.mem_mk_left x y, rfl⟩
    rw [mul_smul, mul_smul, ← hk₂ _ (hr _ he) _ hx, ← hσ, smul_inv_smul]
  · simp only [Sym2.eq_swap (a := y)]
  · have hrep : r s(g • x, g • y) = r s(x, y) :=
      congrArg Quotient.out (Quotient.sound (s := R) ⟨g⁻¹, by simp⟩)
    have hfix : Sym2.map (((a s(g • x, g • y))⁻¹ * g * a s(x, y)) • ·) (r s(x, y)) =
        r s(x, y) := by
      have h1 : Sym2.map ((g * a s(x, y)) • ·) (r s(x, y)) = s(g • x, g • y) := by
        rw [show ((g * a s(x, y)) • · : V → V) = (g • ·) ∘ (a s(x, y) • ·) from
          funext fun z => mul_smul g _ z, ← Sym2.map_map, ha]
        rfl
      have h2 : Sym2.map ((a s(g • x, g • y))⁻¹ • ·) s(g • x, g • y) = r s(x, y) :=
        (hinv (ha _)).trans hrep
      have h4 := (congrArg (Sym2.map ((a s(g • x, g • y))⁻¹ • ·)) h1).trans h2
      rw [Sym2.map_map] at h4
      simpa [Function.comp_def, mul_smul, mul_assoc] using h4
    have h3 := hk₃ _ (hr _ he) _ hfix
    rw [map_mul, map_mul, map_inv] at h3
    simp only [hrep]
    generalize a s(g • x, g • y) = b at h3
    generalize a s(x, y) = c at h3
    generalize k (r s(x, y)) = m at h3
    rw [show α b * m * b⁻¹ = α b * (m * (b⁻¹ * g * c) * m⁻¹) * m * c⁻¹ * g⁻¹ by group, ← h3]
    group

/-- **The pull-back differs by a coboundary.** -/
theorem exists_primitive_comp_sub [Nonempty V] (hT : T.IsTree)
    (hadj : ∀ (g : G) {x y : V}, T.Adj x y → T.Adj (g • x) (g • y))
    {w : G → G → ℚ} (hw : IsTwoCocycle w)
    (hloc : ∀ v : V, ∃ φ : G → ℚ,
      ∀ a b, a • v = v → b • v = v → φ (a * b) = φ a + φ b + w a b)
    (α : G ≃* G) (σ : V → V) (hσ : ∀ g v, σ (g • v) = α g • σ v)
    (h : ∀ x y, T.Adj x y → ∃ k : G, σ x = k • x ∧ σ y = k • y ∧
      ∀ g : G, s(g • x, g • y) = s(x, y) → α g = k * g * k⁻¹) :
    ∃ φ, IsPrimitive (fun a b => w (α a) (α b) - w a b) φ := by
  obtain ⟨ψ, hψ⟩ := exists_vertexPrimitive hw hloc
  obtain ⟨k, hk⟩ := exists_edgeTranslation hadj α σ hσ h
  let χ : G → V → ℚ := fun g v => ψ (α g) (σ v) - ψ g v
  let ε : V → V → ℚ := fun x y => ψ (k x y) y - ψ (k x y) x
  obtain ⟨Φ, -, hΦ⟩ := hT.exists_potential (fun x y => Multiplicative.ofAdd (ε x y))
    (fun {x y} hxy => by rw [← ofAdd_neg, show ε y x = -ε x y by simp [ε, (hk x y hxy).2.1]])
    (Classical.arbitrary V)
  let Ψ : V → ℚ := fun v => (Φ v).toAdd
  have hΨ : ∀ {x y}, T.Adj x y → Ψ y = Ψ x + ε x y := fun hxy => by simp [Ψ, hΦ hxy]
  let η : G → V → ℚ := fun g v => χ g v - Ψ (g • v) + Ψ v
  have hstep : ∀ g x y, T.Adj x y → η g x = η g y := fun g x y hxy => by
    have hkx := (hk x y hxy).1
    have hky : σ y = k x y • y := by rw [(hk y x hxy.symm).1, (hk x y hxy).2.1]
    have h1 := hΨ hxy
    have h2 := hΨ (hadj g hxy)
    simp only [ε, (hk x y hxy).2.2 g] at h1 h2
    have hmul : ∀ z, σ z = k x y • z →
        ψ (α g * k x y * g⁻¹) (g • z) + ψ g z + w (α g * k x y * g⁻¹) g =
          ψ (α g) (σ z) + ψ (k x y) z + w (α g) (k x y) := fun z hz => by
      rw [← hψ, hz, ← hψ, inv_mul_cancel_right]
    have h3 := hmul x hkx
    have h4 := hmul y hky
    simp only [η, χ]
    linarith
  have hconst : ∀ g x y, η g x = η g y := by
    intro g x y
    obtain ⟨p⟩ := hT.connected.preconnected x y
    induction p with
    | nil => rfl
    | cons hxy _ ih => exact (hstep g _ _ hxy).trans ih
  refine ⟨fun g => η g (Classical.arbitrary V), fun a b => ?_⟩
  beta_reduce
  rw [hconst a (Classical.arbitrary V) (b • Classical.arbitrary V)]
  simp only [η, χ, map_mul, hψ, ← hσ, mul_smul]
  ring

end LowDimensionalTopology.BoundarySign
