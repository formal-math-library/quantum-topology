/-
The chain map of a deformation complex cut along a slab.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.Cone
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Deformation complexes cut along a slab

A critical connection on two overlapping pieces `U`, `V` gives spaces of functions and forms on
the pieces and on their overlap `S`, the slab, with restrictions.  Velocities of the tuples of the
two sides give closed forms on the pieces, classes on the slab are read by periods.  The gluing
of the pieces then gives a chain map from the finite complex into the deformation complex, exact
as soon as every closed form on a piece is a velocity up to a based exact form and based parallel
functions on the slab vanish: the argument of Mayer and Vietoris.

## Main definitions

* `FarTopology.InstantonClosed.Casson.CutData`: the pieces, the velocities and the periods.
* `FarTopology.InstantonClosed.Casson.CutData.coneData`: the chain map.

## Main results

* `FarTopology.InstantonClosed.Casson.CutData.isExact_coneData`: its three exactness properties.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace FarTopology.InstantonClosed.Casson

/-- The transpose of a map out of a finite dimensional inner product space. -/
def transpose {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Φ : F →ₗ[ℝ] W) :
    W →ₗ[ℝ] F :=
  ((InnerProductSpace.toDual ℝ F).symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.toContinuousLinearMap.toLinearMap) ∘ₗ
      (LinearMap.lcomp ℝ ℝ Φ ∘ₗ innerₗ W)

/-- The defining property of the transpose. -/
theorem inner_transpose {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Φ : F →ₗ[ℝ] W)
    (w : W) (f : F) : ⟪transpose Φ w, f⟫ = ⟪w, Φ f⟫ := by
  simp [transpose]

section Glue

variable {V AU AV AS X : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup AU] [Module ℝ AU]
  [AddCommGroup AV] [Module ℝ AV] [AddCommGroup AS] [Module ℝ AS] [AddCommGroup X] [Module ℝ X]

/-- Two restrictions and two further restrictions to the overlap form a sheaf sequence. -/
structure IsGlued (rU : V →ₗ[ℝ] AU) (rV : V →ₗ[ℝ] AV) (sU : AU →ₗ[ℝ] AS) (sV : AV →ₗ[ℝ] AS) :
    Prop where
  /-- The restrictions commute. -/
  comm : ∀ v, sU (rU v) = sV (rV v)
  /-- The two pieces cover. -/
  eq_zero : ∀ v, rU v = 0 → rV v = 0 → v = 0
  /-- Compatible pairs glue. -/
  exists_eq : ∀ a b, sU a = sV b → ∃ v, rU v = a ∧ rV v = b

variable {rU : V →ₗ[ℝ] AU} {rV : V →ₗ[ℝ] AV} {sU : AU →ₗ[ℝ] AS} {sV : AV →ₗ[ℝ] AS}

/-- The gluing of two compatible linear maps. -/
theorem IsGlued.exists_linearMap (h : IsGlued rU rV sU sV) (a : X →ₗ[ℝ] AU) (b : X →ₗ[ℝ] AV)
    (hab : ∀ x, sU (a x) = sV (b x)) :
    ∃ Φ : X →ₗ[ℝ] V, ∀ x, rU (Φ x) = a x ∧ rV (Φ x) = b x := by
  choose φ hφ using fun x => h.exists_eq _ _ (hab x)
  refine ⟨⟨⟨φ, fun x y => sub_eq_zero.1 (h.eq_zero _ ?_ ?_)⟩,
    fun c x => sub_eq_zero.1 (h.eq_zero _ ?_ ?_)⟩, hφ⟩ <;>
  simp [(hφ _).1, (hφ _).2]

end Glue

/-- A deformation complex cut along a slab, with the velocities of the two sides and the periods
on the slab. -/
structure CutData (V₀ V₁ F₀ F₁ F₂ F₃ A₀U A₀V A₀S A₁U A₁V A₁S : Type*)
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [NormedAddCommGroup V₁]
    [InnerProductSpace ℝ V₁]
    [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [NormedAddCommGroup F₁]
    [InnerProductSpace ℝ F₁] [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]
    [NormedAddCommGroup F₃] [InnerProductSpace ℝ F₃]
    [AddCommGroup A₀U] [Module ℝ A₀U] [AddCommGroup A₀V] [Module ℝ A₀V]
    [AddCommGroup A₀S] [Module ℝ A₀S] [AddCommGroup A₁U] [Module ℝ A₁U]
    [AddCommGroup A₁V] [Module ℝ A₁V] [AddCommGroup A₁S] [Module ℝ A₁S] where
  /-- The infinitesimal gauge action. -/
  d : V₀ →ₗ[ℝ] V₁
  /-- Its adjoint. -/
  δ : V₁ →ₗ[ℝ] V₀
  /-- The linearised critical equation. -/
  P : V₁ →ₗ[ℝ] V₁
  /-- The first map of the finite complex. -/
  J : F₀ →ₗ[ℝ] F₁
  /-- The second map. -/
  D : F₁ →ₗ[ℝ] F₂
  /-- The last map. -/
  R : F₂ →ₗ[ℝ] F₃
  /-- Functions restricted to the first piece. -/
  rU₀ : V₀ →ₗ[ℝ] A₀U
  /-- Functions restricted to the second piece. -/
  rV₀ : V₀ →ₗ[ℝ] A₀V
  /-- Forms restricted to the first piece. -/
  rU₁ : V₁ →ₗ[ℝ] A₁U
  /-- Forms restricted to the second piece. -/
  rV₁ : V₁ →ₗ[ℝ] A₁V
  /-- Functions on the first piece restricted to the slab. -/
  sU₀ : A₀U →ₗ[ℝ] A₀S
  /-- Functions on the second piece restricted to the slab. -/
  sV₀ : A₀V →ₗ[ℝ] A₀S
  /-- Forms on the first piece restricted to the slab. -/
  sU₁ : A₁U →ₗ[ℝ] A₁S
  /-- Forms on the second piece restricted to the slab. -/
  sV₁ : A₁V →ₗ[ℝ] A₁S
  /-- The gauge action on the first piece. -/
  dU : A₀U →ₗ[ℝ] A₁U
  /-- The gauge action on the second piece. -/
  dV : A₀V →ₗ[ℝ] A₁V
  /-- The gauge action on the slab. -/
  dS : A₀S →ₗ[ℝ] A₁S
  /-- The equation on the first piece. -/
  PU : A₁U →ₗ[ℝ] A₁U
  /-- The equation on the second piece. -/
  PV : A₁V →ₗ[ℝ] A₁V
  /-- The adjoint on the first piece. -/
  δU : A₁U →ₗ[ℝ] A₀U
  /-- The adjoint on the second piece. -/
  δV : A₁V →ₗ[ℝ] A₀V
  /-- The value at the base point of the slab. -/
  ev : A₀S →ₗ[ℝ] F₀
  /-- The periods of forms on the slab. -/
  per : A₁S →ₗ[ℝ] F₂
  /-- The velocity of the connection on the first piece. -/
  velU : F₁ →ₗ[ℝ] A₁U
  /-- The velocity of the connection on the second piece. -/
  velV : F₁ →ₗ[ℝ] A₁V
  /-- The parallel extension over the first piece of a vector at the base point. -/
  parU : F₀ →ₗ[ℝ] A₀U
  /-- The parallel extension over the second piece. -/
  parV : F₀ →ₗ[ℝ] A₀V
  /-- The cut-off of a form with given periods: the part on the first piece. -/
  cutU : F₂ →ₗ[ℝ] A₁U
  /-- The part on the second piece. -/
  cutV : F₂ →ₗ[ℝ] A₁V
  /-- The cut-off of the exact part of the jump of the velocities: the first piece. -/
  gapU : F₁ →ₗ[ℝ] A₀U
  /-- The second piece. -/
  gapV : F₁ →ₗ[ℝ] A₀V
  /-- The cut-off of the curvature at the puncture: the first piece. -/
  punctU : F₃ →ₗ[ℝ] A₁U
  /-- The second piece. -/
  punctV : F₃ →ₗ[ℝ] A₁V
  /-- `δ` is adjoint to `d`. -/
  inner_δ : ∀ b γ, ⟪δ b, γ⟫ = ⟪b, d γ⟫
  /-- `P` is symmetric. -/
  inner_P : ∀ b b', ⟪P b, b'⟫ = ⟪b, P b'⟫
  /-- Gauge invariance. -/
  P_d : ∀ γ, P (d γ) = 0
  /-- The finite complex composes to zero. -/
  D_J : ∀ f, D (J f) = 0
  /-- Functions glue. -/
  glued₀ : IsGlued rU₀ rV₀ sU₀ sV₀
  /-- Forms glue. -/
  glued₁ : IsGlued rU₁ rV₁ sU₁ sV₁
  /-- The gauge action is local. -/
  dU_rU : ∀ γ, dU (rU₀ γ) = rU₁ (d γ)
  /-- The gauge action is local. -/
  dV_rV : ∀ γ, dV (rV₀ γ) = rV₁ (d γ)
  /-- The gauge action is local. -/
  dS_sU : ∀ γ, dS (sU₀ γ) = sU₁ (dU γ)
  /-- The gauge action is local. -/
  dS_sV : ∀ γ, dS (sV₀ γ) = sV₁ (dV γ)
  /-- The equation is local. -/
  PU_rU : ∀ b, PU (rU₁ b) = rU₁ (P b)
  /-- The equation is local. -/
  PV_rV : ∀ b, PV (rV₁ b) = rV₁ (P b)
  /-- The adjoint is local. -/
  δU_rU : ∀ b, δU (rU₁ b) = rU₀ (δ b)
  /-- The adjoint is local. -/
  δV_rV : ∀ b, δV (rV₁ b) = rV₀ (δ b)
  /-- The adjoint kills the equation. -/
  δU_PU : ∀ b, δU (PU b) = 0
  /-- The adjoint kills the equation. -/
  δV_PV : ∀ b, δV (PV b) = 0
  /-- Parallel extensions take their vector at the base point. -/
  ev_parU : ∀ a, ev (sU₀ (parU a)) = a
  /-- The same on the second piece. -/
  ev_parV : ∀ a, ev (sV₀ (parV a)) = a
  /-- They move the tuples by conjugation. -/
  dU_parU : ∀ a, dU (parU a) = velU (J a)
  /-- The same on the second piece. -/
  dV_parV : ∀ a, dV (parV a) = velV (J a)
  /-- The periods of a based exact form vanish. -/
  per_dS : ∀ η, ev η = 0 → per (dS η) = 0
  /-- The periods of the form with given periods. -/
  per_cut : ∀ z, per (sU₁ (cutU z) - sV₁ (cutV z)) = z
  /-- The exact part of the jump is based. -/
  ev_gap : ∀ f, ev (sU₀ (gapU f) - sV₀ (gapV f)) = 0
  /-- The jump of the velocities has the periods `D`. -/
  dS_gap : ∀ f, dS (sU₀ (gapU f) - sV₀ (gapV f)) =
    sU₁ (velU f) - sV₁ (velV f) - (sU₁ (cutU (D f)) - sV₁ (cutV (D f)))
  /-- The curvature of the cut-off form is at the puncture. -/
  punct_eq : ∀ z, sU₁ (PU (cutU z) - punctU (R z)) = sV₁ (PV (cutV z) - punctV (R z))
  /-- The divergences at the puncture agree. -/
  punct_δ : ∀ c, sU₀ (δU (punctU c)) = sV₀ (δV (punctV c))

namespace CutData

variable {V₀ V₁ F₀ F₁ F₂ F₃ A₀U A₀V A₀S A₁U A₁V A₁S : Type*}
  [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [NormedAddCommGroup F₃] [InnerProductSpace ℝ F₃]
  [AddCommGroup A₀U] [Module ℝ A₀U] [AddCommGroup A₀V] [Module ℝ A₀V]
  [AddCommGroup A₀S] [Module ℝ A₀S] [AddCommGroup A₁U] [Module ℝ A₁U]
  [AddCommGroup A₁V] [Module ℝ A₁V] [AddCommGroup A₁S] [Module ℝ A₁S]
  (c : CutData V₀ V₁ F₀ F₁ F₂ F₃ A₀U A₀V A₀S A₁U A₁V A₁S)

/-- The exactness on the pieces and on the slab: closed pairs are velocities up to based exact
forms, and based parallel functions on the slab vanish. -/
structure IsExact : Prop where
  /-- Closed forms on the pieces. -/
  decompose : ∀ a b, c.PU a = 0 → c.PV b = 0 → ∃ γU γV f,
    c.ev (c.sU₀ γU) = 0 ∧ c.ev (c.sV₀ γV) = 0 ∧
      a = c.dU γU + c.velU f ∧ b = c.dV γV + c.velV f
  /-- Parallel functions on the slab. -/
  eq_zero : ∀ η, c.ev η = 0 → c.dS η = 0 → η = 0

variable {c}

/-- **The chain map of a cut complex**, and its restrictions. -/
theorem IsExact.exists_maps (h : c.IsExact) :
    ∃ (Φ₀ : F₀ →ₗ[ℝ] V₀) (Φ₁ : F₁ →ₗ[ℝ] V₁) (Φ₂ : F₂ →ₗ[ℝ] V₁) (Φ₃ : F₃ →ₗ[ℝ] V₀),
      (∀ a, c.rU₀ (Φ₀ a) = c.gapU (c.J a) - c.parU a ∧
        c.rV₀ (Φ₀ a) = c.gapV (c.J a) - c.parV a) ∧
      (∀ f, c.rU₁ (Φ₁ f) = c.cutU (c.D f) + c.dU (c.gapU f) - c.velU f ∧
        c.rV₁ (Φ₁ f) = c.cutV (c.D f) + c.dV (c.gapV f) - c.velV f) ∧
      (∀ z, c.rU₁ (Φ₂ z) = c.PU (c.cutU z) - c.punctU (c.R z) ∧
        c.rV₁ (Φ₂ z) = c.PV (c.cutV z) - c.punctV (c.R z)) ∧
      ∀ w, c.rU₀ (Φ₃ w) = -c.δU (c.punctU w) ∧ c.rV₀ (Φ₃ w) = -c.δV (c.punctV w) := by
  have h0 : ∀ a, c.sU₀ (c.gapU (c.J a) - c.parU a) = c.sV₀ (c.gapV (c.J a) - c.parV a) := by
    intro a
    have := h.eq_zero (c.sU₀ (c.gapU (c.J a) - c.parU a) - c.sV₀ (c.gapV (c.J a) - c.parV a))
      (by
        have := c.ev_gap (c.J a)
        simp only [map_sub, c.ev_parU, c.ev_parV] at this ⊢
        linear_combination (norm := module) this)
      (by
        have h1 := c.dS_gap (c.J a)
        simp only [c.D_J, map_zero, sub_zero] at h1
        simp only [map_sub, c.dS_sU, c.dS_sV, c.dU_parU, c.dV_parV] at h1 ⊢
        linear_combination (norm := module) h1)
    exact sub_eq_zero.1 this
  have h1 : ∀ f, c.sU₁ (c.cutU (c.D f) + c.dU (c.gapU f) - c.velU f) =
      c.sV₁ (c.cutV (c.D f) + c.dV (c.gapV f) - c.velV f) := fun f => by
    have := c.dS_gap f
    simp only [map_sub, map_add, c.dS_sU, c.dS_sV] at this ⊢
    linear_combination (norm := module) this
  obtain ⟨Φ₀, hΦ₀⟩ := c.glued₀.exists_linearMap (c.gapU ∘ₗ c.J - c.parU) (c.gapV ∘ₗ c.J - c.parV) h0
  obtain ⟨Φ₁, hΦ₁⟩ := c.glued₁.exists_linearMap (c.cutU ∘ₗ c.D + c.dU ∘ₗ c.gapU - c.velU)
    (c.cutV ∘ₗ c.D + c.dV ∘ₗ c.gapV - c.velV) h1
  obtain ⟨Φ₂, hΦ₂⟩ := c.glued₁.exists_linearMap (c.PU ∘ₗ c.cutU - c.punctU ∘ₗ c.R)
    (c.PV ∘ₗ c.cutV - c.punctV ∘ₗ c.R) c.punct_eq
  obtain ⟨Φ₃, hΦ₃⟩ := c.glued₀.exists_linearMap (-(c.δU ∘ₗ c.punctU)) (-(c.δV ∘ₗ c.punctV))
    fun w => by simp [c.punct_δ]
  exact ⟨Φ₀, Φ₁, Φ₂, Φ₃, hΦ₀, hΦ₁, hΦ₂, hΦ₃⟩

variable [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₃]

/-- **The cone of a cut complex.** -/
def coneData (h : c.IsExact) : ConeData V₀ V₁ F₀ F₁ F₂ F₃ :=
  let Φ₀ := h.exists_maps.choose
  let Φ₁ := h.exists_maps.choose_spec.choose
  let Φ₂ := h.exists_maps.choose_spec.choose_spec.choose
  let Φ₃ := h.exists_maps.choose_spec.choose_spec.choose_spec.choose
  have hs := h.exists_maps.choose_spec.choose_spec.choose_spec.choose_spec
  { d := c.d, δ := c.δ, P := c.P, J := c.J, D := c.D, R := c.R, Φ₀, Φ₁, Φ₂, Φ₃
    Dt := transpose c.D
    Ψ₁ := transpose Φ₁
    Ψ₃ := transpose Φ₃
    inner_δ := c.inner_δ
    inner_P := c.inner_P
    inner_Dt := inner_transpose c.D
    inner_Ψ₁ := inner_transpose Φ₁
    inner_Ψ₃ := inner_transpose Φ₃
    P_d := c.P_d
    D_J := c.D_J
    d_Φ₀ := fun a => by
      obtain ⟨h0, h1, -, -⟩ := hs
      refine sub_eq_zero.1 (c.glued₁.eq_zero _ ?_ ?_) <;>
      simp only [Φ₀, Φ₁, map_sub, ← c.dU_rU, ← c.dV_rV, (h0 a).1, (h0 a).2, (h1 (c.J a)).1,
        (h1 (c.J a)).2, c.D_J, map_zero, zero_add, c.dU_parU, c.dV_parV] <;>
      abel
    δ_Φ₂ := fun z => by
      obtain ⟨-, -, h2, h3⟩ := hs
      refine sub_eq_zero.1 (c.glued₀.eq_zero _ ?_ ?_) <;>
      simp only [Φ₂, Φ₃, map_sub, ← c.δU_rU, ← c.δV_rV, (h2 z).1, (h2 z).2, (h3 (c.R z)).1,
        (h3 (c.R z)).2, c.δU_PU, c.δV_PV, zero_sub, sub_neg_eq_add, neg_add_cancel] }

/-- **The cone of a cut complex is exact**, as soon as the finite part at the puncture meets
every parallel function of the whole manifold. -/
theorem isExact_coneData (h : c.IsExact)
    (htop : ∀ γ, c.d γ = 0 → (∀ w, ⟪γ, (coneData h).Φ₃ w⟫ = 0) → γ = 0) :
    (coneData h).IsExact := by
  obtain ⟨h0, h1, h2, -⟩ := h.exists_maps.choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨fun a ha hJ => ?_, fun b g hbg hR => ?_, fun γ hγ hΨ => htop γ hγ fun w => ?_⟩
  · have hz : c.parU a = 0 := by
      have := (h0 a).1
      rw [show h.exists_maps.choose a = 0 from ha, map_zero,
        show c.J a = 0 from hJ, map_zero, zero_sub, eq_comm, neg_eq_zero] at this
      exact this
    rw [← c.ev_parU a, hz, map_zero, map_zero]
  · set Φ₁ := h.exists_maps.choose_spec.choose
    set Φ₂ := h.exists_maps.choose_spec.choose_spec.choose
    change c.P b + Φ₂ g = 0 at hbg
    change c.R g = 0 at hR
    have hU : c.PU (c.rU₁ b + c.cutU g) = 0 := by
      have := congrArg c.rU₁ hbg
      rwa [map_add, ← c.PU_rU, (h2 g).1, hR, map_zero, sub_zero, ← map_add, map_zero] at this
    have hV : c.PV (c.rV₁ b + c.cutV g) = 0 := by
      have := congrArg c.rV₁ hbg
      rwa [map_add, ← c.PV_rV, (h2 g).2, hR, map_zero, sub_zero, ← map_add, map_zero] at this
    obtain ⟨γU, γV, f, eU, eV, hbU, hbV⟩ := h.decompose _ _ hU hV
    -- on the slab the periods of the two sides differ by `g`
    have hS : c.sU₁ (c.cutU g) - c.sV₁ (c.cutV g) = c.dS (c.sU₀ γU - c.sV₀ γV) +
        (c.sU₁ (c.velU f) - c.sV₁ (c.velV f)) := by
      have hb := c.glued₁.comm b
      rw [eq_sub_of_add_eq' hbU, eq_sub_of_add_eq' hbV]
      simp only [map_add, map_sub, c.dS_sU, c.dS_sV]
      linear_combination (norm := module) -hb
    have hg : g = c.D f := by
      have hp := congrArg c.per hS
      have hv := congrArg c.per (c.dS_gap f)
      rw [c.per_cut, map_add, c.per_dS _ (by rw [map_sub, eU, eV, sub_zero]), zero_add] at hp
      rw [c.per_dS _ (c.ev_gap f), map_sub, c.per_cut, eq_comm, sub_eq_zero] at hv
      rw [hp, hv]
    have hη := h.eq_zero (c.sU₀ (γU + c.gapU f) - c.sV₀ (γV + c.gapV f))
      (by
        have := c.ev_gap f
        simp only [map_sub, map_add, eU, eV, zero_add] at this ⊢
        exact this)
      (by
        have hv := c.dS_gap f
        rw [hg] at hS
        simp only [map_sub, map_add] at hS hv ⊢
        linear_combination (norm := module) hv - hS)
    obtain ⟨γ, hγU, hγV⟩ := c.glued₀.exists_eq _ _ (sub_eq_zero.1 hη)
    refine ⟨γ, -f, ?_, by simp [hg]; rfl⟩
    refine sub_eq_zero.1 (c.glued₁.eq_zero _ ?_ ?_)
    · change c.rU₁ (b - (c.d γ + Φ₁ (-f))) = 0
      rw [map_neg, map_sub, map_add, map_neg, ← c.dU_rU, hγU, (h1 f).1, ← hg, map_add]
      linear_combination (norm := module) hbU
    · change c.rV₁ (b - (c.d γ + Φ₁ (-f))) = 0
      rw [map_neg, map_sub, map_add, map_neg, ← c.dV_rV, hγV, (h1 f).2, ← hg, map_add]
      linear_combination (norm := module) hbV
  · rw [← inner_transpose]
    exact (congrArg (fun x => ⟪x, w⟫) hΨ).trans (inner_zero_left _)

end CutData

end FarTopology.InstantonClosed.Casson

end
