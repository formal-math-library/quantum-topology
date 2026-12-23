/-
Every cyclic order of the half-edges at the vertices of a web is reached through loose webs.
-/
import Canon.Lemmas.Skein.SLnWeb.CyclicPlacing
import Canon.Lemmas.Skein.SLnWeb.LooseVertex
import Canon.Lemmas.Skein.SLnWeb.VertexOrder

/-!
# Cyclic orders of the half-edges at the vertices of a web

The page gives an `n`-web a cyclic order of the half-edges at every vertex, as separate data, and
brings the web by an isotopy into a position in which this is the order in which the half-edges
leave.  Here is this isotopy, for every loose web and any cyclic orders of its half-edges: it runs
through loose webs, and the half-edges keep their names and their cyclic order on the way.

## Main definition and results

* `Skein.IsCyclicOrder e τ`: `τ` is a cyclic order of the half-edges at every vertex.
* `Skein.HasCyclicOrder e V τ`: the half-edges leave in the cyclic order `τ`, seen by the maps `V`.
* `Skein.IsLooseWebParam.exists_hasCyclicOrder`: every loose web, with any cyclic order of its
  half-edges, can be moved to a web of the library whose half-edges leave in this order.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The permutation `τ` gives the half-edges at every vertex of the edges `e` a cyclic order, in
which `τ x` comes after `x`: going on from `x` one reaches all half-edges at the vertex of `x`. -/
def IsCyclicOrder (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (τ : Equiv.Perm (Fin nE × Bool)) : Prop :=
  ∀ x y, τ.SameCycle x y ↔ (endFrame e x).proj = (endFrame e y).proj

/-- The angle at which the half-edge `x` leaves its vertex `p`, seen by the map `V p` of the
tangent space to the plane. -/
def endAngle (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (V : S × ℝ → (E × ℝ) →L[ℝ] ℂ) (x : Fin nE × Bool) : Real.Angle :=
  ((V (endFrame e x).proj (endVelocity e x)).arg : Real.Angle)

/-- The half-edges at the vertices of the edges `e` leave in the cyclic order `τ`, in which `τ x`
comes after `x`: seen by the maps `V p` of the tangent spaces at the vertices to the plane, no
half-edge leaves between `x` and `τ x` counterclockwise. -/
def HasCyclicOrder (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (V : S × ℝ → (E × ℝ) →L[ℝ] ℂ) (τ : Equiv.Perm (Fin nE × Bool)) : Prop :=
  ∀ x y, (endFrame e x).proj.1 ∈ I.interior S → (endFrame e y).proj = (endFrame e x).proj →
    y ≠ x → y ≠ τ x → sbtw (endAngle e V x) (endAngle e V (τ x)) (endAngle e V y)

/-- The next half-edge is at the same vertex. -/
theorem IsCyclicOrder.endFrame_apply {τ : Equiv.Perm (Fin nE × Bool)} (h : IsCyclicOrder e τ)
    (x : Fin nE × Bool) : (endFrame e (τ x)).proj = (endFrame e x).proj :=
  ((h x (τ x)).1 (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))).symm

variable [IsManifold I ∞ S] {V : S × ℝ → (E × ℝ) →L[ℝ] ℂ}

/-- Seen along the framing, the half-edges of a web of the library leave at different angles. -/
theorem IsWebParam.endAngle_ne (hE : Module.finrank ℝ E = 2) (h : IsWebParam n c e)
    {x : Fin nE × Bool} (hx : (endFrame e x).proj.1 ∈ I.interior S)
    (hV : Function.Surjective (V (endFrame e x).proj))
    (hV0 : V (endFrame e x).proj (endFraming e x) = 0) :
    V (endFrame e x).proj (endVelocity e x) ≠ 0 ∧
      ∀ y, (endFrame e y).proj = (endFrame e x).proj → y ≠ x → endAngle e V y ≠ endAngle e V x := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by lia)
  have hend : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hlin : ∀ x, LinearIndependent ℝ ![endVelocity e x, endFraming e x] := fun x =>
    (h.2.1 x.1).1.2.2 _ (hend x.2)
  have hker : ∀ w, V (endFrame e x).proj w = 0 → ∃ r : ℝ, w = r • endFraming e x := fun w hw => by
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (V (endFrame e x).proj : (E × ℝ) →ₗ[ℝ] ℂ)
    rw [LinearMap.range_eq_top.2 hV, finrank_top, Complex.finrank_real_complex,
      Module.finrank_prod, hE, Module.finrank_self] at h1
    have h2 : Module.finrank ℝ (LinearMap.ker (V (endFrame e x).proj : (E × ℝ) →ₗ[ℝ] ℂ)) = 1 := by
      lia
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' ⟨endFraming e x, hV0⟩
      fun h0 => (hlin x).ne_zero 1 (congrArg Subtype.val h0)).1 h2 ⟨w, hw⟩
    exact ⟨r, (congrArg Subtype.val hr).symm⟩
  have hne : ∀ y, (endFrame e y).proj = (endFrame e x).proj →
      V (endFrame e x).proj (endVelocity e y) ≠ 0 := fun y hy h0 => by
    obtain ⟨r, hr⟩ := hker _ h0
    have hfr : endFraming e y = endFraming e x := by
      unfold endFraming
      rw [((h.2.2.2.2.2.2.2 x hx).2 y hy).2.1]
    refine one_ne_zero (LinearIndependent.pair_iff.1 (hlin y) 1 (-r) ?_).1
    rw [one_smul, hr, hfr, neg_smul, add_neg_cancel]
  refine ⟨hne x rfl, fun y hy hyx hxy => ?_⟩
  have hay := hne y hy
  have hxy' := Complex.arg_coe_angle_eq_iff.1 hxy.symm
  rw [Complex.arg_eq_arg_iff (hne x rfl) (by rwa [hy]), hy, ← Complex.ofReal_div,
    ← Complex.real_smul, ← map_smul, eq_comm, ← sub_eq_zero, ← map_sub] at hxy'
  obtain ⟨r, hr⟩ := hker _ hxy'
  exact (((h.2.2.2.2.2.2.2 x hx).2 y hy).2.2).resolve_left hyx _ r
    (div_pos (norm_pos_iff.2 hay) (norm_pos_iff.2 (hne x rfl)))
    (by rw [← hr, add_sub_cancel])

/-- The half-edges of a web of the library can be dealt out anew in the directions in which they
leave so that they come in a given cyclic order `τ`. -/
theorem IsWebParam.exists_perm_sbtw (hE : Module.finrank ℝ E = 2) (h : IsWebParam n c e)
    (hV : ∀ x, (endFrame e x).proj.1 ∈ I.interior S →
      Function.Surjective (V (endFrame e x).proj) ∧ V (endFrame e x).proj (endFraming e x) = 0)
    {τ : Equiv.Perm (Fin nE × Bool)} (hτ : IsCyclicOrder e τ) :
    ∃ σ : Equiv.Perm (Fin nE × Bool), (∀ x, (endFrame e (σ x)).proj = (endFrame e x).proj) ∧
      ∀ x y, (endFrame e x).proj.1 ∈ I.interior S → (endFrame e y).proj = (endFrame e x).proj →
        y ≠ x → y ≠ τ x →
          sbtw (endAngle e V (σ x)) (endAngle e V (σ (τ x))) (endAngle e V (σ y)) := by
  have hpt : ∀ p x, (endFrame e (τ x)).proj = p ↔ (endFrame e x).proj = p := fun p x => by
    rw [hτ.endFrame_apply]
  let τ' : ∀ p, Equiv.Perm {x // (endFrame e x).proj = p} := fun p => τ.subtypePerm (hpt p)
  have hplace : ∀ p : S × ℝ, ∃ σ : Equiv.Perm {x // (endFrame e x).proj = p},
      p.1 ∈ I.interior S → ∀ x y, y ≠ x → y ≠ τ' p x →
        sbtw (endAngle e V (σ x).1) (endAngle e V (σ (τ' p x)).1)
          (endAngle e V (σ y).1) := fun p => by
    by_cases hp : p.1 ∈ I.interior S
    · have hcyc : (τ' p).IsCycleOn univ := ⟨(τ' p).bijective.bijOn_univ, fun x _ y _ =>
        Equiv.Perm.sameCycle_subtypePerm.2 ((hτ x.1 y.1).2 (x.2.trans y.2.symm))⟩
      have hinj : Function.Injective fun x : {x // (endFrame e x).proj = p} =>
          endAngle e V x.1 := fun x y hxy => by
        have hy : (endFrame e y.1).proj.1 ∈ I.interior S := by rwa [y.2]
        by_contra hne
        exact (h.endAngle_ne hE hy (hV _ hy).1 (hV _ hy).2).2 x.1 (x.2.trans y.2.symm)
          (hne ∘ Subtype.ext) hxy
      obtain ⟨σ, hσ⟩ := Skein.exists_perm_sbtw hinj hcyc
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h' => absurd h' hp⟩
  choose σ hσ using hplace
  refine ⟨(Equiv.sigmaFiberEquiv fun x => (endFrame e x).proj).permCongr
    (Equiv.Perm.sigmaCongrRight σ), fun x => (σ (endFrame e x).proj ⟨x, rfl⟩).2,
      fun x y hx hxy hyx hyτ => ?_⟩
  have hσ' : ∀ p x (hx : (endFrame e x).proj = p), (Equiv.sigmaFiberEquiv fun x =>
      (endFrame e x).proj).permCongr (Equiv.Perm.sigmaCongrRight σ) x = (σ p ⟨x, hx⟩).1 := by
    rintro _ x rfl
    rfl
  rw [hσ' _ x rfl, hσ' _ (τ x) ((hpt _ x).2 rfl), hσ' _ y hxy]
  exact hσ _ hx ⟨x, rfl⟩ ⟨y, hxy⟩ (fun h' => hyx (congrArg Subtype.val h'))
    fun h' => hyτ (congrArg Subtype.val h')

/-- The half-edges of a web of the library leave in some cyclic order. -/
theorem IsWebParam.exists_cyclicOrder (hE : Module.finrank ℝ E = 2) (h : IsWebParam n c e)
    (hV : ∀ x, (endFrame e x).proj.1 ∈ I.interior S →
      Function.Surjective (V (endFrame e x).proj) ∧ V (endFrame e x).proj (endFraming e x) = 0) :
    ∃ τ, IsCyclicOrder e τ ∧ HasCyclicOrder e V τ := by
  obtain ⟨τ, hτ⟩ := exists_perm_sameCycle_iff fun x => (endFrame e x).proj
  obtain ⟨σ, hσ, hs⟩ := h.exists_perm_sbtw hE hV hτ
  have hinv : ∀ x, σ (σ⁻¹ x) = x := σ.apply_symm_apply
  have hσ' : ∀ x, (endFrame e (σ⁻¹ x)).proj = (endFrame e x).proj := fun x => by rw [← hσ, hinv]
  refine ⟨σ * τ * σ⁻¹, fun x y => ?_, fun x y hx hxy hyx hyτ => ?_⟩
  · rw [Equiv.Perm.sameCycle_conj, hτ, hσ', hσ']
  · have h1 := hs (σ⁻¹ x) (σ⁻¹ y) (by rwa [hσ']) (by rwa [hσ', hσ']) (σ⁻¹.injective.ne hyx)
      fun h2 => hyτ ((hinv y).symm.trans (congrArg σ h2))
    rwa [hinv, hinv] at h1

/-- The half-edges of a web of the library can be moved through loose webs so that in the end they
leave in any given cyclic order `τ`. -/
theorem IsWebParam.exists_hasCyclicOrder [T2Space S] (hE : Module.finrank ℝ E = 2)
    (h : IsWebParam n c e)
    (hV : ∀ x, (endFrame e x).proj.1 ∈ I.interior S →
      Function.Surjective (V (endFrame e x).proj) ∧ V (endFrame e x).proj (endFraming e x) = 0)
    {τ : Equiv.Perm (Fin nE × Bool)} (hτ : IsCyclicOrder e τ) :
    ∃ e', LooseMove n c e e' ∧ IsWebParam n c e' ∧ HasCyclicOrder e' V τ := by
  obtain ⟨σ, hσ, hs⟩ := h.exists_perm_sbtw hE hV hτ
  obtain ⟨e', h1, h2, h3⟩ := h.exists_permuted hE σ hσ
  have hangle : ∀ x, (endFrame e x).proj.1 ∈ I.interior S →
      endAngle e' V x = endAngle e V (σ x) := fun x hx => by
    obtain ⟨a, r, ha, heq⟩ := h3 x hx
    unfold endAngle
    rw [h1.endFrame_eq, heq, hσ, map_add, map_smul, map_smul, (hV x hx).2, smul_zero, add_zero,
      Complex.real_smul, Complex.arg_real_mul _ ha]
  refine ⟨e', h1, h2, fun x y hx hxy hyx hyτ => ?_⟩
  rw [h1.endFrame_eq] at hx
  rw [h1.endFrame_eq, h1.endFrame_eq] at hxy
  rw [hangle x hx, hangle (τ x) (by rwa [hτ.endFrame_apply]), hangle y (by rwa [hxy])]
  exact hs x y hx hxy hyx hyτ

/-- **Every web of the page has a position in which the half-edges leave in its cyclic orders.**
Let `τ` be a cyclic order of the half-edges at every vertex of a loose web, and let the tangent
spaces at the vertices be seen along the framings by maps `V p` onto the plane; over an oriented
surface one takes maps that respect the orientation.  The edges can be moved through loose webs,
their ends and the framings there being fixed, so that in the end they form a web of the library
whose half-edges leave in the cyclic order `τ`. -/
theorem IsLooseWebParam.exists_hasCyclicOrder [T2Space S] (hE : Module.finrank ℝ E = 2)
    (h : IsLooseWebParam n c e)
    (hV : ∀ x, (endFrame e x).proj.1 ∈ I.interior S →
      Function.Surjective (V (endFrame e x).proj) ∧ V (endFrame e x).proj (endFraming e x) = 0)
    {τ : Equiv.Perm (Fin nE × Bool)} (hτ : IsCyclicOrder e τ) :
    ∃ e', LooseMove n c e e' ∧ IsWebParam n c e' ∧ HasCyclicOrder e' V τ := by
  obtain ⟨e₁, h1, h2⟩ := h.exists_isWebParam hE
  have hfr : ∀ x, endFraming e₁ x = endFraming e x := fun x => by
    unfold endFraming
    rw [h1.endFrame_eq]
  obtain ⟨e₂, h3, h4, h5⟩ := h2.exists_hasCyclicOrder hE (V := V) (τ := τ)
    (fun x hx => by
      rw [h1.endFrame_eq] at hx ⊢
      rw [hfr]
      exact hV x hx)
    fun x y => by rw [hτ, h1.endFrame_eq, h1.endFrame_eq]
  exact ⟨e₂, h1.trans h3, h4, h5⟩

end Skein
