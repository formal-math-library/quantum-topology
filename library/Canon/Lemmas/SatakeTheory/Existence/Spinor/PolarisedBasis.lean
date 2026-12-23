import Canon.Lemmas.LanglandsSpectral.HK.Lattice.Stages
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SeriesDualSystem
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorDeterminant

/-!
# Lattices with a basis are polarised

Let `K` be like Laurent series over `R` in the variable `T`, and `A` like the power series.  A free
module over `K` carries the residue of a form whose matrix in a basis is invertible over `A`.  The
lattice of the basis is Lagrangian, and with any other lattice of the same index it satisfies the
hypotheses under which spinors have relative determinants.

## Main results

* `SatakeTheory.isLagrangian_of_basis`
* `SatakeTheory.isPolarised_of_basis`
-/

noncomputable section

universe u

open QuadraticMap LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

namespace SatakeTheory

/-- The lattice of a basis has a complement when the series have one. -/
theorem exists_isCompl_of_basis {R A K V ι : Type*} [CommRing R] [CommRing A] [CommRing K]
    [Algebra R A] [Algebra A K] [Algebra R K] [AddCommGroup V] [Module R V] [Module A V]
    [Module K V] [IsScalarTower R A V] [IsScalarTower A K V] [IsScalarTower R K V] [Fintype ι]
    {ρ : K →ₗ[R] A} (hρ : ∀ a, ρ (algebraMap A K a) = a) (b : Module.Basis ι K V) :
    ∃ M, IsCompl ((Submodule.span A (Set.range b)).restrictScalars R) M := by
  let L := Submodule.span A (Set.range b)
  let r : V →ₗ[R] V := ∑ i, (LinearMap.toSpanSingleton A V (b i)).restrictScalars R ∘ₗ ρ ∘ₗ
    (b.coord i).restrictScalars R
  have hr (x : V) : r x = ∑ i, ρ (b.repr x i) • b i := by
    simp [r]
  have hL (x : V) : r x ∈ L.restrictScalars R := by
    rw [hr]
    exact sum_mem fun i _ => L.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨_, LinearMap.isCompl_of_proj (f := r.codRestrict _ hL) fun x => Subtype.ext ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 x.2
  have hx : (x : V) = ∑ i, algebraMap A K (c i) • b i :=
    hc.symm.trans (Finset.sum_congr rfl fun i _ => (algebraMap_smul K _ _).symm)
  change r x = x
  rw [hr, hx, b.repr_sum_self]
  exact Finset.sum_congr rfl fun i _ => by rw [hρ, algebraMap_smul]

variable {R A K : Type u} [CommRing R] [CommRing A] [CommRing K] [Algebra R A] [Algebra A K]
  [Algebra R K] [IsScalarTower R A K] [Invertible (2 : R)] {T : A} {w : K}
  (hw : w * algebraMap A K T = 1) (hT : ∀ x : A, ∃ r y, x = algebraMap R A r + T * y)
  (hK : ∀ z : K, ∃ (m : ℕ) (a : A), z = w ^ m * algebraMap A K a) {res : K →ₗ[R] R}
  (hres : ∀ a : A, res (algebraMap A K a) = 0) {u : A} (hu : IsUnit u)
  (hres' : ∀ a b : ℕ, res (algebraMap A K (u * T ^ b) * w ^ (a + 1)) = if a = b then 1 else 0)
  {ρ : K →ₗ[R] A} (hρ : ∀ a, ρ (algebraMap A K a) = a) {V : Type u} [AddCommGroup V] [Module R V]
  [Module A V] [Module K V] [IsScalarTower R A V] [IsScalarTower A K V] [IsScalarTower R K V]
  {B : LinearMap.BilinForm K V} (hB : B.IsSymm) {Q : QuadraticForm R V}
  (hQ : ∀ x, 2 * Q x = res (B x x)) {d : ℕ} (b : Module.Basis (Fin d) K V)
  {β : Matrix (Fin d) (Fin d) A} (hβ : IsUnit β.det)
  (hb : ∀ i j, B (b i) (b j) = algebraMap A K (β i j))
include hw hT hK hres hu hres' hρ hB hQ hβ hb

/-- **The lattice of a basis is Lagrangian.** -/
theorem isLagrangian_of_basis :
    IsLagrangian Q ((Submodule.span A (Set.range b)).restrictScalars R) where
  isotropic x hx := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hx
    refine (isUnit_of_invertible (2 : R)).mul_right_eq_zero.1 ((hQ _).trans ?_)
    have h : B (∑ i, c i • b i) (∑ i, c i • b i) =
        algebraMap A K (∑ i, c i * ∑ j, c j * β j i) := by
      simp only [← algebraMap_smul K (c _), map_sum, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, hb, map_mul, smul_eq_mul]
    rw [h, hres]
  exists_isCompl := exists_isCompl_of_basis hρ b
  exists_isDualSystem F :=
    let ⟨_, _, e, f, h, hF, _⟩ :=
      exists_isDualSystem_of_basis hw hT hK hres hu hres' hB hQ b hβ hb F 0
    ⟨_, e, f, h, hF⟩

/-- **A lattice with a basis and one of the same index are polarised.** -/
theorem isPolarised_of_basis {N₀ N₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀]
    [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁]
    (b₀ : Module.Basis (Fin d) A N₀) {j₀ : N₀ →ₗ[R] V} (hj : ∀ (a : A) x, j₀ (a • x) = a • j₀ x)
    (hj₀ : ∀ i, j₀ (b₀ i) = b i) {j₁ : N₁ →ₗ[R] V} (hj₁ : Function.Injective j₁)
    {J : Ideal A} (hJ : J = Ideal.span {T}) {Γ : Submodule A (N₀ × N₁)}
    (hΓ : ∀ p, p ∈ Γ ↔ j₀ p.1 = j₁ p.2)
    (hst : ∃ e₀, ∀ e, e₀ ≤ e → IsStage R J Γ (powerStage J Γ e) (e * d) ∧
      (powerStage J Γ e).map (LinearMap.fst A N₀ N₁) = J ^ e • ⊤)
    (hle : ∀ s : Stage R J Γ, ∃ e₁, ∀ e, e₁ ≤ e → powerStage J Γ e ≤ s.1.1) :
    IsPolarised Q j₀ j₁ J Γ := by
  subst hJ
  let j : N₀ →ₗ[A] V := ⟨⟨j₀, map_add j₀⟩, hj⟩
  have hL : LinearMap.range j = Submodule.span A (Set.range b) := by
    rw [LinearMap.range_eq_map, ← b₀.span_eq, Submodule.map_span, ← Set.range_comp]
    exact congrArg (fun f => Submodule.span A (Set.range f)) (funext hj₀)
  have hL' : LinearMap.range j₀ = (Submodule.span A (Set.range b)).restrictScalars R := by
    rw [← hL]
    rfl
  have hrepr (x : N₀) (i : Fin d) : b.repr (j₀ x) i = algebraMap A K (b₀.repr x i) := by
    have h : j₀ x = ∑ i, algebraMap A K (b₀.repr x i) • b i := by
      conv_lhs => rw [← b₀.sum_repr x, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hj, hj₀, algebraMap_smul]
    rw [h, b.repr_sum_self]
  have hinj : Function.Injective j₀ := fun x y hxy => b₀.ext_elem fun i => by
    rw [← hρ (b₀.repr x i), ← hrepr, hxy, hrepr, hρ]
  obtain ⟨e₀, he₀⟩ := hst
  refine ⟨hinj, hj₁, hΓ, ?_, fun s t => ?_, ⟨⟨(_, _), (he₀ e₀ le_rfl).1⟩⟩, fun s F => ?_⟩
  · rw [hL']
    exact isLagrangian_of_basis hw hT hK hres hu hres' hρ hB hQ b hβ hb
  · obtain ⟨es, hes⟩ := hle s
    obtain ⟨et, het⟩ := hle t
    exact ⟨⟨(_, _), (he₀ (e₀ + es + et) (by omega)).1⟩, hes _ (by omega), het _ (by omega)⟩
  · obtain ⟨e₁, he₁⟩ := hle s
    obtain ⟨m, hm, e, f, h, hF, hD⟩ :=
      exists_isDualSystem_of_basis hw hT hK hres hu hres' hB hQ b hβ hb F (max e₀ e₁)
    rw [← hL'] at h hF hD
    obtain ⟨hm₀, hm₁⟩ := max_le_iff.1 hm
    choose e' he' using h.mem
    obtain rfl : (fun i => j₀ (e' i)) = e := funext he'
    refine ⟨⟨(powerStage _ Γ m, m * d), (he₀ m hm₀).1⟩, he₁ m hm₁, e', f, h, hF, fun x => ?_⟩
    have hx : j₀ x ∈ deepPart Q (LinearMap.range j₀) f ↔ ∀ i, polar Q (j₀ x) (f i) = 0 :=
      and_iff_right ⟨x, rfl⟩
    rw [← hx, hD, (he₀ m hm₀).2, ← hL, LinearMap.range_eq_map, ← Submodule.map_smul'']
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => hinj hyx ▸ hy⟩

end SatakeTheory
