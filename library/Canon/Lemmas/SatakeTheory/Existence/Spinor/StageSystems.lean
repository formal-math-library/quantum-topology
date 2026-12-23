import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Locality
import Canon.Lemmas.LanglandsSpectral.HK.Lattice.Stages
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorChange

/-!
# Dual systems at given stages

Of two polarised lattices let the first be spanned, up to a stage, by as many vectors as the rank of
the stage.  These vectors belong to a dual system whose deep part is the stage.  For a lattice with
a basis over the functions on a disc there are such vectors at all stages given by powers of the
ideal of the point, and maps of modules over these functions keep these stages.

## Main results

* `SatakeTheory.IsPolarised.exists_isDualSystem`: the dual system of such vectors.
* `SatakeTheory.IsPolarised.keepsStages_of_linear`: maps of modules keep arbitrarily small stages.
-/

noncomputable section

universe u

open QuadraticMap LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

namespace SatakeTheory

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N₀ N₁ V : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup V] [Module R V]
  {Q : QuadraticForm R V} {j₀ : N₀ →ₗ[R] V} {j₁ : N₁ →ₗ[R] V} {J : Ideal A}
  {Γ : Submodule A (N₀ × N₁)}

/-- **Vectors that span a lattice up to a stage belong to a dual system** with this stage as deep
part, if they are as many as its rank. -/
theorem IsPolarised.exists_isDualSystem [Invertible (2 : R)] (H : IsPolarised Q j₀ j₁ J Γ)
    (t : Stage R J Γ) {e : Fin t.1.2 → N₀} (he : ∀ x, ∃ a : Fin t.1.2 → R,
      x - ∑ i, a i • e i ∈ t.1.1.map (LinearMap.fst A N₀ N₁)) :
    ∃ f : Fin t.1.2 → V, IsDualSystem Q (LinearMap.range j₀) (fun i => j₀ (e i)) f ∧
      ∀ x, x ∈ t.1.1.map (LinearMap.fst A N₀ N₁) ↔ ∀ i, polar Q (j₀ x) (f i) = 0 := by
  obtain ⟨_, _, hr⟩ := t.2.2.1
  let K := t.1.1.map (LinearMap.fst A N₀ N₁)
  let π : N₀ →ₗ[R] N₀ ⧸ K := K.mkQ.restrictScalars R
  have hπ (x : N₀) : π x = 0 ↔ x ∈ K := Submodule.Quotient.mk_eq_zero K
  let G : (Fin t.1.2 → R) →ₗ[R] N₀ ⧸ K := Fintype.linearCombination R fun i => π (e i)
  have hG (a : Fin t.1.2 → R) : G a = π (∑ i, a i • e i) := by
    rw [Fintype.linearCombination_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul π _ _).symm
  have hs : Function.Surjective G := fun z => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨a, ha⟩ := he x
    exact ⟨a, (hG a).trans (sub_eq_zero.1 ((map_sub π _ _).symm.trans ((hπ _).2 ha))).symm⟩
  have hi : Function.Injective G :=
    Module.injective_of_surjective_of_rankAtStalk_eq G hs fun p => by
      have := p.nontrivial
      rw [hr p, Module.rankAtStalk_eq_finrank_of_free]
      simp
  let l : N₀ →ₗ[R] Fin t.1.2 → R := (LinearEquiv.ofBijective G ⟨hi, hs⟩).symm.toLinearMap ∘ₗ π
  have hGl (x : N₀) : G (l x) = π x := (LinearEquiv.ofBijective G ⟨hi, hs⟩).apply_symm_apply _
  have hl (x : N₀) : l x = 0 ↔ x ∈ K := by
    rw [← hπ, ← hGl, ← map_zero G, hi.eq_iff]
  have hle (i : Fin t.1.2) : l (e i) = Pi.single i 1 := hi <| by
    rw [hGl, hG]
    simp [Pi.single_apply]
  obtain ⟨u, hut, e', f', h, -, hu⟩ := H.exists_system t ∅
  have key (x : N₀) (i : Fin t.1.2) : polar Q (j₀ x) (∑ j, l (e' j) i • f' j) = l x i := by
    have hx := (hl _).2 (Submodule.map_mono hut (mk_eq_sum_smul h hu x))
    rw [map_sub, sub_eq_zero] at hx
    rw [hx, map_sum, Finset.sum_apply]
    refine (map_sum (polarBilin Q (j₀ x)) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smul, map_smul, polarBilin_apply_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
      mul_comm]
  have hff (i j : Fin t.1.2) :
      polar Q (∑ a, l (e' a) i • f' a) (∑ a, l (e' a) j • f' a) = 0 := by
    change polarBilin Q _ _ = 0
    simp [map_sum, LinearMap.sum_apply, h.polar_eq_zero]
  refine ⟨fun i => ∑ j, l (e' j) i • f' j, ⟨fun i => ⟨_, rfl⟩, fun i => ?_, hff, fun i j => ?_⟩,
    fun x => ?_⟩
  · have := hff i i
    rw [polar_self, two_nsmul, ← two_mul] at this
    exact (isUnit_of_invertible (2 : R)).mul_right_eq_zero.1 this
  · rw [key, hle, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  · simp only [key]
    exact (hl x).symm.trans funext_iff

/-- Multiples of a basis by powers of a coordinate span a lattice up to a power of its ideal. -/
theorem exists_sub_mem_pow_smul_top {T : A} (hT : ∀ x : A, ∃ r y, x = algebraMap R A r + T * y)
    {d : ℕ} (b : Module.Basis (Fin d) A N₀) (m : ℕ) (x : N₀) : ∃ a : Fin (m * d) → R,
      x - ∑ i, a i • T ^ (finProdFinEquiv.symm i).1.1 • b (finProdFinEquiv.symm i).2 ∈
        (Ideal.span {T} ^ m • ⊤ : Submodule A N₀) := by
  have h (x : A) : ∃ (a : Fin m → R) (y : A),
      x = ∑ i, algebraMap R A (a i) * T ^ i.1 + T ^ m * y := by
    induction m with
    | zero => exact ⟨0, x, by simp⟩
    | succ m ih =>
      obtain ⟨a, y, rfl⟩ := ih
      obtain ⟨r, z, rfl⟩ := hT y
      refine ⟨Fin.snoc a r, z, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      ring
  choose a y h using fun l => h (b.repr x l)
  refine ⟨fun i => a (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1, ?_⟩
  have hx : ∑ i : Fin (m * d), a (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1 •
      T ^ (finProdFinEquiv.symm i).1.1 • b (finProdFinEquiv.symm i).2 =
        ∑ l, (∑ i, algebraMap R A (a l i) * T ^ i.1) • b l := by
    rw [finProdFinEquiv.symm.sum_comp fun i : Fin m × Fin d => a i.2 i.1 • T ^ i.1.1 • b i.2,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul, algebraMap_smul]
  have hx' : x - ∑ l, (∑ i, algebraMap R A (a l i) * T ^ i.1) • b l = ∑ l, (T ^ m * y l) • b l := by
    conv_lhs => rw [← b.sum_repr x]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [← sub_smul, sub_eq_of_eq_add' (h l)]
  rw [hx, hx']
  exact sum_mem fun l _ => by
    rw [mul_smul]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self T) m) trivial

/-- **Maps of modules keep arbitrarily small stages** with dual systems, if the first lattice has a
basis over the functions on the disc of one point. -/
theorem IsPolarised.keepsStages_of_linear [Invertible (2 : R)] {T : A}
    (H : IsPolarised Q j₀ j₁ J Γ) (hJ : J = Ideal.span {T})
    (hT : ∀ x : A, ∃ r y, x = algebraMap R A r + T * y) {d : ℕ} (b : Module.Basis (Fin d) A N₀)
    (hst : ∃ e₀, ∀ e, e₀ ≤ e → IsStage R J Γ (powerStage J Γ e) (e * d) ∧
      (powerStage J Γ e).map (LinearMap.fst A N₀ N₁) = J ^ e • ⊤)
    (hle : ∀ s : Stage R J Γ, ∃ e₁, ∀ e, e₁ ≤ e → powerStage J Γ e ≤ s.1.1) {a₀ : N₀ →ₗ[A] N₀}
    {a₁ : N₁ →ₗ[A] N₁} {v : V →ₗ[R] V} (h₀ : ∀ x, j₀ (a₀ x) = v (j₀ x))
    (h₁ : ∀ x, j₁ (a₁ x) = v (j₁ x)) : KeepsStages Q j₀ J Γ v := fun s => by
  subst hJ
  obtain ⟨e₀, he₀⟩ := hst
  obtain ⟨e₁, he₁⟩ := hle s
  obtain ⟨h, h'⟩ := he₀ (max e₀ e₁) (le_max_left _ _)
  refine ⟨⟨(_, _), h⟩, he₁ _ (le_max_right _ _), fun p hp => ⟨(a₀ p.1, a₁ p.2), ⟨?_, ?_⟩, h₀ _⟩, _,
    H.exists_isDualSystem ⟨(_, _), h⟩ fun x => h' ▸ exists_sub_mem_pow_smul_top hT b _ x⟩
  · exact (H.mem_iff _).2 ((h₀ _).trans ((congrArg v ((H.mem_iff p).1 hp.1)).trans (h₁ _).symm))
  · exact Submodule.smul_mono le_rfl le_top
      ((Submodule.map_smul'' _ _ _).le (Submodule.mem_map_of_mem (f := a₀) hp.2))

end SatakeTheory
