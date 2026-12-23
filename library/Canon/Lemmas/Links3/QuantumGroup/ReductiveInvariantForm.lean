/-
Invariant forms on the Lie algebra of a root datum.
-/
import Canon.Lemmas.Links3.QuantumGroup.ReductiveWeightForm
import Canon.Lemmas.Links3.QuantumGroup.SerreInvariantForm

/-!
# Invariant forms on the Lie algebra of a root datum

Every symmetric nondegenerate form on the weights that is invariant under the simple reflections
comes from a nondegenerate invariant symmetric form on the Lie algebra of the root datum.

## Main results

* `Published3.ReductiveLie.exists_serreSplit`: the Lie algebra is the sum of Serre's Lie algebra
  and its centre.
* `Published3.ReductiveLie.exists_invariantForm`: the invariant form of a form on the weights.
-/

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.lieAlgebra Module

namespace Published3.ReductiveLie

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type*) [Field k] [CharZero k]

/-- The Lie algebra of a root datum is the sum of Serre's Lie algebra of its Cartan matrix and
central members of its Cartan subalgebra. -/
theorem exists_serreSplit [DecidableEq I] :
    FiniteDimensional k (Matrix.ToLieAlgebra k G.cartan.cartan) ∧
    ∃ (φ : G.lieAlgebra k →ₗ⁅k⁆ Matrix.ToLieAlgebra k G.cartan.cartan)
      (s : Matrix.ToLieAlgebra k G.cartan.cartan →ₗ⁅k⁆ G.lieAlgebra k),
      (∀ i, φ (e G k i) = serreE k G.cartan.cartan i) ∧
      (∀ i, φ (f G k i) = serreF k G.cartan.cartan i) ∧
      (∀ t ∈ Submodule.span k (Set.range (h G k)),
        ∃ c : I → k, s (φ t) = ∑ j, c j • h G k (G.coroot j)) ∧
      (∀ y, φ (s y) = y) ∧ ∀ x, x - s (φ x) ∈ Submodule.span k (Set.range (h G k)) ∧
        ∀ y : G.lieAlgebra k, ⁅x - s (φ x), y⁆ = 0 := by
  obtain ⟨φ, hE, hF, hH⟩ := exists_serreHom G k
  obtain ⟨s, hsE, hsF, hsH⟩ := FurtherNotions.SerreHalf.IsChevalleySystem.exists_lieHom (K := k)
    (a := G.cartan.cartan) (e := e G k) (f := f G k) (h := fun i => h G k (G.coroot i))
    { lie_e_f_self := lie_e_f G k
      lie_e_f := fun i j => lie_e_f_of_ne G k
      lie_h_e := fun i j => by rw [lie_h_e, G.coroot_root, Int.cast_smul_eq_zsmul]
      lie_h_f := fun i j => by rw [lie_h_f, G.coroot_root, Int.cast_smul_eq_zsmul] }
    (fun i j => lie_h_h G k _ _)
    (fun i j hij => by rw [← serreExp_eq G.cartan hij, serre_e G k hij])
    (fun i j hij => by rw [← serreExp_eq G.cartan hij, serre_f G k hij])
  have hφs (y) : φ (s y) = y := DFunLike.congr_fun (serre_hom_ext k _
    (fun i => by rw [LieHom.comp_apply, hsH, hH]; rfl)
    (fun i => by rw [LieHom.comp_apply, hsE, hE]; rfl)
    (fun i => by rw [LieHom.comp_apply, hsF, hF]; rfl) : φ.comp s = LieHom.id) y
  have hfin : FiniteDimensional k (Matrix.ToLieAlgebra k G.cartan.cartan) :=
    Module.Finite.of_surjective φ.toLinearMap fun y => ⟨s y, hφs y⟩
  obtain ⟨H, b, hb, -⟩ := exists_serreBasis G.isFiniteType k
  have := b.isKilling G.cartan hb G.isFiniteType
  have ht (t) (ht : t ∈ Submodule.span k (Set.range (h G k))) :
      ∃ c : I → k, s (φ t) = ∑ j, c j • h G k (G.coroot j) ∧
        ∀ x : G.lieAlgebra k, ⁅t - ∑ j, c j • h G k (G.coroot j), x⁆ = 0 := by
    obtain ⟨c, hc⟩ := exists_central_split ht
    have h1 : φ (t - ∑ j, c j • h G k (G.coroot j)) = 0 := by
      rw [← LieSubmodule.mem_bot (R := k) (L := Matrix.ToLieAlgebra k G.cartan.cartan),
        ← LieAlgebra.center_eq_bot, LieModule.mem_maxTrivSubmodule]
      intro y
      rw [← hφs y, ← LieHom.map_lie, ← lie_skew, hc, neg_zero, map_zero]
    rw [map_sub, sub_eq_zero] at h1
    exact ⟨c, by simp only [h1, map_sum, map_smul, hH, hsH], hc⟩
  refine ⟨hfin, φ, s, hE, hF, fun t h => (ht t h).imp fun _ hc => hc.1, hφs, mem_of_generators G k
    { carrier := {x | x - s (φ x) ∈ Submodule.span k (Set.range (h G k)) ∧
        ∀ y : G.lieAlgebra k, ⁅x - s (φ x), y⁆ = 0}
      add_mem' := fun {x y} hx hy => ⟨?_, fun z => ?_⟩
      zero_mem' := ⟨by simp, by simp⟩
      smul_mem' := fun c x hx => ⟨?_, fun z => ?_⟩
      lie_mem' := fun {x y} hx hy => ?_ } (fun μ => ?_) (fun i => ?_) (fun i => ?_)⟩
  · rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hx.1 hy.1
  · rw [map_add, map_add, add_sub_add_comm, add_lie, hx.2, hy.2, add_zero]
  · rw [map_smul, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ c hx.1
  · rw [map_smul, map_smul, ← smul_sub, smul_lie, hx.2, smul_zero]
  · have h1 : ⁅x, y⁆ - s (φ ⁅x, y⁆) = 0 := by
      have h2 := hx.2 y
      have h3 := hy.2 (s (φ x))
      rw [sub_lie, sub_eq_zero] at h2
      rw [← lie_skew, neg_eq_zero, lie_sub, sub_eq_zero] at h3
      rw [LieHom.map_lie, LieHom.map_lie, h2, h3, sub_self]
    exact ⟨by rw [h1]; exact zero_mem _, fun z => by rw [h1, zero_lie]⟩
  · obtain ⟨c, hc, hc'⟩ := ht _ (Submodule.subset_span ⟨μ, rfl⟩)
    exact ⟨by
      rw [hc]
      exact sub_mem (Submodule.subset_span ⟨μ, rfl⟩) (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)), by rw [hc]; exact hc'⟩
  · have h1 : e G k i - s (φ (e G k i)) = 0 := by rw [hE, hsE, sub_self]
    exact ⟨by rw [h1]; exact zero_mem _, fun z => by rw [h1, zero_lie]⟩
  · have h1 : f G k i - s (φ (f G k i)) = 0 := by rw [hF, hsF, sub_self]
    exact ⟨by rw [h1]; exact zero_mem _, fun z => by rw [h1, zero_lie]⟩

variable {k} in
omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CharZero k] in
/-- The values of a nondegenerate form on a basis are an invertible matrix. -/
theorem isUnit_det_gram {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ Λ)
    {B : Λ →ₗ[ℤ] Λ →ₗ[ℤ] k} (hn : Function.Injective (B.liftBaseChange k)) :
    IsUnit (Matrix.of fun j l => B (b j) (b l)).det := by
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have h1 : ∑ j, v j • (b.baseChange k) j = 0 := hn <| by
    rw [map_zero]
    refine b.ext fun l => Eq.trans ?_ (congrFun hv0 l)
    simp [Matrix.vecMul, dotProduct]
  exact hv (funext fun j => Fintype.linearIndependent_iff.1 (b.baseChange k).linearIndependent v
    h1 j)

variable {k} in
/-- A symmetric nondegenerate form on the weights gives a symmetric form on the Cartan subalgebra,
and identifies the weights with members of it. -/
theorem exists_cartanForm {B : Λ →ₗ[ℤ] Λ →ₗ[ℤ] k} (hs : ∀ x y, B x y = B y x)
    (hn : Function.Injective (B.liftBaseChange k)) :
    ∃ (β : LinearMap.BilinForm k (G.lieAlgebra k)) (w : Λ →+ G.lieAlgebra k), β.IsSymm ∧
      (∀ x, w x ∈ Submodule.span k (Set.range (h G k))) ∧
      (∀ (x : Λ) (μ : Λ →+ ℤ), β (w x) (h G k μ) = (μ x : k)) ∧
      (∀ (c : k) (x : Λ) (μ : Λ →+ ℤ), (∀ y, c * B x y = (μ y : k)) → c • w x = h G k μ) ∧
      ∀ (ξ : Dual k (G.lieAlgebra k)) (x y : Λ), (∀ μ : Λ →+ ℤ, ξ (h G k μ) = (μ x : k)) →
        ξ (w y) = B y x := by
  classical
  let b := Module.Free.chooseBasis ℤ Λ
  let M : Matrix _ _ k := Matrix.of fun j l => B (b j) (b l)
  have hM : IsUnit M.det := isUnit_det_gram b hn
  have hMs : M⁻¹.transpose = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    exact congrArg _ (Matrix.ext fun j l => hs _ _)
  have hx (x y : Λ) : B x y = ∑ i, (b.repr y i : k) * B x (b i) := by
    conv_lhs => rw [← b.sum_repr y, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul]
  have hμ (μ : Λ →+ ℤ) (y : Λ) : (μ y : k) = ∑ i, (b.repr y i : k) * (μ (b i) : k) := by
    conv_lhs => rw [← b.sum_repr y, map_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, smul_eq_mul, Int.cast_mul]
  choose χ hχ using exists_weightForm G k
  obtain ⟨β, hβ⟩ : ∃ β : LinearMap.BilinForm k (G.lieAlgebra k),
      ∀ x y, β x y = ∑ l, ∑ j, M⁻¹ j l * (χ (b j) x * χ (b l) y) :=
    ⟨∑ l, ∑ j, M⁻¹ j l • (χ (b j)).smulRight (χ (b l)), fun x y => by simp [LinearMap.sum_apply]⟩
  obtain ⟨w, hw⟩ : ∃ w : Λ →+ G.lieAlgebra k,
      ∀ x, w x = ∑ j, B x (b j) • h G k (b.coord j).toAddMonoidHom :=
    ⟨AddMonoidHom.mk' (fun x => ∑ j, B x (b j) • h G k (b.coord j).toAddMonoidHom) fun x y => by
      simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib], fun _ => rfl⟩
  have hξ (ξ : Dual k (G.lieAlgebra k)) (x y : Λ) (h1 : ∀ μ : Λ →+ ℤ, ξ (h G k μ) = (μ x : k)) :
      ξ (w y) = B y x := by
    rw [hw, map_sum, hx y]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, h1, smul_eq_mul, mul_comm]; rfl
  refine ⟨β, w, ⟨fun x y => ?_⟩, fun x => ?_, fun x μ => ?_, fun c x μ h1 => ?_, hξ⟩
  · rw [hβ, hβ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← congrFun₂ hMs, Matrix.transpose_apply, mul_comm (χ (b j) x)]
  · rw [hw]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · have h1 : Matrix.vecMul (fun j => B x (b j)) M⁻¹ = fun i => (b.repr x i : k) := by
      rw [show (fun j => B x (b j)) = Matrix.vecMul (fun i => (b.repr x i : k)) M from
        funext fun j => (hs _ _).trans ((hx _ _).trans (Finset.sum_congr rfl fun i _ => by
          rw [hs]; rfl)), Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hM, Matrix.vecMul_one]
    rw [hβ, hμ]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← congrFun h1 l, Matrix.vecMul, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hξ _ _ _ (hχ (b j)), hχ]; ring
  · rw [hw, Finset.smul_sum, h_eq_sum G k b μ]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, h1]

variable {G k}

/-- **The invariant form of a form on the weights**: a symmetric nondegenerate form on the weights
that is invariant under the simple reflections comes from a nondegenerate invariant symmetric form
on the Lie algebra. -/
theorem exists_invariantForm {B : Λ →ₗ[ℤ] Λ →ₗ[ℤ] k} (hs : ∀ x y, B x y = B y x)
    (hn : Function.Injective (B.liftBaseChange k))
    (hi : ∀ i x y, B (x - G.coroot i x • G.root i) (y - G.coroot i y • G.root i) = B x y) :
    ∃ κ : LinearMap.BilinForm k (G.lieAlgebra k), κ.IsSymm ∧ κ.lieInvariant (G.lieAlgebra k) ∧
      κ.Nondegenerate ∧ ∃ w : Λ →+ G.lieAlgebra k,
        (∀ x, w x ∈ Submodule.span k (Set.range (h G k))) ∧
          (∀ (x : Λ) (μ : Λ →+ ℤ), κ (w x) (h G k μ) = (μ x : k)) ∧
            ∀ x y, κ (w x) (w y) = B x y := by
  classical
  obtain ⟨β, w, hβs, hw, hβw, hwh, hξ⟩ := exists_cartanForm G hs hn
  have h1 (i : I) (x : Λ) : 2 * B (G.root i) x = G.coroot i x * B (G.root i) (G.root i) := by
    have h2 := hi i (G.root i) x
    rw [G.coroot_root, G.cartan.cartan_diag] at h2
    simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul] at h2
    push_cast at h2
    linear_combination -h2
  have h2 (i : I) : B (G.root i) (G.root i) ≠ 0 := fun h0 => by
    have h3 : w (G.root i) = 0 := by
      rw [← one_smul k (w _), hwh 1 (G.root i) 0 fun y => by simpa [h0] using h1 i y, h_zero]
    have h4 := hβw (G.root i) (G.coroot i)
    simp [h3, G.coroot_root, G.cartan.cartan_diag] at h4
  let c (i : I) : k := 2 / B (G.root i) (G.root i)
  have hc0 (i : I) : c i ≠ 0 := div_ne_zero two_ne_zero (h2 i)
  have hc (i : I) (x : Λ) : c i * B (G.root i) x = (G.coroot i x : k) := by
    rw [div_mul_eq_mul_div, h1, mul_div_cancel_right₀ _ (h2 i)]
  obtain ⟨hfin, φ, s, hE, hF, hsφ, hφs, hsplit⟩ := exists_serreSplit G k
  obtain ⟨κ₀, hs₀, hi₀, hn₀, hκ₀⟩ := exists_serreForm G.isFiniteType hc0 fun i j => by
    rw [← G.coroot_root, ← G.coroot_root, ← hc, ← hc, hs (G.root j)]
    ring
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : LinearMap.BilinForm k (G.lieAlgebra k),
      ∀ x y, κ₁ x y = κ₀ (φ x) (φ y) :=
    ⟨κ₀.compl₁₂ φ.toLinearMap φ.toLinearMap, fun _ _ => rfl⟩
  have hs₁ : κ₁.IsSymm := ⟨fun x y => by rw [hκ₁, hκ₁, hs₀.eq]⟩
  have hi₁ : κ₁.lieInvariant (G.lieAlgebra k) := fun x y z => by
    rw [hκ₁, hκ₁, LieHom.map_lie, LieHom.map_lie, hi₀]
  obtain ⟨P, hP⟩ : ∃ P : G.lieAlgebra k →ₗ[k] G.lieAlgebra k, ∀ x, P x = x - s (φ x) :=
    ⟨LinearMap.id - s.toLinearMap ∘ₗ φ.toLinearMap, fun _ => rfl⟩
  have hPl (x y : G.lieAlgebra k) : P ⁅x, y⁆ = 0 := by
    have h3 := (hsplit x).2 y
    have h4 := (hsplit y).2 (s (φ x))
    rw [sub_lie, sub_eq_zero] at h3
    rw [← lie_skew, neg_eq_zero, lie_sub, sub_eq_zero] at h4
    rw [hP, LieHom.map_lie, LieHom.map_lie, h3, h4, sub_self]
  obtain ⟨δ, hδ⟩ : ∃ δ : LinearMap.BilinForm k (G.lieAlgebra k),
      ∀ x y, δ x y = β x y - κ₁ x y := ⟨β - κ₁, fun _ _ => rfl⟩
  have hδs : δ.IsSymm := ⟨fun x y => by rw [hδ, hδ, hβs.eq, hs₁.eq]⟩
  have hδ0 (i : I) (t) (ht : t ∈ Submodule.span k (Set.range (h G k))) :
      δ (h G k (G.coroot i)) t = 0 := by
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨μ, rfl⟩ := hx
      rw [hδ, form_coroot hi₁ hs₁, hκ₁, hE, hF, hκ₀, ← hwh (c i) (G.root i) (G.coroot i) (hc i),
        map_smul, LinearMap.smul_apply, hβw, smul_eq_mul, sub_self]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  have hδP (t u) (ht : t ∈ Submodule.span k (Set.range (h G k)))
      (hu : u ∈ Submodule.span k (Set.range (h G k))) : δ (P t) u = δ t u := by
    obtain ⟨a, ha⟩ := hsφ t ht
    rw [hP, map_sub, LinearMap.sub_apply, ha, map_sum, LinearMap.sum_apply, sub_eq_self]
    exact Finset.sum_eq_zero fun j _ => by
      rw [map_smul, LinearMap.smul_apply, hδ0 j u hu, smul_zero]
  obtain ⟨κ, hκ⟩ : ∃ κ : LinearMap.BilinForm k (G.lieAlgebra k),
      ∀ x y, κ x y = κ₁ x y + δ (P x) (P y) := ⟨κ₁ + δ.compl₁₂ P P, fun _ _ => rfl⟩
  have hκs : κ.IsSymm := ⟨fun x y => by rw [hκ, hκ, hs₁.eq, hδs.eq]⟩
  have hκi : κ.lieInvariant (G.lieAlgebra k) := fun x y z => by
    rw [hκ, hκ, hPl, hPl, map_zero, map_zero, LinearMap.zero_apply, add_zero, add_zero, hi₁]
  have hκβ (t u) (ht : t ∈ Submodule.span k (Set.range (h G k)))
      (hu : u ∈ Submodule.span k (Set.range (h G k))) : κ t u = β t u := by
    rw [hκ, hδP _ _ ht (hP u ▸ (hsplit u).1), hδs.eq, hδP _ _ hu ht, hδs.eq, hδ, add_sub_cancel]
  have hκw (x : Λ) (μ : Λ →+ ℤ) : κ (w x) (h G k μ) = (μ x : k) := by
    rw [hκβ _ _ (hw x) (Submodule.subset_span ⟨μ, rfl⟩), hβw]
  refine ⟨κ, hκs, hκi, hκs.isRefl.nondegenerate_iff_separatingLeft.2 fun x hx => ?_, w, hw, hκw,
    fun x y => by rw [hs, hξ (κ (w x)) x y (hκw x)]⟩
  have h3 : φ x = 0 := hn₀ <| by
    rw [map_zero]
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.zero_apply, ← hx (s y), hκ, hκ₁, hφs, hP (s y), hφs, sub_self, map_zero,
      add_zero]
  refine eq_zero_of_form_weightVector hκw ?_ fun y => by rw [hκs.eq, hx]
  have h4 := (hsplit x).1
  rwa [h3, map_zero, sub_zero] at h4

end Published3.ReductiveLie
