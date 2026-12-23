import Canon.Lemmas.OblomkovRozansky.Contraction
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Prod

/-!
# Contraction of a twisted complex to a slice

Let an endomorphism `L₀` of `R` vanish on the image of an idempotent `π` and be invertible on its
kernel, as the Euler operator of a slice does, and let `ι₀` preserve that kernel.  Any operator
`T` on `R ⊗ W` that preserves the kernel of `π ⊗ 1`, squares to an operator commuting with
`ι₀ ⊗ 1` and preserving the image of `π ⊗ 1`, and has `T ι + ι T = L₀ ⊗ 1` up to terms lowering an
exhaustive filtration of `W`, is homotopy equivalent to the operator that it induces on the image
of `π ⊗ 1` (`exists_homotopy_inverse_range`).  The coefficient space `W` may be infinite
dimensional and `T` need not respect the filtration otherwise, so this applies to every equivariant
factorisation.
-/

open TensorProduct

namespace OblomkovRozansky.TensorContraction

variable {K R W : Type*} [CommRing K] [AddCommGroup R] [Module K R] [AddCommGroup W] [Module K W]

variable (R) in
/-- The tensors with coefficients in a submodule. -/
def tensorFiltration (G : Submodule K W) : Submodule K (R ⊗[K] W) :=
  LinearMap.range (G.subtype.lTensor R)

/-- A tensor with coefficient in the submodule belongs to it. -/
theorem tmul_mem_tensorFiltration {G : Submodule K W} (r : R) {w : W} (hw : w ∈ G) :
    r ⊗ₜ w ∈ tensorFiltration R G :=
  ⟨r ⊗ₜ ⟨w, hw⟩, rfl⟩

/-- Larger submodules give more tensors. -/
theorem tensorFiltration_mono {G G' : Submodule K W} (h : G ≤ G') :
    tensorFiltration R G ≤ tensorFiltration R G' := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(Submodule.inclusion h).lTensor R x, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, Submodule.subtype_comp_inclusion]

/-- An operator on the first factor keeps the tensors with coefficients in a submodule. -/
theorem rTensor_mem_tensorFiltration (f : Module.End K R) {G : Submodule K W} {x : R ⊗[K] W}
    (hx : x ∈ tensorFiltration R G) : f.rTensor W x ∈ tensorFiltration R G := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨f.rTensor G y, by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]⟩

/-- An exhaustive filtration of the coefficients exhausts the tensors. -/
theorem exists_mem_tensorFiltration {G : ℕ → Submodule K W} (hmono : Monotone G)
    (hex : ∀ w, ∃ j, w ∈ G j) (x : R ⊗[K] W) : ∃ j, x ∈ tensorFiltration R (G j) := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_mem _⟩
  | tmul r w =>
    obtain ⟨j, hj⟩ := hex w
    exact ⟨j, tmul_mem_tensorFiltration r hj⟩
  | add x y hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact ⟨max i j, add_mem (tensorFiltration_mono (hmono (le_max_left i j)) hi)
      (tensorFiltration_mono (hmono (le_max_right i j)) hj)⟩

/-- The bottom submodule gives no tensors. -/
theorem tensorFiltration_bot : tensorFiltration R (⊥ : Submodule K W) = ⊥ := by
  rw [tensorFiltration, LinearMap.range_eq_bot]
  refine TensorProduct.ext' fun r w => ?_
  rw [LinearMap.lTensor_tmul, Subsingleton.elim w 0, map_zero, TensorProduct.tmul_zero,
    LinearMap.zero_apply]

variable {π ι₀ L₀ J : Module.End K R} {T : Module.End K (R ⊗[K] W)} {G : ℕ → Submodule K W}

/-- The anticommutator with the contraction is bijective on the kernel of the projection. -/
theorem bijective_anticommutator (hπL : π * L₀ = 0)
    (hπJ : π * J = 0) (hJL : J * L₀ = 1 - π) (hLJ : L₀ * J = 1 - π)
    (hG0 : G 0 = ⊥) (hmono : Monotone G) (hex : ∀ w, ∃ j, w ∈ G j)
    (hι : ∀ x, π.rTensor W x = 0 → π.rTensor W (ι₀.rTensor W x) = 0)
    (hTP : ∀ x, π.rTensor W x = 0 → π.rTensor W (T x) = 0)
    (hN : ∀ j, ∀ x ∈ tensorFiltration R (G (j + 1)),
      T (ι₀.rTensor W x) + ι₀.rTensor W (T x) - L₀.rTensor W x ∈ tensorFiltration R (G j)) :
    Set.BijOn (fun x => T (ι₀.rTensor W x) + ι₀.rTensor W (T x))
      {x | π.rTensor W x = 0} {x | π.rTensor W x = 0} := by
  set P : Submodule K (R ⊗[K] W) := LinearMap.ker (π.rTensor W)
  have hP : ∀ {x}, x ∈ P ↔ π.rTensor W x = 0 := LinearMap.mem_ker
  set Λ : Module.End K (R ⊗[K] W) := T * ι₀.rTensor W + ι₀.rTensor W * T with hΛ
  have hΛapp : ∀ x, Λ x = T (ι₀.rTensor W x) + ι₀.rTensor W (T x) := fun x => rfl
  have hΛP : ∀ x ∈ P, Λ x ∈ P := fun x hx => by
    rw [hP, hΛapp, map_add, hTP _ (hι x (hP.mp hx)), hι _ (hTP x (hP.mp hx)), add_zero]
  have hLP : ∀ x, L₀.rTensor W x ∈ P := fun x => by
    rw [hP, ← Module.End.mul_apply, ← LinearMap.rTensor_mul, hπL, LinearMap.rTensor_zero,
      LinearMap.zero_apply]
  have hJP : ∀ x, J.rTensor W x ∈ P := fun x => by
    rw [hP, ← Module.End.mul_apply, ← LinearMap.rTensor_mul, hπJ, LinearMap.rTensor_zero,
      LinearMap.zero_apply]
  have hid : ∀ f g : Module.End K R, f * g = 1 - π → ∀ x ∈ P,
      f.rTensor W (g.rTensor W x) = x := fun f g h x hx => by
    rw [← Module.End.mul_apply, ← LinearMap.rTensor_mul, h, LinearMap.rTensor_sub,
      LinearMap.sub_apply, hP.mp hx, sub_zero]
    exact LinearMap.rTensor_id_apply W R x
  let A : Module.End K P := (L₀.rTensor W).restrict fun x _ => hLP x
  let N : Module.End K P := (Λ - L₀.rTensor W).restrict fun x hx => sub_mem (hΛP x hx) (hLP x)
  have hbij : Function.Bijective (A + N) := by
    refine bijective_add_of_filtration (fun j => (tensorFiltration R (G j)).comap P.subtype) ?_
      (fun i j hij => Submodule.comap_mono (tensorFiltration_mono (hmono hij)))
      (fun x => exists_mem_tensorFiltration hmono hex (x : R ⊗[K] W)) (fun j => ?_)
      (fun j x hx => hN j x hx)
    · show (tensorFiltration R (G 0)).comap P.subtype = ⊥
      rw [hG0, tensorFiltration_bot]
      exact (Submodule.comap_bot _).trans (Submodule.ker_subtype P)
    · refine ⟨fun x hx => rTensor_mem_tensorFiltration L₀ hx, fun x _ y _ h => ?_, fun y hy => ?_⟩
      · refine Subtype.ext ?_
        rw [← hid J L₀ hJL x x.2, ← hid J L₀ hJL y y.2]
        exact congrArg (J.rTensor W) (congrArg Subtype.val h)
      · exact ⟨⟨J.rTensor W y, hJP y⟩, rTensor_mem_tensorFiltration J hy,
          Subtype.ext (hid L₀ J hLJ y y.2)⟩
  have hAN : ∀ x : P, ((A + N) x : R ⊗[K] W) = Λ x := fun x => add_sub_cancel _ _
  refine ⟨fun x hx => hP.mp (hΛP x (hP.mpr hx)), fun x hx y hy h => ?_, fun y hy => ?_⟩
  · exact congrArg Subtype.val (hbij.1 (a₁ := ⟨x, hP.mpr hx⟩) (a₂ := ⟨y, hP.mpr hy⟩)
      (Subtype.ext (by rw [hAN, hAN]; exact h)))
  · obtain ⟨x, hx⟩ := hbij.2 ⟨y, hP.mpr hy⟩
    exact ⟨x, hP.mp x.2, (hAN x).symm.trans (congrArg Subtype.val hx)⟩

/-- **Contraction to the slice.**  The operator `T` is homotopy equivalent to the one that it
induces on the image of `π ⊗ 1`, by maps that commute with every symmetry of `T`, of the
contraction and of the projection. -/
theorem exists_homotopy_inverse_range (hπι : ∀ r, π r = 0 → π (ι₀ r) = 0) (hπL : π * L₀ = 0)
    (hπJ : π * J = 0) (hJL : J * L₀ = 1 - π) (hLJ : L₀ * J = 1 - π) (hππ : π * π = π)
    (hG0 : G 0 = ⊥) (hmono : Monotone G) (hex : ∀ w, ∃ j, w ∈ G j)
    (hTP : ∀ x, π.rTensor W x = 0 → π.rTensor W (T x) = 0)
    (hN : ∀ j, ∀ x ∈ tensorFiltration R (G (j + 1)),
      T (ι₀.rTensor W x) + ι₀.rTensor W (T x) - L₀.rTensor W x ∈ tensorFiltration R (G j))
    (hTT : ∀ y, π.rTensor W y = y → π.rTensor W (T (T y)) = T (T y))
    (hTTι : ∀ x, π.rTensor W x = 0 → T (T (ι₀.rTensor W x)) = ι₀.rTensor W (T (T x))) :
    ∃ i h : Module.End K (R ⊗[K] W),
      (∀ x, π.rTensor W (i x) = π.rTensor W x) ∧ (∀ x, i (π.rTensor W x) = i x) ∧
      (∀ x, π.rTensor W x = x → T (i x) = i (π.rTensor W (T x))) ∧
      (∀ x, x - i x = T (h x) + h (T x)) ∧
      ∀ S : Module.End K (R ⊗[K] W), Commute S T → Commute S (ι₀.rTensor W) →
        Commute S (π.rTensor W) → Commute S i ∧ Commute S h := by
  set E := π.rTensor W with hE
  set ι' := ι₀.rTensor W
  have hEE : ∀ x, E (E x) = E x := fun x => by
    rw [← Module.End.mul_apply, hE, ← LinearMap.rTensor_mul, hππ]
  have hι : ∀ x, E x = 0 → E (ι' x) = 0 := fun x hx => by
    have h : π * ι₀ = π * ι₀ * π := by
      refine LinearMap.ext fun r => ?_
      have := hπι (r - π r) (by rw [map_sub, ← Module.End.mul_apply, hππ, sub_self])
      rw [map_sub, map_sub, sub_eq_zero] at this
      exact this
    rw [← Module.End.mul_apply, hE, ← LinearMap.rTensor_mul, h, LinearMap.rTensor_mul,
      Module.End.mul_apply, ← hE, hx, map_zero]
  have hbij := bijective_anticommutator hπL hπJ hJL hLJ hG0 hmono hex hι hTP hN
  set P : Submodule K (R ⊗[K] W) := LinearMap.ker E
  have hP : ∀ {x}, x ∈ P ↔ E x = 0 := LinearMap.mem_ker
  set Λ : Module.End K (R ⊗[K] W) := T * ι' + ι' * T
  let Λ' : Module.End K P := Λ.restrict fun x hx => hP.mpr (hbij.mapsTo (hP.mp hx))
  have hΛ' : Function.Bijective Λ' :=
    ⟨fun a b h => Subtype.ext (hbij.injOn (hP.mp a.2) (hP.mp b.2) (congrArg Subtype.val h)),
      fun b => by
        obtain ⟨x, hx, hxb⟩ := hbij.surjOn (hP.mp b.2)
        exact ⟨⟨x, hP.mpr hx⟩, Subtype.ext hxb⟩⟩
  let q : (R ⊗[K] W) →ₗ[K] P :=
    LinearMap.codRestrict P (LinearMap.id - E) fun x => hP.mpr (by simp [hEE])
  let Linv : Module.End K (R ⊗[K] W) :=
    P.subtype ∘ₗ (LinearEquiv.ofBijective Λ' hΛ').symm.toLinearMap ∘ₗ q
  have hq : ∀ x, E x = 0 → (q x : R ⊗[K] W) = x := fun x hx => by simp [q, hx]
  have hLρ : ∀ x, E (Linv x) = 0 := fun x => hP.mp ((LinearEquiv.ofBijective Λ' hΛ').symm (q x)).2
  have hright : ∀ x, E x = 0 → Λ (Linv x) = x := fun x hx => by
    refine Eq.trans ?_ (hq x hx)
    exact congrArg Subtype.val ((LinearEquiv.ofBijective Λ' hΛ').apply_symm_apply (q x))
  have hleft : ∀ x, E x = 0 → Linv (T (ι' x) + ι' (T x)) = x := fun x hx => by
    refine hbij.injOn (hLρ _) hx ?_
    exact hright _ (hbij.mapsTo hx)
  have hTΛ : ∀ x, E x = 0 → T (Λ x) = Λ (T x) := fun x hx => by
    simp only [Λ, LinearMap.add_apply, Module.End.mul_apply, map_add, hTTι x hx]
    abel
  have hcomm : ∀ x, E x = 0 → T (Linv x) = Linv (T x) := fun x hx => by
    refine hbij.injOn (hTP _ (hLρ x)) (hLρ _) ?_
    calc Λ (T (Linv x)) = T (Λ (Linv x)) := (hTΛ _ (hLρ x)).symm
      _ = T x := by rw [hright x hx]
      _ = Λ (Linv (T x)) := (hright _ (hTP x hx)).symm
  let N := LinearMap.range E
  let ρ : (R ⊗[K] W) →ₗ[K] N := E.rangeRestrict
  let D' : Module.End K N := ρ ∘ₗ T ∘ₗ N.subtype
  have hfix : ∀ y : N, E y = y := fun y => by
    obtain ⟨x, hx⟩ := y.2
    rw [← hx]
    exact hEE x
  have hETE : ∀ x, E (T (E x)) = E (T x) := fun x => by
    refine (sub_eq_zero.mp ?_).symm
    rw [← map_sub, ← map_sub]
    exact hTP _ (by simp [hEE])
  obtain ⟨h1, h2, h3⟩ := homotopy_inverse_of_anticommutator (D := T) (D' := D') (ρ := ρ)
    (s := N.subtype) (ι := ι') (Linv := Linv) (fun x => Subtype.ext (hETE x).symm)
    (fun y => Subtype.ext (hfix y))
    (fun y => by
      show T (T y) = E (T (E (T y)))
      rw [hETE, hTT _ (hfix y)])
    (fun x hx => Subtype.ext (hι x (congrArg Subtype.val hx)))
    (fun x _ => Subtype.ext (hLρ x)) (fun x hx => hleft x (congrArg Subtype.val hx))
    (fun x hx => hcomm x (congrArg Subtype.val hx))
  refine ⟨(N.subtype - Linv ∘ₗ ι' ∘ₗ (T ∘ₗ N.subtype - N.subtype ∘ₗ D')) ∘ₗ ρ,
    Linv ∘ₗ ι' ∘ₗ (LinearMap.id - N.subtype ∘ₗ ρ),
    fun x => congrArg Subtype.val (h1 (ρ x)), fun x => ?_, fun x hx => ?_, fun x => h3 x, ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply,
      show ρ (E x) = ρ x from Subtype.ext (hEE x)]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, h2 (ρ x)]
    congr 1
    refine Subtype.ext ?_
    show E (T (E x)) = E (E (T x))
    rw [hETE, hEE]
  intro S hST hSι hSE
  have hc : ∀ {f : Module.End K (R ⊗[K] W)}, Commute S f → ∀ x, S (f x) = f (S x) :=
    fun h x => LinearMap.congr_fun h.eq x
  have hSL : ∀ x, E x = 0 → S (Linv x) = Linv (S x) := fun x hx => by
    have hSx : E (S x) = 0 := by rw [← hc hSE, hx, map_zero]
    refine hbij.injOn (show E (S (Linv x)) = 0 by rw [← hc hSE, hLρ, map_zero]) (hLρ _) ?_
    calc Λ (S (Linv x)) = S (Λ (Linv x)) := by
          simp only [Λ, LinearMap.add_apply, Module.End.mul_apply, map_add, hc hST, hc hSι]
      _ = S x := by rw [hright x hx]
      _ = Λ (Linv (S x)) := (hright _ hSx).symm
  have hsub : ∀ x, E (x - E x) = 0 := fun x => by simp [hEE]
  refine ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩
  · show S (E x - Linv (ι' (T (E x) - E (T (E x))))) =
      E (S x) - Linv (ι' (T (E (S x)) - E (T (E (S x)))))
    rw [map_sub, hSL _ (hι _ (hsub _)), hc hSι]
    simp only [map_sub, hc hSE, hc hST]
  · show S (Linv (ι' (x - E x))) = Linv (ι' (S x - E (S x)))
    rw [hSL _ (hι _ (hsub _)), hc hSι, map_sub, hc hSE]

end OblomkovRozansky.TensorContraction
