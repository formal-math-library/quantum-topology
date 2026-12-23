import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.HilbertGraph.Graph
import Canon.Lemmas.Subfactor.HilbertGraph.TraceVector

/-!
# The bounded vectors of `L²(M)` over `M` and over a subfactor

Let `N ≤ M` be factors with a trace of finite Jones index. The bounded vectors of `L²(M)` are the
elements of `M`, both for the right action of `M` and for that of `N`; a Pimsner–Popa basis makes
the identity a finite sum `∑ ξ ∘ ξ⋆` of the second ones.

## Main results

* `VonNeumannAlgebra.Bimodule.Model.ofStandard`: over `M`.
* `VonNeumannAlgebra.Bimodule.Model.exists_pullRight`: over `N`.
-/

universe u

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.Bimodule.Model

open StandardForm Subfactor

section Standard

variable {H K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
  {A B : Type u} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
  (f : A →ₐ[ℂ] M.toStarSubalgebra) (g : B →ₐ[ℂ] N.toStarSubalgebra) (S : StandardForm N)
  {V : ModuleCat.{u} (A ⊗[ℂ] Bᵐᵒᵖ)}

/-- **The bounded vectors of `L²(N)`** are the elements of `N`. Here `M` acts from the left through
a homomorphism `ρ : M → N`. -/
def ofStandard (ρ : NormalStarAlgHom M N) (e : V ≃+ N.toStarSubalgebra)
    (he : ∀ a b v, e ((a ⊗ₜ[ℂ] op b) • v) = ρ (f a) * e v * g b) :
    Model f g S V (pullLeft ρ S.toBimodule) where
  vec := e.trans <| AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun n => (⟨S.rep n, mem_boundedVectors.2 (S.toBimodule.left_right_comm n)⟩ :
      S.boundedVectors (pullLeft ρ S.toBimodule))) fun n n' => Subtype.ext (map_add S.rep n n'))
    ⟨fun n n' h => S.rep_injective (congrArg Subtype.val h), fun ξ => by
      obtain ⟨n, hn⟩ := S.exists_rep_eq_of_commute (mem_boundedVectors.1 ξ.2)
      exact ⟨n, Subtype.ext hn⟩⟩
  vec_smul a b v := by
    show S.rep (e _) = S.rep (ρ (f a)) ∘L S.rep (e v) ∘L S.rep (g b)
    rw [he, map_mul, map_mul]
    rfl
  exists_frame := by
    let o : S.boundedVectors (pullLeft ρ S.toBimodule) :=
      ⟨S.rep 1, mem_boundedVectors.2 (S.toBimodule.left_right_comm 1)⟩
    refine ⟨Unit, inferInstance, fun _ => o, fun _ => o, ?_⟩
    rw [Fintype.sum_unique]
    show S.rep 1 ∘L ContinuousLinearMap.adjoint (S.rep 1) = 1
    rw [map_one, ContinuousLinearMap.adjoint_one]
    rfl

end Standard

section Inclusion

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M N : VonNeumannAlgebra H}

/-- **The isometry of `L²(N)` into `L²(M)`** for a trace `τ` of `M`: it commutes with both actions
of `N`, and it is a bounded vector whose multiples `b ι`, for a quasi-basis `b`, form a frame. -/
theorem exists_inclusion_vector (hle : N ≤ M) (S : StandardForm N) (T : StandardForm M)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) {n : ℕ} {b : Fin n → H →L[ℂ] H}
    (hb : IsQuasiBasis M (traceExpectation N τ) b) :
    ∃ ι : S.space →L[ℂ] T.space, (∀ v, ‖ι v‖ = ‖v‖) ∧
      (∀ y, ι ∘L S.rep y = T.rep (inclusion hle y) ∘L ι) ∧
      (∀ y, ι ∘L (S.right y).unop = (T.right (inclusion hle y)).unop ∘L ι) ∧
      (∀ x, T.rep x ∘L ι = 0 → x = 0) ∧
      ∑ j, (T.rep ⟨b j, hb.1 j⟩ ∘L ι) ∘L ContinuousLinearMap.adjoint (T.rep ⟨b j, hb.1 j⟩ ∘L ι) =
        1 := by
  obtain ⟨Ω, hΩ, hΩr, hΩd⟩ := S.exists_traceVector (hτ.of_le hle)
  obtain ⟨Θ, hΘ, hΘr, hΘd⟩ := T.exists_traceVector hτ
  let e : N.toStarSubalgebra →ₗ[ℂ] S.space :=
    { toFun := fun y => S.rep y Ω
      map_add' := fun x y => by rw [map_add, add_apply]
      map_smul' := fun c x => by rw [map_smul, smul_apply, RingHom.id_apply] }
  let k : N.toStarSubalgebra →ₗ[ℂ] T.space :=
    { toFun := fun y => T.rep (inclusion hle y) Θ
      map_add' := fun x y => by
        rw [show inclusion hle (x + y) = inclusion hle x + inclusion hle y from rfl, map_add,
          add_apply]
      map_smul' := fun c x => by
        rw [show inclusion hle (c • x) = c • inclusion hle x from rfl, map_smul, smul_apply,
          RingHom.id_apply] }
  have hinner : ∀ x y : N.toStarSubalgebra, ⟪k x, k y⟫_ℂ = ⟪e x, e y⟫_ℂ := fun x y =>
    (hΘ _ _).trans (hΩ x y).symm
  have hnorm : ∀ x, ‖k x‖ ≤ 1 * ‖e x‖ := fun x => by
    rw [one_mul, norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  let ι : S.space →L[ℂ] T.space := k.extendOfNorm e
  have hι : ∀ y, ι (S.rep y Ω) = T.rep (inclusion hle y) Θ :=
    LinearMap.extendOfNorm_eq (f := k) (e := e) hΩd ⟨1, hnorm⟩
  have hext : ∀ {A B : S.space →L[ℂ] T.space}, (∀ y, A (S.rep y Ω) = B (S.rep y Ω)) → A = B :=
    fun {A B} h => DFunLike.coe_injective (hΩd.equalizer A.continuous B.continuous (funext h))
  have hmul : ∀ x y, T.rep (inclusion hle (x * y)) Θ =
      T.rep (inclusion hle x) (T.rep (inclusion hle y) Θ) := fun x y =>
    T.rep_mul_apply (inclusion hle x) (inclusion hle y) Θ
  refine ⟨ι, congrFun (hΩd.equalizer (by fun_prop) continuous_norm (funext fun x => ?_)),
    fun y => hext fun z => ?_, fun y => hext fun z => ?_, fun x hx => ?_, ?_⟩
  · show ‖ι (S.rep x Ω)‖ = ‖S.rep x Ω‖
    rw [hι, norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    exact congrArg (fun z : ℂ => √z.re) (hinner x x)
  · show ι (S.rep y (S.rep z Ω)) = T.rep (inclusion hle y) (ι (S.rep z Ω))
    rw [← S.rep_mul_apply, hι, hι, hmul]
  · show ι ((S.right y).unop (S.rep z Ω)) = (T.right (inclusion hle y)).unop (ι (S.rep z Ω))
    rw [← S.rep_right_comm, hΩr, ← S.rep_mul_apply, hι, hι, hmul, ← hΘr, T.rep_right_comm]
  · have h : T.rep x (ι (S.rep 1 Ω)) = 0 := congrArg (fun A : S.space →L[ℂ] T.space => A _) hx
    rw [hι, show inclusion hle 1 = 1 from rfl, ← T.rep_mul_apply, mul_one] at h
    refine Subtype.ext (hτ.2.2.2 x x.2 ?_)
    rw [← hΘ, h, inner_zero_left]
  · have hadj : ∀ y : M.toStarSubalgebra, ContinuousLinearMap.adjoint ι (T.rep y Θ) =
        S.rep ⟨traceExpectation N τ y, hτ.traceExpectation_mem hle y.2⟩ Ω := fun y => by
      refine hΩd.eq_of_inner_right ℂ fun z => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, hι, hΘ, hΩ]
      have hz : star (z : H →L[ℂ] H) ∈ N := star_mem z.2
      exact (hτ.mul_comm (hle hz) y.2).trans <| (hτ.traceExpectation_mul hle y.2 hz).symm.trans
        (hτ.mul_comm (hle (hτ.traceExpectation_mem hle y.2)) (hle hz))
    refine DFunLike.coe_injective (hΘd.equalizer (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) (funext fun x => ?_))
    have hsum : ∑ j, (⟨b j, hb.1 j⟩ : M.toStarSubalgebra) * inclusion hle
        ⟨traceExpectation N τ (star (b j) * x), hτ.traceExpectation_mem hle
          (mul_mem (star_mem (hb.1 j)) x.2)⟩ = x := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      exact hb.2 x x.2
    have hterm : ∀ j, T.rep ⟨b j, hb.1 j⟩ (ι (ContinuousLinearMap.adjoint
        (T.rep ⟨b j, hb.1 j⟩ ∘L ι) (T.rep x Θ))) = T.rep ((⟨b j, hb.1 j⟩ : M.toStarSubalgebra) *
          inclusion hle ⟨traceExpectation N τ (star (b j) * x), hτ.traceExpectation_mem hle
            (mul_mem (star_mem (hb.1 j)) x.2)⟩) Θ := fun j => by
      rw [T.rep_mul_apply, ← hι, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.star_eq_adjoint (T.rep _), ← map_star, ← T.rep_mul_apply, hadj]
      rfl
    calc _ = ∑ j, T.rep ⟨b j, hb.1 j⟩ (ι (ContinuousLinearMap.adjoint
          (T.rep ⟨b j, hb.1 j⟩ ∘L ι) (T.rep x Θ))) := sum_apply _ _ _
      _ = T.rep x Θ := by
        rw [Finset.sum_congr rfl fun j _ => hterm j, ← sum_apply, ← map_sum, hsum]

variable {A B : Type u} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
  (f : A →ₐ[ℂ] M.toStarSubalgebra) (g : B →ₐ[ℂ] N.toStarSubalgebra)
  {V : ModuleCat.{u} (A ⊗[ℂ] Bᵐᵒᵖ)}

/-- **The bounded vectors of `L²(M)` over a subfactor** `N` of finite index are the elements of `M`,
which act on an isometry of `L²(N)` into `L²(M)`. -/
theorem exists_pullRight (hM : M.IsIIOneFactor) (hle : N ≤ M) (hidx : jonesIndex N M ≠ ⊤)
    (S : StandardForm N) (T : StandardForm M) (e : V ≃+ M.toStarSubalgebra)
    (he : ∀ a b v, e ((a ⊗ₜ[ℂ] op b) • v) = f a * e v * inclusion hle (g b)) :
    ∃ (ι : S.space →L[ℂ] T.space)
      (m : Model f g S V (pullRight (inclusion hle) T.toBimodule)), (∀ v, ‖ι v‖ = ‖v‖) ∧
      (∀ y, ι ∘L S.rep y = T.rep (inclusion hle y) ∘L ι) ∧ ∀ v, (m.vec v).1 = T.rep (e v) ∘L ι := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  obtain ⟨n, b, hb⟩ := exists_isQuasiBasis_of_jonesIndex_ne_top hM.1 hle hτ hidx
  obtain ⟨ι, hn, hl, hr, hi, h1⟩ := exists_inclusion_vector hle S T hτ hb
  have hmem : ∀ x, T.rep x ∘L ι ∈ S.boundedVectors (pullRight (inclusion hle) T.toBimodule) :=
    fun x => mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun v =>
      (congrArg (fun A : S.space →L[ℂ] T.space => T.rep x (A v)) (hr y)).trans
        (T.rep_right_comm x (inclusion hle y) (ι v))
  let o : M.toStarSubalgebra →+ S.boundedVectors (pullRight (inclusion hle) T.toBimodule) :=
    AddMonoidHom.mk' (fun x => ⟨T.rep x ∘L ι, hmem x⟩) fun x y => Subtype.ext <|
      ContinuousLinearMap.ext fun v =>
        congrArg (fun A : T.space →L[ℂ] T.space => A (ι v)) (map_add T.rep x y)
  have hsurj : Function.Surjective o := fun ξ => by
    refine ⟨∑ j, ⟨b j, hb.1 j⟩ * inclusion hle (innerN (o ⟨b j, hb.1 j⟩) ξ), Subtype.ext <|
      ContinuousLinearMap.ext fun v => ?_⟩
    have hj : ∀ j, T.rep (⟨b j, hb.1 j⟩ * inclusion hle (innerN (o ⟨b j, hb.1 j⟩) ξ)) (ι v) =
        ((T.rep ⟨b j, hb.1 j⟩ ∘L ι) ∘L ContinuousLinearMap.adjoint (T.rep ⟨b j, hb.1 j⟩ ∘L ι))
          (ξ.1 v) := fun j => by
      rw [T.rep_mul_apply]
      exact congrArg (T.rep ⟨b j, hb.1 j⟩) ((congrArg (fun A : S.space →L[ℂ] T.space => A v)
        (hl (innerN (o ⟨b j, hb.1 j⟩) ξ)).symm).trans
          (congrArg (fun A : S.space →L[ℂ] S.space => ι (A v)) (rep_innerN (o ⟨b j, hb.1 j⟩) ξ)))
    have hv : ∀ w : T.space, ∑ j, ((T.rep ⟨b j, hb.1 j⟩ ∘L ι) ∘L
        ContinuousLinearMap.adjoint (T.rep ⟨b j, hb.1 j⟩ ∘L ι)) w = w := fun w =>
      (sum_apply _ _ w).symm.trans (congrArg (fun A : T.space →L[ℂ] T.space => A w) h1)
    exact (congrArg (fun A : T.space →L[ℂ] T.space => A (ι v)) (map_sum T.rep _ _)).trans
      ((sum_apply _ _ _).trans ((Finset.sum_congr rfl fun j _ => hj j).trans (hv (ξ.1 v))))
  refine ⟨ι, ⟨e.trans (AddEquiv.ofBijective o ⟨(injective_iff_map_eq_zero o).2 fun x hx =>
    hi x (congrArg Subtype.val hx), hsurj⟩), fun a b v => ?_, ?_⟩, hn, hl, fun v => rfl⟩
  · refine ContinuousLinearMap.ext fun w => ?_
    show T.rep (e _) (ι w) = T.rep (f a) (T.rep (e v) (ι (S.rep (g b) w)))
    rw [he, T.rep_mul_apply, T.rep_mul_apply]
    exact congrArg (fun A : S.space →L[ℂ] T.space => T.rep (f a) (T.rep (e v) (A w)))
      (hl (g b)).symm
  · exact ⟨Fin n, inferInstance, fun j => o ⟨b j, hb.1 j⟩, fun j => o ⟨b j, hb.1 j⟩, h1⟩

/-- The bounded vectors of `L²(M)` over a subfactor of finite index are the elements of `M`. -/
theorem nonempty_pullRight (hM : M.IsIIOneFactor) (hle : N ≤ M) (hidx : jonesIndex N M ≠ ⊤)
    (S : StandardForm N) (T : StandardForm M) (e : V ≃+ M.toStarSubalgebra)
    (he : ∀ a b v, e ((a ⊗ₜ[ℂ] op b) • v) = f a * e v * inclusion hle (g b)) :
    Nonempty (Model f g S V (pullRight (inclusion hle) T.toBimodule)) := by
  obtain ⟨-, m, -⟩ := exists_pullRight f g hM hle hidx S T e he
  exact ⟨m⟩

end Inclusion

end VonNeumannAlgebra.Bimodule.Model
