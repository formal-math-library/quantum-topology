import Canon.Lemmas.VonNeumann.Elements
import Canon.Lemmas.VonNeumann.StandardForm.Basic
import Canon.Lemmas.VonNeumann.TransposeBimodule.Fusion

/-!
# Connes fusion over the opposite algebra

A standard form of `N` is one of the opposite algebra, with left and right exchanged, and an
`M`-`N`- and an `N`-`P`-bimodule become, in the opposite order, bimodules to be fused over it. The
two fusions are the same space, and an operator on one factor of the one is an operator on the
other factor of the other. The opposite algebra enters through a bijective normal
antihomomorphism.

## Main results

* `VonNeumannAlgebra.StandardForm.opposite`: the standard form of the opposite algebra.
* `VonNeumannAlgebra.RelativeTensorProduct.exists_opposite`: the unitary between the two fusions.
* `VonNeumannAlgebra.RelativeTensorProduct.comp_pairing_of_first`,
  `VonNeumannAlgebra.RelativeTensorProduct.comp_pairing_of_second`: the exchange of the factors.
-/

universe u

open Filter Topology CategoryTheory TomitaTakesaki
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

attribute [local instance] elementsAddCommMonoid elementsModule

open StandardForm

variable {H K K' L G G' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] [CompleteSpace G']
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {N' : VonNeumannAlgebra K'}
  {P : VonNeumannAlgebra L} {Q : VonNeumannAlgebra G} {Q' : VonNeumannAlgebra G'}

namespace StandardForm

variable (S : StandardForm N) (θ : N'.toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra)
  (h1 : θ 1 = 1) (hstar : ∀ x, θ (star x) = star (θ x)) (hmul : ∀ x y, θ (x * y) = θ y * θ x)
  (hn : IsNormalMap fun x => (θ x : K →L[ℂ] K)) (hb : Function.Bijective θ)

/-- A representation after an antihomomorphism, into the opposite operators. -/
def oppositeRight : N'.toStarSubalgebra →⋆ₐ[ℂ] (S.space →L[ℂ] S.space)ᵐᵒᵖ where
  toFun x := MulOpposite.op (S.rep (θ x))
  map_one' := by rw [h1, map_one, MulOpposite.op_one]
  map_mul' x y := by rw [hmul, map_mul, MulOpposite.op_mul]
  map_zero' := by rw [map_zero, map_zero, MulOpposite.op_zero]
  map_add' x y := by rw [map_add, map_add, MulOpposite.op_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, h1, map_smul,
      map_one, MulOpposite.op_smul, MulOpposite.op_one]
  map_star' x := by rw [hstar, map_star, MulOpposite.op_star]

/-- The standard form of the opposite algebra: the same space, with left and right exchanged. -/
def opposite : StandardForm N' where
  space := S.space
  rep := (transposeHom S.J_J).comp (S.oppositeRight θ h1 hstar hmul)
  rep_injective x y h := by
    refine hb.1 (S.rep_injective ?_)
    have h' := congrArg (transpose S.J) h
    exact (transpose_transpose S.J_J _).symm.trans (h'.trans (transpose_transpose S.J_J _))
  rep_normal := IsNormalMap.transpose S.J_J (S.rep_normal.comp_map (φ := fun x => θ x) hn)
  mem_range_rep z hz := by
    obtain ⟨y, hy⟩ := (S.mem_commutant z).1 fun g hg => hz g <| by
      obtain ⟨x, rfl⟩ := hg
      rintro _ ⟨w, rfl⟩
      refine ContinuousLinearMap.ext fun v => ?_
      show transpose S.J (S.rep (θ w)) (S.rep x v) = S.rep x (transpose S.J (S.rep (θ w)) v)
      rw [S.transpose_rep, S.rep_right_comm]
    obtain ⟨x, rfl⟩ := hb.2 y
    exact ⟨x, (S.transpose_rep (θ x)).trans hy⟩
  J := S.J
  J_J := S.J_J
  cone := S.cone
  cone_eq := S.cone_eq
  right := S.oppositeRight θ h1 hstar hmul
  right_apply y ξ := by
    show S.rep (θ y) ξ = S.J (transpose S.J (S.rep (θ (star y))) (S.J ξ))
    rw [hstar, map_star, transpose_apply, star_star, S.J_J, S.J_J]
  right_normal := S.rep_normal.comp_map (φ := fun x => θ x) hn
  mem_commutant z := by
    refine ⟨fun hz => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := S.mem_range_rep z fun g hg => by
        obtain ⟨w, hw⟩ := (S.mem_commutant g).1 hg
        obtain ⟨x, rfl⟩ := hb.2 w
        exact hz g ⟨x, (S.transpose_rep (θ x)).trans hw⟩
      obtain ⟨x, rfl⟩ := hb.2 y
      exact ⟨x, hy⟩
    · rintro ⟨y, rfl⟩ _ ⟨w, rfl⟩
      refine ContinuousLinearMap.ext fun v => ?_
      show transpose S.J (S.rep (θ w)) (S.rep (θ y) v) =
        S.rep (θ y) (transpose S.J (S.rep (θ w)) v)
      rw [S.transpose_rep, S.rep_right_comm]
  right_of_mem_center c hc := by
    show S.rep (θ c) = transpose S.J (S.rep (θ c))
    rw [S.transpose_rep, S.right_of_mem_center]
    refine mem_commutant_iff.2 fun g hg => ?_
    obtain ⟨x, hx⟩ := hb.2 ⟨g, hg⟩
    have h : c * x = x * c := Subtype.ext (mem_commutant_iff.1 hc _ x.2).symm
    have h' := congrArg θ h
    rw [hmul, hmul, hx] at h'
    exact congrArg Subtype.val h'
  J_of_mem_cone := S.J_of_mem_cone
  mul_right_mem_cone a ξ hξ := by
    show transpose S.J (S.rep (θ a)) (S.rep (θ (star a)) ξ) ∈ S.cone
    have h := S.mul_right_mem_cone (θ (star a)) ξ hξ
    rwa [S.rep_right_comm, show star (θ (star a)) = θ a by rw [hstar, star_star],
      ← S.transpose_rep] at h

/-- The left action of the opposite standard form is the right action. -/
theorem opposite_rep (x : N'.toStarSubalgebra) :
    (S.opposite θ h1 hstar hmul hn hb).rep x = (S.right (θ x)).unop := S.transpose_rep (θ x)

/-- The right action of the opposite standard form is the left action. -/
theorem opposite_right (x : N'.toStarSubalgebra) :
    ((S.opposite θ h1 hstar hmul hn hb).right x).unop = S.rep (θ x) := rfl

end StandardForm

namespace RelativeTensorProduct

variable {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}
  (XY : RelativeTensorProduct S X Y)

/-- An operator on the first factor passes through `pairing`. -/
theorem comp_pairing_of_first (a : X.space →L[ℂ] X.space)
    (ha : ∀ y, a ∘L (X.right y).unop = (X.right y).unop ∘L a)
    (R : XY.toBimodule.space →L[ℂ] XY.toBimodule.space)
    (hR : ∀ (ξ ξ' : S.boundedVectors X) y, ξ'.1 = a ∘L ξ.1 → R (XY.tmul ξ y) = XY.tmul ξ' y)
    (B : S.space →L[ℂ] Y.space) (hB) : R ∘L XY.pairing B hB = XY.pairing B hB ∘L a := by
  refine ext_boundedRange (T := S) fun ξ v => ?_
  show R (XY.pairing B hB (ξ.1 v)) = XY.pairing B hB ((S.boundedVectorsComp a ha ξ).1 v)
  rw [pairing_apply, pairing_apply, hR ξ (S.boundedVectorsComp a ha ξ) (B v) rfl]

/-- An operator on the second factor acts on the operator of `pairing`. -/
theorem comp_pairing_of_second (b : Y.space →L[ℂ] Y.space)
    (R : XY.toBimodule.space →L[ℂ] XY.toBimodule.space)
    (hR : ∀ ξ y, R (XY.tmul ξ y) = XY.tmul ξ (b y))
    (B B' : S.space →L[ℂ] Y.space) (hB hB') (h : b ∘L B = B') :
    R ∘L XY.pairing B hB = XY.pairing B' hB' := by
  refine ext_boundedRange (T := S) fun ξ v => ?_
  rw [ContinuousLinearMap.comp_apply, pairing_apply, pairing_apply, hR, ← h]
  rfl

variable {S' : StandardForm N'} {Y' : Bimodule Q N'} {X' : Bimodule N' Q'}

/-- **Fusion over the opposite algebra is fusion in the opposite order**, on the same space. -/
theorem exists_opposite (R' : RelativeTensorProduct S' Y' X')
    (θ : N'.toStarSubalgebra → N.toStarSubalgebra) (hθ : Function.Surjective θ)
    (W : S'.space ≃ₗᵢ[ℂ] S.space)
    (hrep : ∀ y v, W (S'.rep y v) = (S.right (θ y)).unop (W v))
    (hright : ∀ y v, W ((S'.right y).unop v) = S.rep (θ y) (W v))
    (k : Y'.space ≃ₗᵢ[ℂ] Y.space)
    (hY : ∀ y v, k ((Y'.right y).unop v) = Y.left (θ y) (k v))
    (i : X'.space ≃ₗᵢ[ℂ] X.space)
    (hX : ∀ y v, i (X'.left y v) = (X.right (θ y)).unop (i v)) :
    ∃ e : R'.toBimodule.space ≃ₗᵢ[ℂ] XY.toBimodule.space,
      ∀ (η : S'.boundedVectors Y') (B : S.space →L[ℂ] Y.space) (hB),
        (∀ v, B (W v) = k (η.1 v)) → ∀ x, e (R'.tmul η x) = XY.pairing B hB (i x) := by
  have hex : ∀ η : S'.boundedVectors Y', ∃ B : S.space →L[ℂ] Y.space,
      (∀ n, B ∘L S.rep n = Y.left n ∘L B) ∧ ∀ v, B (W v) = k (η.1 v) := fun η => by
    refine ⟨k.toContinuousLinearEquiv.toContinuousLinearMap ∘SL η.1 ∘SL
      W.symm.toContinuousLinearEquiv.toContinuousLinearMap,
      fun n => ContinuousLinearMap.ext fun w => ?_, fun v => ?_⟩
    · obtain ⟨y, rfl⟩ := hθ n
      obtain ⟨v, rfl⟩ := W.surjective w
      show k (η.1 (W.symm (S.rep (θ y) (W v)))) = Y.left (θ y) (k (η.1 (W.symm (W v))))
      rw [← hright, W.symm_apply_apply, W.symm_apply_apply, ← hY]
      exact congrArg k (DFunLike.congr_fun (mem_boundedVectors.1 η.2 y) v)
    · show k (η.1 (W.symm (W v))) = _
      rw [W.symm_apply_apply]
  choose c hcl hc using hex
  have huniq : ∀ η B, (∀ v, B (W v) = k (η.1 v)) → B = c η := fun η B h =>
    ContinuousLinearMap.ext fun w => by
      obtain ⟨v, rfl⟩ := W.surjective w
      rw [h, hc]
  have hadd : ∀ a b, c (a + b) = c a + c b := fun a b => (huniq _ _ fun v => by
    show c a (W v) + c b (W v) = k (a.1 v + b.1 v)
    rw [hc, hc, map_add]).symm
  have hsmul : ∀ (z : ℂ) a, c (z • a) = z • c a := fun z a => (huniq _ _ fun v => by
    show z • c a (W v) = k (z • a.1 v)
    rw [hc, map_smul]).symm
  let f : S'.boundedVectors Y' →ₗ[ℂ] X'.space →ₗ[ℂ] XY.toBimodule.space :=
    LinearMap.mk₂ ℂ (fun η x => XY.pairing (c η) (hcl η) (i x))
      (fun a b x => DFunLike.congr_fun (show XY.pairing (c (a + b)) (hcl _) =
        XY.pairing (c a) (hcl a) + XY.pairing (c b) (hcl b) from
          ext_boundedRange (T := S) fun ξ v => by
            rw [add_apply, pairing_apply, pairing_apply, pairing_apply, hadd, add_apply,
              XY.tmul_add]) (i x))
      (fun z a x => DFunLike.congr_fun (show XY.pairing (c (z • a)) (hcl _) =
        z • XY.pairing (c a) (hcl a) from ext_boundedRange (T := S) fun ξ v => by
            rw [smul_apply, pairing_apply, pairing_apply, hsmul, smul_apply, XY.tmul_smul]) (i x))
      (fun a x y => by rw [map_add, map_add])
      (fun z a x => by rw [map_smul, map_smul])
  obtain ⟨Φ, hΦ⟩ := R'.exists_lift f fun η η' x x' => by
    show ⟪XY.pairing (c η) (hcl η) (i x), XY.pairing (c η') (hcl η') (i x')⟫_ℂ = _
    have hn : ContinuousLinearMap.adjoint (c η) ∘L c η' =
        (S.right (θ (innerN η η'))).unop := by
      refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun u => ?_
      obtain ⟨v, rfl⟩ := W.surjective w
      obtain ⟨u, rfl⟩ := W.surjective u
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hc, hc,
        k.inner_map_map, ← hrep, W.inner_map_map, inner_rep_innerN]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      XY.adjoint_pairing_comp _ _ _ _ hn, ← hX, i.inner_map_map]
  have hsurj : Function.Surjective Φ := surjective_of_dense_range Φ <| by
    have hc' : IsClosed ((LinearMap.range Φ.toLinearMap).topologicalClosure :
        Set XY.toBimodule.space) := Submodule.isClosed_topologicalClosure _
    refine dense_closure.1 (XY.dense_span.mono ?_)
    show (_ : Submodule ℂ XY.toBimodule.space) ≤
      (LinearMap.range Φ.toLinearMap).topologicalClosure
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨ξ, y⟩, rfl⟩
    have hle : (⊤ : Submodule ℂ Y'.space) ≤
        (LinearMap.range Φ.toLinearMap).topologicalClosure.comap
          (XY.creation ξ ∘L k.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap := by
      rw [← topologicalClosure_boundedRange_eq_top S' Y']
      refine Submodule.topologicalClosure_minimal _ ?_ (hc'.preimage
        (XY.creation ξ ∘L k.toContinuousLinearEquiv.toContinuousLinearMap).continuous)
      refine Submodule.span_le.2 ?_
      rintro _ ⟨η, v, rfl⟩
      refine Submodule.le_topologicalClosure _ ⟨R'.tmul η (i.symm (ξ.1 (W v))), ?_⟩
      show Φ _ = XY.tmul ξ (k (η.1 v))
      rw [hΦ]
      show XY.pairing (c η) (hcl η) (i (i.symm (ξ.1 (W v)))) = _
      rw [i.apply_symm_apply, pairing_apply, hc]
    have h : XY.tmul ξ (k (k.symm y)) ∈ (LinearMap.range Φ.toLinearMap).topologicalClosure :=
      hle (Submodule.mem_top (x := k.symm y))
    rwa [k.apply_symm_apply] at h
  refine ⟨LinearIsometryEquiv.ofSurjective Φ hsurj, fun η B hB h x => ?_⟩
  obtain rfl := huniq η B h
  exact hΦ η x

end RelativeTensorProduct

end VonNeumannAlgebra
