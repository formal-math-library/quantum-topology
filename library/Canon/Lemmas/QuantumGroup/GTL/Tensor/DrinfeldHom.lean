/-
The Drinfeld tensor product of two commuting representations of a Yangian.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.DrinfeldAssoc
import Canon.Lemmas.QuantumGroup.GTL.Tensor.DrinfeldSerre

/-!
# The Drinfeld tensor product of representations

`QuantumGroup.GTL.tensorHom` is Drinfeld's deformed tensor product of two representations of the
Yangian with commuting images in one finite-dimensional algebra, the first one moved by a generic
parameter `s`.
-/

noncomputable section

open Polynomial Finset

namespace QuantumGroup.GTL

variable {I : Type*} {C : CartanDatum I} {ħ : ℂ} {R : Type*} [Ring R] [Algebra ℂ R]

/-- Representations with the same currents are equal. -/
theorem algHom_ext_seq {φ ψ : Yangian C ħ →ₐ[ℂ] R} (hxi : xiSeq φ = xiSeq ψ)
    (hx : xSeq φ = xSeq ψ) : φ = ψ := by
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun g => ?_))
  cases g with
  | x ε i r => exact congrFun (congrFun (congrFun hx ε) i) r
  | xi i r => exact congrFun (congrFun hxi i) r

/-- A pole bound may be enlarged. -/
theorem IsPoleBound.mono {ρ : Yangian C ħ →ₐ[ℂ] R} {P P' : I → Finset ℂ} {K K' : ℕ}
    (h : IsPoleBound ρ P K) (hP : ∀ i, P i ⊆ P' i) (hK : K ≤ K') : IsPoleBound ρ P' K' :=
  fun ε i => (h ε i).mono (hP i) hK

/-- The poles in `P`, moved by `s`, avoid those in `Q`. -/
def IsGenericShift (P Q : I → Finset ℂ) (s : ℂ) : Prop :=
  ∀ i j, ∀ p ∈ P i, p + s ∉ Q j

/-- Generic shifts separate the poles. -/
theorem IsGenericShift.disjoint {P Q : I → Finset ℂ} {s : ℂ} (h : IsGenericShift P Q s)
    (i j : I) : Disjoint ((P i).image (· + s)) (Q j) :=
  disjoint_left.2 fun x hx => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    exact h i j p hp

/-- The poles of a tensor product of the first two factors avoid those of a third. -/
theorem IsGenericShift.union_left {P Q S : I → Finset ℂ} {s t : ℂ}
    (hPS : IsGenericShift P S (s + t)) (hQS : IsGenericShift Q S t) :
    IsGenericShift (fun i => (P i).image (· + s) ∪ Q i) S t := fun i j x hx => by
  rcases mem_union.1 hx with h | h
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
    simpa [add_assoc] using hPS i j p hp
  · exact hQS i j x h

/-- The poles of the first factor avoid those of a tensor product of the other two. -/
theorem IsGenericShift.union_right {P Q S : I → Finset ℂ} {s t : ℂ}
    (hPQ : IsGenericShift P Q s) (hPS : IsGenericShift P S (s + t)) :
    IsGenericShift P (fun i => (Q i).image (· + t) ∪ S i) (s + t) := fun i j p hp hx => by
  rcases mem_union.1 hx with h | h
  · obtain ⟨q, hq, hqe⟩ := mem_image.1 h
    rw [← add_assoc] at hqe
    exact hPQ i j p hp (add_right_cancel hqe ▸ hq)
  · exact hPS i j p hp h

variable {ρ₁ ρ₂ ρ₃ : Yangian C ħ →ₐ[ℂ] R} {P Q S : I → Finset ℂ} {K : ℕ} {s : ℂ}

/-- A map of algebras keeps commuting representations commuting. -/
theorem commute_comp {B : Type*} [Ring B] [Algebra ℂ B] (φ : R →ₐ[ℂ] B)
    (hcomm : ∀ y z, Commute (ρ₁ y) (ρ₂ z)) (y z : Yangian C ħ) :
    Commute (φ.comp ρ₁ y) (φ.comp ρ₂ z) :=
  (hcomm y z).map φ

/-- The shifted currents of the first representation commute with those of the second. -/
theorem isCommutingData_shiftedSeq (hcomm : ∀ y z, Commute (ρ₁ y) (ρ₂ z)) (s : ℂ) :
    IsCommutingData (fun i => shiftedSeq (xiSeq ρ₁ i) s)
      (fun ε i => shiftedSeq (xSeq ρ₁ ε i) s) (xiSeq ρ₂) (xSeq ρ₂) := by
  have h : ∀ (c : ℕ → R) (w : R), (∀ r, Commute (c r) w) → ∀ r, Commute (shiftedSeq c s r) w :=
    fun c w h r => (commute_evalSeq_right (fun r => (h r).symm) _).symm
  exact ⟨fun i j r t => h _ _ (fun r => hcomm _ _) r, fun ε i j r t => h _ _ (fun r => hcomm _ _) r,
    fun ε i j r t => h _ _ (fun r => hcomm _ _) r,
    fun ε η i j r t => h _ _ (fun r => hcomm _ _) r⟩

variable (ρ₁ ρ₂) in
/-- The currents `x^±_{i,r}` of the tensor product. -/
def tensorXSeq (P Q : I → Finset ℂ) (K : ℕ) (s : ℂ) : Bool → I → ℕ → R :=
  tensorX ħ (fun i => shiftedSeq (xiSeq ρ₁ i) s) (fun ε i => shiftedSeq (xSeq ρ₁ ε i) s)
    (xiSeq ρ₂) (xSeq ρ₂) (fun i => (P i).image (· + s)) Q K

/-- **The Drinfeld tensor product exists.** -/
theorem exists_tensorHom [FiniteDimensional ℂ R] (hħ : ħ ≠ 0) (h₁ : IsPoleBound ρ₁ P K)
    (h₂ : IsPoleBound ρ₂ Q K) (hcomm : ∀ y z, Commute (ρ₁ y) (ρ₂ z))
    (hs : IsGenericShift P Q s) :
    ∃ Δ : Yangian C ħ →ₐ[ℂ] R,
      xiSeq Δ = (fun i => tensorXi ħ (shiftedSeq (xiSeq ρ₁ i) s) (xiSeq ρ₂ i)) ∧
      xSeq Δ = tensorXSeq ρ₁ ρ₂ P Q K s :=
  (isCurrentData_tensor ((isCurrentData_hom ρ₁).shiftedSeq s) (isCurrentData_hom ρ₂)
    (isCommutingData_shiftedSeq hcomm s) (fun ε i => (h₁ ε i).shiftedSeq s) h₂ hs.disjoint
    hħ).exists_hom_of_finiteDimensional hħ

section TensorHom

variable [FiniteDimensional ℂ R] (hħ : ħ ≠ 0) (h₁ : IsPoleBound ρ₁ P K)
  (h₂ : IsPoleBound ρ₂ Q K) (hcomm : ∀ y z, Commute (ρ₁ y) (ρ₂ z)) (hs : IsGenericShift P Q s)

/-- The Drinfeld tensor product of two commuting representations, the first moved by `s`. -/
def tensorHom : Yangian C ħ →ₐ[ℂ] R :=
  (exists_tensorHom hħ h₁ h₂ hcomm hs).choose

/-- The Cartan currents of the tensor product. -/
theorem tensorHom_xi :
    xiSeq (tensorHom hħ h₁ h₂ hcomm hs) =
      fun i => tensorXi ħ (shiftedSeq (xiSeq ρ₁ i) s) (xiSeq ρ₂ i) :=
  (exists_tensorHom hħ h₁ h₂ hcomm hs).choose_spec.1

/-- The other currents of the tensor product. -/
theorem tensorHom_x : xSeq (tensorHom hħ h₁ h₂ hcomm hs) = tensorXSeq ρ₁ ρ₂ P Q K s :=
  (exists_tensorHom hħ h₁ h₂ hcomm hs).choose_spec.2

/-- The values of `x^+_i` in the tensor product. -/
theorem evalSeq_tensorHom_x_true (i : I) (f : ℂ[X]) :
    evalSeq (xSeq (tensorHom hħ h₁ h₂ hcomm hs) true i) f =
      evalSeq (xSeq ρ₁ true i) (f.comp (X + Polynomial.C s)) +
        ∑ q ∈ Q i, ∑ l ∈ range K, xiJet ħ (xiSeq ρ₁ i) (P i) K (q - s) l *
          evalSeq (xSeq ρ₂ true i) (f * interp (Q i) K q l) := by
  rw [tensorHom_x, tensorXSeq, evalSeq_tensorX_true, LinearMap.add_apply, evalSeq_shiftedSeq,
    dressed_apply]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun q hq => sum_congr rfl fun l _ => ?_)
  have hu : q - s ∉ P i := fun h => hs i i _ h (by rwa [sub_add_cancel])
  rw [← xiJet_shiftedSeq (h₁.xiSeq_adapted i) s hu, sub_add_cancel]

/-- The values of `x^-_i` in the tensor product. -/
theorem evalSeq_tensorHom_x_false (i : I) (f : ℂ[X]) :
    evalSeq (xSeq (tensorHom hħ h₁ h₂ hcomm hs) false i) f =
      evalSeq (xSeq ρ₂ false i) f +
        ∑ p ∈ P i, ∑ l ∈ range K, xiJet ħ (xiSeq ρ₂ i) (Q i) K (p + s) l *
          evalSeq (xSeq ρ₁ false i) (f.comp (X + Polynomial.C s) * interp (P i) K p l) := by
  rw [tensorHom_x, tensorXSeq, evalSeq_tensorX_false, LinearMap.add_apply, dressed_apply,
    sum_image fun x _ y _ h => add_right_cancel h]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun p hp => sum_congr rfl fun l _ =>
    congrArg₂ (· * ·) rfl ?_)
  rw [evalSeq_shiftedSeq, mul_comp, ← evalSeq_mulRight, ← evalSeq_mulRight _ _ (interp (P i) K p l)]
  refine ((h₁ false i).mulRight _).evalSeq_congr fun r hr n hn => ?_
  rw [← taylor_apply, taylor_taylor, taylor_interp hr hn,
    taylor_interp (P := (P i).image (· + s)) (mem_image_of_mem (· + s) hr) hn]
  simp

/-- The poles of the tensor product. -/
theorem isPoleBound_tensorHom :
    IsPoleBound (tensorHom hħ h₁ h₂ hcomm hs) (fun i => (P i).image (· + s) ∪ Q i) K :=
  fun ε i => by
    rw [tensorHom_x]
    exact isAdapted_tensorX (fun ε i => (h₁ ε i).shiftedSeq s) h₂ ε i

/-- The tensor product does not depend on the bounds of the poles. -/
theorem tensorHom_congr_poles {P' Q' : I → Finset ℂ} {K' : ℕ} (h₁' : IsPoleBound ρ₁ P' K')
    (h₂' : IsPoleBound ρ₂ Q' K') (hs' : IsGenericShift P' Q' s) :
    tensorHom hħ h₁ h₂ hcomm hs = tensorHom hħ h₁' h₂' hcomm hs' := by
  refine algHom_ext_seq (funext fun i => by rw [tensorHom_xi, tensorHom_xi]) ?_
  rw [tensorHom_x, tensorHom_x]
  exact tensorX_congr_poles (fun i => (h₁.xiSeq_adapted i).shiftedSeq s) h₂.xiSeq_adapted
    (fun ε i => (h₁ ε i).shiftedSeq s) h₂ (fun i => hs.disjoint i i)
    (fun i => (h₁'.xiSeq_adapted i).shiftedSeq s) h₂'.xiSeq_adapted
    (fun ε i => (h₁' ε i).shiftedSeq s) h₂' fun i => hs'.disjoint i i

/-- A map of algebras commutes with the tensor product. -/
theorem tensorHom_natural {B : Type*} [Ring B] [Algebra ℂ B] [FiniteDimensional ℂ B]
    (φ : R →ₐ[ℂ] B) :
    φ.comp (tensorHom hħ h₁ h₂ hcomm hs) =
      tensorHom hħ (h₁.comp φ) (h₂.comp φ) (commute_comp φ hcomm) hs := by
  have hξ : ∀ (ρ : Yangian C ħ →ₐ[ℂ] R) i, xiSeq (φ.comp ρ) i = fun r => φ (xiSeq ρ i r) :=
    fun _ _ => rfl
  have hx : ∀ (ρ : Yangian C ħ →ₐ[ℂ] R) ε i, xSeq (φ.comp ρ) ε i = fun r => φ (xSeq ρ ε i r) :=
    fun _ _ _ => rfl
  refine algHom_ext_seq (funext fun i => funext fun r => ?_)
    (funext fun ε => funext fun i => funext fun r => ?_)
  · simp only [hξ, tensorHom_xi, map_tensorXi, map_shiftedSeq]
  · rw [hx, tensorHom_x, tensorHom_x, tensorXSeq, tensorXSeq]
    simp only [map_tensorX, map_shiftedSeq, hξ, hx]
    rfl

/-- A subalgebra containing the images of both representations contains that of the product. -/
theorem tensorHom_mem (T : Subalgebra ℂ R) (hT₁ : ∀ y, ρ₁ y ∈ T) (hT₂ : ∀ y, ρ₂ y ∈ T)
    (a : Yangian C ħ) : tensorHom hħ h₁ h₂ hcomm hs a ∈ T := by
  have key := tensorHom_natural (ρ₁ := ρ₁.codRestrict T hT₁) (ρ₂ := ρ₂.codRestrict T hT₂) hħ
    (fun ε i h => Subtype.ext ((map_evalSeq T.val.toLinearMap _ _).trans (h₁ ε i h)))
    (fun ε i h => Subtype.ext ((map_evalSeq T.val.toLinearMap _ _).trans (h₂ ε i h)))
    (fun y z => Subtype.ext (hcomm y z).eq) hs T.val
  exact (DFunLike.congr_fun key a).symm ▸ SetLike.coe_mem _

/-- What commutes with both representations commutes with their tensor product. -/
theorem commute_tensorHom {w : R} (hw₁ : ∀ y, Commute w (ρ₁ y)) (hw₂ : ∀ y, Commute w (ρ₂ y))
    (a : Yangian C ħ) : Commute w (tensorHom hħ h₁ h₂ hcomm hs a) :=
  Subalgebra.mem_centralizer_iff ℂ |>.1
    (tensorHom_mem hħ h₁ h₂ hcomm hs (Subalgebra.centralizer ℂ {w})
      (fun y => Subalgebra.mem_centralizer_iff ℂ |>.2 fun _ hg => hg ▸ (hw₁ y).eq)
      (fun y => Subalgebra.mem_centralizer_iff ℂ |>.2 fun _ hg => hg ▸ (hw₂ y).eq) a) w rfl

omit [FiniteDimensional ℂ R] in
/-- The rational function `ξ_i(u)` is its zeroth Taylor coefficient. -/
theorem xiVal_eq_xiJet (ρ : Yangian C ħ →ₐ[ℂ] R) (i : I) (u : ℂ) :
    xiVal ρ P K i u = xiJet ħ (xiSeq ρ i) (P i) K u 0 := by
  rw [xiVal, xiJet, dPoly, pow_zero, one_smul, zero_add, pow_one, evalSeq_resolvent, if_pos rfl]
  rfl

/-- **The series `ξ_i(u)` are group-like.** -/
theorem xiVal_tensorHom (i : I) {u : ℂ} (hu₁ : u - s ∉ P i) (hu₂ : u ∉ Q i) :
    xiVal (tensorHom hħ h₁ h₂ hcomm hs) (fun i => (P i).image (· + s) ∪ Q i) K i u =
      xiVal ρ₁ P K i (u - s) * xiVal ρ₂ Q K i u := by
  have hu : u ∉ (P i).image (· + s) ∪ Q i := by
    simp only [mem_union, mem_image, not_or, not_exists, not_and]
    exact ⟨fun p hp h => hu₁ (by rwa [← h, add_sub_cancel_right]), hu₂⟩
  rw [xiVal_eq_xiJet, xiVal_eq_xiJet, xiVal_eq_xiJet, tensorHom_xi,
    xiJet_tensorXi ((h₁.xiSeq_adapted i).shiftedSeq s) (h₂.xiSeq_adapted i) (hs.disjoint i i) hu,
    ← xiJet_shiftedSeq (h₁.xiSeq_adapted i) s hu₁]
  simp

end TensorHom

/-- **The tensor product is associative.** -/
theorem tensorHom_assoc [FiniteDimensional ℂ R] (hħ : ħ ≠ 0) {s₁ s₂ : ℂ}
    (h₁ : IsPoleBound ρ₁ P K) (h₂ : IsPoleBound ρ₂ Q K) (h₃ : IsPoleBound ρ₃ S K)
    (h₁₂ : ∀ y z, Commute (ρ₁ y) (ρ₂ z)) (h₂₃ : ∀ y z, Commute (ρ₂ y) (ρ₃ z))
    (h₁₃ : ∀ y z, Commute (ρ₁ y) (ρ₃ z)) (hPQ : IsGenericShift P Q s₁)
    (hQS : IsGenericShift Q S s₂) (hPS : IsGenericShift P S (s₁ + s₂)) :
    tensorHom hħ (isPoleBound_tensorHom hħ h₁ h₂ h₁₂ hPQ) h₃
        (fun y z => (commute_tensorHom hħ h₁ h₂ h₁₂ hPQ (fun x => (h₁₃ x z).symm)
          (fun x => (h₂₃ x z).symm) y).symm) (hPS.union_left hQS) =
      tensorHom hħ h₁ (isPoleBound_tensorHom hħ h₂ h₃ h₂₃ hQS)
        (fun y z => commute_tensorHom hħ h₂ h₃ h₂₃ hQS (fun x => h₁₂ y x) (fun x => h₁₃ y x) z)
        (hPQ.union_right hPS) := by
  have hd : ∀ i, Disjoint ((P i).image (· + s₁)) (Q i) := fun i => hPQ.disjoint i i
  have hd' : ∀ i, Disjoint ((P i).image (· + (s₁ + s₂))) ((Q i).image (· + s₂)) := fun i => by
    have h := (disjoint_image fun x y : ℂ => add_right_cancel (b := s₂)).2 (hd i)
    simpa only [image_image, Function.comp_def, add_assoc] using h
  have hc : ∀ i r t, Commute (shiftedSeq (xiSeq ρ₁ i) s₁ r) (xiSeq ρ₂ i t) :=
    fun i r t => (isCommutingData_shiftedSeq h₁₂ s₁).xi_xi i i r t
  have hxi : ∀ i, shiftedSeq (tensorXi ħ (shiftedSeq (xiSeq ρ₁ i) s₁) (xiSeq ρ₂ i)) s₂ =
      tensorXi ħ (shiftedSeq (xiSeq ρ₁ i) (s₁ + s₂)) (shiftedSeq (xiSeq ρ₂ i) s₂) := fun i => by
    rw [shiftedSeq_tensorXi ((h₁.xiSeq_adapted i).shiftedSeq s₁) (h₂.xiSeq_adapted i) (hd i)
      (hc i), shiftedSeq_shiftedSeq]
  refine algHom_ext_seq (funext fun i => ?_) ?_
  · simp only [tensorHom_xi, hxi, tensorXi_assoc hħ]
  · rw [tensorHom_x, tensorHom_x, tensorXSeq, tensorXSeq]
    simp only [tensorHom_xi, tensorHom_x, tensorXSeq, hxi]
    simp only [shiftedSeq_tensorX (fun i => (h₁.xiSeq_adapted i).shiftedSeq s₁) h₂.xiSeq_adapted
        (fun ε i => (h₁ ε i).shiftedSeq s₁) h₂ hd, shiftedSeq_shiftedSeq, image_union,
      image_image, Function.comp_def, add_assoc]
    exact tensorX_assoc (fun i => (h₁.xiSeq_adapted i).shiftedSeq _)
      (fun i => (h₂.xiSeq_adapted i).shiftedSeq _) h₃.xiSeq_adapted
      (fun ε i => (h₁ ε i).shiftedSeq _) (fun ε i => (h₂ ε i).shiftedSeq _) h₃ hd'
      (fun i => hPS.disjoint i i) (fun i => hQS.disjoint i i)
      (fun i => (isCommutingData_shiftedSeq h₂₃ s₂).xi_xi i i)

end QuantumGroup.GTL

end
