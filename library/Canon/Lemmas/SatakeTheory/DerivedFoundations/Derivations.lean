import Canon.DerivedGeometry.DG.KoszulSign
import Canon.Lemmas.DerivedGeometry.DGHom.AtiyahDerivation

/-!
# The universal property of the differentials of a dg algebra

For a commutative dg algebra `R` and a dg module `M` the graded maps of modules from the
differentials of `R` to `M` are the graded derivations from `R` to `M`, in every degree; those that
commute with the differentials correspond to each other.

## Main definitions and results

* `SatakeTheory.DerivedFoundations.gradedDerivations M n`: the derivations of degree `n`.
* `SatakeTheory.DerivedFoundations.bijective_compUniversalDerivation`: **the universal property**.
* `SatakeTheory.DerivedFoundations.mem_homCycles_iff`: the maps that commute with the differentials.

## See more

* J.-L. Loday, B. Vallette, *Algebraic operads*, 12.3.
-/

universe u v

open CategoryTheory DirectSum CommDGAlgCat DerivedGeometry DerivedGeometry.DG DerivedGeometry.Twist
  DerivedGeometry.DGModule

noncomputable section

namespace SatakeTheory.DerivedFoundations

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} (M : DGModule R.obj) (n : ℤ)

/-- The *graded derivations of degree `n`* from a commutative dg algebra to a dg module: additive
maps that raise degrees by `n`, vanish on the scalars and satisfy the Leibniz rule, with the Koszul
signs. -/
def gradedDerivations : AddSubgroup (R.obj.carrier →+ M.carrier) where
  carrier := {δ | (∀ {m : ℤ} {a : R.obj.carrier}, a ∈ R.obj.deg m → δ a ∈ M.deg (m + n)) ∧
    (∀ c : k, δ (algebraMap k R.obj.carrier c) = 0) ∧
    ∀ {m : ℤ} {a : R.obj.carrier}, a ∈ R.obj.deg m → ∀ b,
      δ (a * b) = twistPow R.obj (m + n) b • δ a + ((n * m).negOnePow : ℤ) • (a • δ b)}
  zero_mem' := ⟨fun _ ↦ zero_mem _, fun _ ↦ rfl, fun _ _ ↦ by simp⟩
  add_mem' {f g} hf hg := ⟨fun h ↦ add_mem (hf.1 h) (hg.1 h), fun c ↦ by
    simp [hf.2.1, hg.2.1], fun h b ↦ by
      simp only [AddMonoidHom.add_apply, hf.2.2 h, hg.2.2 h, smul_add]
      abel⟩
  neg_mem' {f} hf := ⟨fun h ↦ neg_mem (hf.1 h), fun c ↦ by simp [hf.2.1], fun h b ↦ by
    simp only [AddMonoidHom.neg_apply, hf.2.2 h, smul_neg]
    abel⟩

variable {M n}

/-- A map of degree `n` is linear up to the sign operator. -/
theorem map_smul_twistPow {N : DGModule R.obj} {f : N.carrier →+ M.carrier}
    (hf : f ∈ gradedHom N M n) (a : R.obj.carrier) (x : N.carrier) :
    f (a • x) = twistPow R.obj n a • f x := by
  induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => simp
  | add a b ha hb => simp only [add_smul, map_add, ha, hb]
  | @homogeneous e a => rw [hf.2 a.2, twistPow_apply n a.2, smul_assoc]

/-- The universal derivation followed by a map of degree `n` is a derivation of degree `n`. -/
theorem comp_universalDerivation_mem {f : (differentials R).carrier →+ M.carrier}
    (hf : f ∈ gradedHom (differentials R) M n) :
    f.comp (universalDerivation R) ∈ gradedDerivations M n := by
  refine ⟨fun h ↦ hf.1 (universalDerivation_mem h), fun c ↦ ?_, fun {m a} ha b ↦ ?_⟩
  · have h : universalDerivation R (algebraMap k R.obj.carrier c) = 0 := Subtype.ext (by
      rw [universalDerivation_val, AlgHom.commutes, AlgHom.commutes, sub_self]
      rfl)
    rw [AddMonoidHom.comp_apply, h, map_zero]
  · rw [AddMonoidHom.comp_apply, universalDerivation_mul ha, map_add, map_smul_twistPow hf,
      twistPow_twistPow, add_comm n m, hf.2 ha]
    rfl

/-- The graded maps out of the differentials give derivations. -/
def compUniversalDerivation : gradedHom (differentials R) M n →+ gradedDerivations M n :=
  AddMonoidHom.mk' (fun f ↦ ⟨f.1.comp (universalDerivation R), comp_universalDerivation_mem f.2⟩)
    fun _ _ ↦ rfl

/-- The sign operator is linear over the scalars. -/
theorem twistPow_smul (c : k) (a : R.obj.carrier) :
    twistPow R.obj n (c • a) = algebraMap k R.obj.carrier c * twistPow R.obj n a := by
  rw [Algebra.smul_def, twistPow_mul, twistPow_apply n (SetLike.algebraMap_mem_graded _ c)]
  simp

variable {δ : R.obj.carrier →+ M.carrier} (hδ : δ ∈ gradedDerivations M n)

include hδ

/-- A derivation is linear over the scalars. -/
theorem derivation_smul (c : k) (a : R.obj.carrier) :
    δ (c • a) = algebraMap k R.obj.carrier c • δ a := by
  rw [Algebra.smul_def, hδ.2.2 (SetLike.algebraMap_mem_graded _ c), hδ.2.1]
  simp

/-- A derivation kills the unit. -/
theorem derivation_one : δ 1 = 0 := by
  simpa using hδ.2.1 1

/-- The map `a ⊗ b ↦ ± a • δ b`. -/
def tensorExtension : TensorCarrier R R →+ M.carrier :=
  (TensorProduct.liftAddHom (AddMonoidHom.mk' (fun a ↦
      (AddMonoidHom.mk' (fun b ↦ twistPow R.obj n a • δ b) fun b c ↦ by rw [map_add, smul_add]))
      fun a b ↦ AddMonoidHom.ext fun c ↦ by
        change twistPow R.obj n (a + b) • δ c = _ + _
        rw [map_add, add_smul]
        rfl) fun c a b ↦ by
    change twistPow R.obj n (c • a) • δ b = twistPow R.obj n a • δ (c • b)
    rw [twistPow_smul, derivation_smul hδ, smul_smul, Algebra.commutes]).comp
      (GradedTensorProduct.of k R.obj.deg R.obj.deg).symm.toLinearMap.toAddMonoidHom

/-- The value on a pure tensor. -/
theorem tensorExtension_tm (a b : R.obj.carrier) :
    tensorExtension hδ (tm a b) = twistPow R.obj n a • δ b :=
  rfl

/-- The extension is linear over the scalars. -/
theorem tensorExtension_smul (c : k) (x : TensorCarrier R R) :
    tensorExtension hδ (c • x) = algebraMap k R.obj.carrier c • tensorExtension hδ x := by
  induction x using tensor_induction with
  | h0 => simp
  | hadd x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | h i j a b _ _ =>
    rw [← smul_tm, tensorExtension_tm, tensorExtension_tm, twistPow_smul, smul_smul]

/-- The extension to the tensor product is a derivation over the multiplication. -/
theorem tensorExtension_mul {m : ℤ} {x : TensorCarrier R R} (hx : x ∈ tensorDeg R R m)
    (y : TensorCarrier R R) :
    tensorExtension hδ (x * y) =
      twistPow R.obj n (multiplicationAlgHom R x) • tensorExtension hδ y +
        twistPow R.obj (m + n) (multiplicationAlgHom R y) • tensorExtension hδ x := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x z _ _ hx hz =>
    rw [add_mul, map_add, hx, hz, map_add, map_add, map_add, add_smul, smul_add]
    abel
  | smul c x _ hx =>
    rw [smul_mul_left, tensorExtension_smul, hx, smul_add, smul_smul, smul_smul, map_smul,
      twistPow_smul, tensorExtension_smul, smul_smul,
      Algebra.commutes c (twistPow R.obj (m + n) (multiplicationAlgHom R y))]
  | mem x hx =>
    obtain ⟨i, j, a, b, rfl, ha, hb, rfl⟩ := hx
    induction y using tensor_induction with
    | h0 => simp
    | hadd y z hy hz =>
      rw [mul_add, map_add, hy, hz, map_add, map_add, map_add, add_smul, smul_add]
      abel
    | h p q c e hc he =>
      have h₂ : (2 : ZMod 2) = 0 := rfl
      have hce : c * e * a = (((p + q) * i).negOnePow : ℤ) • (a * c * e) :=
        (R.property (SetLike.mul_mem_graded hc he) ha).trans (by rw [mul_assoc])
      have hcb : a * c * b = ((p * j).negOnePow : ℤ) • (a * b * c) := by
        rw [mul_assoc, R.property hc hb, mul_smul_comm, mul_assoc]
      rw [tm_mul _ _ hb hc, map_zsmul, tensorExtension_tm, hδ.2.2 hb,
        twistPow_apply n (SetLike.mul_mem_graded ha hc), twistPow_apply _ he, tensorExtension_tm,
        tensorExtension_tm, multiplicationAlgHom_tm, multiplicationAlgHom_tm,
        twistPow_apply n (SetLike.mul_mem_graded ha hb), twistPow_apply n hc,
        twistPow_apply _ (SetLike.mul_mem_graded hc he), twistPow_apply n ha]
      simp only [smul_add, smul_assoc, smul_comm (M := R.obj.carrier) (N := ℤ),
        Koszul.sign_smul_smul]
      simp only [smul_smul (α := M.carrier) (M := R.obj.carrier)]
      rw [hce, hcb, add_comm, smul_assoc, smul_assoc, Koszul.sign_smul_smul, Koszul.sign_smul_smul]
      refine congrArg₂ (· + ·) (congrArg (· • _) (Koszul.sign_congr ?_))
        (congrArg (· • _) (Koszul.sign_congr ?_))
      · push_cast
        linear_combination (j * p : ZMod 2) * h₂
      · push_cast
        linear_combination (-(i * (p + q)) : ZMod 2) * h₂

/-- The extension kills the square of the kernel of the multiplication. -/
theorem tensorExtension_eq_zero {z : (tensor R R).obj.carrier} (hz : z ∈ diagonalSquare R) :
    tensorExtension hδ z = 0 := by
  classical
  rw [mem_diagonalSquare] at hz
  induction hz using AddSubgroup.closure_induction with
  | zero => exact map_zero _
  | add x y _ _ hx hy => exact (map_add _ _ _).trans (by rw [hx, hy, add_zero])
  | neg x _ hx => exact (map_neg _ _).trans (by rw [hx, neg_zero])
  | mem z hz =>
    obtain ⟨x, y, hx, hy, rfl⟩ := hz
    rw [← DirectSum.sum_support_decompose (tensor R R).obj.deg x, Finset.sum_mul]
    refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun i _ ↦ ?_)
    have hi : multiplicationAlgHom R (decompose (tensor R R).obj.deg x i : (tensor R R).obj.carrier)
        = 0 := (multiplication_component R x i).trans (by rw [hx, decompose_zero]; rfl)
    refine (tensorExtension_mul hδ (decompose (tensor R R).obj.deg x i).2 y).trans ?_
    rw [hi, show multiplicationAlgHom R y = 0 from hy]
    simp

/-- The extension to the first neighbourhood of the diagonal. -/
def neighbourhoodExtension : (firstNeighbourhood R).obj.carrier →+ M.carrier :=
  AddMonoidHom.mk' (fun q ↦ Quotient.liftOn' q (tensorExtension hδ) fun x y h ↦
    sub_eq_zero.1 ((map_sub _ x y).symm.trans
      (tensorExtension_eq_zero hδ ((TwoSidedIdeal.rel_iff _ _ _).1 h)))) fun p q ↦ by
    obtain ⟨x, rfl⟩ := DGQuotient.mk_surjective p
    obtain ⟨y, rfl⟩ := DGQuotient.mk_surjective q
    exact map_add (tensorExtension hδ) x y

/-- The extension raises degrees by `n`. -/
theorem tensorExtension_mem {m : ℤ} {x : TensorCarrier R R} (hx : x ∈ tensorDeg R R m) :
    tensorExtension hδ x ∈ M.deg (m + n) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [tensorExtension_smul]
    simpa using M.smul_mem (SetLike.algebraMap_mem_graded R.obj.deg c) hx
  | mem x hx =>
    obtain ⟨i, j, a, b, rfl, ha, hb, rfl⟩ := hx
    rw [tensorExtension_tm, add_assoc]
    exact M.smul_mem (twistPow_mem n ha) (hδ.1 hb)

/-- Every derivation factors through the universal one. -/
theorem exists_comp_universalDerivation :
    ∃ f ∈ gradedHom (differentials R) M n, f.comp (universalDerivation R) = δ := by
  have h₁ := derivation_one hδ
  refine ⟨(neighbourhoodExtension hδ).comp (kernelIncl (augmentationCycle R)).1,
    ⟨fun {m w} hw ↦ ?_, fun {e r} hr w ↦ ?_⟩, AddMonoidHom.ext fun a ↦ ?_⟩
  · obtain ⟨x, hx, hxw⟩ := (show w.1 ∈ (firstNeighbourhood R).obj.deg m from hw)
    refine (congrArg (· ∈ M.deg (m + n)) (congrArg (neighbourhoodExtension hδ) hxw)).mp ?_
    exact tensorExtension_mem hδ hx
  · obtain ⟨x, hx⟩ := DGQuotient.mk_surjective (I := diagonalSquare R) w.1
    have hr' : tm (A := R) (B := R) r 1 ∈ tensorDeg R R (e + 0) :=
      tm_mem hr (SetLike.one_mem_graded _)
    have h := tensorExtension_mul hδ hr' x
    rw [tensorExtension_tm, h₁, smul_zero, smul_zero, add_zero, multiplicationAlgHom_tm, mul_one,
      twistPow_apply n hr, smul_assoc] at h
    have hw : neighbourhoodExtension hδ w.1 = tensorExtension hδ x :=
      (congrArg (neighbourhoodExtension hδ) hx).symm
    refine Eq.trans ?_ (h.trans (by rw [← hw]; rfl))
    exact congrArg (neighbourhoodExtension hδ)
      ((congrArg ((zeroSection R).hom.toAlgHom r * ·) hx.symm).trans
        (map_mul (DGQuotient.mk (tensor R R).obj (diagonalSquare R)) (tm r 1) x).symm)
  · change tensorExtension hδ (tm 1 a - tm a 1) = δ a
    rw [map_sub, tensorExtension_tm, tensorExtension_tm, h₁, smul_zero, sub_zero,
      twistPow_apply n (SetLike.one_mem_graded _)]
    simp

omit hδ

/-- The class of a pure tensor in the first neighbourhood of the diagonal. -/
theorem toNeighbourhood_tm (a b : R.obj.carrier) :
    (toNeighbourhood R).hom.toAlgHom (tm a b) =
      (zeroSection R).hom.toAlgHom a * (derivationSection R).hom.toAlgHom b := by
  have one : (1 : R.obj.carrier) ∈ R.obj.deg 0 := SetLike.one_mem_graded _
  refine (congrArg (toNeighbourhood R).hom.toAlgHom ?_).trans
    (map_mul (toNeighbourhood R).hom.toAlgHom (tm a 1) (tm 1 b))
  exact ((tm_mul a b one one).trans (by simp)).symm

/-- The differentials are spanned by the multiples of the values of the universal derivation. -/
theorem closure_universalDerivation :
    AddSubgroup.closure {w : (differentials R).carrier |
      ∃ a b : R.obj.carrier, a • universalDerivation R b = w} = ⊤ := by
  let φ : TensorCarrier R R →ₐ[k] (firstNeighbourhood R).obj.carrier :=
    (toNeighbourhood R).hom.toAlgHom
  have key : ∀ z : TensorCarrier R R, ∃ u ∈ AddSubgroup.closure {w : (differentials R).carrier |
      ∃ a b : R.obj.carrier, a • universalDerivation R b = w},
        u.1 = φ z - (zeroSection R).hom.toAlgHom (multiplicationAlgHom R z) := fun z ↦ by
    induction z using tensor_induction with
    | h0 =>
      refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero, map_zero, map_zero, sub_zero]
      rfl
    | hadd x y hx hy =>
      obtain ⟨u, hu, eu⟩ := hx
      obtain ⟨v, hv, ev⟩ := hy
      refine ⟨u + v, add_mem hu hv, (congrArg₂ (· + ·) eu ev).trans ?_⟩
      rw [map_add, map_add, map_add]
      abel
    | h i j a b _ _ =>
      refine ⟨a • universalDerivation R b, AddSubgroup.subset_closure ⟨a, b, rfl⟩, ?_⟩
      refine Eq.trans ?_ (congrArg (· - _) (toNeighbourhood_tm a b).symm)
      change (zeroSection R).hom.toAlgHom a *
        ((derivationSection R).hom.toAlgHom b - (zeroSection R).hom.toAlgHom b) = _
      rw [mul_sub, multiplicationAlgHom_tm, map_mul]
      rfl
  refine (AddSubgroup.eq_top_iff' _).2 fun w ↦ ?_
  obtain ⟨z, hz⟩ := DGQuotient.mk_surjective (I := diagonalSquare R) w.1
  obtain ⟨u, hu, eu⟩ := key z
  have h₀ : multiplicationAlgHom R z = 0 :=
    (congrArg (augmentation R).hom.toAlgHom hz).trans w.2
  rw [h₀, map_zero, sub_zero] at eu
  exact (Subtype.ext (eu.trans hz) : u = w) ▸ hu

/-- Maps out of the differentials agree when they agree after the universal derivation. -/
theorem eq_of_comp_universalDerivation {f g : (differentials R).carrier →+ M.carrier}
    (hf : f ∈ gradedHom (differentials R) M n) (hg : g ∈ gradedHom (differentials R) M n)
    (h : f.comp (universalDerivation R) = g.comp (universalDerivation R)) : f = g := by
  refine AddMonoidHom.eq_of_eqOn_dense closure_universalDerivation ?_
  rintro _ ⟨a, b, rfl⟩
  rw [map_smul_twistPow hf, map_smul_twistPow hg]
  exact congrArg (twistPow R.obj n a • ·) (DFunLike.congr_fun h b)

/-- **The universal property of the differentials**: graded maps out of them are graded
derivations. -/
theorem bijective_compUniversalDerivation :
    Function.Bijective (compUniversalDerivation (M := M) (n := n)) :=
  ⟨fun f g h ↦ Subtype.ext (eq_of_comp_universalDerivation f.2 g.2 (congrArg Subtype.val h)),
    fun δ ↦ have ⟨f, hf, h⟩ := exists_comp_universalDerivation δ.2
      ⟨⟨f, hf⟩, Subtype.ext h⟩⟩

/-- A graded map out of the differentials commutes with the differentials exactly when its
derivation does. -/
theorem mem_homCycles_iff {f : (differentials R).carrier →+ M.carrier}
    (hf : f ∈ gradedHom (differentials R) M n) :
    f ∈ homCycles (differentials R) M n ↔ ∀ a, M.d (f (universalDerivation R a)) =
      (n.negOnePow : ℤ) • f (universalDerivation R (R.obj.d a)) := by
  refine ⟨fun h a ↦ ?_, fun h ↦ ⟨hf, ?_⟩⟩
  · have := DFunLike.congr_fun (show homD _ _ n f = 0 from h.2) (universalDerivation R a)
    rw [homD_apply, ← universalDerivation_d] at this
    exact sub_eq_zero.1 this
  · refine eq_of_comp_universalDerivation (homD_mem _ _ hf) (zero_mem _) ?_
    refine AddMonoidHom.ext fun a ↦ ?_
    rw [AddMonoidHom.comp_apply, homD_apply, ← universalDerivation_d, h a, sub_self]
    rfl

end SatakeTheory.DerivedFoundations
