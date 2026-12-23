/-
The averages of natural matrices that a central element of the small quantum group kills.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.LocallyFinite
import Canon.Lemmas.QuantumGroup.LusztigRep.Quotient
import Canon.Lemmas.StatementNotions.SmallHopf.AntipodeSquare
import Canon.Lemmas.StatementNotions.SmallHopf.RadicalAverage
import Canon.Lemmas.StatementNotions.SmallHopf.RadicalLayers

/-!
# Averages that a central element kills

A central element of the small quantum group that kills a natural family of matrices on the objects
on which the radical acts by zero takes each layer of the radical filtration of any object to the
next one.  So it kills the average of the family on every object.

* `StatementNotions.SmallHopf.rep_mul_conjMap_eq_zero`
-/

open CategoryTheory Coalgebra TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace StatementNotions.SmallHopf

section Slices

variable {k U U' B : Type*} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U']
  [AddCommGroup B] [Module k B]

/-- The values of a functional on the second factor are natural in the first one. -/
private theorem rid_lTensor_map (β : Module.Dual k B) (f : U →ₗ[k] U') (x : U ⊗[k] B) :
    TensorProduct.rid k U' (β.lTensor U' (TensorProduct.map f .id x)) =
      f (TensorProduct.rid k U (β.lTensor U x)) := by
  induction x with
  | zero => simp
  | tmul u b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The functionals on the second factor separate the elements. -/
private theorem ext_rid_lTensor {x : U ⊗[k] B}
    (h : ∀ β : Module.Dual k B, TensorProduct.rid k U (β.lTensor U x) = 0) : x = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k B
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i => ?_)
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, map_zero]
  exact h (b.coord i)

end Slices

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The morphisms commute with the small quantum group. -/
private theorem hom_rep_apply {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W) (h : SmallHopf G q)
    (v : V.obj.V) : f.hom.1 (rep V h v) = rep W h (f.hom.1 v) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective h
  exact LinearMap.congr_fun (f.hom.2.1 a) v

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- A natural family of endomorphisms that vanishes on the objects on which the radical acts by zero
lowers the radical filtration of every object. -/
private theorem apply_mem_idealImage_succ {y : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V}
    (hy : ∀ {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W) v, f.hom.1 (y V v) = y W (f.hom.1 v))
    (h : ∀ Q : FreeLusztigRep G ℂ q, (∀ a ∈ Ring.jacobson (SmallHopf G q), rep Q a = 0) → y Q = 0)
    (V : FreeLusztigRep G ℂ q) (i : ℕ) {w : V.obj.V}
    (hw : w ∈ idealImage (rep V) (Ring.jacobson (SmallHopf G q) ^ i)) :
    y V w ∈ idealImage (rep V) (Ring.jacobson (SmallHopf G q) ^ (i + 1)) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  let P := idealImage (rep V) (Ring.jacobson (SmallHopf G q) ^ i)
  have hρ (a) (w) (hw : w ∈ P) := (mem_idealImage_jacobson V i hw).1 a
  have hP (x) (w) (hw : w ∈ P) := (mem_idealImage_jacobson V i hw).2 x
  let A : FreeLusztigRep G ℂ q := ⟨V.obj.restrict P hρ hP,
    inferInstanceAs (Module.Finite ℂ P), inferInstanceAs (Module.Free ℂ P)⟩
  let f : A ⟶ V := ObjectProperty.homMk (V.obj.restrictι P hρ hP)
  let P' : Submodule ℂ P :=
    (idealImage (rep V) (Ring.jacobson (SmallHopf G q) ^ (i + 1))).comap P.subtype
  have hρ' (a) (w) (hw : w ∈ P') : A.obj.ρ a w ∈ P' := (mem_idealImage_jacobson V (i + 1) hw).1 a
  have hP' (x) (w) (hw : w ∈ P') : A.obj.proj x w ∈ P' :=
    (congrArg (· ∈ idealImage (rep V) (Ring.jacobson (SmallHopf G q) ^ (i + 1)))
      (LinearMap.congr_fun (A.obj.comp_proj f.hom.2.2 x) w)).mpr
        ((mem_idealImage_jacobson V (i + 1) hw).2 x)
  let Q : FreeLusztigRep G ℂ q := ⟨A.obj.quotient P' hρ' hP',
    inferInstanceAs (Module.Finite ℂ (P ⧸ P')), inferInstanceAs (Module.Free ℂ (P ⧸ P'))⟩
  let g : A ⟶ Q := ObjectProperty.homMk
    ⟨P'.mkQ, fun a => LinearMap.ext fun v => rfl, fun x v hv => ⟨v, hv, rfl⟩⟩
  have hQ (a) (ha : a ∈ Ring.jacobson (SmallHopf G q)) : rep Q a = 0 := LinearMap.ext fun v => by
    obtain ⟨v, rfl⟩ := P'.mkQ_surjective v
    refine (hom_rep_apply g a v).symm.trans ((Submodule.Quotient.mk_eq_zero P').2 ?_)
    have h1 := apply_mem_idealImage_mul (ρ := rep V) ha v.2
    rw [← Ideal.IsTwoSided.pow_succ] at h1
    exact (congrArg (· ∈ idealImage (rep V) _) (hom_rep_apply f a v)).mpr h1
  have h1 : g.hom.1 (y A ⟨w, hw⟩) = 0 :=
    (hy g _).trans (LinearMap.congr_fun (h Q hQ) _)
  exact (congrArg (· ∈ idealImage (rep V) _) (hy f ⟨w, hw⟩)).mp
    ((Submodule.Quotient.mk_eq_zero P').1 h1)

/-- The average under an integral of a map that lowers the radical filtration is zero. -/
private theorem conjMap_eq_zero {t : SmallHopf G q} (ht : Hopf.IsLeftIntegral ℂ t)
    {V : FreeLusztigRep G ℂ q} {y : Module.End ℂ V.obj.V}
    (hy : ∀ i, ∀ w ∈ idealImage (rep V) (Ring.jacobson (SmallHopf G q) ^ i),
      y w ∈ idealImage (rep V) (Ring.jacobson (SmallHopf G q) ^ (i + 1))) :
    conjMap (rep V) t y = 0 := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have hJ : IsNilpotent (Ring.jacobson (SmallHopf G q)) := by
    have : IsArtinianRing (SmallHopf G q) := .of_finite ℂ _
    rw [← Ideal.jacobson_bot]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨μ, hμ⟩ := exists_antipode_antipode_eq (G := G) (q := q)
  refine conjMap_eq_zero_of_lowers (rep V) ht hJ (fun h hh => ?_) hy
  refine ⟨K G q (-μ) * h * K G q μ, Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hh), ?_⟩
  rw [hμ, ← mul_assoc, ← mul_assoc, K_mul_K_neg, one_mul, mul_assoc, K_mul_K_neg, mul_one]

/-- **Killing the rest**: if a central element kills a natural family of matrices on the objects on
which the radical acts by zero, it kills its average on every object. -/
theorem rep_mul_conjMap_eq_zero {t : SmallHopf G q} (ht : Hopf.IsLeftIntegral ℂ t)
    {e : SmallHopf G q} (he : ∀ h, e * h = h * e) {B : Type*} [Ring B] [Algebra ℂ B]
    {Z : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hZ : ∀ {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W), EndIntertwines f.hom.1 (Z V) (Z W))
    (h : ∀ Q : FreeLusztigRep G ℂ q, (∀ a ∈ Ring.jacobson (SmallHopf G q), rep Q a = 0) →
      (rep Q e ⊗ₜ[ℂ] (1 : B)) * Z Q = 0) (V : FreeLusztigRep G ℂ q) :
    (rep V e ⊗ₜ[ℂ] (1 : B)) * (conjMap (rep V) t).rTensor B (Z V) = 0 := by
  -- the product with `e`
  have hm {W : FreeLusztigRep G ℂ q} (x : Module.End ℂ W.obj.V ⊗[ℂ] B) :
      (rep W e ⊗ₜ[ℂ] (1 : B)) * x = TensorProduct.map (LinearMap.mulLeft ℂ (rep W e)) .id x := by
    induction x with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  refine ext_rid_lTensor fun β => ?_
  let z (W : FreeLusztigRep G ℂ q) : Module.End ℂ W.obj.V :=
    TensorProduct.rid ℂ _ (β.lTensor _ (Z W))
  have hz {W W' : FreeLusztigRep G ℂ q} (f : W ⟶ W') (w) : f.hom.1 (z W w) = z W' (f.hom.1 w) :=
    LinearMap.congr_fun ((rid_lTensor_map β _ _).symm.trans
      ((congrArg (fun x => TensorProduct.rid ℂ _ (β.lTensor _ x)) (hZ f)).trans
        (rid_lTensor_map β _ _))) w
  let y (W : FreeLusztigRep G ℂ q) : Module.End ℂ W.obj.V := rep W e * z W
  have hy {W W' : FreeLusztigRep G ℂ q} (f : W ⟶ W') (w) : f.hom.1 (y W w) = y W' (f.hom.1 w) :=
    (hom_rep_apply f e _).trans (congrArg _ (hz f w))
  have hQ (Q : FreeLusztigRep G ℂ q) (hQ : ∀ a ∈ Ring.jacobson (SmallHopf G q), rep Q a = 0) :
      y Q = 0 := by
    have h2 := h Q hQ
    rw [hm] at h2
    refine (rid_lTensor_map β (LinearMap.mulLeft ℂ (rep Q e)) (Z Q)).symm.trans ?_
    rw [h2, map_zero, map_zero]
  have h1 : conjMap (rep V) t (rep V e * z V) = 0 :=
    conjMap_eq_zero ht fun i w hw => apply_mem_idealImage_succ hy hQ V i hw
  rw [hm, rid_lTensor_map, LinearMap.rTensor, rid_lTensor_map, LinearMap.mulLeft_apply, ← h1,
    conjMap_apply _ _ _ _ (ℛ ℂ t).eq, conjMap_apply _ _ _ _ (ℛ ℂ t).eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← map_mul, he, map_mul, mul_assoc (rep V _) (rep V e)]

end StatementNotions.SmallHopf

end
