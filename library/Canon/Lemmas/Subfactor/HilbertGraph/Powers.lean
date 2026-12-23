import Canon.Lemmas.Subfactor.HilbertGraph.Fusion
import Canon.Lemmas.Subfactor.HilbertGraph.Standard
import Canon.Lemmas.Subfactor.TensorPowerSnocIso
import Canon.Lemmas.Subfactor.UnitBimodule

/-!
# The bounded vectors of the relative tensor powers of `L²(M)`

For a subfactor `N ≤ M` of finite Jones index, the bounded vectors of the relative tensor powers of
`L²(M)` over `N` are the algebraic tensor powers `M ⊗_N ⋯ ⊗_N M`.

## Main results

* `VonNeumannAlgebra.Bimodule.Model.nonempty_oddPower`: the powers that begin with `L²(M)` as an
  `N`-`M` bimodule.
* `VonNeumannAlgebra.Bimodule.Model.nonempty_evenPower`: the powers that begin with `L²(M)` as an
  `M`-`N` bimodule.
-/

universe u

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra BimoduleBicategory

noncomputable section

namespace VonNeumannAlgebra.Bimodule.Model

open StandardForm Subfactor

section Congr

variable {H K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
  {A B : Type u} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
  {f : A →ₐ[ℂ] M.toStarSubalgebra} {g : B →ₐ[ℂ] N.toStarSubalgebra} {S : StandardForm N}
  {V V' : ModuleCat.{u} (A ⊗[ℂ] Bᵐᵒᵖ)} {Y Y' : Bimodule M N}

/-- Isomorphic bimodules have isomorphic algebraic bimodules. -/
def congr (m : Model f g S V Y) (a : V ≅ V') (i : Y ≅ Y') : Model f g S V' Y' :=
  m.ofRetract i.inv i.hom i.inv_hom_id a.inv a.hom a.inv_hom_id fun v => by
    rw [i.hom_inv_id, show a.inv.hom (a.hom.hom v) = v from
      congrArg (fun φ : V ⟶ V => φ.hom v) a.hom_inv_id]
    rfl

end Congr

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

variable {R : Type u} [Ring R] [Algebra ℂ R] {N₀ : Subalgebra ℂ R}
  {fN : N₀ →ₐ[ℂ] N.toStarSubalgebra} {fM : (⊤ : Subalgebra ℂ R) →ₐ[ℂ] M.toStarSubalgebra}
  {hle : N ≤ M} (S : StandardForm N) (T : StandardForm M)

/-- The bounded vectors of `L²(M)` as an `N`-`M` bimodule. -/
def ofLeftInclusion (hfM : Function.Bijective fM)
    (hf : ∀ x, fM (topInclusion N₀ x) = inclusion hle (fN x)) :
    Model fN fM T (topRightBimod N₀) (leftInclusion hle S T) :=
  ofStandard fN fM T (inclusion hle) ((algBimod.equiv (topInclusion N₀) (AlgHom.id ℂ _)).symm.trans
    (AddEquiv.ofBijective fM hfM)) fun a b v => by
      show fM ((algBimod.equiv _ _).symm _) =
        inclusion hle (fN a) * fM ((algBimod.equiv _ _).symm v) * _
      rw [algBimod.equiv_symm_smul, map_mul, map_mul, hf]
      rfl

/-- The bounded vectors of `L²(M)` as an `M`-`N` bimodule. -/
theorem nonempty_rightInclusion (hfM : Function.Bijective fM)
    (hf : ∀ x, fM (topInclusion N₀ x) = inclusion hle (fN x)) (hM : M.IsIIOneFactor)
    (hidx : jonesIndex N M ≠ ⊤) :
    Nonempty (Model fM fN S (topLeftBimod N₀) (rightInclusion hle S T)) :=
  nonempty_pullRight fM fN hM hle hidx S T
    ((algBimod.equiv (AlgHom.id ℂ _) (topInclusion N₀)).symm.trans (AddEquiv.ofBijective fM hfM))
    fun a b v => by
      show fM ((algBimod.equiv _ _).symm _) = fM a * fM ((algBimod.equiv _ _).symm v) * _
      rw [algBimod.equiv_symm_smul, map_mul, map_mul]
      exact congrArg (_ * ·) (hf b)

/-- A tensor power over `P` and `R`, tensored over `R` with `R` as an `R`-`N₀` bimodule, is the same
tensor power over `P` and `N₀`. -/
def restrictIso (P : Subalgebra ℂ R) (k : ℕ) :
    bimodTensor (TensorPowerSucc.bimod N₀ P ⊤ k) (topLeftBimod N₀) ≅
      TensorPowerSucc.bimod N₀ P N₀ k :=
  bimodTensor.restrictRightIso (TensorPowerSucc.bimod N₀ P ⊤ k) (topInclusion N₀) ≪≫
    bimodTensor.isoOfPure ((restrictBimod.equiv (AlgHom.id ℂ P) (topInclusion N₀) _).symm.trans
      ((TensorPowerSucc.bimod.equiv N₀ P ⊤ k).symm.trans (TensorPowerSucc.bimod.equiv N₀ P N₀ k)))
      fun _ _ _ => rfl

variable {W : Obj.{u}} {P : Subalgebra ℂ R} {f : P →ₐ[ℂ] W.alg.toStarSubalgebra} {k : ℕ}

/-- **From `N` to `M`.** The relative tensor product with `L²(M)` adds a factor. -/
theorem nonempty_comp_leftInclusion (hfN : Function.Surjective fN) (hfM : Function.Bijective fM)
    (hf : ∀ x, fM (topInclusion N₀ x) = inclusion hle (fN x)) {Y : W ⟶ of S}
    (m : Model f fN S (TensorPowerSucc.bimod N₀ P N₀ k) Y) :
    Nonempty (Model f fM T (TensorPowerSucc.bimod N₀ P ⊤ (k + 1)) (Y ≫ leftInclusion hle S T)) :=
  ⟨(m.fusion (ofLeftInclusion S T hfM hf) (BimoduleBicategory.fusion Y (leftInclusion hle S T))
    hfN).congr (TensorPowerSucc.snocIso N₀ P k) (Iso.refl _)⟩

/-- **From `M` to `N`.** The relative tensor product over `M` with `L²(M)` restricts the right
action to `N`. -/
theorem nonempty_comp_rightInclusion (hfM : Function.Bijective fM)
    (hf : ∀ x, fM (topInclusion N₀ x) = inclusion hle (fN x)) (hM : M.IsIIOneFactor)
    (hidx : jonesIndex N M ≠ ⊤) {Y : W ⟶ of T}
    (m : Model f fM T (TensorPowerSucc.bimod N₀ P ⊤ k) Y) :
    Nonempty (Model f fN S (TensorPowerSucc.bimod N₀ P N₀ k) (Y ≫ rightInclusion hle S T)) := by
  obtain ⟨n⟩ := nonempty_rightInclusion S T hfM hf hM hidx
  exact ⟨(m.fusion n (BimoduleBicategory.fusion Y (rightInclusion hle S T)) hfM.2).congr
    (restrictIso P k) (Iso.refl _)⟩

/-- The algebra `M` itself is the tensor power with one factor. -/
def modelZero (hfM : Function.Bijective fM) {L : VonNeumannAlgebra W.1.space}
    {f : P →ₐ[ℂ] L.toStarSubalgebra} (ρ : NormalStarAlgHom L M)
    (hρ : ∀ x, fM (topInclusion P x) = ρ (f x)) :
    Model f fM T (TensorPowerSucc.bimod N₀ P ⊤ 0) (pullLeft ρ T.toBimodule) :=
  ofStandard f fM T ρ ((TensorPowerSucc.bimod.equiv N₀ P ⊤ 0).symm.trans
    ((TensorPowerSucc.zeroEquiv N₀).toAddEquiv.trans
      (Subalgebra.topEquiv.symm.toAddEquiv.trans (AddEquiv.ofBijective fM hfM)))) fun a b v => by
    obtain ⟨t, rfl⟩ := (TensorPowerSucc.bimod.equiv N₀ P ⊤ 0).surjective v
    rw [TensorPowerSucc.bimod.tmul_smul_equiv, ← hρ]
    show fM (Subalgebra.topEquiv.symm (TensorPowerSucc.zeroEquiv N₀
        (((a : R) ⊗ₜ[ℂ] op (b : R)) • t))) =
      _ * fM (Subalgebra.topEquiv.symm (TensorPowerSucc.zeroEquiv N₀ t)) * _
    rw [TensorPowerSucc.zeroEquiv_tmul_smul, map_mul, map_mul, map_mul, map_mul]
    rfl

/-- The sub-bimodule of `M` generated by `1` over a subalgebra `P` is `P`. -/
def unitEquiv (P : Subalgebra ℂ R) : (unitSubBimodule N₀ P P).2 ≃+ P where
  toFun v := ⟨TensorPowerSucc.zeroEquiv N₀ v.1,
    (TensorPowerSucc.mem_span_mk_one_iff N₀ P v.1).1 v.2⟩
  invFun x := ⟨(TensorPowerSucc.zeroEquiv N₀).symm x,
    (TensorPowerSucc.mem_span_mk_one_iff N₀ P _).2 (by
      rw [LinearEquiv.apply_symm_apply]
      exact x.2)⟩
  left_inv v := Subtype.ext ((TensorPowerSucc.zeroEquiv N₀).symm_apply_apply v.1)
  right_inv x := Subtype.ext ((TensorPowerSucc.zeroEquiv N₀).apply_symm_apply x)
  map_add' v w := Subtype.ext (map_add (TensorPowerSucc.zeroEquiv N₀) v.1 w.1)

/-- The bounded vectors of the standard form are the sub-bimodule generated by `1`. -/
def modelUnit (hf : Function.Bijective f) : Model f f W.std (unitSubBimodule N₀ P P).obj (𝟙 W) :=
  ofStandard f f W.std (NormalStarAlgHom.id W.alg) ((unitEquiv P).trans (AddEquiv.ofBijective f hf))
    fun a b v => by
      have h : unitEquiv P ((a ⊗ₜ[ℂ] op b) • v) = a * unitEquiv P v * b :=
        Subtype.ext (TensorPowerSucc.zeroEquiv_tmul_smul N₀ (a : R) (b : R) v.1)
      exact (congrArg f h).trans (by rw [map_mul, map_mul]; rfl)

variable (hfN : Function.Surjective fN) (hfM : Function.Bijective fM)
  (hf : ∀ x, fM (topInclusion N₀ x) = inclusion hle (fN x)) (hM : M.IsIIOneFactor)
  (hidx : jonesIndex N M ≠ ⊤)

include hfN hfM hf hM hidx

/-- **The tensor powers of odd length** that begin with `L²(M)` as an `N`-`M` bimodule. -/
theorem nonempty_oddPower (k : ℕ) : Nonempty (Model fN fM T (TensorPowerSucc.bimod N₀ N₀ ⊤ k)
    (evenPower (leftInclusion hle S T) (rightInclusion hle S T) k ≫ leftInclusion hle S T)) := by
  induction k with
  | zero => exact ⟨(modelZero (W := of S) T hfM (inclusion hle) hf).congr (Iso.refl _)
      (Bicategory.leftUnitor (leftInclusion hle S T)).symm⟩
  | succ k ih =>
    obtain ⟨m⟩ := ih
    obtain ⟨m'⟩ := nonempty_comp_rightInclusion (W := of S) S T hfM hf hM hidx m
    exact nonempty_comp_leftInclusion (W := of S) S T hfN hfM hf m'

/-- **The tensor powers of even length** that begin with `L²(M)` as an `M`-`N` bimodule. -/
theorem nonempty_evenPower (k : ℕ) : Nonempty (Model fM fM T (TensorPowerSucc.bimod N₀ ⊤ ⊤ k)
    (evenPower (rightInclusion hle S T) (leftInclusion hle S T) k)) := by
  induction k with
  | zero => exact ⟨modelZero (W := of T) T hfM (NormalStarAlgHom.id M) fun x => rfl⟩
  | succ k ih =>
    obtain ⟨m⟩ := ih
    obtain ⟨m'⟩ := nonempty_comp_rightInclusion (W := of T) S T hfM hf hM hidx m
    exact nonempty_comp_leftInclusion (W := of T) S T hfN hfM hf m'

end VonNeumannAlgebra.Bimodule.Model
