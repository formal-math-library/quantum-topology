import Canon.Lemmas.VonNeumann.TransposeBimodule.Fusion
import Canon.Lemmas.VonNeumann.AdjunctionTriangle

/-!
# Conjugation of adjunctions

Conjugation reverses fusion, so it carries an adjunction of `X` and `Y` to one of their
conjugates: the new unit is the conjugate of the adjoint of the counit, and the new counit that of
the adjoint of the unit.  In the triangle equation for a bounded vector of the conjugate of `X`,
read as a map `B : L²M → X` that commutes with the left actions, the operator is
`ξ ⊠ y ↦ ξ (s⋆ (y ⊠ B))`, and that it sends `r⋆` to `B` is the old equation.

## Main results

* `VonNeumannAlgebra.Bimodule.IsTriangle.conjugate`: one triangle equation.
* `VonNeumannAlgebra.Bimodule.Adjunction.nonempty_conjugate`: conjugates of adjoint bimodules are
  adjoint.
-/

universe u

open Filter Topology CategoryTheory TomitaTakesaki
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace VonNeumannAlgebra

open StandardForm

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- An intertwiner, read between the conjugate bimodules. -/
def Bimodule.Hom.conjugate {X Y : Bimodule M N} (f : X ⟶ Y) {j : X.space ≃ₗᵢ⋆[ℂ] X.space}
    (hj : ∀ v, j (j v) = v) {k : Y.space ≃ₗᵢ⋆[ℂ] Y.space} (hk : ∀ v, k (k v) = v) :
    X.conjugate j hj ⟶ Y.conjugate k hk :=
  ⟨conjComp j k f.toCLM, fun y => ContinuousLinearMap.ext fun v => by
    refine (congrArg (fun z : X.space => k (f.toCLM (j z)))
      (X.conjugate_left_apply j hj y v)).trans ?_
    refine Eq.trans ?_ (Y.conjugate_left_apply k hk y (k (f.toCLM (j v)))).symm
    rw [hj, hk]
    exact congrArg k (DFunLike.congr_fun (f.comp_right (star y)) (j v)),
  fun x => ContinuousLinearMap.ext fun v => by
    refine (congrArg (fun z : X.space => k (f.toCLM (j z)))
      (X.conjugate_right_apply j hj x v)).trans ?_
    refine Eq.trans ?_ (Y.conjugate_right_apply k hk x (k (f.toCLM (j v)))).symm
    rw [hj, hk]
    exact congrArg k (DFunLike.congr_fun (f.comp_left (star x)) (j v))⟩

/-- A standard form is its own conjugate for the modular conjugation. -/
def StandardForm.conjugateIso (S : StandardForm M) :
    S.toBimodule.conjugate S.J S.J_J ≅ S.toBimodule :=
  Bimodule.isoOfUnitary (LinearIsometryEquiv.refl ℂ S.space)
    (fun x v => congrArg (fun a : S.space →L[ℂ] S.space => a v) (S.transpose_right x))
    (fun y v => congrArg (fun a : S.space →L[ℂ] S.space => a v) (S.transpose_rep y))

namespace Bimodule

variable {S : StandardForm M} {T : StandardForm N} {X : Bimodule M N} {Y : Bimodule N M}

/-- **Conjugation carries a triangle equation to one.** -/
theorem IsTriangle.conjugate {XY : RelativeTensorProduct T X Y}
    {YX : RelativeTensorProduct S Y X} {r : XY.toBimodule ⟶ S.toBimodule}
    {s : T.toBimodule ⟶ YX.toBimodule} (h : IsTriangle XY YX r s)
    {i : X.space ≃ₗᵢ⋆[ℂ] X.space} (hi : ∀ v, i (i v) = v)
    {j : Y.space ≃ₗᵢ⋆[ℂ] Y.space} (hj : ∀ v, j (j v) = v)
    {k : XY.toBimodule.space ≃ₗᵢ⋆[ℂ] XY.toBimodule.space} (hk : ∀ v, k (k v) = v)
    {k' : YX.toBimodule.space ≃ₗᵢ⋆[ℂ] YX.toBimodule.space} (hk' : ∀ v, k' (k' v) = v)
    (r' : (YX.conjugate j hj i hi k' hk').toBimodule ⟶ T.toBimodule)
    (s' : S.toBimodule ⟶ (XY.conjugate i hi j hj k hk).toBimodule)
    (hr : ∀ z, r'.toCLM z = T.J (ContinuousLinearMap.adjoint s.toCLM (k' z)))
    (hs : ∀ v, s'.toCLM v = k (ContinuousLinearMap.adjoint r.toCLM (S.J v))) :
    IsTriangle (YX.conjugate j hj i hi k' hk') (XY.conjugate i hi j hj k hk) r' s' := by
  intro ξ'
  obtain ⟨G⟩ := T.nonempty_relativeTensorProduct X T.toBimodule
  obtain ⟨e, -, he⟩ := G.exists_rightUnitor
  set B : S.space →L[ℂ] X.space := conjComp S.J i ξ'.1 with hBdef
  have hB : ∀ m, B ∘L S.rep m = X.left m ∘L B := conjComp_comp_rep ξ'
  set f : Y.space →L[ℂ] T.space :=
    ContinuousLinearMap.adjoint s.toCLM ∘L YX.pairing B hB with hfdef
  have hf : ∀ n, f ∘L Y.left n = T.rep n ∘L f := fun n => ContinuousLinearMap.ext fun y => by
    show ContinuousLinearMap.adjoint s.toCLM (YX.pairing B hB (Y.left n y)) =
      T.rep n (ContinuousLinearMap.adjoint s.toCLM (YX.pairing B hB y))
    refine (congrArg (ContinuousLinearMap.adjoint s.toCLM)
      (DFunLike.congr_fun (YX.pairing_comp_left B hB n) y)).trans ?_
    exact DFunLike.congr_fun ((Hom.adjoint s).comp_left n) (YX.pairing B hB y)
  set Z : XY.toBimodule.space →L[ℂ] X.space := e.hom.toCLM ∘L XY.mapSecond G f hf with hZdef
  have hZ : ∀ (ξ : T.boundedVectors X) y, Z (XY.tmul ξ y) = ξ.1 (f y) := fun ξ y => by
    show e.hom.toCLM (XY.mapSecond G f hf (XY.tmul ξ y)) = _
    exact (congrArg e.hom.toCLM (XY.mapSecond_tmul G f hf ξ y)).trans (he ξ (f y))
  refine ⟨conjComp k i Z, fun η n x hn => ?_, fun v => ?_⟩
  · have hC : ∀ v, f (conjComp T.J j η.1 v) = (T.right (star n)).unop v := fun v => by
      have hξ : k' (YX.pairing B hB (j (η.1 (T.J v)))) =
          (YX.conjugate j hj i hi k' hk').tmul ξ' (η.1 (T.J v)) := rfl
      rw [T.right_apply, star_star, hn (T.J v), hr]
      refine Eq.trans ?_ (T.J_J _).symm
      rw [← hξ, hk']
      rfl
    have hR : Z ∘L XY.pairing (conjComp T.J j η.1) (conjComp_comp_rep η) =
        (X.right (star n)).unop := ext_boundedRange (T := T) fun ξ v => by
      rw [ContinuousLinearMap.comp_apply, RelativeTensorProduct.pairing_apply, hZ, hC]
      exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 (star n)) v
    refine Eq.trans ?_ (X.conjugate_left_apply i hi n x).symm
    show i (Z (k (k (XY.pairing _ _ (i x))))) = _
    rw [hk]
    exact congrArg i (DFunLike.congr_fun hR (i x))
  · have key : ∀ w, Z (ContinuousLinearMap.adjoint r.toCLM w) = B w := fun w => by
      refine eq_of_inner_boundedRange (T := T) fun ξ u => ?_
      have hadj : ContinuousLinearMap.adjoint Z (ξ.1 u) =
          XY.tmul ξ (ContinuousLinearMap.adjoint f u) := by
        refine XY.eq_of_inner_tmul fun ζ y => ?_
        rw [ContinuousLinearMap.adjoint_inner_right, hZ, XY.inner_tmul, ← inner_rep_innerN,
          ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star, ← ContinuousLinearMap.comp_apply (T.rep _) f, ← hf,
          ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right f,
          map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      let η₀ : S.boundedVectors Y :=
        ⟨ContinuousLinearMap.adjoint (XY.creation ξ) ∘L ContinuousLinearMap.adjoint r.toCLM,
        mem_boundedVectors.2 fun m => ContinuousLinearMap.ext fun w => by
          refine (congrArg (ContinuousLinearMap.adjoint (XY.creation ξ))
            (DFunLike.congr_fun ((Hom.adjoint r).comp_right m) w)).trans ?_
          exact DFunLike.congr_fun (XY.adjoint_creation_comp_right ξ m) _⟩
      have hη₀ : ∀ y, ContinuousLinearMap.adjoint η₀.1 y = r.toCLM (XY.tmul ξ y) := fun y => by
        show ContinuousLinearMap.adjoint (_ ∘L _) y = _
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
        exact DFunLike.congr_fun (ContinuousLinearMap.adjoint_adjoint r.toCLM) (XY.creation ξ y)
      obtain ⟨Z₀, hZ₀, hv⟩ := h ξ
      have hZ₀' : Z₀ = ContinuousLinearMap.adjoint (YX.creation η₀) :=
        YX.ext_tmul fun η x => by
          rw [hZ₀ η (innerN η₀ η) x fun w => by
            rw [rep_innerN, ContinuousLinearMap.comp_apply, hη₀], ← YX.adjoint_creation_comp]
          rfl
      have hsu : ContinuousLinearMap.adjoint (YX.creation η₀) (s.toCLM u) = ξ.1 u :=
        (DFunLike.congr_fun hZ₀' (s.toCLM u)).symm.trans (hv u)
      calc ⟪ξ.1 u, Z (ContinuousLinearMap.adjoint r.toCLM w)⟫_ℂ
          = ⟪r.toCLM (XY.tmul ξ (ContinuousLinearMap.adjoint f u)), w⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
            exact ContinuousLinearMap.adjoint_inner_right r.toCLM _ _
        _ = ⟪ContinuousLinearMap.adjoint η₀.1 (ContinuousLinearMap.adjoint f u), w⟫_ℂ := by
            rw [hη₀]
            rfl
        _ = ⟪u, f (η₀.1 w)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left η₀.1 w _).trans
              (ContinuousLinearMap.adjoint_inner_left f (η₀.1 w) u)
        _ = ⟪s.toCLM u, YX.pairing B hB (η₀.1 w)⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_right s.toCLM u _
        _ = ⟪ξ.1 u, B w⟫_ℂ := by
            refine (congrArg (fun z => ⟪s.toCLM u, z⟫_ℂ) (YX.pairing_apply B hB η₀ w)).trans ?_
            exact ((ContinuousLinearMap.adjoint_inner_left (YX.creation η₀) (B w)
              (s.toCLM u)).symm).trans (congrArg (fun z => ⟪z, B w⟫_ℂ) hsu)
    rw [hs]
    show i (Z (k (k _))) = _
    rw [hk]
    refine (congrArg i (key (S.J v))).trans ?_
    show i (i (ξ'.1 (S.J (S.J v)))) = _
    exact (hi _).trans (congrArg ξ'.1 (S.J_J v))

/-- **Conjugates of adjoint bimodules are adjoint.** -/
theorem Adjunction.nonempty_conjugate (a : Adjunction S T X Y)
    {i : X.space ≃ₗᵢ⋆[ℂ] X.space} (hi : ∀ v, i (i v) = v)
    {j : Y.space ≃ₗᵢ⋆[ℂ] Y.space} (hj : ∀ v, j (j v) = v) :
    Nonempty (Adjunction T S (X.conjugate i hi) (Y.conjugate j hj)) := by
  obtain ⟨k, hk⟩ := exists_conjugation a.fusion.toBimodule.space
  obtain ⟨k', hk'⟩ := exists_conjugation a.fusion'.toBimodule.space
  let η : S.toBimodule ⟶ (a.fusion.conjugate i hi j hj k hk).toBimodule :=
    S.conjugateIso.inv ≫ (Hom.adjoint a.counit).conjugate S.J_J hk
  let ε : (a.fusion'.conjugate j hj i hi k' hk').toBimodule ⟶ T.toBimodule :=
    (Hom.adjoint a.unit).conjugate hk' T.J_J ≫ T.conjugateIso.hom
  refine ⟨.ofTriangle (a.fusion'.conjugate j hj i hi k' hk') (a.fusion.conjugate i hi j hj k hk)
    η ε (a.triangle.conjugate hi hj hk hk' ε η (fun z => rfl) fun v => rfl)
    (a.triangle'.conjugate hj hi hk' hk (Hom.adjoint η) (Hom.adjoint ε) (fun z => ?_)
      fun v => ?_)⟩
  · show ContinuousLinearMap.adjoint (conjComp S.J k (ContinuousLinearMap.adjoint a.counit.toCLM))
      z = S.J (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint a.counit.toCLM) (k z))
    rw [adjoint_conjComp S.J_J hk]
    rfl
  · show ContinuousLinearMap.adjoint (conjComp k' T.J (ContinuousLinearMap.adjoint a.unit.toCLM))
      v = k' (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint a.unit.toCLM) (T.J v))
    rw [adjoint_conjComp hk' T.J_J]
    rfl

end Bimodule

end VonNeumannAlgebra
