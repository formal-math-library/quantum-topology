import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.PDG.Morita.Unit

/-!
# Shifted frames and the trivial frame

Raising the degrees of a frame by `t` gives a frame, for which a shifted generator, or a module
isomorphic to one, is a generator (`PDG.MatrixFrame.Generator.shift`), unital when the first is
(`PDG.MatrixFrame.Generator.isUnital_shift`). Over a p-DG algebra that is its ground field the
scalars with one basis vector of degree zero are a frame (`PDG.MatrixFrame.trivial`), with any
copy of the regular module as a unital generator (`PDG.MatrixFrame.isUnital_trivialGenerator`).
-/

noncomputable section

open CategoryTheory Module Finset

namespace PDG.MatrixFrame

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

/-- The frame with all degrees raised by `t`. -/
abbrev shift (D : MatrixFrame A) (t : ℤ) : MatrixFrame A where
  U := D.U
  ι := D.ι
  basis := D.basis
  deg l := D.deg l + t
  dU := D.dU
  dU_mem l := by
    rw [show {i | D.deg i + t = D.deg l + t + δ} = {i | D.deg i = D.deg l + δ} from
      Set.ext fun i => by simp only [Set.mem_ofPred_eq]; omega]
    exact D.dU_mem l
  dU_pow := D.dU_pow
  j := D.j
  j_mem i l := by
    rw [add_sub_add_right_eq_sub]
    exact D.j_mem i l
  j_d := D.j_d

namespace Generator

variable {D : MatrixFrame A} (G : Generator D) (t : ℤ) {P₂ : Mod A} (e : G.P.shift t ≅ P₂)

/-- The linear equivalence under an isomorphism with a shift. -/
def shiftEquiv : G.P.carrier ≃ₗ[A.carrier] P₂.carrier :=
  LinearEquiv.ofLinearMap e.hom.toLinearMap e.inv.toLinearMap
    (congrArg Mod.Hom.toLinearMap e.inv_hom_id) (congrArg Mod.Hom.toLinearMap e.hom_inv_id)

/-- A shift of a generator generates for the shifted frame. -/
abbrev shift : Generator (D.shift t) where
  P := P₂
  u := ((G.shiftEquiv t e).toLinearMap.restrictScalars k).comp G.u
  u_mem l := e.hom.map_mem (D.deg l + t) _ (by
    change G.u (D.basis l) ∈ G.P.grading (D.deg l + t - t)
    rw [add_sub_cancel_right]
    exact G.u_mem l)
  u_d w := by
    exact (e.hom.map_d (G.u w)).symm.trans (congrArg e.hom.toLinearMap (G.u_d w))
  i₀ := G.i₀
  C := G.C
  units :=
    { equivariant := fun f w => by
        change G.shiftEquiv t e (G.u (f w)) = D.j f • G.shiftEquiv t e (G.u w)
        rw [G.u_equivariant, map_smul]
      generated := fun x => by
        obtain ⟨a, ha⟩ := G.units.generated ((G.shiftEquiv t e).symm x)
        refine ⟨a, ?_⟩
        change a • G.shiftEquiv t e (G.u _) = x
        rw [← map_smul]
        exact (congrArg _ ha).trans ((G.shiftEquiv t e).apply_symm_apply x)
      faithful := fun a a' h => G.units.faithful (LinearMap.ext fun y => by
        refine (G.shiftEquiv t e).injective ?_
        change G.shiftEquiv t e (a • y) = G.shiftEquiv t e (a' • y)
        rw [map_smul, map_smul]
        exact LinearMap.congr_fun h _)
      central := G.units.central
      rankOne := fun x => by
        obtain ⟨c, hc, h⟩ := G.units.rankOne ((G.shiftEquiv t e).symm x)
        refine ⟨c, hc, ?_⟩
        change D.j _ • x = c • G.shiftEquiv t e (G.u _)
        rw [← map_smul, ← (G.shiftEquiv t e).apply_symm_apply x, ← map_smul]
        exact congrArg _ h }

/-- Composing with the isomorphism identifies the equivariant maps into the generators. -/
def shiftMaps : D.maps G.P ≃ₗ[k] (D.shift t).maps P₂ where
  toFun f := ⟨((G.shiftEquiv t e).toLinearMap.restrictScalars k).comp f.1, fun a w => by
    change G.shiftEquiv t e (f.1 (a w)) = D.j a • G.shiftEquiv t e (f.1 w)
    rw [f.2, map_smul]⟩
  invFun f := ⟨((G.shiftEquiv t e).symm.toLinearMap.restrictScalars k).comp f.1, fun a w => by
    change (G.shiftEquiv t e).symm (f.1 (a w)) = D.j a • (G.shiftEquiv t e).symm (f.1 w)
    rw [f.2, map_smul]⟩
  map_add' f g := Subtype.ext <| LinearMap.ext fun w => map_add (G.shiftEquiv t e) _ _
  map_smul' c f := Subtype.ext <| LinearMap.ext fun w =>
    (G.shiftEquiv t e).toLinearMap.map_smul_of_tower c (f.1 w)
  left_inv f := Subtype.ext <| LinearMap.ext fun w => (G.shiftEquiv t e).symm_apply_apply _
  right_inv f := Subtype.ext <| LinearMap.ext fun w => (G.shiftEquiv t e).apply_symm_apply _

/-- The identification preserves degrees. -/
theorem shiftMaps_mem_iff {n : ℤ} {f : D.maps G.P} :
    G.shiftMaps t e f ∈ (D.shift t).mapsGrading P₂ n ↔ f ∈ D.mapsGrading G.P n := by
  rw [(D.shift t).mem_mapsGrading P₂, D.mem_mapsGrading G.P]
  refine forall_congr' fun l => ?_
  constructor
  · intro h
    have := e.inv.map_mem _ _ h
    change (G.shiftEquiv t e).symm (G.shiftEquiv t e (f.1 (D.basis l))) ∈
      G.P.grading (D.deg l + t + n - t) at this
    rwa [LinearEquiv.symm_apply_apply, show D.deg l + t + n - t = D.deg l + n by ring] at this
  · intro h
    refine e.hom.map_mem (D.deg l + t + n) _ ?_
    change f.1 (D.basis l) ∈ G.P.grading (D.deg l + t + n - t)
    rwa [show D.deg l + t + n - t = D.deg l + n by ring]

/-- The identification commutes with the differentials. -/
theorem shiftMaps_mapsD (f : D.maps G.P) :
    G.shiftMaps t e (D.mapsD G.P f) = (D.shift t).mapsD P₂ (G.shiftMaps t e f) := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  change e.hom.toLinearMap (G.P.d (f.1 w) - f.1 (D.dU w)) =
    P₂.d (e.hom.toLinearMap (f.1 w)) - e.hom.toLinearMap (f.1 (D.dU w))
  exact (map_sub e.hom.toLinearMap _ _).trans (congrArg (· - _) (e.hom.map_d (f.1 w)))

/-- A shift of a unital generator is unital. -/
theorem isUnital_shift (hG : G.IsUnital) : (G.shift t e).IsUnital := by
  obtain ⟨ε, hε, hεd, hε1, h, hh, hS⟩ := hG
  let Φ := G.shiftMaps t e
  have hΦ1 : Φ G.uMap = (G.shift t e).uMap := rfl
  have hd (f) : Φ.symm ((D.shift t).mapsD P₂ f) = D.mapsD G.P (Φ.symm f) := by
    rw [Φ.symm_apply_eq, G.shiftMaps_mapsD t e, Φ.apply_symm_apply]
  have hpow (i : ℕ) (f) : Φ ((D.mapsD G.P ^ i) f) = ((D.shift t).mapsD P₂ ^ i) (Φ f) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        G.shiftMaps_mapsD t e, ih]
  refine ⟨ε.comp Φ.symm.toLinearMap, fun n hn f hf => hε n hn _ ?_, fun f => ?_, ?_,
    Φ.toLinearMap.comp (h.comp Φ.symm.toLinearMap), fun i f hf => ?_, fun f => ?_⟩
  · rw [← G.shiftMaps_mem_iff t e]
    change Φ (Φ.symm f) ∈ _
    rwa [Φ.apply_symm_apply]
  · exact (congrArg ε (hd f)).trans (hεd _)
  · rw [← hΦ1]
    exact (congrArg ε (Φ.symm_apply_apply _)).trans hε1
  · refine (G.shiftMaps_mem_iff t e).2 (hh i _ ?_)
    rw [← G.shiftMaps_mem_iff t e]
    change Φ (Φ.symm f) ∈ _
    rwa [Φ.apply_symm_apply]
  · obtain ⟨g, rfl⟩ := Φ.surjective f
    change ε (Φ.symm (Φ g)) • (G.shift t e).uMap - Φ g = _
    rw [Φ.symm_apply_apply, ← hΦ1, ← map_smul, ← map_sub, hS, LinearMap.sum_apply,
      LinearMap.sum_apply, map_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hpow, ← hpow i g, Φ.symm_apply_apply]

end Generator

/-- The one-vector frame over an algebra that is its ground field. -/
abbrev trivial [Fact p.Prime] (hA : Function.Bijective (algebraMap k A.carrier)) :
    MatrixFrame A where
  U := k
  ι := Unit
  basis := Basis.singleton Unit k
  deg _ := 0
  dU := 0
  dU_mem _ := by simp
  dU_pow := zero_pow (Fact.out : p.Prime).ne_zero
  j := (Algebra.ofId k A.carrier).comp PComplex.IsUnitsModule.exists_self_algHom.choose
  j_mem i l := by
    rw [sub_self, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ A.isPDGAlgebra.graded.one_mem
  j_d e := by
    rw [AlgHom.comp_apply, Algebra.ofId_apply, Ground.d_eq_zero hA]
    simp

variable [Fact p.Prime] (hA : Function.Bijective (algebraMap k A.carrier)) {P : Mod A}
  (e : Mod.regular A ≅ P)

/-- The linear equivalence under an isomorphism with the regular module. -/
def regularEquiv : A.carrier ≃ₗ[A.carrier] P.carrier :=
  LinearEquiv.ofLinearMap e.hom.toLinearMap e.inv.toLinearMap
    (congrArg Mod.Hom.toLinearMap e.inv_hom_id) (congrArg Mod.Hom.toLinearMap e.hom_inv_id)

omit [Fact p.Prime] in
/-- The isomorphism sends an element to its multiple of the image of `1`. -/
theorem regularEquiv_apply (a : A.carrier) : regularEquiv e a = a • regularEquiv e 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

/-- A copy of the regular module generates for the one-vector frame. -/
abbrev trivialGenerator : Generator (trivial hA) where
  P := P
  u := LinearMap.toSpanSingleton k P.carrier (regularEquiv e 1)
  u_mem _ := by
    simp only [Basis.singleton_apply, LinearMap.toSpanSingleton_apply, one_smul]
    exact e.hom.map_mem 0 _ A.isPDGAlgebra.graded.one_mem
  u_d w := by
    rw [LinearMap.toSpanSingleton_apply, map_smul, LinearMap.zero_apply, map_zero]
    change w • P.d (e.hom.toLinearMap (1 : A.carrier)) = 0
    rw [show P.d (e.hom.toLinearMap (1 : A.carrier)) = regularEquiv e (A.d 1) from
      (e.hom.map_d (1 : A.carrier)).symm]
    rw [Ground.d_eq_zero hA, map_zero, smul_zero]
  i₀ := ()
  C := ⊤
  units :=
    { equivariant := fun f w => by
        change f w • regularEquiv e 1 =
          algebraMap k A.carrier (PComplex.IsUnitsModule.exists_self_algHom.choose f) •
            (w • regularEquiv e 1)
        rw [PComplex.IsUnitsModule.exists_self_algHom.choose_spec, algebraMap_smul, smul_smul]
        congr 1
        conv_lhs => rw [← mul_one w, ← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
      generated := fun x => by
        refine ⟨(regularEquiv e).symm x, ?_⟩
        change (regularEquiv e).symm x • (LinearMap.toSpanSingleton k P.carrier _ _) = x
        simp only [Basis.singleton_apply, LinearMap.toSpanSingleton_apply, one_smul]
        rw [← regularEquiv_apply, LinearEquiv.apply_symm_apply]
      faithful := fun a a' h => (regularEquiv e).injective <| by
        rw [regularEquiv_apply e a, regularEquiv_apply e a']
        exact LinearMap.congr_fun h _
      central := fun c _ a => by
        obtain ⟨c, rfl⟩ := hA.2 c
        exact Algebra.commutes c a
      rankOne := fun x => by
        refine ⟨(regularEquiv e).symm x, Submodule.mem_top, ?_⟩
        change algebraMap k A.carrier (PComplex.IsUnitsModule.exists_self_algHom.choose _) • x =
          (regularEquiv e).symm x • (LinearMap.toSpanSingleton k P.carrier _ _)
        rw [PComplex.IsUnitsModule.exists_self_algHom.choose_spec]
        simp only [Basis.singleton_apply, LinearMap.toSpanSingleton_apply, one_smul]
        rw [← regularEquiv_apply, LinearEquiv.apply_symm_apply]
        simp }

/-- A copy of the regular module is a unital generator for the one-vector frame. -/
theorem isUnital_trivialGenerator : (trivialGenerator hA e).IsUnital := by
  let e₀ : k ≃ₗ[k] A.carrier := LinearEquiv.ofBijective (Algebra.linearMap k A.carrier) hA
  let ψ : P.carrier →ₗ[k] k :=
    e₀.symm.toLinearMap.comp ((regularEquiv e).symm.toLinearMap.restrictScalars k)
  have hψ (x : P.carrier) : ψ x • regularEquiv e 1 = x := by
    rw [← algebraMap_smul A.carrier (ψ x),
      show algebraMap k A.carrier (ψ x) = (regularEquiv e).symm x from e₀.apply_symm_apply _,
      ← regularEquiv_apply, LinearEquiv.apply_symm_apply]
  refine ⟨ψ.comp ((LinearMap.applyₗ (1 : k)).comp ((trivial hA).maps P).subtype),
    fun n hn f hf => ?_, fun f => ?_, ?_, 0, fun _ _ _ => zero_mem _, fun f => ?_⟩
  · have h := ((trivial hA).mem_mapsGrading P).1 hf ()
    rw [Basis.singleton_apply, zero_add] at h
    change ψ (f.1 1) = 0
    have h0 : (regularEquiv e).symm (f.1 1) = 0 :=
      Ground.eq_zero_of_mem hA hn (e.inv.map_mem n _ h)
    change e₀.symm ((regularEquiv e).symm (f.1 1)) = 0
    rw [h0, map_zero]
  · change e₀.symm (e.inv.toLinearMap (P.d (f.1 1) - f.1 0)) = 0
    rw [map_zero f.1, sub_zero, e.inv.map_d]
    exact (congrArg e₀.symm (Ground.d_eq_zero hA _)).trans (map_zero _)
  · change ψ ((1 : k) • regularEquiv e 1) = 1
    rw [one_smul]
    refine e₀.injective ((e₀.apply_symm_apply _).trans ?_)
    exact ((regularEquiv e).symm_apply_apply 1).trans (map_one (algebraMap k A.carrier)).symm
  · refine Subtype.ext (LinearMap.ext fun w => ?_)
    simp only [LinearMap.zero_comp, LinearMap.comp_zero, sum_const_zero, LinearMap.zero_apply]
    change ψ (f.1 1) • (w • regularEquiv e 1) - f.1 w = 0
    rw [smul_comm, hψ, ← map_smul f.1, smul_eq_mul, mul_one, sub_self]

/-- The one-vector frame has one index. -/
theorem card_trivial : Fintype.card (trivial hA).ι = 1 := rfl

end PDG.MatrixFrame
