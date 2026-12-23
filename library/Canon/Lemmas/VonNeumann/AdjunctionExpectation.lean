import Canon.Lemmas.VonNeumann.DualizableIndex
import Canon.Lemmas.Subfactor.ZigzagExpectationNormal
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal
import Canon.Lemmas.VonNeumann.AdjunctionTriangle

/-!
# The expectations of a triangle equation

Let `X` be an `M`-`N`-bimodule and `Y` an `N`-`M`-bimodule, with `r : X ⊠ Y → L²M` and
`s : L²N → Y ⊠ X` satisfying `(r ⊠ 1) ∘ (1 ⊠ s) = 1` on `X`. Then there are normal conditional
expectations with the complete inequality of Pimsner and Popa, of the commutant of the right
action onto the algebra of the left one, and of the commutant of the left action onto the algebra
of the right one. No algebra is assumed to be a factor.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.isNormalMap_mapFirst`: normality of induced maps.
* `VonNeumannAlgebra.Bimodule.IsTriangle.exists_expectation_leftImage`: onto the left algebra.
* `VonNeumannAlgebra.Bimodule.IsTriangle.exists_expectation_rightImage`: onto the right algebra.
-/

universe u

open CategoryTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open StandardForm

variable {H H₀ K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

/-- Homomorphisms of star-algebras are linear. -/
private theorem linearMapClass_starAlgHom {A B : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    [Semiring B] [Algebra ℂ B] [Star B] : LinearMapClass (A →⋆ₐ[ℂ] B) ℂ A B := inferInstance

attribute [local instance 2000] linearMapClass_starAlgHom

/-- `IsNormalMap.tendsto` for a homomorphism of star-algebras. -/
private theorem tendsto_inner {Q : VonNeumannAlgebra H₀}
    {f : Q.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)} (hf : IsNormalMap fun x => f x) {α : Type*}
    {l : Filter α} {g : α → Q.toStarSubalgebra} {g₀ : Q.toStarSubalgebra} {r : ℝ}
    (hr : ∀ᶠ a in l, ‖(g a : H₀ →L[ℂ] H₀)‖ ≤ r)
    (hg : Tendsto (fun a => toWOT (g a)) l (𝓝 (toWOT g₀))) (v w : K) :
    Tendsto (fun a => ⟪w, f (g a) v⟫_ℂ) l (𝓝 ⟪w, f g₀ v⟫_ℂ) :=
  IsNormalMap.tendsto f hf hr hg v w

/-- An operator that intertwines two normal representations on a generating set intertwines them
everywhere. -/
theorem IsNormalMap.comp_eq_comp_of_generators {Q : VonNeumannAlgebra H₀}
    {G : Set (H₀ →L[ℂ] H₀)} (hG : Q ≤ generated G)
    (f : Q.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (g : Q.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L))
    (hf : IsNormalMap fun x => f x) (hg : IsNormalMap fun x => g x) (V : K →L[ℂ] L)
    (h : ∀ s ∈ G, ∃ x : Q.toStarSubalgebra, (x : H₀ →L[ℂ] H₀) = s ∧ V ∘L f x = g x ∘L V ∧
      V ∘L f (star x) = g (star x) ∘L V)
    (x : Q.toStarSubalgebra) : V ∘L f x = g x ∘L V := by
  classical
  have hfc : Continuous f :=
    AddMonoidHomClass.continuous_of_bound f 1 fun x => by simpa using hf.1 x
  have hgc : Continuous g :=
    AddMonoidHomClass.continuous_of_bound g 1 fun x => by simpa using hg.1 x
  let A : StarSubalgebra ℂ Q.toStarSubalgebra :=
    { carrier := {x | V ∘L f x = g x ∘L V ∧ V ∘L f (star x) = g (star x) ∘L V}
      mul_mem' := fun {a b} ha hb => by
        refine ⟨?_, ?_⟩
        · rw [map_mul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
            ← ContinuousLinearMap.comp_assoc, ha.1, ContinuousLinearMap.comp_assoc, hb.1,
            ContinuousLinearMap.comp_assoc]
        · rw [star_mul, map_mul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
            ← ContinuousLinearMap.comp_assoc, hb.2, ContinuousLinearMap.comp_assoc, ha.2,
            ContinuousLinearMap.comp_assoc]
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, star_add, map_add, ContinuousLinearMap.comp_add,
          ContinuousLinearMap.add_comp, ha.1, hb.1, ha.2, hb.2, and_self]
      algebraMap_mem' := fun c => by
        simp only [Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one, star_smul, star_one, map_smul,
          map_one, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
        exact ⟨rfl, rfl⟩
      star_mem' := fun {a} ha => ⟨ha.2, by rw [star_star]; exact ha.1⟩ }
  have hA : IsClosed (A : Set Q.toStarSubalgebra) :=
    (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
  refine (mem_of_generators hG A hA (fun s hs => ?_) ?_ x).1
  · obtain ⟨y, hy, h1, h2⟩ := h s hs
    exact ⟨y, ⟨h1, h2⟩, hy⟩
  intro c z hc hball hlim
  have key : ∀ (d : Finset H₀ × ℕ → Q.toStarSubalgebra) (w : Q.toStarSubalgebra),
      (∀ a, V ∘L f (d a) = g (d a) ∘L V) → (∀ a, ‖(d a : H₀ →L[ℂ] H₀)‖ ≤ 1) →
      Tendsto (fun a => toWOT (d a)) atTop (𝓝 (toWOT w)) → V ∘L f w = g w ∘L V := by
    intro d w hd hb hl
    refine ContinuousLinearMap.ext fun u => ext_inner_left ℂ fun v => ?_
    refine tendsto_nhds_unique ?_ (tendsto_inner hg (.of_forall hb) hl (V u) v)
    simp only [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left V]
    refine (tendsto_inner hf (.of_forall hb) hl u _).congr fun a => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun T => ⟪v, T⟫_ℂ) (DFunLike.congr_fun (hd a) u)
  refine ⟨key c z (fun a => (hc a).1) hball hlim, key (fun a => star (c a)) (star z)
    (fun a => (hc a).2) (fun a => (norm_star _).trans_le (hball a)) ?_⟩
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto] at hlim ⊢
  intro v w
  have hl := (Complex.continuous_conj.tendsto _).comp (hlim w v)
  show Tendsto (fun a => ⟪w, (star (c a : H₀ →L[ℂ] H₀)) v⟫_ℂ) atTop
    (𝓝 ⟪w, (star (z : H₀ →L[ℂ] H₀)) v⟫_ℂ)
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact (hl.congr fun a => inner_conj_symm _ _).trans (le_of_eq (congrArg 𝓝 (inner_conj_symm _ _)))

namespace RelativeTensorProduct

variable {T : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}
  (F : RelativeTensorProduct T X Y)

/-- The operators that a normal family on the first factor induces on a fusion form a normal
family. -/
theorem isNormalMap_mapFirst {Q : VonNeumannAlgebra H₀}
    {φ : Q.toStarSubalgebra → (X.space →L[ℂ] X.space)} (hφ : IsNormalMap φ)
    (hc : ∀ a y, φ a ∘L (X.right y).unop = (X.right y).unop ∘L φ a) :
    IsNormalMap fun a => F.mapFirst F (φ a) (hc a) := by
  refine isNormalMap_of_dense _ (fun a => (F.norm_mapFirst_le F _ _).trans (hφ.1 a)) F.dense_span
    fun a ha v hv w hw => ?_
  obtain ⟨⟨ξ', η'⟩, rfl⟩ := hv
  obtain ⟨⟨ξ, η⟩, rfl⟩ := hw
  simp only [F.mapFirst_tmul, F.inner_tmul]
  set l := comap toWOT (𝓝 (toWOT a)) ⊓ 𝓟 {y : Q.toStarSubalgebra | ‖(y : H₀ →L[ℂ] H₀)‖ ≤ 1}
  have hbd : ∀ᶠ y in l,
      ‖(innerN ξ (T.boundedVectorsComp (φ y) (hc y) ξ') : K →L[ℂ] K)‖ ≤ ‖ξ.1‖ * ‖ξ'.1‖ := by
    refine mem_inf_of_right (mem_principal.2 fun y hy => (norm_innerN_le _ _).trans ?_)
    rw [coe_boundedVectorsComp]
    refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
      (norm_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _) ((hφ.1 y).trans hy)
  refine tendsto_inner (f := Y.left) Y.left_normal hbd ?_ η' η
  refine tendsto_toWOT_of_injective T.rep T.rep_injective T.rep_normal hbd fun v w => ?_
  simp only [inner_rep_innerN, coe_boundedVectorsComp, ContinuousLinearMap.comp_apply]
  exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 (hφ.2 a ha) (ξ'.1 v) (ξ.1 w)

/-- The map induced on the second factor depends on the operator only. -/
theorem mapSecond_congr {B B' : Y.space →L[ℂ] Y.space} (h : B = B') (hB) (hB') :
    F.mapSecond F B hB = F.mapSecond F B' hB' := by subst h; rfl

/-- Operators induced on the second factor compose. -/
theorem mapSecond_mul (B B' : Y.space →L[ℂ] Y.space) (hB) (hB') (hBB) :
    F.mapSecond F (B * B') hBB = F.mapSecond F B hB * F.mapSecond F B' hB' :=
  F.ext_tmul fun ξ η => by
    simp only [mul_apply_eq_comp, mapSecond_tmul]

/-- The adjoint of the map induced by an operator on the second factor. -/
theorem adjoint_mapSecond (B : Y.space →L[ℂ] Y.space) (hB) (hB') :
    ContinuousLinearMap.adjoint (F.mapSecond F B hB) =
      F.mapSecond F (ContinuousLinearMap.adjoint B) hB' := by
  refine F.ext_tmul fun ξ η => F.eq_of_inner_tmul fun ζ θ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, mapSecond_tmul, mapSecond_tmul, F.inner_tmul,
    F.inner_tmul]
  have h := DFunLike.congr_fun (hB' (innerN ζ ξ)) η
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [← h, ContinuousLinearMap.adjoint_inner_right]

end RelativeTensorProduct

namespace Bimodule

/-- The commutant of the left action, as a von Neumann algebra. -/
def leftCommutant (X : Bimodule M N) : VonNeumannAlgebra X.space :=
  ofCommutant (Set.range X.left)

/-- Membership in the commutant of the left action. -/
theorem mem_leftCommutant {X : Bimodule M N} {b : X.space →L[ℂ] X.space} :
    b ∈ X.leftCommutant ↔ ∀ x, b ∘L X.left x = X.left x ∘L b := by
  rw [leftCommutant, mem_ofCommutant_of_star_mem]
  · exact ⟨fun h x => (h _ ⟨x, rfl⟩).symm, by rintro h _ ⟨x, rfl⟩; exact (h x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨star x, map_star _ _⟩

/-- The right action lies in the bicommutant of its image. -/
theorem right_mem_commutant_rightCommutant (X : Bimodule M N) (y : N.toStarSubalgebra) :
    (X.right y).unop ∈ X.rightCommutant.commutant :=
  mem_commutant_iff.2 fun _ ha => (mem_rightCommutant.1 ha y)

/-- The bicommutant of the right action commutes with the left action. -/
theorem commutant_rightCommutant_le (X : Bimodule M N) :
    X.rightCommutant.commutant ≤ X.leftCommutant := fun _ hb => mem_leftCommutant.2 fun x =>
  (mem_commutant_iff.1 hb _
    (leftImage_le_rightCommutant X (IsNormalMap.mem_range.mpr ⟨x, rfl⟩))).symm

section Triangle

variable {S : StandardForm M} {T : StandardForm N} {X : Bimodule M N} {Y : Bimodule N M}
  {XY : RelativeTensorProduct T X Y} {YX : RelativeTensorProduct S Y X}
  {r : XY.toBimodule ⟶ S.toBimodule} {s : T.toBimodule ⟶ YX.toBimodule}

/-- The two maps into and out of `(X ⊠ Y) ⊠ X` whose composite is the identity of `X`. -/
theorem IsTriangle.exists_zigzag (h : IsTriangle XY YX r s)
    (FX : RelativeTensorProduct S XY.toBimodule X) :
    ∃ (V : X ⟶ FX.toBimodule) (W : FX.toBimodule ⟶ X),
      (∀ (ξ : T.boundedVectors X) v, V.toCLM (ξ.1 v) =
        YX.mapFirst FX (XY.creation ξ) (XY.creation_comp_right ξ) (s.toCLM v)) ∧
      (∀ (θ : S.boundedVectors XY.toBimodule) (m : M.toStarSubalgebra) x,
        S.rep m = r.toCLM ∘L θ.1 → W.toCLM (FX.tmul θ x) = X.left m x) ∧
      (∀ (ξ ξ' : T.boundedVectors X) t t',
        ⟪YX.mapFirst FX (XY.creation ξ) (XY.creation_comp_right ξ) t,
          YX.mapFirst FX (XY.creation ξ') (XY.creation_comp_right ξ') t'⟫_ℂ =
          ⟪t, YX.toBimodule.left (innerN ξ ξ') t'⟫_ℂ) ∧
      (∀ θ : S.boundedVectors XY.toBimodule, ∃ m, S.rep m = r.toCLM ∘L θ.1) ∧
      W.toCLM ∘L V.toCLM = 1 := by
  obtain ⟨XG⟩ := T.nonempty_relativeTensorProduct X YX.toBimodule
  obtain ⟨XR⟩ := T.nonempty_relativeTensorProduct X T.toBimodule
  obtain ⟨LX⟩ := S.nonempty_relativeTensorProduct S.toBimodule X
  obtain ⟨α, hαn, hα⟩ := RelativeTensorProduct.exists_associator XY FX YX XG
  obtain ⟨ρ, -, hρ⟩ := XR.exists_rightUnitor
  obtain ⟨lam, -, hlam⟩ := LX.exists_leftUnitor
  obtain ⟨w, hw, -⟩ := XR.exists_whiskerLeft XG s
  obtain ⟨u, hu, -⟩ := FX.exists_whiskerRight LX r
  set C := fun ξ : T.boundedVectors X =>
    YX.mapFirst FX (XY.creation ξ) (XY.creation_comp_right ξ) with hC
  have hαC : ∀ ξ t, α.hom.toCLM (C ξ t) = XG.tmul ξ t := by
    intro ξ t
    have h' : α.hom.toCLM ∘L C ξ = XG.creation ξ := YX.ext_tmul fun η x => by
      simp only [hC, ContinuousLinearMap.comp_apply, RelativeTensorProduct.mapFirst_tmul,
        RelativeTensorProduct.creation_apply]
      exact hα ξ η _ x fun v => rfl
    exact DFunLike.congr_fun h' t
  have hα' : ∀ v, α.inv.toCLM (α.hom.toCLM v) = v := fun v =>
    DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM α.hom_inv_id) v
  have hρ' : ∀ v, ρ.inv.toCLM (ρ.hom.toCLM v) = v := fun v =>
    DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM ρ.hom_inv_id) v
  have hV : ∀ (ξ : T.boundedVectors X) v,
      (ρ.inv ≫ w ≫ α.inv).toCLM (ξ.1 v) = C ξ (s.toCLM v) := fun ξ v => by
    show α.inv.toCLM (w.toCLM (ρ.inv.toCLM (ξ.1 v))) = _
    exact ((congrArg (fun z => α.inv.toCLM (w.toCLM z))
      ((congrArg ρ.inv.toCLM (hρ ξ v)).symm.trans (hρ' _))).trans
      (congrArg α.inv.toCLM ((hw ξ v).trans (hαC ξ (s.toCLM v)).symm))).trans (hα' _)
  have hmem : ∀ θ : S.boundedVectors XY.toBimodule, ∃ m, S.rep m = r.toCLM ∘L θ.1 := fun θ => by
    refine S.mem_range_rep _ (Set.mem_centralizer_iff.2 fun z hz => ?_)
    obtain ⟨y, rfl⟩ := (S.mem_commutant z).1 hz
    exact (mem_boundedVectors.1
      (S.boundedVectorsComp r.toCLM r.comp_right θ).2 y).symm
  have hW : ∀ (θ : S.boundedVectors XY.toBimodule) (m : M.toStarSubalgebra) x,
      S.rep m = r.toCLM ∘L θ.1 → (u ≫ lam.hom).toCLM (FX.tmul θ x) = X.left m x := by
    intro θ m x hm
    show lam.hom.toCLM (u.toCLM (FX.tmul θ x)) = _
    rw [hu]
    exact hlam _ m x hm
  refine ⟨ρ.inv ≫ w ≫ α.inv, u ≫ lam.hom, hV, hW, fun ξ ξ' t t' => ?_, hmem, ?_⟩
  · rw [← XG.inner_tmul, ← hαC, ← hαC]
    exact (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (α.hom.toCLM)).1 hαn _ _ |>.symm
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.2 (topologicalClosure_boundedRange_eq_top T X))
    ?_
  rintro _ ⟨ξ, v, rfl⟩
  show (u ≫ lam.hom).toCLM ((ρ.inv ≫ w ≫ α.inv).toCLM (ξ.1 v)) = ξ.1 v
  rw [hV]
  obtain ⟨Z, hZ, hZs⟩ := h ξ
  have hZC : (u ≫ lam.hom).toCLM ∘L C ξ = Z := YX.ext_tmul fun η x => by
    obtain ⟨m, hm⟩ := hmem (S.boundedVectorsComp (XY.creation ξ) (XY.creation_comp_right ξ) η)
    simp only [hC, ContinuousLinearMap.comp_apply, RelativeTensorProduct.mapFirst_tmul,
      hW _ m x hm]
    exact (hZ η m x fun v => DFunLike.congr_fun hm v).symm
  rw [← hZs v, ← hZC]
  rfl

/-- **Expectation onto the left algebra.** A triangle equation on `X` gives a normal expectation
of the commutant of the right action onto the algebra of the left one, with the complete
inequality of Pimsner and Popa. -/
theorem IsTriangle.exists_expectation_leftImage (h : IsTriangle XY YX r s) :
    ∃ (E : (X.space →L[ℂ] X.space) → X.space →L[ℂ] X.space) (C : ℝ),
      Subfactor.IsExpectation X.leftImage X.rightCommutant E ∧
      IsNormalMap (fun a : X.rightCommutant.toStarSubalgebra => E a) ∧
      Subfactor.IsNormalOn X.rightCommutant E ∧ 0 < C ∧
      ∀ (n : ℕ) (a : Fin n → X.space →L[ℂ] X.space), (∀ i, a i ∈ X.rightCommutant) →
        ∀ v : Fin n → X.space, ‖∑ i, a i (v i)‖ ^ 2 ≤
          C * (∑ i, ∑ j, ⟪v i, E (star (a i) * a j) (v j)⟫_ℂ).re := by
  obtain ⟨FX⟩ := S.nonempty_relativeTensorProduct XY.toBimodule X
  obtain ⟨V, W, hV, hW, -, hmem, hWV⟩ := h.exists_zigzag FX
  obtain ⟨LX⟩ := S.nonempty_relativeTensorProduct S.toBimodule X
  have hπ : IsNormalMap fun a => ampRep XY FX a :=
    FX.isNormalMap_mapFirst (XY.isNormalMap_mapFirst (isNormalMap_subtype X.rightCommutant)
      fun a => mem_rightCommutant.1 a.2) fun a => XY.mapFirst_comp_right XY _ _
  have hleft : ∀ (m : M.toStarSubalgebra) (hm : X.left m ∈ X.rightCommutant),
      ampRep XY FX ⟨X.left m, hm⟩ = FX.toBimodule.left m := fun m hm => by
    rw [← FX.mapFirst_left m fun z => XY.toBimodule.left_right_comm m z]
    exact FX.mapFirst_congr FX (XY.mapFirst_left m _) _ _
  -- the compression of an induced operator
  have hWπ : ∀ a : X.rightCommutant.toStarSubalgebra, ∃ m : M.toStarSubalgebra,
      W.toCLM ∘L ampRep XY FX a ∘L ContinuousLinearMap.adjoint W.toCLM = X.left m := by
    intro a
    set A := XY.mapFirst XY (a : X.space →L[ℂ] X.space) (mem_rightCommutant.mp a.2) with hA
    have hc : ∀ z, (r.toCLM ∘L A ∘L ContinuousLinearMap.adjoint r.toCLM) ∘L (S.right z).unop =
        (S.right z).unop ∘L (r.toCLM ∘L A ∘L ContinuousLinearMap.adjoint r.toCLM) := fun z => by
      refine ContinuousLinearMap.ext fun v => ?_
      have e1 : ContinuousLinearMap.adjoint r.toCLM ((S.right z).unop v) =
          (XY.toBimodule.right z).unop (ContinuousLinearMap.adjoint r.toCLM v) :=
        DFunLike.congr_fun (adjoint_comp_right r.comp_right z) v
      have e2 := DFunLike.congr_fun (XY.mapFirst_comp_right XY _ (mem_rightCommutant.mp a.2) z)
        (ContinuousLinearMap.adjoint r.toCLM v)
      have e3 : r.toCLM ((XY.toBimodule.right z).unop (A (ContinuousLinearMap.adjoint r.toCLM v))) =
          (S.right z).unop (r.toCLM (A (ContinuousLinearMap.adjoint r.toCLM v))) :=
        DFunLike.congr_fun (r.comp_right z) _
      exact ((congrArg (fun u => r.toCLM (A u)) e1).trans (congrArg r.toCLM e2)).trans e3
    obtain ⟨m, hm⟩ := S.mem_range_rep _ (Set.mem_centralizer_iff.2 fun z hz => by
      obtain ⟨y, rfl⟩ := (S.mem_commutant z).1 hz
      exact (hc y).symm)
    obtain ⟨lam, hlamn, hlam⟩ := LX.exists_leftUnitor
    refine ⟨m, ?_⟩
    -- `W` is the left unitor after the map induced by `r`
    have hWeq : W.toCLM = lam.hom.toCLM ∘L FX.mapFirst LX r.toCLM r.comp_right :=
      FX.ext_tmul fun θ x => by
        obtain ⟨k, hk⟩ := hmem θ
        rw [hW θ k x hk, ContinuousLinearMap.comp_apply, RelativeTensorProduct.mapFirst_tmul]
        exact (hlam _ k x hk).symm
    have hl1 : lam.hom.toCLM ∘L ContinuousLinearMap.adjoint lam.hom.toCLM = 1 := by
      have hl0 : ContinuousLinearMap.adjoint lam.hom.toCLM ∘L lam.hom.toCLM = 1 :=
        (ContinuousLinearMap.norm_map_iff_adjoint_comp_self lam.hom.toCLM).1 hlamn
      have hi : lam.hom.toCLM ∘L lam.inv.toCLM = 1 :=
        congrArg Bimodule.Hom.toCLM lam.inv_hom_id
      calc lam.hom.toCLM ∘L ContinuousLinearMap.adjoint lam.hom.toCLM
          = lam.hom.toCLM ∘L ((ContinuousLinearMap.adjoint lam.hom.toCLM ∘L lam.hom.toCLM) ∘L
              lam.inv.toCLM) := by
            rw [ContinuousLinearMap.comp_assoc, hi]; rfl
        _ = lam.hom.toCLM ∘L lam.inv.toCLM := by rw [hl0]; rfl
        _ = 1 := hi
    have hmid : FX.mapFirst LX r.toCLM r.comp_right ∘L ampRep XY FX a ∘L
        LX.mapFirst FX (ContinuousLinearMap.adjoint r.toCLM) (adjoint_comp_right r.comp_right) =
          LX.toBimodule.left m := LX.ext_tmul fun θ x => by
      simp only [ContinuousLinearMap.comp_apply, RelativeTensorProduct.mapFirst_tmul, ampRep_tmul,
        LX.left_tmul_comp]
      refine congrArg (LX.tmul · x) (Subtype.ext (ContinuousLinearMap.ext fun v => ?_))
      exact (DFunLike.congr_fun hm (θ.1 v)).symm
    rw [hWeq, ContinuousLinearMap.adjoint_comp, FX.adjoint_mapFirst]
    calc _ = lam.hom.toCLM ∘L (FX.mapFirst LX r.toCLM r.comp_right ∘L ampRep XY FX a ∘L
          LX.mapFirst FX (ContinuousLinearMap.adjoint r.toCLM)
            (adjoint_comp_right r.comp_right)) ∘L ContinuousLinearMap.adjoint lam.hom.toCLM := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = X.left m := by
          rw [hmid, ← ContinuousLinearMap.comp_assoc, lam.hom.comp_left,
            ContinuousLinearMap.comp_assoc, hl1]
          rfl
  -- naturality and the zigzag
  have hnat : ∀ a : X.rightCommutant.toStarSubalgebra,
      ampRep XY FX a ∘L V.toCLM = V.toCLM ∘L (a : X.space →L[ℂ] X.space) := fun a =>
    ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2
      (topologicalClosure_boundedRange_eq_top T X)) <| by
      rintro _ ⟨ξ, v, rfl⟩
      show ampRep XY FX a (V.toCLM (ξ.1 v)) =
        V.toCLM ((T.boundedVectorsComp (a : X.space →L[ℂ] X.space)
          (mem_rightCommutant.mp a.2) ξ).1 v)
      rw [hV, hV]
      have hCa : ampRep XY FX a ∘L YX.mapFirst FX (XY.creation ξ) (XY.creation_comp_right ξ) =
          YX.mapFirst FX (XY.creation (T.boundedVectorsComp (a : X.space →L[ℂ] X.space)
            (mem_rightCommutant.mp a.2) ξ)) (XY.creation_comp_right _) :=
        YX.ext_tmul fun η x => by
          simp only [ContinuousLinearMap.comp_apply, RelativeTensorProduct.mapFirst_tmul,
            ampRep_tmul]
          refine congrArg (FX.tmul · x) (Subtype.ext (ContinuousLinearMap.ext fun w => ?_))
          simp only [coe_boundedVectorsComp, ContinuousLinearMap.comp_apply,
            RelativeTensorProduct.creation_apply, RelativeTensorProduct.mapFirst_tmul]
      exact DFunLike.congr_fun hCa _
  refine Subfactor.exists_normal_expectation_of_zigzag (leftImage_le_rightCommutant X)
    (ampRep XY FX) hπ (ContinuousLinearMap.adjoint W.toCLM) (ContinuousLinearMap.adjoint V.toCLM)
    ?_ ?_ ?_
  · intro b hb
    obtain ⟨m, rfl⟩ := IsNormalMap.mem_range.mp hb
    rw [hleft m]
    exact ((Bimodule.Hom.adjoint W).comp_left m).symm
  · intro a
    obtain ⟨m, hm⟩ := hWπ a
    rw [ContinuousLinearMap.adjoint_adjoint, hm]
    exact IsNormalMap.mem_range.mpr ⟨m, rfl⟩
  · intro a
    have h1 : W.toCLM ∘L ampRep XY FX (star a) ∘L V.toCLM =
        ((star a : X.rightCommutant.toStarSubalgebra) : X.space →L[ℂ] X.space) := by
      rw [hnat, ← ContinuousLinearMap.comp_assoc, hWV]
      rfl
    have h2 := congrArg ContinuousLinearMap.adjoint h1
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint (ampRep XY FX (star a)), ← map_star, star_star,
      ContinuousLinearMap.comp_assoc] at h2
    refine h2.trans ?_
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact star_star _

/-- The representation `b ↦ 1 ⊠ b` of the commutant of the left action. -/
def secondRep {Z : Bimodule M M} (F : RelativeTensorProduct S Z X) :
    X.leftCommutant.toStarSubalgebra →⋆ₐ[ℂ] (F.toBimodule.space →L[ℂ] F.toBimodule.space) where
  toFun b := F.mapSecond F b (mem_leftCommutant.1 b.2)
  map_one' := F.ext_tmul fun ξ η => by simp
  map_mul' b b' := F.mapSecond_mul _ _ (mem_leftCommutant.1 b.2) (mem_leftCommutant.1 b'.2) _
  map_zero' := F.ext_tmul fun ξ η => by
    rw [RelativeTensorProduct.mapSecond_tmul, zero_apply]
    exact (F.tmulₗ ξ).map_zero
  map_add' b b' := F.ext_tmul fun ξ η => by
    simp only [RelativeTensorProduct.mapSecond_tmul, add_apply, AddMemClass.coe_add, F.tmul_add]
  commutes' c := F.ext_tmul fun ξ η => by
    simp [Algebra.algebraMap_eq_smul_one, F.tmul_smul]
  map_star' b := ((F.adjoint_mapSecond (b : X.space →L[ℂ] X.space) (mem_leftCommutant.1 b.2)
      (mem_leftCommutant.1 (star_mem b.2))).trans rfl).symm

/-- The value of the representation. -/
theorem secondRep_tmul {Z : Bimodule M M} (F : RelativeTensorProduct S Z X)
    (b : X.leftCommutant.toStarSubalgebra) (ξ η) :
    secondRep F b (F.tmul ξ η) = F.tmul ξ ((b : X.space →L[ℂ] X.space) η) :=
  F.mapSecond_tmul F _ _ ξ η

/-- The representation on the second factor is normal. -/
theorem isNormalMap_secondRep {Z : Bimodule M M} (F : RelativeTensorProduct S Z X) :
    IsNormalMap fun b => secondRep F b := by
  refine isNormalMap_of_dense _ (fun b => norm_starAlgHom_le _ b) F.dense_span
    fun b hb v hv w hw => ?_
  obtain ⟨⟨ξ', η'⟩, rfl⟩ := hv
  obtain ⟨⟨ξ, η⟩, rfl⟩ := hw
  simp only [secondRep_tmul, F.inner_tmul]
  have h1 := (isNormalMap_subtype X.leftCommutant).2 b hb
  have h2 := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 h1 η'
    (ContinuousLinearMap.adjoint (X.left (innerN ξ ξ')) η)
  simp only [← ContinuousLinearMap.adjoint_inner_left (X.left (innerN ξ ξ'))]
  exact h2

/-- The compression by `V` of an operator induced on the second factor is a right action, when
`V` sends `ξ v` to `ξ ⊠ s v`. -/
theorem exists_compression_eq_right (FX : RelativeTensorProduct S XY.toBimodule X)
    (V : X.space →L[ℂ] FX.toBimodule.space)
    (hV : ∀ (ξ : T.boundedVectors X) v, V (ξ.1 v) =
      YX.mapFirst FX (XY.creation ξ) (XY.creation_comp_right ξ) (s.toCLM v))
    (hC : ∀ (ξ ξ' : T.boundedVectors X) t t',
      ⟪YX.mapFirst FX (XY.creation ξ) (XY.creation_comp_right ξ) t,
        YX.mapFirst FX (XY.creation ξ') (XY.creation_comp_right ξ') t'⟫_ℂ =
        ⟪t, YX.toBimodule.left (innerN ξ ξ') t'⟫_ℂ)
    (b : X.leftCommutant.toStarSubalgebra) : ∃ y : N.toStarSubalgebra,
      ContinuousLinearMap.adjoint V ∘L secondRep FX b ∘L V = (X.right y).unop := by
  set B := YX.mapSecond YX (b : X.space →L[ℂ] X.space) (mem_leftCommutant.1 b.2) with hB
  set D := ContinuousLinearMap.adjoint s.toCLM ∘L B ∘L s.toCLM with hD
  have hBl : ∀ n, B ∘L YX.toBimodule.left n = YX.toBimodule.left n ∘L B := fun n =>
    YX.ext_tmul fun η x => by
      simp only [hB, ContinuousLinearMap.comp_apply, YX.left_tmul_comp,
        RelativeTensorProduct.mapSecond_tmul]
  have hDc : D ∈ Set.centralizer (Set.range T.rep) := by
    refine Set.mem_centralizer_iff.2 ?_
    rintro _ ⟨n, rfl⟩
    refine ContinuousLinearMap.ext fun v => ?_
    have e1 : s.toCLM (T.rep n v) = YX.toBimodule.left n (s.toCLM v) :=
      DFunLike.congr_fun (s.comp_left n) v
    have e2 := DFunLike.congr_fun (hBl n) (s.toCLM v)
    have e3 : ContinuousLinearMap.adjoint s.toCLM (YX.toBimodule.left n (B (s.toCLM v))) =
        T.rep n (ContinuousLinearMap.adjoint s.toCLM (B (s.toCLM v))) :=
      DFunLike.congr_fun ((Bimodule.Hom.adjoint s).comp_left n) _
    exact (((congrArg (fun u => ContinuousLinearMap.adjoint s.toCLM (B u)) e1).trans
      (congrArg (ContinuousLinearMap.adjoint s.toCLM) e2)).trans e3).symm
  obtain ⟨y, hy⟩ := (T.mem_commutant D).1 hDc
  refine ⟨y, ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2
    (topologicalClosure_boundedRange_eq_top T X)) ?_⟩
  rintro _ ⟨ξ', v', rfl⟩
  refine ext_inner_left ℂ fun z => ?_
  have hz : z ∈ T.boundedRange X :=
    (topologicalClosure_boundedRange_eq_top T X).ge Submodule.mem_top
  refine Set.EqOn.closure (f := fun z => ⟪z, _⟫_ℂ) (g := fun z => ⟪z, _⟫_ℂ) ?_
    (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) hz
  intro z hz
  change z ∈ Submodule.span ℂ {x | ∃ ξ : T.boundedVectors X, ∃ v, ξ.1 v = x} at hz
  induction hz using Submodule.span_induction with
  | zero => simp
  | add u w _ _ hu hw => simp only [inner_add_left, hu, hw]
  | smul c u _ hu => simp only [inner_smul_left, hu]
  | mem u hu =>
    obtain ⟨ξ, v, rfl⟩ := hu
    have e0 : secondRep FX b ∘L YX.mapFirst FX (XY.creation ξ') (XY.creation_comp_right ξ') =
        YX.mapFirst FX (XY.creation ξ') (XY.creation_comp_right ξ') ∘L B :=
      YX.ext_tmul fun η x => by
        simp only [hB, ContinuousLinearMap.comp_apply, RelativeTensorProduct.mapFirst_tmul,
          RelativeTensorProduct.mapSecond_tmul, secondRep_tmul]
    show ⟪ξ.1 v, _⟫_ℂ = ⟪ξ.1 v, _⟫_ℂ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.comp_apply, hV, hV,
      show secondRep FX b (YX.mapFirst FX (XY.creation ξ') _ (s.toCLM v')) = _ from
        DFunLike.congr_fun e0 (s.toCLM v'), ContinuousLinearMap.comp_apply, hC]
    have e1 : YX.toBimodule.left (innerN ξ ξ') (B (s.toCLM v')) =
        B (YX.toBimodule.left (innerN ξ ξ') (s.toCLM v')) :=
      (DFunLike.congr_fun (hBl (innerN ξ ξ')) (s.toCLM v')).symm
    have eL : s.toCLM (T.rep (innerN ξ ξ') v') =
        YX.toBimodule.left (innerN ξ ξ') (s.toCLM v') :=
      DFunLike.congr_fun (s.comp_left (innerN ξ ξ')) v'
    have e2 : B (YX.toBimodule.left (innerN ξ ξ') (s.toCLM v')) =
        B (s.toCLM (T.rep (innerN ξ ξ') v')) := by rw [eL]
    have hcm := Set.mem_centralizer_iff.1 hDc (T.rep (innerN ξ ξ')) (Set.mem_range_self _)
    have e3 : D (T.rep (innerN ξ ξ') v') = T.rep (innerN ξ ξ') (D v') :=
      (congrArg (fun R : T.space →L[ℂ] T.space => R v') hcm).symm
    have e4 : ⟪s.toCLM v, B (s.toCLM (T.rep (innerN ξ ξ') v'))⟫_ℂ =
        ⟪(v : T.toBimodule.space), D (T.rep (innerN ξ ξ') v')⟫_ℂ := by
      simp only [hD]
      exact (ContinuousLinearMap.adjoint_inner_right s.toCLM _ _).symm
    have e5 : ⟪v, T.rep (innerN ξ ξ') (D v')⟫_ℂ = ⟪ξ.1 v, ξ'.1 (D v')⟫_ℂ :=
      inner_rep_innerN ξ ξ' v (D v')
    have e6 : ξ'.1 (D v') = (X.right y).unop (ξ'.1 v') :=
      (congrArg ξ'.1 (DFunLike.congr_fun hy v').symm).trans
        (DFunLike.congr_fun (mem_boundedVectors.1 ξ'.2 y) v')
    rw [e1, e2, e4, e3]
    exact e5.trans (congrArg (inner ℂ (ξ.1 v)) e6)

/-- **Expectation onto the right algebra.** A triangle equation on `X` gives a normal expectation
of the commutant of the left action onto the algebra of the right one, with the complete
inequality of Pimsner and Popa. -/
theorem IsTriangle.exists_expectation_rightImage (h : IsTriangle XY YX r s) :
    ∃ (E : (X.space →L[ℂ] X.space) → X.space →L[ℂ] X.space) (C : ℝ),
      Subfactor.IsExpectation X.rightCommutant.commutant X.leftCommutant E ∧
      IsNormalMap (fun b : X.leftCommutant.toStarSubalgebra => E b) ∧
      Subfactor.IsNormalOn X.leftCommutant E ∧ 0 < C ∧
      ∀ (n : ℕ) (b : Fin n → X.space →L[ℂ] X.space), (∀ i, b i ∈ X.leftCommutant) →
        ∀ v : Fin n → X.space, ‖∑ i, b i (v i)‖ ^ 2 ≤
          C * (∑ i, ∑ j, ⟪v i, E (star (b i) * b j) (v j)⟫_ℂ).re := by
  obtain ⟨FX⟩ := S.nonempty_relativeTensorProduct XY.toBimodule X
  obtain ⟨V, W, hV, hW, hC, hmem, hWV⟩ := h.exists_zigzag FX
  have hπW : ∀ b : X.leftCommutant.toStarSubalgebra,
      W.toCLM ∘L secondRep FX b = (b : X.space →L[ℂ] X.space) ∘L W.toCLM := fun b =>
    FX.ext_tmul fun θ x => by
      obtain ⟨m, hm⟩ := hmem θ
      simp only [ContinuousLinearMap.comp_apply, secondRep_tmul, hW θ m _ hm]
      exact (DFunLike.congr_fun (mem_leftCommutant.1 b.2 m) x).symm
  have hright : ∀ (y : N.toStarSubalgebra) (hy : (X.right y).unop ∈ X.leftCommutant),
      secondRep FX ⟨(X.right y).unop, hy⟩ = (FX.toBimodule.right y).unop := fun y hy =>
    FX.ext_tmul fun θ x => by rw [secondRep_tmul, FX.tmul_right]
  have hVπ := fun b => exists_compression_eq_right FX V.toCLM hV hC b
  obtain ⟨E, C, hE, hEn, hEN, hC0, hineq⟩ := Subfactor.exists_normal_expectation_of_zigzag
    (commutant_rightCommutant_le X) (secondRep FX) (isNormalMap_secondRep FX) V.toCLM W.toCLM
    (fun a ha => by
      -- the algebra of the right action commutes through `V`
      let ι : NormalStarAlgHom X.rightCommutant.commutant X.leftCommutant :=
        VonNeumannAlgCat.inclusion (commutant_rightCommutant_le X)
      refine (IsNormalMap.comp_eq_comp_of_generators
        (G := Set.range fun y => (X.right y).unop) ?_ ι.rep ((secondRep FX).comp ι.toStarAlgHom)
        ι.isNormal ((isNormalMap_secondRep FX).comp ι) V.toCLM ?_ ⟨a, ha⟩).symm
      · exact fun b hb => (StarSubalgebra.mem_centralizer_iff ℂ).2 fun g hg =>
          ⟨mem_commutant_iff.1 hb g hg, mem_commutant_iff.1 hb _ (star_mem hg)⟩
      rintro _ ⟨y, rfl⟩
      refine ⟨⟨_, right_mem_commutant_rightCommutant X y⟩, rfl, ?_, ?_⟩
      · exact (V.comp_right y).trans (congrArg (· ∘L V.toCLM) (hright y _).symm)
      · have e : star (X.right y).unop = (X.right (star y)).unop := by
          rw [map_star, MulOpposite.unop_star]
        refine Eq.trans (congrArg (V.toCLM ∘L ·) e) ((V.comp_right (star y)).trans
          (congrArg (· ∘L V.toCLM) ?_))
        exact (hright (star y) (commutant_rightCommutant_le X
          (right_mem_commutant_rightCommutant X (star y)))).symm.trans
          (congrArg (secondRep FX) (Subtype.ext e.symm)))
    (fun b => by
      obtain ⟨y, hy⟩ := hVπ b
      rw [hy]
      exact right_mem_commutant_rightCommutant X y)
    (fun b => by
      rw [← ContinuousLinearMap.comp_assoc, hπW, ContinuousLinearMap.comp_assoc, hWV]
      rfl)
  exact ⟨E, C, hE, hEn, hEN, hC0, hineq⟩

end Triangle

end Bimodule

end VonNeumannAlgebra
