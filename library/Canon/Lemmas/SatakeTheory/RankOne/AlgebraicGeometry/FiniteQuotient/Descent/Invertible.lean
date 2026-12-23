import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Canon.Lemmas.RingTheory.InvertibleDescent
import Canon.Lemmas.SatakeTheory.RankOne.AlgebraicGeometry.FiniteQuotient.Descent.Effective

/-!
# Invertibility of the descended module

A quasi-coherent module is invertible if its inverse image along a faithfully flat affine morphism
is. So the invariant module of a linearised invertible module is invertible.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isInvertible_of_isInvertible_pullback`.
* `AlgebraicGeometry.Scheme.Modules.isInvertible_invariants`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- A section generating freely on every smaller affine open generates freely. -/
theorem isGenerator_of_isAffineOpen {L : X.Modules} {U : X.Opens} {e : Γ(L, U)}
    (h : ∀ (V : X.Opens) (hV : V ≤ U), IsAffineOpen V →
      Function.Bijective fun r : Γ(X, V) ↦ r • L.res hV e) : IsGenerator L e := by
  intro V hV
  let I := {W : X.Opens // IsAffineOpen W ∧ W ≤ V}
  have hcov (V : X.Opens) : V ≤ ⨆ W : {W : X.Opens // IsAffineOpen W ∧ W ≤ V}, W.1 := fun x hx => by
    obtain ⟨W, hW, hxW, hle⟩ := exists_isAffineOpen_mem_and_subset hx
    exact Opens.mem_iSup.2 ⟨⟨W, hW, hle⟩, hxW⟩
  let F : TopCat.Sheaf Ab X := ⟨_, L.isSheaf⟩
  have hinj (V : X.Opens) (hV : V ≤ U) :
      Function.Injective fun r : Γ(X, V) ↦ r • L.res hV e := fun a b hab =>
    X.sheaf.eq_of_locally_eq' (fun W : {W : X.Opens // IsAffineOpen W ∧ W ≤ V} => W.1) V
      (fun W => homOfLE W.2.2) (hcov V) a b fun W => (h W.1 (W.2.2.trans hV) W.2.1).1 <| by
        have := congrArg (L.res W.2.2) hab
        simp only [res_smul, res_res] at this
        exact this
  refine ⟨hinj V hV, fun x => ?_⟩
  choose r hr using fun W : I => (h W.1 (W.2.2.trans hV) W.2.1).2 (L.res W.2.2 x)
  have hr' (W : I) (Z : X.Opens) (hZ : Z ≤ W.1) :
      X.presheaf.map (homOfLE hZ).op (r W) • L.res ((hZ.trans W.2.2).trans hV) e =
        L.res (hZ.trans W.2.2) x := by
    have := congrArg (L.res hZ) (hr W)
    simp only [res_smul, res_res] at this
    exact this
  obtain ⟨a, ha, -⟩ := X.sheaf.existsUnique_gluing' (fun W : I => W.1) V
    (fun W => homOfLE W.2.2) (hcov V) r fun W W' => hinj _ ((inf_le_left.trans W.2.2).trans hV)
      ((hr' W _ inf_le_left).trans (hr' W' _ inf_le_right).symm)
  refine ⟨a, F.eq_of_locally_eq' (fun W : I => W.1) V (fun W => homOfLE W.2.2) (hcov V) _ _
    fun W => ?_⟩
  refine (res_smul W.2.2 a _).trans ?_
  rw [res_res]
  exact (congrArg (fun s : Γ(X, W.1) => s • L.res (W.2.2.trans hV) e) (ha W)).trans (hr W)

/-- A quasi-coherent module with invertible inverse image along a faithfully flat affine morphism
is invertible. -/
theorem isInvertible_of_isInvertible_pullback (f : X ⟶ Y) [IsAffineHom f] (N : Y.Modules)
    [N.IsQuasicoherent] (hf : ∀ W : Y.Opens, IsAffineOpen W → (f.app W).hom.FaithfullyFlat)
    (hN : ((pullback f).obj N).IsInvertible) : N.IsInvertible := by
  refine isInvertible_of_isGenerator fun y => ?_
  obtain ⟨W, hW, hyW, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  let U := f ⁻¹ᵁ W
  let := (f.app W).hom.toAlgebra
  have : Module.FaithfullyFlat Γ(Y, W) Γ(X, U) := hf W hW
  let : Module Γ(Y, W) Γ((pullback f).obj N, U) := Module.compHom _ (f.app W).hom
  have : IsScalarTower Γ(Y, W) Γ(X, U) Γ((pullback f).obj N, U) :=
    .of_algebraMap_smul fun _ _ => rfl
  have hbc := isBaseChangeMap_pullbackSection f N hW (hW.preimage f) (V := U) le_rfl
  rw [← Scheme.Hom.app_eq_appLE] at hbc
  let p : Γ(N, W) →ₗ[Γ(Y, W)] Γ((pullback f).obj N, U) :=
    { toFun := pullbackSectionHom f N le_rfl
      map_add' := map_add _
      map_smul' := hbc.map_smul }
  have := hN.invertible_sections (hW.preimage f)
  have : Module.Invertible Γ(X, U) (Γ(X, U) ⊗[Γ(Y, W)] Γ(N, W)) :=
    .congr (hbc.isBaseChange rfl p fun _ => rfl).equiv.symm
  obtain ⟨⟨φ, t⟩, hφt⟩ : ∃ q : Module.Dual Γ(Y, W) Γ(N, W) × Γ(N, W),
      q.1 q.2 ∉ (hW.primeIdealOf ⟨y, hyW⟩).asIdeal := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    refine (hW.primeIdealOf ⟨y, hyW⟩).2.ne_top (top_le_iff.1 ?_)
    rw [← Module.Invertible.span_dual_apply_eq_top_of_faithfullyFlat Γ(Y, W) Γ(X, U) Γ(N, W)]
    exact Ideal.span_le.2 (by rintro _ ⟨q, rfl⟩; exact hne q)
  let g := φ t
  have hDW : Y.basicOpen g ≤ W := Y.basicOpen_le g
  refine ⟨Y.basicOpen g, (mem_basicOpen_iff_notMem_primeIdealOf hW ⟨y, hyW⟩ g).2 hφt,
    N.res hDW t, isGenerator_of_isAffineOpen fun V hV hVa => ?_⟩
  rw [res_res]
  let hle : V ≤ W := hV.trans hDW
  let res := Y.presheaf.map (homOfLE hle).op
  have hu : IsUnit (res g) := by
    rw [show res g = (Y.presheaf.map (homOfLE hDW).op ≫ Y.presheaf.map (homOfLE hV).op) g by
      rw [← Functor.map_comp]
      rfl]
    exact (RingedSpace.isUnit_res_basicOpen Y.toRingedSpace g).map
      (Y.presheaf.map (homOfLE hV).op).hom
  have hres := isBaseChangeMap_res N hW hVa hle
  obtain ⟨F, hF, -⟩ := hres.existsUnique Γ(Y, V)
    (res.hom.toAddMonoidHom.comp φ.toAddMonoidHom) fun r x => by simp [res]
  have hFt : F (N.res hle t) = res g := hF t
  refine ⟨fun a b hab => hu.mul_left_injective ?_, fun x => ?_⟩
  · simpa [Modules.map_smul, hFt] using congrArg F hab
  · let ψ : Γ(N, V) →ₗ[Γ(Y, V)] Γ(N, V) :=
      (LinearMap.toSpanSingleton Γ(Y, V) Γ(N, V) (N.res hle t)).comp F
    have hψ : ψ = res g • LinearMap.id := hres.hom_ext fun z => by
      simp only [ψ, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply,
        LinearMap.id_apply]
      refine (congrArg (· • N.res hle t) (hF z)).trans ?_
      refine (res_smul hle (φ z) t).symm.trans ((congrArg (N.res hle) ?_).trans (res_smul hle g z))
      exact Module.Invertible.apply_smul_comm_of_faithfullyFlat Γ(Y, W) Γ(X, U) Γ(N, W) φ z t
    obtain ⟨v, hv⟩ := hu
    refine ⟨(v⁻¹ : Γ(Y, V)ˣ) * F x, ?_⟩
    have hx : F x • N.res hle t = res g • x := LinearMap.congr_fun hψ x
    simp only [mul_smul, hx, ← hv, smul_smul, Units.inv_mul, one_smul]

variable {G : Type*} [Group G] [Finite G] {σ : G →* Aut X} {q : X ⟶ Y}
  (hq : IsInvariantQuotient σ q) (hσ : IsFreeAction σ) {M : X.Modules}
  {φ : ∀ g : G, (pullback (σ g).hom).obj M ≅ M} (hφ : IsLinearisation σ φ)

include hσ hφ

/-- The invariant module of a linearised invertible module is invertible. -/
theorem isInvertible_invariants (hM : M.IsInvertible) :
    (invariants hq.comp_eq φ).IsInvertible := by
  have := hM.isQuasicoherent
  have := hq.isAffineHom
  have := isQuasicoherent_invariants hq.comp_eq φ
  have := isIso_pullbackInvariantsMap hq hσ hφ
  refine isInvertible_of_isInvertible_pullback q _ (fun W hW => ?_) fun x => ?_
  · let := (hq.isStableOpen W).sectionsAction
    let := (q.app W).hom.toAlgebra
    obtain ⟨_, _, _⟩ := hq.isInvariant_app W
    exact Algebra.IsInvariant.faithfullyFlat_of_free Γ(Y, W)
      (hσ.span_smul_sub_eq_top (hq.isStableOpen W) (hW.preimage q))
  · obtain ⟨U, hxU, ⟨e⟩⟩ := hM x
    exact ⟨U, hxU, ⟨(Modules.restrictFunctor U.ι).mapIso
      (asIso (pullbackInvariantsMap hq.comp_eq φ)) ≪≫ e⟩⟩

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
