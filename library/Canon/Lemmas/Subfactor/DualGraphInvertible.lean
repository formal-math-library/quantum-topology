import Canon.Lemmas.Subfactor.DualGraphBase
import Canon.Lemmas.Subfactor.BimoduleInvertible
import Canon.Lemmas.Subfactor.BimoduleTensorCons
import Canon.Lemmas.Subfactor.TopBimodule
import Canon.Lemmas.Algebra.SimpleOfEnd

/-!
# Invertible bimodules and the dual principal graph

For a subalgebra `N` of a complex algebra `M` whose tensor powers are semisimple bimodules, this
file studies an invertible `N`-`N` bimodule `α` through the `M`-`N` bimodule `M ⊗_N α`, which is
the label of a vertex of the dual principal graph.

## Main results

* `Subfactor.SubBimodule.finrank_end_obj_eq_one`: a simple sub-bimodule with scalar endomorphisms
  has, as an object, a one-dimensional space of endomorphisms.
* `Subfactor.exists_injective_topLeft_tensor`: `M ⊗_N α` embeds in a tensor power when `α` does.
* `Subfactor.IsLabelling.exists_label_iso_of_injective`: a bimodule with scalar endomorphisms
  that embeds in a tensor power is isomorphic to the label of a vertex.
* `Subfactor.nonempty_iso_inclusionBimodule_tensor_of_dualGraph`: an invertible bimodule `α`
  that commutes with `M` satisfies `M ⊗_N α ≅ M`, when the vertex next to the base of the dual
  principal graph is determined by the number of paths of length two that return to it.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe u v

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- A simple sub-bimodule of a tensor power whose endomorphisms are the scalars has, as an
object of the category of bimodules, a space of endomorphisms of dimension one. -/
theorem SubBimodule.finrank_end_obj_eq_one {P Q : Subalgebra ℂ M} (T : SubBimodule N P Q)
    (hT : IsSimpleModule (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) ↥T.2)
    (hsch : ∀ f : ↥T.2 →ₗ[↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ] ↥T.2, ∃ z : ℂ, f = z • LinearMap.id) :
    Module.finrank ℂ (T.obj ⟶ T.obj) = 1 := by
  have hT' : IsSimpleModule (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) ↑T.obj := hT
  rw [(ModuleCat.homLinearEquiv (S := ℂ) (M := T.obj) (N := T.obj)).finrank_eq]
  refine Canon.finrank_linearMap_to_simple_of_linearEquiv (K := ℂ) (LinearEquiv.refl _ _)
    fun f => ?_
  obtain ⟨z, hz⟩ := hsch f
  refine ⟨z, LinearMap.ext fun x => ?_⟩
  have h1 := congrArg (fun g : ↥T.2 →ₗ[↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ] ↥T.2 => g x) hz
  refine h1.trans ?_
  exact (algebraMap_smul (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) z (show ↥T.2 from x)).symm

/-- A sub-bimodule of a semisimple tensor power is a retract of the tensor power. -/
theorem SubBimodule.exists_retract {P Q : Subalgebra ℂ M} (T : SubBimodule N P Q)
    (hss : IsSemisimpleModule (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N T.1.natPred)) :
    ∃ (ι : T.obj ⟶ TensorPowerSucc.bimod N P Q T.1.natPred)
      (r : TensorPowerSucc.bimod N P Q T.1.natPred ⟶ T.obj), ι ≫ r = 𝟙 T.obj := by
  obtain ⟨C, hC⟩ := exists_isCompl T.2
  refine ⟨ModuleCat.ofHom T.2.subtype, ModuleCat.ofHom (T.2.projectionOnto C hC), ?_⟩
  ext x
  exact Submodule.projectionOnto_apply_left hC x

open bimodTensor in
/-- For an `N`-`N` sub-bimodule `T` of a tensor power that is a semisimple bimodule, and a
bimodule `α` isomorphic to it, the `M`-`N` bimodule `M ⊗_N α` embeds in a tensor power. -/
theorem exists_injective_topLeft_tensor (T : SubBimodule N N N)
    (hss : IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N T.1.natPred))
    (α : ModuleCat.{u} (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)) (eT : α ≅ T.obj) :
    ∃ j : bimodTensor (topLeftBimod N) α ⟶ TensorPowerSucc.bimod N ⊤ N (T.1.natPred + 1),
      Function.Injective j.hom := by
  obtain ⟨ι, r, hιr⟩ := T.exists_retract hss
  have h1 : map (𝟙 (topLeftBimod N)) (eT.hom ≫ ι) ≫ map (𝟙 (topLeftBimod N)) (r ≫ eT.inv) =
      𝟙 _ := by
    rw [bimodTensor.map_comp (𝟙 (topLeftBimod N)) (eT.hom ≫ ι) (𝟙 (topLeftBimod N)) (r ≫ eT.inv),
      Category.id_comp, Category.assoc, reassoc_of% hιr, Iso.hom_inv_id,
      bimodTensor.map_id (topLeftBimod N) α]
  have h2 : IsSplitMono (map (𝟙 (topLeftBimod N)) (eT.hom ≫ ι)) := IsSplitMono.mk' ⟨_, h1⟩
  refine ⟨map (𝟙 (topLeftBimod N)) (eT.hom ≫ ι) ≫
    (TensorPowerSucc.topConsIso N N T.1.natPred).hom, ?_⟩
  exact (ModuleCat.mono_iff_injective _).1 inferInstance

/-- A `P`-`N` bimodule with scalar endomorphisms that embeds in a tensor power is isomorphic to
the label of a vertex, when the tensor powers are semisimple `P`-`N` bimodules. -/
theorem IsLabelling.exists_label_iso_of_injective {V : Type v} {P : Subalgebra ℂ M}
    {Γ : PointedGraph V} {X : V → Label N P} (hPN : TensorPowerSucc.IsSchurSemisimple N P N)
    (hX : IsLabelling N P Γ X) (Y : ModuleCat.{u} (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ))
    (hY : Module.finrank ℂ (Y ⟶ Y) = 1) {k : ℕ} (j : Y ⟶ TensorPowerSucc.bimod N P N k)
    (hj : Function.Injective j.hom) :
    ∃ (x : V) (T : SubBimodule N P N), X x = Sum.inl T ∧ Nonempty (T.obj ≅ Y) := by
  obtain ⟨-, -, hsurj, -⟩ := hX
  obtain ⟨hss, -, -⟩ := hPN k
  have hYss : IsSemisimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) ↑Y :=
    @IsSemisimpleModule.of_injective (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) _ _ _ _ _ _ _ hss j.hom hj
  have hYs : IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) ↑Y :=
    Canon.isSimpleModule_of_finrank_end_eq_one (K := ℂ) (by
      rw [← (ModuleCat.homLinearEquiv (S := ℂ) (M := Y) (N := Y)).finrank_eq]
      exact hY)
  let W : Submodule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N k.succPNat) := LinearMap.range j.hom
  let eW : ↑Y ≃ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥W := LinearEquiv.ofInjective j.hom hj
  have hWs : IsSimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥W := IsSimpleModule.congr eW.symm
  obtain ⟨x, hx⟩ := hsurj (Sum.inl ⟨k.succPNat, W⟩) hWs
  rcases hXx : X x with T | T
  · rw [hXx] at hx
    obtain ⟨g⟩ : Nonempty (↥W ≃ₗ[↥P ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T.2) := hx
    exact ⟨x, T, hXx, ⟨show T.obj ≅ ModuleCat.of _ ↑Y from (g.symm.trans eW.symm).toModuleIso⟩⟩
  · rw [hXx] at hx
    exact hx.elim

open bimodTensor in
/-- **An invertible bimodule that commutes with `M` is absorbed by `M`**, from the dual principal
graph. Let the tensor powers of `M` over `N` be semisimple `N`-`N` and `M`-`N` bimodules with
scalar endomorphisms on the simple ones, and let `Γ` be the dual principal graph, labelled by
`X`. Suppose that the base vertex has a single neighbour `v₁`, joined to it by a single edge, that
`v₁` is the only vertex `x` labelled by an `M`-`N` bimodule with
`∑ w, Γ.adj x w ^ 2 = ∑ w, Γ.adj v₁ w ^ 2`, and that these sums are the dimensions of the spaces
of maps `T ⊗_N M ⟶ T` for the labels `T`. Then every `N`-`N` bimodule `α` that is isomorphic to a
sub-bimodule of a tensor power, has an inverse `β` for the tensor product over `N` and commutes
with the bimodule `M`, `α ⊗_N M ≅ M ⊗_N α`, satisfies `M ⊗_N α ≅ M`.

The `M`-`N` bimodule `M` is the label of `v₁`. The `M`-`N` bimodule `M ⊗_N α` has scalar
endomorphisms and embeds in a tensor power, so it is the label of a vertex `x`; the maps
`(M ⊗_N α) ⊗_N M ⟶ M ⊗_N α` correspond to the maps `M ⊗_N M ⟶ M`, so `x = v₁` and
`M ⊗_N α ≅ M` as `M`-`N` bimodules, hence as `N`-`N` bimodules. -/
theorem nonempty_iso_inclusionBimodule_tensor_of_dualGraph {V : Type v} [Fintype V]
    {Γ : PointedGraph V} {X : V → Label N ⊤}
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hMN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hX : IsLabelling N ⊤ Γ X) (hbase : (X Γ.base).Iso (Sum.inr (unitSubBimodule N ⊤ ⊤)))
    (v₁ : V) (hv₁ : Γ.adj Γ.base v₁ = 1) (hadj : ∀ w, Γ.adj Γ.base w ≠ 0 → w = v₁)
    (huniq : ∀ (x : V) (T : SubBimodule N ⊤ N), X x = Sum.inl T →
      ∑ w, Γ.adj x w * Γ.adj x w = ∑ w, Γ.adj v₁ w * Γ.adj v₁ w → x = v₁)
    (huni : ∀ (x : V) (T : SubBimodule N ⊤ N), X x = Sum.inl T →
      Module.finrank ℂ (bimodTensor T.obj (inclusionBimodule N).toModuleCat ⟶ T.obj) =
        ∑ w, Γ.adj x w * Γ.adj x w)
    (T : SubBimodule N N N) (α β : ModuleCat.{u} (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ))
    (eT : α ≅ T.obj)
    (e₁ : bimodTensor α β ≅ regularBimod ℂ ↥N) (e₂ : bimodTensor β α ≅ regularBimod ℂ ↥N)
    (e₃ : bimodTensor α (inclusionBimodule N).toModuleCat ≅
      bimodTensor (inclusionBimodule N).toModuleCat α) :
    Nonempty (bimodTensor (inclusionBimodule N).toModuleCat α ≅
      (inclusionBimodule N).toModuleCat) := by
  -- the `M`-`N` bimodule `M` is the label of `v₁`
  obtain ⟨T₁, hT₁, ⟨f₁⟩⟩ := hX.exists_label_linearEquiv_of_adj_base hMN hbase v₁ hv₁ hadj
  have eXb : T₁.obj ≅ topLeftBimod N :=
    (show T₁.obj ≅ TensorPowerSucc.bimod N ⊤ N 0 from f₁.toModuleIso) ≪≫
      (topLeftBimodIso N).symm
  have hT₁s : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥T₁.2 := by
    have h := hX.1 v₁
    rw [hT₁] at h
    exact h
  have hEnd₁ : Module.finrank ℂ (T₁.obj ⟶ T₁.obj) = 1 :=
    SubBimodule.finrank_end_obj_eq_one T₁ hT₁s ((hMN T₁.1.natPred).2.2 T₁.2 hT₁s)
  -- the bimodule `M ⊗_N α` has scalar endomorphisms, so it is the label of a vertex `x`
  have hEndY : Module.finrank ℂ
      (bimodTensor (topLeftBimod N) α ⟶ bimodTensor (topLeftBimod N) α) = 1 := by
    rw [← (tensorRightEquiv e₁ e₂ (topLeftBimod N) (topLeftBimod N)).finrank_eq,
      ← (Linear.homCongr ℂ eXb eXb).finrank_eq]
    exact hEnd₁
  obtain ⟨j, hj⟩ := exists_injective_topLeft_tensor T (hNN T.1.natPred).1 α eT
  obtain ⟨x, T', hx, ⟨eY⟩⟩ := hX.exists_label_iso_of_injective hMN _ hEndY j hj
  -- the vertex `x` is `v₁`
  have h3 : Module.finrank ℂ (bimodTensor T'.obj (inclusionBimodule N).toModuleCat ⟶ T'.obj) =
      Module.finrank ℂ (bimodTensor T₁.obj (inclusionBimodule N).toModuleCat ⟶ T₁.obj) :=
    ((Linear.homCongr ℂ (mapIso eY (Iso.refl (inclusionBimodule N).toModuleCat)) eY).trans
      ((homTensorCommEquiv e₁ e₂ e₃ (topLeftBimod N)).trans
        (Linear.homCongr ℂ (mapIso eXb (Iso.refl (inclusionBimodule N).toModuleCat))
          eXb).symm)).finrank_eq
  have hxv : x = v₁ := huniq x T' hx (by rw [← huni x T' hx, ← huni v₁ T₁ hT₁, h3])
  subst hxv
  rw [hT₁] at hx
  cases Sum.inl.inj hx
  -- restrict the left action to `N`
  exact ⟨mapIso (topRightTensorTopLeftIso N).symm (Iso.refl α) ≪≫
    assocIso (topRightBimod N) (topLeftBimod N) α ≪≫
    mapIso (Iso.refl (topRightBimod N)) (eY.symm ≪≫ eXb) ≪≫ topRightTensorTopLeftIso N⟩

end Subfactor
