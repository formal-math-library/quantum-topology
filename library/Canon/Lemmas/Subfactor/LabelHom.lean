import Canon.Lemmas.Subfactor.InclusionFrobenius
import Canon.Lemmas.Subfactor.BimoduleInvertible
import Canon.Lemmas.Algebra.SimpleFamilyCount
import Canon.Lemmas.Subfactor.TensorPowerRank

/-!
# Maps out of `T ⊗_N M` and the principal graphs

Let `N` be a subalgebra of a complex algebra `M` with a map `E : M → N` of bimodules over `N`
and a finite dual basis of `M` over `N`, as for a subfactor of finite index, and let `P` be a
subalgebra of `M` (`P = N` for the principal graph, `P = M` for the dual principal graph). If a
pointed graph `Γ` is labelled by the irreducible sub-bimodules over `P` and `N` and over `P` and
`M` of the tensor powers of `M` over `N`, and these tensor powers are semisimple, then for two
vertices `v`, `v'` labelled by bimodules `T`, `T'` over `P` and `N`

`dim Hom (T ⊗_N M, T') = ∑ w, Γ.adj v w * Γ.adj v' w`

(`Subfactor.finrank_hom_tensor_inclusionBimodule`): the fusion of `T` with the bimodule `M` over
`N` is read off from the paths of length two in the graph.

The proof: `T ⊗_N M = (T ⊗_N M) ⊗_M M`, Frobenius reciprocity turns the maps into maps of
bimodules over `P` and `M` from `T ⊗_N M` to `T' ⊗_N M`, the bimodule `T ⊗_N M` embeds in a
tensor power and is a direct sum of labels, and the multiplicity of a label `R` in it is the
number of edges between `R` and `T`, again by Frobenius reciprocity.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

open TensorPowerSucc

section Induce

variable {P : Subalgebra ℂ M} (T : SubBimodule N P N)

/-- The inclusion of a sub-bimodule of a tensor power, as a morphism of bimodules. -/
noncomputable def SubBimodule.incl : T.obj ⟶ bimod N P N T.1.natPred :=
  ModuleCat.ofHom T.2.subtype

/-- The map `T ⊗_N M → M ⊗_N ⋯ ⊗_N M`, `[y ⊗ x] ↦ [y ⊗ x]`, from the bimodule induced by a
sub-bimodule `T` of a tensor power to the tensor power with one more factor. -/
noncomputable def SubBimodule.induceHom :
    bimodTensor T.obj (topRightBimod N) ⟶ bimod N P ⊤ (T.1.natPred + 1) :=
  bimodTensor.map T.incl (𝟙 (topRightBimod N)) ≫ (snocIso N P T.1.natPred).hom

/-- If the tensor power is a semisimple bimodule over `P` and `N`, the map from `T ⊗_N M` to
the tensor power with one more factor is injective. -/
theorem SubBimodule.induceHom_injective
    [IsSemisimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N T.1.natPred)] :
    Function.Injective T.induceHom.hom := by
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property (R := ↥P ⊗[ℂ] (↥N)ᵐᵒᵖ)
    (M := TensorPowerSucc N T.1.natPred) (N := ↥T.2) (P := ↥T.2) T.2.subtype
    T.2.injective_subtype LinearMap.id
  let ρ : bimod N P N T.1.natPred ⟶ T.obj := ModuleCat.ofHom r
  have h0 : T.incl ≫ ρ = 𝟙 _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact LinearMap.congr_fun hr x
  have h1 : bimodTensor.map T.incl (𝟙 (topRightBimod N)) ≫
      bimodTensor.map ρ (𝟙 (topRightBimod N)) = 𝟙 _ := by
    rw [bimodTensor.map_comp, Category.comp_id, h0, bimodTensor.map_id]
  intro s t hst
  have h2 : (bimodTensor.map T.incl (𝟙 (topRightBimod N))).hom s =
      (bimodTensor.map T.incl (𝟙 (topRightBimod N))).hom t :=
    (snocIso N P T.1.natPred).toLinearEquiv.injective hst
  have h3 := congrArg (bimodTensor.map ρ (𝟙 (topRightBimod N))).hom h2
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, h1] at h3
  exact h3

/-- If the tensor powers are semisimple and finitely generated bimodules, the bimodule
`T ⊗_N M` induced by a sub-bimodule `T` of a tensor power is a finite direct sum of simple
sub-bimodules of the tensor power with one more factor. -/
theorem SubBimodule.exists_simple_decomposition_induce
    [IsSemisimpleModule (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N T.1.natPred)]
    [IsSemisimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc N (T.1.natPred + 1))]
    [Module.Finite (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N (T.1.natPred + 1))] :
    ∃ (m : ℕ) (S : Fin m → SubBimodule N P ⊤)
      (_ : (bimodTensor T.obj (topRightBimod N) : Type u)
        ≃ₗ[↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] Π₀ i, ((S i).obj : Type u)),
      ∀ i, IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (S i).2 := by
  let f : (bimodTensor T.obj (topRightBimod N) : Type u)
      →ₗ[↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] TensorPowerSucc N (T.1.natPred + 1) :=
    T.induceHom.hom
  obtain ⟨m, S, e, hS⟩ := exists_simple_decomposition_submodule (LinearMap.range f)
  exact ⟨m, fun i => ⟨(T.1.natPred + 1).succPNat, S i⟩,
    (LinearEquiv.ofInjective f T.induceHom_injective).trans e, hS⟩

end Induce

section Schur

variable {P Q : Subalgebra ℂ M}

/-- The endomorphisms of a simple sub-bimodule of a tensor power are the scalars, as morphisms
in the category of bimodules. -/
theorem SubBimodule.exists_eq_smul_id (h : IsSchurSemisimple N P Q) (R : SubBimodule N P Q)
    (hR : IsSimpleModule (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) R.2) (f : R.obj ⟶ R.obj) :
    ∃ c : ℂ, f = c • 𝟙 R.obj := by
  obtain ⟨c, hc⟩ := (h R.1.natPred).2.2 R.2 hR f.hom
  have h : ∀ y : ↥R.2, c • y = algebraMap ℂ (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) c • y := fun y =>
    (algebraMap_smul (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) c y).symm
  exact ⟨c, ModuleCat.hom_ext (LinearMap.ext fun x => (LinearMap.congr_fun hc x).trans (h x))⟩

end Schur

section Count

variable {P : Subalgebra ℂ M} {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

include hEN hEl hEr hb hbs in
/-- The multiplicity of a sub-bimodule `R` over `P` and `M` in the bimodule `T ⊗_N M` induced by
a sub-bimodule `T` over `P` and `N` is the number of edges between `R` and `T`: the dimension of
the space of maps of bimodules over `P` and `N` from `R` to `T`. -/
theorem finrank_hom_induce (R : SubBimodule N P ⊤) (T : SubBimodule N P N) :
    Module.finrank ℂ (R.obj ⟶ bimodTensor T.obj (topRightBimod N)) =
      Label.edges (Sum.inr R) (Sum.inl T) := by
  obtain ⟨e⟩ := nonempty_coinduceEquiv (P := P) hEN hEl hEr b bs hb hbs R.obj T.obj
  exact ((restrictRightHomEquiv R T).trans e).finrank_eq.symm

include hEN hEl hEr hb hbs in
/-- The maps of bimodules from `T ⊗_N M` to `T'`, where `M` is the bimodule over `N`, correspond
to the maps of bimodules over `P` and `M` from `T ⊗_N M` to `T' ⊗_N M`. -/
theorem finrank_hom_tensor_inclusionBimodule_eq (T T' : ModuleCat.{u} (↥P ⊗[ℂ] (↥N)ᵐᵒᵖ)) :
    Module.finrank ℂ (bimodTensor T (inclusionBimodule N).toModuleCat ⟶ T') =
      Module.finrank ℂ (bimodTensor T (topRightBimod N) ⟶ bimodTensor T' (topRightBimod N)) := by
  obtain ⟨frob⟩ := nonempty_frobeniusEquiv (P := P) hEN hEl hEr b bs hb hbs
    (bimodTensor T (topRightBimod N)) T'
  have i : bimodTensor T (inclusionBimodule N).toModuleCat ≅
      bimodTensor (bimodTensor T (topRightBimod N)) (topLeftBimod N) :=
    bimodTensor.mapIso (Iso.refl T) (topRightTensorTopLeftIso N).symm ≪≫
      (bimodTensor.assocIso T (topRightBimod N) (topLeftBimod N)).symm
  exact ((Linear.homCongr ℂ i (Iso.refl T')).trans frob).finrank_eq

variable (hPN : IsSchurSemisimple N P N) (hPM : IsSchurSemisimple N P ⊤)
  {V : Type*} [Fintype V] {Γ : PointedGraph V} {X : V → Label N P} (hX : IsLabelling N P Γ X)

include hEN hEl hEr hb hbs hPN hPM hX in
/-- **Maps out of `T ⊗_N M` are counted by the graph.** Let `N` be a subalgebra of `M` with a
map `E : M → N` of bimodules over `N` and a dual basis of `M` over `N`, let the tensor powers of
`M` over `N` be semisimple as bimodules over `P` and `N` and over `P` and `M`, with scalar
endomorphisms on the simple sub-bimodules, and let `X` label the vertices of the graph `Γ` by
the irreducible sub-bimodules over `P` and `N` and over `P` and `M`. If the vertices `v` and `v'`
are labelled by the bimodules `T` and `T'` over `P` and `N`, then the dimension of the space of
maps of bimodules from `T ⊗_N M` to `T'` is the number of paths of length two from `v` to `v'`
in `Γ`: the sum over the vertices `w` of the products of the numbers of edges. -/
theorem finrank_hom_tensor_inclusionBimodule {v v' : V} {T T' : SubBimodule N P N}
    (hv : X v = Sum.inl T) (hv' : X v' = Sum.inl T') :
    Module.finrank ℂ (bimodTensor T.obj (inclusionBimodule N).toModuleCat ⟶ T'.obj) =
      ∑ w, Γ.adj v w * Γ.adj v' w := by
  classical
  obtain ⟨hirr, hinj, hsurj, hadj⟩ := hX
  rw [finrank_hom_tensor_inclusionBimodule_eq hEN hEl hEr b bs hb hbs T.obj T'.obj]
  have := (hPN T.1.natPred).1
  have := (hPN T'.1.natPred).1
  have := (hPM (T.1.natPred + 1)).1
  have := (hPM (T.1.natPred + 1)).2.1
  have := (hPM (T'.1.natPred + 1)).1
  have := (hPM (T'.1.natPred + 1)).2.1
  obtain ⟨m, S, e, hS⟩ := T.exists_simple_decomposition_induce
  obtain ⟨m', S', e', hS'⟩ := T'.exists_simple_decomposition_induce
  let J := {w : V // ∃ R, X w = Sum.inr R}
  choose R hR using fun j : J => j.2
  have hLsimple : ∀ j : J, IsSimpleModule (↥P ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (R j).2 :=
    fun j => by
      have h := hirr j.1
      rw [hR j] at h
      exact h
  rw [Canon.finrank_hom_eq_sum_of_simple_decomposition (K := ℂ) (S := fun i => (S i).obj) e hS
    (S' := fun i => (S' i).obj) e' hS' (fun j : J => (R j).obj) hLsimple
    (fun j f => SubBimodule.exists_eq_smul_id hPM (R j) (hLsimple j) f)
    (fun j j' ⟨g⟩ => Subtype.ext (hinj j.1 j'.1 (by
      rw [hR j, hR j']
      exact ⟨g.toLinearEquiv⟩)))
    (fun i => by
      obtain ⟨w, hw⟩ := hsurj (Sum.inr (S i)) (hS i)
      rcases hXw : X w with T₀ | R₀
      · rw [hXw] at hw
        exact hw.elim
      · rw [hXw] at hw
        obtain ⟨g⟩ := hw
        have h : R ⟨w, R₀, hXw⟩ = R₀ := Sum.inr_injective ((hR ⟨w, R₀, hXw⟩).symm.trans hXw)
        refine ⟨⟨w, R₀, hXw⟩, ?_⟩
        show Nonempty ((S i).obj ≅ (R ⟨w, R₀, hXw⟩).obj)
        rw [h]
        exact ⟨g.toModuleIso⟩)]
  have hterm : ∀ (j : J) (u : V) (T₀ : SubBimodule N P N), X u = Sum.inl T₀ →
      Module.finrank ℂ ((R j).obj ⟶ bimodTensor T₀.obj (topRightBimod N)) = Γ.adj u j.1 :=
    fun j u T₀ hu => by
      rw [finrank_hom_induce hEN hEl hEr b bs hb hbs, hadj u j.1, hu, hR j]
      rfl
  rw [Finset.sum_congr rfl fun j _ => by rw [hterm j v T hv, hterm j v' T' hv']]
  rw [← Finset.sum_subtype (Finset.univ.filter fun w => ∃ R, X w = Sum.inr R) (by simp)
    fun w => Γ.adj v w * Γ.adj v' w]
  refine Finset.sum_filter_of_ne fun w _ hw => ?_
  by_contra hcon
  apply hw
  rcases hXw : X w with T₀ | R₀
  · rw [hadj v w, hv, hXw]
    exact Nat.zero_mul _
  · exact (hcon ⟨R₀, hXw⟩).elim

end Count

end Subfactor
