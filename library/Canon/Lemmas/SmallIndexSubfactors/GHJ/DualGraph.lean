import Canon.Lemmas.SmallIndexSubfactors.GHJ.PrincipalGraph
import Canon.Lemmas.Subfactor.HaagerupRecognition
import Canon.Lemmas.Subfactor.TopInduction

/-!
# The graph 3311 as a dual principal graph

Inducing the six even bimodules of the subfactor of index `3 + √3` to bimodules over `M` and `N`
gives three simple bimodules, those of the vertices `0`, `2` and `10` of `A₁₁`. Their numbers of
maps after tensoring with `M` are those of the paths of length two between the vertices `1`,
`3`, `5` of 3311, so 3311 is the dual principal graph as well.

## Main statement

* `SmallIndexSubfactors.GHJ.isDualPrincipalGraph_ghj3311`.
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module ModuleCat.Algebra
  Subfactor

universe u

namespace SmallIndexSubfactors

namespace GHJ

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  {K' : ObjectProperty (BimodCatB ℂ ↥N)} {T : Fin 6 → BimodCatB ℂ ↥N}

/-- The three of the six bimodules that induce simple bimodules over `M` and `N`. -/
def inducedIndex : Fin 3 → Fin 6 :=
  ![0, 1, 5]

/-- The vertices of 3311 at the three induced bimodules. -/
def dualVertex : Fin 3 → OddVertex :=
  ![⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]

/-- The multiplicities of the three induced bimodules in `M ⊗ T i ⊗ M`. -/
def inducedTable (i j : Fin 3) : ℕ :=
  ∑ c, evenTable (inducedIndex i) c * evenTable c (inducedIndex j)

/-- The induced products with `M` are sums of the three induced bimodules. -/
theorem sum_evenTable_eq_sum_sq : ∀ i : Fin 3,
    ∑ c, evenTable (inducedIndex i) c * ∑ c', evenTable (inducedIndex i) c' * evenTable c' c =
      ∑ x, (∑ c, evenTable (inducedIndex i) c * evenTable c (inducedIndex x)) ^ 2 := by
  decide +kernel

/-- The table of the three is that of the paths of length two at the odd vertices. -/
theorem inducedTable_eq : ∀ i j : Fin 3,
    inducedTable i j = ∑ x, PointedGraph.ghj3311.adj (dualVertex i).1 x *
      PointedGraph.ghj3311.adj (dualVertex j).1 x := by
  decide +kernel

omit [Fintype ι] in
/-- Morphisms between induced bimodules of the six. -/
theorem finrank_inductionTop_six (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) (a a' : Fin 6) :
    finrank ℂ ((inductionTop N).obj (T a) ⟶ (inductionTop N).obj (T a')) = evenTable a a' := by
  rw [finrank_inductionTop_hom, ← hK'.finrank_tensorLeft (hT.prop a) (hT.prop a'), hT.left]

omit [Fintype ι] in
/-- Morphisms from the induced product with `M` into an induced bimodule. -/
theorem finrank_inductionTop_tensor (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) (a a' : Fin 6) :
    finrank ℂ ((inductionTop N).obj (T a ⊗ inclusionBimodule N) ⟶ (inductionTop N).obj (T a')) =
      ∑ c, evenTable a c * evenTable c a' := by
  rw [finrank_inductionTop_hom,
    (hT.right a).2 _ (hK'.prop_tensor hK'.prop_gen (hT.prop a'))]
  exact Finset.sum_congr rfl fun c _ => by
    rw [← hK'.finrank_tensorLeft (hT.prop c) (hT.prop a'), hT.left]

omit [Fintype ι] in
/-- Morphisms from an induced bimodule into the induced product with `M`. -/
theorem finrank_inductionTop_hom_tensor (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) (a a' : Fin 6) :
    finrank ℂ ((inductionTop N).obj (T a') ⟶ (inductionTop N).obj (T a ⊗ inclusionBimodule N)) =
      ∑ c, evenTable a c * evenTable c a' := by
  have hG := hK'.prop_gen
  have ha : K' (T a ⊗ inclusionBimodule N) := hK'.prop_tensor (hT.prop a) hG
  rw [finrank_inductionTop_hom, ← hK'.finrank_tensorLeft (hT.prop a') ha,
    hK'.finrank_comm (hK'.prop_tensor hG (hT.prop a')) ha, ← finrank_inductionTop_hom,
    finrank_inductionTop_tensor hK' hT]

omit [Fintype ι] in
/-- The endomorphisms of the induced product with `M`. -/
theorem finrank_end_inductionTop_tensor (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) (a : Fin 6) :
    finrank ℂ ((inductionTop N).obj (T a ⊗ inclusionBimodule N) ⟶
        (inductionTop N).obj (T a ⊗ inclusionBimodule N)) =
      ∑ c, evenTable a c * ∑ c', evenTable a c' * evenTable c' c := by
  have ha : K' (T a ⊗ inclusionBimodule N) := hK'.prop_tensor (hT.prop a) hK'.prop_gen
  rw [finrank_inductionTop_hom, (hT.right a).2 _ (hK'.prop_tensor hK'.prop_gen ha)]
  exact Finset.sum_congr rfl fun c _ => by
    rw [← finrank_inductionTop_hom, finrank_inductionTop_hom_tensor hK' hT]

include hEN hEl hEr hb hbs

/-- **The dual principal graph 3311 from three bimodules over `M` and `N`.** -/
theorem isDualPrincipalGraph_ghj3311_of_three
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hZ : ∀ z : M, (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • 1)
    (A : OddVertex → SubBimodule N ⊤ N)
    (hA : ∀ w, IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (A w).2)
    (hAinj : ∀ w w', Nonempty (↥(A w).2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A w').2) →
      w = w')
    (g : ↥(A ⟨1, by decide⟩).2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPower N 1)
    (hstep : ∀ w (R : SubBimodule N ⊤ N),
      IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) R.2 →
      (∃ f : bimodTensor (A w).obj (inclusionBimodule N).toModuleCat ⟶ R.obj, f ≠ 0) →
      ∃ w', Nonempty (↥R.2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A w').2))
    (hgram : ∀ w w',
      Module.finrank ℂ (bimodTensor (A w).obj (inclusionBimodule N).toModuleCat ⟶ (A w').obj) =
        ∑ x, PointedGraph.ghj3311.adj w.1 x * PointedGraph.ghj3311.adj w'.1 x) :
    IsDualPrincipalGraph N PointedGraph.ghj3311 := by
  have hs1 : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1) :=
    haveI := hA ⟨1, of_decide_eq_true rfl⟩
    IsSimpleModule.congr (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (M := TensorPower N 1)
      (N := ↥(A ⟨1, of_decide_eq_true rfl⟩).2) g.symm
  have hnt : Nontrivial M := by
    have : Nontrivial (TensorPowerSucc N 0) :=
      IsSimpleModule.nontrivial (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1)
    exact (TensorPowerSucc.zeroEquiv N).symm.toEquiv.nontrivial
  have := (hTT 0).1
  refine Exists.elim (exists_isLabelling_of_even hEN hEl hEr b bs hb hbs hTN hTT
    PointedGraph.ghj3311 (fun w => w ∈ ({1, 3, 5} : Finset (Fin 9))) A hA hAinj ?_ hstep hgram
    ghj3311_bipartite_odd ghj3311_rigid_odd) ?_
  · rintro ⟨k, S⟩ (hk : k = 1) hS
    subst hk
    refine ⟨⟨1, by decide⟩, ?_⟩
    have hS' : S = ⊤ := by
      rcases hs1.toIsSimpleOrder.eq_bot_or_eq_top S with h | h
      · exfalso
        subst h
        have := IsSimpleModule.nontrivial (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)
          ↥(⊥ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1))
        exact not_subsingleton
          ↥(⊥ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N 1)) inferInstance
      · exact h
    exact ⟨((LinearEquiv.ofEq _ _ hS').trans Submodule.topEquiv).trans g.symm⟩
  · rintro X ⟨hX, hXe⟩
    refine ⟨finite_and_projective_of_dualBasis hEN hEl b bs hbs, X, hX, ?_⟩
    obtain ⟨w, hw⟩ := hX.2.2.1 (Sum.inr (unitSubBimodule N ⊤ ⊤))
      (isSimpleModule_unitSubBimodule_top_top hZ)
    have hwodd : w ∉ ({1, 3, 5} : Finset (Fin 9)) := fun hmem => by
      rw [hXe ⟨w, hmem⟩] at hw
      exact hw
    -- `w` is joined to no odd vertex but `1`
    have hzero : ∀ x : OddVertex, x.1 ≠ 1 → PointedGraph.ghj3311.adj w x.1 = 0 := by
      intro x hx
      rw [hX.2.2.2 w x.1, ← Label.edges_congr hw, hXe x, edges_unitSubBimodule_top_inl]
      have hne : ¬ Nonempty (TensorPower N 1 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
          ↥(A x).2) := fun ⟨g'⟩ => by
        have h := hAinj ⟨1, by decide⟩ x ⟨g.trans g'⟩
        exact hx (congrArg Subtype.val h).symm
      have := hA x
      have hsub : Subsingleton (TensorPower N 1 →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
          ↥(A x).2) :=
        ⟨fun f f' => (Canon.linearMap_eq_zero_of_not_nonempty_linearEquiv
            (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (S := TensorPower N 1)
            (T := ↥(A x).2) hne f).trans
          (Canon.linearMap_eq_zero_of_not_nonempty_linearEquiv
            (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (S := TensorPower N 1)
            (T := ↥(A x).2) hne f').symm⟩
      exact Module.finrank_zero_of_subsingleton
    have key : ∀ w : Fin 9, w ∉ ({1, 3, 5} : Finset (Fin 9)) →
        PointedGraph.ghj3311.adj w 3 = 0 → PointedGraph.ghj3311.adj w 5 = 0 → w = 0 := by decide
    have hw0 : w = 0 := key w hwodd (hzero ⟨3, by decide⟩ (by decide))
      (hzero ⟨5, by decide⟩ (by decide))
    subst hw0
    exact Label.iso_symm hw


/-- **The dual principal graph 3311 from the six even bimodules.** -/
theorem isDualPrincipalGraph_ghj3311
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hZ : ∀ z : M, (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • 1)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsEvenObjects K' (inclusionBimodule N) T) :
    IsDualPrincipalGraph N PointedGraph.ghj3311 := by
  have hL := isSchurClass_isInducedBimodule hTN
  let W : Fin 3 → ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) :=
    fun i => (inductionTop N).obj (T (inducedIndex i))
  have hW : ∀ i, IsInducedBimodule N (W i) := fun i =>
    (hT.isEvenBimodule (inducedIndex i)).isInducedBimodule
  have horth : ∀ i j, finrank ℂ (W i ⟶ W j) = if i = j then 1 else 0 := fun i j => by
    rw [show finrank ℂ (W i ⟶ W j) = evenTable (inducedIndex i) (inducedIndex j) from
      finrank_inductionTop_six hK' hT _ _]
    revert i j
    decide +kernel
  choose A hA hAiso using fun i =>
    (hW i).exists_subBimodule_iso hTN (by rw [horth, if_pos rfl])
  have e : ∀ i, (A i).obj ≅ W i := fun i => (hAiso i).some.symm
  have hstepIso : ∀ i, bimodTensor (A i).obj (inclusionBimodule N).toModuleCat ≅
      (inductionTop N).obj (T (inducedIndex i) ⊗ inclusionBimodule N) := fun i =>
    bimodTensor.mapIso (e i) (Iso.refl _) ≪≫ tensorInclusionTopInductionIso N _
  have hstep : ∀ i (R : SubBimodule N ⊤ N),
      IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) R.2 →
      (∃ f : bimodTensor (A i).obj (inclusionBimodule N).toModuleCat ⟶ R.obj, f ≠ 0) →
      ∃ j, Nonempty (↥R.2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(A j).2) := by
    rintro i R hR ⟨f, hf⟩
    let Z := (inductionTop N).obj (T (inducedIndex i) ⊗ inclusionBimodule N)
    have hLZ : IsInducedBimodule N Z :=
      ((hT.isEvenBimodule _).tensor (isEvenBimodule_inclusionBimodule N)).isInducedBimodule
    have hLR := R.isInducedBimodule hTN
    have hR1 := R.finrank_end_obj_eq_one hR ((hTN R.1.natPred).2.2 R.2 hR)
    have hend : finrank ℂ (Z ⟶ Z) = ∑ j, finrank ℂ (W j ⟶ Z) ^ 2 := by
      simp only [Z, W, finrank_end_inductionTop_tensor hK' hT,
        finrank_inductionTop_hom_tensor hK' hT]
      exact sum_evenTable_eq_sum_sq i
    have hne : finrank ℂ (Z ⟶ R.obj) ≠ 0 := by
      intro h0
      have := hL.finite hLZ hLR
      have : Subsingleton (Z ⟶ R.obj) := Module.finrank_zero_iff.1 h0
      apply hf
      rw [← cancel_epi (hstepIso i).inv, comp_zero]
      exact Subsingleton.elim _ _
    obtain ⟨j, ⟨g⟩⟩ := hL.exists_iso_of_finrank_end_eq hW horth hLZ hend hLR hR1 hne
    exact ⟨j, ⟨(g ≪≫ (e j).symm).toLinearEquiv⟩⟩
  let v : Fin 3 ≃ OddVertex := Equiv.ofBijective dualVertex (by decide)
  have hv0 : v.symm ⟨1, by decide⟩ = 0 := (Equiv.symm_apply_eq v).2 rfl
  obtain ⟨i₀⟩ := hT.unit
  have g : ↥(A 0).2 ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPower N 1 :=
    (e 0 ≪≫ (inductionTop N).mapIso i₀ ≪≫ inductionTopUnitIso N).toLinearEquiv
  refine isDualPrincipalGraph_ghj3311_of_three hEN hEl hEr b bs hb hbs hTN hTT hZ
    (fun w => A (v.symm w)) (fun w => hA _) ?_ (hv0 ▸ g) ?_ ?_
  · rintro w w' ⟨q⟩
    by_contra hne
    have h1 : finrank ℂ (W (v.symm w) ⟶ W (v.symm w')) =
        finrank ℂ (W (v.symm w) ⟶ W (v.symm w)) :=
      (Linear.homCongr ℂ (Iso.refl _)
        ((e _).symm ≪≫ q.symm.toModuleIso ≪≫ e _)).finrank_eq
    rw [horth, horth, if_pos rfl, if_neg fun h => hne (v.symm.injective h)] at h1
    exact zero_ne_one h1
  · intro w R hR hf
    obtain ⟨j, hj⟩ := hstep (v.symm w) R hR hf
    exact ⟨v j, by rw [Equiv.symm_apply_apply]; exact hj⟩
  · intro w w'
    obtain ⟨i, rfl⟩ := v.surjective w
    obtain ⟨j, rfl⟩ := v.surjective w'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine ((Linear.homCongr ℂ (hstepIso i) (e j)).finrank_eq.trans
      (finrank_inductionTop_tensor hK' hT _ _)).trans ?_
    exact inducedTable_eq i j

end GHJ

end SmallIndexSubfactors
