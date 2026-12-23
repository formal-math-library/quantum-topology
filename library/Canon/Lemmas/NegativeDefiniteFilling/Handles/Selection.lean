/-
The choice of the two-handles of the rational ball part of a filling.
-/
import Canon.Lemmas.SingularHomology.CocoreTubes
import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Canon.Lemmas.SingularHomology.Pair

/-!
# The choice of the two-handles

An open set which grows by one tube about a cocore of index `i` keeps its homology outside the
degrees `i - 1` and `i`; in degree `i` it gains at most one dimension, and if it gains one then it
loses nothing in degree `i - 1`.  Let a family of open sets be indexed by the subsets of a set of
handles of index two, compatibly with intersections and unions.  If all of them together have no
first homology and map onto the second homology of a larger set `U`, and none of them has second
homology without handles, then some of them map isomorphically onto it and have no first
homology: a kernel class involves some handle, and this handle is left out.

## Main results

* `AlgebraicTopology.exists_mem_range_inter`: Mayer–Vietoris at two open sets and their union.
* `FloerAnalysis.IsHandleStep`: the effect of one tube on homology.
* `FloerAnalysis.isHandleStep_of_tube`: a tube has this effect.
* `FloerAnalysis.exists_handle_selection`: the choice.
-/

open CategoryTheory Limits Set Function AlgebraicTopology

noncomputable section

namespace AlgebraicTopology

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

/-- Classes of two open sets which agree in their union come from the intersection. -/
theorem exists_mem_range_inter {U V W : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUW : U ⊆ W)
    (hVW : V ⊆ W) (hW : W ⊆ U ∪ V) (n : ℕ) (u : (singularChainComplexB R U).homology n)
    (v : (singularChainComplexB R V).homology n)
    (e : (inclusionHomologyMap R W U hUW n).hom u = (inclusionHomologyMap R W V hVW n).hom v) :
    ∃ w, (inclusionHomologyMap R U (U ∩ V) inter_subset_left n).hom w = u := by
  have e₁ : U = W \ (W \ U) := (sdiff_sdiff_cancel_left hUW).symm
  have e₂ : U ∩ V = V \ (W \ U) := by
    ext x
    exact ⟨fun hx => ⟨hx.2, fun h => h.2 hx.1⟩,
      fun hx => ⟨not_not.1 fun h => hx.2 ⟨hVW hx.1, h⟩, hx.1⟩⟩
  have hcl : closure (W \ U) ∩ W ⊆ V := fun x hx =>
    (hW hx.2).resolve_left (closure_minimal (fun y hy => hy.2) hU.isClosed_compl hx.1)
  have hiso := relativeHomology.isIso_map_excision' R hVW inter_subset_left e₁ e₂ hV hcl
    inter_subset_left (fun _ hx => hUW hx : MapsTo (ContinuousMap.id X) U W)
    (fun _ hx => hx.2 : MapsTo (ContinuousMap.id X) (U ∩ V) V) n
  have h := congrArg (fun f => f.hom u) (relativeHomology.fromAbsolute_naturality R
    (ContinuousMap.id X) (inter_subset_left : U ∩ V ⊆ U) hVW (fun _ hx => hUW hx)
    (fun _ hx => hx.2) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  refine (relativeHomology.fromAbsolute_eq_zero_iff R U (U ∩ V) inter_subset_left n u).1 ?_
  refine (ModuleCat.mono_iff_injective (relativeHomology.map R (ContinuousMap.id X)
    (inter_subset_left : U ∩ V ⊆ U) hVW (fun _ hx => hUW hx) (fun _ hx => hx.2) n)).1
    inferInstance ?_
  rw [h, map_zero]
  refine (congrArg _ e).trans ?_
  exact (relativeHomology.fromAbsolute_eq_zero_iff R W V hVW n _).2 ⟨v, rfl⟩

/-- The inclusion of a set in itself keeps every class. -/
theorem inclusionHomologyMap_self (A : Set X) (n : ℕ)
    (z : (singularChainComplexB R A).homology n) :
    (inclusionHomologyMap R A A subset_rfl n).hom z = z := by
  rw [inclusionHomologyMap, show inclusionChainMap R A A subset_rfl = 𝟙 _ from
    singularChainMap_id R, HomologicalComplex.homologyMap_id]
  rfl

end AlgebraicTopology

namespace FloerAnalysis

variable (K : Type) [Field K] {X : Type} [TopologicalSpace X]

/-- The inclusion of `A` into `A'` changes the homology as one handle of index `i` does. -/
structure IsHandleStep (i : ℕ) {A A' : Set X} (h : A ⊆ A') : Prop where
  surjective : ∀ k, k ≠ i → Surjective (inclusionHomologyMap K A' A h k).hom
  injective : ∀ k, k + 1 ≠ i → Injective (inclusionHomologyMap K A' A h k).hom
  spanned : ∀ z, z ∉ range (inclusionHomologyMap K A' A h i).hom → ∀ x,
    ∃ a, ∃ r : K, x = (inclusionHomologyMap K A' A h i).hom a + r • z
  injective_of_gain : ∀ k, k + 1 = i → ¬ Surjective (inclusionHomologyMap K A' A h i).hom →
    Injective (inclusionHomologyMap K A' A h k).hom

variable {K}

/-- **One tube.**  An open set with one tube about a cocore of index `i` added. -/
theorem isHandleStep_of_tube {F : Type} [TopologicalSpace F] [ContractibleSpace F] {i : ℕ}
    {A A' : Set X} (h : A ⊆ A') (hA : IsOpen A) (e : C((Fin i → ℝ) × F, X))
    (he : Topology.IsOpenEmbedding e) (hsub : range e ⊆ A') (hmem : ∀ p, e p ∈ A ↔ p.1 ≠ 0)
    (hdiff : A' \ A ⊆ range e) : IsHandleStep K i h := by
  have hdisj : Pairwise (Disjoint on fun _ : Unit => range e) := fun _ _ hij =>
    (hij (Subsingleton.elim _ _)).elim
  have hd : A' \ A ⊆ ⋃ _ : Unit, range e := fun x hx => mem_iUnion.2 ⟨(), hdiff hx⟩
  have hz : ∀ k, k ≠ i → Subsingleton (relativeHomology K A' A h k) := fun k hk =>
    ModuleCat.subsingleton_of_isZero (relativeHomology.isZero_tubes K h (fun _ : Unit => e) hA
      (fun _ => he) (fun _ => hsub) (fun _ => hmem) hdisj hd hk)
  obtain ⟨g, hg⟩ := relativeHomology.exists_generator_tube K e he
  obtain ⟨b, -⟩ := relativeHomology.exists_basis_tubes K h (fun _ : Unit => e) hA (fun _ => he)
    (fun _ => hsub) (fun _ => hmem) hdisj hd (fun _ => g) fun _ => hg
  have hone : ∀ y : relativeHomology K A' A h i, y ≠ 0 → ∀ x, ∃ r : K, x = r • y := fun y hy x => by
    have hyc : b.repr y () ≠ 0 := fun h0 => hy <| b.repr.injective <| by
      ext; simpa using h0
    exact ⟨b.repr x () / b.repr y (), b.repr.injective <| by ext; simp [hyc]⟩
  have hgain : ∀ z, z ∉ range (inclusionHomologyMap K A' A h i).hom →
      (relativeHomology.fromAbsolute K A' A h i).hom z ≠ 0 := fun z hzr h0 =>
    hzr <| (relativeHomology.fromAbsolute_eq_zero_iff K A' A h i z).1 h0
  refine ⟨fun k hk x => ?_, fun k hk => ?_, fun z hzr x => ?_, fun k hki hns => ?_⟩
  · have := hz k hk
    exact (relativeHomology.fromAbsolute_eq_zero_iff K A' A h k x).1 (Subsingleton.elim _ _)
  · have := hz (k + 1) hk
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨z, rfl⟩ := (relativeHomology.inclusionHomologyMap_eq_zero_iff K A' A h k y).1 hy
    rw [Subsingleton.elim z 0, map_zero]
  · obtain ⟨r, hr⟩ := hone _ (hgain z hzr) ((relativeHomology.fromAbsolute K A' A h i).hom x)
    obtain ⟨a, ha⟩ := (relativeHomology.fromAbsolute_eq_zero_iff K A' A h i (x - r • z)).1
      (by rw [map_sub, map_smul, hr, sub_self])
    exact ⟨a, r, by rw [ha, sub_add_cancel]⟩
  · subst hki
    obtain ⟨z, hzr⟩ := not_forall.1 hns
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨w, rfl⟩ := (relativeHomology.inclusionHomologyMap_eq_zero_iff K A' A h k y).1 hy
    obtain ⟨r, rfl⟩ := hone _ (hgain z hzr) w
    rw [map_smul, (relativeHomology.boundary_eq_zero_iff K A' A h k _).2 ⟨z, rfl⟩, smul_zero]

/-- A step followed by an inclusion which is an isomorphism in homology is a step. -/
theorem IsHandleStep.trans_bijective {i : ℕ} {A B C : Set X} {h : A ⊆ B}
    (hs : IsHandleStep K i h) (h' : B ⊆ C)
    (hb : ∀ k, Bijective (inclusionHomologyMap K C B h' k).hom) {h'' : A ⊆ C} :
    IsHandleStep K i h'' := by
  have e : ∀ k x, (inclusionHomologyMap K C B h' k).hom ((inclusionHomologyMap K B A h k).hom x) =
      (inclusionHomologyMap K C A h'' k).hom x := fun k x =>
    inclusionHomologyMap_inclusionHomologyMap K h' h k x
  refine ⟨fun k hk => funext (e k) ▸ (hb k).2.comp (hs.surjective k hk),
    fun k hk => funext (e k) ▸ (hb k).1.comp (hs.injective k hk), fun z hz x => ?_,
    fun k hk hns => funext (e k) ▸ (hb k).1.comp (hs.injective_of_gain k hk fun hsur =>
      hns (funext (e i) ▸ (hb i).2.comp hsur))⟩
  obtain ⟨z, rfl⟩ := (hb i).2 z
  obtain ⟨x, rfl⟩ := (hb i).2 x
  obtain ⟨a, r, rfl⟩ := hs.spanned z (fun ⟨y, hy⟩ => hz ⟨y, by rw [← hy, e]⟩) x
  exact ⟨a, r, by rw [map_add, map_smul, e]⟩

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **The choice of the handles of index two.**  Some of them have no first homology and map
isomorphically onto the second homology of `U`. -/
theorem exists_handle_selection {P : Finset J → Set X} {U : Set X} (hU : ∀ T, P T ⊆ U)
    (hopen : ∀ T, IsOpen (P T)) (hmono : ∀ S T, S ⊆ T → P S ⊆ P T)
    (hinter : ∀ S T, P S ∩ P T ⊆ P (S ∩ T)) (hunion : ∀ S T, P (S ∪ T) ⊆ P S ∪ P T)
    (hstep : ∀ T j, j ∈ T → IsHandleStep K 2 (hmono (T.erase j) T (Finset.erase_subset j T)))
    (h0 : Subsingleton ((singularChainComplexB K (P ∅)).homology 2))
    (h1 : Subsingleton ((singularChainComplexB K (P Finset.univ)).homology 1))
    (h2 : Surjective (inclusionHomologyMap K U (P Finset.univ) (hU _) 2).hom) :
    ∃ T, Subsingleton ((singularChainComplexB K (P T)).homology 1) ∧
      Bijective (inclusionHomologyMap K U (P T) (hU T) 2).hom := by
  suffices h : ∀ T, Subsingleton ((singularChainComplexB K (P T)).homology 1) →
      Surjective (inclusionHomologyMap K U (P T) (hU T) 2).hom →
      ∃ T', Subsingleton ((singularChainComplexB K (P T')).homology 1) ∧
        Bijective (inclusionHomologyMap K U (P T') (hU T') 2).hom from h _ h1 h2
  intro T
  induction T using Finset.strongInduction with
  | _ T ih =>
  intro hT1 hT2
  by_cases hinj : Injective (inclusionHomologyMap K U (P T) (hU T) 2).hom
  · exact ⟨T, hT1, hinj, hT2⟩
  obtain ⟨z, hz, hz0⟩ : ∃ z, (inclusionHomologyMap K U (P T) (hU T) 2).hom z = 0 ∧ z ≠ 0 := by
    simpa [injective_iff_map_eq_zero] using hinj
  obtain ⟨j, hj, hzj⟩ : ∃ j ∈ T, z ∉ range
      (inclusionHomologyMap K (P T) (P (T.erase j)) (hmono _ _ (Finset.erase_subset j T)) 2).hom := by
    by_contra! hc
    have key : ∀ S ⊆ T, z ∈ range (inclusionHomologyMap K (P T) (P (T \ S))
        (hmono _ _ Finset.sdiff_subset) 2).hom := by
      intro S hS
      induction S using Finset.induction_on with
      | empty =>
        have e : P T ⊆ P (T \ ∅) := hmono _ _ (by simp)
        refine ⟨(inclusionHomologyMap K _ _ e 2).hom z, ?_⟩
        rw [inclusionHomologyMap_inclusionHomologyMap]
        exact inclusionHomologyMap_self K _ 2 z
      | insert j S hjS ihS =>
        obtain ⟨hjT, hS'⟩ := Finset.insert_subset_iff.1 hS
        obtain ⟨u, hu⟩ := ihS hS'
        obtain ⟨v, hv⟩ := hc j hjT
        obtain ⟨w, hw⟩ := exists_mem_range_inter K (hopen _) (hopen _)
          (hmono _ _ Finset.sdiff_subset) (hmono _ _ (Finset.erase_subset j T))
          ((hmono T (T \ S ∪ T.erase j) fun x hx => by
            by_cases hxj : x = j
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hxj ▸ hjS⟩)
            · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hxj, hx⟩)).trans
            (hunion _ _)) 2 u v (hu.trans hv.symm)
        have hsub : P (T \ S) ∩ P (T.erase j) ⊆ P (T \ insert j S) :=
          (hinter _ _).trans <| hmono _ _ fun x hx => by
            simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase] at hx
            simp [hx.1.1, hx.1.2, hx.2.1]
        refine ⟨(inclusionHomologyMap K _ _ hsub 2).hom w, ?_⟩
        rw [inclusionHomologyMap_inclusionHomologyMap, ← hu, ← hw,
          inclusionHomologyMap_inclusionHomologyMap]
    obtain ⟨u, rfl⟩ := key T subset_rfl
    refine hz0 ?_
    have : Subsingleton ((singularChainComplexB K (P (T \ T))).homology 2) := by
      rwa [Finset.sdiff_self]
    rw [Subsingleton.elim u 0, map_zero]
  have hs := hstep T j hj
  refine ih _ (Finset.erase_ssubset hj) ?_ fun y => ?_
  · exact (hs.injective_of_gain 1 rfl fun hsur => hzj (hsur z)).subsingleton
  · obtain ⟨x, rfl⟩ := hT2 y
    obtain ⟨a, r, rfl⟩ := hs.spanned z hzj x
    refine ⟨a, ?_⟩
    rw [map_add, map_smul, hz, smul_zero, add_zero, inclusionHomologyMap_inclusionHomologyMap]

end FloerAnalysis

end
