/-
The components of the preimage of a part of the base over which an infinite cyclic covering has a
section.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Knot.Blanchfield.DeckTranslate
import Canon.Lemmas.Knot.Blanchfield.PairingValue
import Canon.Lemmas.SingularHomology.LoopChain
import Canon.Topology.InfiniteCyclicCovering

/-!
# Sheets of an infinite cyclic covering

Let `p : E → X` be an infinite cyclic covering with generating transformation `t` and `Y` an open
connected part of `X` over which it has a section.  Every component of `p⁻¹ Y` is the image of a
translate of the section by a power of `t`, and this is the only section onto that component.

## Main results

* `StandardForms.Blanchfield.exists_section_of_surjective_map`: a section over part of `Y` that
  carries all loops of `Y` extends.
* `StandardForms.Blanchfield.exists_section_comp_eq`: the extension agrees with the given section.
* `StandardForms.Blanchfield.exists_translate_eq_component`: the components.
* `StandardForms.Blanchfield.homologyMap_loopChain`: the class of the image of a closed curve.
* `StandardForms.Blanchfield.homologyMap_translate`: translated maps on first homology.
-/

open CategoryTheory AlgebraicTopology LaurentPolynomial Set Topology

noncomputable section

namespace StandardForms.Blanchfield

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {t : E ≃ₜ E}

/-- The image of a continuous section over an open set is open. -/
theorem isOpen_range_section (hp : IsCoveringMap p) {Y : Set X} (hY : IsOpen Y) (s : C(Y, E))
    (hs : ∀ y, p (s y) = y) : IsOpen (range s) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨φ, hy, hφ⟩ := hp.isLocalHomeomorph (s y)
  obtain ⟨V, hV, hVo, hyV⟩ : ∃ V ⊆ s ⁻¹' φ.source, IsOpen V ∧ y ∈ V :=
    ⟨_, subset_rfl, φ.open_source.preimage s.continuous, hy⟩
  refine ⟨φ.source ∩ p ⁻¹' (Subtype.val '' V), ?_, φ.open_source.inter
    ((hY.isOpenMap_subtype_val V hVo).preimage hp.continuous), hy, y, hyV, (hs y).symm⟩
  rintro w ⟨hw, y', hy'V, hy'⟩
  exact ⟨y', φ.injOn (hV hy'V) hw (by rw [← hφ]; exact (hs y').trans hy')⟩

/-- A section over a part `U` of `Y` whose loops give all loops of `Y` extends to `Y`. -/
theorem exists_section_of_surjective_map (hp : IsCoveringMap p) {Y : Set X}
    [PathConnectedSpace Y] [LocallyPathConnectedSpace Y] {U : Type} [TopologicalSpace U] (u : U)
    (j : C(U, Y)) (hj : Function.Surjective (FundamentalGroup.map j u)) (s : C(U, E))
    (hs : ∀ v, p (s v) = j v) :
    ∃ sY : C(Y, E), (∀ y, p (sY y) = y) ∧ sY (j u) = s u := by
  let f : C(Y, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨sY, ⟨h0, hlift⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_range_le (f := f)
    (a₀ := j u) (e₀ := s u) (hs u) (by
      rintro _ ⟨g, rfl⟩
      obtain ⟨w, rfl⟩ := hj g
      refine ⟨FundamentalGroup.map s u w, ?_⟩
      induction w using Quotient.inductionOn with | _ γ =>
      rw [FundamentalGroup.mapOfEq_apply]
      refine congrArg Quotient.mk'' ?_
      ext r
      exact hs (γ r))
  exact ⟨sY, fun y => congrFun hlift y, h0⟩

/-- The extension of a section agrees with it. -/
theorem exists_section_comp_eq (hp : IsCoveringMap p) {Y : Set X}
    [PathConnectedSpace Y] [LocallyPathConnectedSpace Y] {U : Type} [TopologicalSpace U] (u : U)
    (j : C(U, Y)) (hj : Function.Surjective (FundamentalGroup.map j u))
    (_hU : PathConnectedSpace U) (s : C(U, E)) (hs : ∀ v, p (s v) = j v) :
    ∃ sY : C(Y, E), (∀ y, p (sY y) = y) ∧ sY.comp j = s := by
  obtain ⟨sY, h1, h0⟩ := exists_section_of_surjective_map hp u j hj s hs
  refine ⟨sY, h1, DFunLike.ext' (hp.eq_of_comp_eq (sY.comp j).continuous s.continuous
    (funext fun w => ?_) u h0)⟩
  show p (sY (j w)) = p (s w)
  rw [h1, hs]

/-- **The components of the preimage.**  They are the translates of the section, and a section is
determined by its image. -/
theorem exists_translate_eq_component (h : IsInfiniteCyclicCovering p t) {Y : Set X}
    (hY : IsOpen Y) [PreconnectedSpace Y] (s : C(Y, E)) (hs : ∀ y, p (s y) = y) (e : E)
    (he : p e ∈ Y) :
    ∃ n : ℤ, (∀ y, p ((t ^ n) (s y)) = y) ∧
      range (((t ^ n : E ≃ₜ E) : C(E, E)).comp s) = connectedComponentIn (p ⁻¹' Y) e ∧
      ∀ s' : C(Y, E), (∀ y, p (s' y) = y) → range s' ⊆ connectedComponentIn (p ⁻¹' Y) e →
        s' = ((t ^ n : E ≃ₜ E) : C(E, E)).comp s := by
  obtain ⟨hp, -, -, hfib, hfree⟩ := h
  let S : ℤ → C(Y, E) := fun m => ((t ^ m : E ≃ₜ E) : C(E, E)).comp s
  have hS : ∀ m y, p (S m y) = y := fun m y => ((hfib _ _).2 ⟨m, rfl⟩).symm.trans (hs y)
  obtain ⟨n, hn⟩ := (hfib (s ⟨p e, he⟩) e).1 (hs _)
  have hcover : p ⁻¹' Y ⊆ range (S n) ∪ ⋃ m ∈ {m : ℤ | m ≠ n}, range (S m) := fun x hx => by
    obtain ⟨m, hm⟩ := (hfib (s ⟨p x, hx⟩) x).1 (hs _)
    by_cases hmn : m = n
    · exact Or.inl (hmn ▸ ⟨⟨p x, hx⟩, hm⟩)
    · exact Or.inr (mem_biUnion hmn ⟨⟨p x, hx⟩, hm⟩)
  have hdisj : Disjoint (range (S n)) (⋃ m ∈ {m : ℤ | m ≠ n}, range (S m)) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ hx
    simp only [mem_iUnion, mem_range] at hx
    obtain ⟨m, hm, y', hy'⟩ := hx
    obtain rfl : y' = y := Subtype.ext (by rw [← hS m y', hy', hS])
    refine hm (sub_eq_zero.1 (hfree (m - n) ((t ^ n) (s y')) ?_))
    change (t ^ (m - n) * t ^ n) (s y') = _
    rw [← zpow_add, sub_add_cancel]
    exact hy'
  have hsub : range (S n) ⊆ connectedComponentIn (p ⁻¹' Y) e :=
    IsPreconnected.subset_connectedComponentIn (isPreconnected_range (S n).continuous)
      ⟨⟨p e, he⟩, hn⟩ (range_subset_iff.2 fun y => by
        rw [mem_preimage, hS]
        exact y.2)
  have hsup : connectedComponentIn (p ⁻¹' Y) e ⊆ range (S n) :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_range_section hp hY _ (hS n))
      (isOpen_biUnion fun m _ => isOpen_range_section hp hY _ (hS m)) hdisj
      ((connectedComponentIn_subset _ _).trans hcover)
      ⟨e, mem_connectedComponentIn he, ⟨p e, he⟩, hn⟩
  refine ⟨n, hS n, hsub.antisymm hsup, fun s' hs' hr => ContinuousMap.ext fun y => ?_⟩
  obtain ⟨y', hy'⟩ := hsup (hr ⟨y, rfl⟩)
  obtain rfl : y' = y := Subtype.ext (by rw [← hS n y', hy', hs'])
  exact hy'.symm

/-- The map of a continuous map carries the class of a closed curve to that of its image. -/
theorem homologyMap_loopChain {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    (c : C(Circle, A)) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom
        (cycleClass ℤ (singularChainComplexB ℤ A) 1
          ((singularChainLinearEquivFinsupp ℤ A 1).symm (loopChain c))) =
      cycleClass ℤ (singularChainComplexB ℤ B) 1
        ((singularChainLinearEquivFinsupp ℤ B 1).symm (loopChain (f.comp c))) := by
  obtain ⟨g, hg⟩ : ∃ g : FundamentalGroup A (c 1), FundamentalGroup.RepresentsLoop g c :=
    ⟨_, FundamentalGroup.representsLoop_circleClass c⟩
  rw [cycleClass_loopChain hg, cycleClass_loopChain (hg.map f)]
  exact Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) f (c 1) (Additive.ofMul g)

/-- A translated map induces the translated map on first homology. -/
theorem homologyMap_translate {A : Type} [TopologicalSpace A] (t : E ≃ₜ E) (n : ℤ) (f : C(A, E))
    (ξ : (singularChainComplexB ℤ A).homology 1) (x : t.homologyModule)
    (hx : (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom ξ = x) :
    (HomologicalComplex.homologyMap
        (singularChainMap ℤ (((t ^ n : E ≃ₜ E) : C(E, E)).comp f)) 1).hom ξ =
      ((T n : ℤ[T;T⁻¹]) • x : t.homologyModule) := by
  refine Eq.trans ?_ (Homeomorph.T_smul t n x).symm
  subst hx
  exact congrArg (fun g => g.hom ξ)
    (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map_comp
      (TopCat.ofHom f) (TopCat.ofHom ((t ^ n : E ≃ₜ E) : C(E, E))))

end StandardForms.Blanchfield
