/-
Properties of the cohomology cross product.
-/
import Canon.AlgebraicTopology.CohomologyCrossProduct
import Canon.Lemmas.RelativeCohomology.ProductPairs
import Canon.Lemmas.RelativeCohomology.RelativeCupProduct
import Canon.Lemmas.RelativeCohomology.StepClass

/-!
# Properties of the cohomology cross product

* `AlgebraicTopology.relativeCohomology.crossProduct_apply`: the cross product is the relative cup
  product of the pull-backs along the projections.
* `AlgebraicTopology.relativeCohomology.map_crossProduct`: naturality in the two factors.
* `AlgebraicTopology.relativeCohomology.crossProduct_unitClass_right`,
  `AlgebraicTopology.relativeCohomology.crossProduct_unitClass_left`: the cross products with the
  unit class are the pull-backs along the projections.
* `AlgebraicTopology.relativeCohomology.evalChain_crossProduct_stepClass`: the cross product of
  the step class of the line with itself has the value `1` on the square with vertices
  `(±1, ±1)`.
-/

universe u w

namespace AlgebraicTopology

namespace relativeCohomology

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {B : Set Y}
  (hA : IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' A) :
    Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))))
  (hB : IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' B) :
    Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y)))) {m n : ℕ}

/-- The cross product of two classes is the relative cup product of their pull-backs along the
two projections of the product. -/
theorem crossProduct_apply (a : relativeCohomology R X R A m) (b : relativeCohomology R Y R B n) :
    crossProduct R hA hB a b =
      triadCupProduct (LinearMap.mul R R) hA hB
        (map R R m ⟨Prod.fst, continuous_fst⟩ (Set.mapsTo_preimage Prod.fst A) a)
        (map R R n ⟨Prod.snd, continuous_snd⟩ (Set.mapsTo_preimage Prod.snd B) b) :=
  rfl

/-- **Naturality of the cross product.**  For maps of pairs `f : (X', A') → (X, A)` and
`g : (Y', B') → (Y, B)`, the pull-back of `a × b` along `f × g` is `f^* a × g^* b`. -/
theorem map_crossProduct {X' Y' : Type u} [TopologicalSpace X'] [TopologicalSpace Y']
    {A' : Set X'} {B' : Set Y'}
    (hA' : IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' A') :
      Set ↥(Prod.fst ⁻¹' A' ∪ Prod.snd ⁻¹' B' : Set (X' × Y'))))
    (hB' : IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' B') :
      Set ↥(Prod.fst ⁻¹' A' ∪ Prod.snd ⁻¹' B' : Set (X' × Y'))))
    (f : C(X', X)) (g : C(Y', Y)) (hf : Set.MapsTo f A' A) (hg : Set.MapsTo g B' B)
    (a : relativeCohomology R X R A m) (b : relativeCohomology R Y R B n) :
    map R R (m + n) (ContinuousMap.prodMap f g)
        ((mapsTo_prodMap_preimage_fst f g hf).union_union (mapsTo_prodMap_preimage_snd f g hg))
        (crossProduct R hA hB a b) =
      crossProduct R hA' hB' (map R R m f hf a) (map R R n g hg b) := by
  have h1 : Set.MapsTo ((⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)).comp
      (ContinuousMap.prodMap f g)) (Prod.fst ⁻¹' A') A := fun _ hx => hf hx
  have h1' : Set.MapsTo (f.comp (⟨Prod.fst, continuous_fst⟩ : C(X' × Y', X')))
      (Prod.fst ⁻¹' A') A := fun _ hx => hf hx
  have h2 : Set.MapsTo ((⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)).comp
      (ContinuousMap.prodMap f g)) (Prod.snd ⁻¹' B') B := fun _ hx => hg hx
  have h2' : Set.MapsTo (g.comp (⟨Prod.snd, continuous_snd⟩ : C(X' × Y', Y')))
      (Prod.snd ⁻¹' B') B := fun _ hx => hg hx
  rw [crossProduct_apply, crossProduct_apply,
    map_triadCupProduct (LinearMap.mul R R) hA hB hA' hB' (ContinuousMap.prodMap f g)
      (mapsTo_prodMap_preimage_fst f g hf) (mapsTo_prodMap_preimage_snd f g hg),
    map_map R R m _ _ _ _ a h1, map_map R R n _ _ _ _ b h2,
    map_map R R m f _ hf (Set.mapsTo_preimage Prod.fst A') a h1',
    map_map R R n g _ hg (Set.mapsTo_preimage Prod.snd B') b h2']
  rfl

/-- **The unit on the right.**  For `B` empty, the cross product of a class `a` of `(X, A)` with
the unit class of `H^0(Y)` is the pull-back of `a` along the projection to `X`. -/
theorem crossProduct_unitClass_right (hB0 : B = ∅) (a : relativeCohomology R X R A m) :
    crossProduct R hA hB a (unitClass R hB0) =
      map R R m ⟨Prod.fst, continuous_fst⟩ (mapsTo_fst_union_of_right_eq_empty A hB0) a := by
  rw [crossProduct_apply,
    map_unitClass R _ (Set.mapsTo_preimage Prod.snd B) (preimage_snd_eq_empty hB0) hB0,
    triadCupProduct_unitClass_right (preimage_snd_eq_empty hB0) hA hB,
    map_map R R m _ _ _ _ a (mapsTo_fst_union_of_right_eq_empty A hB0)]
  rfl

/-- **The unit on the left**, in degree `1`.  For `A` empty, the cross product of the unit class
of `H^0(X)` with a class `b` of `(Y, B)` of degree `1` is the pull-back of `b` along the
projection to `Y`. -/
theorem crossProduct_unitClass_left (hA0 : A = ∅) (b : relativeCohomology R Y R B 1) :
    crossProduct R hA hB (unitClass R hA0) b =
      map R R 1 ⟨Prod.snd, continuous_snd⟩ (mapsTo_snd_union_of_left_eq_empty hA0 B) b := by
  rw [crossProduct_apply,
    map_unitClass R _ (Set.mapsTo_preimage Prod.fst A) (preimage_fst_eq_empty hA0) hA0,
    triadCupProduct_unitClass_left (preimage_fst_eq_empty hA0) hA hB,
    map_map R R 1 _ _ _ _ b (mapsTo_snd_union_of_left_eq_empty hA0 B)]
  rfl

/-- The cross product of two step classes is the relative cup product of the step classes of the
functions composed with the projections. -/
theorem crossProduct_stepClass {f : X → ℝ} (hf : Continuous f) (hfA : ∀ x ∈ A, f x ≠ 0)
    {g : Y → ℝ} (hg : Continuous g) (hgB : ∀ y ∈ B, g y ≠ 0)
    (hf' : Continuous (f ∘ (Prod.fst : X × Y → X)))
    (hfA' : ∀ p ∈ (Prod.fst ⁻¹' A : Set (X × Y)), (f ∘ Prod.fst) p ≠ 0)
    (hg' : Continuous (g ∘ (Prod.snd : X × Y → Y)))
    (hgB' : ∀ p ∈ (Prod.snd ⁻¹' B : Set (X × Y)), (g ∘ Prod.snd) p ≠ 0) :
    crossProduct R hA hB (stepClass R hf hfA) (stepClass R hg hgB) =
      triadCupProduct (LinearMap.mul R R) hA hB (stepClass R hf' hfA')
        (stepClass R hg' hgB') := by
  rw [crossProduct_apply,
    map_stepClass R ⟨Prod.fst, continuous_fst⟩ (Set.mapsTo_preimage Prod.fst A) hf hfA hf' hfA',
    map_stepClass R ⟨Prod.snd, continuous_snd⟩ (Set.mapsTo_preimage Prod.snd B) hg hgB hg' hgB']

/-- **Example.**  The cross product of the step class of the line with itself, a class of the
plane relative to the complement of the origin, takes the value `1` on the square with vertices
`(±1, ±1)`. -/
theorem evalChain_crossProduct_stepClass
    (hA : IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' ({0}ᶜ : Set ℝ)) :
      Set ↥(Prod.fst ⁻¹' ({0}ᶜ : Set ℝ) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (ℝ × ℝ))))
    (hB : IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) :
      Set ↥(Prod.fst ⁻¹' ({0}ᶜ : Set ℝ) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (ℝ × ℝ)))) :
    evalChain R R (squareChain (ContinuousMap.id (ℝ × ℝ)))
        (singularChainsIn_sup_le_union _ _ _ singularChainBoundary_squareChain_id_mem)
        (crossProduct R hA hB (stepClass R continuous_id id_ne_zero_of_mem_compl_zero)
          (stepClass R continuous_id id_ne_zero_of_mem_compl_zero)) = 1 := by
  rw [crossProduct_stepClass R hA hB continuous_id id_ne_zero_of_mem_compl_zero continuous_id
    id_ne_zero_of_mem_compl_zero continuous_fst fst_ne_zero_of_mem_preimage continuous_snd
    snd_ne_zero_of_mem_preimage]
  exact (evalChain_triadCupProduct_mk _ _ _ _ _ _
      singularChainBoundary_squareChain_id_mem).trans
    (linearCombination_cochainCup_stepCochain_squareChain R Prod.fst Prod.snd
      (ContinuousMap.id _) (fun _ => rfl) fun _ => rfl)

/-- On the square read through the exchange of the two coordinates, the same cross product takes
the value `-1`. -/
theorem evalChain_crossProduct_stepClass_swap
    (hA : IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' ({0}ᶜ : Set ℝ)) :
      Set ↥(Prod.fst ⁻¹' ({0}ᶜ : Set ℝ) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (ℝ × ℝ))))
    (hB : IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) :
      Set ↥(Prod.fst ⁻¹' ({0}ᶜ : Set ℝ) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (ℝ × ℝ)))) :
    evalChain R R (squareChain (⟨Prod.swap, continuous_swap⟩ : C(ℝ × ℝ, ℝ × ℝ)))
        (singularChainsIn_sup_le_union _ _ _ singularChainBoundary_squareChain_swap_mem)
        (crossProduct R hA hB (stepClass R continuous_id id_ne_zero_of_mem_compl_zero)
          (stepClass R continuous_id id_ne_zero_of_mem_compl_zero)) = -1 := by
  rw [crossProduct_stepClass R hA hB continuous_id id_ne_zero_of_mem_compl_zero continuous_id
    id_ne_zero_of_mem_compl_zero continuous_fst fst_ne_zero_of_mem_preimage continuous_snd
    snd_ne_zero_of_mem_preimage]
  exact (evalChain_triadCupProduct_mk _ _ _ _ _ _
      singularChainBoundary_squareChain_swap_mem).trans
    (linearCombination_cochainCup_stepCochain_squareChain_swap R Prod.snd Prod.fst
      (⟨Prod.swap, continuous_swap⟩ : C(ℝ × ℝ, ℝ × ℝ)) (fun _ => rfl) fun _ => rfl)

end relativeCohomology

end AlgebraicTopology
