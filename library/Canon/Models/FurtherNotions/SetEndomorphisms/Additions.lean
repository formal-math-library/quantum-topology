/-
The action of a commutative monoid on itself by addition.
-/
import Canon.Models.FurtherTheory.SetCentres.EndomorphismCentre
import Canon.Models.FurtherNotions.SetEndomorphisms.PointArrows

/-!
# The action of a commutative monoid on itself by addition

The elements of the action of a commutative monoid on itself act by addition.

## Main results

* `FurtherNotions.SetEndomorphisms.existsUnique_actsThrough`: exactly one element of the monoid acts by
  adding `m`.
-/

open CategoryTheory CategoryTheory.Prod SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat ChainFactorization FieldTheoryResults.DefectTriple FurtherTheory.SetCentres

noncomputable section

namespace FurtherNotions.SetEndomorphisms

section General

variable {K : Type 1} [Category.{0} K] {σ : K ⥤ FinPtd.{1}} {M : Type} [AddCommMonoid M]
  {T : ∀ k, Set (Fin (σ.obj k).card)}

/-- The morphism at a pair of morphisms. -/
theorem pairMap_ofFunctor (Φ : SmallFamily.{1} × K ⥤ TypeProd) {s t : SmallFamily.{1}} (g : s ⟶ t)
    {k l : K} (f : k ⟶ l) : pairMap (ofFunctor Φ) (nerve.edgeMk g) f = Φ.map (g ×ₘ f) := by
  change 𝟙 (Φ.obj (s, k)) ≫ Φ.map (g ×ₘ f) ≫ 𝟙 (Φ.obj (t, l)) = _
  rw [Category.comp_id, Category.id_comp]

/-- The maps of total sets of the action are sums. -/
theorem totals_selfAction_map
    (hT : ∀ {k l : K} (f : k ⟶ l) b b', σ.map f b = some b' → b ∈ T k → b' ∈ T l)
    {x y : SmallFamily.{1} × K} (f : x ⟶ y) (v : (totals (ofFunctor (selfAction M hT))).obj x) :
    (totals (ofFunctor (selfAction M hT))).map f v =
      sumMap (P := part M T x) ((pairIndex σ).map f) (part_le M hT f) v :=
  (congrArg (fun φ : (selfAction M hT).obj x ⟶ (selfAction M hT).obj y => total.map φ v)
    (pairMap_ofFunctor (selfAction M hT) f.1 f.2)).trans
      (total_map_ofTotal (X := fun i => part M T x i) (Y := fun i => part M T y i)
        (isLocal_sumMap ((pairIndex σ).map f) (part_le M hT f)) v)

/-- A sum over the pairs over a pair with the same second component. -/
theorem sum_pairs {m m' n : ℕ} {α : Fin m → Option (Fin m')}
    {γ : Fin (m * n) → Option (Fin (m' * n))} (hγ : ∀ i i', γ i = some i' ↔
      α (finProdFinEquiv.symm i).1 = some (finProdFinEquiv.symm i').1 ∧
        (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm i').2) (φ : Fin (m * n) → M) (c' b) :
    ∑ i with γ i = some (finProdFinEquiv (c', b)), φ i =
      ∑ c with α c = some c', φ (finProdFinEquiv (c, b)) := by
  have h (i) : γ i = some (finProdFinEquiv (c', b)) ↔
      α (finProdFinEquiv.symm i).1 = some c' ∧ (finProdFinEquiv.symm i).2 = b := by
    rw [hγ, Equiv.symm_apply_apply]
  refine Finset.sum_nbij' (fun i => (finProdFinEquiv.symm i).1) (fun c => finProdFinEquiv (c, b))
    (fun i hi => ?_) (fun c hc => ?_) (fun i hi => ?_) (fun c _ => ?_) fun i hi => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ((h i).1 (Finset.mem_filter.1 hi).2).1⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (h _).2 ?_⟩
    rw [Equiv.symm_apply_apply]
    exact ⟨(Finset.mem_filter.1 hc).2, rfl⟩
  · rw [← ((h i).1 (Finset.mem_filter.1 hi).2).2, Prod.mk.eta, Equiv.apply_symm_apply]
  · rw [Equiv.symm_apply_apply]
  · rw [← ((h i).1 (Finset.mem_filter.1 hi).2).2, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The element of `M` at a pair of a member and an index. -/
def valueAt {s : SmallFamily.{1}} {k : K}
    {hT : ∀ {k l : K} (f : k ⟶ l) b b', σ.map f b = some b' → b ∈ T k → b' ∈ T l}
    (v : (totals (ofFunctor (selfAction M hT))).obj (s, k)) (c : Fin (smallIndex.obj s).card)
    (b : Fin (σ.obj k).card) : M :=
  Subtype.val (p := fun m => m ∈ part M T (s, k) (finProdFinEquiv (c, b)))
    (v (finProdFinEquiv (c, b)))

/-- The maps of families add the values over each member. -/
theorem valueAt_onFamily {s t : SmallFamily.{1}} {k : K}
    {hT : ∀ {k l : K} (f : k ⟶ l) b b', σ.map f b = some b' → b ∈ T k → b' ∈ T l} (g : s ⟶ t)
    (v : (totals (ofFunctor (selfAction M hT))).obj (s, k)) (c' : Fin (smallIndex.obj t).card)
    (b : Fin (σ.obj k).card) :
    valueAt (onFamily _ k g v) c' b = ∑ c with smallIndex.map g c = some c', valueAt v c b := by
  refine (congrArg (fun w : ∀ i, part M T (t, k) i => (w (finProdFinEquiv (c', b)) : M))
    (totals_selfAction_map hT (g ×ₘ 𝟙 k) v)).trans ?_
  have hid (b) : σ.map (𝟙 k) b = some b := congrFun (σ.map_id k) b
  refine sum_pairs (fun i i' => (pairIndex_map_eq_some_iff (g ×ₘ 𝟙 k) i i').trans
    (and_congr_right' ?_)) (fun i => Subtype.val (p := fun m => m ∈ part M T (s, k) i) (v i)) c' b
  exact (congrArg (· = some _) (hid _)).to_iff.trans Option.some_inj

variable {k : K} {hT : ∀ {k l : K} (f : k ⟶ l) b b', σ.map f b = some b' → b ∈ T k → b' ∈ T l}
  (x : (totals (ofFunctor (selfAction M hT))).obj (SmallFamily.pair, k)) (b : Fin (σ.obj k).card)

omit x b in
/-- A sum over a part of two indices. -/
theorem sum_two (φ : Fin 2 → Option (Fin 1)) (f : Fin 2 → M) :
    ∑ c with φ c = some 0, f c =
      (if φ 0 = some 0 then f 0 else 0) + if φ 1 = some 0 then f 1 else 0 := by
  rw [Finset.sum_filter, Fin.sum_univ_two]

/-- The acting element of a pair. -/
theorem valueAt_toAlgebra :
    valueAt (onFamily _ k SmallFamily.toAlgebra x) (0 : Fin 1) b = valueAt x (0 : Fin 2) b := by
  have h₀ := smallIndex_map SmallFamily.toAlgebra (0 : Fin 2)
  have h₁ := smallIndex_map SmallFamily.toAlgebra (1 : Fin 2)
  refine (valueAt_onFamily SmallFamily.toAlgebra x (0 : Fin 1) b).trans ((sum_two _ _).trans
    ((congrArg₂ (· + ·) (if_pos h₀) (if_neg fun h' => ?_)).trans (add_zero _)))
  exact Option.some_ne_none _ (h'.symm.trans h₁)

/-- The element of a pair on which the other one acts. -/
theorem valueAt_projection :
    valueAt (onFamily _ k SmallFamily.projection x) (0 : Fin 1) b = valueAt x (1 : Fin 2) b := by
  have h₀ := smallIndex_map SmallFamily.projection (0 : Fin 2)
  have h₁ := smallIndex_map SmallFamily.projection (1 : Fin 2)
  refine (valueAt_onFamily SmallFamily.projection x (0 : Fin 1) b).trans ((sum_two _ _).trans
    ((congrArg₂ (· + ·) (if_neg fun h' => ?_) (if_pos h₁)).trans (zero_add _)))
  exact Option.some_ne_none _ (h'.symm.trans h₀)

/-- The action adds the two elements of a pair. -/
theorem valueAt_action : valueAt (onFamily _ k SmallFamily.action x) (0 : Fin 1) b =
    valueAt x (0 : Fin 2) b + valueAt x (1 : Fin 2) b :=
  (valueAt_onFamily SmallFamily.action x (0 : Fin 1) b).trans ((sum_two _ _).trans
    (congrArg₂ (· + ·) (if_pos (smallIndex_map SmallFamily.action (0 : Fin 2)))
      (if_pos (smallIndex_map SmallFamily.action (1 : Fin 2)))))

end General

variable {M : Type} [AddCommMonoid M]

/-- The identity of one point, as an arrow out of it. -/
abbrev firstArrow : Under one := Under.mk (𝟙 one)

/-- An equality of families of submonoids keeps the elements. -/
theorem coe_total_map_eqToHom {z z' : Σ n, Fin n → AddSubmonoid M} (hz : z = z')
    (h : (⟨z.1, fun i => z.2 i⟩ : TypeProd) = ⟨z'.1, fun i => z'.2 i⟩) (v : ∀ i, z.2 i)
    (j : Fin z'.1) : Subtype.val (p := fun m => m ∈ z'.2 j) (total.map (eqToHom h) v j) =
      v (Fin.cast (congrArg Sigma.fst hz).symm j) := by
  subst hz
  let X : TypeProd := ⟨z.1, fun i => z.2 i⟩
  have e : ∀ w : total.obj X, total.map (eqToHom h) w = w := fun w =>
    (congrArg (fun f : X ⟶ X => total.map f w) (eqToHom_refl X h)).trans (total.map_id_apply X w)
  exact congrArg (fun w : ∀ i, z.2 i => (w j : M)) (e v)

/-- The action of the monoid on itself, as a map. -/
abbrev monoidPairing (M : Type) [AddCommMonoid M] :
    nerve SmallFamily.{1} ⊗ nerve (Under one) ⟶ nerve TypeProd :=
  ofFunctor (selfAction M (σ := Under.forget one) chosen_map)

/-- The element of the monoid that is an element of its algebra. -/
def element
    (y : total.obj (nerveEquiv ((monoidAlgebra M).app (op ⦋0⦌) (nerveEquiv.symm one)))) : M :=
  Subtype.val (p := fun m => m ∈ (⊤ : AddSubmonoid M)) (y (0 : Fin 1))

/-- The elements of the algebra are those of the monoid. -/
theorem bijective_element : Function.Bijective (element (M := M)) := by
  refine ⟨fun y y' h => funext fun (i : Fin 1) => ?_, fun m => ⟨fun _ => ⟨m, trivial⟩, rfl⟩⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact Subtype.ext h

/-- The element at the module colour and the identity. -/
theorem element_ofModule (h : nerveEquiv ((monoidPairing M).app (op ⦋0⦌)
      (nerveEquiv.symm smallModule, nerveEquiv.symm firstArrow)) =
        nerveEquiv ((monoidAlgebra M).app (op ⦋0⦌) (nerveEquiv.symm one)))
    (v : (totals (monoidPairing M)).obj (smallModule, firstArrow)) :
    element (ofModule h v) = valueAt v (0 : Fin 1) (0 : Fin 1) := by
  have hp (i) : part M chosen (smallModule, firstArrow) i = ⊤ := by
    refine part_of_isOccupied (Or.inl ⟨(0 : Fin 1), Set.mem_univ _, ?_⟩)
    exact Subsingleton.elim (α := Fin 1) _ _
  have hz : (⟨1, part M (σ := Under.forget one) chosen (smallModule, firstArrow)⟩ :
      Σ n, Fin n → AddSubmonoid M) = ⟨1, fun _ => ⊤⟩ := congrArg (Sigma.mk 1) (funext hp)
  refine (coe_total_map_eqToHom hz h v (0 : Fin 1)).trans ?_
  exact congrArg (fun i => Subtype.val (p := fun m => m ∈ part M (σ := Under.forget one) chosen
    (smallModule, firstArrow) i) (v i)) (Subsingleton.elim (α := Fin 1) _ _)

/-- The total sets of the action of the monoid on itself are an action. -/
theorem isSplit_monoidPairing : IsSplit (totals (monoidPairing M)) :=
  (isAction_totals isPointed_arrows rfl (isPointedAction_selfAction M chosen_map exists_chosen
    subsingleton_chosen fun f hf => (mk₁_mem_inertArrows f).1 hf) Under.mkIdInitial).toIsSplit

/-- The elements that act at the identity are those of the monoid. -/
theorem bijective_valueAt : Function.Bijective
    fun u : (totals (monoidPairing M)).obj (SmallFamily.algebra, firstArrow) =>
      valueAt u (0 : Fin 1) (0 : Fin 1) := by
  have hi (i : Fin 1) : i = finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) :=
    Subsingleton.elim (α := Fin 1) _ _
  have hp (i) : part M chosen (SmallFamily.algebra, firstArrow) i = ⊤ :=
    part_of_isOccupied (Or.inr ⟨(0 : Fin 1), congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩)
  refine ⟨fun u u' h => funext fun i => ?_, fun m => ⟨fun i => ⟨m, ?_⟩, rfl⟩⟩
  · obtain rfl := hi i
    exact Subtype.ext h
  · exact (hp i).symm ▸ AddSubmonoid.mem_top m

/-- Exactly one element of the monoid acts by adding `m`. -/
theorem existsUnique_actsThrough (h : nerveEquiv ((monoidPairing M).app (op ⦋0⦌)
      (nerveEquiv.symm smallModule, nerveEquiv.symm firstArrow)) =
        nerveEquiv ((monoidAlgebra M).app (op ⦋0⦌) (nerveEquiv.symm one))) {α} (m : M)
    (hα : ∀ y, element (α y) = m + element y) : ∃! u, ActsThrough h u α := by
  have key (x : (totals (monoidPairing M)).obj (SmallFamily.pair, firstArrow)) :
      element (ofModule h (onFamily _ firstArrow SmallFamily.action x)) =
        valueAt (onFamily _ firstArrow SmallFamily.toAlgebra x) (0 : Fin 1) (0 : Fin 1) +
          element (ofModule h (onFamily _ firstArrow SmallFamily.projection x)) := by
    rw [element_ofModule, element_ofModule]
    exact (valueAt_action x (0 : Fin 1)).trans (congrArg₂ (· + ·)
      (valueAt_toAlgebra x (0 : Fin 1)).symm (valueAt_projection x (0 : Fin 1)).symm)
  obtain ⟨u, hu⟩ := bijective_valueAt.2 m
  refine ⟨u, fun x hx => bijective_element.1 ?_, fun u' hu' => bijective_valueAt.1 ?_⟩
  · rw [key, hα, hx]
    exact congrArg (· + _) hu
  · obtain ⟨y, hy⟩ := bijective_element.2 (0 : M)
    obtain ⟨v, rfl⟩ := (bijective_ofModule h).2 y
    obtain ⟨x, hx⟩ := (isSplit_monoidPairing.bijective firstArrow).2 (u', v)
    have h₁ : onFamily _ firstArrow SmallFamily.toAlgebra x = u' := congrArg Prod.fst hx
    have h₂ : onFamily _ firstArrow SmallFamily.projection x = v := congrArg Prod.snd hx
    have e := (key x).symm.trans ((congrArg element (hu' x h₁)).trans (hα _))
    rw [h₁, h₂, hy, add_zero, add_zero] at e
    exact e.trans hu.symm

end FurtherNotions.SetEndomorphisms

end
