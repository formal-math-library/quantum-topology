import Canon.Models.FurtherTheory.FirstVertex.Pairs
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.InfinityCat.NerveHomotopy

/-!
# Pairs over a standard simplex

Over `Δ[m]` the section of the first vertex map by final faces turns a map on the nerve of the
category of elements that inverts the operators fixing first vertices into a pair with that end,
and every pair is homotopic, with constant end, to the one of its end.

## Main results

* `CobordismGeneral.FirstVertex.sectionPair`
* `CobordismGeneral.FirstVertex.exists_homotopy_sectionPair`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat.LocalizationExistence CobordismGeneral.Localisation

noncomputable section

namespace CobordismGeneral.FirstVertex

/-- A map out of the nerve of the category of elements, with parameters, inverts the operators
that fix first vertices. -/
def InvertsFixing {X K E : SSet.{u}} (F : nerve X.Elements ⊗ K ⟶ E) : Prop :=
  ∀ e, FixesFirst X e → ∀ κ : K _⦋0⦌, E.IsInvertibleEdge (F.app _ (e, deg κ))

/-- The end of a pair inverts the operators that fix first vertices. -/
theorem Pair.invertsFixing_fin {X K E : SSet.{u}} [E.Quasicategory] (p : Pair X K E) :
    InvertsFixing p.fin :=
  fun _ he κ => p.fin_invertible he κ

section Interval

variable {l : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj l)

/-- The larger of two points of the interval. -/
def sup : Δ[1] ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) :=
  InfinityCat.mapOfPair ⟨fun p => p.1 ⊔ p.2, fun _ _ h => sup_le_sup h.1 h.2⟩

/-- The vertices of the larger of two points. -/
theorem asOrderHom_sup (a : (Δ[1] : SSet.{u}).obj l) (k : Fin (l.unop.len + 1)) :
    stdSimplex.asOrderHom (sup.app l (a, t)) k =
      stdSimplex.asOrderHom a k ⊔ stdSimplex.asOrderHom t k :=
  rfl

/-- The larger of `1` and a point is `1`. -/
theorem sup_one_left : sup.app l (stdSimplex.const 1 1 l, t) = stdSimplex.const 1 1 l :=
  eq_stdSimplex_const _ fun k => (asOrderHom_sup t _ k).trans (max_eq_left (Fin.le_last _))

/-- The larger of a point and `1` is `1`. -/
theorem sup_one_right : sup.app l (t, stdSimplex.const 1 1 l) = stdSimplex.const 1 1 l :=
  eq_stdSimplex_const _ fun k => (asOrderHom_sup _ t k).trans (max_eq_right (Fin.le_last _))

/-- The larger of `0` and a point is that point. -/
theorem sup_zero_left : sup.app l (stdSimplex.const 1 0 l, t) = t :=
  SSet.stdSimplex.ext _ _ fun k => (asOrderHom_sup t _ k).trans (max_eq_right (Fin.zero_le _))

/-- The larger of a point and `0` is that point. -/
theorem sup_zero_right : sup.app l (t, stdSimplex.const 1 0 l) = t :=
  SSet.stdSimplex.ext _ _ fun k => (asOrderHom_sup _ t k).trans (max_eq_left (Fin.zero_le _))

end Interval

variable {m : ℕ} {L E : SSet.{u}}

/-- The comparison homotopy of the section with the identity. -/
abbrev counitHomotopy (m : ℕ) :
    nerve (Δ[m] : SSet.{u}).Elements ⊗ Δ[1] ⟶ nerve (Δ[m] : SSet.{u}).Elements :=
  InfinityCat.nerveHomotopy (counit m)

/-- The comparison starts at the section. -/
theorem counitHomotopy_zero {l : SimplexCategoryᵒᵖ}
    (y : (nerve (Δ[m] : SSet.{u}).Elements).obj l) :
    (counitHomotopy m).app l (y, stdSimplex.const 1 0 l) =
      (sectionMap m).app l ((firstVertex (Δ[m] : SSet.{u})).app l y) := by
  refine Eq.trans ?_ ((congrArg (fun φ => φ.app l y) ((InfinityCat.ι₀_nerveHomotopy
    (counit.{u} m)).trans (firstVertex_sectionMap m).symm)))
  exact congrArg (fun t => (counitHomotopy m).app l (y, t))
    (eq_stdSimplex_const _ fun _ => rfl).symm

/-- The comparison ends at the identity. -/
theorem counitHomotopy_one {l : SimplexCategoryᵒᵖ}
    (y : (nerve (Δ[m] : SSet.{u}).Elements).obj l) :
    (counitHomotopy m).app l (y, stdSimplex.const 1 1 l) = y := by
  refine Eq.trans ?_ (congrArg (fun φ => φ.app l y) (InfinityCat.ι₁_nerveHomotopy (counit.{u} m)))
  exact congrArg (fun t => (counitHomotopy m).app l (y, t))
    (eq_stdSimplex_const _ fun _ => rfl).symm

/-- The section is a section, on simplices. -/
theorem firstVertex_app_sectionMap {l : SimplexCategoryᵒᵖ} (x : (Δ[m] : SSet.{u}).obj l) :
    (firstVertex (Δ[m] : SSet.{u})).app l ((sectionMap m).app l x) = x :=
  congrArg (fun φ : (Δ[m] : SSet.{u}) ⟶ Δ[m] => φ.app l x) (sectionMap_firstVertex m)

/-- Maps to a standard simplex that agree on vertices are equal. -/
theorem hom_ext_stdSimplex {Z : SSet.{u}} (f g : Z ⟶ Δ[m])
    (h : ∀ z, f.app (op ⦋0⦌) z = g.app (op ⦋0⦌) z) : f = g := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z =>
    SSet.stdSimplex.ext _ _ fun k => ?_
  have e := h (Z.map (SimplexCategory.const ⦋0⦌ l.unop k).op z)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at e
  exact congrArg (fun z => stdSimplex.asOrderHom z 0) e

/-- The comparison does not move first vertices. -/
theorem firstVertex_counitHomotopy {l : SimplexCategoryᵒᵖ}
    (y : (nerve (Δ[m] : SSet.{u}).Elements).obj l) (t : (Δ[1] : SSet.{u}).obj l) :
    (firstVertex (Δ[m] : SSet.{u})).app l ((counitHomotopy m).app l (y, t)) =
      (firstVertex (Δ[m] : SSet.{u})).app l y := by
  refine congrArg (fun φ : nerve (Δ[m] : SSet.{u}).Elements ⊗ Δ[1] ⟶ Δ[m] => φ.app l (y, t))
    (hom_ext_stdSimplex (counitHomotopy m ≫ firstVertex _) (fst _ _ ≫ firstVertex _) ?_)
  rintro ⟨z, s⟩
  obtain ⟨v, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
  have hs : (stdSimplex.obj₀Equiv.symm v : (Δ[1] : SSet.{u}) _⦋0⦌) = stdSimplex.const 1 v _ :=
    SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl
  change (firstVertex (Δ[m] : SSet.{u})).app _ ((counitHomotopy m).app _
    (z, (stdSimplex.obj₀Equiv.symm v : (Δ[1] : SSet.{u}) _⦋0⦌))) = (firstVertex _).app _ z
  rw [hs]
  have hv : v = 0 ∨ v = 1 := by fin_cases v <;> simp
  rcases hv with rfl | rfl
  · rw [counitHomotopy_zero, firstVertex_app_sectionMap]
  · rw [counitHomotopy_one]

/-- The comparison has components that fix first vertices. -/
theorem fixesFirst_counitHomotopy (y : (nerve (Δ[m] : SSet.{u}).Elements) _⦋0⦌) :
    FixesFirst (Δ[m] : SSet.{u}) ((counitHomotopy m).app _ (deg y, interval)) := by
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective y
  have e : (counitHomotopy m).app (op ⦋1⦌) (deg (nerveEquiv.symm j), interval) =
      ComposableArrows.mk₁ ((counit.{u} m).app j) :=
    InfinityCat.component_nerveHomotopy (counit.{u} m) j
  rw [e]
  exact counit_app_zero m j

/-- The pair of a map that inverts the operators fixing first vertices, by the section. -/
def sectionPair (F : nerve (Δ[m] : SSet.{u}).Elements ⊗ L ⟶ E) (hF : InvertsFixing F) :
    Pair (Δ[m] : SSet.{u}) L E where
  base := (sectionMap m ▷ L) ≫ F
  path := (counitHomotopy m ▷ L) ≫ F
  path_zero l y κ := congrArg (fun z => F.app l (z, κ)) (counitHomotopy_zero y)
  invertible y κ := hF _ (fixesFirst_counitHomotopy y) κ

/-- The end of the pair of a map is the map. -/
theorem sectionPair_fin (F : nerve (Δ[m] : SSet.{u}).Elements ⊗ L ⟶ E) (hF : InvertsFixing F)
    {l : SimplexCategoryᵒᵖ} (y : (nerve (Δ[m] : SSet.{u}).Elements).obj l) (κ : L.obj l) :
    (sectionPair F hF).fin.app l (y, κ) = F.app l (y, κ) :=
  ((sectionPair F hF).fin_app y κ).trans
    (congrArg (fun z => F.app l (z, κ)) (counitHomotopy_one y))

/-- A homotopy of pairs with constant end. -/
def IsComparison {X K : SSet.{u}} (p : Pair X (K ⊗ Δ[1]) E) (u v : Pair X K E) : Prop :=
  p.restrict (𝟙 X) ι₀ = u ∧ p.restrict (𝟙 X) ι₁ = v ∧
    ∀ l y κ t, p.fin.app l (y, (κ, t)) = v.fin.app l (y, κ)

/-- The pair of a vertex of `Δ[1]` in a restriction along an end. -/
theorem ι₀_app {K : SSet.{u}} {l : SimplexCategoryᵒᵖ} (κ : K.obj l) :
    (ι₀ : K ⟶ K ⊗ Δ[1]).app l κ = (κ, stdSimplex.const 1 0 l) :=
  Prod.ext rfl (eq_stdSimplex_const _ fun _ => rfl)

/-- The same at the other end. -/
theorem ι₁_app {K : SSet.{u}} {l : SimplexCategoryᵒᵖ} (κ : K.obj l) :
    (ι₁ : K ⟶ K ⊗ Δ[1]).app l κ = (κ, stdSimplex.const 1 1 l) :=
  Prod.ext rfl (eq_stdSimplex_const _ fun _ => rfl)

/-- The ends of a comparison have the same end. -/
theorem IsComparison.fin_eq {X K : SSet.{u}} {p : Pair X (K ⊗ Δ[1]) E} {u v : Pair X K E}
    (h : IsComparison p u v) {l : SimplexCategoryᵒᵖ} (y : (nerve X.Elements).obj l)
    (κ : K.obj l) : u.fin.app l (y, κ) = v.fin.app l (y, κ) := by
  rw [← h.1, Pair.restrict_fin, ι₀_app]
  exact h.2.2 l y κ _

/-- A constant homotopy restricted to an end is the pair. -/
theorem restrict_fst_restrict {X K : SSet.{u}} (z : Pair X K E) {e : K ⟶ K ⊗ Δ[1]}
    (he : e ≫ fst K Δ[1] = 𝟙 K) :
    (z.restrict (𝟙 X) (fst K Δ[1])).restrict (𝟙 X) e = z := by
  rw [Pair.restrict_restrict, he, Category.comp_id, Pair.restrict_id]

/-- Two comparisons with the same target give one between their sources. -/
theorem exists_comparison [E.Quasicategory] {X K : SSet.{u}} {z v w : Pair X K E}
    {h : Pair X (K ⊗ Δ[1]) E} {h' : Pair X (K ⊗ Δ[1]) E} (hh : IsComparison h v z)
    (hh' : IsComparison h' w z) : ∃ k, IsComparison k w v := by
  let ends : Fin 2 → (K ⟶ K ⊗ Δ[1]) := ![ι₀, ι₁]
  let pieces : Fin 2 → Pair X (K ⊗ Δ[1]) E := ![h', h]
  have two : ∀ (p : Fin 2 → Prop), p 0 → p 1 → ∀ j, p j := fun p h₀ h₁ j => by
    fin_cases j
    exacts [h₀, h₁]
  have hpieces : ∀ j, (pieces j).restrict (𝟙 X) ι₁ = z ∧
      ∀ l y κ t, (pieces j).fin.app l (y, (κ, t)) = z.fin.app l (y, κ) :=
    two _ hh'.2 hh.2
  let cst := z.restrict (𝟙 X) (fst K Δ[1])
  have hfst : ∀ j, ends j ≫ fst K Δ[1] = 𝟙 K := two _ (ι₀_fst K) (ι₁_fst K)
  have hsnd : ∀ j l (κ : K.obj l), stdSimplex.asOrderHom ((ends j).app l κ).2 0 = j :=
    two _ (fun _ _ => rfl) (fun _ _ => rfl)
  have hends : ∀ j j' l (κ κ' : K.obj l),
      (ends j).app l κ = (ends j').app l κ' → j = j' ∧ κ = κ' := by
    intro j j' l κ κ' e
    refine ⟨((hsnd j l κ).symm.trans (congrArg (fun z => stdSimplex.asOrderHom z.2 0) e)).trans
      (hsnd j' l κ'), ?_⟩
    have h₁ : ((ends j).app l κ).1 = κ := congrArg (fun φ : K ⟶ K => φ.app l κ) (hfst j)
    have h₂ : ((ends j').app l κ').1 = κ' := congrArg (fun φ : K ⟶ K => φ.app l κ') (hfst j')
    exact h₁.symm.trans ((congrArg Prod.fst e).trans h₂)
  have hcst : ∀ j, cst.restrict (𝟙 X) (ends j) = z := fun j => restrict_fst_restrict z (hfst j)
  obtain ⟨P, hP₁, hPc, hP⟩ := exists_pair_extension cst (fun _ => 𝟙 X) ends pieces
    (fun j => (hpieces j).1.trans (hcst j).symm)
    (fun j l y κ t => by
      rw [(hpieces j).2 l y κ t]
      conv_lhs => rw [← hcst j]
      exact Pair.restrict_fin (𝟙 X) (ends j) cst y κ)
    (fun j j' l x x' κ κ' t hx hκ => by
      obtain rfl : x = x' := hx
      obtain ⟨rfl, rfl⟩ := hends j j' l κ κ' hκ
      rfl)
    (fun j j' l y y' a κ κ' t hy hκ => by
      obtain rfl : y = y' := hy
      obtain ⟨rfl, rfl⟩ := hends j j' l κ κ' hκ
      rfl)
  have hP₀' : P.restrict (𝟙 X) ((ι₀ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1]) = h' := hP 0
  have hP₁' : P.restrict (𝟙 X) ((ι₁ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1]) = h := hP 1
  refine ⟨P.restrict (𝟙 X) ι₀, ?_, ?_, fun l y κ t => ?_⟩
  · rw [← hh'.1, ← hP₀', Pair.restrict_restrict, Pair.restrict_restrict, ι₀_comp]
  · rw [← hh.1, ← hP₁', Pair.restrict_restrict, Pair.restrict_restrict, ι₀_comp]
  · refine (Pair.restrict_fin (𝟙 X) ι₀ P y (κ, t)).trans ?_
    refine (congrArg (fun k => P.fin.app l (y, k)) (ι₀_app (K := K ⊗ Δ[1]) (κ, t))).trans ?_
    refine (hPc l y (κ, t) _).trans ?_
    exact (Pair.restrict_fin (𝟙 X) (fst K Δ[1]) z y (κ, t)).trans (hh.fin_eq y κ).symm

/-- The comparison of a pair with itself. -/
theorem isComparison_refl {X K : SSet.{u}} (z : Pair X K E) :
    IsComparison (z.restrict (𝟙 X) (fst K Δ[1])) z z :=
  ⟨Pair.ext' (fun _ _ _ => rfl) (fun _ _ _ => rfl),
    Pair.ext' (fun _ _ _ => rfl) (fun _ _ _ => rfl), fun _ _ _ _ => rfl⟩

/-- A vertex of `L ⊗ Δ[1]` lies over an end. -/
theorem deg_cases (κ : (L ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    deg κ = (deg κ.1, stdSimplex.const 1 0 _) ∨ deg κ = (deg κ.1, stdSimplex.const 1 1 _) := by
  obtain ⟨κ, t⟩ := κ
  obtain ⟨v, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  have hv : v = 0 ∨ v = 1 := by fin_cases v <;> simp
  rcases hv with rfl | rfl
  · exact Or.inl (Prod.ext rfl (deg_vertex 0))
  · exact Or.inr (Prod.ext rfl (deg_vertex 1))

/-- The diagonal of a pair and of the comparison with the section is invertible. -/
theorem Pair.isInvertibleEdge_counit [E.Quasicategory] (u : Pair (Δ[m] : SSet.{u}) L E)
    (z : (nerve (Δ[m] : SSet.{u}).Elements) _⦋0⦌) (κ : L _⦋0⦌) :
    E.IsInvertibleEdge
      (u.path.app _ (((counitHomotopy m).app _ (deg z, interval), interval), deg κ)) := by
  let S : Δ[1] ⊗ Δ[1] ⟶ E :=
    lift (lift (lift (SSet.const z) (fst _ _) ≫ counitHomotopy m) (snd _ _)) (SSet.const κ) ≫ u.path
  refine isInvertibleEdge_diagonal S ?_ ?_
  · refine Eq.subst (motive := E.IsInvertibleEdge) ?_ (isInvertibleEdge_map_const E
      (u.base.app (op ⦋0⦌) ((((firstVertex (Δ[m] : SSet.{u})).app _ z), κ) :
        ((Δ[m] : SSet.{u}) ⊗ L : SSet.{u}) _⦋0⦌)))
    refine (deg_app u.base _).symm.trans (Eq.trans ?_ (u.path_zero _ _ _).symm)
    exact congrArg (fun x => u.base.app (op ⦋1⦌) (x, deg κ))
      ((deg_app _ _).symm.trans (firstVertex_counitHomotopy (deg z) interval).symm)
  · refine Eq.subst (motive := E.IsInvertibleEdge) ?_ (u.invertible z κ)
    exact congrArg (fun z' => u.path.app (op ⦋1⦌) ((z', interval), deg κ))
      (counitHomotopy_one (deg z)).symm

/-- A pair with its homotopy read along the comparison of the section with the identity. -/
def counitPair [E.Quasicategory] (u : Pair (Δ[m] : SSet.{u}) L E) :
    Pair (Δ[m] : SSet.{u}) L E where
  base := u.base
  path := (lift (counitHomotopy m) (snd _ _) ▷ L) ≫ u.path
  path_zero l _ κ := (u.path_zero l _ κ).trans
    (congrArg (fun x => u.base.app l (x, κ)) (firstVertex_counitHomotopy _ _))
  invertible := u.isInvertibleEdge_counit

/-- A pair compares with its reading along the comparison of the section with the identity. -/
theorem exists_isComparison_counitPair [E.Quasicategory] (u : Pair (Δ[m] : SSet.{u}) L E) :
    ∃ h, IsComparison h (counitPair u) u := by
  let N := nerve (Δ[m] : SSet.{u}).Elements
  let ε := counitHomotopy.{u} m
  let a : (N ⊗ Δ[1]) ⊗ (L ⊗ Δ[1]) ⟶ Δ[1] := fst _ _ ≫ snd _ _
  let at' : (N ⊗ Δ[1]) ⊗ (L ⊗ Δ[1]) ⟶ Δ[1] := lift a (snd _ _ ≫ snd _ _) ≫ sup
  let y : (N ⊗ Δ[1]) ⊗ (L ⊗ Δ[1]) ⟶ N := fst _ _ ≫ fst _ _
  let h₁ : Pair (Δ[m] : SSet.{u}) (L ⊗ Δ[1]) E :=
    { base := (_ ◁ fst L Δ[1]) ≫ u.base
      path := lift (lift (lift y at' ≫ ε) a) (snd _ _ ≫ fst _ _) ≫ u.path
      path_zero := fun l z κ => (u.path_zero l _ κ.1).trans
        (congrArg (fun x => u.base.app l (x, κ.1)) (firstVertex_counitHomotopy z _))
      invertible := fun z κ => by
        have hsplit : ∀ s, deg κ = (deg κ.1, s) → sup.app _ (interval, s) = stdSimplex.const 1 1 _ ∨
            sup.app _ (interval, s) = interval → E.IsInvertibleEdge (u.path.app _
              ((ε.app _ (deg z, sup.app _ (interval, (deg κ).2)), interval), deg κ.1)) := by
          rintro s hs (h | h)
          · rw [hs]
            change E.IsInvertibleEdge (u.path.app _
              ((ε.app _ (deg z, sup.app _ (interval, s)), interval), deg κ.1))
            rw [h]
            refine Eq.subst (motive := E.IsInvertibleEdge) ?_ (u.invertible z κ.1)
            exact congrArg (fun z' => u.path.app (op ⦋1⦌) ((z', interval), deg κ.1))
              (counitHomotopy_one (deg z)).symm
          · rw [hs]
            change E.IsInvertibleEdge (u.path.app _
              ((ε.app _ (deg z, sup.app _ (interval, s)), interval), deg κ.1))
            rw [h]
            exact u.isInvertibleEdge_counit z κ.1
        rcases deg_cases κ with h | h
        · exact hsplit _ h (Or.inr (sup_zero_right _))
        · exact hsplit _ h (Or.inl (sup_one_right _)) }
  refine ⟨h₁, Pair.ext' (fun _ _ _ => rfl) fun l z κ => ?_,
    Pair.ext' (fun _ _ _ => rfl) fun l z κ => ?_, fun l z κ t => ?_⟩
  · change u.path.app l ((ε.app l (z.1, sup.app l (z.2, ((ι₀ : L ⟶ _).app l κ).2)), z.2), κ) = _
    rw [ι₀_app, sup_zero_right]
    rfl
  · change u.path.app l ((ε.app l (z.1, sup.app l (z.2, ((ι₁ : L ⟶ _).app l κ).2)), z.2), κ) = _
    rw [ι₁_app, sup_one_right, counitHomotopy_one]
    rfl
  · refine (h₁.fin_app z (κ, t)).trans (Eq.trans ?_ (u.fin_app z κ).symm)
    change u.path.app l
      ((ε.app l (z, sup.app l (stdSimplex.const 1 1 l, t)), stdSimplex.const 1 1 l), κ) = _
    rw [sup_one_left, counitHomotopy_one]

/-- The section of the end of a pair compares with the reading of the pair along the comparison of
the section with the identity. -/
theorem exists_isComparison_counitPair_sectionPair [E.Quasicategory]
    (u : Pair (Δ[m] : SSet.{u}) L E) :
    ∃ h, IsComparison h (counitPair u) (sectionPair u.fin u.invertsFixing_fin) := by
  let N := nerve (Δ[m] : SSet.{u}).Elements
  let ε := counitHomotopy.{u} m
  let a : (N ⊗ Δ[1]) ⊗ (L ⊗ Δ[1]) ⟶ Δ[1] := fst _ _ ≫ snd _ _
  let at' : (N ⊗ Δ[1]) ⊗ (L ⊗ Δ[1]) ⟶ Δ[1] := lift a (snd _ _ ≫ snd _ _) ≫ sup
  let y : (N ⊗ Δ[1]) ⊗ (L ⊗ Δ[1]) ⟶ N := fst _ _ ≫ fst _ _
  let h₂ : Pair (Δ[m] : SSet.{u}) (L ⊗ Δ[1]) E :=
    { base := lift (lift (fst _ _ ≫ sectionMap m) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _) ≫ u.path
      path := lift (lift (lift y a ≫ ε) at') (snd _ _ ≫ fst _ _) ≫ u.path
      path_zero := fun l z κ => by
        change u.path.app l
            ((ε.app l (z, stdSimplex.const 1 0 l), sup.app l (stdSimplex.const 1 0 l, κ.2)), κ.1)
          = u.path.app l
            (((sectionMap m).app l ((firstVertex (Δ[m] : SSet.{u})).app l z), κ.2), κ.1)
        rw [counitHomotopy_zero, sup_zero_left]
      invertible := fun z κ => by
        have hsplit : ∀ s, deg κ = (deg κ.1, s) → sup.app _ (interval, s) = stdSimplex.const 1 1 _ ∨
            sup.app _ (interval, s) = interval → E.IsInvertibleEdge (u.path.app _
              ((ε.app _ (deg z, interval), sup.app _ (interval, (deg κ).2)), deg κ.1)) := by
          rintro s hs (h | h)
          · rw [hs]
            change E.IsInvertibleEdge (u.path.app _
              ((ε.app _ (deg z, interval), sup.app _ (interval, s)), deg κ.1))
            rw [h, ← Pair.fin_app]
            exact u.fin_invertible (fixesFirst_counitHomotopy z) κ.1
          · rw [hs]
            change E.IsInvertibleEdge (u.path.app _
              ((ε.app _ (deg z, interval), sup.app _ (interval, s)), deg κ.1))
            rw [h]
            exact u.isInvertibleEdge_counit z κ.1
        rcases deg_cases κ with h | h
        · exact hsplit _ h (Or.inr (sup_zero_right _))
        · exact hsplit _ h (Or.inl (sup_one_right _)) }
  refine ⟨h₂, Pair.ext' (fun l x κ => ?_) fun l z κ => ?_,
    Pair.ext' (fun l x κ => ?_) fun l z κ => ?_, fun l z κ t => ?_⟩
  · change u.path.app l (((sectionMap m).app l x, ((ι₀ : L ⟶ _).app l κ).2), κ) =
      u.base.app l (x, κ)
    rw [ι₀_app, u.path_zero, firstVertex_app_sectionMap]
  · change u.path.app l ((ε.app l z, sup.app l (z.2, ((ι₀ : L ⟶ _).app l κ).2)), κ) = _
    rw [ι₀_app, sup_zero_right]
    rfl
  · change u.path.app l (((sectionMap m).app l x, ((ι₁ : L ⟶ _).app l κ).2), κ) = _
    rw [ι₁_app, ← Pair.fin_app]
    rfl
  · change u.path.app l ((ε.app l z, sup.app l (z.2, ((ι₁ : L ⟶ _).app l κ).2)), κ) = _
    rw [ι₁_app, sup_one_right, ← Pair.fin_app]
    rfl
  · refine (h₂.fin_app z (κ, t)).trans
      (Eq.trans ?_ ((sectionPair_fin _ _ z κ).trans (u.fin_app z κ)).symm)
    change u.path.app l
      ((ε.app l (z, stdSimplex.const 1 1 l), sup.app l (stdSimplex.const 1 1 l, t)), κ) = _
    rw [sup_one_left, counitHomotopy_one]

/-- **Every pair over a simplex compares with the section of its end.** -/
theorem exists_homotopy_sectionPair [E.Quasicategory] (u : Pair (Δ[m] : SSet.{u}) L E) :
    ∃ k, IsComparison k u (sectionPair u.fin u.invertsFixing_fin) := by
  obtain ⟨h₁, hc₁⟩ := exists_isComparison_counitPair u
  obtain ⟨h₂, hc₂⟩ := exists_isComparison_counitPair_sectionPair u
  obtain ⟨k₁, hk₁⟩ := exists_comparison hc₁ (isComparison_refl u)
  obtain ⟨k₂, hk₂⟩ := exists_comparison hc₂ (isComparison_refl _)
  exact exists_comparison hk₂ hk₁

end CobordismGeneral.FirstVertex
