import Canon.Models.FurtherTheory.FirstVertex.Families
import Canon.Lemmas.SSet.HomSpaceKanComplex

/-!
# The end of pairs is a trivial fibration

For every simplicial set `X` and quasicategory `E` the map that sends a pair over `X` to its end
lifts against all monomorphisms.

## Main results

* `CobordismGeneral.FirstVertex.rlp_endMap`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open CobordismGeneral.Localisation CobordismGeneral.Determined HomotopicalAlgebra

noncomputable section

namespace CobordismGeneral.FirstVertex

variable {X Y K L E : SSet.{u}}

/-- A map to pairs is determined by its pair. -/
theorem pairOfHom_injective :
    Function.Injective (pairOfHom : (K ⟶ (pairs E).obj (op X)) → Pair X K E) :=
  Function.LeftInverse.injective toHom_pairOfHom

/-- The map of the categories of elements of an injective map is injective on chains. -/
theorem elementsMap_injective (i : Y ⟶ X) (hi : ∀ l, Function.Injective (i.app l))
    (l : SimplexCategoryᵒᵖ) : Function.Injective ((elementsMap i).app l) := by
  intro y y' h
  let G := CategoryOfElements.map i
  have : G.Faithful := ⟨fun h => Subtype.ext (congrArg Subtype.val h :)⟩
  have hobj : Function.Injective G.obj := by
    rintro ⟨a, x⟩ ⟨b, x'⟩ e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    exact congrArg (Sigma.mk a) (hi a (eq_of_heq e))
  refine CategoryTheory.Functor.ext
    (fun k => hobj (CategoryTheory.Functor.congr_obj h k)) fun k k' f => G.map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom h f

/-- The pair of a map restricts to the parameters. -/
theorem sectionPair_restrict {m : ℕ} (F : nerve (Δ[m] : SSet.{u}).Elements ⊗ K ⟶ E)
    (hF : InvertsFixing F) (j : L ⟶ K) :
    (sectionPair F hF).restrict (𝟙 _) j =
      sectionPair (restrictMap (𝟙 _) j F) (hF.restrictMap _ _) := by
  apply Pair.ext' <;> intros <;> rfl

/-- A simplex of `Δ[k] ⊗ Δ[1]` on the boundary lies over an end or over the boundary. -/
theorem mem_unionProd_boundary {k : ℕ} {l : SimplexCategoryᵒᵖ}
    (x : (Δ[k] ⊗ Δ[1] : SSet.{u}).obj l)
    (hx : x ∈ (Subcomplex.unionProd ∂Δ[k] ∂Δ[1]).obj l) :
    x.1 ∈ (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).obj l ∨ ∃ v, x.2 = stdSimplex.const 1 v l := by
  rcases (Subcomplex.mem_unionProd_iff _ _ x).1 hx with h | h
  · obtain ⟨v, hv⟩ := SSet.HomSpaceKan.exists_boundary_eq ⟨x.2, h⟩
    exact Or.inr ⟨v, eq_stdSimplex_const _ hv⟩
  · exact Or.inl h

/-- A cylinder of maps on the boundary of a simplex, with maps on the simplex at its two ends,
lifts against a map that has the right lifting property for all monomorphisms. -/
theorem exists_lift_cylinder {W W' : SSet.{u}} {π : W ⟶ W'}
    (hπ : (MorphismProperty.monomorphisms SSet.{u}).rlp π) {k : ℕ}
    (side : (∂Δ[k] : SSet.{u}) ⊗ Δ[1] ⟶ W) (e₀ e₁ : Δ[k] ⟶ W) (bottom : Δ[k] ⊗ Δ[1] ⟶ W')
    (h₀ : ι₀ ≫ side = ∂Δ[k].ι ≫ e₀) (h₁ : ι₁ ≫ side = ∂Δ[k].ι ≫ e₁)
    (w : side ≫ π = ∂Δ[k].ι ▷ Δ[1] ≫ bottom) (w₀ : e₀ ≫ π = ι₀ ≫ bottom)
    (w₁ : e₁ ≫ π = ι₁ ≫ bottom) :
    ∃ H : Δ[k] ⊗ Δ[1] ⟶ W, ∂Δ[k].ι ▷ Δ[1] ≫ H = side ∧ ι₀ ≫ H = e₀ ∧ ι₁ ≫ H = e₁ ∧
      H ≫ π = bottom := by
  let j : (∂Δ[k] : SSet.{u}) ⟶ Δ[k] := ∂Δ[k].ι
  let ends : Fin 2 → (Δ[k] ⟶ Δ[k] ⊗ Δ[1]) := ![ι₀, ι₁]
  have hends : ∀ v l (κ : (Δ[k] : SSet.{u}).obj l),
      (ends v).app l κ = (κ, stdSimplex.const 1 v l) :=
    Fin.forall_fin_two.2 ⟨fun _ κ => ι₀_app κ, fun _ κ => ι₁_app κ⟩
  let P : Option (Fin 2) → SSet.{u} := fun o => match o with
    | none => (∂Δ[k] : SSet.{u}) ⊗ Δ[1]
    | some _ => Δ[k]
  let p : ∀ o, P o ⟶ Δ[k] ⊗ Δ[1] := fun o => match o with
    | none => j ▷ Δ[1]
    | some v => ends v
  let g : ∀ o, P o ⟶ W := fun o => match o with
    | none => side
    | some v => ![e₀, e₁] v
  have mixed : ∀ v l (x : (P none).obj l) (y : (P (some v)).obj l),
      (p none).app l x = (p (some v)).app l y → (g none).app l x = (g (some v)).app l y := by
    rintro v l ⟨κ, t⟩ y e
    obtain ⟨hκ, ht⟩ := Prod.mk.inj (e.trans (hends v l y))
    obtain rfl : t = stdSimplex.const 1 v l := ht
    obtain rfl : j.app l κ = y := hκ
    revert v
    exact Fin.forall_fin_two.2
      ⟨fun _ => (congrArg (side.app l) (ι₀_app κ)).symm.trans
        (congrArg (fun φ : (∂Δ[k] : SSet.{u}) ⟶ W => φ.app l κ) h₀),
      fun _ => (congrArg (side.app l) (ι₁_app κ)).symm.trans
        (congrArg (fun φ : (∂Δ[k] : SSet.{u}) ⟶ W => φ.app l κ) h₁)⟩
  have agree : ∀ o o' l (x : (P o).obj l) (y : (P o').obj l),
      (p o).app l x = (p o').app l y → (g o).app l x = (g o').app l y := by
    rintro (_ | v) (_ | v') l x y e
    · exact congrArg ((g none).app l)
        (Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg Prod.snd e :))
    · exact mixed v' l x y e
    · exact (mixed v l y x e.symm).symm
    · obtain ⟨hκ, hv⟩ := Prod.mk.inj ((hends v l x).symm.trans (e.trans (hends v' l y)))
      obtain rfl : x = y := hκ
      obtain rfl : v = v' := congrArg (fun t => SSet.stdSimplex.asOrderHom t 0) hv
      rfl
  let D := Subcomplex.unionProd (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex) ∂Δ[1]
  have cover : ∀ l, ∀ x ∈ D.obj l, ∃ o y, (p o).app l y = x := by
    intro l x hx
    rcases mem_unionProd_boundary x hx with h | ⟨v, hv⟩
    · exact ⟨none, (⟨x.1, h⟩, x.2), rfl⟩
    · exact ⟨some v, x.1, (hends v l x.1).trans (Prod.ext rfl hv.symm)⟩
  obtain ⟨d, hd⟩ := exists_desc_of_family p g agree D cover
  have hw : ∀ o, g o ≫ π = p o ≫ bottom := by
    rintro (_ | v)
    · exact w
    · revert v
      exact Fin.forall_fin_two.2 ⟨w₀, w₁⟩
  have := hπ D.ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq d D.ι π bottom := ⟨by
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨x, hx⟩ := x
    obtain ⟨o, y, rfl⟩ := cover l x hx
    exact (congrArg (π.app l) (hd o l y hx)).trans
      (congrArg (fun φ : P o ⟶ W' => φ.app l y) (hw o))⟩
  have hp : ∀ o, (∀ l (y : (P o).obj l), (p o).app l y ∈ D.obj l) → p o ≫ sq.lift = g o :=
    fun o ho => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun y =>
      (congrArg (fun φ : (D : SSet.{u}) ⟶ W => φ.app l ⟨(p o).app l y, ho l y⟩) sq.fac_left).trans
        (hd o l y (ho l y))
  have hmem : ∀ v l (y : (Δ[k] : SSet.{u}).obj l), (ends v).app l y ∈ D.obj l := fun v l y => by
    rw [hends v l y]
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl fun hsurj => ?_)
    obtain ⟨q, hq⟩ := hsurj (1 - v)
    have hv : v = 1 - v := hq
    exact absurd hv ((Fin.forall_fin_two.2 ⟨by decide, by decide⟩ : ∀ w : Fin 2, w ≠ 1 - w) v)
  exact ⟨sq.lift, hp none fun l y => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr y.1.2),
    hp (some 0) (hmem 0), hp (some 1) (hmem 1), sq.fac_right⟩

variable [E.Quasicategory]

/-- A homotopy of pairs on the boundary of the parameters, between the restrictions of two pairs
with the same end, extends to a homotopy with constant end between these pairs, once the end of
pairs lifts against monomorphisms. -/
theorem exists_pair_cylinder {Z : SSet.{u}}
    (hZ : (MorphismProperty.monomorphisms SSet.{u}).rlp ((endMap E).app (op Z))) {k : ℕ}
    (β : Δ[k] ⟶ (inverting E).obj (op Z)) (h : Pair Z ((∂Δ[k] : SSet.{u}) ⊗ Δ[1]) E)
    (q₀ q₁ : Pair Z Δ[k] E) (h₀ : h.restrict (𝟙 _) ι₀ = q₀.restrict (𝟙 _) ∂Δ[k].ι)
    (h₁ : h.restrict (𝟙 _) ι₁ = q₁.restrict (𝟙 _) ∂Δ[k].ι)
    (hfin : h.fin = restrictMap (𝟙 _) (∂Δ[k].ι ▷ Δ[1] ≫ fst _ _) (mapOfHom β))
    (hq₀ : q₀.fin = mapOfHom β) (hq₁ : q₁.fin = mapOfHom β) :
    ∃ H : Pair Z (Δ[k] ⊗ Δ[1]) E, H.restrict (𝟙 _) (∂Δ[k].ι ▷ Δ[1]) = h ∧
      H.restrict (𝟙 _) ι₀ = q₀ ∧ H.restrict (𝟙 _) ι₁ = q₁ ∧
      H.fin = restrictMap (𝟙 _) (fst _ _) (mapOfHom β) := by
  obtain ⟨H, hH, hH₀, hH₁, hHend⟩ := exists_lift_cylinder hZ h.toHom q₀.toHom q₁.toHom
    (fst _ _ ≫ β)
    (pairOfHom_injective (by
      rw [pairOfHom_comp, pairOfHom_comp, pairOfHom_toHom, pairOfHom_toHom, h₀]))
    (pairOfHom_injective (by
      rw [pairOfHom_comp, pairOfHom_comp, pairOfHom_toHom, pairOfHom_toHom, h₁]))
    (mapOfHom_injective (by
      rw [← fin_pairOfHom, pairOfHom_toHom, hfin, ← Category.assoc]
      exact (mapOfHom_comp _ β).symm))
    (mapOfHom_injective (by
      rw [← fin_pairOfHom, pairOfHom_toHom, hq₀, ι₀_fst_assoc]))
    (mapOfHom_injective (by
      rw [← fin_pairOfHom, pairOfHom_toHom, hq₁, ι₁_fst_assoc]))
  refine ⟨pairOfHom H, ?_, ?_, ?_, by rw [fin_pairOfHom, hHend, mapOfHom_comp]⟩
  · rw [← pairOfHom_comp, hH, pairOfHom_toHom]
  · rw [← pairOfHom_comp, hH₀, pairOfHom_toHom]
  · rw [← pairOfHom_comp, hH₁, pairOfHom_toHom]

/-- Homotopies of pairs over the boundary of the parameters and over the boundary of a simplex,
agreeing where they meet, extend to the simplex and its parameters. -/
theorem exists_boundary_extension {n k : ℕ} (σ : Pair Δ[n] Δ[k] E)
    (ha : Pair Δ[n] ((∂Δ[k] : SSet.{u}) ⊗ Δ[1]) E)
    (hc : Pair (∂Δ[n] : SSet.{u}) (Δ[k] ⊗ Δ[1]) E)
    (ha₁ : ha.restrict (𝟙 _) ι₁ = σ.restrict (𝟙 _) ∂Δ[k].ι)
    (hc₁ : hc.restrict (𝟙 _) ι₁ = σ.restrict ∂Δ[n].ι (𝟙 _))
    (haFin : ∀ l y κ t, ha.fin.app l (y, (κ, t)) = σ.fin.app l (y, ∂Δ[k].ι.app l κ))
    (hcFin : ∀ l y κ t,
      hc.fin.app l (y, (κ, t)) = σ.fin.app l ((elementsMap ∂Δ[n].ι).app l y, κ))
    (hsame : hc.restrict (𝟙 _) (∂Δ[k].ι ▷ Δ[1]) = ha.restrict ∂Δ[n].ι (𝟙 _)) :
    ∃ R : Pair Δ[n] (Δ[k] ⊗ Δ[1]) E,
      (∀ l y κ t, R.fin.app l (y, (κ, t)) = σ.fin.app l (y, κ)) ∧
      R.restrict (𝟙 _) (∂Δ[k].ι ▷ Δ[1]) = ha ∧ R.restrict ∂Δ[n].ι (𝟙 _ ▷ Δ[1]) = hc := by
  let i : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] := ∂Δ[n].ι
  let j : (∂Δ[k] : SSet.{u}) ⟶ Δ[k] := ∂Δ[k].ι
  let Y : Bool → SSet.{u} := fun o => match o with
    | false => Δ[n]
    | true => (∂Δ[n] : SSet.{u})
  let L : Bool → SSet.{u} := fun o => match o with
    | false => (∂Δ[k] : SSet.{u})
    | true => Δ[k]
  let iY : ∀ o, Y o ⟶ Δ[n] := fun o => match o with
    | false => 𝟙 _
    | true => i
  let fL : ∀ o, L o ⟶ Δ[k] := fun o => match o with
    | false => j
    | true => 𝟙 _
  let piece : ∀ o, Pair (Y o) (L o ⊗ Δ[1]) E := fun o => match o with
    | false => ha
    | true => hc
  obtain ⟨R, -, hRc, hR⟩ := exists_pair_extension σ iY fL piece
    (by
      rintro (_ | _)
      · exact ha₁
      · exact hc₁)
    (by
      rintro (_ | _) l y κ t
      · exact haFin l y κ t
      · exact hcFin l y κ t)
    (by
      rintro (_ | _) (_ | _) l x x' κ κ' t hx hκ
      · obtain rfl : x = x' := hx
        obtain rfl : κ = κ' := Subtype.ext hκ
        rfl
      · obtain rfl : x = i.app l x' := hx
        obtain rfl : j.app l κ = κ' := hκ
        exact (congrArg (fun q : Pair _ _ E => q.base.app l (x', (κ, t))) hsame).symm
      · obtain rfl : i.app l x = x' := hx
        obtain rfl : κ = j.app l κ' := hκ
        exact congrArg (fun q : Pair _ _ E => q.base.app l (x, (κ', t))) hsame
      · obtain rfl : x = x' := Subtype.ext hx
        obtain rfl : κ = κ' := hκ
        rfl)
    (by
      rintro (_ | _) (_ | _) l y y' a κ κ' t hy hκ
      · obtain rfl : y = y' := hy
        obtain rfl : κ = κ' := Subtype.ext hκ
        rfl
      · obtain rfl : y = (elementsMap i).app l y' := hy
        obtain rfl : j.app l κ = κ' := hκ
        exact (congrArg (fun q : Pair _ _ E => q.path.app l ((y', a), (κ, t))) hsame).symm
      · obtain rfl : (elementsMap i).app l y = y' := hy
        obtain rfl : κ = j.app l κ' := hκ
        exact congrArg (fun q : Pair _ _ E => q.path.app l ((y, a), (κ', t))) hsame
      · obtain rfl : y = y' := elementsMap_injective i (fun _ _ _ h => Subtype.ext h) l hy
        obtain rfl : κ = κ' := hκ
        rfl)
  exact ⟨R, hRc, hR false, hR true⟩

/-- Over part of the parameters, a pair whose end is the restriction of `F` compares with the
restricted section pair of `F`. -/
theorem exists_comparison_sectionPair_restrict {m : ℕ}
    {F : nerve (Δ[m] : SSet.{u}).Elements ⊗ K ⟶ E} (hF : InvertsFixing F) (j : L ⟶ K) (u : Pair (Δ[m] : SSet.{u}) L E)
    (hu : u.fin = restrictMap (𝟙 _) j F) :
    ∃ ha, IsComparison ha u ((sectionPair F hF).restrict (𝟙 _) j) := by
  obtain ⟨ha, hha⟩ := exists_homotopy_sectionPair u
  refine ⟨ha, ?_⟩
  convert hha using 1
  rw [sectionPair_restrict]
  congr 1
  exact hu.symm

/-- **The step over a simplex.** Once the end of pairs over `∂Δ[n]` lifts against monomorphisms,
a boundary of pairs over `Δ[n]` with compatible fillings of its end and over `∂Δ[n]` has a filling
that induces both. -/
theorem exists_filling (n : ℕ)
    (hn : ∀ k, HasLiftingProperty (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι
      ((endMap E).app (op (∂Δ[n] : SSet.{u}))))
    (k : ℕ) (a : (∂Δ[k] : SSet.{u}) ⟶ (pairs E).obj (op Δ[n]))
    (b : Δ[k] ⟶ (inverting E).obj (op Δ[n]))
    (c : Δ[k] ⟶ (pairs E).obj (op (∂Δ[n] : SSet.{u})))
    (w₁ : a ≫ (endMap E).app _ = ∂Δ[k].ι ≫ b)
    (w₂ : a ≫ (pairs E).map ∂Δ[n].ι.op = ∂Δ[k].ι ≫ c)
    (w₃ : b ≫ (inverting E).map ∂Δ[n].ι.op = c ≫ (endMap E).app _) :
    ∃ f : Δ[k] ⟶ (pairs E).obj (op Δ[n]), ∂Δ[k].ι ≫ f = a ∧ f ≫ (endMap E).app _ = b ∧
      f ≫ (pairs E).map ∂Δ[n].ι.op = c := by
  let i : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] := ∂Δ[n].ι
  let j : (∂Δ[k] : SSet.{u}) ⟶ Δ[k] := ∂Δ[k].ι
  let pa := pairOfHom a
  let pc := pairOfHom c
  let F := mapOfHom b
  let hF := invertsFixing_mapOfHom b
  let σ := sectionPair F hF
  have h₁ : pa.fin = restrictMap (𝟙 _) j F := by
    rw [fin_pairOfHom, w₁, mapOfHom_comp]
  have h₂ : pa.restrict i (𝟙 _) = pc.restrict (𝟙 _) j := by
    rw [← pairOfHom_map, w₂, pairOfHom_comp]
  have h₃ : restrictMap i (𝟙 _) F = pc.fin := by
    rw [← mapOfHom_map, w₃, fin_pairOfHom]
  have hσ : ∀ l y κ, σ.fin.app l (y, κ) = F.app l (y, κ) := fun l y κ => sectionPair_fin F hF y κ
  -- the comparison over the boundary of the parameters
  obtain ⟨ha, hha⟩ := exists_comparison_sectionPair_restrict hF j pa h₁
  -- the comparison over the boundary of the simplex
  have hZ : (MorphismProperty.monomorphisms SSet.{u}).rlp
      ((endMap E).app (op (∂Δ[n] : SSet.{u}))) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    exact hn m
  have hβ : mapOfHom (b ≫ (inverting E).map i.op) = restrictMap i (𝟙 _) F := mapOfHom_map i b
  obtain ⟨hc, hside, hc₀, hc₁, hcFin⟩ := exists_pair_cylinder hZ (b ≫ (inverting E).map i.op)
    (ha.restrict i (𝟙 _)) pc (σ.restrict i (𝟙 _))
    (by
      refine Eq.trans ?_ h₂
      rw [← hha.1, Pair.restrict_restrict, Pair.restrict_restrict]
      apply Pair.ext' <;> intros <;> rfl)
    (by
      refine Eq.trans (b := (σ.restrict (𝟙 _) j).restrict i (𝟙 _)) ?_ ?_
      · rw [← hha.2.1, Pair.restrict_restrict, Pair.restrict_restrict]
        apply Pair.ext' <;> intros <;> rfl
      · apply Pair.ext' <;> intros <;> rfl)
    (by
      rw [hβ]
      refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => ?_
      obtain ⟨y, κ, t⟩ := z
      exact (Pair.restrict_fin i (𝟙 _) ha y (κ, t)).trans
        ((hha.2.2 l _ κ t).trans ((Pair.restrict_fin (𝟙 _) j σ _ κ).trans (hσ l _ _))))
    (h₃.symm.trans hβ.symm)
    (by
      rw [hβ]
      refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => ?_
      obtain ⟨y, κ⟩ := z
      exact (Pair.restrict_fin i (𝟙 _) σ y κ).trans (hσ l _ κ))
  -- the extension
  obtain ⟨R, hRc, hRa, hRi⟩ := exists_boundary_extension σ ha hc hha.2.1 hc₁
    (fun l y κ t => (hha.2.2 l y κ t).trans (Pair.restrict_fin (𝟙 _) j σ y κ))
    (fun l y κ t => by
      rw [hcFin, hβ]
      exact (hσ l _ _).symm)
    hside
  refine ⟨(R.restrict (𝟙 _) ι₀).toHom, pairOfHom_injective ?_, mapOfHom_injective ?_,
    pairOfHom_injective ?_⟩
  · rw [pairOfHom_comp, pairOfHom_toHom, Pair.restrict_restrict, ← ι₀_comp]
    refine Eq.trans ?_ hha.1
    rw [← hRa, Pair.restrict_restrict]
  · rw [← fin_pairOfHom, pairOfHom_toHom]
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => ?_
    obtain ⟨y, κ⟩ := z
    refine (Pair.restrict_fin (𝟙 _) ι₀ R y κ).trans ?_
    refine (congrArg (fun k' => R.fin.app l (y, k')) (ι₀_app κ)).trans ?_
    exact (hRc l y κ _).trans (hσ l y κ)
  · rw [pairOfHom_map, pairOfHom_toHom, Pair.restrict_restrict]
    refine Eq.trans ?_ hc₀
    rw [← hRi, Pair.restrict_restrict]
    apply Pair.ext' <;> intros <;> rfl

/-- **The end of pairs is a trivial fibration.** -/
theorem rlp_endMap (X : SSet.{u}) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((endMap E).app (op X)) :=
  rlp_app (endMap E) isDetermined_pairs isDetermined_inverting exists_filling X

end CobordismGeneral.FirstVertex
