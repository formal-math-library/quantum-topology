import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplex

/-!
# Mapping simplices are invariant under levelwise weak equivalences

A map of families of subcomplexes which is a weak equivalence at every vertex of the index gives a
weak equivalence of mapping simplices when each simplex has a vertex with smallest members, as its
first one for monotone families.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet.mappingSimplex

open Canon

variable {T K K' : SSet.{u}} {F' : T _⦋0⦌ → K'.Subcomplex} {F : T _⦋0⦌ → K.Subcomplex}
  {g : K' ⟶ K} (hle : ∀ t, F' t ≤ (F t).preimage g)

/-- The map of mapping simplices given by a map of families. -/
noncomputable def map : (mappingSimplex F' : SSet.{u}) ⟶ (mappingSimplex F : SSet.{u}) :=
  Subcomplex.lift ((mappingSimplex F').ι ≫ T ◁ g) (by
    rintro m - ⟨p, rfl⟩ i
    exact hle _ m (p.2 i))

/-- The map of the values of the families at a vertex. -/
noncomputable def fibreMap (t : T _⦋0⦌) : (F' t : SSet.{u}) ⟶ (F t : SSet.{u}) :=
  Subcomplex.lift ((F' t).ι ≫ g) (by
    rintro m - ⟨x, rfl⟩
    exact hle t m x.2)

/-- The vertices of a face are vertices of the simplex. -/
theorem map_const_map {n : ℕ} (t : T _⦋n⦌) {l : SimplexCategoryᵒᵖ}
    (p : (Δ[n] : SSet.{u}).obj l) (i : Fin (l.unop.len + 1)) :
    T.map (SimplexCategory.const ⦋0⦌ l.unop i).op (T.map (stdSimplex.objEquiv p).op t) =
      T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ ((stdSimplex.objEquiv p).toOrderHom i)).op t := by
  rw [← T.map_comp_apply]
  rfl

/-- A levelwise weak equivalence of families gives one of mapping simplices when in each simplex
one vertex has the smallest members of both. -/
theorem isWeakEquivalence_map_of_pivot
    (hpivot : ∀ {n : ℕ} (t : T _⦋n⦌), ∃ i₀, ∀ i,
      F' (T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i₀).op t) ≤
          F' (T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op t) ∧
        F (T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i₀).op t) ≤
          F (T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op t))
    (h : ∀ t, IsWeakEquivalence (fibreMap hle t)) :
    IsWeakEquivalence (map hle) := by
  let φ := map hle
  refine (mappingCylinder_o.isWeakEquivalence_range_start_iff φ).1 (.of_cells _
    ((mappingCylinder_o φ).ι ≫ snd _ _ ≫ (mappingSimplex F).ι ≫ fst _ _) fun {n} t ↦ ?_)
  obtain ⟨i₀, hi₀⟩ := hpivot t
  let v := T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i₀).op t
  let ψ := fibreMap hle v
  let j' : (F' v : SSet.{u}) ⊗ Δ[n] ⟶ (mappingSimplex F' : SSet.{u}) :=
    Subcomplex.lift (lift (snd _ _ ≫ yonedaEquiv.symm t) (fst _ _ ≫ (F' v).ι)) (by
      rintro m - ⟨⟨x, p⟩, rfl⟩ i
      change x.1 ∈ (F' (T.map (SimplexCategory.const ⦋0⦌ m.unop i).op
        (T.map (stdSimplex.objEquiv p).op t))).obj m
      rw [map_const_map]
      exact (hi₀ _).1 m x.2)
  let j : (F v : SSet.{u}) ⊗ Δ[n] ⟶ (mappingSimplex F : SSet.{u}) :=
    Subcomplex.lift (lift (snd _ _ ≫ yonedaEquiv.symm t) (fst _ _ ≫ (F v).ι)) (by
      rintro m - ⟨⟨x, p⟩, rfl⟩ i
      change x.1 ∈ (F (T.map (SimplexCategory.const ⦋0⦌ m.unop i).op
        (T.map (stdSimplex.objEquiv p).op t))).obj m
      rw [map_const_map]
      exact (hi₀ _).2 m x.2)
  let Φ : (mappingCylinder_o ψ : SSet.{u}) ⊗ Δ[n] ⟶ (mappingCylinder_o φ : SSet.{u}) :=
    Subcomplex.lift (lift (((mappingCylinder_o ψ).ι ≫ fst _ _) ▷ _ ≫ cone.pair _ _ ≫ cone.map j')
      (((mappingCylinder_o ψ).ι ≫ snd _ _) ▷ _ ≫ j)) (by
      rintro m - ⟨⟨c, p⟩, rfl⟩ h₀
      exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val (c.2 h₀) :)))
  refine ⟨_, Subcomplex.range (mappingCylinder_o.start ψ), Φ,
    (mappingCylinder_o.isWeakEquivalence_range_start_iff ψ).2 (h v), rfl, ?_,
    fun c p hc ↦ (mappingCylinder_o.mem_range_start φ).2
      ((mappingCylinder_o.mem_range_start ψ (p := c)).1 hc),
    fun c p _ hc ↦ (mappingCylinder_o.mem_range_start ψ (p := c)).2
      ((mappingCylinder_o.mem_range_start φ).1 hc),
    fun {l} b p hp hb ↦ ?_⟩
  · rintro l ⟨c, p⟩ ⟨c', p'⟩ e
    obtain rfl : p = p' := congrArg Prod.fst e
    have e₁ := congrArg (fun q : ((Δ[n] : SSet.{u}) ⊗ (mappingCylinder_o φ : SSet.{u})).obj l ↦
      q.2.1.1) e
    have e₂ := congrArg (fun q : ((Δ[n] : SSet.{u}) ⊗ (mappingCylinder_o φ : SSet.{u})).obj l ↦
      q.2.1.2.1.2) e
    refine congrArg (fun q : (mappingCylinder_o ψ : SSet.{u}).obj l ↦
      ((q, p) : ((mappingCylinder_o ψ : SSet.{u}) ⊗ Δ[n]).obj l)) (Subtype.ext (Prod.ext
        ?_ (Subtype.ext e₂)))
    refine ConeSimplex.eq_of (congrArg ConeSimplex.height e₁ :) fun h₀ h₀' ↦ Subtype.ext ?_
    have key : ∀ {x y : ConeSimplex (mappingSimplex F' : SSet.{u}) l}, x = y → ∀ hx hy,
        x.below hx = y.below hy := by
      rintro x _ rfl _ _; rfl
    exact congrArg Prod.snd (congrArg Subtype.val (key e₁ h₀ h₀'))
  · obtain ⟨k, hk⟩ := (not_not.1 hp : Function.Surjective (stdSimplex.objEquiv p).toOrderHom) i₀
    have hfirst := (map_const_map t p k).trans
      (congrArg (fun i ↦ T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op t) hk)
    obtain ⟨⟨cb, y⟩, hy⟩ := b
    have hy₁ : y.1.1 = T.map (stdSimplex.objEquiv p).op t := hb.symm
    have hyF : y.1.2 ∈ (F v).obj l := by
      have := y.2 k
      rw [hy₁, hfirst] at this
      exact this
    have hc : ∀ h₀, (ConeSimplex.below cb h₀).1.2 ∈ (F' v).obj l := fun h₀ ↦ by
      have := (ConeSimplex.below cb h₀).2 k
      rw [show (ConeSimplex.below cb h₀).1.1 = y.1.1 from
        congrArg (fun z ↦ z.1.1) (hy h₀), hy₁, hfirst] at this
      exact this
    refine ⟨⟨(⟨ConeSimplex.height cb, fun h₀ ↦ ⟨_, hc h₀⟩⟩, ⟨y.1.2, hyF⟩), fun h₀ ↦
      Subtype.ext (congrArg (fun z ↦ z.1.2) (hy h₀))⟩,
      Subtype.ext (Prod.ext (ConeSimplex.eq_of rfl fun h₀ _ ↦ Subtype.ext (Prod.ext
        (hy₁.symm.trans (congrArg (fun z ↦ z.1.1) (hy h₀)).symm) rfl))
        (Subtype.ext (Prod.ext hy₁.symm rfl)))⟩

variable (hF' : ∀ e : T _⦋1⦌, F' (T.δ 1 e) ≤ F' (T.δ 0 e))
  (hF : ∀ e : T _⦋1⦌, F (T.δ 1 e) ≤ F (T.δ 0 e))

include hF' hF in
/-- A levelwise weak equivalence of monotone families gives one of mapping simplices. -/
theorem isWeakEquivalence_map (h : ∀ t, IsWeakEquivalence (fibreMap hle t)) :
    IsWeakEquivalence (map hle) :=
  isWeakEquivalence_map_of_pivot hle
    (fun {n} t ↦ ⟨0, fun i ↦ ⟨le_vertex (m := op ⦋n⦌) hF' t i, le_vertex (m := op ⦋n⦌) hF t i⟩⟩) h

include hF' hF in
/-- Along a map of monotone families which is a weak equivalence at every vertex and on the whole
one mapping simplex models the whole if and only if the other does. -/
theorem isWeakEquivalence_snd_iff_of_map (hg : IsWeakEquivalence g)
    (h : ∀ t, IsWeakEquivalence (fibreMap hle t)) :
    IsWeakEquivalence ((mappingSimplex F').ι ≫ snd T K') ↔
      IsWeakEquivalence ((mappingSimplex F).ι ≫ snd T K) := by
  rw [← (isWeakEquivalence_map hle hF' hF h).comp_iff_right, ← hg.comp_iff_left,
    show map hle ≫ (mappingSimplex F).ι ≫ snd T K =
      ((mappingSimplex F').ι ≫ snd T K') ≫ g from rfl]

end SSet.mappingSimplex
