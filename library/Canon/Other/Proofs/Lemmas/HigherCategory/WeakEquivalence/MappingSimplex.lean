import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Simplex
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.CellsOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingCylinder

/-!
# The mapping simplex models the union

If for every simplex of `K` the part of `T` at whose vertices the family contains it is weakly
contractible, the projection of the mapping simplex to `K` is a weak equivalence: maps into a Kan
complex extend over the mapping cylinder of the projection, simplex by simplex of `K`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift lift_snd)

universe u

namespace Canon.IsWeakEquivalence

variable {B V Z : SSet.{u}}

/-- A simplicial set is weakly contractible exactly when the base of its cone is a weak
equivalence. -/
theorem range_base_ι {L : SSet.{u}} (hL : IsWeakEquivalence (terminal.from L)) :
    IsWeakEquivalence (SSet.Subcomplex.range (SSet.cone.base L)).ι := by
  let t := SSet.stdSimplex.isTerminalObj₀.from (SSet.cone L)
  have ht : IsWeakEquivalence t := by
    refine .of_isHomotopic (g := SSet.const (SSet.cone.tip L))
      (.symm (.of_homotopy (SSet.cone.push L) (SSet.cone.ι₀_push L) ?_))
      (.of_eq (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    exact (SSet.cone.ι₁_push L).trans (SSet.comp_const _ _).symm
  have hb : IsWeakEquivalence (SSet.cone.base L) := by
    refine (comp_iff_left ht).1 ((comp_iff_left (IsWeakEquivalence.of_isIso
      (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).hom)).1 ?_)
    rwa [terminalIsTerminal.hom_ext (_ ≫ _) (terminal.from L)]
  rw [← Subfunctor.toRange_ι (SSet.cone.base L)] at hb
  exact (comp_iff_right (.of_isIso _)).1 hb

end Canon.IsWeakEquivalence

namespace SSet.mappingSimplex

open Canon

variable {T K : SSet.{u}} (F : T _⦋0⦌ → K.Subcomplex)

/-- The start of the mapping cylinder of the projection is a weak equivalence when the index parts
are weakly contractible. -/
theorem isWeakEquivalence_range_start
    (h : ∀ {n : ℕ} (x : K _⦋n⦌),
      IsWeakEquivalence (terminal.from (indexPart F x : SSet.{u}))) :
    IsWeakEquivalence
      (Subcomplex.range (mappingCylinder_o.start ((mappingSimplex F).ι ≫ snd T K))).ι := by
  let φ : (mappingSimplex F : SSet.{u}) ⟶ K := (mappingSimplex F).ι ≫ snd T K
  refine .of_cells _ ((mappingCylinder_o φ).ι ≫ snd _ _) fun {n} x ↦ ?_
  let N := indexPart F x
  let j : (N : SSet.{u}) ⊗ Δ[n] ⟶ (mappingSimplex F : SSet.{u}) :=
    Subcomplex.lift (lift (fst _ _ ≫ N.ι) (snd _ _ ≫ yonedaEquiv.symm x)) (by
      rintro m - ⟨⟨t, p⟩, rfl⟩ i
      exact (F _).map _ (t.2 i))
  let Φ : cone (N : SSet.{u}) ⊗ Δ[n] ⟶ (mappingCylinder_o φ : SSet.{u}) :=
    Subcomplex.lift (lift (cone.pair _ _ ≫ cone.map j) (snd _ _ ≫ yonedaEquiv.symm x)) (by
      rintro m - ⟨⟨c, p⟩, rfl⟩ h₀
      rfl)
  refine ⟨_, Subcomplex.range (cone.base _), Φ, IsWeakEquivalence.range_base_ι (h x), rfl,
    ?_, fun c p hc ↦ ?_, fun c p _ hc ↦ ?_, fun {l} b p hp hb ↦ ?_⟩
  · rintro l ⟨c, p⟩ ⟨c', p'⟩ e
    obtain rfl : p = p' := congrArg Prod.fst e
    have e' := congrArg (fun q : ((Δ[n] : SSet.{u}) ⊗ (mappingCylinder_o φ : SSet.{u})).obj l ↦
      q.2.1.1) e
    refine congrArg (fun q : (cone (N : SSet.{u})).obj l ↦
      ((q, p) : (cone (N : SSet.{u}) ⊗ Δ[n]).obj l)) ?_
    have hh : ConeSimplex.height c = ConeSimplex.height c' := (congrArg ConeSimplex.height e' :)
    refine ConeSimplex.eq_of hh fun h₀ h₀' ↦ Subtype.ext ?_
    have key : ∀ {x y : ConeSimplex (mappingSimplex F : SSet.{u}) l}, x = y → ∀ hx hy,
        x.below hx = y.below hy := by
      rintro x _ rfl _ _; rfl
    exact congrArg Prod.fst (congrArg Subtype.val (key e' h₀ h₀'))
  · exact (mappingCylinder_o.mem_range_start φ).2 ((cone.mem_range_base (x := c)).1 hc)
  · exact (cone.mem_range_base (x := c)).2 ((mappingCylinder_o.mem_range_start φ).1 hc)
  · have hs : Function.Surjective (stdSimplex.objEquiv p).toOrderHom := not_not.1 hp
    have := SimplexCategory.epi_iff_surjective.2 hs
    have := isSplitEpi_of_epi (stdSimplex.objEquiv p)
    let σ := section_ (stdSimplex.objEquiv p)
    have hx : K.map σ.op b.1.2 = x := by
      rw [show b.1.2 = K.map (stdSimplex.objEquiv p).op x from hb.symm, ← K.map_comp_apply,
        ← op_comp, IsSplitEpi.id, op_id, K.map_id_apply]
    refine ⟨⟨ConeSimplex.height b.1.1, fun h₀ ↦ ⟨(ConeSimplex.below b.1.1 h₀).1.1, fun i ↦ ?_⟩⟩,
      Subtype.ext (Prod.ext (ConeSimplex.eq_of rfl fun h₀ _ ↦ Subtype.ext
        (Prod.ext rfl (hb.trans (b.2 h₀).symm))) hb)⟩
    have hi := (ConeSimplex.below b.1.1 h₀).2 i
    rw [show (ConeSimplex.below b.1.1 h₀).1.2 = b.1.2 from b.2 h₀] at hi
    exact hx ▸ (F _).map σ.op hi

/-- The projection of the mapping simplex is a weak equivalence when for each simplex the part of
the index at which the family contains it is weakly contractible. -/
theorem isWeakEquivalence_snd
    (h : ∀ {n : ℕ} (x : K _⦋n⦌),
      IsWeakEquivalence (terminal.from (indexPart F x : SSet.{u}))) :
    IsWeakEquivalence ((mappingSimplex F).ι ≫ snd T K) := by
  exact (mappingCylinder_o.isWeakEquivalence_range_start_iff _).1
    (isWeakEquivalence_range_start F h)

/-- The mapping simplex of a family models a subcomplex containing it if for each simplex there
the part of the index at which the family contains it is weakly contractible. -/
theorem isWeakEquivalence_toUnion (L : K.Subcomplex) (hL : ∀ t, F t ≤ L)
    (h : ∀ {n : ℕ} (x : K _⦋n⦌), x ∈ L.obj _ →
      IsWeakEquivalence (terminal.from (indexPart F x : SSet.{u}))) :
    IsWeakEquivalence (toUnion F L hL) := by
  let F' := fun t ↦ (F t).preimage L.ι
  let e : (mappingSimplex F : SSet.{u}) ⟶ (mappingSimplex F' : SSet.{u}) :=
    Subcomplex.lift (lift ((mappingSimplex F).ι ≫ fst _ _) (toUnion F L hL)) (by
      rintro m - ⟨p, rfl⟩
      exact p.2)
  let e' : (mappingSimplex F' : SSet.{u}) ⟶ (mappingSimplex F : SSet.{u}) :=
    Subcomplex.lift ((mappingSimplex F').ι ≫ T ◁ L.ι) (by
      rintro m - ⟨p, rfl⟩
      exact p.2)
  have he : e ≫ (mappingSimplex F').ι = lift ((mappingSimplex F).ι ≫ fst _ _) (toUnion F L hL) :=
    Subfunctor.lift_ι _ _
  have he' : e' ≫ (mappingSimplex F).ι = (mappingSimplex F').ι ≫ T ◁ L.ι := Subfunctor.lift_ι _ _
  have hL' : toUnion F L hL ≫ L.ι = (mappingSimplex F).ι ≫ snd _ _ := rfl
  have : IsIso e := ⟨e', by
      rw [← cancel_mono (mappingSimplex F).ι, Category.assoc, he', ← Category.assoc, he]
      ext1 <;> simp [hL'], by
      rw [← cancel_mono (mappingSimplex F').ι, Category.assoc, he, Category.id_comp]
      ext1
      · simp [reassoc_of% he']
      · rw [← cancel_mono L.ι]
        simp [hL', reassoc_of% he']⟩
  have hh : ∀ {n : ℕ} (x : (L : SSet.{u}) _⦋n⦌),
      IsWeakEquivalence (terminal.from (indexPart F' x : SSet.{u})) := fun x ↦ h x.1 x.2
  have := (IsWeakEquivalence.of_isIso e).comp (isWeakEquivalence_snd F' hh)
  rwa [← Category.assoc, he, lift_snd] at this

end SSet.mappingSimplex
