/-
Chains of modifications between maps of algebras form discrete spaces.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.Discrete
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.ConstantSimplices
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.MapCells

/-!
# Modifications between maps of algebras with fixed ends form discrete spaces

Consider chains of modifications between maps of algebras with `n` compatible multiplications in the
rows of a bicategory.  A family of these with constant ends in all directions is constant.

## Main results

* `PrTensor.AlgebraPoints.IsCellInclusion.exists_eq_const`: the simplices of the spaces of chains of
  modifications with fixed ends are constant.
-/

universe u v w w'

open CategoryTheory Simplicial MonoidalCategory Opposite
open InfinityCat HigherCat Published2.DuskinNerve
open CartesianMonoidalCategory (fst snd)
open SSet (ι₀ ι₁)
open ComparisonTheorems.TCPresentation hiding IsUnitCell exists_edge_of_diagram eval_eq_of_atPlace
open Canon (MultiSimplex)

namespace PrTensor.AlgebraPoints

section Indices

variable {n : ℕ} {k : SegalGamma} {K K' : Fin (n + 1 + 1) → SimplexCategory} {w : K' ⟶ K}

/-- A multi-index of maps does not vanish in the direction of the maps. -/
theorem mapLength_ne_zero (δ : ⦋1⦌ ≅ mapLength K) : K (Fin.last n).castSucc ≠ ⦋0⦌ := fun h =>
  absurd (congrArg SimplexCategory.len ((SimplexCategory.skeletal ⟨δ⟩).trans h)) one_ne_zero

/-- A map of multi-indices that is an isomorphism in the directions of the algebras and of the maps
does not change the shapes. -/
theorem isIso_levelDomainMap (hw : IsIso ((takeFunctor (n + 1) 1).map w)) :
    IsIso (levelDomainMap.{u} k w) ∧ IsIso (chainDomainMap.{u} w) := by
  have h₁ : IsIso ((NDelta.overFunctor.{u} n).map ((initFunctor n).map
    ((takeFunctor (n + 1) 1).map w))) := inferInstance
  have h₂ : IsIso (SSet.stdSimplex.{u}.map ((takeFunctor (n + 1) 1).map w (Fin.last n))) :=
    have : IsIso ((takeFunctor (n + 1) 1).map w (Fin.last n)) := (isIso_pi_iff _).1 hw _
    Functor.map_isIso SSet.stdSimplex.{u} _
  exact ⟨(whiskerLeftIso _ (asIso ((NDelta.overFunctor.{u} n).map ((initFunctor n).map
    ((takeFunctor (n + 1) 1).map w)))) ⊗ᵢ asIso (SSet.stdSimplex.{u}.map
      ((takeFunctor (n + 1) 1).map w (Fin.last n)))).isIso_hom,
    (asIso ((NDelta.overFunctor.{u} n).map ((initFunctor n).map ((takeFunctor (n + 1) 1).map w))) ⊗ᵢ
      asIso (SSet.stdSimplex.{u}.map ((takeFunctor (n + 1) 1).map w (Fin.last n)))).isIso_hom⟩

end Indices

/-- Restrictions of a diagram to the first factor. -/
theorem comap_comap_whiskerRight {B : Type v} [Bicategory.{w, w'} B] {A A' A'' L : SSet.{u}}
    {f : A'' ⟶ A'} {g : A' ⟶ A} {φ : A'' ⟶ A} (h : f ≫ g = φ) (D : Diagram (A ⊗ L) B) :
    (D.comap (g ▷ L)).comap (f ▷ L) = D.comap (φ ▷ L) := by
  subst h
  rw [MonoidalCategory.comp_whiskerRight]
  rfl

/-- A diagram of chains on a cylinder, up to an isomorphism, is constant in another variable if its
diagrams at the places and at the ends are. -/
theorem comap_const_eq {B : Type v} [Bicategory.{w, w'} B] {C S L : SSet.{u}} {l : SimplexCategory}
    {ψ : C ⊗ Δ[1] ⟶ S} (hψ : IsIso ψ) {D : Diagram (S ⊗ L) (Chains B l)} {t₀ : L _⦋0⦌}
    (ht : ∀ t, Nonempty (SSet.Edge t₀ t))
    (h : ∀ i, Chains.eval i (D.comap (S ◁ (SSet.const t₀ : L ⟶ L))) = Chains.eval i D)
    (h' : ∀ p, ((D.comap (S ◁ (SSet.const t₀ : L ⟶ L))).comap (ψ ▷ L)).comap
      (inclAt C (SSet.stdSimplex.obj₀Equiv.symm p) ▷ L) =
        (D.comap (ψ ▷ L)).comap (inclAt C (SSet.stdSimplex.obj₀Equiv.symm p) ▷ L)) :
    D.comap (S ◁ (SSet.const t₀ : L ⟶ L)) = D := by
  refine comap_injective (f := ψ ▷ L) inferInstance ?_
  have := Chains.eq_comap_fst (H := D.comap (ψ ▷ L))
    (Z := fun i => (Chains.eval i (D.comap (ψ ▷ L))).comap (inclAt _ t₀))
    (fun i => (congrArg (Diagram.comap (ψ ▷ L)) (h i)).symm)
    (M := ((D.comap (ψ ▷ L)).comap (ι₀ ▷ L)).comap (inclAt _ t₀)) (h' 0).symm
    (N := ((D.comap (ψ ▷ L)).comap (ι₁ ▷ L)).comap (inclAt _ t₀)) (h' 1).symm ht
  exact this.symm

section Places

variable {B : Type v} [Bicategory.{w, w'} B] {n : ℕ} {k : SegalGamma} {L : SSet.{max v w w'}}
  {K K' : Fin (n + 1 + 1) → SimplexCategory} {w : K' ⟶ K}
  {x y : L ⟶ ((rowsAmbient (rows B) n).obj k).obj (op K)}
  {D D' : Diagram (levelDomain n 1 k K ⊗ L) (Chains B (chainLength K))}
  (hx : Diagram.homEquiv D = levelHom x) (hy : Diagram.homEquiv D' = levelHom y)
  (h : x ≫ ((rowsAmbient (rows B) n).obj k).map w.op =
    y ≫ ((rowsAmbient (rows B) n).obj k).map w.op)

include h

/-- Families with the same value at a place of the chains have the same map to the base. -/
theorem levelBase_eq_of_place (hw : IsIso ((takeFunctor (n + 1) 1).map w)) :
    levelBase x = levelBase y := by
  have e := congrArg levelBase h
  rw [levelBase_map, levelBase_map] at e
  exact eq_of_whiskerRight_comp (isIso_levelDomainMap (k := k) hw).2 e

include hx hy

/-- Families with the same value at a place of the chains have the same diagram there. -/
theorem eval_eq_of_place (hw : IsIso ((takeFunctor (n + 1) 1).map w))
    (i : Fin ((chainLength K').len + 1)) :
    Chains.eval (((dropFunctor (n + 1) 1).map w 0).toOrderHom i) D =
      Chains.eval (((dropFunctor (n + 1) 1).map w 0).toOrderHom i) D' := by
  have e := congrArg levelHom h
  rw [levelHom_map, levelHom_map] at e
  have e' := eq_of_whiskerRight_comp (isIso_levelDomainMap hw).1 e
  rw [← hx, ← hy] at e'
  have : Chains.reindex ((dropFunctor (n + 1) 1).map w 0) D =
      Chains.reindex ((dropFunctor (n + 1) 1).map w 0) D' := Diagram.homEquiv.injective e'
  exact congrArg (Chains.eval i) this

/-- Families with the same end of the maps have the same diagram there. -/
theorem comap_eq_of_end (hw : IsIso ((initFunctor n).map ((takeFunctor (n + 1) 1).map w)))
    (hw' : IsIso ((dropFunctor (n + 1) 1).map w))
    (v : (SSet.stdSimplex.{max v w w'}.obj (mapLength K')) _⦋0⦌) :
    D.comap (inclAt _ ((SSet.stdSimplex.map ((takeFunctor (n + 1) 1).map w (Fin.last n))).app _ v) ▷
      L) = D'.comap (inclAt _ ((SSet.stdSimplex.map
        ((takeFunctor (n + 1) 1).map w (Fin.last n))).app _ v) ▷ L) := by
  have : IsIso ((rows B).map ((dropFunctor (n + 1) 1).map w).op) := inferInstance
  obtain ⟨s, hs⟩ := exists_comp_tensorHom_eq (U := gammaUnder.{max v w w'}.obj (op k))
    (f := (NDelta.overFunctor.{max v w w'} n).map ((initFunctor n).map
      ((takeFunctor (n + 1) 1).map w))) inferInstance
        (SSet.stdSimplex.map ((takeFunctor (n + 1) 1).map w (Fin.last n))) v
  have e := congrArg levelHom h
  rw [levelHom_map, levelHom_map, ← Category.assoc, ← Category.assoc, cancel_mono, ← hx, ← hy] at e
  exact comap_eq_of_comp_eq (whiskerRight_comp_eq_of_comp_eq hs e)

omit h hx hy in
/-- Families with the same values at all places of the chains and the same ends of the maps have
diagrams that agree at the places and at the ends. -/
theorem eval_eq_and_comap_eq (δ : ⦋1⦌ ≅ mapLength K) (hx : Diagram.homEquiv D = levelHom x)
    (hy : Diagram.homEquiv D' = levelHom y)
    (h : ∀ {K' : Fin (n + 1 + 1) → SimplexCategory} (w : K' ⟶ K), K' (Fin.last (n + 1)) = ⦋0⦌ →
      x ≫ ((rowsAmbient (rows B) n).obj k).map w.op = y ≫ ((rowsAmbient (rows B) n).obj k).map w.op)
    (h' : ∀ {K' : Fin (n + 1 + 1) → SimplexCategory} (w : K' ⟶ K), K' (Fin.last n).castSucc = ⦋0⦌ →
      x ≫ ((rowsAmbient (rows B) n).obj k).map w.op =
        y ≫ ((rowsAmbient (rows B) n).obj k).map w.op) :
    (∀ i, Chains.eval i D = Chains.eval i D') ∧
      ∀ p, (D.comap ((_ ◁ SSet.stdSimplex.map δ.hom) ▷ L)).comap
        (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm p) ▷ L) =
          (D'.comap ((_ ◁ SSet.stdSimplex.map δ.hom) ▷ L)).comap
            (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm p) ▷ L) := by
  refine ⟨fun i => ?_, fun p => ?_⟩
  · obtain ⟨K', w, e, he, hw⟩ := exists_map_of_entry K (Fin.last (n + 1))
      (SimplexCategory.const ⦋0⦌ _ i)
    have hw' : IsIso ((takeFunctor (n + 1) 1).map w) := (isIso_pi_iff _).2 fun a =>
      hw _ (Fin.castSucc_lt_last a).ne
    have := eval_eq_of_place hx hy (h w (SimplexCategory.skeletal ⟨e⟩).symm) hw'
      (e.hom.toOrderHom 0)
    rwa [show ((dropFunctor (n + 1) 1).map w 0).toOrderHom (e.hom.toOrderHom 0) = i from
      congrArg (fun f => SimplexCategory.Hom.toOrderHom f 0) he] at this
  · obtain ⟨K', w, e, he, hw⟩ := exists_map_of_entry K (Fin.last n).castSucc
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ p ≫ δ.hom)
    have hw₁ : IsIso ((initFunctor n).map ((takeFunctor (n + 1) 1).map w)) :=
      (isIso_pi_iff _).2 fun a => hw _ fun h =>
        (Fin.castSucc_lt_last a).ne (Fin.castSucc_injective _ h)
    have hw₂ : IsIso ((dropFunctor (n + 1) 1).map w) := (isIso_pi_iff _).2 fun a => hw _ fun h =>
      ((Nat.lt_succ_self n).trans_le (Nat.le_add_right _ _)).ne' (congrArg Fin.val h)
    have := comap_eq_of_end hx hy (h' w (SimplexCategory.skeletal ⟨e⟩).symm) hw₁ hw₂
      (SSet.stdSimplex.objEquiv.symm e.hom)
    have hv : (SSet.stdSimplex.{max v w w'}.map δ.hom).app _ (SSet.stdSimplex.obj₀Equiv.symm p) =
        (SSet.stdSimplex.map ((takeFunctor (n + 1) 1).map w (Fin.last n))).app _
          (SSet.stdSimplex.objEquiv.symm e.hom) := congrArg SSet.stdSimplex.objEquiv.symm he.symm
    rw [← hv] at this
    exact (comap_comap_whiskerRight (inclAt_comp_whiskerLeft _ _ _) D).trans
      (this.trans (comap_comap_whiskerRight (inclAt_comp_whiskerLeft _ _ _) D').symm)

omit h hx hy in
/-- A family of chains of maps of algebras is constant if its values at the places of the chains and
its ends are. -/
theorem const_comp_eq (δ : ⦋1⦌ ≅ mapLength K) {t₀ : L _⦋0⦌} (ht : ∀ t, Nonempty (SSet.Edge t₀ t))
    (h : ∀ {K' : Fin (n + 1 + 1) → SimplexCategory} (w : K' ⟶ K), K' (Fin.last (n + 1)) = ⦋0⦌ →
      (SSet.const t₀ ≫ x) ≫ ((rowsAmbient (rows B) n).obj k).map w.op =
        x ≫ ((rowsAmbient (rows B) n).obj k).map w.op)
    (h' : ∀ {K' : Fin (n + 1 + 1) → SimplexCategory} (w : K' ⟶ K), K' (Fin.last n).castSucc = ⦋0⦌ →
      (SSet.const t₀ ≫ x) ≫ ((rowsAmbient (rows B) n).obj k).map w.op =
        x ≫ ((rowsAmbient (rows B) n).obj k).map w.op) : SSet.const t₀ ≫ x = x := by
  obtain ⟨D, hD⟩ := Diagram.homEquiv.surjective (levelHom x)
  have hD' : Diagram.homEquiv (D.comap (levelDomain n 1 k K ◁ (SSet.const t₀ : L ⟶ L))) =
      levelHom ((SSet.const t₀ : L ⟶ L) ≫ x) :=
    (homEquiv_comap _ D).trans ((congrArg (_ ≫ ·) hD).trans (levelHom_comp _ x).symm)
  obtain ⟨hp, he⟩ := eval_eq_and_comap_eq δ hD' hD h h'
  obtain ⟨K', w, e, he', hw⟩ := exists_map_of_entry K (Fin.last (n + 1))
    (SimplexCategory.const ⦋0⦌ _ 0)
  have hw' : IsIso ((takeFunctor (n + 1) 1).map w) := (isIso_pi_iff _).2 fun a =>
    hw _ (Fin.castSucc_lt_last a).ne
  refine levelHom_ext ?_ (levelBase_eq_of_place (h w (SimplexCategory.skeletal ⟨e⟩).symm) hw')
  exact hD'.symm.trans ((congrArg Diagram.homEquiv
    (comap_const_eq (isIso_whiskerLeft_map _ δ.isIso_hom) ht hp he)).trans hD)

end Places

namespace IsCellInclusion

variable {B : Type v} [Bicategory.{w, w'} B] {n : ℕ} {k : SegalGamma}
  {X : NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)} {j : X ⟶ (rowsAmbient (rows B) n).obj k}
  (hj : ∀ K, Mono (j.app K)) {K : Fin (n + 1 + 1) → SimplexCategory} {H : SSet.{max v w w'}}
  {m : H ⟶ X.obj (op K)} (hm : IsCellInclusion X m) (δ : ⦋1⦌ ≅ mapLength K)
  (hK : chainLength K ≠ ⦋0⦌)

include hj hm δ hK

/-- The simplices of a space of chains of modifications with fixed ends are constant. -/
theorem exists_eq_const (p : ℕ) (σ : Δ[p] ⟶ H) : ∃ v, σ = SSet.const v := by
  let t₀ : (Δ[p] : SSet.{max v w w'}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hc (i : Fin (n + 1 + 1)) (hi : K i ≠ ⦋0⦌) {K' : Fin (n + 1 + 1) → SimplexCategory}
      (w : K' ⟶ K) (hw : K' i = ⦋0⦌) : (SSet.const t₀ ≫ (σ ≫ m) ≫ j.app (op K)) ≫
        ((rowsAmbient (rows B) n).obj k).map w.op =
          ((σ ≫ m) ≫ j.app (op K)) ≫ ((rowsAmbient (rows B) n).obj k).map w.op := by
    obtain ⟨v, hv⟩ := (((hm.hasConstantEnds i hi).comp σ).map j) w hw
    rw [Category.assoc, hv]
    rfl
  have := hm.mono
  have := hj (op K)
  have hσ : SSet.const t₀ ≫ (σ ≫ m) ≫ j.app (op K) = (σ ≫ m) ≫ j.app (op K) :=
    const_comp_eq δ (fun t => by
      obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
      exact ⟨stdEdge (Fin.zero_le i)⟩) (hc _ hK) (hc _ (mapLength_ne_zero δ))
  refine ⟨σ.app _ t₀, ((cancel_mono m).1 ((cancel_mono (j.app (op K))).1 ?_)).symm.trans
    (SSet.const_comp _ _)⟩
  simpa only [Category.assoc] using hσ

end IsCellInclusion

end PrTensor.AlgebraPoints
