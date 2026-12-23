import Canon.Lemmas.Supergeometry.Frames
import Canon.Lemmas.Supergeometry.FreeFamily

/-!
# Continuity of maps of locally free families

Natural maps from a family of topological vector spaces that is free of finite rank near every
parameter are continuous.

## Main definitions

* `Supermanifold.ModuleSheaf.HasBases V`: the family `V` has a finite basis near every parameter.

## Main results

* `Supermanifold.ModuleSheaf.HasBases.continuous_semilinear`,
  `Supermanifold.ModuleSheaf.HasBases.continuous_bilinear`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold.ModuleSheaf

variable {S T : Supermanifold.{u}} {V V' : ModuleSheaf S}

/-- The family has a finite basis near every parameter. -/
def HasBases (V : ModuleSheaf S) : Prop :=
  ∀ s : S.space, ∃ (N : Opens S.space) (n : ℕ) (e : Fin n → V.sections N), s ∈ N ∧ V.IsBasis e

/-- The coefficients of the restriction of a section depend continuously on it. -/
theorem IsBasis.exists_coefficients {N : Opens S.space} {ι : Type} [Fintype ι]
    {e : ι → V.sections N} (he : V.IsBasis e) (U : Opens S.space) :
    ∃ c : ι → V.sections U → S.functions (U ⊓ N),
      (∀ i, @Continuous _ _ _ (functionsTopology S _) (c i)) ∧ ∀ x, V.restrict inf_le_left x =
        ∑ i, c i x • V.restrict (inf_le_right : U ⊓ N ≤ N) (e i) := by
  let := functionsTopology S (U ⊓ N)
  let c := (he (U ⊓ N) inf_le_right).homeomorph
  exact ⟨fun i x => c.symm (V.restrict inf_le_left x) i, fun i => (continuous_apply i).comp
    (c.symm.continuous.comp (V.continuous_restrict _)),
      fun x => (c.apply_symm_apply _).symm.trans (Fintype.linearCombination_apply _ _ _)⟩

/-- Natural semilinear maps from a locally free family are continuous. -/
theorem HasBases.continuous_semilinear (hV : V.HasBases) {f : Hom T S} {W : ModuleSheaf T}
    (φ : ∀ U, V.sections U →+ W.sections (Opens.comap f.toContinuousMap U))
    (hn : ∀ {U U' : Opens S.space} (h : U ≤ U') x, φ U (V.restrict h x) =
      W.restrict (OrderHomClass.mono (Opens.comap f.toContinuousMap) h) (φ U' x))
    (hs : ∀ U (a : S.functions U) x, φ U (a • x) = f.pullback U a • φ U x) (U : Opens S.space) :
    Continuous (φ U) := by
  refine W.continuous_of_near fun t ht => ?_
  obtain ⟨N, n, e, hN, he⟩ := hV (f.toContinuousMap t)
  obtain ⟨c, hc, hc'⟩ := he.exists_coefficients U
  refine ⟨Opens.comap f.toContinuousMap (U ⊓ N), OrderHomClass.mono _ inf_le_left, ⟨ht, hN⟩, ?_⟩
  let (O : Opens S.space) := functionsTopology S O
  let (O : Opens T.space) := functionsTopology T O
  refine (continuous_finsetSum Finset.univ fun i _ => (W.continuous_smul _).comp
    (((f.continuous_pullback _).comp (hc i)).prodMk
      (continuous_const (y := φ _ (V.restrict inf_le_right (e i)))))).congr fun x => ?_
  rw [← hn inf_le_left, hc', map_sum]
  exact Finset.sum_congr rfl fun i _ => (hs _ _ _).symm

theorem IsBasis.restrict {N N' : Opens S.space} {ι : Type} [Fintype ι] {e : ι → V.sections N}
    (he : V.IsBasis e) (h : N' ≤ N) : V.IsBasis fun i => V.restrict h (e i) := fun U hU => by
  simp only [V.restrict_restrict]
  exact he U (hU.trans h)

theorem continuous_evenPart (U : Opens S.space) :
    @Continuous _ _ (functionsTopology S U) (functionsTopology S U) evenPart :=
  ((continuous_id (X := (functionsSheaf S).sections U)).add
    ((functionsSheaf S).continuous_parity U)).const_smul (2⁻¹ : ℝ)

theorem continuous_oddComponent (U : Opens S.space) :
    @Continuous _ _ (functionsTopology S U) (functionsTopology S U) oddComponent :=
  ((continuous_id (X := (functionsSheaf S).sections U)).sub
    ((functionsSheaf S).continuous_parity U)).const_smul (2⁻¹ : ℝ)

theorem HasBases.exists_bases (hV : V.HasBases) (hV' : V'.HasBases) (s : S.space) :
    ∃ (N : Opens S.space) (n n' : ℕ) (e : Fin n → V.sections N) (e' : Fin n' → V'.sections N),
      s ∈ N ∧ V.IsBasis e ∧ V'.IsBasis e' := by
  obtain ⟨N, n, e, hN, he⟩ := hV s
  obtain ⟨N', n', e', hN', he'⟩ := hV' s
  exact ⟨N ⊓ N', n, n', _, _, ⟨hN, hN'⟩, he.restrict inf_le_left, he'.restrict inf_le_right⟩

/-- Natural bilinear maps of locally free families are continuous. -/
theorem HasBases.continuous_bilinear (hV : V.HasBases) (hV' : V'.HasBases) {W : ModuleSheaf S}
    (b : ∀ U, V.sections U →ₗ[ℝ] V'.sections U →ₗ[ℝ] W.sections U)
    (hn : ∀ {U U' : Opens S.space} (h : U ≤ U') x y,
      b U (V.restrict h x) (V'.restrict h y) = W.restrict h (b U' x y))
    (hl : ∀ U (a : S.functions U) x y, b U (a • x) y = a • b U x y)
    (hr : ∀ U (a : S.functions U) x y, b U x (a • y) =
      evenPart a • b U x y + oddComponent a • b U (V.parity U x) y) (U : Opens S.space) :
    Continuous fun p : V.sections U × V'.sections U => b U p.1 p.2 := by
  refine W.continuous_of_near fun s hs => ?_
  obtain ⟨N, n, n', e, e', hN, he, he'⟩ := hV.exists_bases hV' s
  obtain ⟨c, hc, hc'⟩ := he.exists_coefficients U
  obtain ⟨d, hd, hd'⟩ := he'.exists_coefficients U
  refine ⟨U ⊓ N, inf_le_left, ⟨hs, hN⟩, ?_⟩
  let (O : Opens S.space) := functionsTopology S O
  let x := fun i => V.restrict (inf_le_right : U ⊓ N ≤ N) (e i)
  let y := fun j => V'.restrict (inf_le_right : U ⊓ N ≤ N) (e' j)
  refine (continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
    (W.continuous_smul _).comp (((hc i).comp continuous_fst).prodMk
      (((W.continuous_smul _).comp (((continuous_evenPart _).comp ((hd j).comp
        continuous_snd)).prodMk (continuous_const (y := b _ (x i) (y j))))).add
      ((W.continuous_smul _).comp (((continuous_oddComponent _).comp ((hd j).comp
        continuous_snd)).prodMk (continuous_const (y := b _ (V.parity _ (x i)) (y j)))))))).congr
          fun p => ?_
  rw [← hn inf_le_left, hc', hd']
  simp only [map_sum, LinearMap.sum_apply, hl, hr]
  exact Finset.sum_comm

end Supermanifold.ModuleSheaf

end
