import Canon.MicrolocalSheaf.SheafQuantization
import Canon.Lemmas.Topology.Sheaves.ConstantSheaf
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Tests for the derived inverse image, the diagonal sheaf and the time-zero slice
-/

namespace MicrolocalSheaf.Sanity

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe w w' u

section Diagonal

variable (k : Type u) [Field k] (M : Type u) [TopologicalSpace M]
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (M × M)))]

/-- The diagonal map. -/
abbrev diagonalMap : TopCat.of M ⟶ TopCat.of (M × M) :=
  TopCat.ofHom ⟨fun x => (x, x), by fun_prop⟩

/-- The stalk of `H⁰ k_Δ` is the stalk of the direct image of the constant sheaf. -/
def diagonalStalkIso (z : M × M) :
    ((DerivedCategory.homologyFunctor _ 0).obj (diagonalConstantSheaf k M)).presheaf.stalk z ≅
      ((TopCat.Sheaf.pushforward (ModuleCat.{u} k) (diagonalMap M)).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{u} k)).obj
          (ModuleCat.of k k))).presheaf.stalk z :=
  (TopCat.Sheaf.forget _ (TopCat.of (M × M)) ⋙ TopCat.Presheaf.stalkFunctor _ z).mapIso
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _)

/-- On the diagonal the stalk of `k_Δ` is `k`. -/
theorem nonempty_stalk_diagonal (x : M) :
    Nonempty (((DerivedCategory.homologyFunctor _ 0).obj
      (diagonalConstantSheaf k M)).presheaf.stalk (x, x) ≅ ModuleCat.of k k) := by
  let G := (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{u} k)).obj
    (ModuleCat.of k k)
  have hind : Topology.IsInducing (diagonalMap M) :=
    (Topology.IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ => rfl) continuous_fst
      (diagonalMap M).hom.continuous).isInducing
  have := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing (ModuleCat.{u} k) hind G.obj x
  exact ⟨diagonalStalkIso k M (x, x) ≪≫
    @asIso _ _ _ _ (TopCat.Presheaf.stalkPushforward (ModuleCat.{u} k) (diagonalMap M) G.obj x) this ≪≫
    TopCat.constantSheafStalkIso (TopCat.of M) (ModuleCat.of k k) x⟩

/-- Off the diagonal the stalk of `k_Δ` is zero. -/
theorem isZero_stalk_diagonal [T2Space M] {x y : M} (h : x ≠ y) :
    IsZero (((DerivedCategory.homologyFunctor _ 0).obj
      (diagonalConstantSheaf k M)).presheaf.stalk (x, y)) := by
  refine IsZero.of_iso ?_ (diagonalStalkIso k M (x, y))
  let G := (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{u} k)).obj
    (ModuleCat.of k k)
  let P := ((TopCat.Sheaf.pushforward (ModuleCat.{u} k) (diagonalMap M)).obj G).presheaf
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices ∀ g : ToType (TopCat.Presheaf.stalk (X := TopCat.of (M × M)) P (x, y)), g = 0 from
    ⟨fun g g' => (this g).trans (this g').symm⟩
  intro g
  obtain ⟨U, hU, s, rfl⟩ := P.exists_germ_eq g
  obtain ⟨A, B, hA, hB, hxA, hyB, hd⟩ := t2_separation h
  let W : Opens (TopCat.of (M × M)) := U ⊓ ⟨A ×ˢ B, hA.prod hB⟩
  have hW : (x, y) ∈ W := ⟨hU, hxA, hyB⟩
  rw [← P.germ_res_apply (homOfLE (inf_le_left : W ≤ U)) (x, y) hW s]
  have hempty : (Opens.map (diagonalMap M)).obj W ≤ ⊥ := fun z hz =>
    (Set.disjoint_left.1 hd hz.2.1 hz.2.2).elim
  have h0 : P.map (homOfLE (inf_le_left : W ≤ U)).op s = 0 :=
    TopCat.Sheaf.eq_of_locally_eq' G (Empty.elim : Empty → Opens (TopCat.of M)) _
      (fun i => i.elim) (hempty.trans bot_le) _ _ (fun i => i.elim)
  rw [h0, map_zero]

/-- `k_Δ` is concentrated in degree zero. -/
theorem isZero_homology_diagonal {i : ℤ} (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj (diagonalConstantSheaf k M)) := by
  unfold diagonalConstantSheaf
  rcases hi.lt_or_gt with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 i h
  · exact DerivedCategory.isZero_of_isLE _ 0 i h

/-- The slice is a section of the projection `M × M × J → M × M`. -/
theorem timeZeroSlice_section (J : Opens ℝ) (h : (0 : ℝ) ∈ J) :
    Function.LeftInverse (fun P : M × M × J => (P.1, P.2.1)) (timeZeroSlice M J h) :=
  fun _ => rfl

/-- The slice is an embedding onto the points at time zero. -/
theorem range_timeZeroSlice (J : Opens ℝ) (h : (0 : ℝ) ∈ J) :
    Topology.IsEmbedding (timeZeroSlice M J h) ∧
      Set.range (timeZeroSlice M J h) = {P | (P.2.2 : ℝ) = 0} := by
  refine ⟨.of_leftInverse (f := fun P : M × M × J => (P.1, P.2.1)) (fun _ => rfl) (by fun_prop)
    (timeZeroSlice M J h).hom.continuous, Set.ext fun P => ⟨?_, fun hP => ?_⟩⟩
  · rintro ⟨z, rfl⟩
    rfl
  · exact ⟨(P.1, P.2.1), Prod.ext rfl (Prod.ext rfl (Subtype.ext hP.symm))⟩

end Diagonal

end

end MicrolocalSheaf.Sanity
