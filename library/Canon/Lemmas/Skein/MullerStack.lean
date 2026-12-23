/-
The trivial arc relation of a marked surface is carried along by stacking.
-/
import Canon.Skein.Muller
import Canon.Lemmas.Skein.TangleSkeinStack

/-!
# Stacking and the relations of the skein module of a marked surface

If a tangle is the union of another tangle with a trivial arc, the same holds after stacking both
above or below a third tangle.  Together with the corresponding facts for skein triples and
trivial loops this shows that the submodule of relations of the skein module of a marked surface
is stable under left and right translation by isotopy classes of tangles.

## Main statements

* `Skein.TangleStack.isContractibleArcUnion_layers`, `isContractibleArcUnion_stack_left`,
  `isContractibleArcUnion_stack_right`: the union with a trivial arc in layers and in stacks.
* `Skein.TangleStack.muller_mapDomain_mul_left_mem`, `muller_mapDomain_mul_right_mem`: the
  submodule of relations is stable under translation by classes of tangles.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.TangleStack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : Set S} {L : Type*}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The union of a tangle with a trivial arc, pushed along a height change with positive
derivative, both tangles together with one and the same tangle pushed along a second height
change with no common value, is again the union of a tangle with a trivial arc. -/
theorem isContractibleArcUnion_layers {T T' U V V' : StatedTangle I X L} {g g' : ℝ → ℝ}
    (h : T.IsContractibleArcUnion T') (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t)
    (hg' : ContDiff ℝ ∞ g') (hd' : ∀ t, 0 < deriv g' t) (hsep : ∀ s t, g s ≠ g' t)
    (hV : V.1 = (Prod.map (id : S → S) g '' T.1.1 ∪ Prod.map (id : S → S) g' '' U.1.1,
      fun l => Prod.map (id : S → S) g '' T.1.2 l ∪ Prod.map (id : S → S) g' '' U.1.2 l))
    (hV' : V'.1 = (Prod.map (id : S → S) g '' T'.1.1 ∪ Prod.map (id : S → S) g' '' U.1.1,
      fun l => Prod.map (id : S → S) g '' T'.1.2 l ∪ Prod.map (id : S → S) g' '' U.1.2 l)) :
    V.IsContractibleArcUnion V' := by
  obtain ⟨n, m, c, a, σ, j, D, hca, hT', hT, hD, htop, hside, hinjD, hdisj⟩ := h
  obtain ⟨n', m', c', a', σ', hca', hU, hUe⟩ := U.2
  have hinj : Function.Injective g := Height.injective_of_deriv_pos hd
  have hG : Function.Injective (Prod.map (id : S → S) g) := Function.injective_id.prodMap hinj
  have hT'1 : T'.1.1 = bandSystemSet c a := congrArg Prod.fst hT'
  have hT'2 : T'.1.2 = bandEnds a σ := congrArg Prod.snd hT'
  have hT1 : T.1.1 = bandSystemSet c a \ a j '' bandRect := congrArg Prod.fst hT
  have hT2 : T.1.2 = fun l => bandEnds a σ l \ a j '' bandRect := congrArg Prod.snd hT
  have happ : ∀ p, Fin.append (fun j => Prod.map (id : S → S) g ∘ a j)
      (fun j => Prod.map (id : S → S) g' ∘ a' j) (Fin.castAdd m' j) p =
      Prod.map (id : S → S) g (a j p) := fun p => by rw [Fin.append_left]; rfl
  have himg : Fin.append (fun j => Prod.map (id : S → S) g ∘ a j)
      (fun j => Prod.map (id : S → S) g' ∘ a' j) (Fin.castAdd m' j) '' bandRect =
      Prod.map (id : S → S) g '' (a j '' bandRect) := by
    rw [Fin.append_left, image_comp]
  have hV'eq : V'.1 = (bandSystemSet (Fin.append (fun i => Prod.map (id : S → S) g ∘ c i)
        (fun i => Prod.map (id : S → S) g' ∘ c' i))
      (Fin.append (fun j => Prod.map (id : S → S) g ∘ a j)
        (fun j => Prod.map (id : S → S) g' ∘ a' j)),
      bandEnds (Fin.append (fun j => Prod.map (id : S → S) g ∘ a j)
        (fun j => Prod.map (id : S → S) g' ∘ a' j)) (Fin.append σ σ')) := by
    rw [hV']
    refine Prod.ext ?_ (funext fun l => ?_)
    · change _ = bandSystemSet _ _
      rw [bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp, hT'1, hU]
    · change _ = bandEnds _ _ l
      rw [bandEnds_append, bandEnds_comp, bandEnds_comp, hT'2, hUe]
  refine ⟨n + n', m + m', _, _, Fin.append σ σ', Fin.castAdd m' j,
    Prod.map (id : S → S) g ∘ D,
    isTangleParam_layers hca hca' hg hd hg' hd' fun p _ q _ => hsep p.2 q.2, hV'eq, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hV, himg]
    refine Prod.ext ?_ (funext fun l => ?_)
    · change _ = bandSystemSet _ _ \ _
      rw [bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp,
        Height.union_diff_image hinj hsep, hT1, hU]
    · change _ = bandEnds _ _ l \ _
      rw [bandEnds_append, bandEnds_comp, bandEnds_comp, Height.union_diff_image hinj hsep, hT2,
        hUe]
  · exact ((continuous_id.prodMap (hg.continuous)).comp_continuousOn hD)
  · intro t ht
    exact ⟨(congrArg (Prod.map (id : S → S) g) (htop t ht).1).trans (happ _).symm, (htop t ht).2⟩
  · intro u hu
    exact ⟨(congrArg (Prod.map (id : S → S) g) (hside u hu).1).trans (happ _).symm,
      (congrArg (Prod.map (id : S → S) g) (hside u hu).2).trans (happ _).symm⟩
  · intro p hp p' hp' hpp
    exact hinjD p hp p' hp' (hG hpp)
  · rw [congrArg Prod.fst hV, image_comp, disjoint_union_right]
    exact ⟨(disjoint_image_iff hG).2 hdisj, Height.disjoint_image_of_forall_ne hsep _ _⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The union of a tangle with a trivial arc, stacked above a tangle, is the union of the stack
with a trivial arc. -/
theorem isContractibleArcUnion_stack_left {T T' : StatedTangle I X L}
    (h : T.IsContractibleArcUnion T') (U : StatedTangle I X L) :
    (T.stack U).IsContractibleArcUnion (T'.stack U) :=
  isContractibleArcUnion_layers (U := U) h Height.contDiff_up Height.deriv_up_pos
    Height.contDiff_down Height.deriv_down_pos Height.up_ne_down rfl rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The union of a tangle with a trivial arc, stacked below a tangle, is the union of the stack
with a trivial arc. -/
theorem isContractibleArcUnion_stack_right {T T' : StatedTangle I X L}
    (h : T.IsContractibleArcUnion T') (U : StatedTangle I X L) :
    (U.stack T).IsContractibleArcUnion (U.stack T') :=
  isContractibleArcUnion_layers (U := U) h Height.contDiff_down Height.deriv_down_pos
    Height.contDiff_up Height.deriv_up_pos (fun s t => (Height.up_ne_down t s).symm)
    (Prod.ext (union_comm _ _) (funext fun _ => union_comm _ _))
    (Prod.ext (union_comm _ _) (funext fun _ => union_comm _ _))

variable (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ)

/-- The submodule of relations of the skein module of a marked surface is stable under stacking a
tangle on top. -/
theorem muller_mapDomain_mul_left_mem (u : StatedTangle.Class I P Unit)
    (x : StatedTangle.Class I P Unit →₀ R) (hx : x ∈ mullerSubmodule o P R q) :
    Finsupp.mapDomain (u * ·) x ∈ mullerSubmodule o P R q := by
  refine RelatorAlgebra.mapDomain_mem_span _ _ (fun ρ hρ => Submodule.subset_span ?_) x hx
  rcases hρ with hρ | ⟨T, T', h, rfl⟩
  · exact Or.inl (mapDomain_mul_left_mem_relators o R q u hρ)
  · induction u using Quot.ind with | _ U =>
    exact Or.inr ⟨U.stack T, U.stack T', isContractibleArcUnion_stack_right h U,
      Finsupp.mapDomain_single⟩

/-- The submodule of relations of the skein module of a marked surface is stable under stacking a
tangle below. -/
theorem muller_mapDomain_mul_right_mem (u : StatedTangle.Class I P Unit)
    (x : StatedTangle.Class I P Unit →₀ R) (hx : x ∈ mullerSubmodule o P R q) :
    Finsupp.mapDomain (· * u) x ∈ mullerSubmodule o P R q := by
  refine RelatorAlgebra.mapDomain_mem_span _ _ (fun ρ hρ => Submodule.subset_span ?_) x hx
  rcases hρ with hρ | ⟨T, T', h, rfl⟩
  · exact Or.inl (mapDomain_mul_right_mem_relators o R q u hρ)
  · induction u using Quot.ind with | _ U =>
    exact Or.inr ⟨T.stack U, T'.stack U, isContractibleArcUnion_stack_left h U,
      Finsupp.mapDomain_single⟩

end Skein.TangleStack
