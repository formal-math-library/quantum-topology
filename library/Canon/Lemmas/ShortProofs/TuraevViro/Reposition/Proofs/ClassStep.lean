/-
A property of triangulated surfaces carried along the steps between two discs with one rim.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Renaming
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.FlipSurface
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.MergeSurface
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.SplitSurface
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.Cell
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.Labelled

/-!
# The class step

Let two triangulations of a planar surface have vertices labelled increasingly in an ordered set,
so that they are images of triangulated discs with one word of labels on the rims and the same
points on the spine.  A property of labelled triangulations which is kept by flips off the spine
and by merges of vertices off the spine, both ways, passes from the first to a triangulation
which has the complex of the second and its points on the spine, and every cobordism into the
latter gives one into the second.

## Main definitions

* `IsFlipStable`, `IsMergeStable`: the property is kept by the steps.

## Main results

* `exists_labelled_of_reach`: along a sequence of steps.
* `exists_repositioned_of_isotopic_reach`: the class step up to an isotopy on the spine.
* `exists_repositioned_of_reach`: the class step with one spine.
-/

open Set Function Manifold BordismB AbstractSimplicialComplex TriangulationB TuraevViro
  TuraevViro.Surfaces
open scoped Topology Manifold unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {N : ClosedOrientedManifold 1} {S S₀ : BordismB (ClosedOrientedManifold.empty 1) N}
  {reversed : Bool} {ι : Type} {p : ι → N.carrier} {V : Type*} [LinearOrder V]
  {W : TwoBordism S₀ S}

variable (Q : ∀ T : SurfaceTriangulation reversed S p,
  (Fin T.triangulation.numVertices → V) → Prop) (P : Set V)

/-- The property passes through every flip of an edge which, like the new one, does not join two
vertices with labels in `P`. -/
def IsFlipStable : Prop :=
  ∀ (T T' : SurfaceTriangulation reversed S p) (ρ : Fin T.triangulation.numVertices → V)
    (φ : Fin T'.triangulation.numVertices → Fin T.triangulation.numVertices)
    (a b c d : Fin T.triangulation.numVertices),
    StrictMono ρ → IsFlip T.closure T'.closure a b c d φ →
    (∀ (y : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hy' : (y : Fin T'.triangulation.numVertices → ℝ) ∈
        T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map φ y : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization),
      ¬{c, d} ⊆ (carrier y).image φ →
        T'.triangulation.toHomeomorph ⟨_, hy'⟩ = T.triangulation.toHomeomorph ⟨_, hy⟩) →
    (ρ a ∉ P ∨ ρ b ∉ P) → (ρ c ∉ P ∨ ρ d ∉ P) → Q T ρ → Q T' (ρ ∘ φ)

/-- The property is kept by every merge of a vertex with label outside `P`, in both
directions. -/
def IsMergeStable : Prop :=
  ∀ (T T' : SurfaceTriangulation reversed S p) (ρ : Fin T.triangulation.numVertices → V)
    (φ : Fin T'.triangulation.numVertices → Fin T.triangulation.numVertices)
    (a b c x : Fin T.triangulation.numVertices),
    StrictMono ρ →
    IsBistellar T.triangulation.complex.toPreAbstractSimplicialComplex
      T'.triangulation.complex.toPreAbstractSimplicialComplex {a, b, c} {x} φ →
    (∀ i, i ∈ range φ ↔ i ≠ x) →
    (∀ t : Fin 3 → Fin T'.triangulation.numVertices,
      Finset.univ.image (φ ∘ t) ∈ T.triangulation.faces →
        (T'.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) t ↔
          T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) (φ ∘ t))) →
    (∀ j, (StringNet.walk T'.closure.toMap (T'.closure.base.1 (Sum.inr j))).map
        (fun y => (φ y.1.1, φ y.1.2)) =
      (StringNet.walk T.closure.toMap (T.closure.base.1 (Sum.inr j))).map
        fun y => (y.1.1, y.1.2)) →
    (∀ (y : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hy' : (y : Fin T'.triangulation.numVertices → ℝ) ∈
        T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map φ y : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization),
      ¬{a, b, c} ⊆ (carrier y).image φ →
        T'.triangulation.toHomeomorph ⟨_, hy'⟩ = T.triangulation.toHomeomorph ⟨_, hy⟩) →
    ρ x ∉ P → (Q T ρ ↔ Q T' (ρ ∘ φ))

variable {Q P}

/-- **Along a sequence of steps.**  A labelled triangulation with the property gives, for every
sequence of steps from its triangles, one with the triangles at the end, with the property and
with the same points on the edges `E` between vertices with labels in `P`. -/
theorem exists_labelled_of_reach [PreconnectedSpace S.carrier] {f : S.carrier → ℂ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f) (hfi : Injective f)
    (hfd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f z))
    (hflip : IsFlipStable Q P) (hmerge : IsMergeStable Q P) {E : Set (Finset V)}
    (hE : ∀ e ∈ E, (e : Set V) ⊆ P ∧ e.card ≤ 2) {T : SurfaceTriangulation reversed S p}
    {ρ : Fin T.triangulation.numVertices → V} {X X' : Finset (Finset V)}
    (hl : IsLabelled T.triangulation.faces ρ X) (hcov : ∀ e ∈ E, ∃ t ∈ X, e ⊆ t) (hQ : Q T ρ)
    (hr : Reach P X X') :
    ∃ (T' : SurfaceTriangulation reversed S p) (ρ' : Fin T'.triangulation.numVertices → V),
      IsLabelled T'.triangulation.faces ρ' X' ∧ Q T' ρ' ∧
      SamePoints T.triangulation T'.triangulation ρ ρ' E ∧ ∀ e ∈ E, ∃ t ∈ X', e ⊆ t := by
  induction hr with
  | refl => exact ⟨T, ρ, hl, hQ, .refl hl.strictMono.injective, hcov⟩
  | tail _ hs ih =>
    obtain ⟨T₁, ρ₁, hl₁, hQ₁, hsame, hcov₁⟩ := ih
    have hρ := hl₁.strictMono.injective
    cases hs with
    | @flip a b c d R hnodup hold hnew hab hcd =>
      obtain ⟨a, rfl⟩ := hl₁.mem_range _ (Finset.mem_insert_self _ _) a (by simp)
      obtain ⟨b, rfl⟩ := hl₁.mem_range _ (Finset.mem_insert_self _ _) b (by simp)
      obtain ⟨c, rfl⟩ := hl₁.mem_range _ (Finset.mem_insert_self _ _) c (by simp)
      obtain ⟨d, rfl⟩ := hl₁.mem_range _
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) d (by simp)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        hρ.eq_iff] at hnodup
      obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, -⟩ := hnodup
      have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := ⟨h1, h2, h3, h4, h5, h6⟩
      have hcdF : ({c, d} : Finset _) ∉ T₁.triangulation.faces := fun h => by
        obtain ⟨-, t, ht, hsub⟩ := (hl₁.faces_iff _).1 h
        have hct : ρ₁ c ∈ t := hsub (by simp)
        have hdt : ρ₁ d ∈ t := hsub (by simp)
        simp only [Finset.mem_insert] at ht
        rcases ht with rfl | rfl | ht
        · simp [hρ.eq_iff, Ne.symm h3, Ne.symm h5, Ne.symm h6] at hdt
        · simp [hρ.eq_iff, Ne.symm h2, Ne.symm h4, h6] at hct
        · exact hnew t ht hct hdt
      obtain ⟨T', φ, hF, hpoint⟩ := exists_flipSurface T₁ hf hfi hfd hne
        ((hl₁.faces_iff _).2 ⟨Finset.insert_nonempty _ _, _, Finset.mem_insert_self _ _,
          by simp⟩)
        ((hl₁.faces_iff _).2 ⟨Finset.insert_nonempty _ _, _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp⟩) hcdF
      refine ⟨T', ρ₁ ∘ φ, hl₁.flip hne hold hF.strictMono hF.surjective hF.faces_iff,
        hflip T₁ T' ρ₁ φ a b c d hl₁.strictMono hF hpoint hab hcd hQ₁,
        hsame.trans (samePoints_of_forall_not_subset hρ (A := {c, d}) (fun e he h => ?_) hpoint)
          hl₁ hcov₁, fun e he => ?_⟩
      · exact hcd.elim (fun h' => h' ((hE e he).1 (h (by simp))))
          fun h' => h' ((hE e he).1 (h (by simp)))
      · obtain ⟨t, ht, het⟩ := hcov₁ e he
        by_cases htR : t ∈ R
        · exact ⟨t, by simp [htR], het⟩
        have hnot : ρ₁ a ∉ e ∨ ρ₁ b ∉ e :=
          hab.imp (fun h' h => h' ((hE e he).1 h)) fun h' h => h' ((hE e he).1 h)
        simp only [Finset.mem_insert, htR, or_false] at ht
        rcases hnot with hn | hn
        · refine ⟨{ρ₁ b, ρ₁ c, ρ₁ d}, by simp, fun u hu => ?_⟩
          have hua : u ≠ ρ₁ a := fun e' => hn (e' ▸ hu)
          have := het hu
          rcases ht with rfl | rfl <;>
            simp only [Finset.mem_insert, Finset.mem_singleton, hua, false_or] at this ⊢ <;>
            rcases this with e' | e' <;> simp [e']
        · refine ⟨{ρ₁ a, ρ₁ c, ρ₁ d}, by simp, fun u hu => ?_⟩
          have hub : u ≠ ρ₁ b := fun e' => hn (e' ▸ hu)
          have := het hu
          rcases ht with rfl | rfl <;>
            simp only [Finset.mem_insert, Finset.mem_singleton, hub, false_or] at this ⊢ <;>
            rcases this with e' | e' <;> simp [e']
    | @merge a b c x R hnodup habc hx hxP =>
      obtain ⟨x, rfl⟩ := hl₁.mem_range _ (Finset.mem_insert_self _ _) x (by simp)
      obtain ⟨b, rfl⟩ := hl₁.mem_range _ (Finset.mem_insert_self _ _) b (by simp)
      obtain ⟨c, rfl⟩ := hl₁.mem_range _ (Finset.mem_insert_self _ _) c (by simp)
      obtain ⟨a, rfl⟩ := hl₁.mem_range _
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) a (by simp)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        hρ.eq_iff] at hnodup
      obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, -⟩ := hnodup
      have hne : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x := ⟨h1, h2, h3, h4, h5, h6⟩
      obtain ⟨htri, habcF, hstar⟩ := hl₁.merge_spec hne habc hx
      obtain ⟨T', φ, hB, hrange, hpos, hdisc, hpoint⟩ :=
        exists_mergeSurface T₁ hf hfi hfd hne htri habcF hstar
      refine ⟨T', ρ₁ ∘ φ, hl₁.merge hne hx hB.strictMono hrange hB.faces_iff,
        (hmerge T₁ T' ρ₁ φ a b c x hl₁.strictMono hB hrange hpos hdisc hpoint hxP).1 hQ₁,
        hsame.trans (samePoints_of_forall_not_subset hρ (A := {a, b, c}) (fun e he h => ?_)
          hpoint) hl₁ hcov₁, fun e he => ?_⟩
      · have := (Finset.card_le_card h).trans (hE e he).2
        rw [Finset.card_image_of_injective _ hρ,
          Finset.card_eq_three.2 ⟨a, b, c, h1, h2, h4, rfl⟩] at this
        omega
      · obtain ⟨t, ht, het⟩ := hcov₁ e he
        by_cases htR : t ∈ R
        · exact ⟨t, by simp [htR], het⟩
        refine ⟨_, Finset.mem_insert_self _ _, fun u hu => ?_⟩
        have hux : u ≠ ρ₁ x := fun e' => hxP (e' ▸ (hE e he).1 hu)
        have := het hu
        simp only [Finset.mem_insert, htR, or_false] at ht
        rcases ht with rfl | rfl | rfl <;>
          simp only [Finset.mem_insert, Finset.mem_singleton, hux, false_or, or_false]
            at this ⊢ <;>
          rcases this with e' | e' <;> simp [e']
    | @split a b c v R hnodup habc hx hxP =>
      obtain ⟨a, rfl⟩ := hl₁.mem_range _ (Finset.mem_insert_self _ _) a (by simp)
      obtain ⟨b, rfl⟩ := hl₁.mem_range _ (Finset.mem_insert_self _ _) b (by simp)
      obtain ⟨c, rfl⟩ := hl₁.mem_range _ (Finset.mem_insert_self _ _) c (by simp)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        hρ.eq_iff] at hnodup
      obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, -⟩ := hnodup
      have hv : ∀ i, ρ₁ i ≠ v := fun i hi => by
        obtain ⟨-, t, ht, hsub⟩ := (hl₁.faces_iff _).1 (T₁.triangulation.singleton_mem i)
        have hit : ρ₁ i ∈ t := hsub (by simp)
        rw [hi] at hit
        rcases Finset.mem_insert.1 ht with rfl | ht
        · simp [Ne.symm h3, Ne.symm h5, Ne.symm h6] at hit
        · exact hx t ht hit
      obtain ⟨k, hk⟩ := exists_place hl₁.strictMono hv
      obtain ⟨T', φ, x, hB, hrange, hplace, hfaces, hpos, hdisc, hpoint⟩ :=
        exists_splitSurface T₁ hf hfi hfd ⟨h1, h2, h4⟩
          ((hl₁.faces_iff _).2 ⟨Finset.insert_nonempty _ _, _, Finset.mem_insert_self _ _,
            by simp⟩) k
      obtain ⟨ρ', hρ', hρx, hρφ⟩ := exists_extended_labels hl₁.strictMono hv hB.strictMono hrange
        fun i => (hplace i).trans (hk i)
      subst hρx
      have hcomp : ρ' ∘ φ = ρ₁ := funext hρφ
      have hpts : SamePoints T'.triangulation T₁.triangulation ρ' (ρ' ∘ φ) E :=
        samePoints_of_forall_not_subset hρ'.injective (A := {φ a, φ b, φ c}) (fun e he h => by
          have := (Finset.card_le_card h).trans (hE e he).2
          rw [Finset.card_image_of_injective _ hρ'.injective,
            Finset.card_eq_three.2 ⟨φ a, φ b, φ c, hB.strictMono.injective.ne h1,
              hB.strictMono.injective.ne h2, hB.strictMono.injective.ne h4, rfl⟩] at this
          omega) hpoint
      rw [hcomp] at hpts
      refine ⟨T', ρ', hl₁.split ⟨h1, h2, h4⟩ habc hx hρ' hρφ hrange hfaces,
        (hmerge T' T₁ ρ' φ (φ a) (φ b) (φ c) x hρ' hB hrange hpos hdisc hpoint hxP).2
          (hcomp ▸ hQ₁),
        hsame.trans hpts.symm hl₁ hcov₁, fun e he => ?_⟩
      obtain ⟨t, ht, het⟩ := hcov₁ e he
      rcases Finset.mem_insert.1 ht with rfl | ht
      · obtain ⟨u, hu, hue⟩ : ∃ u ∈ ({ρ₁ a, ρ₁ b, ρ₁ c} : Finset V), u ∉ e := by
          by_contra hall
          push Not at hall
          have := (Finset.card_le_card hall).trans (hE e he).2
          rw [Finset.card_eq_three.2 ⟨_, _, _, hρ.ne h1, hρ.ne h2, hρ.ne h4, rfl⟩] at this
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · refine ⟨{ρ' x, ρ₁ b, ρ₁ c}, by simp, fun w hw => ?_⟩
          have hwa : w ≠ ρ₁ a := fun e' => hue (e' ▸ hw)
          have := het hw
          simp only [Finset.mem_insert, Finset.mem_singleton, hwa, false_or] at this ⊢
          exact Or.inr this
        · refine ⟨{ρ₁ a, ρ' x, ρ₁ c}, by simp, fun w hw => ?_⟩
          have hwb : w ≠ ρ₁ b := fun e' => hue (e' ▸ hw)
          have := het hw
          simp only [Finset.mem_insert, Finset.mem_singleton, hwb, false_or] at this ⊢
          exact this.imp_right Or.inr
        · refine ⟨{ρ₁ a, ρ₁ b, ρ' x}, by simp, fun w hw => ?_⟩
          have hwc : w ≠ ρ₁ c := fun e' => hue (e' ▸ hw)
          have := het hw
          simp only [Finset.mem_insert, Finset.mem_singleton, hwc, or_false] at this ⊢
          exact this.imp_right Or.inl
      · exact ⟨t, by simp [ht], het⟩

/-- A point with weight at two vertices only is the image of a point of an edge. -/
theorem exists_map_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) {y : stdSimplex ℝ (Fin n)}
    (hy : ∀ k, k ≠ i → k ≠ j → (y : Fin n → ℝ) k = 0) :
    ∃ z : stdSimplex ℝ (Fin 2), stdSimplex.map ![i, j] z = y := by
  have hinj : Injective ![i, j] := fun k l h => by
    fin_cases k <;> fin_cases l <;> simp_all [hij.symm]
  refine ⟨⟨fun k => (y : Fin n → ℝ) (![i, j] k), fun k => y.2.1 _, ?_⟩,
    Subtype.ext (funext fun l => ?_)⟩
  · refine (Fintype.sum_of_injective ![i, j] hinj _ (y : Fin n → ℝ) (fun l hl => hy l ?_ ?_)
      fun k => rfl).trans y.2.2
    · exact fun e => hl ⟨0, e.symm⟩
    · exact fun e => hl ⟨1, e.symm⟩
  · by_cases hl : l ∈ range ![i, j]
    · obtain ⟨k, rfl⟩ := hl
      exact map_apply_injective hinj _ k
    · refine Eq.trans ?_ (hy l (fun e => hl ⟨0, e.symm⟩) fun e => hl ⟨1, e.symm⟩).symm
      exact (map_mem_closedFace ![i, j] (s := Finset.univ.image ![i, j])
        (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)) _).2 l fun hk =>
        hl ((Finset.mem_image.1 hk).imp fun _ h => h.2)

section Discs

variable {n : ℕ} {F : Set (Finset (Fin n))} {U : Type*} [DecidableEq U] {w : List U}
  {D : Finset (Finset U)} {π : U → Fin n} {ρ : Fin n → V}

/-- The labelled triangles of the image of a disc. -/
theorem isLabelled_of_disc (hd : Disc w D) (hπ : IsImmersed π w D) (hρ : StrictMono ρ)
    (hD : ∀ s, s ∈ F ↔ s.Nonempty ∧ ∃ t ∈ D, s ⊆ t.image π) :
    IsLabelled F ρ (D.image (Finset.image (ρ ∘ π))) := by
  refine ⟨hρ, fun u hu => ?_, fun u hu v hv => ?_, fun s => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    rw [← Finset.image_image, Finset.card_image_of_injective _ hρ.injective,
      Finset.card_image_of_injOn, hd.card_eq ht]
    intro i hi k hk e
    by_cases hiw : i ∈ w
    · by_cases hkw : k ∈ w
      · by_contra hik
        rcases hπ.isSide t ht i hi k hk hiw hkw hik with hs | hs
        · exact hπ.side_ne _ hs e
        · exact hπ.side_ne _ hs e.symm
      · exact (hπ.injOn_inner t ht k hk t ht i hi hkw e.symm).symm
    · exact hπ.injOn_inner t ht i hi t ht k hk hiw e
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨π i, rfl⟩
  · rw [hD]
    refine and_congr_right fun _ => ⟨fun ⟨t, ht, hsub⟩ =>
      ⟨_, Finset.mem_image_of_mem _ ht, ?_⟩, fun ⟨u, hu, hsub⟩ => ?_⟩
    · rw [← Finset.image_image]
      exact Finset.image_subset_image hsub
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
      rw [← Finset.image_image] at hsub
      exact ⟨t, ht, (Finset.image_subset_image_iff hρ.injective).1 hsub⟩

omit [LinearOrder V] in
/-- The sides of the rim lie in labelled triangles. -/
theorem exists_subset_of_side [DecidableEq V] (hd : Disc w D) {κ : U → V} {p : U × U}
    (hp : p ∈ sides w) : ∃ u ∈ D.image (Finset.image κ), ({κ p.1, κ p.2} : Finset V) ⊆ u := by
  obtain ⟨t, ht, h1, h2⟩ := hd.exists_mem_side hp
  refine ⟨_, Finset.mem_image_of_mem _ ht, ?_⟩
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨Finset.mem_image_of_mem κ h1, Finset.mem_image_of_mem κ h2⟩

end Discs

open Classical in
/-- **The class step up to an isotopy.**  The triangulations `T` and `T₂` are images of discs `D`,
`D₂` with one word of labels on the rims, and their points on the spine differ by an isotopy `G₀`
which fixes the circles; the spine of `T₂` contains the circles, does not turn back and has a side
covered once.  If `T` has a property stable under the steps then some triangulation `T₁` has it,
with the complex of `T₂` and such that every triangulated cobordism into `T₁` gives one into `T₂`
with the same complex and positive orderings. -/
theorem exists_repositioned_of_isotopic_reach [Infinite V] [PreconnectedSpace S.carrier]
    {f : S.carrier → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f) (hfi : Injective f)
    (hfd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f z))
    {T T₂ : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
    {ρ₂ : Fin T₂.triangulation.numVertices → V} (hρ : StrictMono ρ) (hρ₂ : StrictMono ρ₂)
    {U : Type*} [DecidableEq U] {w : List U} {D : Finset (Finset U)} (hd : Disc w D)
    {π : U → Fin T.triangulation.numVertices} (hπ : IsImmersed π w D)
    (hD : ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D, s ⊆ t.image π)
    {U₂ : Type*} [Fintype U₂] [DecidableEq U₂] {w₂ : List U₂} {D₂ : Finset (Finset U₂)}
    (hd₂ : Disc w₂ D₂) {π₂ : U₂ → Fin T₂.triangulation.numVertices} (hπ₂ : IsImmersed π₂ w₂ D₂)
    (hD₂ : ∀ s, s ∈ T₂.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D₂, s ⊆ t.image π₂)
    (hword : w.map (ρ ∘ π) = w₂.map (ρ₂ ∘ π₂))
    (hturn : ∀ a b c, (a, b) ∈ sides w₂ → (b, c) ∈ sides w₂ → π₂ a ≠ π₂ c)
    (hone : ∃ q ∈ sides w₂, ∀ q' ∈ sides w₂,
      ({π₂ q'.1, π₂ q'.2} : Finset (Fin T₂.triangulation.numVertices)) = {π₂ q.1, π₂ q.2} →
        q' = q)
    (hcirc : ∀ y, ∃ q ∈ sides w₂,
      S.outCollar (⟨0, le_rfl⟩, y) ∈ T₂.triangulation.simplex {π₂ q.1, π₂ q.2})
    {G₀ : I → S.carrier → S.carrier} (hG₀ : Continuous fun q : I × S.carrier => G₀ q.1 q.2)
    (hG₀b : ∀ t, Bijective (G₀ t)) (hG₀0 : ∀ x, G₀ 0 x = x)
    (hG₀circ : ∀ t y, G₀ t (S.outCollar (⟨0, le_rfl⟩, y)) = S.outCollar (⟨0, le_rfl⟩, y))
    (hspine : ∀ i j i' j', ρ i = ρ₂ i' → ρ j = ρ₂ j' →
      ({ρ i, ρ j} : Finset V) ∈
        {e : Finset V | ∃ q ∈ sides (w₂.map (ρ₂ ∘ π₂)), e = {q.1, q.2}} →
      ∀ (z : stdSimplex ℝ (Fin 2))
        (hz : (stdSimplex.map ![i, j] z : _ → ℝ) ∈ T.triangulation.complex.stdRealization)
        (hz' : (stdSimplex.map ![i', j'] z : _ → ℝ) ∈ T₂.triangulation.complex.stdRealization),
        G₀ 1 (T.triangulation.toHomeomorph ⟨_, hz⟩) = T₂.triangulation.toHomeomorph ⟨_, hz'⟩)
    (hflip : IsFlipStable Q (rimImage (ρ₂ ∘ π₂) w₂))
    (hmerge : IsMergeStable Q (rimImage (ρ₂ ∘ π₂) w₂)) (hQ : Q T ρ) :
    ∃ (T₁ : SurfaceTriangulation reversed S p) (ρ₁ : Fin T₁.triangulation.numVertices → V)
      (φ : Fin T₂.triangulation.numVertices → Fin T₁.triangulation.numVertices),
      Q T₁ ρ₁ ∧ StrictMono φ ∧ Surjective φ ∧ (∀ i, ρ₁ (φ i) = ρ₂ i) ∧
      (∀ s, s ∈ T₂.triangulation.faces ↔ s.image φ ∈ T₁.triangulation.faces) ∧
      ∀ {T₀ : SurfaceTriangulation reversed S₀ p} (K : CobordismTriangulation W T₀ T₁),
        ∃ (K' : CobordismTriangulation W T₀ T₂)
          (g : Fin K.triangulation.numVertices → Fin K'.triangulation.numVertices),
          StrictMono g ∧ Surjective g ∧
          (∀ s, s ∈ K'.triangulation.faces ↔ ∃ t ∈ K.triangulation.faces, t.image g = s) ∧
          (∀ u : Fin 4 → Fin K.triangulation.numVertices, Injective u →
            Finset.univ.image u ∈ K.triangulation.faces →
              (K'.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation)
                  (Quot.mk _) (g ∘ u) ↔
                K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation)
                  (Quot.mk _) u)) ∧
          (∀ i, K'.relative.source i = g (K.relative.source i)) ∧
          ∀ i, K'.relative.target i = g (K.relative.target (φ i)) := by
  classical
  set E : Set (Finset V) := {e | ∃ q ∈ sides (w₂.map (ρ₂ ∘ π₂)), e = {q.1, q.2}}
  have hP : rimImage (ρ ∘ π) w = rimImage (ρ₂ ∘ π₂) w₂ := by rw [rimImage, rimImage, hword]
  have hE : ∀ e ∈ E, (e : Set V) ⊆ rimImage (ρ₂ ∘ π₂) w₂ ∧ e.card ≤ 2 := fun e he => by
    obtain ⟨q, hq, rfl⟩ := he
    obtain ⟨h1, h2⟩ := mem_of_mem_sides hq
    refine ⟨?_, Finset.card_le_two⟩
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact insert_subset h1 (singleton_subset_iff.2 h2)
  have hl := isLabelled_of_disc hd hπ hρ hD
  have hl₂ := isLabelled_of_disc hd₂ hπ₂ hρ₂ hD₂
  have hcov : ∀ e ∈ E, ∃ t ∈ D.image (Finset.image (ρ ∘ π)), e ⊆ t := fun e he => by
    obtain ⟨q, hq, rfl⟩ := he
    rw [← hword, sides_map, List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    exact exists_subset_of_side hd (κ := ρ ∘ π) hq'
  have hreach : Reach (rimImage (ρ₂ ∘ π₂) w₂) (D.image (Finset.image (ρ ∘ π)))
      (D₂.image (Finset.image (ρ₂ ∘ π₂))) := by
    rw [← hP]
    exact reach_of_map_eq hd (hπ.comp hρ.injective) hd₂ (hπ₂.comp hρ₂.injective) hword
  obtain ⟨T₁, ρ₁, hl₁, hQ₁, hsame, hcov₁⟩ :=
    exists_labelled_of_reach hf hfi hfd hflip hmerge hE hl hcov hQ hreach
  obtain ⟨φ, hφ, hφs, hρφ, hfaces⟩ :=
    hl₁.exists_numbering hl₂ T₁.triangulation.singleton_mem T₂.triangulation.singleton_mem
  have hpts : ∀ i j i' j', ρ₁ i = ρ₂ i' → ρ₁ j = ρ₂ j' → ({ρ₁ i, ρ₁ j} : Finset V) ∈ E →
      ∀ (z : stdSimplex ℝ (Fin 2))
        (hz : (stdSimplex.map ![i, j] z : _ → ℝ) ∈ T₁.triangulation.complex.stdRealization)
        (hz' : (stdSimplex.map ![i', j'] z : _ → ℝ) ∈ T₂.triangulation.complex.stdRealization),
        G₀ 1 (T₁.triangulation.toHomeomorph ⟨_, hz⟩) =
          T₂.triangulation.toHomeomorph ⟨_, hz'⟩ := by
    intro i j i' j' hi hj he z hz hz'
    obtain ⟨t, ht, hsub⟩ := hcov _ he
    obtain ⟨iT, hiT⟩ := hl.mem_range t ht (ρ₁ i) (hsub (by simp))
    obtain ⟨jT, hjT⟩ := hl.mem_range t ht (ρ₁ j) (hsub (by simp))
    have hface : ({iT, jT} : Finset _) ∈ T.triangulation.complex.faces := (hl.faces_iff _).2
      ⟨Finset.insert_nonempty _ _, t, ht, by simpa [hiT, hjT] using hsub⟩
    have hzT : (stdSimplex.map ![iT, jT] z : _ → ℝ) ∈ T.triangulation.complex.stdRealization :=
      T.triangulation.complex.map_mem_realization _ hface (fun k => by fin_cases k <;> simp) z
    rw [hsame.symm i j iT jT hiT.symm hjT.symm he z hz hzT]
    exact hspine iT jT i' j' (hiT.trans hi) (hjT.trans hj) (by rwa [hiT, hjT]) z hzT hz'
  have hD₁ : ∀ s, s ∈ T₁.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D₂, s ⊆ t.image (φ ∘ π₂) :=
    fun s => by
    have hcomp : ρ₁ ∘ φ ∘ π₂ = ρ₂ ∘ π₂ := funext fun i => hρφ _
    rw [hl₁.faces_iff]
    refine and_congr_right fun _ => ⟨fun ⟨u, hu, hsub⟩ => ?_, fun ⟨t, ht, hsub⟩ => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
      rw [← hcomp, ← Finset.image_image] at hsub
      exact ⟨t, ht, (Finset.image_subset_image_iff hl₁.strictMono.injective).1 hsub⟩
    · refine ⟨_, Finset.mem_image_of_mem _ ht, ?_⟩
      rw [← hcomp, ← Finset.image_image]
      exact Finset.image_subset_image hsub
  -- the points of a side of the spine
  have hside : ∀ q ∈ sides w₂, ∀ z : stdSimplex ℝ (Fin 2),
      ∀ (hz : (stdSimplex.map ![φ (π₂ q.1), φ (π₂ q.2)] z : _ → ℝ) ∈
          T₁.triangulation.complex.stdRealization)
        (hz' : (stdSimplex.map ![π₂ q.1, π₂ q.2] z : _ → ℝ) ∈
          T₂.triangulation.complex.stdRealization),
        G₀ 1 (T₁.triangulation.toHomeomorph ⟨_, hz⟩) = T₂.triangulation.toHomeomorph ⟨_, hz'⟩ :=
    fun q hq z hz hz' => hpts _ _ _ _ (hρφ _) (hρφ _) ⟨(ρ₂ (π₂ q.1), ρ₂ (π₂ q.2)), by
      rw [sides_map]; exact List.mem_map.2 ⟨q, hq, rfl⟩, by rw [hρφ, hρφ]⟩ z hz hz'
  refine ⟨T₁, ρ₁, φ, hQ₁, hφ, hφs, hρφ, hfaces, fun {T₀} K =>
    exists_repositioned_of_isotopic_disc K hφ hφs hfaces hd₂ (hπ₂.comp hφ.injective) hD₁
      (fun a b c hab hbc e => hturn a b c hab hbc (hφ.injective e)) ?_ (fun y => ?_)
      hG₀ hG₀b hG₀0 hG₀circ fun x hx hy ⟨q, hq, hsub⟩ => ?_⟩
  · obtain ⟨q, hq, hq'⟩ := hone
    refine ⟨q, hq, fun q' hq'' e => hq' q' hq'' (Finset.image_injective hφ.injective ?_)⟩
    simpa using e
  · obtain ⟨q, hq, hmem⟩ := hcirc y
    obtain ⟨v, hv, hve⟩ := hmem
    refine ⟨q, hq, ?_⟩
    have hq12 : π₂ q.1 ≠ π₂ q.2 := hπ₂.side_ne q hq
    obtain ⟨z, hz⟩ := exists_map_pair hq12 (y := ⟨v.1, hv.1⟩) fun k h1 h2 =>
      hv.2 k (by simp [h1, h2])
    have hmem₁ : (stdSimplex.map ![φ (π₂ q.1), φ (π₂ q.2)] z : _ → ℝ) ∈
        closedFace {φ (π₂ q.1), φ (π₂ q.2)} :=
      map_mem_closedFace _ (fun k => by fin_cases k <;> simp) z
    have hface : ({φ (π₂ q.1), φ (π₂ q.2)} : Finset _) ∈ T₁.triangulation.complex.faces := by
      obtain ⟨t, ht, h1, h2⟩ := hd₂.exists_mem_side hq
      refine (hD₁ _).2 ⟨Finset.insert_nonempty _ _, t, ht, ?_⟩
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Finset.mem_image_of_mem (φ ∘ π₂) h1, Finset.mem_image_of_mem (φ ∘ π₂) h2⟩
    refine ⟨⟨_, closedFace_subset_realization _ hface hmem₁⟩, hmem₁,
      (hG₀b 1).1 (Eq.trans ?_ (hve.trans (hG₀circ 1 y).symm))⟩
    refine (hside q hq z _ (by rw [hz]; exact v.2)).trans (congrArg _ (Subtype.ext ?_))
    exact (congrArg (fun r : stdSimplex ℝ _ => (r : _ → ℝ)) hz :)
  · have hq12 : π₂ q.1 ≠ π₂ q.2 := hπ₂.side_ne q hq
    obtain ⟨z, rfl⟩ := exists_map_pair hq12 (y := x) fun k h1 h2 => by
      by_contra h0
      have := hsub (Finset.mem_image_of_mem φ (mem_carrier.2 h0))
      simp [hφ.injective.eq_iff, h1, h2] at this
    have hm : stdSimplex.map φ (stdSimplex.map ![π₂ q.1, π₂ q.2] z) =
        stdSimplex.map ![φ (π₂ q.1), φ (π₂ q.2)] z := by
      rw [stdSimplex.map_comp_apply, show φ ∘ ![π₂ q.1, π₂ q.2] = ![φ (π₂ q.1), φ (π₂ q.2)] from
        funext fun k => by fin_cases k <;> rfl]
    exact (hside q hq z (by rw [← hm]; exact hy) hx).symm.trans (congrArg (G₀ 1)
      (congrArg _ (Subtype.ext (congrArg (fun r : stdSimplex ℝ _ => (r : _ → ℝ)) hm.symm :))))

open Classical in
/-- **The class step.**  The triangulations `T` and `T₂` are images of discs `D`, `D₂` with one
word of labels on the rims and have the same points on the spine; the spine of `T₂` contains the
circles, does not turn back and has a side covered once.  If `T` has a property stable under the
steps then some triangulation `T₁` has it, with the complex of `T₂` and such that every
triangulated cobordism into `T₁` gives one into `T₂` with the same complex and positive
orderings. -/
theorem exists_repositioned_of_reach [Infinite V] [PreconnectedSpace S.carrier]
    {f : S.carrier → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f) (hfi : Injective f)
    (hfd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f z))
    {T T₂ : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
    {ρ₂ : Fin T₂.triangulation.numVertices → V} (hρ : StrictMono ρ) (hρ₂ : StrictMono ρ₂)
    {U : Type*} [DecidableEq U] {w : List U} {D : Finset (Finset U)} (hd : Disc w D)
    {π : U → Fin T.triangulation.numVertices} (hπ : IsImmersed π w D)
    (hD : ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D, s ⊆ t.image π)
    {U₂ : Type*} [Fintype U₂] [DecidableEq U₂] {w₂ : List U₂} {D₂ : Finset (Finset U₂)}
    (hd₂ : Disc w₂ D₂) {π₂ : U₂ → Fin T₂.triangulation.numVertices} (hπ₂ : IsImmersed π₂ w₂ D₂)
    (hD₂ : ∀ s, s ∈ T₂.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D₂, s ⊆ t.image π₂)
    (hword : w.map (ρ ∘ π) = w₂.map (ρ₂ ∘ π₂))
    (hturn : ∀ a b c, (a, b) ∈ sides w₂ → (b, c) ∈ sides w₂ → π₂ a ≠ π₂ c)
    (hone : ∃ q ∈ sides w₂, ∀ q' ∈ sides w₂,
      ({π₂ q'.1, π₂ q'.2} : Finset (Fin T₂.triangulation.numVertices)) = {π₂ q.1, π₂ q.2} →
        q' = q)
    (hcirc : ∀ y, ∃ q ∈ sides w₂,
      S.outCollar (⟨0, le_rfl⟩, y) ∈ T₂.triangulation.simplex {π₂ q.1, π₂ q.2})
    (hspine : SamePoints T.triangulation T₂.triangulation ρ ρ₂
      {e | ∃ q ∈ sides (w₂.map (ρ₂ ∘ π₂)), e = {q.1, q.2}})
    (hflip : IsFlipStable Q (rimImage (ρ₂ ∘ π₂) w₂))
    (hmerge : IsMergeStable Q (rimImage (ρ₂ ∘ π₂) w₂)) (hQ : Q T ρ) :
    ∃ (T₁ : SurfaceTriangulation reversed S p) (ρ₁ : Fin T₁.triangulation.numVertices → V)
      (φ : Fin T₂.triangulation.numVertices → Fin T₁.triangulation.numVertices),
      Q T₁ ρ₁ ∧ StrictMono φ ∧ Surjective φ ∧ (∀ i, ρ₁ (φ i) = ρ₂ i) ∧
      (∀ s, s ∈ T₂.triangulation.faces ↔ s.image φ ∈ T₁.triangulation.faces) ∧
      ∀ {T₀ : SurfaceTriangulation reversed S₀ p} (K : CobordismTriangulation W T₀ T₁),
        ∃ (K' : CobordismTriangulation W T₀ T₂)
          (g : Fin K.triangulation.numVertices → Fin K'.triangulation.numVertices),
          StrictMono g ∧ Surjective g ∧
          (∀ s, s ∈ K'.triangulation.faces ↔ ∃ t ∈ K.triangulation.faces, t.image g = s) ∧
          (∀ u : Fin 4 → Fin K.triangulation.numVertices, Injective u →
            Finset.univ.image u ∈ K.triangulation.faces →
              (K'.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation)
                  (Quot.mk _) (g ∘ u) ↔
                K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation)
                  (Quot.mk _) u)) ∧
          (∀ i, K'.relative.source i = g (K.relative.source i)) ∧
          ∀ i, K'.relative.target i = g (K.relative.target (φ i)) :=
  exists_repositioned_of_isotopic_reach hf hfi hfd hρ hρ₂ hd hπ hD hd₂ hπ₂ hD₂ hword hturn hone
    hcirc (G₀ := fun _ x => x) continuous_snd (fun _ => bijective_id) (fun _ => rfl)
    (fun _ _ => rfl) hspine hflip hmerge hQ

end ShortProofs.TuraevViroExtended
