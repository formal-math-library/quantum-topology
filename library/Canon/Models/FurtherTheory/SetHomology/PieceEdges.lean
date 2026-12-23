import Canon.Lemmas.FactorizationHomology.CubeUnion
import Canon.Lemmas.FactorizationHomology.Properties.CoCartesianExact
import Canon.Lemmas.FactorizationHomology.Properties.Lift
import Canon.Models.FurtherTheory.SetHomology.Family

/-!
# Edges of the families of framed manifolds

The edges of the families of framed manifolds and of unions of cubes are those of morphisms.

## Main definitions and results

* `FurtherTheory.SetHomology.pieceEdge`, `FurtherTheory.SetHomology.cubeEdge`: these edges.
-/

open CategoryTheory SSet Simplicial Opposite
open InfinityCat FactorizationHomology ChainFactorization.TruthValueTheories

noncomputable section

namespace FurtherTheory.SetHomology

variable {n : ℕ} {X Y Z : FrFam.{1} n}

/-- The edge of a morphism of families of pieces. -/
def pieceEdge (f : X ⟶ Y) : Edge (FrOp.vertex X) (FrOp.vertex Y) :=
  (nerve.edgeMk f).map (FrOp.ofNerve n)

theorem pieceEdge_id (X : FrFam.{1} n) : pieceEdge (𝟙 X) = Edge.id (FrOp.vertex X) :=
  (congrArg (fun e => Edge.map e (FrOp.ofNerve n)) (nerve.edgeMk_id X)).trans (Edge.map_id _ _)

/-- The triangle of a composite. -/
def pieceTriangle (f : X ⟶ Y) (g : Y ⟶ Z) :
    Edge.CompStruct (pieceEdge f) (pieceEdge g) (pieceEdge (f ≫ g)) :=
  ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.map (FrOp.ofNerve n)

theorem exists_eq_pieceEdge (u : Edge (FrOp.vertex X) (FrOp.vertex Y)) : ∃ f : X ⟶ Y,
    u = pieceEdge f := by
  obtain ⟨f, hf⟩ := FrOp.exists_eq_ofNerve_app_mk₁_of_δ u.edge u.src_eq u.tgt_eq
  exact ⟨f, Edge.ext hf⟩

theorem idx_pieceEdge (f : X ⟶ Y) : idx (FrOp.proj n) (pieceEdge f) = FrFam.Hom.index f :=
  mk₁_injective (D := FinPtd.{1}) ((mk₁_homEquiv (E := FinPtd.{1}) _).trans (FrOp.proj_app_edge f))

variable {m l : ℕ} {k : Fin m → ℕ} {k' : Fin l → ℕ}

/-- The edge of a rectilinear morphism of families of unions of cubes. -/
def cubeEdge (f : RectFam.cubes.{1} (n := n) k ⟶ RectFam.cubes k') :
    Edge (cubesVertex (n := n) k) (cubesVertex k') :=
  Edge.mk ⟨_, edge_mem_cubeFamilies f.1 (fun i => ⟨k i, rfl⟩) (fun j => ⟨k' j, rfl⟩) f.2⟩
    (Subtype.ext (FrOp.δ_one_ofNerve_app_mk₁ f.1)) (Subtype.ext (FrOp.δ_zero_ofNerve_app_mk₁ f.1))

theorem cubeEdge_map (f : RectFam.cubes.{1} (n := n) k ⟶ RectFam.cubes k') :
    (cubeEdge f).map (cubeFamilies.{1} n).ι = pieceEdge f.1 :=
  rfl

theorem idx_cubeEdge (f : RectFam.cubes.{1} (n := n) k ⟶ RectFam.cubes k') :
    idx ((cubeFamilies.{1} n).ι ≫ FrOp.proj n) (cubeEdge f) = FrFam.Hom.index f.1 :=
  idx_pieceEdge f.1

/-- A morphism from a family of single cubes to the target of an exact morphism factors through
it. -/
theorem exists_comp_eq {A : FrFam.{1} n} {f : X ⟶ Y} (hf : FrFam.Hom.IsExact f)
    (hA : ∀ a, A.piece a = Sum.inl 1) (g : A ⟶ Y) : ∃ h : A ⟶ X, h ≫ f = g := by
  have key : ∀ a, ∃ s : FrFam.Slot (A.piece a) X, FrFam.Slot.comp f.1 s = g.1 a ∧
      ∀ i e, s = Sum.inr ⟨i, e⟩ → ∃ j ε, f.1 i = Sum.inr ⟨j, ε⟩ := by
    intro a
    rcases hg : g.1 a with u | ⟨j, e⟩
    · exact ⟨Sum.inl PUnit.unit, rfl, fun i e h => (Sum.inl_ne_inr h).elim⟩
    · have := FrFam.nonempty_pts_of_eq_cube (hA a)
      have := FrFam.preconnectedSpace_pts_of_eq_cube (hA a)
      obtain ⟨⟨i, hi⟩, hr⟩ := (hf j).exists_range_subset (fun _ : Unit => e) continuous_const
      have hs := FrFam.Hom.emb_spec f hi
      refine ⟨Sum.inr ⟨i, Emb1.lift ((hf j).hasSmoothInverse ⟨i, hi⟩) e (hr ())⟩, ?_, ?_⟩
      · rw [FrFam.Slot.comp_inr_inr f.1 i _ hs, Emb1.comp_lift]
      · rintro i' e' h
        obtain ⟨rfl, -⟩ := Sigma.mk.inj (Sum.inr.inj h)
        exact ⟨j, _, hs⟩
  choose s hs hsf using key
  refine ⟨⟨s, fun a a' i e e' hne h h' => ?_⟩, Subtype.ext (funext hs)⟩
  obtain ⟨j, ε, hε⟩ := hsf a i e h
  have h₁ := hs a
  have h₂ := hs a'
  rw [h, FrFam.Slot.comp_inr_inr f.1 i _ hε] at h₁
  rw [h', FrFam.Slot.comp_inr_inr f.1 i _ hε] at h₂
  have := g.2 a a' j _ _ hne h₁.symm h₂.symm
  rw [Set.disjoint_left] at this ⊢
  rintro _ ⟨p, rfl⟩ ⟨p', hp⟩
  exact this ⟨p, rfl⟩ ⟨p', congrArg ε.map hp⟩

/-- The action of a morphism on a whole product. -/
theorem Family.act_comp_apply (T : Family (FrOp.proj.{1} n)) (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : ∀ i, T.mem (FrOp.vertex X) i) (k) :
    T.act (pieceEdge (f ≫ g)) k (fun i _ => z i) =
      T.act (pieceEdge g) k fun j _ => T.act (pieceEdge f) j fun i _ => z i :=
  T.act_comp (pieceTriangle f g) k _

/-- The part of an action over a member only depends on the members that go there. -/
theorem Family.IsStrong.act_eq {T : Family (FrOp.proj.{1} n)} (hT : T.IsStrong) {f f' : X ⟶ Y}
    (j : Fin Y.card) (h : ∀ i, f.1 i = f'.1 i ∨
      FrFam.Hom.index f i ≠ some j ∧ FrFam.Hom.index f' i ≠ some j)
    (z : ∀ i, T.mem (FrOp.vertex X) i) :
    T.act (pieceEdge f) j (fun i _ => z i) = T.act (pieceEdge f') j fun i _ => z i := by
  classical
  obtain ⟨U, r, hr, hex⟩ := FrFam.exists_isExact Y fun j' =>
    if j' = j then some (0 : Fin 1) else none
  have hs : ∀ i (s : FrFam.Slot (X.piece i) Y), s.index ≠ some j →
      FrFam.Slot.comp r.1 s = Sum.inl PUnit.unit := by
    rintro i (u | ⟨j', e⟩) hj
    · rfl
    · exact FrFam.Slot.comp_inr_inl r.1 j' e (FrFam.Hom.eq_inl_of_index r
        ((congrFun hr j').trans (if_neg fun h => hj (congrArg some h))))
  have hc : f ≫ r = f' ≫ r := Subtype.ext (funext fun i => by
    change FrFam.Slot.comp r.1 (f.1 i) = FrFam.Slot.comp r.1 (f'.1 i)
    rcases h i with h | ⟨h, h'⟩
    · rw [h]
    · rw [hs i _ h, hs i _ h'])
  have key := (T.act_comp_apply f r z (0 : Fin 1)).symm.trans ((congrArg
    (fun g : X ⟶ FrFam.of fun j => Sum.inr (U j) =>
      T.act (pieceEdge g) (0 : Fin 1) fun i _ => z i) hc).trans
        (T.act_comp_apply f' r z (0 : Fin 1)))
  have hj : idx (FrOp.proj n) (pieceEdge r) j = some (0 : Fin 1) := by
    rw [idx_pieceEdge, hr]
    exact if_pos rfl
  exact congrFun₂ ((hT (pieceEdge r) (FrOp.isCoCartesianEdge_of_isExact hex)
    (0 : Fin 1)).1 key) j hj

end FurtherTheory.SetHomology
