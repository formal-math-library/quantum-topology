/-
Lifts of relative horns with prescribed ends.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.CoreFibration
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ChainDiagrams
import Canon.Lemmas.InfinityCat.Boundary

/-!
# Lifts of relative horns with prescribed ends

Consider a family of maps out of a product `O ⊗ D`, indexed by a horn of any index, over a family
indexed by the simplex.  If the restrictions to the vertices of `D` are prescribed on the simplex,
by families with invertible edges, then the family extends to the simplex.  The extension is
constant wherever the given families are.

## Main results

* `Supplements.AlgFamilies.exists_hom_of_rel`: maps of simplicial sets from their graphs.
* `Supplements.AlgFamilies.exists_lift_of_ends`: the extension.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet ComparisonTheorems.TCPresentation
open InfinityCat (const_app_zero)

namespace Supplements.AlgFamilies

/-- A horn has a vertex. -/
theorem nonempty_horn {N : ℕ} (i : Fin (N + 2)) : Nonempty ((Λ[N + 1, i] : SSet.{u}) _⦋0⦌) := by
  obtain ⟨c, hc⟩ := exists_ne i
  exact ⟨⟨stdSimplex.obj₀Equiv.symm i, mem_horn_of_missing _ c hc fun _ => hc.symm⟩⟩

/-- A natural relation that is a function at every degree is the graph of a map. -/
theorem exists_hom_of_rel {U V : SSet.{u}} (P : ∀ d, U.obj d → V.obj d → Prop)
    (hP : ∀ {d d'} (θ : d ⟶ d') {x y}, P d x y → P d' (U.map θ x) (V.map θ y))
    (he : ∀ d x, ∃ y, P d x y) (hu : ∀ {d x y y'}, P d x y → P d x y' → y = y') :
    ∃ f : U ⟶ V, ∀ d x, P d x (f.app d x) := by
  choose f hf using he
  exact ⟨{
    app := fun d => ↾(f d)
    naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun x => hu (hf _ _) (hP θ (hf _ _)) },
      hf⟩

/-- Maps out of a product are natural in both components. -/
theorem app_map_pair {X Y Z : SSet.{u}} (f : X ⊗ Y ⟶ Z) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : X.obj d) (y : Y.obj d) : f.app d' (X.map θ x, Y.map θ y) = Z.map θ (f.app d (x, y)) :=
  let p : (X ⊗ Y).obj d := (x, y)
  NatTrans.naturality_apply f θ p

/-- The inclusions at different vertices have disjoint images. -/
theorem eq_of_inclAt_eq {O D : SSet.{u}} {j j' : D _⦋0⦌} {d : SimplexCategoryᵒᵖ} {x x' : O.obj d}
    (h : (inclAt O j).app d x = (inclAt O j').app d x') : j = j' ∧ x = x' := by
  refine ⟨?_, congrArg Prod.fst h⟩
  have e := congrArg (fun p => D.map (SimplexCategory.const ⦋0⦌ d.unop 0).op p.2) h
  rw [← const_app_zero j (O.map (SimplexCategory.const ⦋0⦌ d.unop 0).op x),
    ← const_app_zero j' (O.map (SimplexCategory.const ⦋0⦌ d.unop 0).op x'),
    NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact e

/-- The inclusion at a vertex commutes with degeneracies. -/
theorem inclAt_σ {O D : SSet.{u}} (j : D _⦋0⦌) (x : O _⦋0⦌) :
    (inclAt O j).app _ (O.σ 0 x) = (O ⊗ D).σ 0 ((inclAt O j).app _ x) :=
  NatTrans.naturality_apply (inclAt O j) _ x

section Extension

variable {O D S : SSet.{u}} {N : ℕ} {i : Fin (N + 2)}
  {g : (O ⊗ D) ⊗ (Λ[N + 1, i] : SSet.{u}) ⟶ S} {s : D _⦋0⦌ → (O ⊗ (Δ[N + 1] : SSet.{u}) ⟶ S)}
  {W : (O ⊗ D).Subcomplex} (hsg : ∀ j, inclAt O j ▷ _ ≫ g = _ ◁ Λ[N + 1, i].ι ≫ s j)
  (hgW : ∀ d, ∀ z ∈ W.obj d, ∀ l l', g.app d (z, l) = g.app d (z, l'))
  (hsW : ∀ j d x, (inclAt O j).app d x ∈ W.obj d →
    ∀ l l', (s j).app d (x, l) = (s j).app d (x, l'))

/-- The simplices over a vertex of the second factor, together with those of a part. -/
abbrev withEnds (W : (O ⊗ D).Subcomplex) : (O ⊗ D).Subcomplex :=
  W ⊔ ⨆ j, Subcomplex.range (inclAt O j)

/-- Every simplex of a part together with the vertices of the second factor is in one of them. -/
theorem mem_withEnds_iff {d : SimplexCategoryᵒᵖ} {z : (O ⊗ D).obj d} :
    z ∈ (withEnds W).obj d ↔ z ∈ W.obj d ∨ ∃ j x, (inclAt O j).app d x = z :=
  or_congr Iff.rfl ((Set.ext_iff.1 (Subfunctor.iSup_obj _ _) z).trans Set.mem_iUnion)

include hsg hgW hsW

/-- A family indexed by a horn, families with given ends indexed by the simplex and the constant
families on a part glue. -/
theorem exists_glue_ends : ∃ f : ((withEnds W).unionProd Λ[N + 1, i] : SSet.{u}) ⟶ S,
    (∀ d j x l h, f.app d ⟨((inclAt O j).app d x, l), h⟩ = (s j).app d (x, l)) ∧
      (∀ d, ∀ z ∈ W.obj d, ∀ l l' h, f.app d ⟨(z, l), h⟩ = g.app d (z, l')) ∧
        ∀ d z l h, f.app d ⟨(z, l.1), h⟩ = g.app d (z, l) := by
  have hsg' {d} (j x) (l : (Λ[N + 1, i] : SSet.{u}).obj d) :
      (s j).app d (x, l.1) = g.app d ((inclAt O j).app d x, l) :=
    (congrArg (fun φ => φ.app d (x, l)) (hsg j)).symm
  obtain ⟨l₀⟩ := nonempty_horn.{u} i
  let P (d) (p : ((withEnds W).unionProd Λ[N + 1, i] : SSet.{u}).obj d) (y : S.obj d) : Prop :=
    (∃ j x, (inclAt O j).app d x = p.1.1 ∧ (s j).app d (x, p.1.2) = y) ∨
      (p.1.1 ∈ W.obj d ∧ ∃ l, g.app d (p.1.1, l) = y) ∨
        ∃ h : p.1.2 ∈ Λ[N + 1, i].obj d, g.app d (p.1.1, ⟨p.1.2, h⟩) = y
  have hu {d p y y'} (h : P d p y) (h' : P d p y') : y = y' := by
    obtain ⟨⟨z, l⟩, hp⟩ := p
    rcases h with ⟨j, x, rfl, rfl⟩ | ⟨hz, t, rfl⟩ | ⟨hl, rfl⟩ <;>
      rcases h' with ⟨j', x', h, rfl⟩ | ⟨hz', t', rfl⟩ | ⟨hl', rfl⟩
    · obtain ⟨rfl, rfl⟩ := eq_of_inclAt_eq h
      rfl
    · exact (hsW j d _ hz' l t'.1).trans (hsg' j x t')
    · exact hsg' j x ⟨l, hl'⟩
    · subst h
      exact ((hsW j' d _ hz l t.1).trans (hsg' j' x' t)).symm
    · exact hgW d _ hz _ _
    · exact hgW d _ hz _ _
    · subst h
      exact (hsg' j' x' ⟨l, hl⟩).symm
    · exact hgW d _ hz' _ _
    · rfl
  obtain ⟨f, hf⟩ := exists_hom_of_rel P (by
    rintro d d' θ p _ (⟨j, x, hx, rfl⟩ | ⟨hz, t, rfl⟩ | ⟨hl, rfl⟩)
    · exact Or.inl ⟨j, O.map θ x, (NatTrans.naturality_apply (inclAt O j) θ x).trans
        (congrArg ((O ⊗ D).map θ) hx), app_map_pair (s j) θ x p.1.2⟩
    · exact Or.inr (Or.inl ⟨W.map θ hz, _, app_map_pair g θ p.1.1 t⟩)
    · exact Or.inr (Or.inr ⟨(Λ[N + 1, i]).map θ hl, app_map_pair g θ p.1.1 ⟨p.1.2, hl⟩⟩)) (by
    rintro d ⟨⟨z, l⟩, hp⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hp with hl | hz
    · exact ⟨_, Or.inr (Or.inr ⟨hl, rfl⟩)⟩
    · rcases mem_withEnds_iff.1 hz with hz | ⟨j, x, hx⟩
      · exact ⟨_, Or.inr (Or.inl ⟨hz, (SSet.const l₀ : Δ[N + 1] ⟶ _).app d l, rfl⟩)⟩
      · exact ⟨_, Or.inl ⟨j, x, hx, rfl⟩⟩) hu
  exact ⟨f, fun d j x l h => hu (hf _ _) (Or.inl ⟨j, x, rfl, rfl⟩),
    fun d z hz l l' h => hu (hf _ _) (Or.inr (Or.inl ⟨hz, l', rfl⟩)),
    fun d z l h => hu (hf _ _) (Or.inr (Or.inr ⟨l.2, rfl⟩))⟩

/-- **Extension of families with given ends.** A family of maps out of a product extends from a horn
to the simplex, over a given family, if its restrictions to the vertices of the second factor are
given there and have invertible edges.  The extension is constant wherever the given data are. -/
theorem exists_lift_of_ends {Q : SSet.{u}} [SSet.Quasicategory S] [SSet.Quasicategory Q] {r : S ⟶ Q}
    [InnerFibration r] {v : (O ⊗ D) ⊗ (Δ[N + 1] : SSet.{u}) ⟶ Q}
    (hg : g ≫ r = _ ◁ Λ[N + 1, i].ι ≫ v) (hsv : ∀ j, s j ≫ r = inclAt O j ▷ _ ≫ v)
    (hs : ∀ j x e, IsEquivalenceEdge_o (Edge.mk' ((s j).app _ (O.σ 0 x, e))))
    (hvW : ∀ d, ∀ z ∈ W.obj d, ∀ l l', v.app d (z, l) = v.app d (z, l')) :
    ∃ H : (O ⊗ D) ⊗ (Δ[N + 1] : SSet.{u}) ⟶ S, _ ◁ Λ[N + 1, i].ι ≫ H = g ∧ H ≫ r = v ∧
      (∀ j, inclAt O j ▷ _ ≫ H = s j) ∧
        ∀ d, ∀ z ∈ W.obj d, ∀ l l', H.app d (z, l) = H.app d (z, l') := by
  obtain ⟨f, hfs, hfW, hfg⟩ := exists_glue_ends hsg hgW hsW
  obtain ⟨l₀⟩ := nonempty_horn.{u} i
  let c : (Δ[N + 1] : SSet.{u}) ⟶ (Λ[N + 1, i] : SSet.{u}) := SSet.const l₀
  have hb (b : (O ⊗ D) _⦋0⦌) : (inclAt O b.2).app _ b.1 = b :=
    Prod.ext rfl (const_app_zero b.2 b.1)
  have hσ (b : (O ⊗ D) _⦋0⦌) : (inclAt O b.2).app _ (O.σ 0 b.1) = (O ⊗ D).σ 0 b :=
    (inclAt_σ b.2 b.1).trans (congrArg ((O ⊗ D).σ 0) (hb b))
  have hsv' {d} (j x) (l : (Δ[N + 1] : SSet.{u}).obj d) :
      r.app d ((s j).app d (x, l)) = v.app d ((inclAt O j).app d x, l) :=
    congrArg (fun φ => φ.app d (x, l)) (hsv j)
  have hg' {d z} (l : (Λ[N + 1, i] : SSet.{u}).obj d) :
      r.app d (g.app d (z, l)) = v.app d (z, l.1) :=
    congrArg (fun φ => φ.app d (z, l)) hg
  have hE {d z} (l) (hz : z ∈ (withEnds W).obj d) :
      (z, l) ∈ ((withEnds W).unionProd Λ[N + 1, i]).obj d :=
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hz)
  have hj {d} (j x) : (inclAt O j).app d x ∈ (withEnds W).obj d :=
    mem_withEnds_iff.2 (Or.inr ⟨j, x, rfl⟩)
  obtain ⟨H, hH, hHr, -⟩ := exists_lift_horn (F := r) hasEquivalenceHornLifts
    hasEquivalenceHornFillers (withEnds W) i
    (fun z hz => absurd (hE z.2 (mem_withEnds_iff.2 (Or.inr ⟨_, _, hb z.1⟩))) hz) f
    (fun b e h => isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
      ((hfs _ b.2 (O.σ 0 b.1) e (hE e (hj _ _))).symm.trans
        (congrArg (f.app _) (Subtype.ext (Prod.ext (hσ b) rfl)))) (hs b.2 b.1 e)) v
    (fun b e => isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
      ((hsv' b.2 (O.σ 0 b.1) e).trans (congrArg (fun z => v.app _ (z, e)) (hσ b)))
        (isEquivalenceEdge_mk'_app (hs b.2 b.1 e) r))
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨z, l⟩, hp⟩ => by
      change r.app d (f.app d ⟨(z, l), hp⟩) = v.app d (z, l)
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hp with hl | hz
      · exact (congrArg (r.app d) (hfg d z ⟨l, hl⟩ hp)).trans (hg' ⟨l, hl⟩)
      · rcases mem_withEnds_iff.1 hz with hz | ⟨j, x, rfl⟩
        · exact (congrArg (r.app d) (hfW d z hz l (c.app d l) hp)).trans
            ((hg' _).trans (hvW d z hz _ _))
        · exact (congrArg (r.app d) (hfs d j x l hp)).trans (hsv' j x l))
  have hHf {d z l} (h : (z, l) ∈ ((withEnds W).unionProd Λ[N + 1, i]).obj d) :
      H.app d (z, l) = f.app d ⟨(z, l), h⟩ :=
    congrArg (fun φ => φ.app d ⟨(z, l), h⟩) hH
  have hHW {d z} (hz : z ∈ W.obj d) (l l') : H.app d (z, l) = g.app d (z, l') :=
    (hHf (hE l (mem_withEnds_iff.2 (Or.inl hz)))).trans (hfW d z hz l l' _)
  exact ⟨H, SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p =>
    (hHf ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl p.2.2))).trans (hfg d p.1 p.2 _), hHr,
    fun j => SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p =>
      (hHf (hE _ (hj j p.1))).trans (hfs d j p.1 p.2 _),
    fun d z hz l l' => (hHW hz l (c.app d l)).trans (hHW hz l' (c.app d l)).symm⟩

end Extension

end Supplements.AlgFamilies
