/-
Every edge acts on the chains that end in a tower of connected ends by an isomorphism in rational
homology.
-/
import Canon.Lemmas.StableMappingClass.HomSpaces.LabelledParts
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.EulerComponents
import Canon.Lemmas.StableMappingClass.Trace.Proofs.Straight

/-!
# Edges act by isomorphisms in rational homology

Let a tower of vertices with connected slices have times that diverge and edges with surfaces of
positive genus, and let every vertex have members of all large genera to the later vertices of the
tower.  Over a vertex the stages of the tower are the parts of one Euler characteristic, each a
component of connected surfaces, and along the tower the genus tends to infinity.  So
precomposition by an edge is eventually an isomorphism in rational homology, as the hypothesis of
group completion asks.

## Main definitions

* `StableMappingClass.HomSpaces.stagePart`: a part, in a stage of the tower.
* `StableMappingClass.HomSpaces.edgeStart`, `StableMappingClass.HomSpaces.edgeEnd`: the vertices of
  an edge.

## Main results

* `StableMappingClass.HomSpaces.isPartition_stagePart`
* `StableMappingClass.HomSpaces.exists_linkPart`
* `StableMappingClass.HomSpaces.isHomologyIso_atSource`
-/

open Bundle Set HigherBord CobordismProgram CategoryTheory Limits Opposite
open CobordismProgram.Bisimplicial CobordismProgram.LongManifold
open StableMappingClass.TimeBounded StableMappingClass.GroupCompletion StableMappingClass.Trace
open StableMappingClass.PositiveBoundary (slice IsPositiveBordism)
open StableMappingClass.Classifying (Marking homSSet exists_bordism_graph_eq)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.HomSpaces

/-- A cocone of a sequence stays exhausting from a stage on. -/
theorem IsExhausting.whisker {Y : ℕ ⥤ SSet.{0}} {c : Cocone Y} (hc : IsExhausting c) (N : ℕ) :
    IsExhausting (c.whisker (monotone_id.const_add N).functor) := by
  refine ⟨fun l x => ?_, fun l i y y' h => ?_⟩
  · obtain ⟨i, y, rfl⟩ := hc.1 l x
    exact ⟨i, (Y.map (homOfLE (Nat.le_add_left i N))).app l y,
      ConcreteCategory.congr_hom (NatTrans.congr_app (c.w (homOfLE (Nat.le_add_left i N))) l) y⟩
  · obtain ⟨j, hj, e⟩ := hc.2 l (N + i) y y' h
    refine ⟨j, by omega, ?_⟩
    show (Y.map (homOfLE (show N + i ≤ N + j by omega))).app l y =
      (Y.map (homOfLE (show N + i ≤ N + j by omega))).app l y'
    rw [← homOfLE_comp hj (Nat.le_add_left j N), Functor.map_comp]
    exact congrArg ((Y.map (homOfLE (Nat.le_add_left j N))).app l) e

/-- **Ladders made of parts from a stage on.**  It is enough that the sequences be made of parts
from a stage `N` on and that the maps be eventually isomorphisms there. -/
theorem isHomologyIso_of_parts_from {k : Type} [CommRing k] {P₀ P₁ : ℕ ⥤ SSet.{0}}
    {c : Cocone P₀} {d : Cocone P₁} (hc : IsExhausting c) (hd : IsExhausting d) (τ : P₀ ⟶ P₁)
    (g : c.pt ⟶ d.pt) (hg : ∀ i, c.ι.app i ≫ g = τ.app i ≫ d.ι.app i) (N : ℕ) {α : Type}
    {Q R : ℕ → α → SSet.{0}} (ι : ∀ i a, Q i a ⟶ P₀.obj (N + i))
    (ι' : ∀ i a, R i a ⟶ P₁.obj (N + i)) (hQ : ∀ i, IsPartition (ι i))
    (hR : ∀ i, IsPartition (ι' i)) (σ : α → α) (hσ : Function.Injective σ)
    (τp : ∀ i a, Q i a ⟶ R i (σ a)) (hτp : ∀ i a, ι i a ≫ τ.app (N + i) = τp i a ≫ ι' i (σ a))
    (hsurj : ∀ n i b (z : Chains k (R i b) n), IsCycle z → ∃ (j : ℕ) (h : i ≤ j),
      ∃ w, IsCycle w ∧ ∃ e,
        chainMap (P₁.map (homOfLE (Nat.add_le_add_left h N))) n (chainMap (ι' i b) n z) -
            chainMap (τ.app (N + j)) n w = chainBoundary n e)
    (hinj : ∀ n i a (w : Chains k (Q i a) n), IsCycle w → ∀ e,
      chainMap (τp i a) n w = chainBoundary n e →
        ∃ (j : ℕ) (h : i ≤ j) (e' : Chains k _ (n + 1)),
          chainMap (P₀.map (homOfLE (Nat.add_le_add_left h N))) n (chainMap (ι i a) n w) =
            chainBoundary n e') :
    IsHomologyIso k g :=
  isHomologyIso_of_parts (hc.whisker N) (hd.whisker N) (Functor.whiskerLeft _ τ) g
    (fun i => hg (N + i)) hQ hR (fun _ => σ) (fun _ => hσ) τp hτp hsurj hinj

/-- A morphism of the cobordism category with no graph is an identity. -/
theorem eq_of_graph?_eq_none {A B : CobObj ComplexModel ComplexFibre 2 0} (g : CobHom A B)
    (h : CobHom.graph? g = none) : A = B := by
  cases g with
  | id => rfl
  | bordism W => exact absurd h (by simp [CobHom.graph?])

variable {T : Tower (boundedNerve ComplexModel ComplexFibre 2)}
  (hZ : HasExtensions (boundedNerve ComplexModel ComplexFibre 2))

/-- The vertices of a tower with increasing times come in increasing order. -/
theorem time_le_time_of_le (hinc : IsIncreasing T) {i j : ℕ} (hij : i ≤ j) :
    (pointObj (T.vertex i)).time (ExtSimplex.vertex 0) ≤
      (pointObj (T.vertex j)).time (ExtSimplex.vertex 0) :=
  monotone_nat_of_le_succ
    (f := fun k => (pointObj (T.vertex k)).time (ExtSimplex.vertex 0))
    (fun k => (hinc k (op ⦋0⦌) (ExtSimplex.vertex 0)).le) hij

/-- An edge of a tower with increasing times is a bordism. -/
theorem exists_edgeBordism (hinc : IsIncreasing T) (i : ℕ) :
    ∃ W : Bordism (pointObj (T.vertex i)) (pointObj (T.vertex (i + 1))),
      chainGraph ((T.edge i).app _ (point (op ⦋0⦌)) :
        BoundedChain ComplexModel ComplexFibre 2 1 0) = some W.graph := by
  let x : BoundedChain ComplexModel ComplexFibre 2 1 0 := (T.edge i).app _ (point (op ⦋0⦌))
  have e₀ : chainObj x 0 = pointObj (T.vertex i) := congrArg pointObj (T.edge_src i)
  have e₁ : chainObj x 1 = pointObj (T.vertex (i + 1)) := congrArg pointObj (T.edge_tgt i)
  obtain ⟨W, hW, -⟩ := Trace.exists_bordism (x := x) fun s => by
    rw [e₀, e₁]
    exact hinc i (op ⦋0⦌) s
  obtain ⟨W', hW'⟩ := exists_bordism_graph_eq e₀ e₁ W
  exact ⟨W', (congrArg CobHom.graph? hW).trans (congrArg some hW'.symm)⟩

section Parts

variable (a : Δ[0] ⟶ (boundedNerve ComplexModel ComplexFibre 2).obj (op ⦋0⦌)) {i : ℕ}
  (h : (pointObj a).time (ExtSimplex.vertex 0) <
    (pointObj (T.vertex i)).time (ExtSimplex.vertex 0))

/-- A part, in the stage of the tower. -/
def stagePart (x : ℤ) : (eulerPart (pointObj a) (pointObj (T.vertex i)) x : SSet.{0}) ⟶
    (T.fibreSequence hZ (op ⦋0⦌) a).obj i where
  app D := ↾fun G => (inverseMap _ (bijective_stageToHom hZ a h)).app D ⟨G.1, G.2.1⟩
  naturality D _ θ := ConcreteCategory.hom_ext _ _ fun G =>
    NatTrans.naturality_apply (inverseMap _ (bijective_stageToHom hZ a h)) θ
      (⟨G.1, G.2.1⟩ : (positiveHom (pointObj a) (pointObj (T.vertex i)) : SSet.{0}).obj D)

/-- A part is in the stage by its members. -/
theorem stageToHom_stagePart (x : ℤ) {D : SimplexCategoryᵒᵖ}
    (G : (eulerPart (pointObj a) (pointObj (T.vertex i)) x : SSet.{0}).obj D) :
    (stageToHom hZ a h).app D ((stagePart hZ a h x).app D G) = ⟨G.1, G.2.1⟩ :=
  Equiv.ofBijective_apply_symm_apply _ (bijective_stageToHom hZ a h D) _

/-- A map into a stage with members of one Euler characteristic factors through the part. -/
theorem exists_stagePart_factor {y : ℤ} {P : SSet.{0}}
    (φ : P ⟶ (T.fibreSequence hZ (op ⦋0⦌) a).obj i)
    (hφ : ∀ (D : SimplexCategoryᵒᵖ) (p : P.obj D), ((stageToHom hZ a h).app D (φ.app D p)).1 ∈
      (eulerPart (pointObj a) (pointObj (T.vertex i)) y).obj D) :
    ∃ l : P ⟶ eulerPart (pointObj a) (pointObj (T.vertex i)) y,
      l ≫ stagePart hZ a h y = φ := by
  refine ⟨{ app := fun D => ↾fun p => ⟨((stageToHom hZ a h).app D (φ.app D p)).1, hφ D p⟩
            naturality := fun D D' θ => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext ?_ }, ?_⟩
  · exact (congrArg Subtype.val (NatTrans.naturality_apply (φ ≫ stageToHom hZ a h) θ p) :)
  · refine NatTrans.ext (funext fun D => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact (bijective_stageToHom hZ a h D).1 (stageToHom_stagePart hZ a h y _)

/-- **A late stage is made of the parts.** -/
theorem isPartition_stagePart (hconn : ∀ s, IsConnected (slice (pointObj (T.vertex i)).cylinder s ∩
    {p | p.2 = (pointObj (T.vertex i)).time s})) :
    IsPartition (stagePart hZ a h) := by
  intro D
  constructor
  · rintro ⟨x, G⟩ ⟨x', G'⟩ e
    have hG : G.1 = G'.1 := congrArg Subtype.val
      ((stageToHom_stagePart hZ a h x G).symm.trans ((congrArg ((stageToHom hZ a h).app D) e).trans
        (stageToHom_stagePart hZ a h x' G')))
    obtain rfl : x = x' := (G.2.2 (ExtSimplex.vertex 0)).symm.trans
      ((congrArg (fun H : (homSSet _ _).obj D => AlgebraicTopology.eulerCharacteristic
        ↥(slice H.1 (ExtSimplex.vertex 0))) hG).trans (G'.2.2 (ExtSimplex.vertex 0)))
    exact congrArg (Sigma.mk x) (Subtype.ext hG)
  · intro z
    obtain ⟨x, hx⟩ := exists_mem_eulerPart hconn ((stageToHom hZ a h).app D z).2
    exact ⟨⟨x, _, hx⟩, (bijective_stageToHom hZ a h D).1 (stageToHom_stagePart hZ a h x _)⟩

/-- **Prolonging along the tower lowers the Euler characteristic of a part.** -/
theorem exists_linkPart (hinc : IsIncreasing T)
    (hconn : ∀ k s, IsConnected (slice (pointObj (T.vertex k)).cylinder s ∩
      {p | p.2 = (pointObj (T.vertex k)).time s}))
    (hgenus : ∀ (k : ℕ) (W : Bordism (pointObj (T.vertex k)) (pointObj (T.vertex (k + 1)))),
      chainGraph ((T.edge k).app _ (point (op ⦋0⦌)) :
          BoundedChain ComplexModel ComplexFibre 2 1 0) = some W.graph →
        IsPositiveBordism W ∧
          ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
            (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S)
            (K : Marking (pointObj (T.vertex k)) (pointObj (T.vertex (k + 1))) S) (g : ℕ),
            K.base = W ∧ 1 ≤ g ∧ Surface.IsOfType S g 2 0)
    (x : ℤ) (j : ℕ) (hij : i ≤ j) :
    ∃ y : ℤ, y + 2 * (j : ℤ) ≤ x + 2 * i ∧
      ∃ l : (eulerPart (pointObj a) (pointObj (T.vertex i)) x : SSet.{0}) ⟶
          eulerPart (pointObj a) (pointObj (T.vertex j)) y,
        l ≫ stagePart hZ a (h.trans_le (time_le_time_of_le hinc hij)) y =
          stagePart hZ a h x ≫ (T.fibreSequence hZ (op ⦋0⦌) a).map (homOfLE hij) := by
  induction j, hij using Nat.le_induction with
  | base =>
    refine ⟨x, le_rfl, 𝟙 _, ?_⟩
    rw [Subsingleton.elim (homOfLE _) (𝟙 i), CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp]
  | succ j hij ih =>
    obtain ⟨y, hy, l, hl⟩ := ih
    have hj := h.trans_le (time_le_time_of_le hinc hij)
    have hj' := h.trans_le (time_le_time_of_le hinc (hij.trans j.le_succ))
    obtain ⟨W, hW⟩ := exists_edgeBordism hinc j
    obtain ⟨hWp, S, _, _, _, _, _, K, g, hK, hg, hS⟩ := hgenus j W hW
    have hχ : bordismEuler W ≤ -2 := by
      rw [← hK, ← eulerCharacteristic_eq_bordismEuler, eulerCharacteristic_eq_of_isOfType hS]
      omega
    obtain ⟨l₁, hl₁⟩ := exists_stagePart_factor hZ a hj' (y := y + bordismEuler W)
      (stagePart hZ a hj y ≫ (T.fibreSequence hZ (op ⦋0⦌) a).map (homOfLE (Nat.le_add_right j 1)))
      fun D G => by
        have e := ConcreteCategory.congr_hom (NatTrans.congr_app
          (stageToHom_link hZ a hj hj' hW) D) ((stagePart hZ a hj y).app D G)
        refine (show ((stageToHom hZ a hj').app D _).1 = (unionRight (pointObj a) W).app D G.1 from
          e.trans (congrArg (fun H => (unionRight (pointObj a) W).app D H.1)
            (stageToHom_stagePart hZ a hj y G))) ▸ ?_
        exact unionRight_mem_eulerPart hWp (hconn j) (hconn (j + 1)) G.2
    refine ⟨y + bordismEuler W, by push_cast; linarith, l ≫ l₁, ?_⟩
    rw [Category.assoc, hl₁, ← Category.assoc, hl, Category.assoc, ← Functor.map_comp,
      homOfLE_comp]

end Parts

variable (f : Δ[0] ⟶ (boundedNerve ComplexModel ComplexFibre 2).obj (op ⦋1⦌))

/-- The vertex at the end of an edge of the nerve. -/
abbrev edgeEnd : Δ[0] ⟶ (boundedNerve ComplexModel ComplexFibre 2).obj (op ⦋0⦌) :=
  f ≫ (boundedNerve ComplexModel ComplexFibre 2).map (SimplexCategory.δ 0).op

/-- The vertex at the start of an edge of the nerve. -/
abbrev edgeStart : Δ[0] ⟶ (boundedNerve ComplexModel ComplexFibre 2).obj (op ⦋0⦌) :=
  f ≫ (boundedNerve ComplexModel ComplexFibre 2).map (SimplexCategory.δ 1).op

/-- **Precomposition by a bordism sends parts to parts.** -/
theorem stagePart_precomp {i : ℕ}
    (h₀ : (pointObj (edgeEnd f)).time (ExtSimplex.vertex 0) <
      (pointObj (T.vertex i)).time (ExtSimplex.vertex 0))
    (h₁ : (pointObj (edgeStart f)).time (ExtSimplex.vertex 0) <
      (pointObj (T.vertex i)).time (ExtSimplex.vertex 0))
    {W : Bordism (pointObj (edgeStart f))
      (pointObj (edgeEnd f))}
    (hW : IsPositiveBordism W)
    (hgr : chainGraph (f.app _ (point (op ⦋0⦌)) : BoundedChain ComplexModel ComplexFibre 2 1 0) =
      some W.graph)
    (hconn : ∀ s, IsConnected (slice (pointObj (T.vertex i)).cylinder s ∩
      {p | p.2 = (pointObj (T.vertex i)).time s})) (x : ℤ) :
    stagePart hZ _ h₀ x ≫ (T.precompSequence hZ f).app i =
      leftPart hW hconn x ≫ stagePart hZ _ h₁ (bordismEuler W + x) := by
  refine NatTrans.ext (funext fun D => ConcreteCategory.hom_ext _ _ fun G => ?_)
  refine (bijective_stageToHom hZ _ h₁ D).1 (Subtype.ext ?_)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [stageToHom_stagePart]
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (stageToHom_precomp hZ f h₀ h₁ hgr) D)
    ((stagePart hZ _ h₀ x).app D G)) :).trans ?_
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [stageToHom_stagePart]
  rfl

/-- **Precomposition by an identity is bijective on the late stages.** -/
theorem bijective_precomp_of_none {i : ℕ}
    (h₀ : (pointObj (edgeEnd f)).time (ExtSimplex.vertex 0) <
      (pointObj (T.vertex i)).time (ExtSimplex.vertex 0))
    (h₁ : (pointObj (edgeStart f)).time (ExtSimplex.vertex 0) <
      (pointObj (T.vertex i)).time (ExtSimplex.vertex 0))
    (hnone : chainGraph (f.app _ (point (op ⦋0⦌)) : BoundedChain ComplexModel ComplexFibre 2 1 0) =
      none) (D : SimplexCategoryᵒᵖ) :
    Function.Bijective (((T.precompSequence hZ f).app i).app D) := by
  have hA : pointObj (edgeStart f) =
      pointObj (edgeEnd f) :=
    eq_of_graph?_eq_none _ hnone
  have hpt : ∀ κ : (Δ[0] : SSet.{0}).obj D,
      chainGraph (f.app D κ : BoundedChain ComplexModel ComplexFibre 2 1 D.unop.len) = none :=
    fun κ => (congrArg (chainGraph (F := ComplexModel) (E := ComplexFibre) (d := 2)
      (l := D.unop.len)) (app_point_eq f D κ)).trans
        ((chainGraph_map (F := ComplexModel) (E := ComplexFibre) (d := 2) _ _).trans
          (congrArg (Option.map _) hnone))
  have key : ∀ z, ((stageToHom hZ _ h₁).app D (((T.precompSequence hZ f).app i).app D z)).1.1 =
      ((stageToHom hZ _ h₀).app D z).1.1 := by
    intro z
    obtain ⟨y, rfl⟩ := ((T.liftsUniquely_stageForget hZ i).bijective_atTarget f D).2 z
    have hg : chainGraph (((atSource (T.stageForget i) f).app D y).1.1.1 :
        BoundedChain ComplexModel ComplexFibre 2 1 D.unop.len) =
        some ((stageToHom hZ _ h₀).app D ((atTarget (T.stageForget i) f).app D y)).1.1 := by
      refine (chainGraph_long (y.1.1.1 : BoundedChain ComplexModel ComplexFibre 2 2 D.unop.len)
        front_one rfl extendLast_δ_one).trans ?_
      refine congrArg₂ (Option.merge (· ∪ ·))
        ((congrArg (chainGraph (F := ComplexModel) (E := ComplexFibre) (d := 2)) y.2).trans
          (hpt y.1.2))
        ((congrArg (chainGraph (F := ComplexModel) (E := ComplexFibre) (d := 2)) ?_).trans
          (chainGraph_eq_stageToHom hZ _ h₀ _))
      change act (boundedNerve ComplexModel ComplexFibre 2) _ y.1.1.1 =
        act (boundedNerve ComplexModel ComplexFibre 2) _ y.1.1.1
      congr 1
      ext k
      fin_cases k <;> rfl
    exact ((congrArg (fun w => (chainGraph (w.1.1.1 :
      BoundedChain ComplexModel ComplexFibre 2 1 D.unop.len)).getD ∅)
      (precompEdge_app (T.liftsUniquely_stageForget hZ i) f y)).trans
        (congrArg (fun o : Option _ => o.getD ∅) hg) :)
  constructor
  · intro z z' e
    exact (bijective_stageToHom hZ _ h₀ D).1 (Subtype.ext (Subtype.ext
      ((key z).symm.trans ((congrArg (fun w => ((stageToHom hZ _ h₁).app D w).1.1) e).trans
        (key z')))))
  · intro y
    have transport : ∀ {A A' : CobObj ComplexModel ComplexFibre 2 0}, A = A' →
        ∀ G : (positiveHom A (pointObj (T.vertex i)) : SSet.{0}).obj D,
          ∃ G' : (positiveHom A' (pointObj (T.vertex i)) : SSet.{0}).obj D, G'.1.1 = G.1.1 := by
      rintro A A' rfl G
      exact ⟨G, rfl⟩
    obtain ⟨G, hG⟩ := transport hA ((stageToHom hZ _ h₁).app D y)
    obtain ⟨z, hz⟩ := (bijective_stageToHom hZ _ h₀ D).2 G
    exact ⟨z, (bijective_stageToHom hZ _ h₁ D).1 (Subtype.ext (Subtype.ext
      ((key z).trans ((congrArg (fun H => H.1.1) hz).trans hG))))⟩

section Late

/-- **An identity acts by an isomorphism in rational homology.** -/
theorem isHomologyIso_atSource_of_none {N : ℕ}
    (hlate : ∀ i, N ≤ i →
      (pointObj (edgeEnd f)).time (ExtSimplex.vertex 0) <
          (pointObj (T.vertex i)).time (ExtSimplex.vertex 0) ∧
        (pointObj (edgeStart f)).time (ExtSimplex.vertex 0) <
          (pointObj (T.vertex i)).time (ExtSimplex.vertex 0))
    (hnone : chainGraph (f.app _ (point (op ⦋0⦌)) : BoundedChain ComplexModel ComplexFibre 2 1 0) =
      none) :
    IsHomologyIso ℚ (atSource (T.forget hZ) f) := by
  have hiso : ∀ j, N ≤ j → IsHomologyIso ℚ ((T.precompSequence hZ f).app j) := fun j hj =>
    IsHomologyIso.of_bijective
      (bijective_precomp_of_none hZ f (hlate j hj).1 (hlate j hj).2 hnone)
  refine T.isHomologyIso_atSource_of_eventually hZ f
    (fun n i z hz => ⟨max i N, le_max_left i N, ?_⟩) fun n i w hw e he => ?_
  · exact (hiso _ (le_max_right i N)).1 n _ (isCycle_chainMap _ hz)
  · refine ⟨max i N, le_max_left i N, ?_⟩
    refine (hiso _ (le_max_right i N)).2 n _ (isCycle_chainMap _ hw)
      (chainMap ((T.fibreSequence hZ _ _).map (homOfLE (le_max_left i N))) _ e) ?_
    rw [← chainMap_comp, (T.precompSequence hZ f).naturality, chainMap_comp, he,
      chainMap_chainBoundary]

variable (hinc : IsIncreasing T)
  (hconn : ∀ i s, IsConnected (slice (pointObj (T.vertex i)).cylinder s ∩
    {p | p.2 = (pointObj (T.vertex i)).time s}))
  (hgenus : ∀ (i : ℕ) (W : Bordism (pointObj (T.vertex i)) (pointObj (T.vertex (i + 1)))),
    chainGraph ((T.edge i).app _ (point (op ⦋0⦌)) :
        BoundedChain ComplexModel ComplexFibre 2 1 0) = some W.graph →
      IsPositiveBordism W ∧
        ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
          (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S)
          (K : Marking (pointObj (T.vertex i)) (pointObj (T.vertex (i + 1))) S) (g : ℕ),
          K.base = W ∧ 1 ≤ g ∧ Surface.IsOfType S g 2 0)
  {N : ℕ}
  (hlate : ∀ i,
    (pointObj (edgeEnd f)).time (ExtSimplex.vertex 0) <
        (pointObj (T.vertex (N + i))).time (ExtSimplex.vertex 0) ∧
      (pointObj (edgeStart f)).time (ExtSimplex.vertex 0) <
        (pointObj (T.vertex (N + i))).time (ExtSimplex.vertex 0))
  {W : Bordism (pointObj (edgeStart f)) (pointObj (edgeEnd f))}
  (hW : IsPositiveBordism W)
  (hgrW : chainGraph (f.app _ (point (op ⦋0⦌)) : BoundedChain ComplexModel ComplexFibre 2 1 0) =
    some W.graph)

include hinc hconn hgenus hlate hW hgrW

/-- **Far along the tower a cycle of a part comes from the source of a positive bordism.** -/
theorem exists_cycle_precomp_eq
    (hex : ∀ A : CobObj ComplexModel ComplexFibre 2 0, ∃ g₀ : ℕ, ∀ i,
      A.time (ExtSimplex.vertex 0) < (pointObj (T.vertex i)).time (ExtSimplex.vertex 0) →
      ∀ g, g₀ ≤ g → ∃ W : Bordism A (pointObj (T.vertex i)), IsPositiveBordism W ∧
        ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
          (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S)
          (K : Marking A (pointObj (T.vertex i)) S) (n : ℕ),
          K.base = W ∧ Surface.IsOfType S g n 0)
    (n i : ℕ) (x : ℤ)
    (z : Chains ℚ (eulerPart (pointObj (edgeStart f))
      (pointObj (T.vertex (N + i))) x : SSet.{0}) n) (hz : IsCycle z) :
    ∃ (j : ℕ) (h : i ≤ j), ∃ w, IsCycle w ∧ ∃ e,
      chainMap ((T.fibreSequence hZ (op ⦋0⦌) (edgeStart f)).map
          (homOfLE (Nat.add_le_add_left h N))) n
          (chainMap (stagePart hZ _ (hlate i).2 x) n z) -
        chainMap ((T.precompSequence hZ f).app (N + j)) n w = chainBoundary n e := by
  by_cases hz0 : z = 0
  · refine ⟨i, le_rfl, 0, isRelCycle_of_mem (Submodule.zero_mem _), 0, ?_⟩
    simp [hz0]
  obtain ⟨G, -⟩ := Finsupp.support_nonempty_iff.2 hz0
  obtain ⟨g₀, hg₀⟩ := hex (pointObj (edgeEnd f))
  obtain ⟨V, hV, -⟩ := hg₀ (N + i) (hlate i).1 g₀ le_rfl
  set r₀ := Nat.card
    (_root_.ConnectedComponents ↥(endSet (pointObj (edgeEnd f)) (pointObj (T.vertex (N + i)))))
  set m := (x - bordismEuler W).natAbs + 2 * g₀ + 6 * n + 6 + r₀ + 2 with hm
  obtain ⟨y, hy, l, hl⟩ := exists_linkPart hZ _ (hlate i).2 hinc hconn hgenus x
    (N + (i + m)) (by omega)
  obtain ⟨x', rfl⟩ : ∃ x', y = bordismEuler W + x' := ⟨y - bordismEuler W, by ring⟩
  have hr := card_endSet_le V hV (hconn _) (hconn (N + (i + m)))
  obtain ⟨G', hG'⟩ := nonempty_eulerPart_source hW (hconn (N + (i + m)))
    (fun g hg => hg₀ (N + (i + m)) (hlate _).1 g hg) (l.app _ G).2
    (by push_cast at hy; omega)
  rw [add_sub_cancel_left] at hG'
  have hiso := isHomologyIsoIn_leftPart hW (hconn _) hG' (n := n)
    (by push_cast at hy; omega)
  obtain ⟨w, hw, e, he⟩ := hiso.1 _ (isCycle_chainMap l hz)
  refine ⟨i + m, Nat.le_add_right i m,
    chainMap (stagePart hZ _ (hlate _).1 x') n w, isCycle_chainMap _ hw,
    chainMap (stagePart hZ _ (hlate _).2 _) _ e, ?_⟩
  rw [← chainMap_chainBoundary, ← he, map_sub, ← chainMap_comp, ← chainMap_comp,
    ← chainMap_comp, ← chainMap_comp]
  congr 1
  · exact congrArg (fun φ => chainMap φ n z) hl.symm
  · exact congrArg (fun φ => chainMap φ n w) (stagePart_precomp hZ f _ _ hW hgrW (hconn _) x')

/-- **Far along the tower a cycle of a part is a boundary once a positive bordism makes it one.** -/
theorem exists_boundary_precomp (n i : ℕ) (x : ℤ)
    (w : Chains ℚ (eulerPart (pointObj (edgeEnd f))
      (pointObj (T.vertex (N + i))) x : SSet.{0}) n) (hw : IsCycle w) (e)
    (he : chainMap (leftPart hW (hconn (N + i)) x) n w = chainBoundary n e) :
    ∃ (j : ℕ) (h : i ≤ j) (e' : Chains ℚ _ (n + 1)),
      chainMap ((T.fibreSequence hZ (op ⦋0⦌) (edgeEnd f)).map
          (homOfLE (Nat.add_le_add_left h N))) n
          (chainMap (stagePart hZ _ (hlate i).1 x) n w) = chainBoundary n e' := by
  by_cases hw0 : w = 0
  · exact ⟨i, le_rfl, 0, by simp [hw0]⟩
  obtain ⟨G, -⟩ := Finsupp.support_nonempty_iff.2 hw0
  obtain ⟨_, _, _, _, _, _, K, -, -, -, hK, -⟩ :=
    exists_component_eq_eulerPart (hconn _) G.2
  set r₀ := Nat.card
    (_root_.ConnectedComponents ↥(endSet (pointObj (edgeEnd f)) (pointObj (T.vertex (N + i)))))
  set m := x.natAbs + 6 * n + 6 + r₀ + 2 with hm
  obtain ⟨y, hy, l, hl⟩ := exists_linkPart hZ _ (hlate i).1 hinc hconn hgenus x
    (N + (i + m)) (by omega)
  have hr := card_endSet_le K.base hK (hconn _) (hconn (N + (i + m)))
  have hiso := isHomologyIsoIn_leftPart hW (hconn _) (l.app _ G).2 (n := n)
    (by push_cast at hy; omega)
  set φ := (T.fibreSequence hZ (op ⦋0⦌) (edgeStart f)).map
    (homOfLE (show N + i ≤ N + (i + m) by omega))
  have himage : chainMap (stagePart hZ _ (hlate (i + m)).2 (bordismEuler W + y)) n
      (chainMap (leftPart hW (hconn _) y) n (chainMap l n w)) =
      chainBoundary n (chainMap φ _
        (chainMap (stagePart hZ _ (hlate i).2 (bordismEuler W + x)) _ e)) := by
    rw [← chainMap_chainBoundary, ← chainMap_chainBoundary, ← he]
    simp only [← chainMap_comp]
    congr 1
    rw [Category.assoc,
      ← stagePart_precomp hZ f (hlate (i + m)).1 _ hW hgrW (hconn _), ← Category.assoc,
      hl, Category.assoc, (T.precompSequence hZ f).naturality,
      ← Category.assoc, stagePart_precomp hZ f _ _ hW hgrW (hconn _)]
  have hpart := congrArg (partChains
    (isPartition_stagePart hZ _ (hlate (i + m)).2 (hconn _)) (bordismEuler W + y) n)
    himage
  rw [IsPartition.partChains_chainMap, IsPartition.partChains_chainBoundary] at hpart
  obtain ⟨e', he'⟩ := hiso.2 _ (isCycle_chainMap l hw) _ hpart
  refine ⟨i + m, Nat.le_add_right i m,
    chainMap (stagePart hZ _ (hlate _).1 y) _ e', ?_⟩
  rw [← chainMap_chainBoundary, ← he', ← chainMap_comp, ← chainMap_comp]
  exact congrArg (fun φ => chainMap φ n w) hl.symm

end Late

/-- **Every edge acts on the chains that end in the tower by an isomorphism in rational
homology.** -/
theorem isHomologyIso_atSource (hinc : IsIncreasing T) (hdiv : IsDiverging T)
    (hconn : ∀ i s, IsConnected (slice (pointObj (T.vertex i)).cylinder s ∩
      {p | p.2 = (pointObj (T.vertex i)).time s}))
    (hgenus : ∀ (i : ℕ) (W : Bordism (pointObj (T.vertex i)) (pointObj (T.vertex (i + 1)))),
      chainGraph ((T.edge i).app _ (point (op ⦋0⦌)) :
          BoundedChain ComplexModel ComplexFibre 2 1 0) = some W.graph →
        IsPositiveBordism W ∧
          ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
            (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S)
            (K : Marking (pointObj (T.vertex i)) (pointObj (T.vertex (i + 1))) S) (g : ℕ),
            K.base = W ∧ 1 ≤ g ∧ Surface.IsOfType S g 2 0)
    (hex : ∀ A : CobObj ComplexModel ComplexFibre 2 0, ∃ g₀ : ℕ, ∀ i,
      A.time (ExtSimplex.vertex 0) < (pointObj (T.vertex i)).time (ExtSimplex.vertex 0) →
      ∀ g, g₀ ≤ g → ∃ W : Bordism A (pointObj (T.vertex i)), IsPositiveBordism W ∧
        ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
          (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S)
          (K : Marking A (pointObj (T.vertex i)) S) (n : ℕ),
          K.base = W ∧ Surface.IsOfType S g n 0) :
    IsHomologyIso ℚ (atSource (T.forget hZ) f) := by
  classical
  let a₀ := edgeEnd f
  let a₁ := edgeStart f
  obtain ⟨N, hN⟩ := hdiv (max ((pointObj a₀).time (ExtSimplex.vertex 0))
    ((pointObj a₁).time (ExtSimplex.vertex 0)) + 1)
  have hlate : ∀ i, N ≤ i →
      (pointObj a₀).time (ExtSimplex.vertex 0) <
          (pointObj (T.vertex i)).time (ExtSimplex.vertex 0) ∧
        (pointObj a₁).time (ExtSimplex.vertex 0) <
          (pointObj (T.vertex i)).time (ExtSimplex.vertex 0) := fun i hi => by
    have : max ((pointObj a₀).time (ExtSimplex.vertex 0))
        ((pointObj a₁).time (ExtSimplex.vertex 0)) + 1 ≤
        (pointObj (T.vertex N)).time (ExtSimplex.vertex 0) :=
      hN 0 (op ⦋0⦌) (ExtSimplex.vertex 0)
    have := time_le_time_of_le hinc hi
    constructor <;>
      linarith [le_max_left ((pointObj a₀).time (ExtSimplex.vertex 0))
          ((pointObj a₁).time (ExtSimplex.vertex 0)),
        le_max_right ((pointObj a₀).time (ExtSimplex.vertex 0))
          ((pointObj a₁).time (ExtSimplex.vertex 0))]
  let x : BoundedChain ComplexModel ComplexFibre 2 1 0 := f.app _ (point (op ⦋0⦌))
  cases hgr : chainGraph x with
  | none => exact isHomologyIso_atSource_of_none hZ f hlate hgr
  | some G₀ =>
    have hne : (chainObj x 0).time ≠ (chainObj x 1).time := fun e => by
      rw [show chainGraph x = none from CobHom.graph?_eq_none _ e] at hgr
      exact absurd hgr (by simp)
    obtain ⟨W₀, hW₀⟩ := CobHom.exists_bordism_of_time_ne x.hom.hom.hom hne
    have hW₀p : IsPositiveBordism W₀ := (hW₀ ▸ x.hom.hom.property :)
    obtain ⟨W, hWg⟩ := exists_bordism_graph_eq (A' := pointObj a₁) (B' := pointObj a₀) rfl rfl W₀
    have hW : IsPositiveBordism W := fun s => hWg ▸ hW₀p s
    have hgrW : chainGraph x = some W.graph :=
      (congrArg CobHom.graph? hW₀).trans (congrArg some hWg.symm)
    have e : atTarget (T.forget hZ) f ≫ precompEdge (T.liftsUniquely_forget hZ) f =
        atSource (T.forget hZ) f := by
      ext l y
      exact precompEdge_app (T.liftsUniquely_forget hZ) f y
    refine e ▸ (IsHomologyIso.of_bijective
      ((T.liftsUniquely_forget hZ).bijective_atTarget f)).comp ?_
    have hle : ∀ i, N ≤ N + i := fun i => Nat.le_add_right N i
    refine isHomologyIso_of_parts_from (T.isExhausting_fibreCocone hZ (op ⦋0⦌) a₀)
      (T.isExhausting_fibreCocone hZ (op ⦋0⦌) a₁) (T.precompSequence hZ f) _
      (T.fibreCocone_precompEdge hZ f) N
      (fun i => stagePart hZ a₀ (hlate (N + i) (hle i)).1)
      (fun i => stagePart hZ a₁ (hlate (N + i) (hle i)).2)
      (fun i => isPartition_stagePart hZ a₀ _ (hconn _))
      (fun i => isPartition_stagePart hZ a₁ _ (hconn _))
      (fun x => bordismEuler W + x) (add_right_injective _)
      (fun i x => leftPart hW (hconn _) x)
      (fun i x => stagePart_precomp hZ f _ _ hW hgrW (hconn _) x)
      (exists_cycle_precomp_eq hZ f hinc hconn hgenus (fun i => hlate _ (hle i)) hW hgrW hex)
      (exists_boundary_precomp hZ f hinc hconn hgenus (fun i => hlate _ (hle i)) hW hgrW)

end StableMappingClass.HomSpaces
