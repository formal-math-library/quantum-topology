import Canon.Lemmas.RefinedNotions.OnceExtended.ClosedCells
import Canon.Lemmas.RefinedNotions.OnceExtended.Pull

/-!
# Products of states of theories with the same restriction to strict loops

A map `φ` between the strict loops of two targets that carries the restriction of a strict theory
`g` to that of `f` sends states of `g` to states of `f`, compatibly with surfaces. So products of
the states of `f` give products of the states of `g`.

## Main definitions

* `RefinedNotions.OnceExtended.pullProducts`: the products.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open AdditionalLemmas AdditionalLemmas.CircleCore AdditionalLemmas.Discs
open scoped Prod

noncomputable section

namespace RefinedNotions.OnceExtended

/-- The bounding circle is closed. -/
theorem isClosed_circle : IsClosed (n := 1) (R := PBordFrGamma 3 3) (m := (1 : ℕ)) (a := 0)
    (k := op (zeroIndex 1)) (l := op ⦋0⦌) circle :=
  closedCircle.2

/-- Planar surfaces are closed in the first direction. -/
theorem isClosed_bordism {d : ℕ} (Z : SurfaceFamily d) :
    IsClosed (n := 1) (R := PBordFrGamma 3 3) (m := (1 : ℕ)) (a := 1) (k := op (zeroIndex 1))
      (l := op ⦋d⦌) Z.bordism :=
  (closedSurface Z).2

variable {Q R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {g : PBordFrGamma 3 3 ⟶ Q}
  {f : PBordFrGamma 3 3 ⟶ R}

/-- Degenerate closed cells have degenerate values. -/
theorem push_mem_degenerate (φ : strictLoops Q ⟶ strictLoops R) {m : SegalGamma} {a d : ℕ}
    {k : (Fin 1 → SimplexCategory)ᵒᵖ} {T : Cell (n := 1) Q m a k (op ⦋d⦌)} (h : IsClosed T)
    (hT : T ∈ SSet.degenerate (((grids Q).obj (m, op ⦋1⦌, op ⦋a⦌)).obj k) d) :
    push φ h ∈ SSet.degenerate (((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).obj k) d := by
  obtain ⟨b, hb, θ, _, y, rfl⟩ := (SSet.mem_degenerate_iff _ _).1 hT
  have := isSplitEpi_of_epi θ
  have hy : (((grids Q).obj (m, op ⦋1⦌, op ⦋a⦌)).obj k).map (section_ θ).op
      ((((grids Q).obj (m, op ⦋1⦌, op ⦋a⦌)).obj k).map θ.op y) = y := by
    have e := congrArg (fun t => (((grids Q).obj (m, op ⦋1⦌, op ⦋a⦌)).obj k).map t.op y)
      (IsSplitEpi.id θ)
    rw [op_comp, Functor.map_comp, op_id, CategoryTheory.Functor.map_id] at e
    exact e
  have hc : IsClosed y := hy ▸ h.map (section_ θ).op
  exact ⟨b, hb, θ, push φ hc, (push_map φ hc θ.op).symm⟩

/-- The bordism of a state is closed. -/
theorem ReflectsClosed.filled (hg : ReflectsClosed g) {m a k : ℕ} (u : Filled g m a k) :
    IsClosed (n := 1) (k := op (zeroIndex 1)) (l := op ⦋0⦌) u.bordism :=
  hg _ (isClosed_of_mem_constCells u.cell.2.1
    ((isClosed_of_isFilling u.cell.2).gridsMap (𝟙 _) (SimplexCategory.δ 0)))

variable (φ : strictLoops Q ⟶ strictLoops R) (hφ : strictLoopsMap g ≫ φ = strictLoopsMap f)
  (hg : ReflectsClosed g)

/-- Bordisms with states, under a map of strict loops. -/
def pushFilled {m a k : ℕ} (u : Filled g m a k) : Filled f m a k :=
  ⟨u.bordism, u.cell.map (pushFill φ hφ (hg.filled u))⟩

theorem pushFilled_face {m a k : ℕ} (u : Filled g m (a + 1) k) (i : Fin (a + 2)) :
    pushFilled φ hφ hg (u.face i) = (pushFilled φ hφ hg u).face i :=
  congrArg (Sigma.mk _) (Subtype.ext (push_gridsMap φ (isClosed_of_isFilling u.cell.2) _ _))

theorem pushFilled_fold {m m' a k : ℕ} (u : Filled g m a k) (γ : Fin m → Fin (m' + 1)) :
    pushFilled φ hφ hg (u.fold γ) = (pushFilled φ hφ hg u).fold γ :=
  congrArg (Sigma.mk _) (Subtype.ext (push_gridsMap φ (isClosed_of_isFilling u.cell.2) _ _))

theorem pushFilled_vertex {m a k : ℕ} (u : Filled g m a k) (i : Fin (k + 1)) :
    (pushFilled φ hφ hg u).vertex i = pushFilled φ hφ hg (u.vertex i) :=
  congrArg (Sigma.mk _) (u.cell.vertex_map (pushFill φ hφ (hg.filled u)) i)

/-- A continuation of states, under a map of strict loops. -/
def pushContinuation {k : ℕ} {r : Chain (Fill g circle) k} (c : Continuation g r) :
    Continuation f (r.map (pushFill φ hφ isClosed_circle)) :=
  ⟨c.surface, c.cell.map (pushFill φ hφ (isClosed_bordism c.surface)),
    (push_gridsMap φ (isClosed_of_isFilling c.cell.2) _ _).symm.trans (push_congr φ c.2.2 _ _)⟩

theorem isPair_push {k : ℕ} {r₁ r₂ r : Chain (Fill g circle) k} {v : Filled g 2 0 k}
    {c₁ : Continuation g r₁} {c₂ : Continuation g r₂} {c : Continuation g r}
    (h : IsPair v c₁ c₂ c) : IsPair (pushFilled φ hφ hg v) (pushContinuation φ hφ c₁)
      (pushContinuation φ hφ c₂) (pushContinuation φ hφ c) := by
  have key {r : Chain (Fill g circle) k} {c : Continuation g r} {γ : Fin 2 → Fin 2}
      (h : c.chain.face 1 = v.fold γ) :
      (pushContinuation φ hφ c).chain.face 1 = (pushFilled φ hφ hg v).fold γ :=
    (pushFilled_face φ hφ hg c.chain 1).symm.trans
      ((congrArg _ h).trans (pushFilled_fold φ hφ hg v γ))
  exact ⟨key h.first, key h.second, key h.union, h.order⟩

theorem isRaised_push {U : Filled g 1 1 0} {r : Chain (Fill g circle) 0} {c c' : Continuation g r}
    (h : IsRaised U c c') : IsRaised (pushFilled φ hφ hg U) (pushContinuation φ hφ c)
      (pushContinuation φ hφ c') := by
  obtain ⟨K, hU, h₁, h₀⟩ := h
  exact ⟨pushFilled φ hφ hg K, (pushFilled_face φ hφ hg K 2).symm.trans (congrArg _ hU),
    (pushFilled_face φ hφ hg K 1).symm.trans (congrArg _ h₁),
    (pushFilled_face φ hφ hg K 0).symm.trans (congrArg _ h₀)⟩

theorem isIsotopic_push {r : Chain (Fill g circle) 0} {c c' : Continuation g r}
    (h : IsIsotopic c c') : IsIsotopic (pushContinuation φ hφ c) (pushContinuation φ hφ c') := by
  obtain ⟨P, t, h₀, h₁, ht, hi⟩ := h
  have hc : IsClosed (n := 1) t.edge := isClosed_iff.2 fun i => (hi i).2
  refine ⟨P, .mk (push φ hc) ?_ ?_, h₀, h₁, ?_, fun i =>
    ⟨Set.mem_of_eq_of_mem (push_gridsMap φ hc _ _).symm
      (push_mem_degenerate φ (hc.gridsMap _ _) (hi i).1), isClosed_iff.1 (isClosed_push φ hc) i⟩⟩
  · exact (push_map φ hc _).symm.trans (push_congr φ t.src_eq _ _)
  · exact (push_map φ hc _).symm.trans (push_congr φ t.tgt_eq _ _)
  · exact (push_gridsMap φ hc _ _).symm.trans ((push_congr φ ht _
      ((isClosed_bordism P).value g)).trans (push_value hφ (isClosed_bordism P)))

variable {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]

include hg in
/-- **Products of states of `f` are products of states of `g`**, if the two have the same
restriction to strict loops. -/
def pullProducts {V : hoCat (Fill f circle) ⥤ B}
    (P : Products f (fun r => V.obj (hoCat.mk r)) fun r => V.map r.hom) :
    Products g (fun r => (hoCat.map (pushFill φ hφ isClosed_circle) ⋙ V).obj (hoCat.mk r))
      fun r => (hoCat.map (pushFill φ hφ isClosed_circle) ⋙ V).map r.hom where
  product h := P.product (isPair_push φ hφ hg h)
  natural {v r₁ r₂ r c₁ c₂ c} h := by
    have hr (r : Chain (Fill g circle) 1) (i : Fin 2) :=
      r.vertex_map (pushFill φ hφ isClosed_circle) i
    have hc {r : Chain (Fill g circle) 1} (c : Continuation g r) (i : Fin 2) :=
      c.cell.vertex_map (pushFill φ hφ (isClosed_bordism c.surface)) i
    have k (i : Fin 2) := product_eq P (pushFilled_vertex φ hφ hg v i) (hr r₁ i) (hr r₂ i) (hr r i)
      (hc c₁ i) (hc c₂ i) (hc c i) ((isPair_push φ hφ hg h).vertex i)
        (isPair_push φ hφ hg (h.vertex i))
    exact natural_of_eq V _ _ _ _ _ _ (chain_hom_map _ r₁) (chain_hom_map _ r₂) (chain_hom_map _ r)
      (k 0) (k 1) (P.natural (isPair_push φ hφ hg h))
  disc {_ c} hc hc' := by
    have key : (pushFilled φ hφ hg (c.chain.face 1)).cell.1 ∈ (unitCells R _ _).obj _ :=
      push_mem_unitCells φ (isClosed_of_isFilling (c.chain.face 1).cell.2) hc'
    rw [pushFilled_face] at key
    exact P.disc (c := pushContinuation φ hφ c) hc key
  isotopy h h' i₁ i₂ i := P.isotopy _ _ (isIsotopic_push φ hφ i₁) (isIsotopic_push φ hφ i₂)
    (isIsotopic_push φ hφ i)
  raise {U r₁ r₂ r c₁ c₁' c₂ c₂' c c'} h h' i₁ i₂ i := by
    have l (γ) {r : Chain (Fill g circle) 0} {c c' : Continuation g r}
        (h : IsRaised (U.fold γ) c c') := pushFilled_fold φ hφ hg U γ ▸ isRaised_push φ hφ hg h
    have k := isPair_push φ hφ hg h
    have k' := isPair_push φ hφ hg h'
    change P.product k = P.product k'
    revert k k'
    rw [pushFilled_face, pushFilled_face]
    exact fun k k' => P.raise k k' (l _ i₁) (l _ i₂) (l _ i)
  assoc {v r₁ r₂ r₃ r₁₂ r₂₃ r c₁ c₂ c₃ c₁₂ c₂₃ c} h₁₂ h₂₃ h h' a₁ a₂ a₃ a₄ := by
    have k₁₂ := isPair_push φ hφ hg h₁₂
    have k₂₃ := isPair_push φ hφ hg h₂₃
    have k := isPair_push φ hφ hg h
    have k' := isPair_push φ hφ hg h'
    change (P.product k₁₂).hom ▷ _ ≫ (P.product k).hom =
          (α_ _ _ _).hom ≫ _ ◁ (P.product k₂₃).hom ≫ (P.product k').hom
    revert k₁₂ k₂₃ k k'
    simp only [pushFilled_fold]
    exact fun k₁₂ k₂₃ k k' => P.assoc k₁₂ k₂₃ k k' a₁ a₂ a₃ a₄
  braiding {v r₁ r₂ r c₁ c₂ c} h h' a b := by
    have k' := isPair_push φ hφ hg h'
    change (P.product (isPair_push φ hφ hg h)).hom = (β_ _ _).hom ≫ (P.product k').hom
    revert k'
    rw [pushFilled_fold]
    exact fun k' => P.braiding (isPair_push φ hφ hg h) k' a b

end RefinedNotions.OnceExtended

end
