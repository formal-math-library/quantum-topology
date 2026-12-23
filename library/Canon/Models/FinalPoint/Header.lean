import Canon.Models.FinalPoint.Prelude

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory

noncomputable section

namespace SSet

open SSet

/-- H1: every mapping space `Map(X, Δ⁰)` of `Kan` has at most one simplex in each degree. -/
def HomToPointSubsingleton : Prop :=
  ∀ (X : Kan.{u}) (n : SimplexCategoryᵒᵖ), Subsingleton ((sHom X ptK.{u}).obj n)

/-- H2 at `(m, k)` (the tail lemma): two `m`-simplices of `S` whose vertices from `k` on are all
`Δ⁰` and whose initial faces on `[0, k - 1]` agree, are equal. -/
def TailExtAt (m k : ℕ) : Prop :=
  ∀ F G : Spc.{u} _⦋m⦌,
    (∀ j : Fin (m + 1), k ≤ j.val → F.obj ⟨⟨j⟩⟩ = ptK.{u} ∧ G.obj ⟨⟨j⟩⟩ = ptK.{u}) →
    (∀ (k' : ℕ) (h : k' ≤ m), k' + 1 = k →
      Spc.{u}.map (initSeg h).op F = Spc.{u}.map (initSeg h).op G) →
    F = G

/-- H2: the tail lemma for every `m` and every `k ≤ m + 1`. -/
def TailExt : Prop :=
  ∀ m k : ℕ, k ≤ m + 1 → TailExtAt.{u} m k

/-- P1: an `n`-simplex of `Map_S(x, y)` is determined by its uncurried map `Δ¹ ⊗ Δⁿ ⟶ S`. -/
def HomSpaceSimplexExt : Prop :=
  ∀ (x y : Spc.{u} _⦋0⦌) (n : ℕ) (a b : (homSpace Spc.{u} x y) _⦋n⦌),
    (∀ (m : ℕ) (q : (Δ[1] ⊗ Δ[n] : SSet.{u + 1}) _⦋m⦌), uncurryVal a q = uncurryVal b q) →
    a = b

/-- P2, the `1`-end: at a vertex `j` with `s j = 1`, the uncurried simplex has object `y`. -/
def HomSpaceTailObj : Prop :=
  ∀ (x y : Spc.{u} _⦋0⦌) (n : ℕ) (a : (homSpace Spc.{u} x y) _⦋n⦌) (m : ℕ)
    (q : (Δ[1] ⊗ Δ[n] : SSet.{u + 1}) _⦋m⦌) (j : Fin (m + 1)),
    sVal q j = 1 → (uncurryVal a q).obj ⟨⟨j⟩⟩ = y.obj ⟨⟨0⟩⟩

/-- P2, the `0`-end: on an initial segment where `s = 0`, the uncurried simplex is `x`,
degenerated. -/
def HomSpaceHeadFace : Prop :=
  ∀ (x y : Spc.{u} _⦋0⦌) (n : ℕ) (a : (homSpace Spc.{u} x y) _⦋n⦌) (m : ℕ)
    (q : (Δ[1] ⊗ Δ[n] : SSet.{u + 1}) _⦋m⦌) (k' : ℕ) (h : k' ≤ m),
    (∀ j : Fin (m + 1), j.val ≤ k' → sVal q j = 0) →
    Spc.{u}.map (initSeg h).op (uncurryVal a q) = Spc.{u}.map (toPt k').op x

/-- H3: `Map_S(w, Δ⁰)` has at most one simplex in each degree. -/
def HomSpacePointSubsingleton : Prop :=
  ∀ (w : Spc.{u} _⦋0⦌) (n : ℕ), Subsingleton ((homSpace Spc.{u} w pt.{u}) _⦋n⦌)

/-- H4, as data: a chosen vertex of every `Map_S(w, Δ⁰)` (to be built as the edge `w ⟶ Δ⁰`
with the unique map; no choice). -/
def HomSpacePointVertexData : Type (u + 1) :=
  ∀ w : Spc.{u} _⦋0⦌, (homSpace Spc.{u} w pt.{u}) _⦋0⦌

/-- The `Δ¹`-coordinate of a simplex of `Δ¹ ⊗ Δⁿ` is a tail: `s j = 1` exactly from some `k` on. -/
theorem sVal_tail {n m : ℕ} (q : (Δ[1] ⊗ Δ[n] : SSet.{u + 1}) _⦋m⦌) :
    ∃ k ≤ m + 1, ∀ j : Fin (m + 1), sVal q j = 1 ↔ k ≤ j.val := by
  let P : ℕ → Prop := fun k => ∀ j : Fin (m + 1), k ≤ j.val → sVal q j = 1
  have hP : P (m + 1) := fun j hj => absurd j.isLt (by omega)
  refine ⟨Nat.find ⟨m + 1, hP⟩, Nat.find_min' _ hP, fun j => ⟨fun hj => ?_, fun hj =>
    Nat.find_spec ⟨m + 1, hP⟩ j hj⟩⟩
  by_contra hlt
  rw [not_le] at hlt
  have hmono : ∀ i : Fin (m + 1), j ≤ i → sVal q i = 1 := fun i hi => by
    have := (stdSimplex.objEquiv q.1).toOrderHom.monotone hi
    have h1 : sVal q j = 1 := hj
    unfold sVal at h1 ⊢
    rw [h1] at this
    exact le_antisymm (Fin.le_last _) this
  exact Nat.find_min ⟨m + 1, hP⟩ hlt fun i hi => hmono i hi

/-- H3 follows from H2, P1 and P2: the tail lemma applied to every simplex of `Δ¹ ⊗ Δⁿ`. -/
theorem homSpacePointSubsingleton_of (h2 : TailExt.{u}) (p1 : HomSpaceSimplexExt.{u})
    (p2t : HomSpaceTailObj.{u}) (p2h : HomSpaceHeadFace.{u}) : HomSpacePointSubsingleton.{u} :=
  fun w n => ⟨fun a b => p1 w pt n a b fun m q => by
    obtain ⟨k, hk, hs⟩ := sVal_tail q
    refine h2 m k hk _ _ (fun j hj => ⟨p2t w pt n a m q j ((hs j).2 hj),
      p2t w pt n b m q j ((hs j).2 hj)⟩) fun k' h hk' => ?_
    have h0 : ∀ j : Fin (m + 1), j.val ≤ k' → sVal q j = 0 := fun j hj => by
      have : ¬ sVal q j = 1 := fun h1 => absurd ((hs j).1 h1) (by omega)
      exact (Fin.eq_zero_or_eq_succ (sVal q j)).resolve_right fun ⟨i, hi⟩ => this (by
        rw [hi]; exact congrArg Fin.succ (Subsingleton.elim (α := Fin 1) i 0))
    rw [p2h w pt n a m q k' h h0, p2h w pt n b m q k' h h0]⟩

/-- A simplicial set with a vertex and at most one simplex in each degree: `toUnit` is a
trivial fibration (an isomorphism). -/
theorem trivialFibrations_toUnit_of_subsingleton {A : SSet.{u}} (a : A _⦋0⦌)
    (hA : ∀ n : ℕ, Subsingleton (A _⦋n⦌)) : trivialFibrations (toUnit A) := by
  have : IsIso (toUnit A) :=
    ⟨⟨(const a : 𝟙_ SSet.{u} ⟶ A), by
      ext ⟨n⟩ x
      induction n using SimplexCategory.rec with
      | _ n => exact (hA n).elim _ _, toUnit_unique _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

/-- `Δ⁰` is a final vertex of `S`, given H3 and the vertex data H4. -/
theorem isHomTerminal_pt_of (h3 : HomSpacePointSubsingleton.{u})
    (a : HomSpacePointVertexData.{u}) : IsHomTerminal Spc.{u} pt.{u} :=
  fun w => trivialFibrations_toUnit_of_subsingleton (a w) (h3 w)

end SSet
