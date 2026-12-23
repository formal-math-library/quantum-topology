import Canon.Lemmas.WFoam.SKTG.Descend
import Canon.Lemmas.WFoam.SKTG.OneChord
import Canon.Lemmas.WFoam.SKTG.Witness
import Canon.Lemmas.WFoam.SKTG.OpenedDegreeZero
import Canon.Lemmas.WFoam.SKTG.OpenedMoves

/-!
# The two families of opened values agree when they agree on the generators

`α` of an expansion of knotted graphs and the opened value of the foam of a diagram are compared
as families on knotted graphs. When linear maps turn the operations into the same maps on both
sides and the families agree on the generators, they agree on every graph.

## Main definitions

* `WFoamB.ArrowSpace.openedAlphaMap`: `α` on the classes of chord diagrams, cut open.
* `WFoamB.SKTG.alphaFamily`: its composite with an expansion.

## Main results

* `WFoamB.SKTG.intertwines_alphaFamily`.
* `WFoamB.SKTG.openedValue_eq_alphaFamily`.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- `α` on the classes of chord diagrams, with the closed components cut open. -/
noncomputable def openedAlphaMap : ChordSpace.Raw K →ₗ[K] Opened K :=
  (ChordRel K).liftQ (openedAlpha K) fun c hc => LinearMap.mem_ker.2
    ((openedAlpha_eq_of_mk_eq (c' := 0) ((Submodule.Quotient.eq _).2 (by simpa using hc))).trans
      (map_zero _))

theorem openedAlphaMap_mk (c : ChordRel.Diag →₀ K) :
    openedAlphaMap K (ChordSpace.mk K c) = openedAlpha K c :=
  rfl

end ArrowSpace

namespace SKTG

open ArrowSpace ArrowAlgebra FoamValue StrandsPush

variable {K : Type*} [Field K]

/-- `α` of the values of an expansion, with the closed components cut open. -/
noncomputable def alphaFamily (Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m) :
    ∀ α, sKTG.Obj α → ℕ → Opened K :=
  fun α x m => openedAlphaMap K (Zu α x m).1

variable {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
  (hZu : IsHomomorphicExpansionU K Zu) {U : Op₁ × Kind → Opened K →ₗ[K] Opened K}
  {B : Sym₂ → Opened K →ₗ[K] Opened K →ₗ[K] Opened K}
  (hUα : ∀ (i : Op₁ × Kind) (m : ℕ), ∀ x ∈ ChordSpace K i.2 m,
    openedAlphaMap K (ChordSpace.aux K i.1 x) = U i (openedAlphaMap K x))
  (hBα : ∀ (j : Sym₂) (p q : ℕ), ∀ x ∈ ChordSpace K j.1.2.1 p, ∀ y ∈ ChordSpace K j.1.2.2 q,
    openedAlphaMap K (ChordSpace.bin K j.1.1 x y) =
      B j (openedAlphaMap K x) (openedAlphaMap K y))

include hZu hUα hBα in
/-- `α` of an expansion intertwines the operations. -/
theorem intertwines_alphaFamily (m : ℕ) : Intertwines U B (alphaFamily Zu) m := by
  refine ⟨fun i a => ?_, fun j a => ?_⟩
  · exact (congrArg (openedAlphaMap K) ((hZu.intertwines m).unary i a)).trans
      (hUα i m _ (Subtype.prop _))
  · refine (congrArg (openedAlphaMap K) ((hZu.intertwines m).binary j a)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ => hBα j t.1 t.2 _ (Subtype.prop _) _ (Subtype.prop _)

variable [CharZero K] {Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
  (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Zw)
  (hg : ∀ α x, IsGroupLike K true (Zw α x)) {V : Series K 2} (hV : IsVertexValue K true Zw V)
  {C : Series K 1}
  (hC : IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1)) C (capValue K true Zw))
  (hV0 : GradedCompletion.component (degreePart K 2) 0 V = 1)
  (hC0 : GradedCompletion.component (degreePart K 1) 0 C = 1)


variable {Ψ : Diagram Bool → ℕ → Opened K}
  (hΨ : Ψ = openedValue K (BoxValues.standard (fun _ => V) C))
  (hUv : ∀ (i : Op₁ × Kind) (d : Diagram Bool), IsDiagram d → skeletonOf d = i.2.1 → ∀ m,
    Ψ (gaussUnary i.1 d) m = U i (Ψ d m))
  (hBv : ∀ (j : Sym₂) (a b : Diagram Bool), IsDiagram a → IsDiagram b →
    skeletonOf a = j.1.2.1.1 → skeletonOf b = j.1.2.2.1 → ∀ m,
    (∀ l < m, Ψ a l ∈ (LinearMap.range (openedAlphaMap K) : Set (Opened K)) ∧
      Ψ b l ∈ (LinearMap.range (openedAlphaMap K) : Set (Opened K))) →
    Ψ (glue j.1.1 a b) m = ∑ t ∈ Finset.antidiagonal m, B j (Ψ a t.1) (Ψ b t.2))
  {gens : List (Diagram Unit)}
  (hskel : ∀ P : Skeleton → Prop, (∀ g ∈ gens, P (Quot.mk _ g)) →
    (∀ i s, P s → P (Skeleton.unary i s)) →
    (∀ j g f, IsGraph g → IsGraph f → Fits j g f → P (Quot.mk _ g) → P (Quot.mk _ f) →
      P (Skeleton.binary j (Quot.mk _ g) (Quot.mk _ f))) →
    ∀ g : Diagram Unit, IsGraph g → g.caps = 0 → Mark.wen ∉ g.marks →
      (g.ends = 1 ∨ g.ends = 2) → P (Quot.mk _ g))
  (hagree : ∀ k, (∀ l < k, ∀ α x, alphaFamily Zu α x l = classFamily Ψ α x l) →
    Intertwines U B (classFamily Ψ) k →
    (∀ (α : sKTGSig.Kind) (x : sKTG.Obj α) (up : Bool), x.1 = Quot.mk _ (twistDiagram up) →
      alphaFamily Zu α x k = classFamily Ψ α x k) ∧
    ∀ g ∈ gens, AgreeOn (alphaFamily Zu) (classFamily Ψ) k (Quot.mk _ g))

include hZu hUα hBα hZ hg hV hC hV0 hC0 hΨ hUv hBv hskel hagree in
/-- **The opened values are `α` of the expansion** when this holds on the generators. -/
theorem openedValue_eq_alphaFamily {d : Diagram Bool} {α : sKTGSig.Kind} (x : sKTG.Obj α)
    (hx : x.1 = Quot.mk _ d) (m : ℕ) :
    Ψ d m = alphaFamily Zu α x m := by
  set S : Set (Opened K) := ↑(LinearMap.range (openedAlphaMap K)) with hS
  have hiso : ∀ a b, Isotopic a b → Ψ a = Ψ b := fun a b h => by
    rw [hΨ]
    exact openedValue_eq_of_isotopic hZ hg hV hC h
  have hF := intertwines_alphaFamily hZu hUα hBα
  have hlow : ∀ k, (∀ l < k, ∀ α x, alphaFamily Zu α x l = classFamily Ψ α x l) →
      ∀ l < k, ∀ α x, classFamily Ψ α x l ∈ S :=
    fun k hk l hl α x => hk l hl α x ▸ LinearMap.mem_range_self _ _
  have hwit : ∀ k, (∀ l < k, ∀ α x, alphaFamily Zu α x l = classFamily Ψ α x l) →
      Intertwines U B (classFamily Ψ) k →
      ∀ g : Diagram Unit, IsGraph g → g.caps = 0 → Mark.wen ∉ g.marks →
        (g.ends = 1 ∨ g.ends = 2) →
          AgreeOn (alphaFamily Zu) (classFamily Ψ) k (Quot.mk _ g) := fun k hk hG =>
    hskel _ (hagree k hk hG).2 (fun i _ h => h.unary (hF k) hG i)
      fun j _ _ hg' hf hj h h' => h.binary (hF k) hG hk j hg' hf hj h'
  have hkind : ∀ α : sKTGSig.Kind, ∃ g : Diagram Unit, IsGraph g ∧ g.caps = 0 ∧
      Mark.wen ∉ g.marks ∧ (g.ends = 1 ∨ g.ends = 2) ∧ (Quot.mk _ g : Skeleton) = α.1 :=
    fun α => by
      obtain ⟨g, hg', e⟩ := ChordRel.exists_on_kind α
      have h := ChordRel.isChordDiagram_skeleton hg'
      exact ⟨_, ChordRel.isGraph_skeleton hg', h.2.1, h.2.2.1, h.2.2.2, e⟩
  have hG0 : Intertwines U B (classFamily Ψ) 0 :=
    intertwines_classFamily U B S hiso hUv hBv fun l hl => absurd hl (Nat.not_lt_zero _)
  have h0 : ∀ α (x y : sKTG.Obj α), alphaFamily Zu α x 0 = alphaFamily Zu α y 0 :=
    fun α x y => congrArg (fun z => openedAlphaMap K z.1) (apply_zero_eq hZu x y)
  have hz : ∀ α x, alphaFamily Zu α x 0 = classFamily Ψ α x 0 := fun α x => by
    obtain ⟨g, h1, h2, h3, h4, e⟩ := hkind α
    have h := hwit 0 (fun l hl => absurd hl (Nat.not_lt_zero _)) hG0 g h1 h2 h3 h4
    rw [e] at h
    refine h.eq h0 (fun β y z => ?_) x
    obtain ⟨hy, hys⟩ := y.2.1.choose_spec
    obtain ⟨hz', hzs⟩ := z.2.1.choose_spec
    have hsy : skeletonOf y.2.1.choose = β.1 :=
      (congrArg Class.skeleton hys).trans y.2.2
    have hsz : skeletonOf z.2.1.choose = β.1 :=
      (congrArg Class.skeleton hzs).trans z.2.2
    have hw : ∀ {d : Diagram Bool}, d.Valid → skeletonOf d = β.1 → d.WenFree := fun hd hs =>
      (ChordRel.of_skeleton_isChordSkeleton hd (hs ▸ ChordRel.exists_on_kind β)).2.1
    show Ψ _ 0 = Ψ _ 0
    rw [hΨ]
    refine openedValue_zero_eq (fun _ => hV0) hC0 hy.1 (hw hy.1 hsy) hz'.1
      (hw hz'.1 hsz) ?_
    have e := hsy.trans hsz.symm
    unfold skeletonOf at e
    rw [proper_eq hy.1, proper_eq hz'.1] at e
    exact ((sameEdges_skeleton (τ := Unit) _).trans (sameEdges_of_skeleton_eq e))
  have hall := eq_of_twistDiagram hZu h0 hz
    (fun g h1 h2 h3 h4 => by
      obtain ⟨t, ht, -⟩ := hwit 0 (fun l hl => absurd hl (Nat.not_lt_zero _)) hG0 g h1 h2 h3 h4
      exact ⟨t, ht.symm⟩)
    hF fun k hk => by
      have hG := intertwines_classFamily U B S hiso hUv hBv (hlow k hk)
      refine ⟨hG, (hagree k hk hG).1, fun α => ?_⟩
      obtain ⟨g, h1, h2, h3, h4, e⟩ := hkind α
      obtain ⟨t, ht, y, hy⟩ := hwit k hk hG g h1 h2 h3 h4
      obtain rfl : t = α := Subtype.ext (ht.trans e)
      exact ⟨y, hy⟩
  rw [hall, classFamily_spec hiso x hx]

end SKTG

end WFoamB
