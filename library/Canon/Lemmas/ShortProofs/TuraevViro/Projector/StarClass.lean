/-
A loop at a vertex of one end against the map, one class of labelled states at a time.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LinkReverse
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LoopOff
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarConjugation
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarCount
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarSums

/-!
# The classes of labelled states at a vertex

The labelled states of a relative complex that agree off the star of a vertex are weighted by a
common factor times the factors of the cells around the vertex, which differ from the weights of
a sweep of the link by dimensions and square roots along the two fans.

## Main results

* `extractAt_loop_insertAt_eq_zero`: a loop keeps everything off its vertex.
* `discSides_eq_of_eqOffStar`: off the discs a change at a vertex keeps the discs.
* `prod_starEdgeFactor_mul`: the factors of the edges at a vertex.
* `linearIndependent_fan`, `mem_states_of_fan`: the trees and the states along a fan.
-/

universe w v u uT

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function
open _root_.TuraevViro (DiscClosure RelativeComplex discTransport)
open _root_.TuraevViro.Excision (insertAt extractAt)
open _root_.TuraevViro.RelativeComplex (LabelledState mapEdge mapTriangle)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)
open StringNet
open scoped Classical

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Classes

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {q : Fin n}
  {x y z : LabelledState k C K}

variable {k}

/-- Agreement off a star is symmetric. -/
theorem EqOffStar.symm (h : EqOffStar k q x y) : EqOffStar k q y x :=
  ⟨fun e h₁ h₂ => (h.1 e h₁ h₂).symm, fun t h₁ h₂ h₃ => (h.2 t h₁ h₂ h₃).symm⟩

/-- Agreement off a star is transitive. -/
theorem EqOffStar.trans (h : EqOffStar k q x y) (h' : EqOffStar k q y z) : EqOffStar k q x z :=
  ⟨fun e h₁ h₂ => (h'.1 e h₁ h₂).trans (h.1 e h₁ h₂),
    fun t h₁ h₂ h₃ => (h'.2 t h₁ h₂ h₃).trans (h.2 t h₁ h₂ h₃)⟩

/-- A state off the star of a vertex that the end does not meet restricts to the same state of
the end. -/
theorem EqOffStar.restrict_eq {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)}
    {f : Fin n → Fin m} (hf : StrictMono f) (hA : ∀ s ∈ K.faces, s.image f ∈ L.faces) {p : Fin m}
    (hp : p ∉ Set.range f) {a b : LabelledState k C L} (h : EqOffStar k p a b) :
    b.restrict f hf hA k = a.restrict f hf hA k := by
  have hne : ∀ u, p ≠ f u := fun u e => hp ⟨u, e.symm⟩
  refine TuraevViro.RelativeComplex.LabelledState.ext' k
    (funext fun e => h.1 (mapEdge f hf hA e) (hne _) (hne _)) fun t => ?_
  exact congrArg (fun i : StateIndex k C => i.2.2.2.val)
    (h.2 (mapTriangle f hf hA t) (hne _) (hne _) (hne _))

end Classes

section Surface

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) (Y : ι → Center C) (q : Fin n) {y y' : LabelledState k C K}

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsSpherical C] in
/-- A change of a colour off the discs keeps the sides of the discs. -/
theorem discSides_eq_of_forall {l l' : K.OrdEdge → SimpleClass C}
    (hdisc : ∀ d j, d.1.1 = q → S.face d ≠ Sum.inr j)
    (h : ∀ e : K.OrdEdge, q ≠ e.1.1 → q ≠ e.1.2 → l' e = l e) (j : ι) :
    S.discSides Y l j = S.discSides Y l' j := by
  refine congrArg (StringNet.discWord _) ?_
  refine listObj_congr fun d hd => ?_
  have hd' : S.face d = Sum.inr j := (StringNet.mem_walk_base_iff S.toMap S.base.2 _ d).1 hd
  have h1 : q ≠ d.1.1 := fun e => hdisc d j e.symm hd'
  have h2 : q ≠ d.1.2 := fun e => hdisc _ j ((next_dart_fst S d).trans e.symm)
    (((S.face_eq_iff d _).2 ⟨1, by rw [zpow_one]⟩).symm.trans hd')
  have he : l' (Dart.edge d) = l (Dart.edge d) := by
    refine h _ ?_ ?_ <;> by_cases hlt : d.1.1 < d.1.2 <;> simp [Dart.edge, Dart.swap, hlt, h1, h2]
  exact congrArg (StringNet.signed _) (congrArg (fun i : SimpleClass C => i.out) he.symm)

/-- A state that agrees off the vertex has the same sides of the discs. -/
theorem discSides_eq_of_eqOffStar (hdisc : ∀ d j, d.1.1 = q → S.face d ≠ Sum.inr j)
    (h : EqOffStar k q y y') (j : ι) : S.discSides Y y.1 j = S.discSides Y y'.1 j :=
  discSides_eq_of_forall S Y q hdisc h.1 j

/-- **The entry of a loop vanishes** unless the two states agree off its vertex. -/
theorem extractAt_loop_insertAt_eq_zero
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (κ : C) (h : ¬EqOffStar k q y y') :
    extractAt k S Y y' ∘ₗ
        loopOperator k S.toMap S.orientation S.base (S.colours Y) r (loopAt q κ) ∘ₗ
        insertAt k S Y y = 0 := by
  have : Finite K.OrdEdge := Subtype.finite
  let _ : Fintype K.OrdEdge := Fintype.ofFinite _
  let _ : Fintype K.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  rw [show extractAt k S Y y' = S.stateExtract k Y y'.1 y'.2 from rfl,
    show insertAt k S Y y = S.stateInsert k Y y.1 y.2 from rfl,
    stateExtract_loopOperator_stateInsert_off k S Y (loopAt q κ) y.1 y'.1 r q
      (fun x hx => loopAt_of_ne hx κ) y.2 y'.2
      (fun e => traceBasis k _ _) (fun e => traceDualBasis k _ _)
      fun e => isDualPair_traceBasis k _ _]
  refine if_neg fun h' => h ⟨fun e h₁ h₂ =>
    (h'.1 e fun o => o.elim (fun e₁ => h₁ e₁.symm) fun e₂ => h₂ e₂.symm).symm,
    fun t h₁ h₂ h₃ => ?_⟩
  · have ht : ¬(t.1.1 = q ∨ t.1.2.1 = q ∨ t.1.2.2 = q) := by
      simp only [not_or]
      exact ⟨Ne.symm h₁, Ne.symm h₂, Ne.symm h₃⟩
    have he : ∀ e : K.OrdEdge, e = t.edge0 ∨ e = t.edge1 ∨ e = t.edge2 → y.1 e = y'.1 e := by
      intro e he
      refine h'.1 e ?_
      rcases he with rfl | rfl | rfl <;> rintro (e₁ | e₁)
      exacts [h₂ e₁.symm, h₃ e₁.symm, h₁ e₁.symm, h₃ e₁.symm, h₁ e₁.symm, h₂ e₁.symm]
    have hval := h'.2 t ht
    have key : ∀ {a a' b b' c c' : SimpleClass C}
        (i : Fin (ShortProofs.TuraevViroRelative.stateRank k a b c))
        (j : Fin (ShortProofs.TuraevViroRelative.stateRank k a' b' c')),
        a = a' → b = b' → c = c' → i.val = j.val →
          (⟨a, b, c, i⟩ : StateIndex k C) = ⟨a', b', c', j⟩ := by
      rintro a _ b _ c _ i j rfl rfl rfl h
      rw [Fin.ext h]
    exact key _ _ (he _ (Or.inl rfl)).symm (he _ (Or.inr (Or.inl rfl))).symm
      (he _ (Or.inr (Or.inr rfl))).symm hval.symm

end Surface

section Star

variable {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)} {p : Fin m}

variable {k}

/-- The states along the fan of an end fit on every colouring over the cells of the link. -/
theorem mem_states_of_fan {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {S : DiscClosure K P v} {f : Fin n → Fin m}
    (hf : StrictMono f) (hA : ∀ s ∈ K.faces, s.image f ∈ L.faces) {q : Fin n} (hp : f q = p)
    {a b : Fin m} {γ : Route (Fin m) a b} (hfan : IsFanRoute S f q γ) {u w : Fin m}
    (h : s(u, w) ∈ γ.edges) : p ≠ u ∧ p ≠ w ∧ u ≠ w ∧ {p, u, w} ∈ L.faces := by
  obtain ⟨x, y, hx, hy, hxy, hK, rfl, rfl⟩ := hfan.mem_edges_iff.1 h
  have hi := hf.injective
  refine ⟨hp ▸ hi.ne hx, hp ▸ hi.ne hy, hi.ne hxy, ?_⟩
  simpa [hp] using hA _ hK

variable [Fintype (SimpleClass C)] {T : Type uT} {corners : T → Fin 3 → Fin m} {R : Finset T}
  (χ₀ : Fin m → Fin m → SimpleClass C) (σ₀ : Fin m → Fin m → Fin m → StateIndex k C)
  (hR : ∀ t ∈ R, Function.Injective ![p, corners t 0, corners t 1, corners t 2])

/-- The trees of a route without a loop at an edge are independent, as equations. -/
theorem linearIndependent_fan {a b : Fin m} (γ : Route (Fin m) a b)
    (hγ : ∀ u w, s(u, w) ∈ γ.edges → u ≠ w) (c c' : SimpleClass C)
    (f : (starLink k p χ₀ σ₀ corners R hR).Lab γ c c' → k)
    (hf : ∑ z, f z • (starLink k p χ₀ σ₀ corners R hR).tree γ z = 0) : f = 0 := by
  refine funext (Fintype.linearIndependent_iff.1
    (linearIndependent_starLink_tree k p χ₀ σ₀ corners R hR γ (fun e he => ?_) c c') f hf)
  induction e using Sym2.ind with | _ u w => ?_
  exact fun h => hγ u w he (Sym2.mk_isDiag_iff.1 h)

variable {n n' : ℕ} {ι : Type} [Fintype ι] {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {Q : Set (Fin 4 → Fin m)} (W : RelativeComplex S S' L Q)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [Fintype ι]
  [Fintype (SimpleClass C)] in
/-- **The factors of the edges at a vertex**, times the square roots on the ends in the target,
are the dimensions off those in the source times their square roots. -/
theorem prod_starEdgeFactor_mul {V A B : Finset (Fin m)} (hAV : A ⊆ V) (hBV : B ⊆ V)
    (hA : ∀ u, s(p, u) ∈ Set.range (fun e : K.OrdEdge => s(W.source e.1.1, W.source e.1.2)) ↔
      u ∈ A)
    (hB : ∀ u, s(p, u) ∈ Set.range (fun e : K'.OrdEdge => s(W.target e.1.1, W.target e.1.2)) ↔
      u ∈ B)
    (g : Fin m → SimpleClass C) :
    (∏ u ∈ V, starEdgeFactor p W r u (g u)) * ∏ u ∈ B, r.1 (g u) =
      (∏ u ∈ V \ A, PivotalCategoryB.scalarDim k (g u).out) * ∏ u ∈ A, r.1 (g u) := by
  rw [← prod_cellFactor_mul hAV hBV (fun u => PivotalCategoryB.scalarDim k (g u).out)
    (fun u => r.1 (g u)) fun u => by rw [← sq]; exact sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 _)]
  congr 1
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [starEdgeFactor, propext (hA u), propext (hB u)]

end Star

end ShortProofs.TuraevViroExtended
