/-
The entries of the operator of a loop as sums over the members along a fan.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LegOff
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.RouteMembers
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarConjugation
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarEnd
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.TriangleLoop

/-!
# The entries of a loop along the fan of its vertex

Two labelled states of an end are read in a manifold by colours and states at the image `p` of a
vertex `q`.  The entry of the operator of a loop around `q` between them is a sum over a member
of the families of the link of `p` at every edge at `q`: each term has the coefficients of the
darts of the fan as a factor, and on the 2-cells of the circles it acts by morphisms that absorb
the loop on the edges at `q` and keep the others.

## Main results

* `ShortProofs.TuraevViroExtended.exists_fanEntries`: the entry.
-/

universe w v u uT

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TensorNetwork StateSum

open PreAbstractSimplicialComplex
open _root_.TuraevViro (DiscClosure)
open _root_.TuraevViro.Excision (insertAt extractAt)
open _root_.TuraevViro.RelativeComplex (LabelledState)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v)

open Classical in
/-- Two darts from one vertex with the same triangle to their left are equal. -/
theorem fanDart_unique {d d' : K.Dart} {t : K.OrdTriangle} (h : S.face d = Sum.inl t)
    (h' : S.face d' = Sum.inl t) (hv : d.1.1 = d'.1.1) : d = d' := by
  obtain ⟨i, rfl⟩ := exists_side_eq_of_face S h
  obtain ⟨j, rfl⟩ := exists_side_eq_of_face S h'
  have hxy := t.2.1
  have hyz := t.2.2.1
  have hxz := hxy.trans hyz
  generalize decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) = b at hv ⊢
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp_all [OrdTriangle.side, Dart.swap, hxy.ne, hxy.ne', hyz.ne, hyz.ne', hxz.ne, hxz.ne']

/-- The third dart after one with a triangle to its left is that dart. -/
theorem next_next_next {d : K.Dart} {t : K.OrdTriangle} (h : S.face d = Sum.inl t) :
    (S.rot⁻¹ * Dart.flip K) ((S.rot⁻¹ * Dart.flip K) ((S.rot⁻¹ * Dart.flip K) d)) = d := by
  obtain ⟨i, rfl⟩ := exists_side_eq_of_face S h
  rw [S.next_side, S.next_side, S.next_side]
  congr 1
  clear * -
  fin_cases i <;> rfl

/-- An edge at a vertex has exactly one dart towards it. -/
theorem existsUnique_dart_to (q : Fin n) {e : K.OrdEdge} (he : e.1.1 = q ∨ e.1.2 = q) :
    ∃! d : K.Dart, d.1.2 = q ∧ Dart.edge d = e := by
  have hex : ∃ d : K.Dart, d.1.2 = q ∧ Dart.edge d = e := by
    rcases he with h | h
    · refine ⟨Dart.swap ⟨e.1, e.2.1.ne, e.2.2⟩, h, ?_⟩
      simp [Dart.edge, Dart.swap, e.2.1.asymm]
      rfl
    · exact ⟨⟨e.1, e.2.1.ne, e.2.2⟩, h, by simp [Dart.edge, e.2.1]; rfl⟩
  obtain ⟨d, hd, hde⟩ := hex
  refine ⟨d, ⟨hd, hde⟩, fun d' ⟨hd', hde'⟩ => ?_⟩
  rcases (Dart.edge_eq_iff d d').1 (hde.trans hde'.symm) with h | h
  · exact h
  · subst h
    exact absurd (hd'.trans hd.symm) d.2.1

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)} {p : Fin m} {f : Fin n → Fin m}
  (hf : StrictMono f) {q : Fin n} {x0 : LabelledState k C L} {y y' : LabelledState k C K}
  {g g' : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C)}

include hf in
/-- The labels that are read are the completed labels of the end. -/
theorem ReadsEnd.labels_eq (h : ReadsEnd k (f q) f x0 y g) (e : K.OrdEdge) :
    y.1 e = starLabels q (fun a b => readLabels k x0 (f a) (f b)) (fun a => g.1 (f a))
      e.1.1 e.1.2 :=
  (h.1 e).symm.trans (congrFun₂ (starLabels_map hf q (readLabels k x0) g.1) e.1.1 e.1.2)

include hf in
/-- The colour of an edge at the vertex is that of its other end. -/
theorem ReadsEnd.colour_edge (h : ReadsEnd k (f q) f x0 y g) {d : K.Dart} (hd : d.1.2 = q) :
    y.1 (Dart.edge d) = g.1 (f d.1.1) := by
  rw [h.labels_eq hf]
  subst hd
  by_cases hlt : d.1.1 < d.1.2
  · simp [Dart.edge, hlt, starLabels, hlt.ne]
  · simp [Dart.edge, Dart.swap, hlt, starLabels]

variable (κ : C)

include hf in
/-- **The families of the link at an edge at the vertex**, as morphisms on the edge that absorb
the loop. -/
theorem exists_carriedPair {l l' : K.OrdEdge → SimpleClass C} {e : K.OrdEdge} {d : K.Dart}
    (hd : d.1.2 = q) (he : Dart.edge d = e) {c c' : SimpleClass C} (hc : l e = c)
    (hc' : l' e = c') :
    ∃ (b : StarIdx k (f q) κ (f d.1.1) c c' →
        (loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e ⟶ (l' e).out))
      (b' : StarIdx k (f q) κ (f d.1.1) c c' →
        ((l' e).out ⟶ loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e)),
      IsDualPair (tracePairing (scalarTraceForm k) _ _) b b' ∧
      ∀ i β γ, β e = b i → γ e = b' i → ∀ (ex : starObj (f q) (f d.1.1) c = starObj q d.1.1 c)
        (ex' : starObj (f q) (f d.1.1) c' = starObj q d.1.1 c'),
        IsLoopPair S q κ l l' β γ (d := d) (d' := d.swap)
          (eqToHom ex.symm ▷ κ ≫ starInj k (f q) κ (f d.1.1) c c' i ≫ eqToHom ex')
          (eqToHom ex'.symm ≫ starProj k (f q) κ (f d.1.1) c c' i ≫ eqToHom ex ▷ κ) := by
  subst hc hc' he
  have hx : d.1.1 ≠ q := fun h => d.2.1 (h.trans hd.symm)
  have ex := starObj_map (C := C) hf q (l (Dart.edge d)) d.1.1
  have ex' := starObj_map (C := C) hf q (l' (Dart.edge d)) d.1.1
  obtain ⟨b, b', hb, hi⟩ := exists_loopPair k S q κ l l' hx (d := d) (Prod.ext rfl hd) _ _
    (isDualPair_conj_iso k (whiskerRightIso (eqToIso ex.symm) κ) (eqToIso ex')
      (isDualPair_starInj k (f q) κ (f d.1.1) (l (Dart.edge d)) (l' (Dart.edge d))))
  exact ⟨b, b', hb, fun i β γ hβ hγ _ _ => hi i β γ hβ hγ⟩

variable [Fintype (SimpleClass C)] {T : Type uT} {corners : T → Fin 3 → Fin m} {R : Finset T}
  {A : Finset (Fin m)}

include hf in
open Classical in
/-- The entry of a triangle at the vertex is the coefficient of its dart. -/
theorem triangleEntry_eq_dartCoeff (Y : ι → Center C) (hy : ReadsEnd k (f q) f x0 y g)
    (hy' : ReadsEnd k (f q) f x0 y' g')
    (hR : ∀ t ∈ R, Function.Injective ![f q, corners t 0, corners t 1, corners t 2])
    (s : ∀ u : A, StarIdx k (f q) κ u (g.1 u) (g'.1 u))
    (β : ∀ e, loopColour S.orientation (loopAt q κ) (fun e => (y.1 e).out) e ⟶ (y'.1 e).out)
    (γ : ∀ e, (y'.1 e).out ⟶ loopColour S.orientation (loopAt q κ) (fun e => (y.1 e).out) e)
    (hoff : ∀ e : K.OrdEdge, ¬(e.1.1 = q ∨ e.1.2 = q) →
      y.1 e = y'.1 e ∧
      β e = offLoopHom S.orientation (loopAt q κ) (fun e => (y.1 e).out) (fun e => (y'.1 e).out) e ∧
      γ e = offLoopInv S.orientation (loopAt q κ) (fun e => (y.1 e).out) (fun e => (y'.1 e).out) e)
    (hloop : ∀ (d : K.Dart) (x : Fin n), d.1 = (x, q) → ∀ (hx : f x ∈ A)
      (ex : starObj (f q) (f x) (g.1 (f x)) = starObj q x (g.1 (f x)))
      (ex' : starObj (f q) (f x) (g'.1 (f x)) = starObj q x (g'.1 (f x))),
      IsLoopPair S q κ y.1 y'.1 β γ (d := d) (d' := d.swap)
        (eqToHom ex.symm ▷ κ ≫ starInj k (f q) κ _ _ _ (s ⟨f x, hx⟩) ≫ eqToHom ex')
        (eqToHom ex'.symm ≫ starProj k (f q) κ _ _ _ (s ⟨f x, hx⟩) ≫ eqToHom ex ▷ κ))
    {t : K.OrdTriangle} {d : K.Dart} (hd : d.1.1 = q) (hface : S.face d = Sum.inl t)
    (h₁ : f d.1.2 ∈ A) (h₂ : f ((S.rot⁻¹ * Dart.flip K) d).1.2 ∈ A) :
    triangleEntry k S Y (loopAt q κ) y.1 y'.1 β γ t (y.2 t) (y'.2 t) =
      (starConjugation k (f q) κ (readLabels k x0) (readStates k x0) corners R hR).dartCoeff g g' s
        (f d.1.2, f ((S.rot⁻¹ * Dart.flip K) d).1.2) := by
  set d₀ := (S.rot⁻¹ * Dart.flip K) d with hd₀
  set d₁ := (S.rot⁻¹ * Dart.flip K) d₀ with hd₁
  have s₁ : (S.rot⁻¹ * Dart.flip K) d₁ = d := next_next_next S hface
  have hface₀ : S.face d₀ = Sum.inl t :=
    ((S.face_eq_iff d d₀).2 ⟨1, by rw [zpow_one]⟩).symm.trans hface
  have e₀ : d₀.1 = (d.1.2, d₀.1.2) := Prod.ext (next_dart_fst S d) rfl
  have e₁ : d₁.1 = (d₀.1.2, q) := Prod.ext (next_dart_fst S d₀) (by
    rw [← next_dart_fst S d₁, s₁, hd])
  have hx : q ≠ d.1.2 := hd ▸ d.2.1
  have hu : q ≠ d₀.1.2 := fun h => d₁.2.1 (by rw [e₁]; exact h.symm)
  have hux : d₀.1.2 ≠ d.1.2 := fun h => d₀.2.1 (by rw [e₀]; exact h.symm)
  have ex := starObj_map (C := C) hf q (g.1 (f d.1.2)) d.1.2
  have ex' := starObj_map (C := C) hf q (g'.1 (f d.1.2)) d.1.2
  have eu := starObj_map (C := C) hf q (g.1 (f d₀.1.2)) d₀.1.2
  have eu' := starObj_map (C := C) hf q (g'.1 (f d₀.1.2)) d₀.1.2
  have hd₀q : ¬((Dart.edge d₀).1.1 = q ∨ (Dart.edge d₀).1.2 = q) := by
    have h₀ : d₀.1.1 = d.1.2 := next_dart_fst S d
    by_cases hlt : d₀.1.1 < d₀.1.2
    · rw [show Dart.edge d₀ = ⟨d₀.1, hlt, d₀.2.2⟩ from dif_pos hlt]
      rintro (h | h)
      exacts [hx (h.symm.trans h₀), hu h.symm]
    · rw [show Dart.edge d₀ = ⟨d₀.swap.1, lt_of_le_of_ne (not_lt.1 hlt) d₀.2.1.symm,
        d₀.swap.2.2⟩ from dif_neg hlt]
      rintro (h | h)
      exacts [hu h.symm, hx (h.symm.trans h₀)]
  rw [triangleEntry_loopAt k S q κ y.1 y'.1 (fun a b => readLabels k x0 (f a) (f b))
    (fun a b c => readStates k x0 (f a) (f b) (f c)) Y (hy.labels_eq hf) (hy'.labels_eq hf)
    hu hx hux e₀ e₁ (Prod.ext hd rfl) rfl s₁ hface₀ β γ
    (hloop d₁ d₀.1.2 e₁ h₂ eu eu') (hloop d.swap d.1.2 (Prod.ext rfl hd) h₁ ex ex')
    (fun hH hT e => legMap_offLoop S.orientation (loopAt q κ) β γ
      (congrArg (fun c : SimpleClass C => c.out) (hoff _ hd₀q).1) (hoff _ hd₀q).2.1
      (hoff _ hd₀q).2.2 hH hT e)]
  refine (starCoeff_eq_comap k (f q) κ (readLabels k x0) (readStates k x0) hf q rfl
    (s ⟨_, h₁⟩) (s ⟨_, h₂⟩) _ _ ex ex' eu eu').trans ?_
  have hne : ∀ {a b : Fin n}, a ≠ b → f a ≠ f b := fun h => hf.injective.ne h
  have hset : ({f t.1.1, f t.1.2.1, f t.1.2.2} : Set (Fin m)) = {f q, f d₀.1.2, f d.1.2} := by
    have h : ((({d.1.1, d.1.2, d₀.1.2} : Finset (Fin n))) : Set (Fin n)) =
        (({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) : Set (Fin n)) :=
      congrArg _ (fanVertices S hface)
    rw [hd] at h
    push_cast at h
    have h' := congrArg (f '' ·) h
    simp only [Set.image_insert_eq, Set.image_singleton] at h'
    exact h'.symm.trans (congrArg (insert (f q)) (Set.pair_comm _ _))
  have hst : ∀ {z : LabelledState k C K}
      {h : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C)},
      ReadsEnd k (f q) f x0 z h → stateIndex k z.1 t (z.2 t) = h.2 s(f d₀.1.2, f d.1.2) :=
    fun {z h} hz => (hz.2 t).symm.trans
      (starStates_eq k (f q) _ (hne hu) (hne hx) (hne hux) (hf t.2.1) (hf t.2.2.1) hset h.2)
  refine Eq.trans ?_ (dif_pos ⟨h₁, h₂⟩).symm
  rw [starConjugation_coeff, ← hst hy, ← hst hy']

include hf in
open Classical in
/-- **The entry of a loop along the fan of its vertex**: a sum over the members of the link at
the ends of the edges at `q`, weighted by the coefficients of the darts of the fan, of maps on
the 2-cells of the circles by morphisms that absorb the loop. -/
theorem exists_fanEntries (Y : ι → Center C) (hp : f q = p) (hy : ReadsEnd k p f x0 y g)
    (hy' : ReadsEnd k p f x0 y' g')
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (hA : ∀ u, u ∈ A ↔ ∃ d : K.Dart, d.1.1 = q ∧ f d.1.2 = u) {DD : Finset (Fin m × Fin m)}
    (hDD : ∀ a b, (a, b) ∈ DD ↔ ∃ d : K.Dart, (∃ t, S.face d = Sum.inl t) ∧ d.1.1 = q ∧
      f d.1.2 = a ∧ f ((S.rot⁻¹ * Dart.flip K) d).1.2 = b)
    (hR : ∀ t ∈ R, Function.Injective ![p, corners t 0, corners t 1, corners t 2]) :
    ∃ Φ : (∀ u : A, StarIdx k p κ u (g.1 u) (g'.1 u)) →
        (S.discsSpace k Y y.1 →ₗ[k] S.discsSpace k Y y'.1),
      extractAt k S Y y' ∘ₗ loopOperator k S.toMap S.orientation S.base (S.colours Y) r
          (loopAt q κ) ∘ₗ insertAt k S Y y =
        (∏ u ∈ A, r.1 (g.1 u) * r.1 (g'.1 u)) • ∑ s : ∀ u : A, StarIdx k p κ u (g.1 u) (g'.1 u),
          (∏ d ∈ DD, (starConjugation k p κ (readLabels k x0) (readStates k x0) corners R
            hR).dartCoeff g g' s d) • Φ s ∧
      ∀ s, ∃ (β : ∀ e, loopColour S.orientation (loopAt q κ) (fun e => (y.1 e).out) e ⟶
          (y'.1 e).out)
        (γ : ∀ e, (y'.1 e).out ⟶
          loopColour S.orientation (loopAt q κ) (fun e => (y.1 e).out) e),
        Φ s = PiTensorProduct.map (fun j => dressedFace k S.toMap S.orientation S.base.1
          (S.colours Y) (loopAt q κ) β γ (Sum.inr j)) ∧
        (∀ e : K.OrdEdge, ¬(e.1.1 = q ∨ e.1.2 = q) →
          β e = offLoopHom S.orientation (loopAt q κ) (fun e => (y.1 e).out)
            (fun e => (y'.1 e).out) e ∧
          γ e = offLoopInv S.orientation (loopAt q κ) (fun e => (y.1 e).out)
            (fun e => (y'.1 e).out) e) ∧
        ∀ (d : K.Dart) (x : Fin n), d.1 = (x, q) → ∀ (hx : f x ∈ A)
          (ex : starObj p (f x) (g.1 (f x)) = starObj q x (g.1 (f x)))
          (ex' : starObj p (f x) (g'.1 (f x)) = starObj q x (g'.1 (f x))),
          IsLoopPair S q κ y.1 y'.1 β γ (d := d) (d' := d.swap)
            (eqToHom ex.symm ▷ κ ≫ starInj k p κ _ _ _ (s ⟨f x, hx⟩) ≫ eqToHom ex')
            (eqToHom ex'.symm ≫ starProj k p κ _ _ _ (s ⟨f x, hx⟩) ≫ eqToHom ex ▷ κ) := by
  subst hp
  let Eq := {e : K.OrdEdge // e.1.1 = q ∨ e.1.2 = q}
  choose D hD hDu using fun e : Eq => existsUnique_dart_to q e.2
  have hmem : ∀ e : Eq, f (D e).1.1 ∈ A := fun e => (hA _).2 ⟨(D e).swap, (hD e).1, rfl⟩
  have hD' : ∀ d : K.Dart, d.1.2 = q → ∃ e : Eq, D e = d := fun d hd => by
    have he : (Dart.edge d).1.1 = q ∨ (Dart.edge d).1.2 = q := by
      by_cases h : d.1.1 < d.1.2
      · rw [show Dart.edge d = ⟨d.1, h, d.2.2⟩ from dif_pos h]
        exact Or.inr hd
      · rw [show Dart.edge d = ⟨d.swap.1, lt_of_le_of_ne (not_lt.1 h) d.2.1.symm, d.swap.2.2⟩
          from dif_neg h]
        exact Or.inl hd
    exact ⟨⟨_, he⟩, (hDu ⟨_, he⟩ d ⟨hd, rfl⟩).symm⟩
  let φ : Eq ≃ A := Equiv.ofBijective (fun e => ⟨f (D e).1.1, hmem e⟩) ⟨fun e e' h => by
    have h' : D e = D e' := Subtype.ext (Prod.ext (hf.injective (congrArg Subtype.val h))
      ((hD e).1.trans (hD e').1.symm))
    exact Subtype.ext ((hD e).2.symm.trans ((congrArg Dart.edge h').trans (hD e').2)), fun u => by
    obtain ⟨d, hd, hu⟩ := (hA _).1 u.2
    obtain ⟨e, he⟩ := hD' d.swap hd
    exact ⟨e, Subtype.ext ((congrArg (fun d : K.Dart => f d.1.1) he).trans hu)⟩⟩
  have hcol : ∀ {z : LabelledState k C K}
      {h : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C)},
      ReadsEnd k (f q) f x0 z h → ∀ e : Eq, z.1 e.1 = h.1 (f (D e).1.1) :=
    fun hz e => (congrArg _ (hD e).2.symm).trans (hz.colour_edge hf (hD e).1)
  choose b b' hb hpair using fun e : Eq =>
    exists_carriedPair (k := k) S hf κ (hD e).1 (hD e).2 (hcol hy e) (hcol hy' e)
  let βs := fun s : ∀ u : A, StarIdx k (f q) κ u (g.1 u) (g'.1 u) =>
    extendHom S (loopAt q κ) y.1 y'.1 q b fun e => s (φ e)
  let γs := fun s : ∀ u : A, StarIdx k (f q) κ u (g.1 u) (g'.1 u) =>
    extendInv S (loopAt q κ) y.1 y'.1 q b' fun e => s (φ e)
  have hloop : ∀ s (d : K.Dart) (x : Fin n), d.1 = (x, q) → ∀ (hx : f x ∈ A)
      (ex : starObj (f q) (f x) (g.1 (f x)) = starObj q x (g.1 (f x)))
      (ex' : starObj (f q) (f x) (g'.1 (f x)) = starObj q x (g'.1 (f x))),
      IsLoopPair S q κ y.1 y'.1 (βs s) (γs s) (d := d) (d' := d.swap)
        (eqToHom ex.symm ▷ κ ≫ starInj k (f q) κ _ _ _ (s ⟨f x, hx⟩) ≫ eqToHom ex')
        (eqToHom ex'.symm ≫ starProj k (f q) κ _ _ _ (s ⟨f x, hx⟩) ≫ eqToHom ex ▷ κ) := by
    intro s d x hd hx ex ex'
    obtain ⟨e, rfl⟩ := hD' d (congrArg Prod.snd hd)
    obtain rfl : (D e).1.1 = x := congrArg Prod.fst hd
    exact hpair e (s (φ e)) _ _ (dif_pos e.2) (dif_pos e.2) ex ex'
  have heq : ∀ e : K.OrdEdge, ¬(e.1.1 = q ∨ e.1.2 = q) → y.1 e = y'.1 e := by
    intro e he
    simp only [not_or] at he
    rw [hy.labels_eq hf, hy'.labels_eq hf, starLabels_off q _ (Ne.symm he.1) (Ne.symm he.2),
      starLabels_off q _ (Ne.symm he.1) (Ne.symm he.2)]
  have hst : ∀ t : K.OrdTriangle, ¬(t.1.1 = q ∨ t.1.2.1 = q ∨ t.1.2.2 = q) →
      (y.2 t : ℕ) = y'.2 t := by
    intro t ht
    simp only [not_or] at ht
    have hne : ∀ {a : Fin n}, ¬a = q → f q ≠ f a := fun h => hf.injective.ne (Ne.symm h)
    have h0 : stateIndex k y.1 t (y.2 t) = stateIndex k y'.1 t (y'.2 t) := by
      rw [← hy.2 t, ← hy'.2 t, starStates_off k _ _ (hne ht.1) (hne ht.2.1) (hne ht.2.2) rfl,
        starStates_off k _ _ (hne ht.1) (hne ht.2.1) (hne ht.2.2) rfl]
    exact congrArg (fun i : StateIndex k C => (i.2.2.2 : ℕ)) h0
  have : Finite K.OrdTriangle := Subtype.finite
  have : Finite K.OrdEdge := Subtype.finite
  let _ := Fintype.ofFinite K.OrdTriangle
  let _ := Fintype.ofFinite K.OrdEdge
  refine ⟨fun s => PiTensorProduct.map fun j => dressedFace k S.toMap S.orientation S.base.1
    (S.colours Y) (loopAt q κ) (βs s) (γs s) (Sum.inr j), ?_, fun s => ⟨βs s, γs s, rfl,
      fun e he => ⟨dif_neg he, dif_neg he⟩, hloop s⟩⟩
  refine (stateExtract_loopOperator_stateInsert_off k S Y (loopAt q κ) y.1 y'.1 r q
    (fun x hx => loopAt_of_ne hx κ) y.2 y'.2 b b' hb).trans ((if_pos ⟨heq, hst⟩).trans ?_)
  refine congrArg₂ (· • ·) ?_ ?_
  · rw [← Finset.prod_coe_sort A]
    exact Fintype.prod_equiv φ _ _ fun e => by rw [hcol hy e, hcol hy' e]; rfl
  let ψ : (∀ u : A, StarIdx k (f q) κ u (g.1 u) (g'.1 u)) ≃
      ∀ e : Eq, StarIdx k (f q) κ (φ e) (g.1 (φ e)) (g'.1 (φ e)) :=
    (Equiv.piCongrLeft (fun u : A => StarIdx k (f q) κ u (g.1 u) (g'.1 u)) φ).symm
  refine (Equiv.sum_comp ψ _).symm.trans (Finset.sum_congr rfl fun s _ => ?_)
  refine congrArg₂ (· • ·) ?_ rfl
  -- the triangles at the vertex and the darts of the fan
  have hq : ∀ t : {t : K.OrdTriangle // t.1.1 = q ∨ t.1.2.1 = q ∨ t.1.2.2 = q},
      q ∈ ({t.1.1.1, t.1.1.2.1, t.1.1.2.2} : Finset (Fin n)) := fun t => by
    simpa [eq_comm] using t.2
  choose δ hδ hδt using fun t => exists_fanDart S _ (hq t)
  have hpairs : ∀ t, (f (δ t).1.2, f ((S.rot⁻¹ * Dart.flip K) (δ t)).1.2) ∈ DD := fun t =>
    (hDD _ _).2 ⟨δ t, ⟨_, hδt t⟩, hδ t, rfl, rfl⟩
  refine Finset.prod_bij (fun t _ => (f (δ t).1.2, f ((S.rot⁻¹ * Dart.flip K) (δ t)).1.2))
    (fun t _ => hpairs t) (fun t _ t' _ h => ?_) (fun ab hab => ?_) fun t _ => ?_
  · have h' : δ t = δ t' := Subtype.ext (Prod.ext ((hδ t).trans (hδ t').symm)
      (hf.injective (congrArg Prod.fst h)))
    exact Subtype.ext (Sum.inl_injective ((hδt t).symm.trans ((congrArg S.face h').trans (hδt t'))))
  · obtain ⟨d, ⟨t, ht⟩, hd, ha, hb⟩ := (hDD _ _).1 hab
    have htq : t.1.1 = q ∨ t.1.2.1 = q ∨ t.1.2.2 = q := by
      have : q ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) := by
        rw [← fanVertices S ht, ← hd]
        simp
      simpa [eq_comm] using this
    refine ⟨⟨t, htq⟩, Finset.mem_univ _, ?_⟩
    rw [fanDart_unique S (hδt ⟨t, htq⟩) ht ((hδ _).trans hd.symm)]
    exact Prod.ext ha hb
  · exact triangleEntry_eq_dartCoeff S hf κ Y hy hy' hR s (βs s) (γs s)
      (fun e he => ⟨heq e he, dif_neg he, dif_neg he⟩) (hloop s) (hδ t) (hδt t)
      ((hA _).2 ⟨δ t, hδ t, rfl⟩)
      ((hA _).2 ⟨((S.rot⁻¹ * Dart.flip K) ((S.rot⁻¹ * Dart.flip K) (δ t))).swap,
        ((next_dart_fst S _).symm.trans
          (congrArg (fun d : K.Dart => d.1.1) (next_next_next S (hδt t)))).trans (hδ t),
        congrArg f (next_dart_fst S _)⟩)

end ShortProofs.TuraevViroExtended
