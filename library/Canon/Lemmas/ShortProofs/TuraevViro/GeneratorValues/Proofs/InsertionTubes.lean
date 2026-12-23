/-
The bands and tubes of two inserted circles along joined spines.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.InsertionReadsTwo
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineBand

/-!
# Two inserted circles along joined spines

A surface with two circles to be banded is the union of three parts with spines that meet these
circles at their marks.  The banded pair and the whole have the joined spines.  A band along them
is a band on the tube between two parts, with the edges of the spines off the circles and that of
the tube; its darts and discs are those of the parts with the same vertices.

## Main results

* `exists_tubes_insertion_two`: **the two tubes.**
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open ShortProofs.TuraevViro (IsDisjointUnion)
open ShortProofs.TuraevViroExtended.Pieces
open _root_.TuraevViro _root_.TuraevViro.Excision _root_.TuraevViro.Surfaces
open PreAbstractSimplicialComplex Function
open scoped TensorProduct

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Labels

variable {n n₁ n₂ : ℕ} {ι ι₁ ι₂ X : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {T : DiscClosure K P v}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {U₁ : DiscClosure K₁ P₁ v₁} {K₂ : PreAbstractSimplicialComplex (Fin n₂)}
  {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂} {U₂ : DiscClosure K₂ P₂ v₂}

/-- The vertices of the darts of a tube between two surfaces. -/
private def tubeLabel (e₁ : Fin n₁ → X) (e₂ : Fin n₂ → X) (q : X × X) :
    (K₁.Dart ⊕ K₂.Dart) ⊕ Bool → X × X :=
  Sum.elim (Sum.elim (fun x => (e₁ x.1.1, e₁ x.1.2)) fun x => (e₂ x.1.1, e₂ x.1.2))
    fun e => bif e then q.swap else q

variable {f : Fin n → X} {e₁ : Fin n₁ → X} {e₂ : Fin n₂ → X} {q : X × X}

/-- The other end of a dart of the tube has the vertices in the other order. -/
private theorem tubeLabel_flip (z : (K₁.Dart ⊕ K₂.Dart) ⊕ Bool) :
    tubeLabel e₁ e₂ q (Sum.map (Sum.map U₁.toMap.flip U₂.toMap.flip) not z) =
      (tubeLabel e₁ e₂ q z).swap := by
  rcases z with (z | z) | (_ | _) <;> rfl

/-- Darts with the same vertices as darts of the tube are reversed with them. -/
private theorem flip_eq_of_label (hf : Function.Injective f) {Rm : Type} {j : Rm → K.Dart}
    {j' : Rm → (K₁.Dart ⊕ K₂.Dart) ⊕ Bool}
    (hl : ∀ x, Prod.map f f (j x).1 = tubeLabel e₁ e₂ q (j' x)) {x y : Rm}
    (e : Sum.map (Sum.map U₁.toMap.flip U₂.toMap.flip) not (j' x) = j' y) :
    T.toMap.flip (j x) = j y :=
  Subtype.ext ((hf.prodMap hf) ((congrArg Prod.swap (hl x)).trans
    ((tubeLabel_flip (U₁ := U₁) (U₂ := U₂) _).symm.trans
      ((congrArg (tubeLabel e₁ e₂ q) e).trans (hl y).symm))))

variable {Rm κ : Type} {S : BandShape C Rm κ} {Y : ι → Center C} {Y₁ : ι₁ → Center C}
  {Y₂ : ι₂ → Center C} {Γ : Set K.OrdEdge} {Γ' : Set ((K₁.OrdEdge ⊕ K₂.OrdEdge) ⊕ PUnit.{1})}
  {j : Rm → K.Dart} {disc : κ → K.OrdTriangle ⊕ ι} {a₁ : ι₁} {b₂ : ι₂}
  {j' : Rm → (K₁.Dart ⊕ K₂.Dart) ⊕ Bool}
  {disc' : κ → {g : (K₁.OrdTriangle ⊕ ι₁) ⊕ (K₂.OrdTriangle ⊕ ι₂) // g ≠ Sum.inr (Sum.inr b₂)}}
  (h : IsBandIn S T.toMap T.orientation T.base (T.colours Y) Γ j disc)
  (h' : IsBandIn S (tubeMap (sumMap U₁.toMap U₂.toMap) ⟨sumBase U₁.base.1 U₂.base.1,
      face_sumBase U₁.base.2 U₂.base.2⟩ (Sum.inl_ne_inr (a := Sum.inr a₁) (b := Sum.inr b₂)))
    (tubeOrientation _ (sumOrientation U₁.orientation U₂.orientation) Sum.inl_ne_inr)
    (tubeBase _ _ Sum.inl_ne_inr)
    (tubeColours (Sum.inl (Sum.inr a₁)) (Sum.inr (Sum.inr b₂))
      (Sum.elim (U₁.colours Y₁) (U₂.colours Y₂))) Γ' j' disc')

omit [IsAlgClosed k] [Preadditive C] [RigidCategory C] [PivotalCategoryB C] in
include h in
/-- A band with a disc has a side. -/
private theorem nonempty_of_disc (i : κ) : Nonempty Rm := by
  have hh := congrArg List.head? (h.side_eq i)
  rw [List.head?_map, head?_walk] at hh
  obtain ⟨x, -, -⟩ := Option.map_eq_some_iff.1 hh
  exact ⟨x⟩

omit [IsAlgClosed k] [Preadditive C] [RigidCategory C] [PivotalCategoryB C] in
include h h' in
/-- Bands of one shape with the same vertices at their sides have them at their discs. -/
private theorem base_label (hl : ∀ x, Prod.map f f (j x).1 = tubeLabel e₁ e₂ q (j' x)) (i : κ) :
    ∃ u, disc i = Sum.inr u ∧
      f (v u) = (tubeLabel e₁ e₂ q (Sum.inl (sumBase U₁.base.1 U₂.base.1 (disc' i).1))).1 := by
  obtain ⟨t | u, hu⟩ : ∃ g, disc i = g := ⟨_, rfl⟩
  · have := h.colour_eq i
    rw [hu] at this
    cases this
  refine ⟨u, hu, ?_⟩
  have hh := congrArg List.head? (h.side_eq i)
  have hh' := congrArg List.head? (h'.side_eq i)
  rw [List.head?_map, head?_walk] at hh hh'
  obtain ⟨x, hx, ex⟩ := Option.map_eq_some_iff.1 hh
  obtain ⟨y, hy, ey⟩ := Option.map_eq_some_iff.1 hh'
  obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
  have hb : T.base.1 (disc i) = T.discBase u := by rw [hu]; rfl
  rw [← T.vert_discBase u, ← hb, ← ex]
  exact (congrArg Prod.snd (hl x)).trans
    ((congrArg Prod.fst (tubeLabel_flip (U₁ := U₁) (U₂ := U₂) (j' x))).symm.trans
      (congrArg (fun z => (tubeLabel e₁ e₂ q z).1) ey))

omit [IsAlgClosed k] [Preadditive C] [RigidCategory C] [PivotalCategoryB C] in
include h h' in
/-- The mark of a disc of the first part on the tube. -/
private theorem mark_left (hl : ∀ x, Prod.map f f (j x).1 = tubeLabel e₁ e₂ q (j' x)) {i : κ}
    {e : ι₁} (he : (disc' i).1 = Sum.inl (Sum.inr e)) :
    ∃ u, disc i = Sum.inr u ∧ f (v u) = e₁ (v₁ e) := by
  obtain ⟨u, hu, hv⟩ := base_label h h' hl i
  rw [he] at hv
  exact ⟨u, hu, hv.trans (congrArg e₁ (U₁.vert_discBase e))⟩

omit [IsAlgClosed k] [Preadditive C] [RigidCategory C] [PivotalCategoryB C] in
include h h' in
/-- The mark of a disc of the second part on the tube. -/
private theorem mark_right (hl : ∀ x, Prod.map f f (j x).1 = tubeLabel e₁ e₂ q (j' x)) {i : κ}
    {e : ι₂} (he : (disc' i).1 = Sum.inr (Sum.inr e)) :
    ∃ u, disc i = Sum.inr u ∧ f (v u) = e₂ (v₂ e) := by
  obtain ⟨u, hu, hv⟩ := base_label h h' hl i
  rw [he] at hv
  exact ⟨u, hu, hv.trans (congrArg e₂ (U₂.vert_discBase e))⟩

omit [IsAlgClosed k] [Preadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- Discs with one mark are one disc. -/
private theorem eq_of_marked_eq (S : DiscClosure K P v) {u u' : ι} (e : v u = v u') : u = u' :=
  Sum.inr_injective ((S.face_discBase u).symm.trans ((congrArg S.toMap.face
    (S.disc_vertex_inj _ _ u u' (S.face_discBase u) (S.face_discBase u')
      ((S.vert_discBase u).trans (e.trans (S.vert_discBase u').symm)))).trans
        (S.face_discBase u')))

omit [IsAlgClosed k] [Preadditive C] [RigidCategory C] [PivotalCategoryB C] in
include h h' in
/-- A disc with the mark of a disc of the second part is that disc. -/
private theorem disc_eq_of_mark (hl : ∀ x, Prod.map f f (j x).1 = tubeLabel e₁ e₂ q (j' x))
    (he₂ : Function.Injective e₂) (hd : ∀ x y, e₁ x ≠ e₂ y) {i : κ} {u : ι}
    (hu : disc i = Sum.inr u) {e : ι₂} (he : f (v u) = e₂ (v₂ e)) :
    (disc' i).1 = Sum.inr (Sum.inr e) := by
  have hc := h'.colour_eq i
  have hne : (disc' i).1 ≠ Sum.inl (Sum.inr a₁) := fun e' => by
    simp [tubeColours_of_eq _ e'] at hc
  rw [tubeColours_of_ne _ hne] at hc
  rcases hx : (disc' i).1 with (t | e') | (t | e')
  · rw [hx] at hc; cases hc
  · obtain ⟨u', hu', hv⟩ := mark_left h h' hl hx
    obtain rfl : u = u' := Sum.inr_injective (hu.symm.trans hu')
    exact absurd (hv.symm.trans he) (hd _ _)
  · rw [hx] at hc; cases hc
  · obtain ⟨u', hu', hv⟩ := mark_right h h' hl hx
    obtain rfl : u = u' := Sum.inr_injective (hu.symm.trans hu')
    rw [eq_of_marked_eq U₂ (he₂ (he.symm.trans hv))]

end Labels

variable (r : {r : TensorCat.SimpleClass C → k //
    ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {n na nb n₃ nW N : ℕ} {J ι ιa ιb ι₃ ιW : Type} [DecidableEq J] [Fintype J]
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)} {gA gR : Fin N → Fin n}
  {col : Fin N → J} {nxt : Equiv.Perm (Fin N)} (hI : IsBanded K P K₀ P₀ gA gR col nxt)
  {v : ι → Fin n} {mk : J → Fin N} (hmk : ∀ j, col (mk j) = j) (T : DiscClosure K P v)
  (U : DiscClosure (bandComplex K K₀ gA gR col ∅) (bandOrientation K P K₀ gA gR col ∅)
    (bandMarked v gA gR mk ∅))
  (sh : J → LadderShape) (o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N))
  (hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
    (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j))
  {KW : PreAbstractSimplicialComplex (Fin nW)} {PW : Set (Fin 3 → Fin nW)} {vW : ιW → Fin nW}
  {Ka : PreAbstractSimplicialComplex (Fin na)} {Pa : Set (Fin 3 → Fin na)} {va : ιa → Fin na}
  {Kb : PreAbstractSimplicialComplex (Fin nb)} {Pb : Set (Fin 3 → Fin nb)} {vb : ιb → Fin nb}
  {K₃ : PreAbstractSimplicialComplex (Fin n₃)} {P₃ : Set (Fin 3 → Fin n₃)} {v₃ : ι₃ → Fin n₃}
  {W : DiscClosure KW PW vW} {Ua : DiscClosure Ka Pa va} {Ub : DiscClosure Kb Pb vb}
  {U₃ : DiscClosure K₃ P₃ v₃} {a : Fin na → Fin nW} {b : Fin nb → Fin nW}
  {iW : Fin nW → Fin n} {i₃ : Fin n₃ → Fin n} {pa : ιa → ιW} {pb : ιb → ιW}
  {jW : ιW → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
  {j₃ : ι₃ → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
  (Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C)
  (π : ∀ j : J, Y (rimDisc j false) ⊗ Y (rimDisc j true) ⟶ 𝟙_ (Center C))
  {Γa : Set Ka.OrdEdge} {Γb : Set Kb.OrdEdge} {Γ₃ : Set K₃.OrdEdge}

open Classical in
/-- **The two tubes**: along the joined spines, a band of the banded pair is a band on the tube
between the first and the third part, and a band of the banded surface one on the tube between the
second part and the banded pair. -/
theorem exists_tubes_insertion_two [Finite ι] [Fintype ιa] [Fintype ιb] [Fintype ι₃]
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hU : IsDisjointUnion U W U₃ iW i₃ jW j₃) (hW : IsDisjointUnion W Ua Ub a b pa pb)
    {jA jB : J} (hne : jA ≠ jB) (hall : ∀ j, j = jA ∨ j = jB) {aA : ιa} {bB : ιb} {cA cB : ι₃}
    (haA : jW (pa aA) = rimDisc jA true) (hbB : jW (pb bB) = rimDisc jB true)
    (hcA : j₃ cA = rimDisc jA false) (hcB : j₃ cB = rimDisc jB false)
    (hrim : ∀ u, col u = jA → gA u ∈ Set.range (iW ∘ a) ∧ gR u ∈ Set.range i₃)
    (Ha : IsHangingCircle Ua.toMap Γa (Sum.inr aA) (va aA))
    (Hb : IsHangingCircle Ub.toMap Γb (Sum.inr bB) (vb bB))
    (HA : IsHangingCircle U₃.toMap Γ₃ (Sum.inr cA) (v₃ cA))
    (HB : IsHangingCircle U₃.toMap Γ₃ (Sum.inr cB) (v₃ cB))
    (hfa : IsFullSpine Ua.toMap (Set.range Sum.inl) Γa)
    (hfb : IsFullSpine Ub.toMap (Set.range Sum.inl) Γb)
    (hf₃ : IsFullSpine U₃.toMap (Set.range Sum.inl) Γ₃)
    (hsa : IsSphereSpine Ua.toMap (Set.range Sum.inl) Γa)
    (hsb : IsSphereSpine Ub.toMap (Set.range Sum.inl) Γb)
    (hs₃ : IsSphereSpine U₃.toMap (Set.range Sum.inl) Γ₃) :
    ∃ (n₁ : ℕ) (ι₁ : Type) (_ : Fintype ι₁) (K₁ : PreAbstractSimplicialComplex (Fin n₁))
      (P₁ : Set (Fin 3 → Fin n₁)) (v₁ : ι₁ → Fin n₁) (T₁ : DiscClosure K₁ P₁ v₁)
      (i : Fin n₁ → Fin n) (c : ι₁) (Y₁ : ι₁ → Center C) (hY : Y₁ c = Y (rimDisc jB false))
      (L : TensorProduct k (Ua.space k (Y ∘ jW ∘ pa)) (U₃.space k (Y ∘ j₃)) →ₗ[k] T₁.space k Y₁)
      (Γ₁ : Set K₁.OrdEdge) (Γ : Set K.OrdEdge),
      IsJoinedSpine T₁ Γ₁ i Ua Γa aA (iW ∘ a) U₃ Γ₃ cA i₃ ∧
      IsJoinedSpine T Γ id Ub Γb bB (iW ∘ b) T₁ Γ₁ c i ∧
      i (v₁ c) = i₃ (v₃ cB) ∧
      (∀ x, T₁.toMap.face x = Sum.inr c →
        ∃ z, U₃.toMap.face z = Sum.inr cB ∧ Prod.map i i x.1 = Prod.map i₃ i₃ z.1) ∧
      (∀ x z, U₃.toMap.face z = Sum.inr cB → Prod.map i i x.1 = Prod.map i₃ i₃ z.1 →
        T₁.toMap.face x = Sum.inr c) ∧
      (∀ xa ∈ LinearMap.range (Ua.projector k (Y ∘ jW ∘ pa) r),
        ∀ x₃ ∈ LinearMap.range (U₃.projector k (Y ∘ j₃) r),
          L (xa ⊗ₜ x₃) ∈ LinearMap.range (T₁.projector k Y₁ r)) ∧
      (∃ (Rm₁ : Type) (_ : Finite Rm₁) (S₁ : BandShape C Rm₁ ι₁) (jT : Rm₁ → K₁.Dart)
        (hT : IsBandIn S₁ T₁.toMap T₁.orientation T₁.base (T₁.colours Y₁) Γ₁ jT
          fun e => Sum.inr e)
        (hsT : hT.cutRim.IsCutSphere k C T₁.orientation T₁.base)
        (ΓA : Set ((Ka.OrdEdge ⊕ K₃.OrdEdge) ⊕ PUnit.{1}))
        (jA' : Rm₁ → (Ka.Dart ⊕ K₃.Dart) ⊕ Bool)
        (discA : ι₁ → {g : (Ka.OrdTriangle ⊕ ιa) ⊕ (K₃.OrdTriangle ⊕ ι₃) //
          g ≠ Sum.inr (Sum.inr cA)})
        (hA : IsBandIn S₁ (tubeMap (sumMap Ua.toMap U₃.toMap) ⟨sumBase Ua.base.1 U₃.base.1,
            face_sumBase Ua.base.2 U₃.base.2⟩
            (Sum.inl_ne_inr (a := Sum.inr aA) (b := Sum.inr cA)))
          (tubeOrientation _ (sumOrientation Ua.orientation U₃.orientation) Sum.inl_ne_inr)
          (tubeBase _ _ Sum.inl_ne_inr)
          (tubeColours (Sum.inl (Sum.inr aA)) (Sum.inr (Sum.inr cA))
            (Sum.elim (Ua.colours (Y ∘ jW ∘ pa)) (U₃.colours (Y ∘ j₃)))) ΓA jA' discA)
        (hsA : hA.cutRim.IsCutSphere k C _ _),
        (∀ d, Sum.inl (Sum.inl (Ua.toMap.edge d)) ∈ ΓA ↔ Ua.toMap.edge d ∈ Γa ∧
          ¬(Ua.toMap.face d = Sum.inr aA ∨ Ua.toMap.face (Ua.toMap.flip d) = Sum.inr aA)) ∧
        (∀ d, Sum.inl (Sum.inr (U₃.toMap.edge d)) ∈ ΓA ↔ U₃.toMap.edge d ∈ Γ₃ ∧
          ¬(U₃.toMap.face d = Sum.inr cA ∨ U₃.toMap.face (U₃.toMap.flip d) = Sum.inr cA)) ∧
        Sum.inr PUnit.unit ∈ ΓA ∧
        (∀ x y, Sum.map (Sum.map Ua.toMap.flip U₃.toMap.flip) not (jA' x) = jA' y →
          T₁.toMap.flip (jT x) = jT y) ∧
        (∀ x z, jA' x = Sum.inl (Sum.inr z) → Prod.map i i (jT x).1 = Prod.map i₃ i₃ z.1) ∧
        (discA c).1 = Sum.inr (Sum.inr cB) ∧
        (∀ e e', (discA e).1 = Sum.inl (Sum.inr e') → i (v₁ e) = iW (a (va e'))) ∧
        (∀ e e', (discA e).1 = Sum.inr (Sum.inr e') → i (v₁ e) = i₃ (v₃ e')) ∧
        ∀ g θ w (xa : Ua.space k (Y ∘ jW ∘ pa)) (x₃ : U₃.space k (Y ∘ j₃)),
          hT.bandFunctional hsT g θ r.1 w (L (xa ⊗ₜ x₃)) =
            hA.bandNet hsA g θ r w
              (tubeNet (sumOrientation Ua.orientation U₃.orientation) Sum.inl_ne_inr
                (Sum.elim (Ua.colours (Y ∘ jW ∘ pa)) (U₃.colours (Y ∘ j₃))) k
                rfl rfl (castPairing (congrArg Y haA) (congrArg Y hcA) (π jA)) r
                (netUnion (isUnion_sumMap Ua.orientation U₃.orientation Ua.base.1 U₃.base.1)
                  (Y := leftDualColours (Sum.elim (Ua.colours (Y ∘ jW ∘ pa))
                    (U₃.colours (Y ∘ j₃))))
                  (fun _ => rfl) (fun _ => rfl) k
                  (stateNetEquiv k Ua.toMap Ua.orientation Ua.base
                    (Ua.colours (Y ∘ jW ∘ pa)) r xa)
                  (stateNetEquiv k U₃.toMap U₃.orientation U₃.base
                    (U₃.colours (Y ∘ j₃)) r x₃)))) ∧
      ∀ {Rm : Type} [Finite Rm] {κ : Type} [Fintype κ] {S : BandShape C Rm κ}
        {jT : Rm → K.Dart} {disc : κ → K.OrdTriangle ⊕ ι}
        (h : IsBandIn S T.toMap T.orientation T.base (T.colours (Y ∘ Sum.inl)) Γ jT disc)
        (hs : h.cutRim.IsCutSphere k C T.orientation T.base) (_ : κ),
        ∃ (Γ' : Set ((Kb.OrdEdge ⊕ K₁.OrdEdge) ⊕ PUnit.{1}))
          (j' : Rm → (Kb.Dart ⊕ K₁.Dart) ⊕ Bool)
          (disc' : κ → {g : (Kb.OrdTriangle ⊕ ιb) ⊕ (K₁.OrdTriangle ⊕ ι₁) //
            g ≠ Sum.inr (Sum.inr c)})
          (h' : IsBandIn S (tubeMap (sumMap Ub.toMap T₁.toMap) ⟨sumBase Ub.base.1 T₁.base.1,
              face_sumBase Ub.base.2 T₁.base.2⟩
              (Sum.inl_ne_inr (a := Sum.inr bB) (b := Sum.inr c)))
            (tubeOrientation _ (sumOrientation Ub.orientation T₁.orientation) Sum.inl_ne_inr)
            (tubeBase _ _ Sum.inl_ne_inr)
            (tubeColours (Sum.inl (Sum.inr bB)) (Sum.inr (Sum.inr c))
              (Sum.elim (Ub.colours (Y ∘ jW ∘ pb)) (T₁.colours Y₁))) Γ' j' disc')
          (hs' : h'.cutRim.IsCutSphere k C _ _),
          (∀ d, Sum.inl (Sum.inl (Ub.toMap.edge d)) ∈ Γ' ↔ Ub.toMap.edge d ∈ Γb ∧
            ¬(Ub.toMap.face d = Sum.inr bB ∨ Ub.toMap.face (Ub.toMap.flip d) = Sum.inr bB)) ∧
          (∀ d, Sum.inl (Sum.inr (T₁.toMap.edge d)) ∈ Γ' ↔ T₁.toMap.edge d ∈ Γ₁ ∧
            ¬(T₁.toMap.face d = Sum.inr c ∨ T₁.toMap.face (T₁.toMap.flip d) = Sum.inr c)) ∧
          Sum.inr PUnit.unit ∈ Γ' ∧
          (∀ x y, Sum.map (Sum.map Ub.toMap.flip T₁.toMap.flip) not (j' x) = j' y →
            T.toMap.flip (jT x) = jT y) ∧
          (∀ x z, j' x = Sum.inl (Sum.inr z) → (jT x).1 = Prod.map i i z.1) ∧
          (∀ e e' u, (disc' e).1 = Sum.inl (Sum.inr e') → v u = iW (b (vb e')) →
            disc e = Sum.inr u) ∧
          (∀ e e' u, (disc' e).1 = Sum.inr (Sum.inr e') → v u = i (v₁ e') →
            disc e = Sum.inr u) ∧
          ∀ g θ w (xa : Ua.space k (Y ∘ jW ∘ pa)) (xb : Ub.space k (Y ∘ jW ∘ pb))
            (x₃ : U₃.space k (Y ∘ j₃)),
            h.bandFunctional hs g θ r.1 w (hI.insertion k r hmk T U sh o hsh Y π
                (hU.spaceUnion k Y (hW.spaceUnion k (Y ∘ jW) (xa ⊗ₜ xb) ⊗ₜ x₃))) =
              h'.bandNet hs' g θ r w
                (tubeNet (sumOrientation Ub.orientation T₁.orientation) Sum.inl_ne_inr
                  (Sum.elim (Ub.colours (Y ∘ jW ∘ pb)) (T₁.colours Y₁)) k
                  rfl rfl (castPairing (congrArg Y hbB) hY (π jB)) r
                  (netUnion (isUnion_sumMap Ub.orientation T₁.orientation Ub.base.1 T₁.base.1)
                    (Y := leftDualColours (Sum.elim (Ub.colours (Y ∘ jW ∘ pb))
                      (T₁.colours Y₁)))
                    (fun _ => rfl) (fun _ => rfl) k
                    (stateNetEquiv k Ub.toMap Ub.orientation Ub.base
                      (Ub.colours (Y ∘ jW ∘ pb)) r xb)
                    (stateNetEquiv k T₁.toMap T₁.orientation T₁.base
                      (T₁.colours Y₁) r (L (xa ⊗ₜ x₃))))) := by
  obtain ⟨n₁, ι₁, K₁, P₁, v₁, T₁, i, t₁, t₂, c, hV, hc, ht₂, hm, hside, hface, L, hLr, hspine,
    houter, hinner⟩ :=
    exists_band_tube_insertion_two r hI hmk T U sh o hsh Y π hr hU hW hne hall haA hbB hcA hcB hrim
  obtain ⟨Γ₁, hΓ₁, hh⟩ := hspine Ha HA hfa hf₃ hsa hs₃
  have : Finite J := inferInstance
  have : Finite ι₁ := Finite.of_injective t₁ fun x y e =>
    Sum.inl_injective (hV.discs.1 (a₁ := Sum.inl x) (a₂ := Sum.inl y) e)
  have : Fintype ι₁ := Fintype.ofFinite _
  obtain ⟨Γ, hΓ⟩ := exists_joinedSpine_banded hI hmk T (S := (({jA} : Finset J) : Set J))
    (j₀ := jB) (by simpa using hne.symm)
    (Set.eq_univ_of_forall fun j => by rcases hall j with rfl | rfl <;> simp) (hsh jB) hV.symm
    (a₁ := bB) ((ht₂ bB).trans hbB) (b₂ := c) hc Hb (hh HB) hfb hΓ₁.isFullSpine hsb
    hΓ₁.isSphereSpine
  -- the marks of the circles
  have hmA : gA (mk jA) = iW (a (va aA)) := by
    have hp := marked_of_part hU.left (pa aA)
    rw [haA, marked_of_part hW.left aA] at hp
    exact hp
  have hmC : gR (mk jA) = i₃ (v₃ cA) := by
    have hp := marked_of_part hU.right cA
    rw [hcA] at hp
    exact hp
  have hmB : gA (mk jB) = iW (b (vb bB)) := by
    have hp := marked_of_part hU.left (pb bB)
    rw [hbB, marked_of_part hW.right bB] at hp
    exact hp
  have hmc : gR (mk jB) = i (v₁ c) := by
    have hp := marked_of_part hU.right cB
    rw [hcB] at hp
    exact hp.trans hm.symm
  let CA : Fin n × Fin n → Prop := fun q =>
    q = (gA (mk jA), gR (mk jA)) ∨ q = (gR (mk jA), gA (mk jA))
  have hin : ∀ d : K₁.Dart, T₁.toMap.edge d ∈ Γ₁ →
      ({i d.1.1, i d.1.2} : Finset (Fin n)) ∈ K₀.faces ∨ CA (i d.1.1, i d.1.2) :=
    spine_faces_or_cuts hΓ₁ (Or.inl (by rw [hmA, hmC]; rfl)) (Or.inr (by rw [hmA, hmC]; rfl))
      (fun z _ => Or.inl (pair_mem_faces_of_part (hU.left.comp hW.left) z))
      (fun z _ => Or.inl (pair_mem_faces_of_part hU.right z))
  -- the band of the banded pair
  obtain ⟨Rm₁, _, S₁, jT₁, hT, hsT⟩ := exists_isBandIn_of_spine (k := k) T₁ hdim
    hΓ₁.isSphereSpine (Y ∘ circleDisc _ ∘ t₁)
  obtain ⟨x₀⟩ := nonempty_of_disc hT c
  obtain ⟨ΓA, jA', discA, hA, hsA, hΓA, hjA, hvalA⟩ := hinner hT hsT x₀ hin
  obtain ⟨fA, f₃, ft⟩ := hΓ₁.tube_mem (q := (gA (mk jA), gR (mk jA))) (by rw [hmA, hmC]; rfl) hΓA
  have hlA : ∀ x, Prod.map i i (jT₁ x).1 =
      tubeLabel (iW ∘ a) i₃ (gA (mk jA), gR (mk jA)) (jA' x) := fun x => hjA x
  refine ⟨n₁, ι₁, inferInstance, K₁, P₁, v₁, T₁, i, c, _, congrArg Y hc, L, Γ₁, Γ, hΓ₁, hΓ, hm,
    hside, hface, hLr, ⟨Rm₁, inferInstance, S₁, jT₁, hT, hsT, ΓA, jA', discA, hA, hsA, fA, f₃, ft,
      fun x y => flip_eq_of_label hΓ₁.injective hlA,
      fun x z e => (hlA x).trans (by rw [e]; rfl),
      disc_eq_of_mark hT hA hlA hΓ₁.injective_right hΓ₁.disjoint rfl hm,
      fun e e' he => ?_, fun e e' he => ?_, hvalA⟩, ?_⟩
  · obtain ⟨u, hu, hv⟩ := mark_left hT hA hlA he
    obtain rfl : e = u := Sum.inr_injective hu
    exact hv
  · obtain ⟨u, hu, hv⟩ := mark_right hT hA hlA he
    obtain rfl : e = u := Sum.inr_injective hu
    exact hv
  -- the band of the whole
  intro Rm _ κ _ S jT disc h hs i₀
  obtain ⟨x₁⟩ := nonempty_of_disc h i₀
  obtain ⟨Γo, jo, disco, ho, hso, hΓo, hjo, hvalo⟩ := houter h hs x₁ (fun d hd =>
    spine_faces_or_cuts hΓ (C := fun q => CA q ∨ q = (gA (mk jB), gR (mk jB)) ∨
        q = (gR (mk jB), gA (mk jB)))
      (Or.inr (Or.inl (by rw [hmB, hmc]; rfl))) (Or.inr (Or.inr (by rw [hmB, hmc]; rfl)))
      (fun z _ => Or.inl (pair_mem_faces_of_part (hU.left.comp hW.right) z))
      (fun z hz => (hin z hz).imp_right Or.inl) d hd |>.imp_right or_assoc.1)
  obtain ⟨g₁, g₂, gt⟩ := hΓ.tube_mem (q := (gA (mk jB), gR (mk jB))) (by rw [hmB, hmc]; rfl) hΓo
  have hlo : ∀ x, Prod.map id id (jT x).1 =
      tubeLabel (iW ∘ b) i (gA (mk jB), gR (mk jB)) (jo x) := fun x => hjo x
  refine ⟨Γo, jo, disco, ho, hso, g₁, g₂, gt, fun x y => flip_eq_of_label injective_id hlo,
    fun x z e => (hlo x).trans (by rw [e]; rfl), fun e e' u he hu => ?_, fun e e' u he hu => ?_,
    hvalo⟩
  · obtain ⟨u', hu', hv⟩ := mark_left h ho hlo he
    rw [hu', eq_of_marked_eq T (hv.trans hu.symm)]
  · obtain ⟨u', hu', hv⟩ := mark_right h ho hlo he
    rw [hu', eq_of_marked_eq T (hv.trans hu.symm)]

end ShortProofs.TuraevViroExtended

end
