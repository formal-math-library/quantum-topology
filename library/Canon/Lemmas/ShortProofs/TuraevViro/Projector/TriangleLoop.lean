/-
The scalar of a triangle at the vertex of one loop.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipTriangle
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.DartPairs
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LinkDisc
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LoopEntries
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarFamilies
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.TriangleThread
import Canon.Lemmas.StringNet.LoopAdditive
import Canon.Lemmas.StringNet.LoopsRebase
import Canon.Lemmas.StringNet.MergeDress

/-!
# The scalar of a triangle at the vertex of a loop

With a loop `κ` around a vertex `q` of a triangulated surface, members of the dual pairs that
absorb `κ` on the two edges of a triangle at `q` conjugate the vector of the state of the
triangle: the scalar of the triangle is the coordinate of the conjugated vector.

## Main definitions

* `ShortProofs.TuraevViroExtended.starDual`, `starEta`: the edge at a vertex, seen from its other
  end, with its coevaluation.
* `ShortProofs.TuraevViroExtended.IsLoopPair`: morphisms on an edge that absorb the loop.

## Main results

* `ShortProofs.TuraevViroExtended.exists_loopPair`: such dual pairs exist.
* `ShortProofs.TuraevViroExtended.triangleEntry_loopAt`: the scalar of the triangle.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StateSum TensorNetwork StringNet
  PreAbstractSimplicialComplex
open TuraevViro (DiscClosure)
open ShortProofs.TuraevViroRelative (StateIndex)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Thread

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The vertex of a triangle from the coevaluation of one side and a vector of the other two. -/
abbrev threeVertex {P Q R D : C} (η : 𝟙_ C ⟶ P ⊗ D) (f : P ⟶ Q ⊗ R) :
    𝟙_ C ⟶ Q ⊗ (R ⊗ (D ⊗ 𝟙_ C)) :=
  η ≫ f ▷ D ≫ (α_ Q R D).hom ≫ Q ◁ R ◁ (ρ_ D).inv

omit [RightRigidCategory C] in
/-- The vertex of a triangle along equal objects. -/
theorem threeVertex_congr {P Q R D P' Q' R' D' W : C} (hP : P = P') (hQ : Q = Q') (hR : R = R')
    (hD : D = D') {η : 𝟙_ C ⟶ P ⊗ D} {η' : 𝟙_ C ⟶ P' ⊗ D'} {f : P ⟶ Q ⊗ R} {f' : P' ⟶ Q' ⊗ R'}
    (hη : η = η' ≫ (eqToHom hP.symm ⊗ₘ eqToHom hD.symm)) (hf : HEq f f')
    (e : Q ⊗ (R ⊗ (D ⊗ 𝟙_ C)) = W) (e' : Q' ⊗ (R' ⊗ (D' ⊗ 𝟙_ C)) = W) :
    threeVertex η f ≫ eqToHom e = threeVertex η' f' ≫ eqToHom e' := by
  subst hP hQ hR hD
  obtain rfl := eq_of_heq hf
  subst hη
  simp [threeVertex]

variable [PivotalCategoryB C] [Preadditive C]

open Classical in
/-- **A dressed vertex of three sides with the loop `κ` at the third corner** and the unit
elsewhere, read through morphisms on its legs. -/
theorem dressWord_loop {D : Type} (s : D → D) (H : D → C) {A B : D → C}
    (c : ∀ d, (((H d)ᘁ : C) ⊗ A d) ⊗ H (s d) ⟶ B d) {κ : C} (d₀ : D) {N : ℕ} (hN : N = 3)
    (s₃ : s^[3] d₀ = d₀) (h₀ : H d₀ = 𝟙_ C) (h₁ : H (s d₀) = 𝟙_ C) (h₂ : H (s (s d₀)) = κ)
    (h₃ : H (s (s (s d₀))) = 𝟙_ C) {Q : C}
    (cl : 𝟙_ C ⟶ ((H d₀)ᘁ : C) ⊗ Q) (ev : ((H (s^[N] d₀))ᘁ : C) ⊗ Q ⟶ 𝟙_ C)
    (hQ : Q = H d₀) (hcl : ∀ h, cl ≫ eqToHom h = pivotalCoevaluation (H d₀))
    (hev : ∀ h, ev = eqToHom h ≫ ε_ (H d₀) ((H d₀)ᘁ : C))
    (ψ : 𝟙_ C ⟶ A d₀ ⊗ (A (s d₀) ⊗ (A (s (s d₀)) ⊗ 𝟙_ C)))
    (e : A d₀ ⊗ (A (s d₀) ⊗ (A (s (s d₀)) ⊗ 𝟙_ C)) = listObj A (List.iterate s d₀ N))
    (e' : B d₀ ⊗ (B (s d₀) ⊗ (B (s (s d₀)) ⊗ 𝟙_ C)) = listObj B (List.iterate s d₀ N)) :
    dressWord (P := fun d => ((H d)ᘁ : C)) (S := fun d => H (s d)) s
        (fun d => η_ (H (s d)) _) N d₀ cl ev (ψ ≫ eqToHom e) ≫
        listMap c (List.iterate s d₀ N) =
      (ψ ≫ cornerInsertion κ (A d₀) (A (s d₀)) (A (s (s d₀))) ≫
        ((endLoopIso h₀ h₁ (A d₀) ≪≫ ρ_ (A d₀)).inv ≫ c d₀ ⊗ₘ
          ((endLoopIso h₁ h₂ (A (s d₀))).inv ≫ c (s d₀) ⊗ₘ
            ((startLoopIso h₂ h₃ (A (s (s d₀)))).inv ≫ c (s (s d₀)) ⊗ₘ 𝟙 (𝟙_ C))))) ≫
        eqToHom e' := by
  subst hN hQ
  have hm : ∀ m ≤ 3, H (s^[m] d₀) = threeColours κ m := by
    intro m hm
    interval_cases m
    exacts [h₀, h₁, h₂, h₃]
  have ηcast : ∀ {X Y : C} (_ : X = Y) (h : (X ⊗ (Xᘁ : C) : C) = Y ⊗ (Yᘁ : C)),
      η_ X (Xᘁ : C) ≫ eqToHom h = η_ Y (Yᘁ : C) := by
    rintro X _ rfl h
    simp
  have ccast : ∀ {X X' Y : C} (f : X ⟶ Y) (a : X = X') (b : X' = X) (q : Y = Y),
      f = eqToHom a ≫ (eqToHom b ≫ f) ≫ eqToHom q := by
    intro X X' Y f a b q
    subst a
    simp
  let c' : ∀ m, (((threeColours κ m)ᘁ : C) ⊗ A (s^[m] d₀)) ⊗ threeColours κ (m + 1) ⟶
      B (s^[m] d₀) := fun m =>
    if h : m < 3 then eqToHom (by
      rw [hm m h.le, ← hm (m + 1) h, Function.iterate_succ_apply']) ≫ c (s^[m] d₀)
    else 0
  have hsucc : ∀ m, Nat.succ^[m] 0 = m := fun m => by
    induction m with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih]
  have key := dressWord_comp_listMap_eq_of_orbit
    (A₁ := A) (B₁ := B) (P₁ := fun d => ((H d)ᘁ : C)) (S₁ := fun d => H (s d))
    (A₂ := fun m => A (s^[m] d₀)) (B₂ := fun m => B (s^[m] d₀))
    (P₂ := fun m => ((threeColours κ m)ᘁ : C)) (S₂ := fun m => threeColours κ (m + 1))
    s Nat.succ (fun d => η_ (H (s d)) _) (fun m => η_ (threeColours κ (m + 1)) _) c c' 3 d₀ 0
    (fun m _ => by rw [hsucc])
    (fun m h => by rw [hsucc, hm m h])
    (fun m h => by rw [hsucc, ← hm (m + 1) h, Function.iterate_succ_apply'])
    (fun m h h' => ηcast (by rw [hsucc, ← hm (m + 1) h, Function.iterate_succ_apply']) h')
    (fun m h => by
      refine ⟨?_, by rw [hsucc], ?_⟩
      · rw [hsucc, hm m h.le, ← hm (m + 1) h, Function.iterate_succ_apply']
      · interval_cases m <;> exact (ccast _ _ _ _).trans (by simp only [c']; rfl))
    (show H d₀ = 𝟙_ C from h₀) cl (pivotalCoevaluation (𝟙_ C)) ev (ε_ (𝟙_ C) (unitDual C))
    (ψ ≫ eqToHom e) ψ (fun h => ?_) (fun h => ?_)
    (fun h => by rw [Category.assoc, eqToHom_trans]; exact Category.comp_id ψ) e'
  · rw [key]
    refine (congrArg (· ≫ eqToHom e') (dressWord_threeColours κ c' ψ)).trans ?_
    congr 1
    have he : ∀ {H' T' H'' T'' κ' Z Y : C} (eH : H'' = H') (eT : T'' = T') (a : H' = 𝟙_ C)
        (b : T' = κ') (a' : H'' = 𝟙_ C) (b' : T'' = κ')
        (q : ((H''ᘁ : C) ⊗ Z) ⊗ T'' = ((H'ᘁ : C) ⊗ Z) ⊗ T') (f : ((H'ᘁ : C) ⊗ Z) ⊗ T' ⟶ Y),
        (endLoopIso a' b' Z).inv ≫ eqToHom q ≫ f = (endLoopIso a b Z).inv ≫ f := by
      intros; subst_vars; simp
    have hs : ∀ {H' T' H'' T'' κ' Z Y : C} (eH : H'' = H') (eT : T'' = T') (a : H' = κ')
        (b : T' = 𝟙_ C) (a' : H'' = κ') (b' : T'' = 𝟙_ C)
        (q : ((H''ᘁ : C) ⊗ Z) ⊗ T'' = ((H'ᘁ : C) ⊗ Z) ⊗ T') (f : ((H'ᘁ : C) ⊗ Z) ⊗ T' ⟶ Y),
        (startLoopIso a' b' Z).inv ≫ eqToHom q ≫ f = (startLoopIso a b Z).inv ≫ f := by
      intros; subst_vars; simp
    have c0 : c' 0 = eqToHom _ ≫ c d₀ := dif_pos (show 0 < 3 by omega)
    have c1 : c' 1 = eqToHom _ ≫ c (s d₀) := dif_pos (show 1 < 3 by omega)
    have c2 : c' 2 = eqToHom _ ≫ c (s (s d₀)) := dif_pos (show 2 < 3 by omega)
    rw [c0, c1, c2]
    refine congrArg (fun t => ψ ≫ cornerInsertion κ (A d₀) (A (s d₀)) (A (s (s d₀))) ≫ t)
      (congrArg₂ tensorHom ?_ (congrArg₂ tensorHom (he h₁.symm h₂.symm h₁ h₂ _ _ _ (c (s d₀)))
        (congrArg₂ tensorHom (hs h₂.symm h₃.symm h₂ h₃ _ _ _ (c (s (s d₀)))) rfl)))
    simp only [Iso.trans_inv, Category.assoc]
    exact (Category.assoc _ _ _).trans
      (congrArg ((ρ_ _).inv ≫ ·) (he h₀.symm h₁.symm h₀ h₁ _ _ _ (c d₀)))
  · revert h hcl cl
    generalize H d₀ = X at h₀
    subst h₀
    intro cl hcl h
    exact hcl h
  · have h' : H (s^[3] d₀) = H d₀ := congrArg H s₃
    revert h hev ev
    generalize H (s^[3] d₀) = X at h'
    subst h'
    generalize H d₀ = X at h₀
    subst h₀
    intro ev hev h
    exact hev h

omit [PivotalCategoryB C] [Preadditive C] in
/-- **A conjugated vertex**: the loop inserted at the third corner of the vertex of a vector, read
through morphisms that absorb it. -/
theorem threeVertex_comp_cornerInsertion {κ X X' Xd Xd' E A A' A₀ A₁ A₂ B₀ B₁ B₂ : C}
    {η : 𝟙_ C ⟶ X ⊗ Xd} {η' : 𝟙_ C ⟶ X' ⊗ Xd'} (f : X ⟶ E ⊗ A) {inj : A ⊗ κ ⟶ A'}
    {proj : X' ⟶ X ⊗ κ} {o : (κᘁ : C) ⊗ Xd ⟶ Xd'}
    (h : nestCorner η (η_ κ (κᘁ : C)) ≫ (X ⊗ κ) ◁ o = η' ≫ proj ▷ Xd') (a₀ : A₀ = E)
    (a₁ : A₁ = A) (a₂ : A₂ = Xd) (b₀ : A₀ = B₀) (b₁ : A' = B₁) (b₂ : Xd' = B₂) (e' : E = B₀) :
    (threeVertex η f ≫ (eqToHom a₀.symm ⊗ₘ (eqToHom a₁.symm ⊗ₘ (eqToHom a₂.symm ⊗ₘ 𝟙 _)))) ≫
        cornerInsertion κ A₀ A₁ A₂ ≫ (eqToHom b₀ ⊗ₘ ((eqToHom a₁ ▷ κ ≫ inj ≫ eqToHom b₁) ⊗ₘ
          (((κᘁ : C) ◁ eqToHom a₂ ≫ o ≫ eqToHom b₂) ⊗ₘ 𝟙 _))) =
      threeVertex η' (proj ≫ f ▷ κ ≫ (α_ _ _ _).hom ≫ E ◁ inj) ≫
        (eqToHom e' ⊗ₘ (eqToHom b₁ ⊗ₘ (eqToHom b₂ ⊗ₘ 𝟙 _))) := by
  subst a₀ a₁ a₂ b₁ b₂ e'
  simpa [threeVertex, id_tensorHom] using vertex_comp_cornerInsertion η η' f inj proj o h

end Thread

section Eta

variable {V : Type} [LinearOrder V] (p : V)

/-- The object of the edge from `x` to `p` with the colour `c`. -/
abbrev starDual (x : V) (c : SimpleClass C) : C :=
  if p < x then (c.outᘁ : C) else c.out

/-- The coevaluation of the edge at `p` to `x` with the colour `c`. -/
def starEta (x : V) (c : SimpleClass C) : 𝟙_ C ⟶ starObj p x c ⊗ starDual p x c :=
  if h : p < x then
    η_ c.out (c.outᘁ : C) ≫ (eqToHom (if_pos h).symm ⊗ₘ eqToHom (if_pos h).symm)
  else pivotalCoevaluation c.out ≫ (eqToHom (if_neg h).symm ⊗ₘ eqToHom (if_neg h).symm)

variable (χ₀ : V → V → SimpleClass C) (g : V → SimpleClass C)

omit [IsAlgClosed k] [IsFusion k C] in
/-- The object of the edge towards `p` in completed labels. -/
theorem modelObj_starLabels_symm {x : V} (h : p ≠ x) :
    (modelEdges k (starLabels p χ₀ g)).obj x p = starDual p x (g x) := by
  rcases h.lt_or_gt with h' | h'
  · rw [modelObj_of_gt k _ h', starDual, if_pos h', starLabels, if_pos rfl]
  · rw [modelObj_of_lt k _ h', starDual, if_neg h'.asymm, starLabels, if_neg h'.ne, if_pos rfl]

omit [IsAlgClosed k] [IsFusion k C] in
/-- The duality of an edge at `p` in completed labels. -/
theorem modelDual_eta_starLabels {x : V} (h : p ≠ x) :
    ((modelEdges k (starLabels p χ₀ g)).dual p x h).η =
      starEta p x (g x) ≫ (eqToHom (modelObj_starLabels k p χ₀ h g).symm ⊗ₘ
        eqToHom (modelObj_starLabels_symm k p χ₀ g h).symm) := by
  have key : ∀ {A A' B B' : C} (e₁ : A = B) (e₂ : A' = B')
      (D : TraceDual (scalarTraceForm k (C := C)) A A'),
      (D.ofEq e₁ e₂).η = D.η ≫ (eqToHom e₁ ⊗ₘ eqToHom e₂) := by
    rintro _ _ _ _ rfl rfl D
    simp [TraceDual.ofEq]
  rcases h.lt_or_gt with h' | h'
  · have hc : starLabels p χ₀ g p x = g x := if_pos rfl
    simp only [modelEdges, labelledEdges, dif_pos h', key, starEta, traceDualOfIso_η]
    generalize_proofs
    revert hc
    generalize starLabels p χ₀ g p x = c at *
    rintro rfl
    simp [tensorHom_comp_tensorHom]
  · have hc : starLabels p χ₀ g x p = g x := by rw [starLabels, if_neg h'.ne, if_pos rfl]
    simp only [modelEdges, labelledEdges, dif_neg h'.asymm, key, starEta, TraceDual.symm,
      traceDualOfIso_η']
    generalize_proofs
    revert hc
    generalize starLabels p χ₀ g x p = c at *
    rintro rfl
    simp [tensorHom_comp_tensorHom, pivotalCoevaluation]

end Eta

section Surface

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) (q : Fin n) (κ : C)
  (l l' : K.OrdEdge → SimpleClass C)

/-- Morphisms on the edge of the dart `d` from `x` to `q` that absorb the loop around `q`: at
`d` they act as `inj`, at the opposite dart as a morphism that is `proj` turned around the
corner at `q`. -/
def IsLoopPair
    (β : ∀ e, loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e ⟶ (l' e).out)
    (γ : ∀ e, (l' e).out ⟶ loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e)
    {x : Fin n} {d d' : K.Dart} {c c' : SimpleClass C}
    (inj : starObj q x c ⊗ κ ⟶ starObj q x c') (proj : starObj q x c' ⟶ starObj q x c ⊗ κ) :
    Prop :=
  (∀ hH hT (g : leg S.toMap S.orientation (fun e => (l e).out) d = starObj q x c)
      (g' : starObj q x c' = leg S.toMap S.orientation (fun e => (l' e).out) d),
    legMap S.orientation (loopAt q κ) β γ d =
      (endLoopIso hH hT _).hom ≫ eqToHom g ▷ κ ≫ inj ≫ eqToHom g') ∧
  ∃ m : (κᘁ : C) ⊗ starDual q x c ⟶ starDual q x c',
    (∀ hH hT (g : leg S.toMap S.orientation (fun e => (l e).out) d' = starDual q x c)
      (g' : starDual q x c' = leg S.toMap S.orientation (fun e => (l' e).out) d'),
      legMap S.orientation (loopAt q κ) β γ d' =
        (startLoopIso hH hT _).hom ≫ (κᘁ : C) ◁ eqToHom g ≫ m ≫ eqToHom g') ∧
    nestCorner (starEta q x c) (η_ κ (κᘁ : C)) ≫ (starObj q x c ⊗ κ) ◁ m =
      starEta q x c' ≫ proj ▷ starDual q x c'

omit [IsAlgClosed k] in
/-- **An edge at the vertex of the loop has a dual pair that absorbs it**, for every dual pair
between the objects of the edge. -/
theorem exists_loopPair {x : Fin n} (hx : x ≠ q) {d : K.Dart} (hd : d.1 = (x, q)) {J : Type*}
    [Fintype J]
    (inj : J → (starObj q x (l (Dart.edge d)) ⊗ κ ⟶ starObj q x (l' (Dart.edge d))))
    (proj : J → (starObj q x (l' (Dart.edge d)) ⟶ starObj q x (l (Dart.edge d)) ⊗ κ))
    (h : IsDualPair (tracePairing (scalarTraceForm k)
      (starObj q x (l (Dart.edge d)) ⊗ κ) (starObj q x (l' (Dart.edge d)))) inj proj) :
    ∃ (b : J → (loopColour S.orientation (loopAt q κ) (fun e => (l e).out) (Dart.edge d) ⟶
        (l' (Dart.edge d)).out))
      (b' : J → ((l' (Dart.edge d)).out ⟶
        loopColour S.orientation (loopAt q κ) (fun e => (l e).out) (Dart.edge d))),
      IsDualPair (tracePairing (scalarTraceForm k)
        (loopColour S.orientation (loopAt q κ) (fun e => (l e).out) (Dart.edge d))
        (l' (Dart.edge d)).out) b b' ∧
      ∀ i β γ, β (Dart.edge d) = b i → γ (Dart.edge d) = b' i →
        IsLoopPair S q κ l l' β γ (d := d) (d' := d.swap) (inj i) (proj i) := by
  have hv : ∀ d : K.Dart, S.toMap.vert ((S.toMap.rot⁻¹ * S.toMap.flip) d) = d.1.2 :=
    fun d => next_dart_fst S d
  have hds : d.swap.1 = (q, x) := congrArg Prod.swap hd
  have hleg : ∀ (L : K.OrdEdge → SimpleClass C),
      leg S.toMap S.orientation (fun e => (L e).out) d = starObj q x (L (Dart.edge d)) ∧
        leg S.toMap S.orientation (fun e => (L e).out) d.swap = starDual q x (L (Dart.edge d)) := by
    intro L
    have he : Dart.edge d.swap = Dart.edge d := S.toMap.edge_flip_eq d
    simp only [leg, DiscClosure.orientation, DiscClosure.toMap, hd, hds, he]
    rcases hx.lt_or_gt with h' | h'
    · simp [signed, starObj, starDual, h', h'.asymm]
    · simp [signed, starObj, starDual, h', h'.asymm]
  have tr : ∀ {e₁ e₂ : K.OrdEdge}, e₁ = e₂ → ∀ (Pr : J →
      (∀ e, loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e ⟶ (l' e).out) →
      (∀ e, (l' e).out ⟶ loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e) → Prop),
      (∃ (b : J → (loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e₁ ⟶ (l' e₁).out))
        (b' : J → ((l' e₁).out ⟶ loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e₁)),
        IsDualPair (tracePairing (scalarTraceForm k) _ _) b b' ∧
          ∀ i β γ, β e₁ = b i → γ e₁ = b' i → Pr i β γ) →
      ∃ (b : J → (loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e₂ ⟶ (l' e₂).out))
        (b' : J → ((l' e₂).out ⟶ loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e₂)),
        IsDualPair (tracePairing (scalarTraceForm k) _ _) b b' ∧
          ∀ i β γ, β e₂ = b i → γ e₂ = b' i → Pr i β γ := by
    rintro _ _ rfl Pr hPr
    exact hPr
  have aux : ∀ d₀ : K.Dart, d₀ = d → ∀ (β : ∀ e, loopColour S.orientation (loopAt q κ)
        (fun e => (l e).out) e ⟶ (l' e).out)
      (γ : ∀ e, (l' e).out ⟶ loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e)
      (f : starObj q x (l (Dart.edge d)) ⊗ κ ⟶ starObj q x (l' (Dart.edge d))) hH hT
      (g : leg S.toMap S.orientation (fun e => (l e).out) d₀ = starObj q x (l (Dart.edge d)))
      (g' : starObj q x (l' (Dart.edge d)) = leg S.toMap S.orientation (fun e => (l' e).out) d₀),
      legMap S.orientation (loopAt q κ) β γ d₀ =
          (endLoopIso hH hT _).hom ≫ eqToHom g ▷ κ ≫ f ≫ eqToHom g' →
        ∀ hH hT (g : leg S.toMap S.orientation (fun e => (l e).out) d =
            starObj q x (l (Dart.edge d)))
          (g' : starObj q x (l' (Dart.edge d)) =
            leg S.toMap S.orientation (fun e => (l' e).out) d),
          legMap S.orientation (loopAt q κ) β γ d =
            (endLoopIso hH hT _).hom ≫ eqToHom g ▷ κ ≫ f ≫ eqToHom g' := by
    intro d₀ h₀ _ _ _ _ _ _ _ h₁
    subst h₀
    intros
    exact h₁
  rcases hx.lt_or_gt with h' | h'
  · have hpos : S.orientation.1 d.swap = true := by
      simp [DiscClosure.orientation, hds, h']
    have he : S.toMap.edge d.swap = Dart.edge d := S.toMap.edge_flip_eq d
    have hflip : S.toMap.flip d.swap = d := Dart.swap_swap d
    have key := exists_dartPair_start k S.orientation (loopAt q κ)
      (X := fun e => (l e).out) (X' := fun e => (l' e).out) (d := d.swap) (κ := κ)
      (Xs := starObj q x (l (Dart.edge d))) (Xd := starDual q x (l (Dart.edge d)))
      (Xs' := starObj q x (l' (Dart.edge d))) (Xd' := starDual q x (l' (Dart.edge d))) hpos
      (by show loopAt q κ d.swap.1.1 = κ; rw [hds]; exact loopAt_of_eq rfl κ)
      (by rw [hv, hds]; exact loopAt_of_ne hx κ)
      (by rw [he]; simp [starObj, h'.asymm])
      (by rw [he]; simp [starDual, h'.asymm])
      (by rw [he]; simp [starObj, h'.asymm])
      (by rw [he]; simp [starDual, h'.asymm])
      (by rw [hflip]; exact (hleg l).1) (hleg l).2
      (by rw [hflip]; exact (hleg l').1.symm) (hleg l').2.symm
      (by rw [hflip]; show loopAt q κ d.1.1 = _; rw [hd]; exact loopAt_of_ne hx κ)
      (by rw [hflip, hv, hd]; exact loopAt_of_eq rfl κ) inj proj h
    obtain ⟨b, b', hb, hbi⟩ := key
    refine tr he (fun i β γ => IsLoopPair S q κ l l' β γ (d := d) (d' := d.swap) (inj i) (proj i))
      ⟨b, b', hb, fun i β γ hβ hγ => ?_⟩
    obtain ⟨h₁, m, h₂, h₃⟩ := hbi i β γ hβ hγ
    refine ⟨aux _ hflip _ _ _ _ _ _ _ h₁, m, fun hH hT g g' => h₂, ?_⟩
    have hη : ∀ c c₀ : SimpleClass C, c₀ = c → ∀ (e₁ : (c₀.outᘁ : C) = starObj q x c)
        (e₂ : c₀.out = starDual q x c),
        pivotalCoevaluation c₀.out ≫ (eqToHom e₁ ⊗ₘ eqToHom e₂) = starEta q x c := by
      rintro c _ rfl e₁ e₂
      rw [starEta, dif_neg h'.asymm]
    rw [← hη _ _ (congrArg l he), ← hη _ _ (congrArg l' he)]
    exact h₃
  · have hpos : S.orientation.1 d = true := by
      simp [DiscClosure.orientation, hd, h']
    have key := exists_dartPair_end k S.orientation (loopAt q κ)
      (X := fun e => (l e).out) (X' := fun e => (l' e).out) (d := d) (κ := κ)
      (Xs := starObj q x (l (Dart.edge d))) (Xd := starDual q x (l (Dart.edge d)))
      (Xs' := starObj q x (l' (Dart.edge d))) (Xd' := starDual q x (l' (Dart.edge d))) hpos
      (by show loopAt q κ d.1.1 = _; rw [hd]; exact loopAt_of_ne hx κ)
      (by rw [hv, hd]; exact loopAt_of_eq rfl κ)
      (by simp only [starObj, if_pos h']; rfl)
      (by simp only [starDual, if_pos h']; rfl)
      (by simp only [starObj, if_pos h']; rfl)
      (by simp only [starDual, if_pos h']; rfl)
      (hleg l).1 (hleg l).2 (hleg l').1.symm (hleg l').2.symm
      (by show loopAt q κ d.swap.1.1 = κ; rw [hds]; exact loopAt_of_eq rfl κ)
      (by show loopAt q κ (S.toMap.vert ((S.toMap.rot⁻¹ * S.toMap.flip) d.swap)) = _
          rw [hv, hds]; exact loopAt_of_ne hx κ) inj proj h
    obtain ⟨b, b', hb, hbi⟩ := key
    refine ⟨b, b', hb, fun i β γ hβ hγ => ?_⟩
    obtain ⟨h₁, m, h₂, h₃⟩ := hbi i β γ hβ hγ
    refine ⟨fun hH hT g g' => h₁, m, fun hH hT g g' => h₂, ?_⟩
    simp only [starEta, dif_pos h']
    exact h₃

variable (χ₀ : Fin n → Fin n → SimpleClass C) (σ₀ : Fin n → Fin n → Fin n → StateIndex k C)

open Classical in
/-- **The vector of a state of a triangle at `q`**, read from the side opposite `q`. -/
theorem turnWalk_starState {g : Fin n → SimpleClass C}
    (hl : ∀ e : K.OrdEdge, l e = starLabels q χ₀ g e.1.1 e.1.2) {t : K.OrdTriangle} {u x : Fin n}
    (hu : q ≠ u) (hx : q ≠ x) (hux : u ≠ x) {d₀ : K.Dart} (h₀ : d₀.1 = (x, u))
    (h₁ : ((S.rot⁻¹ * Dart.flip K) d₀).1 = (u, q)) (hface : S.face d₀ = Sum.inl t)
    (i : DiscClosure.State k l t) (h : S.toMap.face (S.base.1 (Sum.inl t)) = S.toMap.face d₀) (e) :
    turnWalk S.toMap (leg S.toMap S.orientation fun e => (l e).out) h
        (S.triangleStateVector k l t i) =
      threeVertex (starEta q x (g x))
        (starNode k q χ₀ σ₀ u x (g u) (g x) ⟨l t.edge0, l t.edge1, l t.edge2, i⟩) ≫ eqToHom e := by
  have hx' := modelObj_starLabels_symm k q χ₀ g hx
  have hxo := modelObj_starLabels k q χ₀ hx g
  have huo := modelObj_starLabels k q χ₀ hu g
  have hux' := modelObj_starLabels_off k q χ₀ hu hx g
  let sσ : Sym2 (Fin n) → StateIndex k C := fun _ => ⟨l t.edge0, l t.edge1, l t.edge2, i⟩
  rw [turnWalk_triangleStateVector k S l (f := id) strictMono_id (starLabels q χ₀ g)
    (fun e' a b he => by rw [hl e', he]; rfl) (starStates k q σ₀ sσ) t i
    hux.symm hx.symm hu.symm h₀ h₁ hface
    (fun a b c hab hbc hset => starStates_eq k q σ₀ hu hx hux hab hbc
      (hset.trans (by ext; simp; tauto)) sσ) h
    (by rw [← e, hx', huo, hux'])]
  exact threeVertex_congr hxo hux' huo hx' (modelDual_eta_starLabels k q χ₀ g hx)
    (starNode_heq k q χ₀ σ₀ hu hx hux (g := g) (s := sσ) rfl rfl rfl).symm _ _

open Classical in
/-- **The scalar of a triangle at the vertex of the loop** is the coordinate of the conjugated
vector of its state. -/
theorem triangleEntry_loopAt (Y : ι → Center C) {g g' : Fin n → SimpleClass C}
    (hl : ∀ e : K.OrdEdge, l e = starLabels q χ₀ g e.1.1 e.1.2)
    (hl' : ∀ e : K.OrdEdge, l' e = starLabels q χ₀ g' e.1.1 e.1.2) {t : K.OrdTriangle}
    {u x : Fin n} (hu : q ≠ u) (hx : q ≠ x) (hux : u ≠ x) {d₀ d₁ d₂ : K.Dart}
    (h₀ : d₀.1 = (x, u)) (h₁ : d₁.1 = (u, q)) (h₂ : d₂.1 = (q, x))
    (s₀ : (S.rot⁻¹ * Dart.flip K) d₀ = d₁) (s₁ : (S.rot⁻¹ * Dart.flip K) d₁ = d₂)
    (hface : S.face d₀ = Sum.inl t)
    (β : ∀ e, loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e ⟶ (l' e).out)
    (γ : ∀ e, (l' e).out ⟶ loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e)
    {injU : starObj q u (g u) ⊗ κ ⟶ starObj q u (g' u)}
    {projU : starObj q u (g' u) ⟶ starObj q u (g u) ⊗ κ}
    {injX : starObj q x (g x) ⊗ κ ⟶ starObj q x (g' x)}
    {projX : starObj q x (g' x) ⟶ starObj q x (g x) ⊗ κ}
    (hU : IsLoopPair S q κ l l' β γ (d := d₁) (d' := d₁.swap) injU projU)
    (hX : IsLoopPair S q κ l l' β γ (d := d₂.swap) (d' := d₂) injX projX)
    (hoff : ∀ hH hT (e : leg S.toMap S.orientation (fun e => (l e).out) d₀ =
        leg S.toMap S.orientation (fun e => (l' e).out) d₀),
      legMap S.orientation (loopAt q κ) β γ d₀ =
        (endLoopIso hH hT _ ≪≫ ρ_ _).hom ≫ eqToHom e)
    (i : DiscClosure.State k l t) (j : DiscClosure.State k l' t) :
    triangleEntry k S Y (loopAt q κ) l l' β γ t i j =
      scalarTraceForm k _ (projX ≫
        starNode k q χ₀ σ₀ u x (g u) (g x) ⟨l t.edge0, l t.edge1, l t.edge2, i⟩ ▷ κ ≫
        (α_ _ _ _).hom ≫ (modelEdges k χ₀).obj u x ◁ injU ≫
        starCovec k q χ₀ σ₀ u x (g' u) (g' x) ⟨l' t.edge0, l' t.edge1, l' t.edge2, j⟩) := by
  have hface₀ : S.toMap.face d₀ = Sum.inl t := hface
  have hb : S.toMap.face (S.base.1 (Sum.inl t)) = S.toMap.face d₀ :=
    (S.base.2 (Sum.inl t)).trans hface₀.symm
  set next := (⇑(S.toMap.rot⁻¹ * S.toMap.flip)) with hnext
  have hv : ∀ d : K.Dart, S.toMap.vert (next d) = d.1.2 := fun d => next_dart_fst S d
  obtain ⟨m, hm⟩ := exists_side_eq_of_face S hface
  have s₂ : (S.rot⁻¹ * Dart.flip K) d₂ = d₀ := by
    rw [← s₁, ← s₀, hm, S.next_side, S.next_side, S.next_side]
    congr 1
    clear hm
    fin_cases m <;> rfl
  have hne : d₁ ≠ d₀ := fun h => hux (congrArg Prod.fst (h₁.symm.trans ((congrArg Subtype.val h).trans h₀)))
  have hw := walk_eq_three S.toMap (a := d₀) (b := d₁) (c := d₂) s₀ s₁ s₂ hne
  have hN : Function.minimalPeriod next d₀ = 3 := by
    have := congrArg List.length hw
    simp only [walk, List.length_iterate, List.length_cons, List.length_nil] at this
    exact this
  -- the legs
  have hlegs : ∀ (L : K.OrdEdge → SimpleClass C) (G : Fin n → SimpleClass C),
      (∀ e : K.OrdEdge, L e = starLabels q χ₀ G e.1.1 e.1.2) →
      leg S.toMap S.orientation (fun e => (L e).out) d₀ = (modelEdges k χ₀).obj u x ∧
      leg S.toMap S.orientation (fun e => (L e).out) d₁ = starObj q u (G u) ∧
      leg S.toMap S.orientation (fun e => (L e).out) d₂ = starDual q x (G x) := by
    intro L G hL
    have hχ : ∀ (e : K.OrdEdge) (a b : Fin n), e.1 = (id a, id b) →
        L e = starLabels q χ₀ G a b := fun e a b he => by rw [hL e, he]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [← modelObj_eq_leg k S L (f := id) strictMono_id _ hχ h₀,
        modelObj_starLabels_off k q χ₀ hu hx G]
    · rw [← modelObj_eq_leg k S L (f := id) strictMono_id _ hχ h₁,
        modelObj_starLabels k q χ₀ hu G]
    · rw [← modelObj_eq_leg k S L (f := id) strictMono_id _ hχ h₂,
        modelObj_starLabels_symm k q χ₀ G hx]
  obtain ⟨l₀, l₁, l₂⟩ := hlegs l g hl
  obtain ⟨r₀, r₁, r₂⟩ := hlegs l' g' hl'
  have hd₁ : (next d₀).1 = (u, q) := (congrArg Subtype.val s₀).trans h₁
  have el : (modelEdges k χ₀).obj u x ⊗ (starObj q u (g u) ⊗ (starDual q x (g x) ⊗ 𝟙_ C)) =
      listObj (leg S.toMap S.orientation fun e => (l e).out) (walk S.toMap d₀) := by
    rw [hw, ← l₀, ← l₁, ← l₂]
  have er : (modelEdges k χ₀).obj u x ⊗ (starObj q u (g' u) ⊗ (starDual q x (g' x) ⊗ 𝟙_ C)) =
      listObj (leg S.toMap S.orientation fun e => (l' e).out) (walk S.toMap d₀) := by
    rw [hw, ← r₀, ← r₁, ← r₂]
  obtain ⟨o, ho, hnest⟩ := hX.2
  -- the turned dressed vertex
  have key : turnWalk S.toMap (leg S.toMap S.orientation fun e => (l' e).out) hb
      (dressedFace k S.toMap S.orientation S.base.1 (S.colours Y) (loopAt q κ) β γ (Sum.inl t)
        (S.triangleStateVector k l t i)) =
      threeVertex (starEta q x (g' x)) (projX ≫
        starNode k q χ₀ σ₀ u x (g u) (g x) ⟨l t.edge0, l t.edge1, l t.edge2, i⟩ ▷ κ ≫
        (α_ _ _ _).hom ≫ (modelEdges k χ₀).obj u x ◁ injU) ≫ eqToHom er := by
    have e1 : dressedFace k S.toMap S.orientation S.base.1 (S.colours Y) (loopAt q κ) β γ
        (Sum.inl t) (S.triangleStateVector k l t i) =
        cornerDress S.orientation S.base.1 (loopAt q κ) (fun d => η_ _ _) (fun e => (l e).out)
          (Sum.inl t) (S.triangleStateVector k l t i) ≫
          listMap (legMap S.orientation (loopAt q κ) β γ)
            (walk S.toMap (S.base.1 (Sum.inl t))) := by
      show (cornerDress _ _ _ _ _ _ _ ≫ listMap _ _) ≫ listMap _ _ = _
      rw [Category.assoc, ← listMap_comp]
      rfl
    rw [e1, turnWalk_comp_listMap,
      turnWalk_cornerDress S.orientation (base' := fun _ => d₀) (loopAt q κ) _ _ (Sum.inl t) hb,
      turnWalk_starState k S q l χ₀ σ₀ hl hu hx hux h₀ hd₁ hface i hb el]
    have hH₀ : loopAt q κ (S.toMap.vert d₀) = 𝟙_ C := by
      show loopAt q κ d₀.1.1 = _
      rw [h₀]; exact loopAt_of_ne hx.symm κ
    have hH₁ : loopAt q κ (S.toMap.vert d₁) = 𝟙_ C := by
      show loopAt q κ d₁.1.1 = _
      rw [h₁]; exact loopAt_of_ne hu.symm κ
    have hH₂ : loopAt q κ (S.toMap.vert d₂) = κ := by
      show loopAt q κ d₂.1.1 = _
      rw [h₂]; exact loopAt_of_eq rfl κ
    have hs₀ : next d₀ = d₁ := s₀
    have hs₁ : next d₁ = d₂ := s₁
    have hs₂ : next d₂ = d₀ := s₂
    subst hs₀ hs₁
    have hH₃ : loopAt q κ (S.toMap.vert (next (next (next d₀)))) = 𝟙_ C :=
      (congrArg (fun d => loopAt q κ (S.toMap.vert d)) hs₂).trans hH₀
    have ee : leg S.toMap S.orientation (fun e => (l e).out) d₀ ⊗
        (leg S.toMap S.orientation (fun e => (l e).out) (next d₀) ⊗
          (leg S.toMap S.orientation (fun e => (l e).out) (next (next d₀)) ⊗ 𝟙_ C)) =
        listObj (leg S.toMap S.orientation fun e => (l e).out) (walk S.toMap d₀) := by
      rw [hw]
    have e0 := eqToHom_three (l₀.symm) (l₁.symm) (l₂.symm) ee
    rw [← e0, ← Category.assoc (threeVertex _ _)]
    refine (dressWord_loop next (fun d => loopAt q κ (S.toMap.vert d))
      (B := leg S.toMap S.orientation fun e => (l' e).out)
      (legMap S.orientation (loopAt q κ) β γ) d₀ hN hs₂ hH₀ hH₁ hH₂
      hH₃ (pivotalCoevaluation _) _ rfl
      (fun h => (congrArg (_ ≫ ·) (eqToHom_refl _ h)).trans (Category.comp_id _))
      (fun h => rfl) _ _ (by show _ = listObj _ (walk S.toMap d₀); rw [hw])).trans ?_
    have c₀ : (endLoopIso hH₀ hH₁ _ ≪≫ ρ_ _).inv ≫ legMap S.orientation (loopAt q κ) β γ d₀ =
        eqToHom (l₀.trans r₀.symm) := by
      rw [hoff hH₀ hH₁ (l₀.trans r₀.symm), Iso.inv_hom_id_assoc]
    have c₁ : (endLoopIso hH₁ hH₂ _).inv ≫ legMap S.orientation (loopAt q κ) β γ (next d₀) =
        eqToHom l₁ ▷ κ ≫ injU ≫ eqToHom r₁.symm := by
      rw [hU.1 hH₁ hH₂ l₁ r₁.symm, Iso.inv_hom_id_assoc]
    have c₂ : (startLoopIso hH₂ hH₃ _).inv ≫
        legMap S.orientation (loopAt q κ) β γ (next (next d₀)) =
        (κᘁ : C) ◁ eqToHom l₂ ≫ o ≫ eqToHom r₂.symm := by
      rw [ho hH₂ hH₃ l₂ r₂.symm, Iso.inv_hom_id_assoc]
    rw [c₀, c₁, c₂, threeVertex_comp_cornerInsertion _ hnest l₀ l₁ l₂ _ r₁.symm r₂.symm r₀.symm,
      Category.assoc, eqToHom_three]
  let idx : DiscClosure.State k l' t → StateIndex k C := fun j =>
    ⟨l' t.edge0, l' t.edge1, l' t.edge2, j⟩
  -- the states of the triangle with the new colours
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hset : ({t.1.1, t.1.2.1, t.1.2.2} : Set (Fin n)) = {q, u, x} := by
    have hf := congrArg ((↑) : Finset (Fin n) → Set (Fin n)) (fanVertices S hface)
    rw [h₀, show ((S.rot⁻¹ * Dart.flip K) d₀).1.2 = q from by rw [s₀, h₁]] at hf
    simp only [Finset.coe_insert, Finset.coe_singleton] at hf
    rw [← hf]
    ext
    simp
    tauto
  have hlab : sortedLabels (starLabels q χ₀ (starColours x (g' u) (g' x))) q u x =
      (l' t.edge0, l' t.edge1, l' t.edge2) := by
    have hc : ∀ a ∈ ({q, u, x} : Set (Fin n)), ∀ b ∈ ({q, u, x} : Set (Fin n)), a ≠ b →
        starLabels q χ₀ (starColours x (g' u) (g' x)) a b = starLabels q χ₀ g' a b :=
      fun a ha b hb hab =>
        starLabels_congr q χ₀ (if_neg hux) (if_pos rfl) ha hb hab
    rw [sortedLabels_eq _ t.2.1 t.2.2.1 hu hx hux hset, hl', hl', hl',
      hc _ (hset ▸ by simp) _ (hset ▸ by simp) t.2.2.1.ne,
      hc _ (hset ▸ by simp) _ (hset ▸ by simp) (t.2.1.trans t.2.2.1).ne,
      hc _ (hset ▸ by simp) _ (hset ▸ by simp) t.2.1.ne]
    rfl
  have hmem : ∀ j, idx j ∈ starStateSet k q χ₀ u x (g' u) (g' x) := fun j => by
    rw [starStateSet, if_neg (by tauto), Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hlab.symm⟩
  have hbij : Function.Bijective fun j =>
      (⟨idx j, hmem j⟩ : starStateSet k q χ₀ u x (g' u) (g' x)) := by
    refine ⟨fun j₁ j₂ h => ShortProofs.TuraevViroRelative.injective_mkState k _ _ _
      (congrArg Subtype.val h), ?_⟩
    rintro ⟨⟨a, b, c, j'⟩, hj⟩
    rw [starStateSet, if_neg (by tauto), Finset.mem_filter] at hj
    have hj' := hj.2.trans hlab
    obtain ⟨rfl, rfl, rfl⟩ : a = l' t.edge0 ∧ b = l' t.edge1 ∧ c = l' t.edge2 := by
      simpa [StateIndex.labels] using hj'
    exact ⟨j', rfl⟩
  -- the coordinates
  let coef : DiscClosure.State k l' t → k := fun j => scalarTraceForm k _ (projX ≫
    starNode k q χ₀ σ₀ u x (g u) (g x) ⟨l t.edge0, l t.edge1, l t.edge2, i⟩ ▷ κ ≫
    (α_ _ _ _).hom ≫ (modelEdges k χ₀).obj u x ◁ injU ≫
    starCovec k q χ₀ σ₀ u x (g' u) (g' x) (idx j))
  have hsum : projX ≫ starNode k q χ₀ σ₀ u x (g u) (g x) ⟨l t.edge0, l t.edge1, l t.edge2, i⟩ ▷ κ ≫
      (α_ _ _ _).hom ≫ (modelEdges k χ₀).obj u x ◁ injU =
      ∑ j, coef j • starNode k q χ₀ σ₀ u x (g' u) (g' x) (idx j) := by
    refine ((starNode_span k q χ₀ σ₀ hu hx hux (g' u) (g' x)).1 _).symm.trans ?_
    refine (Fintype.sum_bijective _ hbij _ _ fun j => ?_).symm
    simp only [coef, tracePairing_apply, Category.assoc]
  have hdr : dressedFace k S.toMap S.orientation S.base.1 (S.colours Y) (loopAt q κ) β γ
      (Sum.inl t) (S.triangleStateVector k l t i) = ∑ j, coef j • S.triangleStateVector k l' t j := by
    refine (turnWalkLinear k (leg S.toMap S.orientation fun e => (l' e).out) hb).injective
      (key.trans ?_)
    rw [map_sum]
    simp only [hsum, threeVertex, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, map_smul]
    refine Finset.sum_congr rfl fun j _ => congrArg (coef j • ·) ?_
    exact (turnWalk_starState k S q l' χ₀ σ₀ hl' hu hx hux h₀ hd₁ hface j hb er).symm
  rw [triangleEntry, hdr, map_sum]
  simp only [map_smul, DiscClosure.triangleCoordinates_triangleStateVector k S, Finset.sum_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rfl

end Surface

end ShortProofs.TuraevViroExtended
