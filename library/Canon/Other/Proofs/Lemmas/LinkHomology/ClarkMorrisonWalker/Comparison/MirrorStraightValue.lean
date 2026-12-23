import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.EdgeUnits
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MirrorStraightSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MirrorThirdColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.NormalSeams
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StepLifts

/-!
# Mirrored third moves with a disoriented isotopy layer at straight oriented states

Let the mirror images of two diagrams differ by a third move, with a disoriented layer of the
isotopy and a straight oriented state. The columns of the projections tie the component between
the oriented states to that at the normal state, through the saddles out of the state with all
three corners changed. Read at canonical colours they show that it is worth one, and with it every
map that carries the projection before the slide to that after it.

## Main results

* `ClarkMorrisonWalker.MirrorThird.straightSquares_eq`;
* `ClarkMorrisonWalker.MirrorThird.homColour_slideEntry_eq_one`,
  `ClarkMorrisonWalker.hasValueOne_of_projections_of_straight`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open UnorientedVirtualTangleDiagram.Triangle (Frame Pair)
open Triangle (ofMirrorThree)
open Sum DisorientedSurface

variable {D D' : LinkDiagram} {M : ReidemeisterThreeData D.mirror D'.mirror}

/-- The surfaces of equal seams are one morphism. -/
theorem stateHom_congr {R : Type} [CommRing R] {ω : Rˣ} {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)}
    {mate mate' : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (h' : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate')
    (e : mate = mate') (join : EndPoint D D' → EndPoint D D' → Prop) :
    stateHom R ω h join = stateHom R ω h' join := by
  subst e
  rfl

/-- Between markless ends two surfaces of true degrees four apart have values in the ratio of
their signs times `-i`. -/
theorem exists_values_of_degree_sub_four {S T : DisorientedSmoothing} [IsEmpty S.Mark]
    [IsEmpty T.Mark] {f g : DisorientedSurface S T} (hf : f.IsUndotted) (hg : g.IsUndotted)
    (hsp : f.Spans) (hsp' : g.Spans) {cS : S.Circle ⊕ S.Mark × Bool → Bool}
    {cT : T.Circle ⊕ T.Mark × Bool → Bool} {s s' r : ℂ} {d d' : ℤ}
    (hw : f.HasWeight cS cT s d) (hw' : g.HasWeight cS cT s' d') (hs : s' = r * s)
    (hd : d' = d - 4) :
    ∃ X : ℂ, X ≠ 0 ∧ f.seamedColour (fun x => cS (inl x)) (fun y => cT (inl y)) = X ∧
      g.seamedColour (fun x => cS (inl x)) (fun y => cT (inl y)) = r * (-Complex.I * X) := by
  obtain ⟨n, hn, hv⟩ := hw.seamedColour_eq hf hsp
  obtain ⟨n', hn', hv'⟩ := hw'.seamedColour_eq hg hsp'
  obtain rfl : n' = n - 1 := by omega
  refine ⟨_, mul_ne_zero hw.sign_ne_zero (zpow_ne_zero n Complex.I_ne_zero), hv, hv'.trans ?_⟩
  rw [hs, zpow_sub_one₀ Complex.I_ne_zero, Complex.inv_I]
  ring

namespace MirrorThird

/-- The crossings are the three corners and those off the triangle. -/
theorem corner_cases (M : ReidemeisterThreeData D.mirror D'.mirror) (x : Fin D.numCrossings) :
    x = (ofMirrorThree M).a ∨ x = (ofMirrorThree M).b ∨ x = (ofMirrorThree M).c ∨
      ∀ j, M.corner j ≠ x := by
  by_cases h : ∀ j, M.corner j ≠ x
  · exact .inr (.inr (.inr h))
  push Not at h
  obtain ⟨j, rfl⟩ := h
  fin_cases j
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl))]

section columns

variable {R : Type} [CommRing R] {ω : Rˣ} {g : ∀ A J, StateHom (D := D) (D' := D) R ω A J}
  {g' : ∀ B' J, StateHom (D := D') (D' := D) R ω B' J}

/-- The component at a straight state and that at the normal state below it, after the edges from
the image of the state with all three corners changed, both go through the state below. -/
theorem straightSquares_eq
    (hg : ∀ A J, (ofMirrorThree M).InSummand J →
      Triangle.IsReverseEntryOf R ω ((ofMirrorThree M).IsRetractEntry R J A) (g A J))
    (hg' : ∀ B' J, (ofMirrorThree M).InSummand J →
      Triangle.IsReverseEntryOf R ω ((ofMirrorThree M).IsSlideEntry R J B') (g' B' J))
    (hgd : ∀ A J, (ofMirrorThree M).InSummand J → ∑ C, edgeMap ω D A C ≫ g C J =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
        g A J₁ ≫ ∑ C, edgeMap ω D J₁ C ≫ g C J)
    (hcol : ∀ B' J, (ofMirrorThree M).InSummand J → ∑ C, edgeMap ω D' B' C ≫ g' C J =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
        g' B' J₁ ≫ ∑ C, edgeMap ω D J₁ C ≫ g C J)
    {a b c : Fin D.numCrossings} (ea : (ofMirrorThree M).a = a) (eb : (ofMirrorThree M).b = b)
    (ec : (ofMirrorThree M).c = c) {T₀ : Finset (Fin D.numCrossings)} (ha : a ∉ T₀) (hb : b ∉ T₀)
    (hc : c ∉ T₀) {p : Fin D.numCrossings ≃ Fin D'.numCrossings}
    (ep : (ofMirrorThree M).position = p) :
    edgeMap ω D' (T₀.image p) ((insert a T₀).image p) ≫
        edgeMap ω D' ((insert a T₀).image p) ((insert c (insert a T₀)).image p) ≫
          g' ((insert c (insert a T₀)).image p) (insert c (insert b T₀)) =
      -(g' (T₀.image p) T₀ ≫ edgeMap ω D T₀ (insert b T₀) ≫
          edgeMap ω D (insert b T₀) (insert c (insert b T₀))) ∧
    edgeMap ω D' (T₀.image p) ((insert a T₀).image p) ≫
        edgeMap ω D' ((insert a T₀).image p) ((insert a (insert b T₀)).image p) ≫
          g' ((insert a (insert b T₀)).image p) (insert a (insert b T₀)) =
      -(g' (T₀.image p) T₀ ≫ edgeMap ω D T₀ (insert b T₀) ≫
          edgeMap ω D (insert b T₀) (insert a (insert b T₀))) := by
  subst ea eb ec ep
  obtain ⟨hab, hac, hbc⟩ : (ofMirrorThree M).a ≠ (ofMirrorThree M).b ∧
      (ofMirrorThree M).a ≠ (ofMirrorThree M).c ∧ (ofMirrorThree M).b ≠ (ofMirrorThree M).c :=
    M.crossing_ne
  set a := (ofMirrorThree M).a
  set b := (ofMirrorThree M).b
  set c := (ofMirrorThree M).c
  set O := insert c (insert b T₀) with hO
  have hst : (ofMirrorThree M).IsStraight O := ⟨decide_eq_true (Finset.mem_insert_self _ _),
    decide_eq_false (by simp [hO, a, b, c, hac, hab, ha] : a ∉ O),
    decide_eq_true (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) : b ∈ O)⟩
  have hOb : O.erase b = insert c T₀ := by
    rw [hO, Finset.erase_insert_of_ne hbc.symm, Finset.erase_insert hb]
  have htog : (ofMirrorThree M).toggle O = insert c (insert a T₀) := by
    rw [toggle_eq hst, hOb, Finset.insert_comm]
  have hbig := FormalComparison.edgeMap_add_correction_eq_zero M
    (fun J hJ => retractEntry_self hg hJ)
    (fun A J hJ hA hno => retractEntry_eq_zero hg hJ hA fun hs e => hno ⟨hs, e⟩) hgd hst
  rw [hOb, htog] at hbig
  have hcS₂ : c ∉ insert a T₀ := by simp [hac.symm, hc]
  have hcN : c ∉ insert a (insert b T₀) := by simp [hac.symm, hbc.symm, hc]
  have hne : ¬IsEdge (insert a T₀) O := fun e => by
    have := e.1 (Finset.mem_insert_self a T₀)
    simp [hO, hac, hab, ha] at this
  have hstr := straightColumn_eq hg hg' hcol hst hcS₂ hne fun e => hne ⟨fun x hx =>
      (ofMirrorThree M).position.injective.mem_finset_image.1 (e.1 (Finset.mem_image_of_mem _ hx)),
      by
        have := e.2
        rwa [Finset.card_image_of_injective _ (ofMirrorThree M).position.injective,
          Finset.card_image_of_injective _ (ofMirrorThree M).position.injective] at this⟩
  rw [htog] at hstr
  have sq₁ := edgeMap_square (R := R) (ω := ω) ha hc hac
  have sq₂ := edgeMap_square (R := R) (ω := ω) hb hc hbc
  have sq₃ := edgeMap_square (R := R) (ω := ω) hb ha hab.symm
  have sq₁' : edgeMap ω D T₀ (insert a T₀) ≫ edgeMap ω D (insert a T₀) (insert c (insert a T₀)) =
      -(edgeMap ω D T₀ (insert c T₀) ≫ edgeMap ω D (insert c T₀) (insert c (insert a T₀))) := by
    rw [sq₁, neg_neg]
  have sq₃' : edgeMap ω D T₀ (insert a T₀) ≫ edgeMap ω D (insert a T₀) (insert a (insert b T₀)) =
      -(edgeMap ω D T₀ (insert b T₀) ≫ edgeMap ω D (insert b T₀) (insert a (insert b T₀))) := sq₃
  constructor
  · rw [hstr, ← Category.assoc, isotopyColumn_eq hg hg' hcol hc hcS₂, Category.assoc,
      ← Category.assoc (edgeMap ω D T₀ (insert a T₀)), sq₁', Preadditive.neg_comp, Category.assoc,
      eq_neg_of_add_eq_zero_right hbig, Preadditive.comp_neg (edgeMap ω D T₀ (insert c T₀)),
      neg_neg, sq₂, Preadditive.comp_neg]
  · rw [isotopyColumn_eq hg hg' hcol hcS₂ hcN, ← Category.assoc,
      isotopyColumn_eq hg hg' hcol hc hcS₂, Category.assoc, sq₃', Preadditive.comp_neg]

end columns

variable {k : PointColouring D}
  {g : ∀ A J, StateHom (D := D) (D' := D) GaussianInt gaussianUnitI A J}
  {g' : ∀ B' J, StateHom (D := D') (D' := D) GaussianInt gaussianUnitI B' J}

/-- With a disoriented isotopy layer and a positive first corner, the component after the slide
between the oriented states is worth one. -/
theorem homColour_slideEntry_eq_one (hc : D.isPositive (ofMirrorThree M).c = false)
    (hA : D.isPositive (ofMirrorThree M).a = true)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hg : ∀ A J, (ofMirrorThree M).InSummand J → Triangle.IsReverseEntryOf GaussianInt gaussianUnitI
      ((ofMirrorThree M).IsRetractEntry GaussianInt J A) (g A J))
    (hg' : ∀ B' J, (ofMirrorThree M).InSummand J →
      Triangle.IsReverseEntryOf GaussianInt gaussianUnitI
        ((ofMirrorThree M).IsSlideEntry GaussianInt J B') (g' B' J))
    (hgd : ∀ A J, (ofMirrorThree M).InSummand J → ∑ C, edgeMap gaussianUnitI D A C ≫ g C J =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
        g A J₁ ≫ ∑ C, edgeMap gaussianUnitI D J₁ C ≫ g C J)
    (hcol : ∀ B' J, (ofMirrorThree M).InSummand J → ∑ C, edgeMap gaussianUnitI D' B' C ≫ g' C J =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
        g' B' J₁ ≫ ∑ C, edgeMap gaussianUnitI D J₁ C ≫ g C J)
    {O : Finset (Fin D.numCrossings)} {O₁ : Finset (Fin D'.numCrossings)}
    (ho : IsOrientedState D O) (ho' : IsOrientedState D' O₁) :
    haveI := ho.isEmpty_mark
    haveI := ho'.isEmpty_mark
    (ofMirrorThree M).IsStraight O ∧ D.isPositive (ofMirrorThree M).b = false ∧
      homColour (X := ⟨disorientedSmoothing D' O₁, stateShift D' O₁⟩)
        (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) (fun _ => false) (fun _ => false)
        (g' O₁ O) = 1 := by
  set a := (ofMirrorThree M).a with ea
  set b := (ofMirrorThree M).b with eb
  set c := (ofMirrorThree M).c with ec
  set p := (ofMirrorThree M).position with ep
  obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := M.crossing_ne
  -- signs and membership
  have hB : D.isPositive b = false := by
    have := M.isPositive_crossingB (show (!D.isPositive c) = true by rw [hc]; rfl)
    change (!D.isPositive b) = !(!D.isPositive a) at this
    rw [hA] at this
    simpa using this
  have hA' : D'.isPositive (p a) = false :=
    (Bool.not_inj (M.isPositive_position 0) : D'.isPositive (p a) = D.isPositive b).trans hB
  have hB' : D'.isPositive (p b) = true :=
    (Bool.not_inj (M.isPositive_position 1) : D'.isPositive (p b) = D.isPositive a).trans hA
  have hC' : D'.isPositive (p c) = false :=
    (Bool.not_inj (M.isPositive_position 2) : D'.isPositive (p c) = D.isPositive c).trans hc
  have hAO : a ∉ O := fun e => by simp [(ho.mem_iff a).1 e] at hA
  have hBO : b ∈ O := (ho.mem_iff b).2 hB
  have hCO : c ∈ O := (ho.mem_iff c).2 hc
  have hst : (ofMirrorThree M).IsStraight O :=
    ⟨decide_eq_true hCO, decide_eq_false hAO, decide_eq_true hBO⟩
  refine ⟨hst, hB, ?_⟩
  obtain ⟨T₀, hbT, hcT, rfl⟩ : ∃ T₀, b ∉ T₀ ∧ c ∉ T₀ ∧ O = insert c (insert b T₀) :=
    ⟨(O.erase b).erase c, by simp, by simp, by
      rw [Finset.insert_comm, Finset.insert_erase (Finset.mem_erase.2 ⟨hbc.symm, hCO⟩),
        Finset.insert_erase hBO]⟩
  have haT : a ∉ T₀ := fun e => hAO (by simp [e])
  set O := insert c (insert b T₀) with hO
  set S := insert b T₀ with hS
  set N := insert a S with hN
  set S₂ := insert a T₀ with hS₂
  set t := insert c S₂ with ht
  have htog : (ofMirrorThree M).toggle O = t := by
    rw [toggle_eq hst, ← eb, ← ea, ht, hS₂, Finset.insert_comm c a, hO,
      Finset.erase_insert_of_ne hbc.symm, Finset.erase_insert hbT]
  have hmem : ∀ {X : Finset (Fin D.numCrossings)} {x}, p x ∈ X.image p ↔ x ∈ X :=
    p.injective.mem_finset_image
  have hoff : ∀ X : Finset (Fin D.numCrossings),
      (∀ x, x ≠ a → x ≠ b → x ≠ c → (x ∈ X ↔ x ∈ T₀)) →
      (∀ x, IsDisorientedAt D X x ↔ x = a ∧ a ∈ X ∨ x = b ∧ b ∉ X ∨ x = c ∧ c ∉ X) ∧
      ∀ x, IsDisorientedAt D' (X.image p) (p x) ↔
        x = a ∧ a ∉ X ∨ x = b ∧ b ∈ X ∨ x = c ∧ c ∉ X := by
    intro X hX
    constructor <;> intro x <;> rcases corner_cases M x with rfl | rfl | rfl | hx
    all_goals try simp [IsDisorientedAt, hmem, ← ea, ← eb, ← ec, hA, hB, hc, hA', hB', hC', hab,
      hac, hbc, hab.symm, hac.symm, hbc.symm]
    all_goals
      have h₀ : x ≠ a := fun e => hx 0 e.symm
      have h₁ : x ≠ b := fun e => hx 1 e.symm
      have h₂ : x ≠ c := fun e => hx 2 e.symm
      have he : D'.isPositive (p x) = D.isPositive x :=
        Bool.not_inj (M.isPositive_of_forall_ne hx)
      have hxT : x ∈ T₀ ↔ D.isPositive x = false :=
        (show x ∈ T₀ ↔ x ∈ O by simp [hO, hS, h₁, h₂]).trans (ho.mem_iff x)
      cases hp : D.isPositive x <;>
        simp [hX x h₀ h₁ h₂, hxT, he, hp, h₀, h₁, h₂]
  have hdS : ∀ x, IsDisorientedAt D S x ↔ x = c := fun x => by
    rw [(hoff S fun y _ hy _ => by simp [hS, hy]).1 x]
    simp [hS, haT, hcT, hab, hbc.symm]
  have hdN := hoff N fun y hy hy' _ => by simp [hN, hS, hy, hy']
  have hdN₁ : ∀ x, IsDisorientedAt D N x ↔ x = a ∨ x = c := fun x => by
    rw [hdN.1 x]; simp [hN, hS, hcT, hac.symm, hbc.symm]
  have hdN₂ : ∀ x, IsDisorientedAt D' (N.image p) (p x) ↔ x = b ∨ x = c := fun x => by
    rw [hdN.2 x]; simp [hN, hS, hcT, hac.symm, hbc.symm]
  have hdS₂ : ∀ x, IsDisorientedAt D' (S₂.image p) (p x) ↔ x = c := fun x => by
    rw [(hoff S₂ fun y hy _ _ => by simp [hS₂, hy]).2 x]
    simp [hS₂, hbT, hcT, hab.symm, hac.symm]
  have hdt : IsOrientedState D' (t.image p) := fun y => by
    obtain ⟨x, rfl⟩ := p.surjective y
    rw [(hoff t fun y h₁ _ h₃ => by simp [ht, hS₂, h₁, h₃]).2 x]
    simp [ht, hS₂, hbT, hbc, hab.symm]
  obtain rfl : O₁ = t.image p := ho'.eq hdt
  have : IsEmpty (StateMark D O) := ho.isEmpty_mark
  have : IsEmpty (StateMark D' (t.image p)) := hdt.isEmpty_mark
  have := ho.isEmpty_mark
  have := hdt.isEmpty_mark
  have hCS : c ∉ S := by simp [hS, hbc.symm, hcT]
  have haS : a ∉ S := by simp [hS, hab, haT]
  have hbS₂ : b ∉ S₂ := by simp [hS₂, hab.symm, hbT]
  have hcS₂ : c ∉ S₂ := by simp [hS₂, hac.symm, hcT]
  have hbN : insert b S₂ = N := Finset.insert_comm _ _ _
  have hedge : ∀ {E : LinkDiagram} {X : Finset (Fin E.numCrossings)} {x}, x ∉ X →
      IsEdge X (insert x X) :=
    fun hx => ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hx⟩
  have himage : ∀ {X : Finset (Fin D.numCrossings)} {x}, x ∉ X →
      IsEdge (X.image p) ((insert x X).image p) := fun {X x} hx => by
    rw [Finset.image_insert]
    exact hedge (fun e => hx (hmem.1 e))
  -- the signs of the edges
  have hlast : ∀ x, x ≠ c → x < c := fun x hx => M.lt_crossingC hx
  have sSO : edgeSign D S O = 1 := by
    rw [hO, edgeSign_insert_eq hCS, Finset.filter_false_of_mem fun x _ e =>
      absurd ((hdS x).1 e.2) e.1.ne']
    rfl
  have sSN : edgeSign D S N = -1 := by
    rw [hN, edgeSign_insert_eq haS, show Finset.univ.filter _ = {c} from ?_]
    · rfl
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hdS]
      exact ⟨And.right, fun e => by subst e; exact ⟨hlast _ hac, rfl⟩⟩
  have sSO' : edgeSign D' (S₂.image p) (t.image p) = 1 := by
    rw [ht, Finset.image_insert (⇑p) c S₂, edgeSign_insert_eq fun e => hcS₂ (hmem.1 e),
      Finset.filter_false_of_mem fun y _ e => ?_]
    · rfl
    · obtain ⟨x, rfl⟩ := p.surjective y
      obtain rfl := (hdS₂ x).1 e.2
      exact lt_irrefl _ e.1
  have sSN' : edgeSign D' (S₂.image p) (N.image p) = -1 := by
    rw [← hbN, Finset.image_insert (⇑p) b S₂, edgeSign_insert_eq fun e => hbS₂ (hmem.1 e),
      show Finset.univ.filter _ = {p c} from ?_]
    · rfl
    · ext y
      obtain ⟨x, rfl⟩ := p.surjective y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hdS₂,
        p.injective.eq_iff]
      exact ⟨And.right, fun e => by subst e; exact ⟨hlast _ hbc, rfl⟩⟩
  -- the columns
  obtain ⟨eqA, eqB⟩ := straightSquares_eq hg hg' hgd hcol ea.symm eb.symm ec.symm haT hbT hcT
    ep.symm
  change edgeMap gaussianUnitI D' (T₀.image p) (S₂.image p) ≫
      edgeMap gaussianUnitI D' (S₂.image p) (t.image p) ≫ g' (t.image p) O =
    -(g' (T₀.image p) T₀ ≫ edgeMap gaussianUnitI D T₀ S ≫ edgeMap gaussianUnitI D S O) at eqA
  change edgeMap gaussianUnitI D' (T₀.image p) (S₂.image p) ≫
      edgeMap gaussianUnitI D' (S₂.image p) (N.image p) ≫ g' (N.image p) N =
    -(g' (T₀.image p) T₀ ≫ edgeMap gaussianUnitI D T₀ S ≫ edgeMap gaussianUnitI D S N) at eqB
  -- the components
  have hnorm : (ofMirrorThree M).IsNormalState N :=
    ⟨decide_eq_false (by simp [← ec, hN, hS, hcT, hac.symm, hbc.symm]), by
      rw [if_pos (show D.isPositive (ofMirrorThree M).c = (ofMirrorThree M).isotopyAt from hc)]
      exact ⟨decide_eq_true (by simp [← ea, hN]), decide_eq_true (by simp [← eb, hN, hS])⟩⟩
  have hnot : ¬(ofMirrorThree M).IsCyclic := fun e => by
    have : D.isPositive a = false := e.2
    simp [hA] at this
  have hnf := slideEntry_normalState hg' hc hnorm
  have hloc := isMinimalSeamSurface_normal_mirrorThree M hnorm
  simp only [Triangle.normalMate, if_neg hnot] at hnf hloc
  set σ := (ofMirrorThree M).seamPosition
  replace hnf := hnf.trans (congrArg Neg.neg (stateHom_congr _
    (isSeamPairing_crossingMate σ.symm (N.image p) N) (crossingMate_swap σ N (N.image p)) _))
  have hσ : σ a = p c ∧ σ b = p a ∧ σ c = p b ∧
      ∀ x : Fin D.numCrossings, (∀ j, M.corner j ≠ x) → σ x = p x := by
    have e : σ = ((Equiv.swap a c).trans (Equiv.swap a b)).trans p :=
      if_pos (show D.isPositive (ofMirrorThree M).c = (ofMirrorThree M).isotopyAt from hc)
    refine ⟨?_, ?_, ?_, fun x hx => ?_⟩ <;> rw [e] <;>
      simp [Equiv.swap_apply_of_ne_of_ne, hac.symm, hbc, hbc.symm, hab.symm]
    have hxA : x ≠ a := fun e => hx 0 e.symm
    have hxB : x ≠ b := fun e => hx 1 e.symm
    have hxC : x ≠ c := fun e => hx 2 e.symm
    rw [Equiv.swap_apply_of_ne_of_ne hxA hxC, Equiv.swap_apply_of_ne_of_ne hxA hxB]
  obtain ⟨cO, fO, hfO, hfOu, hgO⟩ :=
    exists_slideEntry hg' (B' := t.image p) (.inr ⟨hst, by rw [htog]⟩)
  have hT₀n : ¬(ofMirrorThree M).IsNormalState T₀ := fun e => by
    obtain ⟨-, e⟩ := e
    rw [if_pos (show D.isPositive (ofMirrorThree M).c = (ofMirrorThree M).isotopyAt from hc)] at e
    exact haT (of_decide_eq_true e.1)
  obtain ⟨c₀, f₀, hf₀, hf₀u, hg₀⟩ := exists_slideEntry hg' (B' := T₀.image p)
    (.inl ⟨decide_eq_false (by rw [← ec]; exact hcT), hT₀n, rfl⟩)
  -- the colours after the slide
  have v₀ : M.mirrorCorners₃ 0 = b := rfl
  have v₁ : M.mirrorCorners₃ 1 = a := rfl
  have v₂ : M.mirrorCorners₃ 2 = c := rfl
  have hP₂ := (ReidemeisterThreeData.isFramedPair_mirror_of_isStraight hst).2.2
  rw [htog] at hP₂
  have hP₃ := M.isFramedPair_mirror_slide (i := 3) (B := N) (C := N) rfl
    (by simp [ReidemeisterThreeData.mirrorCornerState, Pair.ofMove, hN, hS, v₀, v₁, v₂, hcT,
      hac.symm, hbc.symm])
    (by simp [ReidemeisterThreeData.mirrorSlidCornerState, Pair.ofMove, hN, hS, v₀, v₁, v₂, hcT,
      hac.symm, hbc.symm])
    fun _ _ => Iff.rfl
  have hP₆ := M.isFramedPair_mirror_slide (i := 6) (B := T₀) (C := T₀) rfl
    (by simp [ReidemeisterThreeData.mirrorCornerState, Pair.ofMove, v₀, v₁, v₂, haT, hbT, hcT])
    (by simp [ReidemeisterThreeData.mirrorSlidCornerState, Pair.ofMove, v₀, v₁, v₂, haT, hbT, hcT])
    fun _ _ => Iff.rfl
  obtain ⟨k', hk', hkk⟩ := hP₂.exists_colour (finCongr M.numFreeCircles_eq) hk
  have hcolO := hP₂.isColouredBy_of_isMinimalSeamSurface_mirror hk hk' hkk hfO
  have hcolN := hP₃.isColouredBy_of_isMinimalSeamSurface_mirror hk hk' hkk hloc
  have hcol₀ := hP₆.isColouredBy_of_isMinimalSeamSurface_mirror hk hk' hkk hf₀
  obtain ⟨mateO, hmO, -, -, -, rfl, hχO⟩ := hfO
  obtain rfl : mateO = crossingMate p O (t.image p) := funext fun m => isEmptyElim m
  obtain ⟨mate₀, hm₀, -, -, -, rfl, -⟩ := hf₀
  obtain ⟨_, _, -, -, -, -, hχN⟩ := hloc
  replace hg₀ := hg₀.trans (congrArg (c₀ • ·) (ofSurface_reverse_stateSurface hm₀ hf₀u))
  replace hgO := hgO.trans (congrArg (cO • ·) ((ofSurface_reverse_stateSurface hmO hfOu).trans
    (stateHom_congr _ (isSeamPairing_crossingMate p.symm (t.image p) O)
      (crossingMate_swap p O (t.image p)) _)))
  have cf₀ := (isHomeomorphic_reverse_stateSurface hm₀ hm₀.swap
    (join' := fun z z' => (ofMirrorThree M).slideOuter z'.swap z.swap)
    (fun m => congrArg (fun o => (mate₀ o).swap) (Sum.swap_swap m))
    fun _ _ => Iff.rfl).isColouredBy hcol₀.reverse
  set φ' := finCongr M.numFreeCircles_eq
  have hwO := hP₂.hasWeight_reverse_slide φ' (M.mirror_slideOuter_iff hP₂) rfl (by decide)
    (by decide) (fun x => iff_of_false (hdt _) (ho _)) hχO hcolO
  have hσdis : ∀ x, IsDisorientedAt D' (N.image p) (σ x) ↔ IsDisorientedAt D N x := fun x => by
    rcases corner_cases M x with rfl | rfl | rfl | hx
    · rw [← ea, hσ.1, hdN₁, hdN₂]
      simp
    · rw [← eb, hσ.2.1, hdN₁, hdN₂]
      simp [hab, hac, hab.symm, hbc]
    · rw [← ec, hσ.2.2.1, hdN₁, hdN₂]
      simp
    · rw [hσ.2.2.2 x hx, hdN₁, hdN₂]
      have hxA : x ≠ a := fun e => hx 0 e.symm
      have hxB : x ≠ b := fun e => hx 1 e.symm
      simp [hxA, hxB]
  have hwN := hP₃.hasWeight_reverse_slide φ' (M.mirror_slideOuter_iff hP₃) rfl (by decide)
    (by decide) hσdis hχN hcolN
  have hspO := hP₂.spansFromBelow_swap φ' (M.mirror_slideOuter_iff hP₂) (by decide)
    (isSeamPairing_crossingMate p.symm (t.image p) O)
  have hspN := hP₃.spansFromBelow_swap φ' (M.mirror_slideOuter_iff hP₃) (by decide)
    (isSeamPairing_crossingMate σ.symm (N.image p) N)
  have hsp₀ := hP₆.spansFromBelow_swap φ' (M.mirror_slideOuter_iff hP₆) (by decide) hm₀.swap
  -- the saddles
  set dS := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) T₀ S) (samePoint D)
  set dSO := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) S O) (samePoint D)
  set dSN := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) S N) (samePoint D)
  set dNS := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) N S) (samePoint D)
  set dS' := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (T₀.image p) (S₂.image p))
    (samePoint D')
  set dSO' := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (S₂.image p) (t.image p))
    (samePoint D')
  set dSN' := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (S₂.image p) (N.image p))
    (samePoint D')
  set r₂ := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (t.image p) (S₂.image p))
    (samePoint D')
  set r₁ := stateSurface (isSeamPairing_crossingMate (Equiv.refl _) (S₂.image p) (T₀.image p))
    (samePoint D')
  set fr := stateSurface (isSeamPairing_crossingMate p.symm (t.image p) O)
    fun z z' => (ofMirrorThree M).slideOuter z'.swap z.swap
  set nr := stateSurface (isSeamPairing_crossingMate σ.symm (N.image p) N)
    fun z z' => (ofMirrorThree M).slideOuter z'.swap z.swap
  set f₀r := stateSurface hm₀.swap fun z z' => (ofMirrorThree M).slideOuter z'.swap z.swap
  have wSO : dSO.HasWeight (stateColour k S) (stateColour k O) 1 (-2) :=
    hasWeight_saddle hk (isDisorientedAt_insert_iff hCS)
  have wSN : dSN.HasWeight (stateColour k S) (stateColour k N) 1 (-2) :=
    hasWeight_saddle hk (isDisorientedAt_insert_iff haS)
  have wNS : dNS.HasWeight (stateColour k N) (stateColour k S) 1 (-2) :=
    hasWeight_saddle hk fun x => iff_comm.trans (isDisorientedAt_insert_iff haS x)
  have wSO' : dSO'.HasWeight (stateColour k' (S₂.image p)) (stateColour k' (t.image p)) 1 (-2) :=
    hasWeight_saddle hk' fun x => by
      rw [ht, Finset.image_insert (⇑p) c S₂]
      exact isDisorientedAt_insert_iff (fun e => hcS₂ (hmem.1 e)) x
  have wSN' : dSN'.HasWeight (stateColour k' (S₂.image p)) (stateColour k' (N.image p)) 1 (-2) :=
    hasWeight_saddle hk' fun x => by
      rw [← hbN, Finset.image_insert (⇑p) b S₂]
      exact isDisorientedAt_insert_iff (fun e => hbS₂ (hmem.1 e)) x
  have hdT' : ∀ x, (IsDisorientedAt D' (T₀.image p) x ↔ IsDisorientedAt D' (S₂.image p) x) ↔
      x ≠ p a := fun x => by
    rw [hS₂, Finset.image_insert (⇑p) a T₀]
    exact isDisorientedAt_insert_iff (fun e => haT (hmem.1 e)) x
  have cr₂ : r₂.IsColouredBy (stateColour k' (t.image p)) (stateColour k' (S₂.image p)) :=
    (hasWeight_saddle hk' fun x => by
      rw [ht, Finset.image_insert (⇑p) c S₂]
      exact iff_comm.trans (isDisorientedAt_insert_iff (fun e => hcS₂ (hmem.1 e)) x)).isColouredBy
  have cr₁ : r₁.IsColouredBy (stateColour k' (S₂.image p)) (stateColour k' (T₀.image p)) :=
    (hasWeight_saddle hk' fun x => iff_comm.trans (hdT' x)).isColouredBy
  have cdS' : dS'.IsColouredBy (stateColour k' (T₀.image p)) (stateColour k' (S₂.image p)) :=
    (hasWeight_saddle hk' hdT').isColouredBy
  have cdS : dS.IsColouredBy (stateColour k T₀) (stateColour k S) :=
    (hasWeight_saddle hk (isDisorientedAt_insert_iff hbT)).isColouredBy
  -- the two lower parts and their weights
  set G := (r₂.stack r₁).stack dS'
  set H := ((r₂.stack r₁).stack f₀r).stack dS
  obtain ⟨s₁, d₁, wG⟩ := ((cr₂.stack cr₁).stack cdS').exists_hasWeight
  obtain ⟨s₂, d₂, wH⟩ := (((cr₂.stack cr₁).stack cf₀).stack cdS).exists_hasWeight
  change G.HasWeight _ _ _ _ at wG
  change H.HasWeight _ _ _ _ at wH
  have huc' : ∀ y, IsDisorientedAt D' (S₂.image p) y → y = p c := fun y hy => by
    obtain ⟨x, rfl⟩ := p.surjective y
    rw [(hdS₂ x).1 hy]
  have huc : ∀ x, IsDisorientedAt D S x → x = c := fun x => (hdS x).1
  have capG : G.IsCapped := isCapped_of_forall G huc'
  have capH : H.IsCapped := isCapped_of_forall H huc
  have spG : G.SpansFromBelow :=
    (spansFromBelow_saddle.stack spansFromBelow_saddle).stack spansFromBelow_saddle
  have spH : H.SpansFromBelow :=
    ((spansFromBelow_saddle.stack spansFromBelow_saddle).stack hsp₀).stack spansFromBelow_saddle
  have spA₁ : (G.stack dSO').SpansFromBelow := spG.stack spansFromBelow_saddle
  have spA : ((G.stack dSO').stack fr).SpansFromBelow := spA₁.stack hspO
  have spB₁ : (G.stack dSN').SpansFromBelow := spG.stack spansFromBelow_saddle
  have spB₂ : ((G.stack dSN').stack nr).SpansFromBelow := spB₁.stack hspN
  have spB₃ : (((G.stack dSN').stack nr).stack dNS).SpansFromBelow :=
    spB₂.stack spansFromBelow_saddle
  have spB : ((((G.stack dSN').stack nr).stack dNS).stack dSO).SpansFromBelow :=
    spB₃.stack spansFromBelow_saddle
  have spC : (H.stack dSO).SpansFromBelow := spH.stack spansFromBelow_saddle
  have spE₁ : (H.stack dSN).SpansFromBelow := spH.stack spansFromBelow_saddle
  have spE₂ : ((H.stack dSN).stack dNS).SpansFromBelow := spE₁.stack spansFromBelow_saddle
  have spE : (((H.stack dSN).stack dNS).stack dSO).SpansFromBelow :=
    spE₂.stack spansFromBelow_saddle
  have hcS : IsDisorientedAt D S c := (hdS c).2 rfl
  have hcS' : IsDisorientedAt D' (S₂.image p) (p c) := (hdS₂ c).2 rfl
  have haN : IsDisorientedAt D N a := (hdN₁ a).2 (.inl rfl)
  have wA₁ := wG.stack_capped capG wSO' spA₁.spans hcS' huc'
  have capA₁ : (G.stack dSO').IsCapped := fun m => isEmptyElim m
  have wA := wA₁.stack_crossings capA₁ hwO spA.spans
  rw [Finset.filter_eq_empty_iff.2 (fun r _ => isEmptyElim r), Finset.prod_empty] at wA
  have wB₁ := wG.stack_crossings capG wSN' spB₁.spans
  rw [Finset.filter_eq_empty_iff.2 (fun r _ e => e.2 (show IsDisorientedAt D' (N.image p) r.1.1 by
    rw [huc' _ r.1.2]; exact (hdN₂ c).2 (.inr rfl))), Finset.prod_empty] at wB₁
  have wB₂ := wB₁.stack_crossings capG.stack hwN spB₂.spans
  rw [Finset.filter_eq_empty_iff.2 (fun r _ e => e.2 ((hσdis (σ.symm r.1.1)).1 (by
    rw [σ.apply_symm_apply]; exact r.1.2))), Finset.prod_empty] at wB₂
  have wB₃ := wB₂.stack_crossings capG.stack.stack wNS spB₃.spans
  have hone : ∀ F : StateMark D N → ℂ, ∏ r ∈ Finset.univ.filter (fun r : StateMark D N =>
      r.2 = true ∧ ¬IsDisorientedAt D S ((Equiv.refl _) r.1.1)), F r = F (⟨a, haN⟩, true) := by
    intro F
    refine Finset.prod_eq_single_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, fun e => hac ((hdS a).1 e)⟩) ?_
    rintro ⟨⟨x, hx⟩, u⟩ hr hne
    obtain ⟨-, rfl, hx'⟩ := Finset.mem_filter.1 hr
    rcases (hdN₁ x).1 hx with rfl | rfl
    · exact absurd rfl hne
    · exact absurd hcS hx'
  rw [hone] at wB₃
  have wB := wB₃.stack_capped capG.stack.stack.stack wSO spB.spans hcS huc
  have wC := wH.stack_capped capH wSO spC.spans hcS huc
  have wE₁ := wH.stack_crossings capH wSN spE₁.spans
  rw [Finset.filter_eq_empty_iff.2 (fun r _ e => e.2 (show IsDisorientedAt D N r.1.1 by
    rw [huc _ r.1.2]; exact (hdN₁ c).2 (.inr rfl))), Finset.prod_empty] at wE₁
  have wE₂ := wE₁.stack_crossings capH.stack wNS spE₂.spans
  rw [hone] at wE₂
  have wE := wE₂.stack_capped capH.stack.stack wSO spE.spans hcS huc
  -- the two signs
  set εc := fringeSign (stateColour k S (inr ((⟨c, hcS⟩, true), true))) with hεc
  set εa := fringeSign (stateColour k N (inr ((⟨a, haN⟩, true), true)))
  have hsign : fringeSign (stateColour k' (S₂.image p) (inr ((⟨p c, hcS'⟩, true), true))) =
      -εc := by
    obtain ⟨x, hx⟩ := exists_cornerSlot_eq M.mirrorThreeFrame.clockwise M.mirrorCorners₃
      M.mirrorBase (z := (c, (1 : Fin 4))) (k := 2) rfl
    have h2 : x.1 = 2 := M.mirrorCorners₃.injective (congrArg Prod.fst hx)
    have e := hP₂.colour_cornerSlot_eq φ' hk hk' hkk x
    rw [hx] at e
    have hx' : cornerSlot M.mirrorThreeFrame.clockwise M.mirrorSlidCorners₃ M.mirrorSlidBase x =
        (p c, (1 : Fin 4) + 2) := by
      refine Prod.ext ?_ ?_
      · show M.mirrorSlidCorners₃ x.1 = _
        rw [h2, M.mirrorSlidCorners₃_apply]
        rfl
      · have hx₂ : M.mirrorBase x.1 + orientSlot M.mirrorThreeFrame.clockwise x.2 = 1 :=
          congrArg Prod.snd hx
        show M.mirrorSlidBase x.1 + orientSlot M.mirrorThreeFrame.clockwise x.2 = (1 : Fin 4) + 2
        rw [← hx₂, M.mirrorSlidBase_eq]
        exact add_right_comm _ _ _
    rw [hx', colour_add_two hk' (p c, 1)] at e
    rw [hεc, stateColour_eq hk'.toIsColoured (liesOn_markSlot _),
      stateColour_eq hk.toIsColoured (liesOn_markSlot _)]
    simp only [markSlot, hC', hc, Bool.false_eq_true, if_false, cond_true, fringeSign, ← e]
    cases k' (inl (p c, (1 : Fin 4))) <;> simp
  rw [hsign] at wA
  simp only [mul_one, add_zero] at wA wB wC wE
  -- the values
  have uo : ∀ {E E' : LinkDiagram} {X : Finset (Fin E.numCrossings)}
      {X' : Finset (Fin E'.numCrossings)} {mate : StateMark E X ⊕ StateMark E' X' → _}
      (hm : IsSeamPairing (S := disorientedSmoothing E X) (T := disorientedSmoothing E' X') mate)
      (join : EndPoint E E' → EndPoint E E' → Prop), (stateSurface hm join).IsUndotted :=
    fun hm join => isUndotted_ofLinks hm _
  have uG : G.IsUndotted := ((uo _ _).stack (uo _ _)).stack (uo _ _)
  have uH : H.IsUndotted := (((uo _ _).stack (uo _ _)).stack (uo _ _)).stack (uo _ _)
  obtain ⟨X, hX, hvA, hvB⟩ := exists_values_of_degree_sub_four ((uG.stack (uo _ _)).stack (uo _ _))
    ((((uG.stack (uo _ _)).stack (uo _ _)).stack (uo _ _)).stack (uo _ _)) spA.spans spB.spans
    wA wB (r := -εa) (by ring) (by ring)
  obtain ⟨Y, -, hvC, hvE⟩ := exists_values_of_degree_sub_four (uH.stack (uo _ _))
    (((uH.stack (uo _ _)).stack (uo _ _)).stack (uo _ _)) spC.spans spE.spans
    wC wE (r := εa) (by ring) (by ring)
  -- read the columns
  have eT : edgeMap gaussianUnitI D' (T₀.image p) (S₂.image p) =
      (edgeSign D' (T₀.image p) (S₂.image p) : GaussianInt) •
      UndottedDisorientedCob.ofSurface dS' (uo _ _) := edgeMap_eq_smul (himage haT)
  have eS : edgeMap gaussianUnitI D T₀ S = (edgeSign D T₀ S : GaussianInt) •
      UndottedDisorientedCob.ofSurface dS (uo _ _) := edgeMap_eq_smul (hedge hbT)
  have eSO : edgeMap gaussianUnitI D S O = UndottedDisorientedCob.ofSurface dSO (uo _ _) := by
    rw [edgeMap_eq_smul (hedge hCS), sSO, Int.cast_one, one_smul]; rfl
  have eSN : edgeMap gaussianUnitI D S N = -UndottedDisorientedCob.ofSurface dSN (uo _ _) := by
    rw [edgeMap_eq_smul (hedge haS), sSN, Int.cast_neg, Int.cast_one, neg_smul, one_smul]; rfl
  have eSO' : edgeMap gaussianUnitI D' (S₂.image p) (t.image p) =
      UndottedDisorientedCob.ofSurface dSO' (uo _ _) := by
    rw [edgeMap_eq_smul (himage hcS₂), sSO', Int.cast_one, one_smul]; rfl
  have eSN' : edgeMap gaussianUnitI D' (S₂.image p) (N.image p) =
      -UndottedDisorientedCob.ofSurface dSN' (uo _ _) := by
    rw [edgeMap_eq_smul (hbN ▸ himage hbS₂), sSN', Int.cast_neg, Int.cast_one, neg_smul, one_smul]
    rfl
  change g' (t.image p) O = cO • UndottedDisorientedCob.ofSurface fr (uo _ _) at hgO
  change g' (T₀.image p) T₀ = c₀ • UndottedDisorientedCob.ofSurface f₀r (uo _ _) at hg₀
  change g' (N.image p) N = -UndottedDisorientedCob.ofSurface nr (uo _ _) at hnf
  set δ := (edgeSign D' (T₀.image p) (S₂.image p) : GaussianInt)
  set γ := (edgeSign D T₀ S : GaussianInt)
  set R₂ := UndottedDisorientedCob.ofSurface (ω := gaussianUnitI)
    (X := ⟨disorientedSmoothing D' (t.image p), stateShift D' (t.image p)⟩)
    (Y := ⟨disorientedSmoothing D' (S₂.image p), stateShift D' (S₂.image p)⟩) r₂ (uo _ _)
  set R₁ := UndottedDisorientedCob.ofSurface (ω := gaussianUnitI)
    (X := ⟨disorientedSmoothing D' (S₂.image p), stateShift D' (S₂.image p)⟩)
    (Y := ⟨disorientedSmoothing D' (T₀.image p), stateShift D' (T₀.image p)⟩) r₁ (uo _ _)
  set x := fun y => stateColour k' (t.image p) (inl y)
  set z := fun y => stateColour k O (inl y)
  have w₁ := congrArg (fun u => homColour x z (R₂ ≫ R₁ ≫ u)) eqA
  have w₂ := congrArg (fun u => homColour x z (R₂ ≫ R₁ ≫ u ≫
    UndottedDisorientedCob.ofSurface (ω := gaussianUnitI)
      (X := ⟨disorientedSmoothing D N, stateShift D N⟩)
      (Y := ⟨disorientedSmoothing D S, stateShift D S⟩) dNS (uo _ _) ≫
    UndottedDisorientedCob.ofSurface (ω := gaussianUnitI)
      (X := ⟨disorientedSmoothing D S, stateShift D S⟩)
      (Y := ⟨disorientedSmoothing D O, stateShift D O⟩) dSO (uo _ _))) eqB
  simp only [eT, eS, eSO, eSN, eSO', eSN', hgO, hg₀, hnf, Linear.smul_comp, Linear.comp_smul,
    Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, smul_smul, map_neg,
    homColour_smul, R₁, R₂] at w₁ w₂
  simp only [← Category.assoc] at w₁ w₂
  simp only [ofSurface_comp_ofSurface, homColour_ofSurface] at w₁ w₂
  rw [show ((((r₂.stack r₁).stack dS').stack dSO').stack fr).seamedColour x z = X from hvA,
    show ((((r₂.stack r₁).stack f₀r).stack dS).stack dSO).seamedColour x z = Y from hvC] at w₁
  rw [show ((((((r₂.stack r₁).stack dS').stack dSN').stack nr).stack dNS).stack dSO).seamedColour
      x z = _ from hvB,
    show ((((((r₂.stack r₁).stack f₀r).stack dS).stack dSN).stack dNS).stack dSO).seamedColour
      x z = _ from hvE] at w₂
  -- solve for the component
  have hεa : εa ≠ 0 := by simp only [εa, fringeSign]; split <;> norm_num
  have hδ : GaussianInt.toComplex δ ≠ 0 := by
    simp only [δ, map_intCast, Int.cast_ne_zero, edgeSign]
    exact pow_ne_zero _ (by norm_num)
  have hXY : GaussianInt.toComplex δ * X + GaussianInt.toComplex (c₀ * γ) * Y = 0 := by
    refine (mul_eq_zero.1 (?_ : εa * Complex.I * _ = 0)).resolve_left
      (mul_ne_zero hεa Complex.I_ne_zero)
    simp only [map_mul] at w₂ ⊢
    linear_combination w₂
  have hcO : GaussianInt.toComplex cO = 1 := by
    refine mul_right_cancel₀ (mul_ne_zero hδ hX) ?_
    rw [one_mul]
    simp only [map_mul] at w₁ hXY
    linear_combination w₁ - hXY
  rw [hgO, homColour_smul, hcO, one_mul]
  exact homColour_stateHom (isSeamPairing_crossingMate p.symm (t.image p) O) _

end MirrorThird

/-- Every map that carries the projection before the slide to that after it is worth one, if the
oriented state is straight. -/
theorem hasValueOne_of_projections_of_straight {h : IsSquareZero GaussianInt gaussianUnitI D}
    {h' : IsSquareZero GaussianInt gaussianUnitI D'} {k : PointColouring D}
    (hc : D.isPositive (ofMirrorThree M).c = false)
    (hA : D.isPositive (ofMirrorThree M).a = true)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (ψ : disorientedComplex D' h' ⟶ disorientedComplex D h)
    (g : ∀ A J, StateHom (D := D) (D' := D) GaussianInt gaussianUnitI A J)
    (g' : ∀ B' J, StateHom (D := D') (D' := D) GaussianInt gaussianUnitI B' J)
    (hg : ∀ A J, (ofMirrorThree M).InSummand J → Triangle.IsReverseEntryOf GaussianInt gaussianUnitI
      ((ofMirrorThree M).IsRetractEntry GaussianInt J A) (g A J))
    (hg' : ∀ B' J, (ofMirrorThree M).InSummand J →
      Triangle.IsReverseEntryOf GaussianInt gaussianUnitI
        ((ofMirrorThree M).IsSlideEntry GaussianInt J B') (g' B' J))
    (hgd : ∀ A J, (ofMirrorThree M).InSummand J → ∑ C, edgeMap gaussianUnitI D A C ≫ g C J =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
        g A J₁ ≫ ∑ C, edgeMap gaussianUnitI D J₁ C ≫ g C J)
    (hcol : ∀ B' J, (ofMirrorThree M).InSummand J → ∑ C, edgeMap gaussianUnitI D' B' C ≫ g' C J =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
        g' B' J₁ ≫ ∑ C, edgeMap gaussianUnitI D J₁ C ≫ g C J)
    (hinv : ∀ B' J, (ofMirrorThree M).InSummand J → ∑ A, mapEntry ψ B' A ≫ g A J = g' B' J) :
    HasValueOne ψ := by
  set a := (VirtualTangleDiagram.ofLinkDiagram D).orientedLayer
  set a' := (VirtualTangleDiagram.ofLinkDiagram D').orientedLayer
  have ho : IsOrientedState D a.1 := isOrientedState_orientedState D
  have ho' : IsOrientedState D' a'.1 := isOrientedState_orientedState D'
  have := ho.isEmpty_mark
  have := ho'.isEmpty_mark
  have : IsEmpty (StateMark D a.1) := ho.isEmpty_mark
  obtain ⟨hst, hB, hone⟩ := MirrorThird.homColour_slideEntry_eq_one hc hA hk hg hg' hgd hcol ho ho'
  have hsum := (Finset.sum_eq_add_of_mem (f := fun A => mapEntry ψ a'.1 A ≫ g A a.1) a.1
      ((ofMirrorThree M).toggle a.1) (Finset.mem_univ _) (Finset.mem_univ _)
      (MirrorThird.toggle_ne hst).symm fun X _ hX => by
      rw [MirrorThird.retractEntry_eq_zero hg (.inr hst) hX.1 fun _ => hX.2,
        Limits.comp_zero]).symm.trans (hinv a'.1 a.1 (.inr hst))
  rw [MirrorThird.retractEntry_self hg (.inr hst), Category.comp_id] at hsum
  obtain ⟨c, f, hf, hfu, hgt⟩ := MirrorThird.exists_retractEntry hg hst
  obtain ⟨mate, hm, -, -, -, rfl, -⟩ := hf
  rw [hgt, Linear.comp_smul] at hsum
  rw [← hsum, map_add, homColour_smul,
    homColour_comp_ofSurface_eq_zero hfu (not_isColouredBy_reverse_toggle hst hB hm), mul_zero,
    add_zero, EmptyMovie.mapEntry_eq a'.2 a.2] at hone
  exact hone

end Canon.ClarkMorrisonWalker

end
