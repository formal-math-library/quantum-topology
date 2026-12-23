import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SlotEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.TrianglePiece

/-!
# Rows in one piece of a cut

A row of morphisms out of a state of one piece gives, with the signs of the cuts, a row out of a
state of the cut diagram, and the map of a chain map in that piece carries such rows as the chain
map does. A renaming in the piece gives the surface that links each point to its image, and a
saddle beside discs the surface that links the points across the edge away from the small circle.

## Main results

* `Canon.BarNatan.Cut.sum_slot_row`;
* `Canon.BarNatan.Cut.slotEntry_relabel_eq_pointSurface`,
  `Canon.BarNatan.Cut.slotEntry_saddleDiscs_eq_pointSurface`.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UnorientedVirtualTangleDiagram VirtualTangleDiagram Sum

/-- Reading a state along two equalities is reading it along their composite. -/
theorem castState_castState {n : ℕ} {P Q S : VirtualTangleDiagram n} (h : P = Q) (h' : Q = S)
    (B : Finset (Fin P.numCrossings)) :
    castState h' (castState h B) = castState (h.trans h') B := by
  subst h h'
  simp only [castState_self]

section Same

variable {d : ℕ} {k : Fin d → ℕ} {T T' : ∀ i, VirtualTangleDiagram (k i)} {R : Type} [CommRing R]
  (hT : ∀ i, (T i).IsPlanar) (hT' : ∀ i, (T' i).IsPlanar)
  {B : ∀ i, Finset (Fin (T i).numCrossings)} {B' : ∀ i, Finset (Fin (T' i).numCrossings)}
  {i : Fin d} (h : T i = T' i) (hB : B' i = castState h (B i))

include hB

/-- An unchanged piece renames the circles along the equality. -/
theorem exists_sameEntry_relabel :
    ∃ (θ : (stateSmoothing (hT i) (B i)).Circle ≃ (stateSmoothing (hT' i) (B' i)).Circle)
      (hm : (stateSmoothing (hT' i) (B' i)).matching = (stateSmoothing (hT i) (B i)).matching),
      (∀ q, Smoothing.Component.map θ hm (stateComponent (hT i) (B i) (castSpot h q)) =
        stateComponent (hT' i) (B' i) q) ∧
      sameEntry R hT hT' B B' i = (UndottedCob.relabelIso θ hm).hom := by
  let a : Σ s, (((T i).bracket R (hT i)).X s).ι :=
    ⟨((B i).card : ℤ) - (T i).numNegative, (⟨B i, rfl⟩ : (T i).Layer _)⟩
  let b : Σ s, (((T' i).bracket R (hT' i)).X s).ι :=
    ⟨((B' i).card : ℤ) - (T' i).numNegative, (⟨B' i, rfl⟩ : (T' i).Layer _)⟩
  obtain ⟨θ, hm, hq, he, -⟩ := (homEntry_eqToHom h (hT i) (hT' i)
    (show (T i).bracket R (hT i) = (T' i).bracket R (hT' i) by simp only [h]) a b).2 hB
  refine ⟨θ, hm, hq, Eq.trans ?_ he⟩
  refine Eq.trans ?_ (((Category.id_comp _).trans (Category.comp_id _)).symm.trans
    ((homEntry_sameMap hT hT' h B B' a b rfl rfl).symm.trans (by rw [sameMap, dif_pos h])))
  rfl

/-- An unchanged piece, as data of an edge with no change. -/
theorem exists_sameEntry_sweep {Bₛ B₂ : Finset (Fin (T' i).numCrossings)} (hs : Bₛ = B' i)
    (h₂ : B₂ = B' i) :
    ∃ (θ : (stateSmoothing (hT i) (B i)).Circle ≃ (stateSmoothing (hT' i) Bₛ).Circle)
      (hm : (stateSmoothing (hT' i) Bₛ).matching = (stateSmoothing (hT i) (B i)).matching)
      (g : (stateSmoothing (hT' i) B₂).Circle → (stateSmoothing (hT' i) (B' i)).Circle)
      (hmg : (stateSmoothing (hT' i) (B' i)).matching = (stateSmoothing (hT' i) B₂).matching)
      (F : Cobordism (stateSmoothing (hT i) (B i)) (stateSmoothing (hT' i) (B' i)))
      (hF : F.IsUndotted),
      (∀ q, Smoothing.Component.map θ hm (stateComponent (hT i) (B i) (castSpot h q)) =
        stateComponent (hT' i) Bₛ q) ∧
      (∀ w, Smoothing.Component.rename g hmg (stateComponent (hT' i) B₂ w) =
        stateComponent (hT' i) (B' i) w) ∧
      Function.Bijective g ∧
      F.components = (sweepComponents (hT' i) Bₛ B₂).map (ComponentData.map
          (atomMap (S := stateSmoothing (hT i) (B i)) (T := stateSmoothing (hT' i) (B' i))
            θ.symm g id)) +
        ({X | X ∉ Set.range g} : Finset _).val.map (fun X => ⟨{inr (inl X)}, 1, 0⟩) ∧
      sameEntry R hT hT' B B' i = UndottedCob.ofCobordism F hF := by
  let a : Σ s, (((T i).bracket R (hT i)).X s).ι :=
    ⟨((B i).card : ℤ) - (T i).numNegative, (⟨B i, rfl⟩ : (T i).Layer _)⟩
  let b : Σ s, (((T' i).bracket R (hT' i)).X s).ι :=
    ⟨((B' i).card : ℤ) - (T' i).numNegative, (⟨B' i, rfl⟩ : (T' i).Layer _)⟩
  obtain ⟨θ, hm, g, hmg, F, hF, hq, hg, hbij, hc, he⟩ := exists_sweepData_same h (hT i) (hT' i)
    (show (T i).bracket R (hT i) = (T' i).bracket R (hT' i) by simp only [h]) a b hB hs h₂
  refine ⟨θ, hm, g, hmg, F, hF, hq, hg, hbij, hc, Eq.trans ?_ he⟩
  refine Eq.trans ?_ (((Category.id_comp _).trans (Category.comp_id _)).symm.trans
    ((homEntry_sameMap hT hT' h B B' a b rfl rfl).symm.trans (by rw [sameMap, dif_pos h])))
  rfl

end Same

namespace Cut

section Layers

variable {d : ℕ} {k : Fin d → ℕ} {T T' : ∀ i, VirtualTangleDiagram (k i)} {R : Type} [CommRing R]
  {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar} {i₀ : Fin d}

/-- The summands of changed pieces that agree away from the hole with a given one are listed by
the states of the piece there in the degree of the given one. -/
theorem exists_layers_agreeing (h : ∀ i, i ≠ i₀ → T i = T' i) {r : ℤ}
    (x : TensorLayer R T hT r) :
    ∃ ζ : (T' i₀).Layer (x.1 i₀).1 → TensorLayer R T' hT' r, Function.Injective ζ ∧
      (∀ a, (∀ i (hi : i ≠ i₀),
          summandState ((ζ a).1 i) = castState (h i hi) (summandState (x.1 i))) ∧
        (ζ a).1 i₀ = ⟨(x.1 i₀).1, a⟩) ∧
      ∀ z : TensorLayer R T' hT' r,
        (∀ i (hi : i ≠ i₀), summandState (z.1 i) = castState (h i hi) (summandState (x.1 i))) →
          z ∈ Set.range ζ := by
  classical
  set s := (x.1 i₀).1
  have hex : ∀ a : (T' i₀).Layer s, ∃ z : TensorLayer R T' hT' r,
      (∀ i (hi : i ≠ i₀), summandState (z.1 i) = castState (h i hi) (summandState (x.1 i))) ∧
        z.1 i₀ = ⟨s, a⟩ := by
    intro a
    let Z : ∀ i, Σ t, (((T' i).bracket R (hT' i)).X t).ι := fun i =>
      if hi : i = i₀ then hi ▸ ⟨s, a⟩
      else ⟨(x.1 i).1, (⟨castState (h i hi) (summandState (x.1 i)), by
        refine Eq.trans ?_ (summandState_degree (x.1 i))
        rw [castState, Finset.card_map,
          congrArg (fun P : VirtualTangleDiagram (k i) => P.numNegative) (h i hi)]⟩ :
            (T' i).Layer (x.1 i).1)⟩
    refine ⟨⟨Z, Eq.trans (Finset.sum_congr rfl fun i _ => ?_) x.2⟩, fun i hi => ?_, dif_pos rfl⟩
    · by_cases hi : i = i₀
      · subst hi
        simp only [Z, dif_pos]
        rfl
      · simp only [Z, dif_neg hi]
    · show summandState (Z i) = _
      simp only [Z, dif_neg hi]
  choose ζ hζ hζ₀ using hex
  refine ⟨ζ, fun a a' e => ?_, fun a => ⟨hζ a, hζ₀ a⟩, fun z hz => ?_⟩
  · have := (hζ₀ a).symm.trans ((congrArg (fun z => z.1 i₀) e).trans (hζ₀ a'))
    exact eq_of_heq (Sigma.mk.inj this).2
  have hoff : ∀ i, i ≠ i₀ → (z.1 i).1 = (x.1 i).1 := fun i hi => by
    rw [← summandState_degree (z.1 i), ← summandState_degree (x.1 i), hz i hi, castState,
      Finset.card_map, congrArg (fun P : VirtualTangleDiagram (k i) => P.numNegative) (h i hi)]
  have hdeg : (z.1 i₀).1 = s := by
    have hz' := (Finset.add_sum_erase Finset.univ (fun j => (z.1 j).1)
      (Finset.mem_univ i₀)).trans z.2
    have hx' := (Finset.add_sum_erase Finset.univ (fun j => (x.1 j).1)
      (Finset.mem_univ i₀)).trans x.2
    rw [Finset.sum_congr rfl fun j hj => hoff j (Finset.ne_of_mem_erase hj)] at hz'
    exact add_right_cancel (hz'.trans hx'.symm)
  obtain ⟨a, ha⟩ : ∃ a, z.1 i₀ = ⟨s, a⟩ := by
    generalize hw : z.1 i₀ = w
    obtain ⟨t, u⟩ := w
    obtain rfl : t = s := (congrArg Sigma.fst hw).symm.trans hdeg
    exact ⟨u, rfl⟩
  refine ⟨a, Subtype.ext (funext fun i => ?_)⟩
  rcases eq_or_ne i i₀ with rfl | hi
  · exact (hζ₀ a).trans ha.symm
  · exact summandState_injective ((hζ a i hi).trans (hz i hi).symm)

end Layers

section Row

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0}
  {T T' T'' : ∀ i, VirtualTangleDiagram (k i)} {D D' D'' : VirtualTangleDiagram 0}
  {R : Type} [CommRing R] {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  {hT'' : ∀ i, (T'' i).IsPlanar}
  (c : Cut A T D) (c' : Cut A T' D') (c'' : Cut A T'' D'') (hD : D.IsPlanar) (hD' : D'.IsPlanar)
  (hD'' : D''.IsPlanar) {i₀ : Fin d}

/-- A sign in the piece is a sign of the entry. -/
theorem slotEntry_neg_one_pow_smul (B : ∀ i, Finset (Fin (T i).numCrossings))
    (B' : ∀ i, Finset (Fin (T' i).numCrossings)) (m : ℕ)
    (u : (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT' i₀) (B' i₀)⟩) :
    c.slotEntry c' hD hD' B B' (((-1) ^ m : R) • u) =
      ((-1) ^ m : R) • c.slotEntry c' hD hD' B B' u := by
  rcases neg_one_pow_eq_or R m with h | h <;> rw [h]
  · rw [one_smul, one_smul]
  · rw [neg_one_smul, neg_one_smul]
    exact map_neg (c.slotEntryHom c' hD hD' B B') u

/-- The map in one piece carries a row given by a row in the piece, with the signs of the cuts,
to the row given by the image of that row. -/
theorem sum_slot_row (h₀ : ∀ i, i ≠ i₀ → T i = T' i) (h₁ : ∀ i, i ≠ i₀ → T' i = T'' i)
    (E : (T' i₀).bracket R (hT' i₀) ⟶ (T'' i₀).bracket R (hT'' i₀))
    (B : ∀ i, Finset (Fin (T i).numCrossings))
    (ℓ : ∀ G, (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT' i₀) G⟩)
    (ℓ' : ∀ G, (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT'' i₀) G⟩)
    (hℓ : ∀ s (b : (T'' i₀).Layer s), ∑ a : (T' i₀).Layer s, ℓ a.1 ≫ (E.f s a b :
      (⟨stateSmoothing (hT' i₀) a.1⟩ : UndottedCob R (k i₀)) ⟶ ⟨stateSmoothing (hT'' i₀) b.1⟩) =
        ℓ' b.1)
    {r : ℤ}
    (L : ∀ A : D'.Layer r,
      (⟨stateSmoothing hD (c.state B)⟩ : UndottedCob R 0) ⟶ ⟨stateSmoothing hD' A.1⟩)
    (L' : ∀ A : D''.Layer r,
      (⟨stateSmoothing hD (c.state B)⟩ : UndottedCob R 0) ⟶ ⟨stateSmoothing hD'' A.1⟩)
    (hL : ∀ z : TensorLayer R T' hT' r,
      ((∀ i (h : i ≠ i₀), summandState (z.1 i) = castState (h₀ i h) (B i)) →
        L (c'.layerEquiv hT' r z) =
          ((-1) ^ (c.exponent B + c'.exponent fun i => summandState (z.1 i)) : R) •
            c.slotEntry c' hD hD' B (fun i => summandState (z.1 i))
              (ℓ (summandState (z.1 i₀)))) ∧
      (¬(∀ i (h : i ≠ i₀), summandState (z.1 i) = castState (h₀ i h) (B i)) →
        L (c'.layerEquiv hT' r z) = 0))
    (hL' : ∀ y : TensorLayer R T'' hT'' r,
      ((∀ i (h : i ≠ i₀),
          summandState (y.1 i) = castState ((h₀ i h).trans (h₁ i h)) (B i)) →
        L' (c''.layerEquiv hT'' r y) =
          ((-1) ^ (c.exponent B + c''.exponent fun i => summandState (y.1 i)) : R) •
            c.slotEntry c'' hD hD'' B (fun i => summandState (y.1 i))
              (ℓ' (summandState (y.1 i₀)))) ∧
      (¬(∀ i (h : i ≠ i₀),
          summandState (y.1 i) = castState ((h₀ i h).trans (h₁ i h)) (B i)) →
        L' (c''.layerEquiv hT'' r y) = 0))
    (A' : D''.Layer r) :
    ∑ A : D'.Layer r, L A ≫ ((c'.map c'' hD' hD'' (slotFamily i₀ E)).f r A A' :
      (⟨stateSmoothing hD' A.1⟩ : UndottedCob R 0) ⟶ ⟨stateSmoothing hD'' A'.1⟩) = L' A' := by
  classical
  obtain ⟨y, rfl⟩ := (c''.layerEquiv (R := R) hT'' r).surjective A'
  rw [← (c'.layerEquiv (R := R) hT' r).sum_comp]
  by_cases hy : ∀ i (h : i ≠ i₀), summandState (y.1 i) = castState ((h₀ i h).trans (h₁ i h)) (B i)
  swap
  · refine (Finset.sum_eq_zero fun z _ => ?_).trans ((hL' y).2 hy).symm
    by_cases hz : ∀ i (h : i ≠ i₀), summandState (z.1 i) = castState (h₀ i h) (B i)
    · simp only [not_forall] at hy
      obtain ⟨i, hi, hne⟩ := hy
      refine (congrArg (_ ≫ ·) (c'.map_slot_entry_eq_zero h₁ c'' hD' hD'' E z y
        (.inl ⟨i, hi, fun e => hne ?_⟩))).trans Limits.comp_zero
      rw [e, hz i hi, castState_castState]
    · exact (congrArg (· ≫ _) ((hL z).2 hz)).trans Limits.zero_comp
  set s := (y.1 i₀).1
  let By : ∀ i, Finset (Fin (T'' i).numCrossings) := fun i => summandState (y.1 i)
  -- the summands that agree with the row away from the hole
  obtain ⟨ζ, hinj, hζ', hrange⟩ := exists_layers_agreeing (hT' := hT')
    (fun i h => (h₁ i h).symm) y
  have hζ : ∀ a i (h : i ≠ i₀), summandState ((ζ a).1 i) = castState (h₀ i h) (B i) :=
    fun a i h => by rw [(hζ' a).1 i h, hy i h, castState_castState]
  have hζ₀ := fun a => (hζ' a).2
  refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image ζ)) fun z _ hz => ?_).symm.trans
    ((Finset.sum_image fun a _ a' _ e => hinj e).trans ?_)
  · refine (congrArg (· ≫ _) ((hL z).2 fun hag => hz ?_)).trans Limits.zero_comp
    obtain ⟨a, rfl⟩ := hrange z fun i h => by rw [hag i h, hy i h, castState_castState]
    exact Finset.mem_image_of_mem ζ (Finset.mem_univ a)
  let w : ∀ a : Σ t, (((T' i₀).bracket R (hT' i₀)).X t).ι,
      (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
        ⟨stateSmoothing (hT'' i₀) (By i₀)⟩ :=
    fun a => ℓ (summandState a) ≫ HomologicalComplex.homEntry E a (y.1 i₀)
  have hterm : ∀ a : (T' i₀).Layer s,
      L (c'.layerEquiv hT' r (ζ a)) ≫ (c'.map c'' hD' hD'' (slotFamily i₀ E)).f r
          (c'.layerEquiv hT' r (ζ a)) (c''.layerEquiv hT'' r y) =
        ((-1) ^ (c.exponent B + c''.exponent By) : R) •
          c.slotEntryHom c'' hD hD'' B By (w ⟨s, a⟩) := by
    intro a
    refine (congrArg₂ (· ≫ ·) ((hL (ζ a)).1 (hζ a))
      (c'.map_slot_entry c'' hD' hD'' h₁ E (ζ a) y)).trans ?_
    refine (Linear.smul_comp _ _ _ _ _ _).trans
      ((congrArg (_ • ·) (Linear.comp_smul _ _ _ _ _ _)).trans ?_)
    rw [smul_smul]
    refine congrArg₂ (· • ·) ?_ ((c.slotEntry_comp c' c'' hD hD' hD'' h₀ h₁
      (fun i h => hζ a i h) (fun i h => ?_) _ _).trans
        (congrArg (fun t => c.slotEntry c'' hD hD'' B By (w t)) (hζ₀ a)))
    · rw [← pow_add]
      refine neg_one_pow_congr ?_
      simp only [Nat.even_iff, By]
      omega
    · rw [hy i h, hζ a i h, castState_castState]
  refine (Finset.sum_congr rfl fun a _ => hterm a).trans (Eq.trans ?_ ((hL' y).1 hy).symm)
  refine Finset.smul_sum.symm.trans (congrArg (_ • ·) ?_)
  refine (map_sum (c.slotEntryHom c'' hD hD'' B By) _ _).symm.trans
    (congrArg (c.slotEntry c'' hD hD'' B By) ?_)
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (hℓ s (y.1 i₀).2)
  exact congrArg (ℓ a.1 ≫ ·) (congrFun (congrFun (HomologicalComplex.degreeMatrix_self E s) _) _)

end Row

section Surfaces

open Smoothing

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} {R : Type} [CommRing R]
  (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
  (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D'))
  {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) {i₀ : Fin d}
  (hsame : ∀ i, i ≠ i₀ → T i = T' i)
  {B : ∀ i, Finset (Fin (T i).numCrossings)} {B' : ∀ i, Finset (Fin (T' i).numCrossings)}
  (hB : ∀ i (h : i ≠ i₀), B' i = castState (hsame i h) (B i))
  {π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
  (hπ : ∀ i (h : i ≠ i₀), π i = castSpot (hsame i h))
  {φ : LinkHomology.MarkedPoint D.toUnorientedDiagram →
    LinkHomology.MarkedPoint D'.toUnorientedDiagram}
  (hφ : c.FollowsPoints c' hT B π φ)

include hB hπ hφ

/-- A renaming in the piece links each point with its image. -/
theorem slotEntry_relabel_eq_pointSurface
    (θ₀ : (stateSmoothing (hT i₀) (B i₀)).Circle ≃ (stateSmoothing (hT' i₀) (B' i₀)).Circle)
    (hm₀ : (stateSmoothing (hT' i₀) (B' i₀)).matching = (stateSmoothing (hT i₀) (B i₀)).matching)
    (hπ₀ : ∀ q, Component.map θ₀ hm₀ (stateComponent (hT i₀) (B i₀) (π i₀ q)) =
      stateComponent (hT' i₀) (B' i₀) q) :
    c.slotEntry c' hD hD' B B' (UndottedCob.relabelIso (k := R) θ₀ hm₀).hom =
      LinkHomology.pointSurface R hD hD' (c.state B) (c'.state B') fun p q => q = φ p := by
  have hper : ∀ i, ∃ (θ : (ArcCode.stateFamily c.pieces hT B i).Circle ≃
      (ArcCode.stateFamily c'.pieces hT' B' i).Circle)
      (hm : (ArcCode.stateFamily c'.pieces hT' B' i).matching =
        (ArcCode.stateFamily c.pieces hT B i).matching),
      (∀ q, Component.map θ hm (stateComponent (hT i) (B i) (π i q)) =
        stateComponent (hT' i) (B' i) q) ∧
      Function.update (sameEntry R hT hT' B B') i₀ (UndottedCob.relabelIso (k := R) θ₀ hm₀).hom i =
        (UndottedCob.relabelIso θ hm).hom := by
    intro i
    rcases eq_or_ne i i₀ with rfl | h
    · exact ⟨θ₀, hm₀, hπ₀, Function.update_self ..⟩
    · obtain ⟨θ, hm, hq, he⟩ := exists_sameEntry_relabel (R := R) hT hT' (hsame i h) (hB i h)
      exact ⟨θ, hm, fun q => by rw [hπ i h]; exact hq q, (Function.update_of_ne h ..).trans he⟩
  choose θ hm hq hF using hper
  obtain ⟨G, hG, hcomp, hslot⟩ := c.exists_slotEntry_fill c' hD hD' (R := R) (i₀ := i₀) B B'
    (fun i => Cobordism.relabel (θ i) (hm i)) (fun i => UndottedCob.isUndotted_relabel _ _)
    fun i h => (Function.update_of_ne h ..).symm.trans (hF i)
  refine (congrArg (c.slotEntry c' hD hD' B B')
    ((Function.update_self (β := fun i => (⟨stateSmoothing (hT i) (B i)⟩ : UndottedCob R (k i)) ⟶
      ⟨stateSmoothing (hT' i) (B' i)⟩) i₀ _ (sameEntry R hT hT' B B')).symm.trans (hF i₀))).trans
          (hslot.trans ?_)
  refine Eq.trans ?_ (c.pointSurface_eq_relabel_fill c' hT hT' hD hD' θ hm hq hφ R).symm
  refine Subtype.ext (congrArg (localClass _) (Cobordism.ext ?_))
  rw [hcomp, A.fillCobordism_relabel θ hm, Cobordism.relabel_components, Multiset.map_map]
  show _ = (Cobordism.idComponents (stateSmoothing hD (c.state B))).map (ComponentData.map
    (atomMap (S := stateSmoothing hD (c.state B)) (T := stateSmoothing hD' (c'.state B'))
      id (c.renameCircle c' hT hT' hD hD' θ hm) id))
  rw [Cobordism.idComponents_map (c.circleEquiv hT hD B) (c.matching_eq hT hD B)]
  refine Eq.trans ?_ (Multiset.map_map _ _ _).symm
  refine Multiset.map_congr rfl fun p _ => ?_
  refine (ComponentData.map_map _ _ _).trans (Eq.trans ?_ (ComponentData.map_map _ _ _).symm)
  refine congrArg (fun f => ComponentData.map f p) (funext fun z => ?_)
  rcases z with z | z | z
  · rfl
  · exact congrArg (fun x => inr (inl (c'.circleEquiv hT' hD' B' (A.circleEquiv θ hm x))))
      ((c.circleEquiv hT hD B).symm_apply_apply z).symm
  · rfl

variable {Bₛ B₂ : ∀ i, Finset (Fin (T' i).numCrossings)} (hs : ∀ i, i ≠ i₀ → Bₛ i = B' i)
  (h₂ : ∀ i, i ≠ i₀ → B₂ i = B' i) (hcov : Bₛ i₀ ⋖ B₂ i₀)
  [IsEmpty (stateSmoothing (hT i₀) (B i₀)).Circle]
  [IsEmpty (stateSmoothing (hT' i₀) (Bₛ i₀)).Circle]
  [IsEmpty (stateSmoothing (hT' i₀) (B₂ i₀)).Circle]
  [Subsingleton (stateSmoothing (hT' i₀) (B' i₀)).Circle]

include hs h₂ hcov

open scoped Classical in
/-- A saddle beside a disc in the piece links the points across the edge away from the small
circle. -/
theorem slotEntry_saddleDiscs_eq_pointSurface
    {u : (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT' i₀) (B' i₀)⟩}
    (hu : IsSaddleDiscs (hT' i₀) (Bₛ i₀) (B₂ i₀) u)
    (hm₀ : (stateSmoothing (hT' i₀) (Bₛ i₀)).matching = (stateSmoothing (hT i₀) (B i₀)).matching)
    (hπ₀ : ∀ θ q, Component.map θ hm₀ (stateComponent (hT i₀) (B i₀) (π i₀ q)) =
      stateComponent (hT' i₀) (Bₛ i₀) q)
    (hmg₀ : (stateSmoothing (hT' i₀) (B' i₀)).matching =
      (stateSmoothing (hT' i₀) (B₂ i₀)).matching)
    (hoff₀ : ∀ g w, (∃ κ, Component.rename g hmg₀ κ = stateComponent (hT' i₀) (B' i₀) w) →
      Component.rename g hmg₀ (stateComponent (hT' i₀) (B₂ i₀) w) =
        stateComponent (hT' i₀) (B' i₀) w)
    (hcover₀ : ∀ g w, ∃ w',
      stateComponent (hT' i₀) (Bₛ i₀) w' = stateComponent (hT' i₀) (Bₛ i₀) w ∧
      stateComponent (hT' i₀) (B₂ i₀) w' = stateComponent (hT' i₀) (B₂ i₀) w ∧
      Component.rename g hmg₀ (stateComponent (hT' i₀) (B₂ i₀) w') =
        stateComponent (hT' i₀) (B' i₀) w')
    {z : Fin (T' i₀).numCrossings} {t : Fin 4} {K : (stateSmoothing (hT' i₀) (B' i₀)).Circle}
    (hK : stateComponent (hT' i₀) (B' i₀) (inl (inl (z, t))) = circleComponent K) :
    c.slotEntry c' hD hD' B B' u =
      LinkHomology.pointSurface R hD hD' (c.state B) (c'.state B') fun p q =>
        LinkHomology.markedCircle (φ p) (c'.state Bₛ) =
            LinkHomology.markedCircle q (c'.state Bₛ) ∧
          LinkHomology.markedCircle q (c'.state B') ≠
            LinkHomology.markedCircle (inl (c'.crossing ⟨i₀, z⟩, t)) (c'.state B') := by
  have hper : ∀ i, ∃ (θ : (ArcCode.stateFamily c.pieces hT B i).Circle ≃
      (ArcCode.stateFamily c'.pieces hT' Bₛ i).Circle)
      (hm : (ArcCode.stateFamily c'.pieces hT' Bₛ i).matching =
        (ArcCode.stateFamily c.pieces hT B i).matching)
      (g : (ArcCode.stateFamily c'.pieces hT' B₂ i).Circle →
        (ArcCode.stateFamily c'.pieces hT' B' i).Circle)
      (hmg : (ArcCode.stateFamily c'.pieces hT' B' i).matching =
        (ArcCode.stateFamily c'.pieces hT' B₂ i).matching)
      (F : Cobordism (ArcCode.stateFamily c.pieces hT B i)
        (ArcCode.stateFamily c'.pieces hT' B' i)) (hF : F.IsUndotted),
      (∀ q, Component.map θ hm (stateComponent (hT i) (B i) (π i q)) =
        stateComponent (hT' i) (Bₛ i) q) ∧
      (∀ w, (∃ κ, Component.rename g hmg κ = stateComponent (hT' i) (B' i) w) →
        Component.rename g hmg (stateComponent (hT' i) (B₂ i) w) =
          stateComponent (hT' i) (B' i) w) ∧
      (∀ w, ∃ w', stateComponent (hT' i) (Bₛ i) w' = stateComponent (hT' i) (Bₛ i) w ∧
        stateComponent (hT' i) (B₂ i) w' = stateComponent (hT' i) (B₂ i) w ∧
        Component.rename g hmg (stateComponent (hT' i) (B₂ i) w') =
          stateComponent (hT' i) (B' i) w') ∧
      Function.Injective g ∧ (∀ X, X ∈ Set.range g ↔ i ≠ i₀) ∧
      F.components = (sweepComponents (hT' i) (Bₛ i) (B₂ i)).map (ComponentData.map
          (atomMap (S := ArcCode.stateFamily c.pieces hT B i)
            (T := ArcCode.stateFamily c'.pieces hT' B' i) θ.symm g id)) +
        ({X | X ∉ Set.range g} : Finset _).val.map (fun X => ⟨{inr (inl X)}, 1, 0⟩) ∧
      Function.update (sameEntry R hT hT' B B') i₀ u i = UndottedCob.ofCobordism F hF := by
    intro i
    rcases eq_or_ne i i₀ with rfl | h
    · let g₀ : (stateSmoothing (hT' i) (B₂ i)).Circle → (stateSmoothing (hT' i) (B' i)).Circle :=
        fun x => isEmptyElim x
      obtain ⟨F, hF, hFc, he⟩ := hu (Equiv.equivOfIsEmpty _ _) g₀
      refine ⟨Equiv.equivOfIsEmpty (stateSmoothing (hT i) (B i)).Circle
          (stateSmoothing (hT' i) (Bₛ i)).Circle, hm₀, g₀, hmg₀, F, hF, hπ₀ _, hoff₀ g₀,
        hcover₀ g₀, fun x => isEmptyElim x,
        fun X => ⟨fun ⟨x, _⟩ => isEmptyElim x, fun h => absurd rfl h⟩, ?_,
        (Function.update_self ..).trans he⟩
      rw [hFc]
      refine congrArg (fun s => _ + Multiset.map _ (Finset.val s)) ?_
      refine (Finset.eq_univ_of_forall fun X => ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => h.elim fun x _ => isEmptyElim x
    · obtain ⟨θ, hm, g, hmg, F, hF, hq, hg, hbij, hFc, he⟩ := exists_sameEntry_sweep (R := R) hT
        hT' (hsame i h) (hB i h) (Bₛ := Bₛ i) (B₂ := B₂ i) (hs i h) (h₂ i h)
      exact ⟨θ, hm, g, hmg, F, hF, fun q => by rw [hπ i h]; exact hq q, fun w _ => hg w,
        fun w => ⟨w, rfl, rfl, hg w⟩, hbij.1, fun X => iff_of_true (hbij.2 X) h, hFc,
        (Function.update_of_ne h ..).trans he⟩
  choose θ hm g hmg F hF hq hoff hcover hinj hrange hFc hFe using hper
  obtain ⟨G, hG, hcomp, hslot⟩ := c.exists_slotEntry_fill c' hD hD' (R := R) (i₀ := i₀) B B'
    F hF fun i h => (Function.update_of_ne h ..).symm.trans (hFe i)
  refine (congrArg (c.slotEntry c' hD hD' B B')
    ((Function.update_self (β := fun i => (⟨stateSmoothing (hT i) (B i)⟩ : UndottedCob R (k i)) ⟶
      ⟨stateSmoothing (hT' i) (B' i)⟩) i₀ u (sameEntry R hT hT' B B')).symm.trans (hFe i₀))).trans
          (hslot.trans ?_)
  refine Subtype.ext (congrArg (localClass _) (Cobordism.ext ?_))
  rw [hcomp]
  have hJ : A.joinedState c'.pieces Bₛ ⋖ A.joinedState c'.pieces B₂ := by
    obtain ⟨a, ha, e⟩ := Finset.covBy_iff_exists_insert.1 hcov
    refine Finset.covBy_iff_exists_insert.2 ⟨A.fillCrossing c'.pieces ⟨i₀, a⟩, ?_, ?_⟩
    · rwa [A.mem_joinedState]
    · ext x
      obtain ⟨⟨i, w⟩, rfl⟩ := (A.fillCrossing c'.pieces).surjective x
      rw [Finset.mem_insert, A.mem_joinedState, A.mem_joinedState,
        (A.fillCrossing c'.pieces).injective.eq_iff]
      rcases eq_or_ne i i₀ with rfl | h
      · rw [← e]
        simp
      · rw [hs i h, h₂ i h]
        exact or_iff_right fun e => h (congrArg Sigma.fst e)
  refine (c.spanned_components_saddle_discs c' hT hT' hD hD' hφ g hmg hoff hcover θ hm hq hinj
    (fun i => ?_) hJ F hFc _ (fun C X => ?_) _ (fun a => ?_)).symm
  · rcases eq_or_ne i i₀ with rfl | h
    exacts [.inr hcov, .inl ((hs i h).trans (h₂ i h).symm)]
  · refine exists_congr fun p => exists_congr fun q => ?_
    refine (and_congr (and_congr (closedCircleOf_eq_iff hD' _ _).symm ?_)
      Iff.rfl).trans and_assoc
    refine (not_congr (closedCircleOf_eq_iff hD' q _).symm).trans ?_
    exact (not_congr (Eq.congr_right (c'.closedCircleOf_crossing_slot hT' hD' B' i₀ z t hK))).trans
      (c'.mem_range_injectCircle_iff c' hT' hT' hD' hD' g hmg hrange K _).symm
  · rcases a with a | a | a
    · rfl
    · rfl
    · rfl

end Surfaces

end Cut

end Canon.BarNatan

end
