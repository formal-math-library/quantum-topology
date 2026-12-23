import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MirrorTrianglePiece
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SlotRows

/-!
# Columns in one piece of a cut

A column of morphisms into a state of one piece gives, with the signs of the cuts, a column into a
state of the cut diagram, and the map of a chain map in that piece carries such columns as the
chain map does. A renaming back in the piece gives the surface that links each image to its point,
and a saddle beside caps the surface that links the points across the edge away from the small
circle, both upside down.

## Main results

* `Canon.BarNatan.Cut.sum_slot_col`;
* `Canon.BarNatan.Cut.slotEntry_relabel_inv_eq_pointSurface`,
  `Canon.BarNatan.Cut.slotEntry_saddleCaps_eq_pointSurface`.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UnorientedVirtualTangleDiagram VirtualTangleDiagram Sum

section Same

variable {d : ℕ} {k : Fin d → ℕ} {T T' : ∀ i, VirtualTangleDiagram (k i)} {R : Type} [CommRing R]
  (hT : ∀ i, (T i).IsPlanar) (hT' : ∀ i, (T' i).IsPlanar)
  {B : ∀ i, Finset (Fin (T i).numCrossings)} {B' : ∀ i, Finset (Fin (T' i).numCrossings)}
  {i : Fin d} (h : T i = T' i) (hB : B' i = castState h (B i))

include h hB

/-- An unchanged piece, read both ways: a renaming, and that renaming turned upside down. -/
theorem exists_sameEntry_symm {Bₛ B₂ : Finset (Fin (T' i).numCrossings)} (hs : Bₛ = B' i)
    (h₂ : B₂ = B' i) :
    ∃ (θ : (stateSmoothing (hT i) (B i)).Circle ≃ (stateSmoothing (hT' i) Bₛ).Circle)
      (hm : (stateSmoothing (hT' i) Bₛ).matching = (stateSmoothing (hT i) (B i)).matching)
      (g : (stateSmoothing (hT' i) B₂).Circle → (stateSmoothing (hT' i) (B' i)).Circle)
      (hmg : (stateSmoothing (hT' i) (B' i)).matching = (stateSmoothing (hT' i) B₂).matching)
      (F : Cobordism (stateSmoothing (hT i) (B i)) (stateSmoothing (hT' i) (B' i)))
      (hF : F.flip.IsUndotted),
      (∀ q, Smoothing.Component.map θ hm (stateComponent (hT i) (B i) (castSpot h q)) =
        stateComponent (hT' i) Bₛ q) ∧
      (∀ w, Smoothing.Component.rename g hmg (stateComponent (hT' i) B₂ w) =
        stateComponent (hT' i) (B' i) w) ∧
      Function.Bijective g ∧
      F.components = ((sweepComponents (hT' i) B₂ Bₛ).map (ComponentData.map flipAtom)).map
          (ComponentData.map
            (atomMap (S := stateSmoothing (hT i) (B i)) (T := stateSmoothing (hT' i) (B' i))
              θ.symm g id)) +
        ({X | X ∉ Set.range g} : Finset _).val.map (fun X => ⟨{inr (inl X)}, 1, 0⟩) ∧
      sameEntry R hT' hT B' B i = UndottedCob.ofCobordism F.flip hF := by
  subst hs h₂
  obtain ⟨θ, hm, hq, he⟩ := exists_sameEntry_relabel (R := R) hT hT' h hB
  have hinv : sameEntry R hT' hT B' B i = (UndottedCob.relabelIso θ hm).inv := by
    refine (Iso.hom_comp_eq_id _).1 ?_
    have hBB : B i = castState h.symm (B' i) := by
      rw [hB, castState_castState, castState_self]
    rw [← he, sameEntry_comp hT hT' h hB h.symm hBB, sameEntry,
      dif_pos ⟨rfl, (castState_self (B i)).symm⟩]
    exact eqToHom_refl _ _
  have hflip : (Cobordism.relabel θ hm).flip = Cobordism.relabel θ.symm hm.symm :=
    Cobordism.flip_relabel θ hm
  refine ⟨θ, hm, id, rfl, Cobordism.relabel θ hm,
    hflip ▸ UndottedCob.isUndotted_relabel θ.symm hm.symm, hq,
    fun w => ?_, Function.bijective_id, ?_, ?_⟩
  · generalize stateComponent (hT' i) (B' i) w = κ
    induction κ using Quot.ind with
    | mk x => rcases x with x | o <;> rfl
  · have hempty : ({X | X ∉ Set.range (id : (stateSmoothing (hT' i) (B' i)).Circle → _)} :
        Finset _) = ∅ := Finset.filter_eq_empty_iff.2 fun X _ h => h ⟨X, rfl⟩
    rw [hempty, Finset.empty_val, Multiset.map_zero, add_zero, sweepComponents_self]
    rw [← Cobordism.id_components, ← Cobordism.flip_components, Cobordism.flip_id,
      Cobordism.id_components, Cobordism.relabel_components, Cobordism.idComponents_map θ hm,
      Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    simp only [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext x
    rcases x with x | x | x <;> simp [atomMap]
  · refine hinv.trans (Subtype.ext (congrArg (localClass _) ?_))
    exact hflip.symm

end Same

namespace Cut

section Column

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0}
  {T T' T'' : ∀ i, VirtualTangleDiagram (k i)} {D D' D'' : VirtualTangleDiagram 0}
  {R : Type} [CommRing R] {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  {hT'' : ∀ i, (T'' i).IsPlanar}
  (c : Cut A T D) (c' : Cut A T' D') (c'' : Cut A T'' D'') (hD : D.IsPlanar) (hD' : D'.IsPlanar)
  (hD'' : D''.IsPlanar) {i₀ : Fin d}

/-- The map in one piece carries a column given by a column in the piece, with the signs of the
cuts, to the column given by its composite with that column. -/
theorem sum_slot_col (h₀ : ∀ i, i ≠ i₀ → T i = T' i) (h₁ : ∀ i, i ≠ i₀ → T' i = T'' i)
    (E : (T i₀).bracket R (hT i₀) ⟶ (T' i₀).bracket R (hT' i₀))
    (B : ∀ i, Finset (Fin (T'' i).numCrossings))
    (ℓ : ∀ G, (⟨stateSmoothing (hT i₀) G⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT'' i₀) (B i₀)⟩)
    (ℓ' : ∀ G, (⟨stateSmoothing (hT' i₀) G⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT'' i₀) (B i₀)⟩)
    (hℓ : ∀ s (a : (T i₀).Layer s), ∑ b : (T' i₀).Layer s, (E.f s a b :
      (⟨stateSmoothing (hT i₀) a.1⟩ : UndottedCob R (k i₀)) ⟶ ⟨stateSmoothing (hT' i₀) b.1⟩) ≫
        ℓ' b.1 = ℓ a.1)
    {r : ℤ}
    (L : ∀ A : D.Layer r,
      (⟨stateSmoothing hD A.1⟩ : UndottedCob R 0) ⟶ ⟨stateSmoothing hD'' (c''.state B)⟩)
    (L' : ∀ A : D'.Layer r,
      (⟨stateSmoothing hD' A.1⟩ : UndottedCob R 0) ⟶ ⟨stateSmoothing hD'' (c''.state B)⟩)
    (hL : ∀ x : TensorLayer R T hT r,
      ((∀ i (h : i ≠ i₀), castState ((h₀ i h).trans (h₁ i h)) (summandState (x.1 i)) = B i) →
        L (c.layerEquiv hT r x) =
          ((-1) ^ ((c.exponent fun i => summandState (x.1 i)) + c''.exponent B) : R) •
            c.slotEntry c'' hD hD'' (fun i => summandState (x.1 i)) B
              (ℓ (summandState (x.1 i₀)))) ∧
      (¬(∀ i (h : i ≠ i₀),
          castState ((h₀ i h).trans (h₁ i h)) (summandState (x.1 i)) = B i) →
        L (c.layerEquiv hT r x) = 0))
    (hL' : ∀ z : TensorLayer R T' hT' r,
      ((∀ i (h : i ≠ i₀), castState (h₁ i h) (summandState (z.1 i)) = B i) →
        L' (c'.layerEquiv hT' r z) =
          ((-1) ^ ((c'.exponent fun i => summandState (z.1 i)) + c''.exponent B) : R) •
            c'.slotEntry c'' hD' hD'' (fun i => summandState (z.1 i)) B
              (ℓ' (summandState (z.1 i₀)))) ∧
      (¬(∀ i (h : i ≠ i₀), castState (h₁ i h) (summandState (z.1 i)) = B i) →
        L' (c'.layerEquiv hT' r z) = 0))
    (A₀ : D.Layer r) :
    ∑ A' : D'.Layer r, ((c.map c' hD hD' (slotFamily i₀ E)).f r A₀ A' :
      (⟨stateSmoothing hD A₀.1⟩ : UndottedCob R 0) ⟶ ⟨stateSmoothing hD' A'.1⟩) ≫ L' A' =
        L A₀ := by
  classical
  obtain ⟨x, rfl⟩ := (c.layerEquiv (R := R) hT r).surjective A₀
  rw [← (c'.layerEquiv (R := R) hT' r).sum_comp]
  by_cases hx : ∀ i (h : i ≠ i₀),
      castState ((h₀ i h).trans (h₁ i h)) (summandState (x.1 i)) = B i
  swap
  · refine (Finset.sum_eq_zero fun z _ => ?_).trans ((hL x).2 hx).symm
    by_cases hz : ∀ i (h : i ≠ i₀), castState (h₁ i h) (summandState (z.1 i)) = B i
    · simp only [not_forall] at hx
      obtain ⟨i, hi, hne⟩ := hx
      refine (congrArg (· ≫ _) (c.map_slot_entry_eq_zero h₀ c' hD hD' E x z
        (.inl ⟨i, hi, fun e => hne ?_⟩))).trans Limits.zero_comp
      rw [← castState_castState (h₀ i hi) (h₁ i hi), ← e, hz i hi]
    · exact (congrArg (_ ≫ ·) ((hL' z).2 hz)).trans Limits.comp_zero
  set s := (x.1 i₀).1
  let Bx : ∀ i, Finset (Fin (T i).numCrossings) := fun i => summandState (x.1 i)
  obtain ⟨ζ, hinj, hζ', hrange⟩ := exists_layers_agreeing (hT' := hT') h₀ x
  have hζ : ∀ a i (h : i ≠ i₀), castState (h₁ i h) (summandState ((ζ a).1 i)) = B i :=
    fun a i h => by rw [(hζ' a).1 i h, castState_castState, hx i h]
  refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image ζ)) fun z _ hz => ?_).symm.trans
    ((Finset.sum_image fun a _ a' _ e => hinj e).trans ?_)
  · refine (congrArg (_ ≫ ·) ((hL' z).2 fun hag => hz ?_)).trans Limits.comp_zero
    obtain ⟨a, rfl⟩ := hrange z fun i h => by
      refine Finset.map_injective
        (finCongr (congrArg (fun P => P.numCrossings) (h₁ i h))).toEmbedding ?_
      show castState (h₁ i h) _ = castState (h₁ i h) _
      rw [hag i h, castState_castState, hx i h]
    exact Finset.mem_image_of_mem ζ (Finset.mem_univ a)
  let w : ∀ b : Σ t, (((T' i₀).bracket R (hT' i₀)).X t).ι,
      (⟨stateSmoothing (hT i₀) (Bx i₀)⟩ : UndottedCob R (k i₀)) ⟶
        ⟨stateSmoothing (hT'' i₀) (B i₀)⟩ :=
    fun b => HomologicalComplex.homEntry E (x.1 i₀) b ≫ ℓ' (summandState b)
  have hterm : ∀ a : (T' i₀).Layer s,
      (c.map c' hD hD' (slotFamily i₀ E)).f r (c.layerEquiv hT r x)
          (c'.layerEquiv hT' r (ζ a)) ≫ L' (c'.layerEquiv hT' r (ζ a)) =
        ((-1) ^ (c.exponent Bx + c''.exponent B) : R) •
          c.slotEntryHom c'' hD hD'' Bx B (w ⟨s, a⟩) := by
    intro a
    refine (congrArg₂ (· ≫ ·) (c.map_slot_entry c' hD hD' h₀ E x (ζ a))
      ((hL' (ζ a)).1 (hζ a))).trans ?_
    refine (Linear.smul_comp _ _ _ _ _ _).trans
      ((congrArg (_ • ·) (Linear.comp_smul _ _ _ _ _ _)).trans ?_)
    rw [smul_smul]
    refine congrArg₂ (· • ·) ?_ ((c.slotEntry_comp c' c'' hD hD' hD'' h₀ h₁
      (fun i h => (hζ' a).1 i h) (fun i h => (hζ a i h).symm) _ _).trans
        (congrArg (fun t => c.slotEntry c'' hD hD'' Bx B (w t)) (hζ' a).2))
    rw [← pow_add]
    refine neg_one_pow_congr ?_
    simp only [Nat.even_iff, Bx]
    omega
  refine (Finset.sum_congr rfl fun a _ => hterm a).trans (Eq.trans ?_ ((hL x).1 hx).symm)
  refine Finset.smul_sum.symm.trans (congrArg (_ • ·) ?_)
  refine (map_sum (c.slotEntryHom c'' hD hD'' Bx B) _ _).symm.trans
    (congrArg (c.slotEntry c'' hD hD'' Bx B) ?_)
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (hℓ s (x.1 i₀).2)
  exact congrArg (· ≫ ℓ' a.1)
    (congrFun (congrFun (HomologicalComplex.degreeMatrix_self E s) _) _)

end Column

section Surfaces

open Smoothing

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} {R : Type} [CommRing R]
  (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
  (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D'))
  {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) {i₀ : Fin d}

/-- If links span the cobordisms of the pieces, the links turned round give the entry of those
cobordisms turned upside down. -/
theorem slotEntry_flip_eq_pointSurface (B : ∀ i, Finset (Fin (T i).numCrossings))
    (B' : ∀ i, Finset (Fin (T' i).numCrossings))
    (F : ∀ i, Cobordism (ArcCode.stateFamily c.pieces hT B i)
      (ArcCode.stateFamily c'.pieces hT' B' i))
    (hF : ∀ i, (F i).flip.IsUndotted)
    (h : ∀ i, i ≠ i₀ → sameEntry R hT' hT B' B i = UndottedCob.ofCobordism (F i).flip (hF i))
    (Rel : LinkHomology.MarkedPoint D.toUnorientedDiagram →
      LinkHomology.MarkedPoint D'.toUnorientedDiagram → Prop)
    (hfill : (Cobordism.spanned (fun C X => ∃ p q, Rel p q ∧
        closedCircleOf hD (c.state B) p = C ∧ closedCircleOf hD' (c'.state B') q = X)
          fun _ => 0).components =
      (A.fillCobordism F).components.map (ComponentData.map
        (atomMap (S := stateSmoothing hD (c.state B)) (T := stateSmoothing hD' (c'.state B'))
          (c.circleEquiv hT hD B) (c'.circleEquiv hT' hD' B') id))) :
    c'.slotEntry c hD' hD (i₀ := i₀) B' B
        (UndottedCob.ofCobordism (k := R) (F i₀).flip (hF i₀) :
          (⟨stateSmoothing (hT' i₀) (B' i₀)⟩ : UndottedCob R (k i₀)) ⟶
            ⟨stateSmoothing (hT i₀) (B i₀)⟩) =
      LinkHomology.pointSurface R hD' hD (c'.state B') (c.state B) fun q p => Rel p q := by
  obtain ⟨G, hG, hcomp, hslot⟩ := c'.exists_slotEntry_fill c hD' hD (R := R) (i₀ := i₀) B' B
    (fun i => (F i).flip) hF h
  refine hslot.trans (Subtype.ext (congrArg (localClass _) (Cobordism.ext ?_)))
  rw [hcomp, ← ArcCode.flip_fillCobordism, Cobordism.flip_components, Multiset.map_map]
  refine Eq.trans ?_ (congrArg (fun L => (Cobordism.spanned L _).components)
    (funext₂ fun X C => propext (exists_comm.trans (exists_congr fun q => exists_congr fun p =>
      and_congr_right' and_comm))))
  refine Eq.trans ?_ (congrArg (fun hh => (Cobordism.spanned _ hh).components)
    (show (fun _ => 0) = _ from funext fun a => by
      rcases a with a | a | a
      · rfl
      · simp only [Sum.elim_inr, Sum.elim_inl]
        symm
        rw [Finset.card_eq_zero]
        refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
        exact (List.not_mem_nil (a := q)) (Finset.mem_filter.1 hq).1
      · rfl))
  refine Eq.trans ?_ (congrArg Cobordism.components (Cobordism.flip_spanned
    (fun C X => ∃ p q, Rel p q ∧ closedCircleOf hD (c.state B) p = C ∧
      closedCircleOf hD' (c'.state B') q = X) fun _ => 0))
  rw [Cobordism.flip_components, hfill, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, ComponentData.map_map]
  congr 1
  funext a
  rcases a with x | x | x <;> rfl

variable (hsame : ∀ i, i ≠ i₀ → T i = T' i)
  {B : ∀ i, Finset (Fin (T i).numCrossings)} {B' : ∀ i, Finset (Fin (T' i).numCrossings)}
  (hB : ∀ i (h : i ≠ i₀), B' i = castState (hsame i h) (B i))
  {π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
  (hπ : ∀ i (h : i ≠ i₀), π i = castSpot (hsame i h))
  {φ : LinkHomology.MarkedPoint D.toUnorientedDiagram →
    LinkHomology.MarkedPoint D'.toUnorientedDiagram}
  (hφ : c.FollowsPoints c' hT B π φ)

include hB hπ hφ

/-- A renaming back in the piece links each image with its point. -/
theorem slotEntry_relabel_inv_eq_pointSurface
    (θ₀ : (stateSmoothing (hT i₀) (B i₀)).Circle ≃ (stateSmoothing (hT' i₀) (B' i₀)).Circle)
    (hm₀ : (stateSmoothing (hT' i₀) (B' i₀)).matching = (stateSmoothing (hT i₀) (B i₀)).matching)
    (hπ₀ : ∀ q, Component.map θ₀ hm₀ (stateComponent (hT i₀) (B i₀) (π i₀ q)) =
      stateComponent (hT' i₀) (B' i₀) q) :
    c'.slotEntry c hD' hD B' B (UndottedCob.relabelIso (k := R) θ₀ hm₀).inv =
      LinkHomology.pointSurface R hD' hD (c'.state B') (c.state B) fun q p => q = φ p := by
  have hper : ∀ i, ∃ (θ : (ArcCode.stateFamily c.pieces hT B i).Circle ≃
      (ArcCode.stateFamily c'.pieces hT' B' i).Circle)
      (hm : (ArcCode.stateFamily c'.pieces hT' B' i).matching =
        (ArcCode.stateFamily c.pieces hT B i).matching),
      (∀ q, Component.map θ hm (stateComponent (hT i) (B i) (π i q)) =
        stateComponent (hT' i) (B' i) q) ∧
      Function.update (sameEntry R hT' hT B' B) i₀ (UndottedCob.relabelIso (k := R) θ₀ hm₀).inv i =
        (UndottedCob.relabelIso θ hm).inv := by
    intro i
    rcases eq_or_ne i i₀ with rfl | h
    · exact ⟨θ₀, hm₀, hπ₀, Function.update_self ..⟩
    · obtain ⟨θ, hm, hq, he⟩ := exists_sameEntry_relabel (R := R) hT hT' (hsame i h) (hB i h)
      refine ⟨θ, hm, fun q => by rw [hπ i h]; exact hq q, (Function.update_of_ne h ..).trans ?_⟩
      refine (Iso.hom_comp_eq_id _).1 ?_
      have hBB : B i = castState (hsame i h).symm (B' i) := by
        rw [hB i h, castState_castState, castState_self]
      rw [← he, sameEntry_comp hT hT' (hsame i h) (hB i h) (hsame i h).symm hBB, sameEntry,
        dif_pos ⟨rfl, (castState_self (B i)).symm⟩]
      exact eqToHom_refl _ _
  choose θ hm hq hF using hper
  have hflip : ∀ i, (Cobordism.relabel (θ i) (hm i)).flip =
      Cobordism.relabel (θ i).symm (hm i).symm := fun i => Cobordism.flip_relabel _ _
  have he : ∀ i, (UndottedCob.relabelIso (k := R) (θ i) (hm i)).inv =
      UndottedCob.ofCobordism (Cobordism.relabel (θ i) (hm i)).flip
        (hflip i ▸ UndottedCob.isUndotted_relabel _ _) := fun i =>
    Subtype.ext (congrArg (localClass _) (hflip i).symm)
  have key := c.slotEntry_flip_eq_pointSurface c' hD hD' (R := R) (i₀ := i₀) B B'
    (fun i => Cobordism.relabel (θ i) (hm i))
    (fun i => hflip i ▸ UndottedCob.isUndotted_relabel _ _)
    (fun i h => (Function.update_of_ne h ..).symm.trans ((hF i).trans (he i)))
    (fun p q => q = φ p) ?_
  · refine (congrArg (c'.slotEntry c hD' hD B' B) ?_).trans key
    exact (Function.update_self
      (β := fun i => (⟨stateSmoothing (hT' i) (B' i)⟩ : UndottedCob R (k i)) ⟶
        ⟨stateSmoothing (hT i) (B i)⟩) i₀ _ (sameEntry R hT' hT B' B)).symm.trans
        ((hF i₀).trans (he i₀))
  rw [Cobordism.spanned_eq_relabel _ (c.renameCircle c' hT hT' hD hD' θ hm)
    (Cobordism.matching_eq_of_isEmpty _ _) (fun C X => ?_) _ fun _ => rfl]
  · rw [A.fillCobordism_relabel θ hm, Cobordism.relabel_components, Cobordism.relabel_components,
      Multiset.map_map, Cobordism.idComponents_map (c.circleEquiv hT hD B) (c.matching_eq hT hD B),
      Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    simp only [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext z
    rcases z with z | z | z
    · rfl
    · exact congrArg (fun x => inr (inl (c'.circleEquiv hT' hD' B' (A.circleEquiv θ hm x))))
        ((c.circleEquiv hT hD B).symm_apply_apply z)
    · rfl
  · constructor
    · rintro ⟨p, q, rfl, rfl, rfl⟩
      exact c.renameCircle_closedCircleOf c' hT hT' hD hD' θ hm hq hφ p
    · intro h
      obtain ⟨p, hp⟩ := closedCircleOf_surjective hD C
      exact ⟨p, φ p, rfl, hp,
        (c.renameCircle_closedCircleOf c' hT hT' hD hD' θ hm hq hφ p).symm.trans (hp ▸ h)⟩

variable {Bₛ B₂ : ∀ i, Finset (Fin (T' i).numCrossings)} (hs : ∀ i, i ≠ i₀ → Bₛ i = B' i)
  (h₂ : ∀ i, i ≠ i₀ → B₂ i = B' i) (hcov : B₂ i₀ ⋖ Bₛ i₀)
  [IsEmpty (stateSmoothing (hT i₀) (B i₀)).Circle]
  [IsEmpty (stateSmoothing (hT' i₀) (Bₛ i₀)).Circle]
  [IsEmpty (stateSmoothing (hT' i₀) (B₂ i₀)).Circle]
  [Subsingleton (stateSmoothing (hT' i₀) (B' i₀)).Circle]

include hs h₂ hcov

open scoped Classical in
/-- A saddle beside a cap in the piece links the points across the edge away from the small
circle, upside down. -/
theorem slotEntry_saddleCaps_eq_pointSurface
    {u : (⟨stateSmoothing (hT' i₀) (B' i₀)⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT i₀) (B i₀)⟩}
    (hu : IsSaddleCaps (hT' i₀) (Bₛ i₀) (B₂ i₀) u)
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
    c'.slotEntry c hD' hD B' B u =
      LinkHomology.pointSurface R hD' hD (c'.state B') (c.state B) fun q p =>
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
        (ArcCode.stateFamily c'.pieces hT' B' i)) (hF : F.flip.IsUndotted),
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
      F.components = ((sweepComponents (hT' i) (B₂ i) (Bₛ i)).map
          (ComponentData.map flipAtom)).map (ComponentData.map
            (atomMap (S := ArcCode.stateFamily c.pieces hT B i)
              (T := ArcCode.stateFamily c'.pieces hT' B' i) θ.symm g id)) +
        ({X | X ∉ Set.range g} : Finset _).val.map (fun X => ⟨{inr (inl X)}, 1, 0⟩) ∧
      Function.update (sameEntry R hT' hT B' B) i₀ u i = UndottedCob.ofCobordism F.flip hF := by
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
    · obtain ⟨θ, hm, g, hmg, F, hF, hq, hg, hbij, hFc, he⟩ := exists_sameEntry_symm (R := R) hT
        hT' (hsame i h) (hB i h) (Bₛ := Bₛ i) (B₂ := B₂ i) (hs i h) (h₂ i h)
      exact ⟨θ, hm, g, hmg, F, hF, fun q => by rw [hπ i h]; exact hq q, fun w _ => hg w,
        fun w => ⟨w, rfl, rfl, hg w⟩, hbij.1, fun X => iff_of_true (hbij.2 X) h, hFc,
        (Function.update_of_ne h ..).trans he⟩
  choose θ hm g hmg F hF hq hoff hcover hinj hrange hFc hFe using hper
  refine (congrArg (c'.slotEntry c hD' hD B' B)
    ((Function.update_self (β := fun i => (⟨stateSmoothing (hT' i) (B' i)⟩ : UndottedCob R (k i)) ⟶
      ⟨stateSmoothing (hT i) (B i)⟩) i₀ u (sameEntry R hT' hT B' B)).symm.trans (hFe i₀))).trans ?_
  refine c.slotEntry_flip_eq_pointSurface c' hD hD' B B' F hF
    (fun i h => (Function.update_of_ne h ..).symm.trans (hFe i)) (fun p q =>
      LinkHomology.markedCircle (φ p) (c'.state Bₛ) = LinkHomology.markedCircle q (c'.state Bₛ) ∧
        LinkHomology.markedCircle q (c'.state B') ≠
          LinkHomology.markedCircle (inl (c'.crossing ⟨i₀, z⟩, t)) (c'.state B')) ?_
  have hstep : ∀ i, B₂ i = Bₛ i ∨ B₂ i ⋖ Bₛ i := fun i => by
    rcases eq_or_ne i i₀ with rfl | h
    exacts [.inr hcov, .inl ((h₂ i h).trans (hs i h).symm)]
  have hJ : A.joinedState c'.pieces B₂ ⋖ A.joinedState c'.pieces Bₛ := by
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
  refine c.spanned_components_step_discs c' hT hT' hD hD' hφ g hmg hoff hcover θ hm hq hinj
    (fun i => (stepCobordism (hT' i) (hstep i)).flip)
    (c'.spanned_components_fillStep_flip hT' hD' hstep hJ) F hFc _ (fun C X => ?_) _ fun _ => rfl
  refine exists_congr fun p => exists_congr fun q => ?_
  refine (and_congr (and_congr (closedCircleOf_eq_iff hD' _ _).symm ?_)
    Iff.rfl).trans and_assoc
  refine (not_congr (closedCircleOf_eq_iff hD' q _).symm).trans ?_
  exact (not_congr (Eq.congr_right (c'.closedCircleOf_crossing_slot hT' hD' B' i₀ z t hK))).trans
    (c'.mem_range_injectCircle_iff c' hT' hT' hD' hD' g hmg hrange K _).symm

end Surfaces

end Cut

end Canon.BarNatan

end
