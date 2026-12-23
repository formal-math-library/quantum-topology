import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleSurgery
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DiagonalChainMaps

/-!
# The formal maps of a birth and of a death

The states of a diagram with one more circle are those of the diagram beside a circle, and so are
the edges of the cube. A birth is a disc beside products and a death the same turned upside down,
so both commute with the edges.
-/

noncomputable section

namespace Canon.BarNatan.Cobordism

open Sum ComponentData
open scoped Classical

variable {E : Type} {S T S' T' : Smoothing 0} {qS : E → S.Circle} {qT : E → T.Circle}
  {hS : Function.Surjective qS} {hT : Function.Surjective qT} {j : Setoid E}
  {sites : Multiset E}

/-- Renaming the circles of a surface of sites gives one of the renamed points. -/
theorem IsSiteSurface.map_components {f : Cobordism S T} (hf : IsSiteSurface f hS hT j sites)
    (ε : S.Circle ≃ S'.Circle) (ε' : T.Circle ≃ T'.Circle) {qS' : E → S'.Circle}
    {qT' : E → T'.Circle} {hS' : Function.Surjective qS'} {hT' : Function.Surjective qT'}
    (hε : ∀ e, qS' e = ε (qS e)) (hε' : ∀ e, qT' e = ε' (qT e)) {g : Cobordism S' T'}
    (hg : IsSiteSurface g hS' hT' j sites) :
    g.components = f.components.map (ComponentData.map (atomMap (S := S') (T := T') ε ε' id)) := by
  rw [hf.components_eq, hg.components_eq]
  have hm : ∀ a, pointClass hS' hT' j (atomMap (S := S') (T := T') ε ε' id a) =
      pointClass hS hT j a := by
    rintro (C | C | i)
    · obtain ⟨e, rfl⟩ := hS C
      rw [pointClass_inl hf.le_left]
      show pointClass hS' hT' j (inl (ε (qS e))) = _
      rw [← hε, pointClass_inl hg.le_left]
    · obtain ⟨e, rfl⟩ := hT C
      rw [pointClass_inr hf.le_right]
      show pointClass hS' hT' j (inr (inl (ε' (qT e)))) = _
      rw [← hε', pointClass_inr hg.le_right]
    · exact i.elim0
  refine (map_labelComponents ?_ (fun a c => by rw [hm, hm]) fun a => by rw [hm]).symm
  exact Sum.map_bijective.2 ⟨ε.bijective, Sum.map_bijective.2 ⟨ε'.bijective, Function.bijective_id⟩⟩

/-- A partition of points and a further one that keeps to itself. -/
def withPoint (j : Setoid E) : Setoid (E ⊕ Unit) :=
  Setoid.ker (Sum.map (Quotient.mk j) (id : Unit → Unit))

/-- A surface of sites beside a product of one circle is one beside a further point. -/
theorem IsSiteSurface.addCircles [Fintype E] {f : Cobordism S T}
    (hf : IsSiteSurface f hS hT j sites) :
    IsSiteSurface (f.addCircles Unit)
      ((Sum.map_surjective.2 ⟨hS, Function.surjective_id⟩) :
        Function.Surjective (Sum.map qS id : E ⊕ Unit → (S.addCircles Unit).Circle))
      ((Sum.map_surjective.2 ⟨hT, Function.surjective_id⟩) :
        Function.Surjective (Sum.map qT id : E ⊕ Unit → (T.addCircles Unit).Circle))
      (withPoint j) (sites.map inl) := by
  have hle : ∀ {U : Smoothing 0} {q : E → U.Circle}, Setoid.ker q ≤ j →
      Setoid.ker (Sum.map q (id : Unit → Unit)) ≤ withPoint j := by
    intro U q hq x y h
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg inl (Quotient.sound (hq (inl_injective h)))
    · exact absurd h inl_ne_inr
    · exact absurd h inr_ne_inl
    · exact congrArg inr (inr_injective h :)
  refine ⟨hle hf.le_left, hle hf.le_right, ?_⟩
  set hS₁ : Function.Surjective (Sum.map qS id : E ⊕ Unit → (S.addCircles Unit).Circle) :=
    Sum.map_surjective.2 ⟨hS, Function.surjective_id⟩
  set hT₁ : Function.Surjective (Sum.map qT id : E ⊕ Unit → (T.addCircles Unit).Circle) :=
    Sum.map_surjective.2 ⟨hT, Function.surjective_id⟩
  let φ : Quotient j → Quotient (withPoint j) :=
    Quotient.map' inl fun _ _ h => congrArg inl (Quotient.sound h)
  have hφ : Function.Injective φ := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound (Quotient.exact (inl_injective (Quotient.exact h :)))
  have hold : ∀ a, pointClass hS₁ hT₁ (withPoint j)
      (atomMap (S := S.addCircles Unit) (T := T.addCircles Unit) inl inl id a) =
        φ (pointClass hS hT j a) := by
    rintro (C | C | i)
    · obtain ⟨e, rfl⟩ := hS C
      rw [pointClass_inl hf.le_left]
      exact pointClass_inl (hS := hS₁) (hT := hT₁) (hle hf.le_left) (inl e)
    · obtain ⟨e, rfl⟩ := hT C
      rw [pointClass_inr hf.le_right]
      exact pointClass_inr (hS := hS₁) (hT := hT₁) (hle hf.le_right) (inl e)
    · exact i.elim0
  let new : Quotient (withPoint j) := Quotient.mk _ (inr ())
  have hnew : ∀ K, φ K ≠ new := by
    rintro ⟨x⟩ h
    exact absurd (Quotient.exact h :) inl_ne_inr
  have hnewS : pointClass hS₁ hT₁ (withPoint j)
      (inl (inr () : S.Circle ⊕ Unit) : Atom (S.addCircles Unit) (T.addCircles Unit)) = new := by
    have h := pointClass_inl (S := S.addCircles Unit) (T := T.addCircles Unit) (hS := hS₁)
      (hT := hT₁) (hle hf.le_left) (inr () : E ⊕ Unit)
    exact h
  have hnewT : pointClass hS₁ hT₁ (withPoint j)
      (inr (inl (inr () : T.Circle ⊕ Unit)) : Atom (S.addCircles Unit) (T.addCircles Unit)) =
        new := by
    have h := pointClass_inr (S := S.addCircles Unit) (T := T.addCircles Unit) (hS := hS₁)
      (hT := hT₁) (hle hf.le_right) (inr () : E ⊕ Unit)
    exact h
  have hatom : ∀ a : Atom (S.addCircles Unit) (T.addCircles Unit),
      (∃ b, atomMap (S := S.addCircles Unit) (T := T.addCircles Unit) inl inl id b = a) ∨
        a = inl (inr ()) ∨ a = inr (inl (inr ())) := by
    rintro ((C | ⟨⟩) | (C | ⟨⟩) | i)
    exacts [.inl ⟨inl C, rfl⟩, .inr (.inl rfl), .inl ⟨inr (inl C), rfl⟩, .inr (.inr rfl), i.elim0]
  refine (labelComponents_eq (f.addCircles Unit).countP_eq_one (fun p hp => ?_) fun a => ?_).symm
  · rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    · exact (nonempty_of_mem_labelComponents (hf.components_eq ▸ hq)).image _
    · rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hq
      · exact ⟨_, Finset.mem_image_of_mem _ (show inl c ∈ _ by simp [cylinder])⟩
      · exact c.elim0
  have hsite : ∀ K, siteDegree (withPoint j) (sites.map inl) (φ K) = siteDegree j sites K := by
    intro K
    rw [siteDegree, siteDegree, Multiset.map_map, ← Multiset.count_map_eq_count' φ _ hφ K,
      Multiset.map_map]
    rfl
  rcases hatom a with ⟨b, rfl⟩ | ha
  · refine Multiset.mem_add.2 (.inl (Multiset.mem_map.2
      ⟨_, hf.components_eq.symm ▸ mem_labelComponents.2 ⟨b, rfl⟩, ComponentData.ext ?_ ?_ rfl⟩))
    · ext x
      simp only [map_boundary, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨y, hy, hyx⟩ => ?_, fun hx => ?_⟩
      · rw [← hyx, hold, hold, hy]
      · rcases hatom x with ⟨y, rfl⟩ | rfl | rfl
        · exact ⟨y, hφ (by rw [← hold, ← hold, hx]), rfl⟩
        · exact absurd (hx.symm.trans hnewS) (hold b ▸ hnew _)
        · exact absurd (hx.symm.trans hnewT) (hold b ▸ hnew _)
    · show siteDegree j sites _ = siteDegree (withPoint j) (sites.map inl) _
      rw [hold, hsite]
  · have hK : pointClass hS₁ hT₁ (withPoint j) a = new := by
      rcases ha with rfl | rfl
      exacts [hnewS, hnewT]
    refine Multiset.mem_add.2 (.inr (Multiset.mem_map.2
      ⟨cylinder (S := Smoothing.ofCircles Unit) (),
      Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ ()))),
      ComponentData.ext ?_ ?_ rfl⟩))
    · ext x
      simp only [map_boundary, Finset.mem_filter, Finset.mem_univ, true_and, hK]
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        simp [cylinder] at hy
        rcases hy with rfl | rfl
        exacts [hnewS, hnewT]
      · rcases hatom x with ⟨y, rfl⟩ | rfl | rfl
        · exact absurd ((hold y).symm.trans hx) (hnew _)
        all_goals simp [cylinder, atomMap]
    · show (0 : ℤ) = siteDegree (withPoint j) (sites.map inl) _
      rw [hK, siteDegree, Multiset.map_map, Multiset.count_eq_zero.2, Nat.cast_zero, neg_zero]
      rintro h
      obtain ⟨e, -, he⟩ := Multiset.mem_map.1 h
      exact absurd (Quotient.exact he :) inl_ne_inr

/-- Smoothings without ends have one matching, the empty one. -/
theorem matching_eq_of_isEmpty (S T : Smoothing 0) : T.matching = S.matching :=
  PlanarMatching.ext (funext fun x => x.elim (fun i => i.elim0) fun i => i.elim0)

/-- Renaming by nothing is the product. -/
theorem relabel_refl {n : ℕ} (S : Smoothing n) {hm : S.matching = S.matching} :
    relabel (Equiv.refl S.Circle) hm = Cobordism.id S := by
  refine Cobordism.ext ?_
  rw [relabel_components, id_components]
  conv_rhs => rw [← Multiset.map_id' (idComponents S)]
  exact Multiset.map_congr rfl fun p _ => ComponentData.ext (by simp [atomMap]) rfl rfl

/-- Links that are a bijection from the circles beside a new one span a disc on the new circle
beside products. -/
theorem spanned_eq_cupOn_relabel {S T : Smoothing 0} (L : S.Circle → T.Circle → Prop)
    (ε : (S.addCircles Unit).Circle ≃ T.Circle) (hm : T.matching = (S.addCircles Unit).matching)
    (hL : ∀ C C', L C C' ↔ ε (inl C) = C') (handles : Atom S T → ℕ) (hh : ∀ x, handles x = 0) :
    spanned L handles = (cupOn S Unit).comp (relabel ε hm) := by
  classical
  let G : Atom S T → (S.addCircles Unit).Circle :=
    Sum.elim inl (Sum.elim ε.symm Fin.elim0)
  have hcomp : (spanned L handles).components =
      ((cupOn (S) Unit).components.map
        (ComponentData.map (atomMap (S := S) (T := T)
          id ε id))) := by
    have hcard : ∀ c, ({a | G a = c} : Finset (Atom (S)
        (T))) =
        Sum.elim (fun C => {inl C, inr (inl (ε (inl C)))}) (fun u => {inr (inl (ε (inr u)))})
          c := by
      intro c
      ext a
      rcases c with C | ⟨⟩ <;> rcases a with C' | C' | i <;>
        first | exact i.elim0 | simp [G, Equiv.symm_apply_eq]
    rw [spanned_components L handles G (Sum.elim (fun _ => (0 : ℤ)) fun _ => 1)]
    · refine labelComponents_eq (fun a => ?_) (fun p hp => ?_) fun a => ?_
      · obtain ⟨a, rfl⟩ : ∃ b, atomMap (S := S)
            (S' := S) (T' := (S).addCircles Unit)
            (T := T) id ε id b = a := by
          rcases a with c | c | i
          exacts [⟨inl c, rfl⟩, ⟨inr (inl (ε.symm c)), by simp [atomMap]⟩, ⟨inr (inr i), rfl⟩]
        exact countP_map_atomMap Function.injective_id ε.injective
          Function.injective_id _ a
      · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
        rcases Multiset.mem_add.1 hr with hr | hr <;> obtain ⟨r, hr', rfl⟩ := Multiset.mem_map.1 hr
        · rcases Multiset.mem_add.1 hr' with hc | hc <;> obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hc
          · simp [cylinder]
          · exact c.elim0
        · simp only [caps] at hr'
          obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hr'
          simp
      · refine Multiset.mem_map.2 ?_
        rw [hcard]
        rcases G a with C | ⟨⟩
        · refine ⟨_, Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _
            (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ C))))))), ?_⟩
          refine ComponentData.ext ?_ rfl rfl
          simp [cylinder, atomMap, flipAtom, Finset.pair_comm]
        · have hm : (⟨{inl ()}, 1, 0⟩ : ComponentData
              (Atom (Smoothing.ofCircles Unit) Smoothing.empty)) ∈
              (caps fun _ : Unit => 0).components :=
            Multiset.mem_map.2 ⟨(), Finset.mem_univ _, rfl⟩
          refine ⟨_, Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (.inr
            (Multiset.mem_map_of_mem _ hm))), ?_⟩
          refine ComponentData.ext ?_ rfl rfl
          simp [atomMap, flipAtom]
    · intro C C' h
      rw [hL] at h
      simp [G, ← h]
    · intro a a' h
      have hanchor : ∀ x, linkClass L x =
          Sum.elim (fun C => linkClass L (inl C))
          (fun u => linkClass L (inr (inl (ε (inr u))))) (G x) := by
        rintro (C | C | i)
        · rfl
        · obtain ⟨c, rfl⟩ := ε.surjective C
          rcases c with C | u
          · simpa [G] using (linkClass_eq_of_link L ((hL _ _).2 rfl)).symm
          · simp [G]
        · exact i.elim0
      rw [hanchor a, hanchor a', h]
    · intro a
      rw [hcard, Finset.sum_eq_zero fun b _ => hh b]
      rcases G a with C | ⟨⟩ <;> simp
  have h := relabel_comp_eq (Equiv.refl _) rfl ε hm
    (cupOn (S) Unit) (spanned L handles) hcomp
  rwa [relabel_refl, id_comp] at h

/-- Renaming turned upside down renames back. -/
theorem flip_relabel {n : ℕ} {S T : Smoothing n} (ε : S.Circle ≃ T.Circle)
    (hm : T.matching = S.matching) :
    (relabel ε hm).flip = relabel ε.symm hm.symm := by
  refine Cobordism.ext ?_
  have hid : idComponents S = (idComponents S).map (ComponentData.map flipAtom) :=
    (congrArg Cobordism.components (flip_id S)).symm
  rw [flip_components, relabel_components, relabel_components, idComponents_map ε hm,
    Multiset.map_map, Multiset.map_map]
  conv_rhs => rw [hid, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, ComponentData.map_map]
  congr 1
  funext x
  rcases x with x | x | x <;> simp [flipAtom, atomMap]

/-- A spanned surface turned upside down is spanned by the links turned round. -/
theorem flip_spanned (L : S.Circle → T.Circle → Prop) (handles : Atom S T → ℕ) :
    (spanned L handles).flip = spanned (fun C' C => L C C') (handles ∘ flipAtom) := by
  let L' : T.Circle → S.Circle → Prop := fun C' C => L C C'
  have hmono : ∀ {U V : Smoothing 0} (M : U.Circle → V.Circle → Prop) (a b : Atom U V),
      b ∈ linkClass M a → flipAtom b ∈ linkClass (fun C' C => M C C') (flipAtom a) := by
    intro U V M a b h
    rw [mem_linkClass] at h ⊢
    induction h with
    | rel x y h =>
      obtain ⟨C, C', rfl, rfl, h⟩ := h
      exact .symm _ _ (.rel _ _ ⟨C', C, rfl, rfl, h⟩)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have hclass : ∀ a, linkClass L' (flipAtom a) = (linkClass L a).image flipAtom := by
    intro a
    ext b
    rw [Finset.mem_image]
    refine ⟨fun h => ⟨flipAtom b, ?_, flipAtom_flipAtom b⟩, ?_⟩
    · simpa using hmono L' (flipAtom a) b h
    · rintro ⟨c, hc, rfl⟩
      exact hmono L a c hc
  have himage : Finset.univ.image (linkClass L') =
      (Finset.univ.image (linkClass L)).image (Finset.image flipAtom) := by
    rw [Finset.image_image]
    ext K
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨a, ha⟩ => ⟨flipAtom a, by rw [← hclass, flipAtom_flipAtom, ha]⟩,
      fun ⟨a, ha⟩ => ⟨flipAtom a, (hclass a).trans ha⟩⟩
  refine Cobordism.ext ?_
  show ((Finset.univ.image (linkClass L)).val.map _).map _ =
    (Finset.univ.image (linkClass L')).val.map _
  rw [himage, Finset.image_val_of_injOn (Finset.image_injective flipAtom_injective).injOn,
    Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun K _ => ComponentData.ext rfl ?_ rfl
  simp [Finset.sum_image flipAtom_injective.injOn, Finset.card_image_of_injective _
    flipAtom_injective]

end Canon.BarNatan.Cobordism

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum

variable {k : Type*} [CommRing k] {D : LinkDiagram}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hE : (VirtualTangleDiagram.ofLinkDiagram D.addCircle).IsPlanar)

/-- The points of a diagram with one on the added circle. -/
def pointWithNew (D : LinkDiagram) :
    MarkedPoint D.toUnorientedDiagram ⊕ Unit → MarkedPoint D.addCircle.toUnorientedDiagram :=
  Sum.elim (keptPoint D) fun _ => .inr (Fin.last _)

theorem pointWithNew_surjective (D : LinkDiagram) : Function.Surjective (pointWithNew D) := by
  rintro (y | i)
  · exact ⟨.inl (.inl y), rfl⟩
  revert i
  show ∀ i : Fin (D.numFreeCircles + 1), _
  intro i
  induction i using Fin.lastCases with
  | last => exact ⟨.inr (), rfl⟩
  | cast i => exact ⟨.inl (.inr i), rfl⟩

/-- The circles with the added one, on the points with the new one. -/
theorem comap_pointWithNew (B : Finset (Fin D.numCrossings)) :
    Setoid.comap (pointWithNew D) (D.addCircle.circleSetoid B) =
      Cobordism.withPoint (D.circleSetoid B) := by
  have hkept : ∀ p, D.addCircle.circleOf B (keptPoint D p) =
      Sum.map id (fun i : Fin D.numFreeCircles => (i.castSucc : Fin (D.numFreeCircles + 1)))
        (D.circleOf B p) := by
    rintro (x | i) <;> rfl
  have hinj : ∀ {α : Type}, Function.Injective (Sum.map (id : α → α)
      fun i : Fin D.numFreeCircles => (i.castSucc : Fin (D.numFreeCircles + 1))) := fun {α} =>
    Function.injective_id.sumMap (Fin.castSucc_injective _)
  have hne : ∀ p, D.addCircle.circleOf B (keptPoint D p) ≠
      D.addCircle.circleOf B (.inr (Fin.last D.numFreeCircles)) := by
    intro p h
    rw [hkept] at h
    rcases hp : D.circleOf B p with C | i <;> rw [hp] at h
    · exact absurd (h :) inl_ne_inr
    · exact (Fin.castSucc_lt_last i).ne (inr_injective h :)
  refine Setoid.ext fun x y => ?_
  show D.addCircle.circleOf B (pointWithNew D x) = D.addCircle.circleOf B (pointWithNew D y) ↔
    Sum.map (Quotient.mk (D.circleSetoid B)) id x = Sum.map (Quotient.mk (D.circleSetoid B)) id y
  rcases x with p | ⟨⟩ <;> rcases y with q | ⟨⟩
  · exact ⟨fun h => congrArg inl (Quotient.sound (hinj ((hkept p).symm.trans (h.trans (hkept q))))),
      fun h => (hkept p).trans ((congrArg _ (Quotient.exact (inl_injective h :) :)).trans
        (hkept q).symm)⟩
  · exact iff_of_false (hne p) inl_ne_inr
  · exact iff_of_false (fun h => hne q h.symm) inr_ne_inl
  · exact iff_of_true rfl rfl

/-- An added circle changes no smoothing. -/
theorem smoothPartner_addCircle (B : Finset (Fin D.numCrossings)) :
    (VirtualTangleDiagram.ofLinkDiagram D.addCircle).smoothPartner B =
      (VirtualTangleDiagram.ofLinkDiagram D).smoothPartner B := by
  funext x
  rcases x with x | x <;> rfl

/-- An added circle changes no circle through the crossings. -/
theorem circleSet_addCircle (B : Finset (Fin D.numCrossings)) :
    (VirtualTangleDiagram.ofLinkDiagram D.addCircle).circleSet B =
      (VirtualTangleDiagram.ofLinkDiagram D).circleSet B :=
  Finset.ext fun K => by
    have h := fun x => congrArg (fun f => closureUnder
      (VirtualTangleDiagram.ofLinkDiagram D).edge f x) (smoothPartner_addCircle B)
    refine mem_circleSet_iff.trans (Iff.trans ?_ mem_circleSet_iff.symm)
    exact ⟨fun ⟨x, hx, _⟩ => ⟨x, hx.trans (h x), fun i => i.elim0⟩,
      fun ⟨x, hx, _⟩ => ⟨x, hx.trans (h x).symm, fun i => i.elim0⟩⟩

/-- The circle of the diagram with an added one that a circle, or the further one, is. -/
def newCircle (B : Finset (Fin D.numCrossings)) :
    (stateSmoothing hD B).Circle ⊕ Unit → (stateSmoothing hE B).Circle
  | .inl (.inl K) => .inl ⟨K.1, (circleSet_addCircle B).symm ▸ K.2⟩
  | .inl (.inr i) => .inr (i.castSucc : Fin (D.numFreeCircles + 1))
  | .inr _ => .inr (Fin.last D.numFreeCircles)

theorem newCircle_bijective (B : Finset (Fin D.numCrossings)) :
    Function.Bijective (newCircle hD hE B) := by
  refine ⟨fun x y h => ?_, fun C => ?_⟩
  · rcases x with (K | i) | ⟨⟩ <;> rcases y with (K' | i') | ⟨⟩ <;> simp only [newCircle] at h
    · exact congrArg (inl ∘ inl) (Subtype.ext (congrArg Subtype.val (inl_injective h) :))
    · exact absurd h inl_ne_inr
    · exact absurd h inl_ne_inr
    · exact absurd h inr_ne_inl
    · exact congrArg (inl ∘ inr) (Fin.castSucc_injective _ (inr_injective h :))
    · exact absurd (inr_injective h :) (Fin.castSucc_lt_last i).ne
    · exact absurd h inr_ne_inl
    · exact absurd (inr_injective h :).symm (Fin.castSucc_lt_last i').ne
    · rfl
  · rcases C with K | i
    · exact ⟨.inl (.inl ⟨K.1, (circleSet_addCircle B) ▸ K.2⟩), rfl⟩
    · revert i
      show ∀ i : Fin (D.numFreeCircles + 1), _
      intro i
      induction i using Fin.lastCases with
      | last => exact ⟨.inr (), rfl⟩
      | cast i => exact ⟨.inl (.inr i), rfl⟩

/-- The circles with the added one are those beside one more. -/
def circleWithNew (B : Finset (Fin D.numCrossings)) :
    ((stateSmoothing hD B).addCircles Unit).Circle ≃ (stateSmoothing hE B).Circle :=
  Equiv.ofBijective (newCircle hD hE B) (newCircle_bijective hD hE B)

theorem closedCircleOf_pointWithNew (B : Finset (Fin D.numCrossings))
    (e : MarkedPoint D.toUnorientedDiagram ⊕ Unit) :
    closedCircleOf hE B (pointWithNew D e) =
      circleWithNew hD hE B (Sum.map (closedCircleOf hD B) id e) := by
  rcases e with (e | i) | ⟨⟩
  · exact congrArg inl (Subtype.ext (congrArg (fun f => closureUnder
      (VirtualTangleDiagram.ofLinkDiagram D).edge f (inl e)) (smoothPartner_addCircle B)))
  all_goals rfl

/-- An edge with the added circle is the edge beside it, renamed. -/
theorem stateSaddle_addCircle {B : Finset (Fin D.numCrossings)} {a : Fin D.numCrossings}
    (ha : a ∉ B) (h : B ⋖ insert a B) :
    (stateSaddle hE h).components = ((stateSaddle hD h).addCircles Unit).components.map
      (ComponentData.map (atomMap (S := stateSmoothing hE B) (T := stateSmoothing hE (insert a B))
        (circleWithNew hD hE B) (circleWithNew hD hE (insert a B)) id)) := by
  classical
  have hid : Function.Surjective (id : MarkedPoint D.toUnorientedDiagram → _) :=
    Function.surjective_id
  have hpD := isPlanar_of_ofLinkDiagram hD
  have h₁ := (isSiteSurface_stateSaddle (hD := hD) h id hid (p := .inl (a, 0)) (q := .inl (a, 2))
    (hpD.isSaddle ha)).addCircles
  have h₂ := isSiteSurface_stateSaddle (D := D.addCircle) (hD := hE) h (pointWithNew D)
    (pointWithNew_surjective D) (p := .inl (.inl (a, 0))) (q := .inl (.inl (a, 2)))
    (IsSaddle.comap ((isPlanar_of_ofLinkDiagram hE).isSaddle ha))
  refine h₁.map_components (hS' := (closedCircleOf_surjective hE).comp (pointWithNew_surjective D))
    (hT' := (closedCircleOf_surjective hE).comp (pointWithNew_surjective D)) _ _
    (fun e => closedCircleOf_pointWithNew hD hE B e)
    (fun e => closedCircleOf_pointWithNew hD hE (insert a B) e) ?_
  have hsup : ∀ j j' : Setoid (MarkedPoint D.toUnorientedDiagram),
      Cobordism.withPoint (j ⊔ j') = Cobordism.withPoint j ⊔ Cobordism.withPoint j' := by
    intro j j'
    have hmono : ∀ {u v : Setoid (MarkedPoint D.toUnorientedDiagram)}, u ≤ v →
        Cobordism.withPoint u ≤ Cobordism.withPoint v := by
      rintro u v huv (x | x) (y | y) hxy
      · exact congrArg inl (Quotient.sound (huv (Quotient.exact (inl_injective hxy))))
      · exact absurd hxy inl_ne_inr
      · exact absurd hxy inr_ne_inl
      · exact rfl
    refine le_antisymm ?_ (sup_le (hmono le_sup_left) (hmono le_sup_right))
    have hj : j ⊔ j' ≤ Setoid.comap inl (Cobordism.withPoint j ⊔ Cobordism.withPoint j') :=
      sup_le (fun x y hxy => (le_sup_left : Cobordism.withPoint j ≤ _)
        (congrArg inl (Quotient.sound hxy)))
        fun x y hxy => (le_sup_right : Cobordism.withPoint j' ≤ _)
          (congrArg inl (Quotient.sound hxy))
    rintro (x | x) (y | y) hxy
    · exact hj (Quotient.exact (inl_injective hxy))
    · exact absurd hxy inl_ne_inr
    · exact absurd hxy inr_ne_inl
    · exact Setoid.refl' _ _
  rw [hsup]
  rw [comap_pointWithNew, comap_pointWithNew] at h₂
  exact h₂

/-- The surface of a birth: a disc on the new circle beside products. -/
theorem spanned_birth (B : Finset (Fin D.numCrossings)) :
    Cobordism.spanned
      (fun X Y => ∃ p q, q = keptPoint D p ∧ closedCircleOf hD B p = X ∧
        closedCircleOf hE B q = Y)
      (Sum.elim (fun _ => 0) (Sum.elim (fun Y =>
        ((∅ : Finset (MarkedPoint D.addCircle.toUnorientedDiagram)).filter
          fun q => closedCircleOf hE B q = Y).card) fun _ => 0)) =
      (Cobordism.cupOn (stateSmoothing hD B) Unit).comp
        (Cobordism.relabel (circleWithNew hD hE B) (Cobordism.matching_eq_of_isEmpty _ _)) := by
  refine Cobordism.spanned_eq_cupOn_relabel _ (circleWithNew hD hE B) _ (fun C C' => ⟨?_, ?_⟩) _
    fun x => ?_
  · rintro ⟨p, _, rfl, rfl, rfl⟩
    exact (closedCircleOf_pointWithNew hD hE B (inl p)).symm
  · rintro rfl
    obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact ⟨p, _, rfl, rfl, closedCircleOf_pointWithNew hD hE B (inl p)⟩
  · rcases x with x | x | x
    · rfl
    · simp only [Sum.elim_inr, Sum.elim_inl]
      refine Finset.card_eq_zero.2 ?_
      exact Finset.filter_eq_empty_iff.2 fun q hq => absurd hq (Finset.notMem_empty q)
    · exact x.elim0

/-- The surface of a death: a disc on the new circle beside products. -/
theorem spanned_death (B : Finset (Fin D.numCrossings)) :
    Cobordism.spanned
      (fun Y X => ∃ p q, p = keptPoint D q ∧ closedCircleOf hE B p = Y ∧
        closedCircleOf hD B q = X)
      (Sum.elim (fun _ => 0) (Sum.elim (fun X =>
        ((∅ : Finset (MarkedPoint D.toUnorientedDiagram)).filter
          fun q => closedCircleOf hD B q = X).card) fun _ => 0)) =
      (Cobordism.relabel (circleWithNew hD hE B).symm (Cobordism.matching_eq_of_isEmpty _ _)).comp
        (Cobordism.capOff (stateSmoothing hD B) Unit) := by
  classical
  have h := congrArg Cobordism.flip (spanned_birth hD hE B)
  rw [Cobordism.flip_comp, Cobordism.flip_relabel, Cobordism.flip_flip, Cobordism.flip_spanned] at h
  refine Eq.trans (congrArg₂ Cobordism.spanned ?_ ?_) h
  · funext Y X
    exact propext ⟨fun ⟨p, q, h₁, h₂, h₃⟩ => ⟨q, p, h₁, h₃, h₂⟩,
      fun ⟨p, q, h₁, h₂, h₃⟩ => ⟨q, p, h₁, h₃, h₂⟩⟩
  · funext x
    rcases x with x | x | x <;> simp only [Function.comp_apply, flipAtom, Sum.elim_inl,
      Sum.elim_inr, Sum.map_inl, Sum.map_inr, id_eq]
    all_goals
      first
      | exact x.elim0
      | exact (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun q hq =>
          absurd hq (Finset.notMem_empty q))).symm
      | exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun q hq =>
          absurd hq (Finset.notMem_empty q))

namespace MovieStep

/-- A birth in a planar diagram has a formal map. -/
theorem exists_birth : ∃ φ, (MovieStep.birth D).IsFormalStepMap k hD hE φ := by
  classical
  let e : Fin D.numCrossings ≃ Fin D.addCircle.numCrossings := Equiv.refl (Fin D.numCrossings)
  have him : ∀ S : Finset (Fin D.numCrossings), S.image e = S := fun S => Finset.image_id
  refine exists_hom_of_states (k := k) (hD := hD) (hD' := hE) e (fun _ => rfl)
    (birthEntry k hD hE) (fun B B' h => ?_) fun B C => ?_
  · exact if_neg fun h' => h (h'.trans (him B).symm)
  suffices key : ∀ B' C' : Finset (Fin D.numCrossings), B' = B → C' = C →
      birthEntry k hD hE B B' ≫ edgeEntry k hE B' C' =
        edgeEntry k hD B C ≫ birthEntry k hD hE C C' from key _ _ (him B) (him C)
  intro B' C' hB' hC'
  rw [hB', hC']
  by_cases h : B ⋖ C
  swap
  · exact ((congrArg (birthEntry k hD hE B B ≫ ·) (edgeEntry_of_not_covBy h)).trans
      Limits.comp_zero).trans ((congrArg (· ≫ birthEntry k hD hE C C)
        (edgeEntry_of_not_covBy h)).trans Limits.zero_comp).symm
  obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
  rw [birthEntry, birthEntry, if_pos rfl, if_pos rfl,
    edgeEntry_eq hD h (Finset.insert_sdiff_cancel ha),
    edgeEntry_eq hE h (Finset.insert_sdiff_cancel ha)]
  refine smul_comp_eq (k := k) _ (Cobordism.isUndotted_spanned _ _) _ _
    (Cobordism.isUndotted_spanned _ _) ?_
  rw [spanned_birth, spanned_birth]
  rw [Cobordism.assoc, Cobordism.relabel_comp_eq (circleWithNew hD hE B)
    (Cobordism.matching_eq_of_isEmpty _ _) (circleWithNew hD hE (insert a B))
    (Cobordism.matching_eq_of_isEmpty _ _) ((stateSaddle hD h).addCircles Unit) (stateSaddle hE h)
    (stateSaddle_addCircle hD hE ha h), ← Cobordism.assoc, ← Cobordism.comp_cupOn,
    Cobordism.assoc]

/-- A death of a circle in a planar diagram has a formal map. -/
theorem exists_death : ∃ φ, (MovieStep.death D).IsFormalStepMap k hE hD φ := by
  classical
  let e : Fin D.addCircle.numCrossings ≃ Fin D.numCrossings := Equiv.refl (Fin D.numCrossings)
  have him : ∀ S : Finset (Fin D.numCrossings), S.image e = S := fun S => Finset.image_id
  refine exists_hom_of_states (k := k) (hD := hE) (hD' := hD) e (fun _ => rfl)
    (deathEntry k hD hE) (fun B B' h => ?_) fun B C => ?_
  · exact if_neg fun h' => h (h'.trans (him B).symm)
  suffices key : ∀ B C B' C' : Finset (Fin D.numCrossings), B' = B → C' = C →
      deathEntry k hD hE B B' ≫ edgeEntry k hD B' C' =
        edgeEntry k hE B C ≫ deathEntry k hD hE C C' from key B C _ _ (him B) (him C)
  intro B C B' C' hB' hC'
  rw [hB', hC']
  by_cases h : B ⋖ C
  swap
  · exact ((congrArg (deathEntry k hD hE B B ≫ ·) (edgeEntry_of_not_covBy h)).trans
      Limits.comp_zero).trans ((congrArg (· ≫ deathEntry k hD hE C C)
        (edgeEntry_of_not_covBy h)).trans Limits.zero_comp).symm
  obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
  rw [deathEntry, deathEntry, if_pos rfl, if_pos rfl,
    edgeEntry_eq hD h (Finset.insert_sdiff_cancel ha),
    edgeEntry_eq hE h (Finset.insert_sdiff_cancel ha)]
  refine smul_comp_eq (k := k) _ (Cobordism.isUndotted_spanned _ _) _ _
    (Cobordism.isUndotted_spanned _ _) ?_
  rw [spanned_death, spanned_death, Cobordism.assoc, ← Cobordism.addCircles_comp_capOff,
    ← Cobordism.assoc, ← Cobordism.assoc]
  congr 1
  refine (Cobordism.comp_id _).symm.trans ?_
  rw [← Cobordism.relabel_comp_symm (circleWithNew hD hE (insert a B))
      (Cobordism.matching_eq_of_isEmpty _ _), Cobordism.assoc,
    ← Cobordism.assoc ((stateSaddle hD h).addCircles Unit),
    ← Cobordism.relabel_comp_eq (circleWithNew hD hE B) (Cobordism.matching_eq_of_isEmpty _ _)
      (circleWithNew hD hE (insert a B)) (Cobordism.matching_eq_of_isEmpty _ _)
      ((stateSaddle hD h).addCircles Unit) (stateSaddle hE h)
      (stateSaddle_addCircle hD hE ha h),
    Cobordism.assoc, ← Cobordism.assoc
      (Cobordism.relabel (circleWithNew hD hE B).symm _)]
  rw [show (Cobordism.relabel (circleWithNew hD hE B).symm
      (Cobordism.matching_eq_of_isEmpty _ _)).comp (Cobordism.relabel (circleWithNew hD hE B)
      (Cobordism.matching_eq_of_isEmpty _ _)) = Cobordism.id _ from
    Cobordism.relabel_comp_symm (circleWithNew hD hE B).symm _, Cobordism.id_comp]

end MovieStep

end Canon.LinkHomology

end
