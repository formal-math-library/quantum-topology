import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.EntryChains
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SiteSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SpannedSurfaces

/-!
# The values of surfaces of linked points

A surface spanned by links has one component for each class of linked circles, so its coefficient
in Khovanov's TQFT is a product over the classes; when the links are those between circles through
common points and nothing has a handle, it is the surface that connects the two families of
circles.
-/

noncomputable section

namespace Canon.BarNatan.Cobordism

open Sum LinkHomology

variable {S T : Smoothing 0}

/-- A surface spanned by links is read off from any labelling of the circles whose fibres are the
classes of linked circles. -/
theorem cobordismCoeff_spanned_of_label {k : Type*} [CommRing k] {N : Type*} [Fintype N]
    [DecidableEq N] (L : S.Circle → T.Circle → Prop) (handles : Atom S T → ℕ) (G : Atom S T → N)
    (hsurj : Function.Surjective G) (hG : ∀ C C', L C C' → G (inl C) = G (inr (inl C')))
    (hjoin : ∀ a b, G a = G b → linkClass L a = linkClass L b) (x : S.Circle → KhovanovLabel)
    (y : T.Circle → KhovanovLabel) :
    cobordismCoeff k (spanned L handles) x y =
      ∏ n, if (∑ a with G a = n, handles a) + (∑ a with G a = n, labelWeight x y a) = 1 then
        2 ^ (∑ a with G a = n, handles a) else 0 := by
  classical
  rw [cobordismCoeff, spanned_components L handles G
    (fun n => 2 - 2 * ((∑ b with G b = n, handles b : ℕ) : ℤ) -
      ({b | G b = n} : Finset (Atom S T)).card) hG hjoin fun a => rfl,
    labelComponents, stateValue, Multiset.map_map, Finset.prod_map_val,
    Finset.image_univ_of_surjective hsurj]
  refine Finset.prod_congr rfl fun n _ => ?_
  rw [Function.comp_apply, componentValue,
    ComponentData.genus_eq (g := ∑ b with G b = n, handles b) rfl, zero_add]

/-- A sum over the circles at both ends that lie in one fibre, read along renamings. -/
theorem sum_atom_filter {α β N : Type*} [Fintype α] [Fintype β] [DecidableEq N] (e : α ≃ S.Circle)
    (e' : β ≃ T.Circle) (F : α → N) (G : β → N) (n : N) (w : Atom S T → ℕ) :
    ∑ a with Sum.elim (F ∘ e.symm) (Sum.elim (G ∘ e'.symm) Fin.elim0) a = n, w a =
      (∑ c with F c = n, w (inl (e c))) + ∑ c with G c = n, w (inr (inl (e' c))) := by
  simp only [Finset.sum_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← e.sum_comp, ← e'.sum_comp,
    Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, add_zero]
  simp

/-- Links between the circles through common points, and no handles, span the surface that
connects the two families of circles. -/
theorem spanned_eq_connecting {Z : Type} [Fintype Z] [DecidableEq Z] {f : Z → S.Circle}
    {g : Z → T.Circle} (hf : Function.Surjective f) (hg : Function.Surjective g)
    (L : S.Circle → T.Circle → Prop) (hL : ∀ e, L (f e) (g e))
    (hL' : ∀ e e', L (f e) (g e') → (Setoid.ker f ⊔ Setoid.ker g) e e')
    (handles : Atom S T → ℕ) (hh : ∀ a, handles a = 0) :
    spanned L handles = connecting f g hf hg := by
  classical
  set j := Setoid.ker f ⊔ Setoid.ker g
  have hlink : ∀ e e', j e e' → linkClass L (inl (f e)) = linkClass L (inl (f e')) := by
    intro e e' h
    replace h : (Setoid.ker f ⊔ Setoid.ker g) e e' := h
    rw [Setoid.sup_eq_eqvGen] at h
    change Relation.EqvGen _ e e' at h
    induction h with
    | rel x y h =>
      rcases h with h | h
      · rw [show f x = f y from h]
      · rw [linkClass_eq_of_link L (hL x), linkClass_eq_of_link L (hL y), show g x = g y from h]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  let G : Atom S T → Quotient j :=
    Sum.elim (fun C => Quotient.mk j (Function.surjInv hf C))
      (Sum.elim (fun C => Quotient.mk j (Function.surjInv hg C)) fun i => i.elim0)
  have hGl : ∀ e, G (inl (f e)) = Quotient.mk j e := fun e =>
    Quotient.sound ((le_sup_left : Setoid.ker f ≤ j) (Function.surjInv_eq hf (f e)))
  have hGr : ∀ e, G (inr (inl (g e))) = Quotient.mk j e := fun e =>
    Quotient.sound ((le_sup_right : Setoid.ker g ≤ j) (Function.surjInv_eq hg (g e)))
  have hanchor : ∀ a, ∃ e, G a = Quotient.mk j e ∧ linkClass L a = linkClass L (inl (f e)) := by
    rintro (C | C | i)
    · obtain ⟨e, rfl⟩ := hf C
      exact ⟨e, hGl e, rfl⟩
    · obtain ⟨e, rfl⟩ := hg C
      exact ⟨e, hGr e, (linkClass_eq_of_link L (hL e)).symm⟩
    · exact i.elim0
  refine Cobordism.ext ?_
  refine (spanned_components L handles G
    (fun c => 2 - ((classBoundary f g c).card : ℤ)) ?_ ?_ ?_).trans ?_
  · intro C C' h
    obtain ⟨e, rfl⟩ := hf C
    obtain ⟨e', rfl⟩ := hg C'
    rw [hGl, hGr]
    exact Quotient.sound (hL' e e' h)
  · intro a b h
    obtain ⟨e, he, ha⟩ := hanchor a
    obtain ⟨e', he', hb⟩ := hanchor b
    rw [ha, hb, hlink e e' (Quotient.exact (he.symm.trans (h.trans he')))]
  all_goals
    have hfib : ∀ c, ({b | G b = c} : Finset (Atom S T)) = classBoundary f g c := by
      intro c
      ext b
      rcases b with C | C | i
      · obtain ⟨e, rfl⟩ := hf C
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hGl, classBoundary,
          Finset.inl_mem_disjSum, Finset.mem_image]
        refine ⟨fun h => ⟨e, h, rfl⟩, ?_⟩
        rintro ⟨w, hw, he⟩
        exact (Quotient.sound ((le_sup_left : Setoid.ker f ≤ j) he.symm)).trans hw
      · obtain ⟨e, rfl⟩ := hg C
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hGr, classBoundary,
          Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_image]
        refine ⟨fun h => ⟨e, h, rfl⟩, ?_⟩
        rintro ⟨w, hw, he⟩
        exact (Quotient.sound ((le_sup_right : Setoid.ker g ≤ j) he.symm)).trans hw
      · exact i.elim0
  · intro a
    rw [hfib, Finset.sum_eq_zero fun b _ => hh b]
    simp
  · refine labelComponents_eq (connecting f g hf hg).countP_eq_one ?_ fun a => ?_
    · intro p hp
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hp
      induction c using Quotient.inductionOn with
      | _ z => exact ⟨inl (f z), by simp [classBoundary]; exact ⟨z, rfl, rfl⟩⟩
    · exact Multiset.mem_map.2 ⟨G a, Finset.mem_univ _, by rw [hfib]⟩

end Canon.BarNatan.Cobordism

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum

variable {D D' : LinkDiagram} {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}

theorem codeLabels_closedCircleOf (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (B : Finset (Fin D.numCrossings)) (x : D.Circle B → KhovanovLabel)
    (p : MarkedPoint D.toUnorientedDiagram) :
    codeLabels hD B x (closedCircleOf hD B p) = x (markedCircle p B) :=
  congrArg x ((closedCircleEquiv hD B).symm_apply_eq.2 (closedCircleEquiv_circleOf hD B p).symm)

/-- The points over one label, counted circle by circle. -/
theorem sum_fibre_card {Q C C' N : Type*} [Fintype C] [DecidableEq C] [DecidableEq C']
    [DecidableEq N] (H : Finset Q) (m : Q → C) (e : C → C') (he : Function.Injective e)
    (k : Q → C') (hk : ∀ q, k q = e (m q)) (G : C → N) (n : N) :
    ∑ c with G c = n, (H.filter fun q => k q = e c).card =
      (H.filter fun q => G (m q) = n).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := m) (s := H.filter fun q => G (m q) = n)
    (t := Finset.univ.filter fun c => G c = n) fun q hq =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2⟩]
  refine Finset.sum_congr rfl fun c hc => congrArg Finset.card (Finset.ext fun q => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  rw [hk, he.eq_iff]
  exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hc⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

variable {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}

/-- The value of a surface of linked points, read from labellings of the circles of the two states
whose common fibres are the classes of linked circles. -/
theorem entryValue_pointSurface_of_label {N : Type*} [Fintype N] [DecidableEq N]
    (F : D.Circle B → N) (G : D'.Circle B' → N)
    (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
    (H : Finset (MarkedPoint D'.toUnorientedDiagram)) (hsurj : Function.Surjective (Sum.elim F G))
    (hR : ∀ p q, R p q → F (markedCircle p B) = G (markedCircle q B'))
    (hjoin : ∀ {β : Type} (φ : D.Circle B → β) (ψ : D'.Circle B' → β),
      (∀ p q, R p q → φ (markedCircle p B) = ψ (markedCircle q B')) →
      ∀ a b, Sum.elim F G a = Sum.elim F G b → Sum.elim φ ψ a = Sum.elim φ ψ b)
    (x : D.Circle B → KhovanovLabel) (y : D'.Circle B' → KhovanovLabel) :
    entryValue (hD := hD) (hD' := hD') (pointSurface ℤ hD hD' B B' R H) x y =
      ∏ n, if (H.filter fun q => G (markedCircle q B') = n).card +
          ((∑ c with F c = n, if x c = .x then 1 else 0) +
            ∑ c with G c = n, if y c = .one then 1 else 0) = 1 then
        2 ^ (H.filter fun q => G (markedCircle q B') = n).card else 0 := by
  classical
  refine (entryValue_ofCobordism _ _ x y).trans ?_
  let e : D.Circle B ≃ (stateSmoothing hD B).Circle := closedCircleEquiv hD B
  let e' : D'.Circle B' ≃ (stateSmoothing hD' B').Circle := closedCircleEquiv hD' B'
  have hec : ∀ p, closedCircleOf hD B p = e (markedCircle p B) := fun p =>
    (closedCircleEquiv_circleOf hD B p).symm
  have hec' : ∀ q, closedCircleOf hD' B' q = e' (markedCircle q B') := fun q =>
    (closedCircleEquiv_circleOf hD' B' q).symm
  let A : Atom (stateSmoothing hD B) (stateSmoothing hD' B') → N :=
    Sum.elim (F ∘ e.symm) (Sum.elim (G ∘ e'.symm) Fin.elim0)
  rw [Cobordism.cobordismCoeff_spanned_of_label _ _ A ?_ ?_ ?_]
  · refine Finset.prod_congr rfl fun n _ => ?_
    have hH : ∑ a with A a = n, (Sum.elim (fun _ => 0) (Sum.elim
        (fun C' => (H.filter fun q => closedCircleOf hD' B' q = C').card) fun _ => 0) :
        Atom (stateSmoothing hD B) (stateSmoothing hD' B') → ℕ) a =
        (H.filter fun q => G (markedCircle q B') = n).card := by
      refine (Cobordism.sum_atom_filter e e' F G n _).trans ?_
      refine (congrArg (· + _) (Finset.sum_eq_zero fun c _ => rfl)).trans ((zero_add _).trans ?_)
      exact sum_fibre_card H (fun q => markedCircle q B') e' e'.injective
        (fun q => closedCircleOf hD' B' q) hec' G n
    have hW : ∑ a with A a = n, labelWeight (codeLabels hD B x) (codeLabels hD' B' y) a =
        (∑ c with F c = n, if x c = .x then 1 else 0) +
          ∑ c with G c = n, if y c = .one then 1 else 0 := by
      refine (Cobordism.sum_atom_filter e e' F G n _).trans ?_
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => ?_)
        (Finset.sum_congr rfl fun c _ => ?_)
      · exact congrArg (fun l => if x l = KhovanovLabel.x then 1 else 0) (e.symm_apply_apply c)
      · exact congrArg (fun l => if y l = KhovanovLabel.one then 1 else 0) (e'.symm_apply_apply c)
    rw [hH, hW]
  · intro n
    obtain ⟨c | c, rfl⟩ := hsurj n
    exacts [⟨inl (e c), congrArg F (e.symm_apply_apply c)⟩,
      ⟨inr (inl (e' c)), congrArg G (e'.symm_apply_apply c)⟩]
  · rintro _ _ ⟨p, q, h, rfl, rfl⟩
    show F (e.symm _) = G (e'.symm _)
    exact (congrArg F (e.symm_apply_eq.2 (hec p))).trans
      ((hR p q h).trans (congrArg G (e'.symm_apply_eq.2 (hec' q))).symm)
  · intro a b h
    set L : (stateSmoothing hD B).Circle → (stateSmoothing hD' B').Circle → Prop :=
      fun C C' => ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C'
    have hkey := hjoin (fun c => Cobordism.linkClass L (inl (e c)))
      (fun c => Cobordism.linkClass L (inr (inl (e' c)))) fun p q h => by
        exact ((congrArg (fun C => Cobordism.linkClass L (inl C)) (hec p)).symm.trans
          (Cobordism.linkClass_eq_of_link L ⟨p, q, h, rfl, rfl⟩)).trans
            (congrArg (fun C => Cobordism.linkClass L (inr (inl C))) (hec' q))
    have hside : ∀ a : Atom (stateSmoothing hD B) (stateSmoothing hD' B'),
        ∃ c : D.Circle B ⊕ D'.Circle B', Sum.elim F G c = A a ∧
          Sum.elim (fun c => Cobordism.linkClass L (inl (e c)))
            (fun c => Cobordism.linkClass L (inr (inl (e' c)))) c = Cobordism.linkClass L a := by
      rintro (C | C | i)
      · exact ⟨inl (e.symm C), rfl,
          congrArg (fun C => Cobordism.linkClass L (inl C)) (e.apply_symm_apply C)⟩
      · exact ⟨inr (e'.symm C), rfl,
          congrArg (fun C => Cobordism.linkClass L (inr (inl C))) (e'.apply_symm_apply C)⟩
      · exact i.elim0
    obtain ⟨c, hc, hc'⟩ := hside a
    obtain ⟨d, hd, hd'⟩ := hside b
    rw [← hc', ← hd']
    exact hkey c d (hc.trans (h.trans hd.symm))

/-- A sum over an injective fibre has at most one term. -/
theorem sum_fibre_of_injective {α N : Type*} [Fintype α] [DecidableEq N] {F : α → N}
    (hF : Function.Injective F) (c : α) (w : α → ℕ) : ∑ a with F a = F c, w a = w c := by
  classical
  rw [show Finset.univ.filter (fun a => F a = F c) = {c} from Finset.ext fun a => by
    simp [hF.eq_iff], Finset.sum_singleton]

/-- Circles of the first state carried injectively to circles of the second span tubes beside
discs, with the handles, on the other circles. -/
theorem entryValue_pointSurface_of_injective (F : D.Circle B → D'.Circle B')
    (hF : Function.Injective F)
    (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
    (H : Finset (MarkedPoint D'.toUnorientedDiagram))
    (hR : ∀ p q, R p q → F (markedCircle p B) = markedCircle q B')
    (hR' : ∀ c, ∃ p q, R p q ∧ markedCircle p B = c)
    (hH : ∀ q ∈ H, ∀ c, F c ≠ markedCircle q B')
    (x : D.Circle B → KhovanovLabel) (y : D'.Circle B' → KhovanovLabel)
    [Decidable ((∀ c, y (F c) = x c) ∧ ∀ n, (∀ c, F c ≠ n) →
      (H.filter fun q => markedCircle q B' = n).card + (if y n = .one then 1 else 0) = 1)] :
    entryValue (hD := hD) (hD' := hD') (pointSurface ℤ hD hD' B B' R H) x y =
      if (∀ c, y (F c) = x c) ∧ ∀ n, (∀ c, F c ≠ n) →
          (H.filter fun q => markedCircle q B' = n).card + (if y n = .one then 1 else 0) = 1 then
        2 ^ H.card else 0 := by
  classical
  rw [entryValue_pointSurface_of_label F id R H
    (fun n => ⟨inr n, rfl⟩) hR ?_ x y]
  swap
  · intro β φ ψ h a b hab
    have hφ : ∀ c, φ c = ψ (F c) := fun c => by
      obtain ⟨p, q, hpq, rfl⟩ := hR' c
      rw [h p q hpq, hR p q hpq]
    have hs : ∀ a : D.Circle B ⊕ D'.Circle B', Sum.elim φ ψ a = ψ (Sum.elim F id a) := by
      rintro (c | c)
      exacts [hφ c, rfl]
    rw [hs, hs, hab]
  have hl : ∀ a : KhovanovLabel, a = .one ∨ a = .x := fun a => by cases a <;> simp
  have hin : ∀ c, (H.filter fun q => markedCircle q B' = F c).card +
      ((∑ a with F a = F c, if x a = .x then 1 else 0) + if y (F c) = .one then 1 else 0) = 1 ↔
        y (F c) = x c := fun c => by
    rw [Finset.filter_eq_empty_iff.2 fun q hq e => hH q hq c e.symm, sum_fibre_of_injective hF]
    rcases hl (x c) with h | h <;> rcases hl (y (F c)) with h' | h' <;> simp [h, h']
  have hiff : (∀ n ∈ Finset.univ, (H.filter fun q => markedCircle q B' = n).card +
      ((∑ a with F a = n, if x a = .x then 1 else 0) + if y n = .one then 1 else 0) = 1) ↔
      (∀ c, y (F c) = x c) ∧ ∀ n, (∀ c, F c ≠ n) →
        (H.filter fun q => markedCircle q B' = n).card + (if y n = .one then 1 else 0) = 1 := by
    refine ⟨fun h => ⟨fun c => (hin c).1 (h _ (Finset.mem_univ _)), fun n hn => ?_⟩, ?_⟩
    · have := h n (Finset.mem_univ _)
      rwa [Finset.filter_eq_empty_iff.2 fun a _ => hn a, Finset.sum_empty, zero_add] at this
    · rintro ⟨h₁, h₂⟩ n -
      by_cases hn : ∃ c, F c = n
      · obtain ⟨c, rfl⟩ := hn
        exact (hin c).2 (h₁ c)
      · rw [not_exists] at hn
        rw [Finset.filter_eq_empty_iff.2 fun a _ => hn a, Finset.sum_empty, zero_add]
        exact h₂ n hn
  have hone : ∀ n, (∑ c : D'.Circle B' with c = n, if y c = .one then 1 else 0) =
      if y n = .one then 1 else 0 := fun n => sum_fibre_of_injective Function.injective_id n _
  simp only [id_eq]
  simp only [hone]
  by_cases hall : ∀ n ∈ Finset.univ, (H.filter fun q => markedCircle q B' = n).card +
      ((∑ a with F a = n, if x a = .x then 1 else 0) + if y n = .one then 1 else 0) = 1
  · rw [if_pos (hiff.1 hall), Finset.prod_congr rfl fun n hn => if_pos (hall n hn),
      Finset.prod_pow_eq_pow_sum]
    congr 1
    exact (Finset.card_eq_sum_card_fiberwise fun q _ => Finset.mem_univ _).symm
  · rw [if_neg fun h => hall (hiff.2 h)]
    push Not at hall
    obtain ⟨n, hn, hne⟩ := hall
    exact Finset.prod_eq_zero hn (if_neg hne)

/-- Circles of the second state carried injectively to circles of the first span tubes beside
discs on the other circles, in the first state. -/
theorem entryValue_pointSurface_of_injective' (G : D'.Circle B' → D.Circle B)
    (hG : Function.Injective G)
    (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
    (hR : ∀ p q, R p q → markedCircle p B = G (markedCircle q B'))
    (hR' : ∀ c, ∃ p q, R p q ∧ markedCircle q B' = c)
    (x : D.Circle B → KhovanovLabel) (y : D'.Circle B' → KhovanovLabel)
    [Decidable ((∀ c, x (G c) = y c) ∧ ∀ n, (∀ c, G c ≠ n) → x n = .x)] :
    entryValue (hD := hD) (hD' := hD') (pointSurface ℤ hD hD' B B' R) x y =
      if (∀ c, x (G c) = y c) ∧ ∀ n, (∀ c, G c ≠ n) → x n = .x then 1 else 0 := by
  classical
  rw [entryValue_pointSurface_of_label id G R ∅ (fun n => ⟨inl n, rfl⟩) hR ?_ x y]
  swap
  · intro β φ ψ h a b hab
    have hψ : ∀ c, ψ c = φ (G c) := fun c => by
      obtain ⟨p, q, hpq, rfl⟩ := hR' c
      rw [← h p q hpq, hR p q hpq]
    have hs : ∀ a : D.Circle B ⊕ D'.Circle B', Sum.elim φ ψ a = φ (Sum.elim id G a) := by
      rintro (c | c)
      exacts [rfl, hψ c]
    rw [hs, hs, hab]
  have hone : ∀ n, (∑ c : D.Circle B with c = n, if x c = .x then 1 else 0) =
      if x n = .x then 1 else 0 := fun n => sum_fibre_of_injective Function.injective_id n _
  simp only [id_eq]
  simp only [hone, Finset.filter_empty, Finset.card_empty, zero_add, pow_zero, Finset.prod_boole,
    Finset.mem_univ, true_implies]
  have hpair : ∀ a b : KhovanovLabel,
      (if a = .x then 1 else 0) + (if b = .one then 1 else 0) = 1 ↔ a = b := fun a b => by
    cases a <;> cases b <;> simp
  have hx1 : ∀ a : KhovanovLabel, (if a = .x then 1 else 0) = 1 ↔ a = .x := fun a => by
    cases a <;> simp
  refine if_congr ⟨fun h => ⟨fun c => ?_, fun n hn => ?_⟩, ?_⟩ rfl rfl
  · have := h (G c)
    rwa [sum_fibre_of_injective hG, hpair] at this
  · have := h n
    rwa [Finset.filter_eq_empty_iff.2 fun a _ => hn a, Finset.sum_empty, add_zero, hx1] at this
  · rintro ⟨h₁, h₂⟩ n
    by_cases hn : ∃ c, G c = n
    · obtain ⟨c, rfl⟩ := hn
      rw [sum_fibre_of_injective hG, hpair]
      exact h₁ c
    · rw [not_exists] at hn
      rw [Finset.filter_eq_empty_iff.2 fun a _ => hn a, Finset.sum_empty, add_zero, hx1]
      exact h₂ n hn

variable (R : Type*) [CommRing R]

/-- The coefficient between two generators of the map of a formal chain map with given entries. -/
theorem formalChains_single_of_entries
    (φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD')
    (E : ∀ B B', StateHom ℤ hD hD' B B')
    (hE : ∀ r B B', chainEntry ℤ hD hD' φ r B B' = E (layerState B) (layerState B'))
    (g : KhovanovGenerator D.toUnorientedDiagram) (g' : KhovanovGenerator D'.toUnorientedDiagram) :
    formalChains R φ (Pi.single g 1) g' =
      if g.homologicalDegree = g'.homologicalDegree then
        (((-1) ^ (g.state.card.choose 2 + g'.state.card.choose 2) *
          entryValue (hD := hD) (hD' := hD') (E g.state g'.state) g.label g'.label : ℤ) : R)
      else 0 := by
  rw [formalChains_eq_entryChains R hE, entryChains_single]

/-- A zero entry gives a zero coefficient. -/
theorem formalChains_single_eq_zero
    {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    {E : ∀ B B', StateHom ℤ hD hD' B B'}
    (hE : ∀ r B B', chainEntry ℤ hD hD' φ r B B' = E (layerState B) (layerState B'))
    {g : KhovanovGenerator D.toUnorientedDiagram} {g' : KhovanovGenerator D'.toUnorientedDiagram}
    (h : E g.state g'.state = 0) : formalChains R φ (Pi.single g 1) g' = 0 := by
  rw [formalChains_single_of_entries R φ E hE, h, entryValue_zero, mul_zero, Int.cast_zero,
    ite_self]

/-- Between states of one height and one number of `1`-smoothings a coefficient is the value of
the entry. -/
theorem formalChains_single_eq_value
    {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    {E : ∀ B B', StateHom ℤ hD hD' B B'}
    (hE : ∀ r B B', chainEntry ℤ hD hD' φ r B B' = E (layerState B) (layerState B'))
    {g : KhovanovGenerator D.toUnorientedDiagram} {g' : KhovanovGenerator D'.toUnorientedDiagram}
    (hcard : g'.state.card = g.state.card) (hneg : D'.numNegative = D.numNegative)
    {e : StateHom ℤ hD hD' g.state g'.state} (h : E g.state g'.state = e) :
    formalChains R φ (Pi.single g 1) g' =
      ((entryValue (hD := hD) (hD' := hD') e g.label g'.label : ℤ) : R) := by
  rw [formalChains_single_of_entries R φ E hE, if_pos (show g.homologicalDegree =
    g'.homologicalDegree by
      show (g.state.card : ℤ) - D.numNegative = g'.state.card - D'.numNegative
      rw [hcard, hneg]), h, hcard, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

/-- Linear maps of chains that agree on generators are equal. -/
theorem chains_ext {U V : UnorientedDiagram}
    {f g : (KhovanovGenerator U → R) →ₗ[R] (KhovanovGenerator V → R)}
    (h : ∀ a b, f (Pi.single a 1) b = g (Pi.single a 1) b) : f = g :=
  (Pi.basisFun R _).ext fun a => funext fun b => by simpa using h a b

end Canon.LinkHomology

end
