import Canon.Other.Proofs.Lemmas.LinkHomology.AdjoinedCircle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DiagonalChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.EntryValues
import Canon.Other.Proofs.Lemmas.LinkHomology.Transport

/-!
# Classes of linked circles

Every surface of linked points has labellings of its circles by the classes of linked circles. So
surfaces with corresponding classes have equal values: a saddle with a disc on one more circle is
the saddle followed by the unit on that circle.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum

variable {D D' : LinkDiagram} {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
  {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}

/-- Labellings whose common fibres are the classes of the circles linked by `R`. -/
structure IsClassLabelling {N : Type*}
    (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
    (F : D.Circle B → N) (G : D'.Circle B' → N) : Prop where
  surjective : Function.Surjective (Sum.elim F G)
  link : ∀ p q, R p q → F (markedCircle p B) = G (markedCircle q B')
  join : ∀ {β : Type} (φ : D.Circle B → β) (ψ : D'.Circle B' → β),
    (∀ p q, R p q → φ (markedCircle p B) = ψ (markedCircle q B')) →
      ∀ a b, Sum.elim F G a = Sum.elim F G b → Sum.elim φ ψ a = Sum.elim φ ψ b

variable (B B') in
/-- Linked circles have such labellings. -/
theorem exists_isClassLabelling
    (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop) :
    ∃ (N : Type) (_ : Fintype N) (F : D.Circle B → N) (G : D'.Circle B' → N),
      IsClassLabelling R F G := by
  classical
  let S : Setoid (D.Circle B ⊕ D'.Circle B') := Relation.EqvGen.setoid fun a b =>
    ∃ p q, R p q ∧ a = inl (markedCircle p B) ∧ b = inr (markedCircle q B')
  refine ⟨Quotient S, inferInstance, fun c => Quotient.mk S (inl c), fun c => Quotient.mk S (inr c),
    ?_, fun p q h => Quotient.sound (.rel _ _ ⟨p, q, h, rfl, rfl⟩), ?_⟩
  · rintro ⟨c | c⟩
    exacts [⟨inl c, rfl⟩, ⟨inr c, rfl⟩]
  · intro β φ ψ h a b hab
    have hmk : ∀ c, Sum.elim (fun c => Quotient.mk S (inl c)) (fun c => Quotient.mk S (inr c)) c =
        Quotient.mk S c := by rintro (c | c) <;> rfl
    rw [hmk, hmk] at hab
    exact Setoid.eqvGen_le (s := Setoid.ker (Sum.elim φ ψ)) (by
      rintro _ _ ⟨p, q, hpq, rfl, rfl⟩
      exact h p q hpq) (Quotient.exact hab)

variable {N : Type*} [Fintype N] [DecidableEq N]
  {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
  {F : D.Circle B → N} {G : D'.Circle B' → N}

/-- Without handles the value is `1` if every class carries one `x` below or `1` above. -/
theorem IsClassLabelling.entryValue_eq (h : IsClassLabelling R F G)
    (x : D.Circle B → KhovanovLabel) (y : D'.Circle B' → KhovanovLabel)
    [Decidable (∀ n, (∑ c with F c = n, if x c = .x then 1 else 0) +
      ∑ c with G c = n, (if y c = .one then 1 else 0) = 1)] :
    entryValue (hD := hD) (hD' := hD') (pointSurface ℤ hD hD' B B' R) x y =
      if ∀ n, (∑ c with F c = n, if x c = .x then 1 else 0) +
        ∑ c with G c = n, (if y c = .one then 1 else 0) = 1 then 1 else 0 := by
  rw [entryValue_pointSurface_of_label F G R ∅ h.surjective h.link h.join x y]
  simp [Finset.prod_boole]

omit [Fintype N] [DecidableEq N]

/-- A saddle from the circles of `S` to those of `U`, beside a disc on the small circle of `A`,
is the saddle followed by the unit: its value asks for `1` on the small circle. -/
theorem entryValue_pointSurface_onCircle
    {φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
    {S U A : Finset (Fin D'.numCrossings)} {σ : MarkedPoint D'.toUnorientedDiagram}
    {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    (hφ : CirclesAgree φ B S) (hφ' : ∀ q, ∃ p, markedCircle q S = markedCircle (φ p) S)
    (hsplit : ∀ q q', markedCircle q A ≠ markedCircle σ A → markedCircle q' A ≠ markedCircle σ A →
      (markedCircle q A = markedCircle q' A ↔ markedCircle q U = markedCircle q' U))
    (hcover : ∀ q, ∃ q', markedCircle q' A ≠ markedCircle σ A ∧
      markedCircle q' S = markedCircle q S ∧ markedCircle q' U = markedCircle q U)
    (hR : ∀ p q, R p q → markedCircle (φ p) S = markedCircle q S ∧
      markedCircle q A ≠ markedCircle σ A)
    (hR' : ∀ q, markedCircle q A ≠ markedCircle σ A → ∃ p, R p q)
    (x : D.Circle B → KhovanovLabel) (y : D'.Circle A → KhovanovLabel)
    (x' : D'.Circle S → KhovanovLabel) (z : D'.Circle U → KhovanovLabel)
    (hx : ∀ p, x' (markedCircle (φ p) S) = x (markedCircle p B))
    (hz : ∀ q, markedCircle q A ≠ markedCircle σ A → y (markedCircle q A) = z (markedCircle q U)) :
    entryValue (hD := hD) (hD' := hD') (pointSurface ℤ hD hD' B A R) x y =
      if y (markedCircle σ A) = .one then
        entryValue (hD := hD') (hD' := hD') (pointSurface ℤ hD' hD' S U Eq) x' z
      else 0 := by
  classical
  obtain ⟨N, _, F₀, G₀, h₀⟩ := exists_isClassLabelling S U
    (Eq : MarkedPoint D'.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
  choose rep hrep using fun d : D'.Circle A => markedCircle_surjective (D := D'.toUnorientedDiagram)
    A d
  choose pre hpre using fun c : D.Circle B => markedCircle_surjective (D := D.toUnorientedDiagram)
    B c
  let α : D.Circle B → D'.Circle S := fun c => markedCircle (φ (pre c)) S
  have hα : ∀ p, α (markedCircle p B) = markedCircle (φ p) S := fun p => (hφ _ p).2 (hpre _)
  have hαb : Function.Bijective α := by
    refine ⟨fun c c' e => (hpre c).symm.trans (((hφ _ _).1 e).trans (hpre c')), fun s => ?_⟩
    obtain ⟨q, rfl⟩ := markedCircle_surjective (D := D'.toUnorientedDiagram) S s
    obtain ⟨p, hp⟩ := hφ' q
    exact ⟨markedCircle p B, (hα p).trans hp.symm⟩
  let G : D'.Circle A → N ⊕ Unit := fun d =>
    if d = markedCircle σ A then inr () else inl (G₀ (markedCircle (rep d) U))
  have hG : ∀ q, markedCircle q A ≠ markedCircle σ A →
      G (markedCircle q A) = inl (G₀ (markedCircle q U)) := fun q hq => by
    simp only [G, if_neg hq]
    exact congrArg (inl ∘ G₀) ((hsplit _ _ ((hrep _).symm ▸ hq) hq).1 (hrep _))
  have hlab : IsClassLabelling R (fun c => (inl (F₀ (α c)) : N ⊕ Unit)) G := by
    refine ⟨?_, fun p q h => ?_, fun {β} φ₁ ψ₁ h a b hab => ?_⟩
    · rintro (n | u)
      · obtain ⟨s | u, rfl⟩ := h₀.surjective n
        · obtain ⟨c, rfl⟩ := hαb.2 s
          exact ⟨inl c, rfl⟩
        · obtain ⟨q, rfl⟩ := markedCircle_surjective (D := D'.toUnorientedDiagram) U u
          obtain ⟨q', hq', -, hU⟩ := hcover q
          exact ⟨inr (markedCircle q' A), (hG q' hq').trans (congrArg (inl ∘ G₀) hU)⟩
      · exact ⟨inr (markedCircle σ A), if_pos rfl⟩
    · obtain ⟨hS, hq⟩ := hR p q h
      rw [hG q hq, hα, hS, h₀.link q q rfl]
    · let αinv := Function.surjInv hαb.2
      have hαinv : ∀ c, αinv (α c) = c := fun c => hαb.1 (Function.surjInv_eq hαb.2 _)
      choose cov hcov using hcover
      choose repU hrepU using fun u : D'.Circle U =>
        markedCircle_surjective (D := D'.toUnorientedDiagram) U u
      let ψ₀ : D'.Circle U → β := fun u => ψ₁ (markedCircle (cov (repU u)) A)
      have hψ₀ : ∀ q, markedCircle q A ≠ markedCircle σ A →
          ψ₀ (markedCircle q U) = ψ₁ (markedCircle q A) := fun q hq =>
        congrArg ψ₁ ((hsplit _ _ (hcov _).1 hq).2 ((hcov _).2.2.trans (hrepU _)))
      have key := h₀.join (fun s => φ₁ (αinv s)) ψ₀ fun q _ e => by
        subst e
        obtain ⟨p, hp⟩ := hR' (cov q) (hcov q).1
        have hs : markedCircle q S = α (markedCircle p B) :=
          (hcov q).2.1.symm.trans ((hR _ _ hp).1.symm.trans (hα p).symm)
        show φ₁ (αinv _) = _
        rw [hs, hαinv, h p _ hp, ← hψ₀ _ (hcov q).1, (hcov q).2.2]
      have hside : ∀ a : D.Circle B ⊕ D'.Circle A, a = inr (markedCircle σ A) ∨
          ∃ a₀, Sum.elim (fun c => (inl (F₀ (α c)) : N ⊕ Unit)) G a = inl (Sum.elim F₀ G₀ a₀) ∧
            Sum.elim φ₁ ψ₁ a = Sum.elim (fun s => φ₁ (αinv s)) ψ₀ a₀ := by
        rintro (c | d)
        · exact .inr ⟨inl (α c), rfl, (congrArg φ₁ (hαinv c)).symm⟩
        · by_cases hd : d = markedCircle σ A
          · exact .inl (congrArg inr hd)
          · refine .inr ⟨inr (markedCircle (rep d) U), if_neg hd, ?_⟩
            show ψ₁ d = ψ₀ _
            rw [hψ₀ _ (by rwa [hrep]), hrep]
      rcases hside a with rfl | ⟨a₀, ha, ha'⟩ <;> rcases hside b with rfl | ⟨b₀, hb, hb'⟩
      · rfl
      · exact absurd ((if_pos rfl).symm.trans (hab.trans hb) :) inr_ne_inl
      · exact absurd (ha.symm.trans (hab.trans (if_pos rfl)) :) inl_ne_inr
      · rw [ha', hb']
        exact key a₀ b₀ (inl_injective (ha.symm.trans (hab.trans hb)))
  rw [hlab.entryValue_eq x y, h₀.entryValue_eq x' z]
  have hleft : ∀ n, (∑ c with (inl (F₀ (α c)) : N ⊕ Unit) = inl n, if x c = .x then 1 else 0) =
      ∑ s with F₀ s = n, if x' s = .x then 1 else 0 := fun n => by
    simp only [Finset.sum_filter, inl.injEq]
    refine (Finset.sum_congr rfl fun c _ => ?_).trans ((Equiv.ofBijective α hαb).sum_comp
      fun s => if F₀ s = n then (if x' s = .x then 1 else 0) else 0)
    rw [Equiv.ofBijective_apply, ← hpre c, hα, hx]
  have hright : ∀ n, (∑ d with G d = inl n, if y d = .one then 1 else 0) =
      ∑ u with G₀ u = n, if z u = .one then 1 else 0 := fun n => by
    have hoff : ∀ {d}, G d = inl n → d ≠ markedCircle σ A := fun {d} hd e =>
      inr_ne_inl ((if_pos e).symm.trans hd :)
    refine Finset.sum_bij (fun d _ => markedCircle (rep d) U) (fun d hd => ?_)
      (fun d hd d' hd' e => ?_) (fun u hu => ?_) fun d hd => ?_ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    · exact inl_injective ((if_neg (hoff hd)).symm.trans hd)
    · rw [← hrep d, ← hrep d']
      exact (hsplit _ _ ((hrep d).symm ▸ hoff hd) ((hrep d').symm ▸ hoff hd')).2 e
    · obtain ⟨q, rfl⟩ := markedCircle_surjective (D := D'.toUnorientedDiagram) U u
      obtain ⟨q', hq', -, hU⟩ := hcover q
      refine ⟨markedCircle q' A, ?_, ?_⟩
      · rw [hG q' hq', hU, hu]
      · exact ((hsplit _ _ ((hrep _).symm ▸ hq') hq').1 (hrep _)).trans hU
    · rw [← hz _ ((hrep d).symm ▸ hoff hd), hrep]
  have hsmall : (∑ c with (inl (F₀ (α c)) : N ⊕ Unit) = inr (), if x c = .x then 1 else 0) +
      (∑ d with G d = inr (), if y d = .one then 1 else 0) =
        if y (markedCircle σ A) = .one then 1 else 0 := by
    rw [Finset.filter_eq_empty_iff.2 fun c _ => inl_ne_inr, Finset.sum_empty, zero_add]
    have hfil : Finset.univ.filter (fun d => G d = inr ()) = {markedCircle σ A} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, G]
      by_cases hd : d = markedCircle σ A <;> simp [hd]
    exact (congrArg (fun s => ∑ d ∈ s, if y d = KhovanovLabel.one then 1 else 0) hfil).trans
      (Finset.sum_singleton _ _)
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  simp only [Sum.forall, hleft, hright, hsmall, forall_const]
  rw [and_comm]
  exact and_congr_left' (by split_ifs with hy <;> simp [hy])

/-- The surface of the points across an edge has the coefficient of the edge. -/
theorem entryValue_pointSurface_insert (hP : D'.IsPlanar) {a : Fin D'.numCrossings}
    (g k : KhovanovGenerator D'.toUnorientedDiagram) (ha : a ∉ g.state)
    (hk : k.state = insert a g.state) :
    entryValue (hD := hD') (hD' := hD') (pointSurface ℤ hD' hD' g.state k.state Eq)
        g.label k.label =
      KhovanovGenerator.edgeCoeff (0 : ℤ) 0 a g k := by
  classical
  obtain ⟨S, x⟩ := g
  obtain ⟨U, y⟩ := k
  obtain rfl : U = insert a S := hk
  replace ha : a ∉ S := ha
  have hcov : S ⋖ insert a S := Finset.covBy_insert ha
  have he := entryValue_edgeEntry (hD := hD') hP S (insert a S) x y
  have hd : KhovanovGenerator.differentialCoeff (0 : ℤ) 0
      (⟨S, x⟩ : KhovanovGenerator D'.toUnorientedDiagram) ⟨insert a S, y⟩ =
      (-1) ^ (S.filter fun b => a < b).card * KhovanovGenerator.edgeCoeff (0 : ℤ) 0 a
        (⟨S, x⟩ : KhovanovGenerator D'.toUnorientedDiagram) ⟨insert a S, y⟩ := by
    rw [KhovanovGenerator.differentialCoeff, Finset.sum_eq_single a (fun b _ hb => if_neg ?_)
      (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨ha, rfl⟩]
    rintro ⟨hb', hS⟩
    have hS : insert a S = insert b S := hS
    exact hb (Finset.mem_insert.1 (hS ▸ Finset.mem_insert_self b S) |>.resolve_right hb')
  have hcard : S.card = (S.filter fun b => a < b).card + (S.filter fun b => b < a).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun b _ h => lt_asymm h)]
    refine (congrArg Finset.card (Finset.ext fun b => ?_))
    simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left, iff_self_and]
    exact fun hb => lt_or_gt_of_ne fun e : a = b => ha (e ▸ hb)
  have hedge : edgeEntry ℤ hD' S (insert a S) =
      ((-1) ^ (S.filter fun b => b < a).card : ℤ) • pointSurface ℤ hD' hD' S (insert a S) Eq := by
    refine (edgeEntry_eq (k := ℤ) hD' (a := a) hcov ?_).trans ?_
    · exact (show insert a S \ S = {a} by simp [ha])
    · exact congrArg₂ (· • ·) rfl (pointSurface_eq_stateSaddle ℤ hD' hcov).symm
  have hsign : ((-1 : ℤ) ^ S.card * (-1) ^ (S.filter fun b => a < b).card) =
      (-1) ^ (S.filter fun b => b < a).card := by
    rw [← pow_add, hcard]
    exact neg_one_pow_congr (by simp [parity_simps]; tauto)
  replace he := ((congrArg (fun e => entryValue (hD := hD') (hD' := hD') e x y) hedge).trans
    (entryValue_smul _ _ x y)).symm.trans he
  rw [hd, ← mul_assoc, hsign] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) he

/-- A saddle with a disc on one more circle is the edge followed by the unit on that circle. -/
theorem entryValue_saddle_disc (S' : Type*) [CommRing S'] (hP : D'.IsPlanar)
    {φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
    {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    {S₀ E₀ F₀ : Finset (Fin D'.numCrossings)} {a : Fin D'.numCrossings}
    {σ : MarkedPoint D'.toUnorientedDiagram}
    (g : KhovanovGenerator D.toUnorientedDiagram) (g₁ g' : KhovanovGenerator D'.toUnorientedDiagram)
    (hφ : CirclesAgree φ g.state g₁.state)
    (hφ' : ∀ q, ∃ p, markedCircle q g₁.state = markedCircle (φ p) g₁.state)
    (hg₁ : ∀ p, g₁.label (markedCircle (φ p) g₁.state) = g.label (markedCircle p g.state))
    (ha : a ∉ g₁.state) (hE : insert a g₁.state ∩ S₀ = E₀) (hF : g'.state ∩ S₀ = F₀)
    (hsd : g'.state \ S₀ = insert a g₁.state \ S₀)
    (hsplit : ∀ q q', markedCircle q g'.state ≠ markedCircle σ g'.state →
      markedCircle q' g'.state ≠ markedCircle σ g'.state →
      (markedCircle q g'.state = markedCircle q' g'.state ↔
        markedCircle q (insert a g₁.state) = markedCircle q' (insert a g₁.state)))
    (hcover : ∀ q, ∃ q', markedCircle q' g'.state ≠ markedCircle σ g'.state ∧
      markedCircle q' g₁.state = markedCircle q g₁.state ∧
      markedCircle q' (insert a g₁.state) = markedCircle q (insert a g₁.state))
    (hR : ∀ p q, R p q → markedCircle (φ p) g₁.state = markedCircle q g₁.state ∧
      markedCircle q g'.state ≠ markedCircle σ g'.state)
    (hR' : ∀ q, markedCircle q g'.state ≠ markedCircle σ g'.state → ∃ p, R p q)
    (w : KhovanovGenerator D'.toUnorientedDiagram → S')
    (hw : ∀ k : KhovanovGenerator D'.toUnorientedDiagram, k.state = insert a g₁.state →
      w k = KhovanovGenerator.edgeCoeff (0 : S') 0 a g₁ k) :
    ((entryValue (hD := hD) (hD' := hD') (pointSurface ℤ hD hD' g.state g'.state R)
      g.label g'.label : ℤ) : S') = adjoinCircle S' _ S₀ E₀ F₀ σ .one w g' := by
  classical
  choose cov hcov using hcover
  obtain ⟨⟨U, m⟩, hs, hl⟩ := exists_generator (insert a g₁.state)
    (fun q => g'.label (markedCircle (cov q) g'.state)) fun p q hpq => congrArg g'.label
      ((hsplit _ _ (hcov p).1 (hcov q).1).2 ((hcov p).2.2.trans (hpq.trans (hcov q).2.2.symm)))
  obtain rfl : U = insert a g₁.state := hs
  have hm : ∀ q, markedCircle q g'.state ≠ markedCircle σ g'.state →
      g'.label (markedCircle q g'.state) = m (markedCircle q (insert a g₁.state)) := fun q hq =>
    ((hl q).trans (congrArg g'.label ((hsplit _ _ (hcov q).1 hq).2 (hcov q).2.2))).symm
  rw [adjoinCircle_apply (z := ⟨_, m⟩) w hE hF hsd hm fun q => ⟨_, (hcov q).1, (hcov q).2.2⟩,
    entryValue_pointSurface_onCircle (hD := hD) (hD' := hD') hφ hφ' hsplit
      (fun q => ⟨_, hcov q⟩) hR hR' g.label g'.label g₁.label m hg₁ hm,
    apply_ite (Int.cast : ℤ → S'), Int.cast_zero]
  refine if_congr Iff.rfl ?_ rfl
  rw [hw ⟨_, m⟩ rfl, entryValue_pointSurface_insert (hD' := hD') hP g₁ ⟨_, m⟩ ha rfl,
      cast_edgeCoeff]

/-- Tubes along a map of points that identifies the circles keep the labels. -/
theorem entryValue_pointSurface_transfer
    {φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
    (hφ : CirclesAgree φ B B') (hφ' : ∀ q, ∃ p, markedCircle q B' = markedCircle (φ p) B')
    (x : D.Circle B → KhovanovLabel) (y : D'.Circle B' → KhovanovLabel)
    [Decidable (∀ p, y (markedCircle (φ p) B') = x (markedCircle p B))] :
    entryValue (hD := hD) (hD' := hD') (pointSurface ℤ hD hD' B B' fun p q => q = φ p) x y =
      if ∀ p, y (markedCircle (φ p) B') = x (markedCircle p B) then 1 else 0 := by
  classical
  choose pre hpre using fun c : D.Circle B =>
    markedCircle_surjective (D := D.toUnorientedDiagram) B c
  have hα : ∀ p, markedCircle (φ (pre (markedCircle p B))) B' = markedCircle (φ p) B' := fun p =>
    (hφ _ p).2 (hpre _)
  rw [entryValue_pointSurface_of_injective (fun c => markedCircle (φ (pre c)) B')
    (fun c c' e => (hpre c).symm.trans (((hφ _ _).1 e).trans (hpre c'))) _ ∅
    (fun p q e => (hα p).trans (congrArg (fun r => markedCircle r B') e).symm)
    (fun c => ⟨pre c, _, rfl, hpre c⟩) (fun q hq => absurd hq (Finset.notMem_empty q))]
  refine if_congr ⟨fun h p => ?_, fun h => ⟨fun c => (h _).trans (congrArg x (hpre c)), ?_⟩⟩
    (by simp) rfl
  · exact (congrArg y (hα p).symm).trans (h.1 _)
  · intro n hn
    obtain ⟨q, rfl⟩ := markedCircle_surjective (D := D'.toUnorientedDiagram) B' n
    obtain ⟨p, hp⟩ := hφ' q
    exact absurd ((hα p).trans hp.symm) (hn _)

end Canon.LinkHomology

end
