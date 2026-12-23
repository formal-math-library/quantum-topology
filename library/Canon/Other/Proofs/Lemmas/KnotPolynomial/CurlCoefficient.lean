import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Bending
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Algebra

/-!
# The box of a curl in a cable

Absorbing the crossings of a curl in `N` parallels leaves nested cups followed by `N * N`
crossings. Its coefficient at the nested cups is found with a functional that reads a sign on
every point and gives an arc from `+` to `-` the weight `u`, from `-` to `+` the weight `-u⁻¹`.
-/

noncomputable section

namespace Canon.BoxSum

open CategoryTheory Finset PlanarMatching Sum

variable {R : Type*} [CommRing R] {M : ℕ}

/-- The weight of an arc by the signs at its left and right end, `true` for `+`. -/
def arcWeight (u u' : R) : Bool → Bool → R
  | true, false => u
  | false, true => -u'
  | _, _ => 0

/-- The other end of the arc at a point of a matching of points on one line. -/
def topPartner (D : PlanarMatching 0 M) (p : Fin M) : Fin M :=
  Sum.elim Fin.elim0 id (D.partner (inr p))

theorem partner_inr (D : PlanarMatching 0 M) (p : Fin M) :
    D.partner (inr p) = inr (topPartner D p) := by
  rw [topPartner]
  rcases D.partner (inr p) with x | x
  · exact x.elim0
  · rfl

theorem topPartner_topPartner (D : PlanarMatching 0 M) (p : Fin M) :
    topPartner D (topPartner D p) = p := by
  have := D.partner_partner (inr p)
  rwa [partner_inr, partner_inr, inr.injEq] at this

theorem topPartner_ne (D : PlanarMatching 0 M) (p : Fin M) : topPartner D p ≠ p := fun h =>
  D.partner_ne (inr p) (by rw [partner_inr, h])

theorem topPartner_noncrossing (D : PlanarMatching 0 M) (p q : Fin M) :
    ¬((topPartner D q : ℕ) < topPartner D p ∧ (topPartner D p : ℕ) < q ∧ (q : ℕ) < p) := by
  have := D.noncrossing (inr p) (inr q)
  simp only [partner_inr, boundaryPosition_inr] at this
  omega

/-- The factor of a point in the weight of a matching: the weight of its arc at the left end. -/
def pointWeight (u u' : R) (v : Fin M → Bool) (D : PlanarMatching 0 M) (p : Fin M) : R :=
  if p < topPartner D p then arcWeight u u' (v p) (v (topPartner D p)) else 1

/-- The weight of a matching with a sign on every point. -/
def signWeight (u u' : R) (v : Fin M → Bool) (D : PlanarMatching 0 M) : R :=
  ∏ p, pointWeight u u' v D p

variable {u u' d : R}

/-- The arcs of a matching with a cap-cup on top. -/
theorem topPartner_comp_capCup (D : PlanarMatching 0 M) (i : Fin (M - 1)) {a a' : Fin M}
    (ha : (a : ℕ) = i) (ha' : (a' : ℕ) = i + 1) :
    topPartner (D.comp (capCup i)) a = a' ∧
      (∀ p, p ≠ a → p ≠ a' → p ≠ topPartner D a → p ≠ topPartner D a' →
        topPartner (D.comp (capCup i)) p = topPartner D p) ∧
      (topPartner D a ≠ a' → topPartner (D.comp (capCup i)) (topPartner D a) = topPartner D a' ∧
        loopCount D (capCup i) = 0) := by
  have low : ∀ p, (stackSetoid D (capCup i)).r (inr (inl p)) (inr (inl (topPartner D p))) := by
    intro p
    have := stackSetoid_rel_lower D (capCup i) (inr p)
    rwa [partner_inr] at this
  have straight : ∀ p : Fin M, p ≠ a → p ≠ a' →
      (stackSetoid D (capCup i)).r (inr (inl p)) (inr (inr p)) := by
    intro p h h'
    have := stackSetoid_rel_upper D (capCup i) (inl p)
    rwa [(capCup_partner_of_ne i p (fun e => h (Fin.ext (e.trans ha.symm)))
      (fun e => h' (Fin.ext (e.trans ha'.symm)))).1] at this
  have hcap : (stackSetoid D (capCup i)).r (inr (inl a)) (inr (inl a')) := by
    have := stackSetoid_rel_upper D (capCup i) (inl a)
    rwa [(capCup_partner_fst i a ha).1, show (⟨i + 1, by omega⟩ : Fin M) = a' from
      Fin.ext ha'.symm] at this
  have key : ∀ p q : Fin M, p ≠ q → (stackSetoid D (capCup i)).r (inr (inr p)) (inr (inr q)) →
      topPartner (D.comp (capCup i)) p = q := by
    intro p q hne h
    have h1 : (D.comp (capCup i)).partner (inr p) = inr q :=
      (stackPartner_eq_iff D (capCup i)).2 ⟨fun e => hne (inr_injective e).symm, h⟩
    rw [partner_inr, inr.injEq] at h1
    exact h1
  refine ⟨?_, fun p h₁ h₂ h₃ h₄ => ?_, fun hne => ?_⟩
  · refine key a a' (fun e => by rw [e] at ha; omega) ?_
    have := stackSetoid_rel_upper D (capCup i) (inr a)
    rwa [(capCup_partner_fst i a ha).2, show (⟨i + 1, by omega⟩ : Fin M) = a' from
      Fin.ext ha'.symm] at this
  · have hq : ∀ b, p ≠ topPartner D b → topPartner D p ≠ b := fun b hb e =>
      hb (e ▸ (topPartner_topPartner D p).symm)
    exact key p _ (topPartner_ne D p).symm (.trans _ _ _ (.symm _ _ (straight p h₁ h₂))
      (.trans _ _ _ (low p) (straight _ (hq a h₃) (hq a' h₄))))
  · have e₁ : topPartner D a' ≠ a := fun e => hne (e ▸ topPartner_topPartner D a')
    have ne : a ≠ a' := fun e => by rw [e] at ha; omega
    refine ⟨key _ _ (fun e => ne ?_) ?_, loopCount_eq_zero fun j => ?_⟩
    · simpa [topPartner_topPartner] using congrArg (topPartner D) e
    · exact .trans _ _ _ (.symm _ _ (straight _ (topPartner_ne D a) hne))
        (.trans _ _ _ (.symm _ _ (low a)) (.trans _ _ _ hcap (.trans _ _ _ (low a')
          (straight _ e₁ (topPartner_ne D a')))))
    · by_cases hja : j = a
      · subst hja
        exact ⟨inr (topPartner D j), .trans _ _ _ (low j) (straight _ (topPartner_ne D j) hne)⟩
      by_cases hja' : j = a'
      · subst hja'
        exact ⟨inr (topPartner D j), .trans _ _ _ (low j) (straight _ e₁ (topPartner_ne D j))⟩
      exact ⟨inr j, straight j hja hja'⟩

/-- The weight of a matching with a cap-cup on top, by the signs at its two ends. -/
theorem signWeight_crossing (hu : u * u' = 1) (hd : d + u ^ 2 + u' ^ 2 = 0)
    (D : PlanarMatching 0 M) (i : Fin (M - 1)) {a a' : Fin M} (ha : (a : ℕ) = i)
    (ha' : (a' : ℕ) = i + 1) (v : Fin M → Bool) (hv : v a = true) (hv' : v a' = false) :
    u * signWeight u u' v D +
      u' * (d ^ loopCount D (capCup i) * signWeight u u' v (D.comp (capCup i))) =
      u' * signWeight u u' (v ∘ Equiv.swap a a') D := by
  have hlt : a < a' := Fin.lt_def.2 (by omega)
  have hne : a ≠ a' := hlt.ne
  obtain ⟨hEa, hErest, hEb⟩ := topPartner_comp_capCup D i ha ha'
  set E := D.comp (capCup i)
  set b := topPartner D a with hb
  set b' := topPartner D a' with hb'
  have hDb : topPartner D b = a := topPartner_topPartner D a
  have hDb' : topPartner D b' = a' := topPartner_topPartner D a'
  have hEa' : topPartner E a' = a := hEa ▸ topPartner_topPartner E a
  have hs : ∀ p, p ≠ a → p ≠ a' → (v ∘ Equiv.swap a a') p = v p := fun p h h' => by
    simp [Equiv.swap_apply_of_ne_of_ne h h']
  by_cases hab : b = a'
  · -- the two ends are joined: a loop
    have hba : b' = a := by rw [hb', ← hab]; exact hDb
    have hE : E = D := PlanarMatching.ext (funext fun x => by
      rcases x with x | p
      · exact x.elim0
      rw [partner_inr, partner_inr]
      refine congrArg inr ?_
      by_cases hp : p = a
      · rw [hp, hEa, ← hb, hab]
      by_cases hp' : p = a'
      · rw [hp', hEa', ← hb', hba]
      exact hErest p hp hp' (hab ▸ hp') (hba ▸ hp))
    have hloop : loopCount D (capCup i) = 1 := by
      refine loopCount_eq_one {p | p = a ∨ p = a'} (Or.inl rfl) ?_ ?_ ?_ ?_
      · rintro p (rfl | rfl)
        · exact .refl _
        · have := stackSetoid_rel_lower D (capCup i) (inr a)
          rwa [partner_inr, ← hb, hab] at this
      · rintro p (rfl | rfl)
        · exact ⟨a', Or.inr rfl, by rw [partner_inr, ← hb, hab]⟩
        · exact ⟨a, Or.inl rfl, by rw [partner_inr, ← hb', hba]⟩
      · rintro p (rfl | rfl)
        · exact ⟨a', Or.inr rfl, (capCup_partner_fst i _ ha).1.trans
            (congrArg inl (Fin.ext ha'.symm))⟩
        · exact ⟨a, Or.inl rfl, (capCup_partner_snd i _ ha').1.trans
            (congrArg inl (Fin.ext ha.symm))⟩
      · intro p hp
        refine ⟨inr p, ?_⟩
        have := stackSetoid_rel_upper D (capCup i) (inl p)
        rwa [(capCup_partner_of_ne i p (fun e => hp (Or.inl (Fin.ext (e.trans ha.symm))))
          (fun e => hp (Or.inr (Fin.ext (e.trans ha'.symm))))).1] at this
    have hlt' : a < topPartner D a := by rwa [← hb, hab]
    have hfac : ∀ w, signWeight u u' w D =
        arcWeight u u' (w a) (w a') * ∏ p ∈ univ.erase a, pointWeight u u' w D p := fun w => by
      rw [signWeight, ← mul_prod_erase _ _ (mem_univ a), pointWeight, if_pos hlt', ← hb, hab]
    have hrest : ∏ p ∈ univ.erase a, pointWeight u u' (v ∘ Equiv.swap a a') D p =
        ∏ p ∈ univ.erase a, pointWeight u u' v D p := by
      refine prod_congr rfl fun p hp => ?_
      have hp := (mem_erase.1 hp).1
      by_cases hp' : p = a'
      · rw [hp', pointWeight, pointWeight, ← hb', hba, if_neg hlt.not_gt, if_neg hlt.not_gt]
      · have h₁ : topPartner D p ≠ a := fun e => hp' (by
          rw [← topPartner_topPartner D p, e, ← hb, hab])
        have h₂ : topPartner D p ≠ a' := fun e => hp (by
          rw [← topPartner_topPartner D p, e, ← hb', hba])
        rw [pointWeight, pointWeight, hs p hp hp', hs _ h₁ h₂]
    rw [hE, hloop, pow_one, hfac, hfac, hrest]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hv, hv',
      arcWeight]
    linear_combination (∏ p ∈ univ.erase a, pointWeight u u' v D p) * ((d * hu) + hd)
  · -- the ends lead to `b` and `b'`
    obtain ⟨hEbb, hloop⟩ := hEb hab
    have hEb' : topPartner E b' = b := hEbb ▸ topPartner_topPartner E b
    have n1 : b ≠ a := topPartner_ne D a
    have n2 : b' ≠ a' := topPartner_ne D a'
    have n3 : b' ≠ a := fun e => hab (by rw [hb, ← e]; exact hDb')
    have n4 : b ≠ b' := fun e => hne (by rw [← hDb, e, hDb'])
    set s : Finset (Fin M) := {a, a', b, b'}
    have hsplit : ∀ (w : Fin M → Bool) (F : PlanarMatching 0 M), signWeight u u' w F =
        pointWeight u u' w F a * pointWeight u u' w F a' * pointWeight u u' w F b *
          pointWeight u u' w F b' * ∏ p ∈ sᶜ, pointWeight u u' w F p := fun w F => by
      rw [signWeight, ← prod_mul_prod_compl s, prod_insert (by simp [hne, n1.symm, n3.symm]),
        prod_insert (by simp [Ne.symm hab, n2.symm]), prod_pair n4]
      ring
    have hout : ∀ p ∈ sᶜ, p ≠ a ∧ p ≠ a' ∧ p ≠ b ∧ p ≠ b' := fun p hp => by
      simpa [s] using hp
    have hrestE : ∏ p ∈ sᶜ, pointWeight u u' v E p = ∏ p ∈ sᶜ, pointWeight u u' v D p := by
      refine prod_congr rfl fun p hp => ?_
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hout p hp
      rw [pointWeight, pointWeight, hErest p h₁ h₂ h₃ h₄]
    have hrest : ∏ p ∈ sᶜ, pointWeight u u' (v ∘ Equiv.swap a a') D p =
        ∏ p ∈ sᶜ, pointWeight u u' v D p := by
      refine prod_congr rfl fun p hp => ?_
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hout p hp
      have e₁ : topPartner D p ≠ a := fun e => h₃ (by rw [hb, ← e, topPartner_topPartner])
      have e₂ : topPartner D p ≠ a' := fun e => h₄ (by rw [hb', ← e, topPartner_topPartner])
      rw [pointWeight, pointWeight, hs p h₁ h₂, hs _ e₁ e₂]
    have hpos : (b' < b ∧ b < a) ∨ (b < a ∧ a' < b') ∨ (a' < b' ∧ b' < b) := by
      have c1 := topPartner_noncrossing D a a'
      have c2 := topPartner_noncrossing D a' a
      have c3 := topPartner_noncrossing D b b'
      have c4 := topPartner_noncrossing D b' b
      have c5 := topPartner_noncrossing D a b'
      have c6 := topPartner_noncrossing D b' a
      have c7 := topPartner_noncrossing D a' b
      have c8 := topPartner_noncrossing D b a'
      simp only [hDb, hDb', ← hb, ← hb'] at c1 c2 c3 c4 c5 c6 c7 c8
      simp only [ne_eq, Fin.ext_iff] at hab n1 n2 n3 n4
      simp only [Fin.lt_def]
      omega
    rw [hloop, pow_zero, one_mul, hsplit v D, hsplit v E, hsplit _ D, hrestE, hrest]
    simp only [pointWeight, hEa, hEa', hEbb, hEb', hDb, hDb', ← hb, ← hb', Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne n1 hab,
      Equiv.swap_apply_of_ne_of_ne n3 n2, hv, hv', if_pos hlt, if_neg hlt.not_gt]
    rcases hpos with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have h₃ : b < a' := h₂.trans hlt
      simp only [if_pos h₂, if_neg h₂.not_gt, if_pos (h₁.trans h₃), if_neg (h₁.trans h₃).not_gt,
        if_pos h₁, if_neg h₁.not_gt]
      cases v b <;> cases v b' <;> simp only [arcWeight] <;>
        grind
    · have h₃ : b < b' := h₁.trans (hlt.trans h₂)
      simp only [if_pos h₁, if_neg h₁.not_gt, if_pos h₂, if_neg h₂.not_gt, if_pos h₃,
        if_neg h₃.not_gt]
      cases v b <;> cases v b' <;> simp only [arcWeight] <;>
        grind
    · have h₃ : a < b := hlt.trans (h₁.trans h₂)
      simp only [if_pos h₁, if_neg h₁.not_gt, if_pos h₂, if_neg h₂.not_gt, if_pos h₃,
        if_neg h₃.not_gt]
      cases v b <;> cases v b' <;> simp only [arcWeight] <;>
        grind

/-- The functional on combinations of matchings that reads the signs `v`. -/
def signEval (d u u' : R) (v : Fin M → Bool) : (TLCat.of d 0 ⟶ TLCat.of d M) →ₗ[R] R :=
  (TL.basis d 0 M).constr R (signWeight u u' v)

theorem signEval_diagram (v : Fin M → Bool) (D : PlanarMatching 0 M) :
    signEval d u u' v (TL.diagram d D) = signWeight u u' v D := by
  rw [signEval, ← TL.basis_apply, Module.Basis.constr_basis]

/-- Reading `+ -` on top of a crossing is `u⁻¹` times reading `- +` below it. -/
theorem signEval_comp_crossing (hu : u * u' = 1) (hd : d + u ^ 2 + u' ^ 2 = 0) (i : Fin (M - 1))
    {a a' : Fin M} (ha : (a : ℕ) = i) (ha' : (a' : ℕ) = i + 1) (v : Fin M → Bool)
    (hv : v a = true) (hv' : v a' = false) (x : TLCat.of d 0 ⟶ TLCat.of d M) :
    signEval d u u' v (x ≫ (u • 𝟙 _ + u' • TL.diagram d (capCup i))) =
      u' * signEval d u u' (v ∘ Equiv.swap a a') x := by
  refine LinearMap.congr_fun (f := (signEval d u u' v).comp (Linear.rightComp R (TLCat.of d 0)
    (u • 𝟙 (TLCat.of d M) + u' • TL.diagram d (capCup i))))
    (g := u' • signEval d u u' (v ∘ Equiv.swap a a')) ((TL.basis d 0 M).ext fun D => ?_) x
  rw [LinearMap.comp_apply, Linear.rightComp_apply, LinearMap.smul_apply, TL.basis_apply,
    Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul, Category.comp_id, TL.diagram_comp,
    map_add, map_smul, map_smul, map_smul, signEval_diagram, signEval_diagram, signEval_diagram]
  simp only [smul_eq_mul]
  exact signWeight_crossing hu hd D i ha ha' v hv hv'

variable {N : ℕ}

/-- The signs `+` on the left bundle, `-` on the right one. -/
def splitSigns (N : ℕ) (p : Fin (N + N)) : Bool :=
  decide ((p : ℕ) < N)

/-- With `+` on the left bundle and `-` on the right, only the nested cups have a weight. -/
theorem signWeight_splitSigns (D : PlanarMatching 0 (N + N)) :
    signWeight u u' (splitSigns N) D = if D = nestedCup N then u ^ N else 0 := by
  have hnest : ∀ p, topPartner (nestedCup N) p = p.rev := fun p => rfl
  split_ifs with hD
  · subst hD
    rw [signWeight, Fin.prod_univ_add]
    have h1 : ∀ p : Fin N, pointWeight u u' (splitSigns N) (nestedCup N) (Fin.castAdd N p) = u := by
      intro p
      have hp := p.isLt
      rw [pointWeight, hnest, if_pos (Fin.lt_def.2 (by simp [Fin.val_rev]; omega))]
      rw [show splitSigns N (Fin.castAdd N p) = true by simp [splitSigns],
        show splitSigns N (Fin.castAdd N p).rev = false by simp [splitSigns, Fin.val_rev]; omega]
      rfl
    have h2 : ∀ p : Fin N, pointWeight u u' (splitSigns N) (nestedCup N) (Fin.natAdd N p) = 1 := by
      intro p
      rw [pointWeight, hnest, if_neg (by simp [Fin.lt_def, Fin.val_rev]; omega)]
    rw [prod_congr rfl fun p _ => h1 p, prod_congr rfl fun p _ => h2 p]
    simp
  · by_contra hne
    refine hD ?_
    have hcross : ∀ p : Fin (N + N), (p : ℕ) < N → N ≤ (topPartner D p : ℕ) := by
      intro p hp
      by_contra hq
      push Not at hq
      refine hne ?_
      rcases lt_or_gt_of_ne (topPartner_ne D p) with h | h
      · refine prod_eq_zero (mem_univ (topPartner D p)) ?_
        rw [pointWeight, topPartner_topPartner, if_pos h]
        simp [splitSigns, arcWeight, hp, hq]
      · refine prod_eq_zero (mem_univ p) ?_
        rw [pointWeight, if_pos h]
        simp [splitSigns, arcWeight, hp, hq]
    let f : Fin N → Fin N := fun p =>
      ⟨N + N - 1 - topPartner D ⟨p, by omega⟩, by have := hcross ⟨p, by omega⟩ p.isLt; omega⟩
    have hf : StrictMono f := by
      intro p q hpq
      have hq := hcross ⟨q, by omega⟩ q.isLt
      have hp := hcross ⟨p, by omega⟩ p.isLt
      have := topPartner_noncrossing D (topPartner D ⟨q, by omega⟩) (topPartner D ⟨p, by omega⟩)
      simp only [topPartner_topPartner] at this
      have hne' : topPartner D ⟨p, by omega⟩ ≠ topPartner D ⟨q, by omega⟩ := fun e => hpq.ne
        (Fin.ext (congrArg Fin.val (Function.Involutive.injective (topPartner_topPartner D) e) :))
      simp only [ne_eq, Fin.ext_iff] at hne'
      simp only [f, Fin.lt_def] at hpq ⊢
      omega
    have hid : f = id := hf.range_inj strictMono_id |>.1 <| by
      rw [Set.range_id]
      exact (Finite.injective_iff_surjective.1 hf.injective).range_eq
    have hlow : ∀ p : Fin (N + N), (p : ℕ) < N → topPartner D p = p.rev := by
      intro p hp
      have h : N + N - 1 - (topPartner D p : ℕ) = p :=
        congrArg Fin.val (congrFun hid ⟨p, hp⟩)
      have := (topPartner D p).isLt
      exact Fin.ext (by rw [Fin.val_rev]; omega)
    refine PlanarMatching.ext (funext fun x => ?_)
    rcases x with x | p
    · exact x.elim0
    rw [partner_inr, nestedCup_partner]
    refine congrArg inr ?_
    by_cases hp : (p : ℕ) < N
    · exact hlow p hp
    · have h := hlow p.rev (by rw [Fin.val_rev]; omega)
      rw [Fin.rev_rev] at h
      exact (congrArg (topPartner D) h.symm).trans (topPartner_topPartner D _)

theorem signEval_splitSigns (x : TLCat.of d 0 ⟶ TLCat.of d (N + N)) :
    signEval d u u' (splitSigns N) x = (TL.basis d 0 (N + N)).repr x (nestedCup N) * u ^ N := by
  classical
  refine LinearMap.congr_fun (g := ((TL.basis d 0 (N + N)).coord (nestedCup N)).smulRight (u ^ N))
    ((TL.basis d 0 (N + N)).ext fun D => ?_) x
  rw [LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    TL.basis_apply, signEval_diagram, signWeight_splitSigns, Finsupp.single_apply]
  split_ifs <;> simp

/-- The strand at which the step `k` of absorbing a curl in `N` parallels puts its crossing. -/
def curlIndex (N k : ℕ) : ℕ :=
  (N - 1 - k % N) + k / N

/-- The box left after absorbing `k` crossings of a curl in `N` parallels. -/
def curlBox (d u u' : R) (N : ℕ) : ℕ → (TLCat.of d 0 ⟶ TLCat.of d (N + N))
  | 0 => TL.diagram d (nestedCup N)
  | k + 1 =>
    if h : curlIndex N k < N + N - 1 then
      curlBox d u u' N k ≫ (u • 𝟙 _ + u' • TL.diagram d (capCup ⟨curlIndex N k, h⟩))
    else curlBox d u u' N k

/-- The signs after `k` steps that lead to those of the split bundles. -/
def stepSigns (N k : ℕ) (p : Fin (N + N)) : Bool :=
  decide ((p : ℕ) < k / N ∨ (p : ℕ) = k / N + N - k % N ∨ k / N + N < p)

theorem signEval_curlBox (hu : u * u' = 1) (hd : d + u ^ 2 + u' ^ 2 = 0) :
    ∀ k ≤ N * N, signEval d u u' (stepSigns N k) (curlBox d u u' N k) = u' ^ k * (-u') ^ N := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [curlBox, signEval_diagram, signWeight, Fin.prod_univ_add]
    have h1 : ∀ p : Fin N,
        pointWeight u u' (stepSigns N 0) (nestedCup N) (Fin.castAdd N p) = -u' := by
      intro p
      rw [pointWeight, show topPartner (nestedCup N) (Fin.castAdd N p) = (Fin.castAdd N p).rev
        from rfl, if_pos (Fin.lt_def.2 (by simp [Fin.val_rev]; omega))]
      rw [show stepSigns N 0 (Fin.castAdd N p) = false by simp [stepSigns]; omega,
        show stepSigns N 0 (Fin.castAdd N p).rev = true by simp [stepSigns, Fin.val_rev]; omega]
      rfl
    have h2 : ∀ p : Fin N,
        pointWeight u u' (stepSigns N 0) (nestedCup N) (Fin.natAdd N p) = 1 := by
      intro p
      rw [pointWeight, show topPartner (nestedCup N) (Fin.natAdd N p) = (Fin.natAdd N p).rev
        from rfl, if_neg (by simp [Fin.lt_def, Fin.val_rev]; omega)]
    rw [prod_congr rfl fun p _ => h1 p, prod_congr rfl fun p _ => h2 p]
    simp
  | succ k ih =>
    intro hk
    have hN : 0 < N := Nat.pos_of_ne_zero fun h => by subst h; omega
    have hq : k / N < N := Nat.div_lt_of_lt_mul (by omega)
    have hr : k % N < N := Nat.mod_lt _ hN
    have hsucc : ((k + 1) / N = k / N ∧ (k + 1) % N = k % N + 1 ∧ k % N + 1 < N) ∨
        ((k + 1) / N = k / N + 1 ∧ (k + 1) % N = 0 ∧ k % N + 1 = N) := by
      have e := Nat.div_add_mod k N
      rcases Nat.lt_or_ge (k % N + 1) N with h | h
      · left
        have := Nat.div_mod_unique (a := k + 1) (d := k / N) (c := k % N + 1) hN |>.2
          ⟨by omega, h⟩
        exact ⟨this.1, this.2, h⟩
      · right
        have := Nat.div_mod_unique (a := k + 1) (d := k / N + 1) (c := 0) hN |>.2
          ⟨by rw [Nat.mul_add]; omega, hN⟩
        exact ⟨this.1, this.2, by omega⟩
    have hi : curlIndex N k < N + N - 1 := by unfold curlIndex; omega
    rw [curlBox, dif_pos hi, signEval_comp_crossing hu hd ⟨curlIndex N k, hi⟩
      (a := ⟨curlIndex N k, by omega⟩) (a' := ⟨curlIndex N k + 1, by omega⟩) rfl rfl]
    · rw [show stepSigns N (k + 1) ∘ Equiv.swap _ _ = stepSigns N k from funext fun p => by
        simp only [Function.comp_apply, Equiv.swap_apply_def, stepSigns, decide_eq_decide,
          curlIndex, Fin.ext_iff]
        split_ifs <;> (try dsimp only) <;>
          generalize k / N = q, k % N = r, (k + 1) / N = q', (k + 1) % N = r' at * <;>
          omega, ih (by omega), pow_succ']
      ring
    · simp only [stepSigns, curlIndex] at hi ⊢
      refine decide_eq_true ?_
      generalize k / N = q, k % N = r, (k + 1) / N = q', (k + 1) % N = r' at *
      omega
    · simp only [stepSigns, curlIndex] at hi ⊢
      refine decide_eq_false ?_
      generalize k / N = q, k % N = r, (k + 1) / N = q', (k + 1) % N = r' at *
      omega

/-- The coefficient of the nested cups in the box of a curl in `N` parallels. -/
theorem curlBox_coeff (hu : u * u' = 1) (hd : d + u ^ 2 + u' ^ 2 = 0) (N : ℕ) :
    (TL.basis d 0 (N + N)).repr (curlBox d u u' N (N * N)) (nestedCup N) =
      (-1) ^ N * u' ^ (N * N + 2 * N) := by
  have h := signEval_curlBox hu hd (N * N) le_rfl
  have he : stepSigns N (N * N) = splitSigns N := funext fun p => by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact absurd p.isLt (by omega)
    simp only [stepSigns, splitSigns, decide_eq_decide, Nat.mul_div_cancel_left _ hN,
      Nat.mul_mod_right]
    omega
  rw [he, signEval_splitSigns] at h
  set c := (TL.basis d 0 (N + N)).repr (curlBox d u u' N (N * N)) (nestedCup N)
  calc c = c * (u * u') ^ N := by rw [hu, one_pow, mul_one]
    _ = c * u ^ N * u' ^ N := by rw [mul_pow, mul_assoc]
    _ = u' ^ (N * N) * (-u') ^ N * u' ^ N := by rw [h]
    _ = (-1) ^ N * u' ^ (N * N + 2 * N) := by
      rw [neg_pow, pow_add, pow_mul' u' 2 N]
      ring

end Canon.BoxSum

end
