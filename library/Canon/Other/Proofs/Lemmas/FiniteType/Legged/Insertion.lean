import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Kirchhoff
import Mathlib.Tactic.Module

/-!
# Inserting an antisymmetric combination at a vertex

Inserting a combination of legged graphs that is antisymmetric in its three legs gives the same
result at the two ends of an edge. This follows from the Kirchhoff law, two being invertible.
-/

namespace Canon.FiniteType.LeggedGraph

variable {V V' W W' J L L' : Type}

/-- A transport is one of the internal ends followed by one of the legs. -/
lemma map_sumCongr (e : W × Fin 3 ≃ W' × Fin 3) (π : L ≃ L') (P : LeggedGraph W L) :
    P.map (e.sumCongr π) = (P.rewire e).mapLegs π := by
  rw [rewire, mapLegs, map_map]
  congr 1
  ext (p | p) <;> rfl

/-- Relabelling legs commutes with transporting internal ends. -/
lemma mapLegs_rewire (e : W × Fin 3 ≃ W' × Fin 3) (π : L ≃ L') (P : LeggedGraph W L) :
    (P.mapLegs π).rewire e = (P.rewire e).mapLegs π := by
  rw [rewire, rewire, mapLegs, mapLegs, map_map, map_map]
  congr 1
  ext (p | p) <;> rfl

section Linear

variable {R : Type*} [CommRing R] [Fintype L] [Fintype L'] [Fintype W]

variable (R) in
/-- Relabelling of legs, on classes. -/
noncomputable def mapLegsCls (π : L ≃ L') : LeggedSpace R L →ₗ[R] LeggedSpace R L' :=
  liftSpace R (fun _ P ↦ cls R (P.mapLegs π))
    (fun _ _ P σ ↦ by rw [mapVertices, ← mapLegs_rewire]; exact cls_mapVertices (P.mapLegs π) σ)
    (fun _ P v s ↦ by rw [← mapLegs_rewire, cls_atVertex])
    (fun _ P v w hne he ↦ by
      rw [← mapLegs_rewire, ← mapLegs_rewire, ← mapLegs_rewire]
      refine cls_ihx _ _ _ hne ?_
      refine (map_mate _ P (.inl (v, 2))).trans ?_
      rw [he]
      rfl)

/-- Relabelling on classes is relabelling. -/
lemma mapLegsCls_cls (π : L ≃ L') (P : LeggedGraph W L) :
    mapLegsCls R π (cls R P) = cls R (P.mapLegs π) := by
  rw [mapLegsCls, liftSpace_cls _ _ _ _ P (Fintype.equivFin W), mapVertices, ← mapLegs_rewire]
  exact cls_mapVertices _ _

/-- Relabelling by the identity changes nothing. -/
lemma mapLegsCls_refl (u : LeggedSpace R L) : mapLegsCls R (Equiv.refl L) u = u := by
  refine LinearMap.congr_fun (f := mapLegsCls R (Equiv.refl L)) (g := LinearMap.id)
    (hom_ext fun n D ↦ ?_) u
  rw [mapLegsCls_cls, mapLegs, Equiv.sumCongr_refl, map_refl]
  rfl

/-- Relabelling twice is relabelling along the composite. -/
lemma mapLegsCls_trans {L'' : Type} [Fintype L''] (π : L ≃ L') (ρ : L' ≃ L'')
    (u : LeggedSpace R L) : mapLegsCls R ρ (mapLegsCls R π u) = mapLegsCls R (π.trans ρ) u := by
  refine LinearMap.congr_fun (f := mapLegsCls R ρ ∘ₗ mapLegsCls R π)
    (g := mapLegsCls R (π.trans ρ)) (hom_ext fun n D ↦ ?_) u
  rw [LinearMap.comp_apply, mapLegsCls_cls, mapLegsCls_cls, mapLegsCls_cls, mapLegs, mapLegs,
    mapLegs, map_map]
  congr 2
  ext (p | p) <;> rfl

/-- A combination is antisymmetric in its legs. -/
def IsAntisymmetric [DecidableEq L] (u : LeggedSpace R L) : Prop :=
  ∀ π : Equiv.Perm L, mapLegsCls R π u = ((Equiv.Perm.sign π : ℤ) : R) • u

end Linear

section Attach

variable [DecidableEq W] [DecidableEq W'] [DecidableEq L] [DecidableEq L']

/-- Attaching a new leg commutes with transport. -/
lemma attach_map (P : LeggedGraph W L) (e : W × Fin 3 ≃ W' × Fin 3) (π : L ≃ L')
    (h : LeggedPort W L) :
    attach (P.map (e.sumCongr π)) (e.sumCongr π h) =
      (attach P h).map
        ((sumPorts e (Equiv.refl (Fin 1 × Fin 3))).sumCongr (π.sumCongr (Equiv.refl (Fin 1)))) := by
  set g := (sumPorts e (Equiv.refl (Fin 1 × Fin 3))).sumCongr (π.sumCongr (Equiv.refl (Fin 1)))
  have hold : ∀ p, g (oldEnd p) = oldEnd (e.sumCongr π p) := by
    rintro (⟨x, i⟩ | l) <;> rfl
  have hnew : ∀ i, g (newEnd i) = newEnd i := fun i ↦ rfl
  have hu : (P.map (e.sumCongr π)).union lollipop = (P.union lollipop).map g := by
    refine eq_of_mate fun p ↦ ?_
    obtain ⟨p, rfl⟩ := g.surjective p
    obtain ⟨p | p, rfl⟩ := unionPorts.surjective p
    · rw [map_mate, union_mate_inl]
      change ((P.map _).union lollipop).mate (g (oldEnd p)) = g (oldEnd (P.mate p))
      rw [hold, hold]
      exact (union_mate_inl _ _ _).trans (congrArg _ (congrArg _ (map_mate _ P p)))
    · have hg : ∀ p, g (unionPorts (.inr p)) = unionPorts (.inr p) := by
        rintro (⟨y, j⟩ | m) <;> rfl
      rw [map_mate, union_mate_inr, hg, hg]
      exact union_mate_inr _ _ _
  rw [attach, attach, hu, map_map, map_map]
  congr 1
  refine Equiv.ext fun p ↦ ?_
  simp only [Equiv.trans_apply]
  rw [← hnew 0, ← hold, g.injective.swap_apply]

/-- Away from the chosen leg attaching keeps the edges. -/
lemma attach_mate_old (P : LeggedGraph W L) (l : L) (p : LeggedPort W L)
    (hp : p ≠ .inr l) (hp' : P.mate p ≠ .inr l) :
    (attach P (.inr l)).mate (oldEnd p) = oldEnd (P.mate p) := by
  have hne : ∀ q i, oldEnd (W := W) (L := L) q ≠ newEnd i := by
    rintro (⟨x, i⟩ | l) j e <;> simp [oldEnd, newEnd, unionPorts] at e
  have hinj : Function.Injective (oldEnd (W := W) (L := L)) :=
    fun a b h ↦ Sum.inl_injective (unionPorts.injective h)
  rw [attach, map_mate_apply, Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne (hinj.ne hp) (hne _ _)]
  rw [show (P.union lollipop).mate (oldEnd p) = oldEnd (P.mate p) from union_mate_inl P _ p,
    Equiv.swap_apply_of_ne_of_ne (hinj.ne hp') (hne _ _)]

/-- The three edges at the new vertex next to the chosen leg. -/
lemma attach_mate_neighbour (P : LeggedGraph W L) (l : L) :
    (attach P (.inr l)).mate (oldEnd (P.mate (.inr l))) = newEnd 0 ∧
      (attach P (.inr l)).mate (newEnd 1) = oldEnd (.inr l) ∧
      (attach P (.inr l)).mate (newEnd 2) = .inr (.inr 0) := by
  have hne : ∀ q i, oldEnd (W := W) (L := L) q ≠ newEnd i := by
    rintro (⟨x, i⟩ | l) j e <;> simp [oldEnd, newEnd, unionPorts] at e
  have hinj : Function.Injective (oldEnd (W := W) (L := L)) :=
    fun a b h ↦ Sum.inl_injective (unionPorts.injective h)
  obtain ⟨h0, h1, h2⟩ := union_lollipop_newEnd P
  refine ⟨?_, ?_, ?_⟩ <;> rw [attach, map_mate_apply, Equiv.symm_swap]
  · rw [Equiv.swap_apply_of_ne_of_ne (hinj.ne (P.mate_ne _)) (hne _ _),
      show (P.union lollipop).mate (oldEnd (P.mate (.inr l))) = oldEnd (.inr l) from
        (union_mate_inl P _ _).trans (by rw [P.mate_mate]; rfl), Equiv.swap_apply_left]
  · rw [Equiv.swap_apply_of_ne_of_ne (hne _ _).symm (by simp [newEnd]), h1,
      Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne (hne _ _).symm (by simp [newEnd]), h2,
      Equiv.swap_apply_of_ne_of_ne (by simp [oldEnd, unionPorts]) (by simp [newEnd])]

/-- Exchanging the chosen leg with the new one exchanges two ends of the new vertex. -/
lemma attach_swap_legs (P : LeggedGraph W L) (l : L) :
    (attach P (.inr l)).mapLegs (Equiv.swap (.inl l) (.inr 0)) =
      (attach P (.inr l)).rewire (atVertex (.inr 0) (Equiv.swap (1 : Fin 3) 2)) := by
  have key : ∀ {α : Type} [DecidableEq α] (m : α → α) (a b c d : α), Function.Involutive m →
      m a = c → m b = d → a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d → ∀ x,
        Equiv.swap c d (m (Equiv.swap c d x)) = Equiv.swap a b (m (Equiv.swap a b x)) := by
    intro α _ m a b c d hm hac hbd h₁ h₂ h₃ h₄ h₅ h₆ x
    have hca : m c = a := by rw [← hac, hm]
    have hdb : m d = b := by rw [← hbd, hm]
    have hi := fun y ↦ hm y
    simp only [Equiv.swap_apply_def]
    grind
  have hl : Equiv.sumCongr (Equiv.refl ((W ⊕ Fin 1) × Fin 3))
      (Equiv.swap (Sum.inl l : L ⊕ Fin 1) (.inr 0)) =
        Equiv.swap (oldEnd (.inr l)) (.inr (.inr 0)) := by
    refine Equiv.ext fun p ↦ ?_
    rcases p with p | p
    · simp [oldEnd, unionPorts, Equiv.swap_apply_of_ne_of_ne]
    · exact (Sum.inr_injective.swap_apply _ _ p).symm
  have hv : Equiv.sumCongr (atVertex (.inr 0) (Equiv.swap (1 : Fin 3) 2))
      (Equiv.refl (L ⊕ Fin 1)) = Equiv.swap (newEnd (W := W) 1) (newEnd 2) := by
    refine Equiv.ext fun p ↦ ?_
    rcases p with ⟨x | x, i⟩ | p
    · simp [atVertex, newEnd, Equiv.swap_apply_of_ne_of_ne]
    · obtain rfl : x = 0 := Subsingleton.elim _ _
      have hsw := Function.Injective.swap_apply
        (f := fun i ↦ (newEnd i : LeggedPort (W ⊕ Fin 1) (L ⊕ Fin 1)))
        (fun a b h ↦ (Prod.mk.inj (Sum.inl.inj h)).2) 1 2 i
      simpa [atVertex, newEnd] using hsw.symm
    · simp [newEnd, Equiv.swap_apply_of_ne_of_ne]
  refine eq_of_mate fun x ↦ ?_
  rw [mapLegs, rewire, hl, hv, map_mate_apply, map_mate_apply, Equiv.symm_swap, Equiv.symm_swap]
  exact key _ _ _ _ _ (attach P (.inr l)).mate_mate (attach_mate_neighbour P l).2.1
    (attach_mate_neighbour P l).2.2 (by simp [newEnd]) (by simp [oldEnd, unionPorts])
    (by simp [newEnd, oldEnd, unionPorts]) (by simp [newEnd]) (by simp [newEnd, oldEnd, unionPorts])
    (by simp [newEnd]) x

variable {R : Type*} [CommRing R] [Fintype L] [Fintype L'] [Fintype W]

omit [DecidableEq L'] [Fintype L'] [Fintype W] in
/-- The class of an attachment to a transported diagram. -/
lemma attachValue_rewire [Fintype W'] (P : LeggedGraph W L) (e : W × Fin 3 ≃ W' × Fin 3) (l : L) :
    attachValue (R := R) (P.rewire e) (.inr l) =
      cls R ((attach P (.inr l)).rewire (sumPorts e (Equiv.refl _))) := by
  rw [attachValue]
  have := attach_map P e (Equiv.refl L) (.inr l)
  rw [Equiv.sumCongr_refl] at this
  exact congrArg (cls R) this

variable (R) in
/-- Attaching a new leg next to the leg `l`, on classes. -/
noncomputable def attachCls (l : L) : LeggedSpace R L →ₗ[R] LeggedSpace R (L ⊕ Fin 1) :=
  liftSpace R (fun _ P ↦ attachValue P (.inr l))
    (fun _ _ P σ ↦ by
      rw [mapVertices, attachValue_rewire]
      refine Eq.trans ?_ (cls_mapVertices (attach P (.inr l)) (σ.sumCongr (Equiv.refl _)))
      rw [mapVertices]
      congr 2
      refine Equiv.ext fun ⟨x, i⟩ ↦ ?_
      rcases x with x | x <;> simp)
    (fun _ P v s ↦ by
      rw [attachValue_rewire, attachValue]
      refine Eq.trans ?_ (cls_atVertex (attach P (.inr l)) (.inl v) s)
      congr 2
      refine Equiv.ext fun ⟨x, i⟩ ↦ ?_
      rcases x with x | x
      · by_cases hx : x = v <;> simp [atVertex, hx]
      · simp [atVertex])
    (fun _ P v w hne he ↦ by
      have hs : sumPorts (ihxPerm v w) (Equiv.refl (Fin 1 × Fin 3)) =
          ihxPerm (Sum.inl v) (Sum.inl w) := by
        refine Equiv.ext fun ⟨x, i⟩ ↦ ?_
        rcases x with x | x
        · let incl {n : ℕ} (p : Fin n × Fin 3) : (Fin n ⊕ Fin 1) × Fin 3 := (.inl p.1, p.2)
          have hinj : ∀ {n : ℕ}, Function.Injective (incl (n := n)) :=
            fun {n} a b h ↦ Prod.ext (Sum.inl_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
          change incl (Equiv.swap (v, 0) (v, 1) (Equiv.swap (v, 1) (w, 1) (x, i))) =
            Equiv.swap (incl (v, 0)) (incl (v, 1))
              (Equiv.swap (incl (v, 1)) (incl (w, 1)) (incl (x, i)))
          rw [hinj.swap_apply, hinj.swap_apply]
        · simp [ihxPerm, Equiv.swap_apply_of_ne_of_ne]
      have h₁ : attach (P.rewire (ihxPerm v w)) (.inr l) =
          (attach P (.inr l)).rewire (ihxPerm (.inl v) (.inl w)) := by
        have := attach_map P (ihxPerm v w) (Equiv.refl L) (.inr l)
        rw [hs, Equiv.sumCongr_refl] at this
        exact this
      rw [attachValue_rewire P, attachValue_rewire, h₁, hs]
      refine cls_ihx _ _ _ (fun h ↦ hne (Sum.inl_injective h)) ?_
      refine (attach_mate_old P l (.inl (v, 2)) Sum.inl_ne_inr
          (by rw [he]; exact Sum.inl_ne_inr)).trans ?_
      rw [he]
      rfl)

omit [DecidableEq L'] [Fintype L'] in
/-- Attaching on classes is the class of the attachment. -/
lemma attachCls_cls (l : L) (P : LeggedGraph W L) :
    attachCls R l (cls R P) = attachValue P (.inr l) := by
  rw [attachCls, liftSpace_cls _ _ _ _ P (Fintype.equivFin W), mapVertices, attachValue_rewire,
    attachValue]
  refine Eq.trans ?_ (cls_mapVertices (attach P (.inr l))
    ((Fintype.equivFin W).sumCongr (Equiv.refl _)))
  rw [mapVertices]
  congr 2
  refine Equiv.ext fun ⟨x, i⟩ ↦ ?_
  rcases x with x | x <;> simp

/-- Attaching commutes with relabelling the legs. -/
lemma attachCls_mapLegs (π : L ≃ L') (l : L) (u : LeggedSpace R L) :
    attachCls R (π l) (mapLegsCls R π u) =
      mapLegsCls R (π.sumCongr (Equiv.refl (Fin 1))) (attachCls R l u) := by
  refine LinearMap.congr_fun (f := attachCls R (π l) ∘ₗ mapLegsCls R π)
    (g := mapLegsCls R (π.sumCongr (Equiv.refl (Fin 1))) ∘ₗ attachCls R l)
    (hom_ext fun n D ↦ ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapLegsCls_cls, attachCls_cls, attachCls_cls,
    attachValue, attachValue, mapLegsCls_cls]
  have := attach_map D (Equiv.refl _) π (.inr l)
  rw [map_sumCongr, rewire_refl] at this
  refine (congrArg (cls R) this).trans ?_
  rw [mapLegs]
  congr 2
  refine Equiv.ext fun p ↦ ?_
  rcases p with ⟨x | x, i⟩ | p <;> rfl

omit [DecidableEq L'] [Fintype L'] in
/-- The Kirchhoff law on classes: the attachments at all legs add up to zero. -/
lemma sum_attachCls (u : LeggedSpace R L) : ∑ l : L, attachCls R l u = 0 := by
  refine (LinearMap.sum_apply ..).symm.trans (LinearMap.congr_fun
    (f := ∑ l : L, attachCls R l) (g := 0) (hom_ext fun n D ↦ ?_) u)
  rw [LinearMap.sum_apply, LinearMap.zero_apply]
  simp only [attachCls_cls]
  exact sum_attachValue_legs D

omit [DecidableEq L'] [Fintype L'] in
/-- An attachment changes sign when the chosen leg and the new one are exchanged. -/
lemma mapLegs_swap_attachCls (l : L) (u : LeggedSpace R L) :
    mapLegsCls R (Equiv.swap (.inl l) (.inr 0)) (attachCls R l u) = -attachCls R l u := by
  refine LinearMap.congr_fun
    (f := mapLegsCls R (Equiv.swap (Sum.inl l : L ⊕ Fin 1) (.inr 0)) ∘ₗ attachCls R l)
    (g := -attachCls R l) (hom_ext fun n D ↦ ?_) u
  rw [LinearMap.comp_apply, LinearMap.neg_apply, attachCls_cls, attachValue, mapLegsCls_cls,
    attach_swap_legs, cls_atVertex, show Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 by decide]
  simp

end Attach

section Bracket

variable {R : Type*} [CommRing R]

variable (R) in
/-- `u` at one end of an edge and a vertex at the other: the legs `0`, `1` lead to `u`, the legs
`2`, `3` to the vertex. -/
noncomputable def bracket : LeggedSpace R (Fin 3) →ₗ[R] LeggedSpace R (Fin 4) :=
  mapLegsCls R (finSumFinEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4) ∘ₗ attachCls R 2

/-- A permutation of three points, extended to four by fixing the last. -/
def extendPerm (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) :=
  (finSumFinEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4).permCongr (π.sumCongr (Equiv.refl (Fin 1)))

/-- Permuting the first three legs of a bracket moves the attached leg, with a sign. -/
lemma mapLegsCls_extendPerm (π : Equiv.Perm (Fin 3)) (u : LeggedSpace R (Fin 3))
    (hu : IsAntisymmetric u) :
    mapLegsCls R (extendPerm π) (bracket R u) =
      ((Equiv.Perm.sign π : ℤ) : R) •
        mapLegsCls R (finSumFinEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4) (attachCls R (π 2) u) := by
  have h := attachCls_mapLegs (R := R) π 2 u
  rw [hu π, map_smul] at h
  rw [bracket, LinearMap.comp_apply, mapLegsCls_trans, ← map_smul, h, mapLegsCls_trans]
  congr 1
  congr 1
  refine Equiv.ext fun x ↦ ?_
  simp [extendPerm, Equiv.permCongr_apply]

/-- The bracket of an antisymmetric element changes sign when the first two legs are exchanged. -/
lemma bracket_antisymm_left (u : LeggedSpace R (Fin 3)) (hu : IsAntisymmetric u) :
    mapLegsCls R (Equiv.swap 0 1) (bracket R u) = -bracket R u := by
  have he : extendPerm (Equiv.swap 0 1) = Equiv.swap 0 1 := by decide
  have h := mapLegsCls_extendPerm (Equiv.swap 0 1) u hu
  rw [he, show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide,
    show Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 by decide] at h
  simpa [bracket] using h

/-- The bracket changes sign when its last two legs are exchanged. -/
lemma bracket_antisymm_right (u : LeggedSpace R (Fin 3)) :
    mapLegsCls R (Equiv.swap 2 3) (bracket R u) = -bracket R u := by
  have h := congrArg (mapLegsCls R (finSumFinEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4))
    (mapLegs_swap_attachCls (R := R) (2 : Fin 3) u)
  rw [mapLegsCls_trans, map_neg] at h
  rw [bracket, LinearMap.comp_apply, mapLegsCls_trans, ← h]
  congr 2
  decide

/-- The three cyclic moves of a bracket of an antisymmetric element add up to zero. -/
lemma bracket_cyclic (u : LeggedSpace R (Fin 3)) (hu : IsAntisymmetric u) :
    bracket R u + mapLegsCls R (extendPerm (finRotate 3)) (bracket R u) +
      mapLegsCls R (extendPerm (finRotate 3 * finRotate 3)) (bracket R u) = 0 := by
  rw [mapLegsCls_extendPerm _ u hu, mapLegsCls_extendPerm _ u hu,
    show Equiv.Perm.sign (finRotate 3) = 1 by decide,
    show Equiv.Perm.sign (finRotate 3 * finRotate 3) = 1 by decide,
    show (finRotate 3) 2 = 0 by decide, show (finRotate 3 * finRotate 3) 2 = 1 by decide]
  simp only [Units.val_one, Int.cast_one, one_smul, bracket, LinearMap.comp_apply, ← map_add]
  have h := sum_attachCls (R := R) u
  rw [Fin.sum_univ_three] at h
  rw [show attachCls R (2 : Fin 3) u + attachCls R 0 u + attachCls R 1 u =
    attachCls R 0 u + attachCls R 1 u + attachCls R 2 u by abel, h, map_zero]

/-- The exchange of the two ends of the edge. -/
def exchangeLegs : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 2 * Equiv.swap 1 3

/-- A function of permutations of four legs that is antisymmetric in the first pair and in the
second and satisfies the cyclic relation takes the same value at `1` and at the exchange. -/
theorem exchange_of_relations {M : Type*} [AddCommGroup M] [Module R M] [Invertible (2 : R)]
    (Φ : Equiv.Perm (Fin 4) → M) (hl : ∀ h, Φ (h * Equiv.swap 0 1) = -Φ h)
    (hr : ∀ h, Φ (h * Equiv.swap 2 3) = -Φ h)
    (hc : ∀ h, Φ h + Φ (h * extendPerm (finRotate 3)) +
      Φ (h * (extendPerm (finRotate 3) * extendPerm (finRotate 3))) = 0) :
    Φ exchangeLegs = Φ 1 := by
  set γ : Equiv.Perm (Fin 4) := extendPerm (finRotate 3) with hγ
  -- the four Kirchhoff relations, with the moving leg at `3`, `2`, `0`, `1`
  let s := exchangeLegs
  let h₂ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let h₃ : Equiv.Perm (Fin 4) := finRotate 4
  let h₄ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
  have I := hc 1
  have II := hc h₂
  have III := hc h₃
  have IV := hc h₄
  rw [one_mul, one_mul] at I
  have a₂ : Φ h₂ = -Φ 1 := by rw [← hr 1, one_mul]
  have a₃ : Φ h₃ = -Φ γ := by
    rw [← hr γ]
    exact congrArg Φ (by rw [hγ]; decide)
  have b₃ : Φ (h₃ * γ) = -Φ s := by
    rw [← hr s]
    exact congrArg Φ (by rw [hγ]; decide)
  have c₃ : Φ (h₃ * (γ * γ)) = Φ (h₂ * γ) := by
    rw [show h₃ * (γ * γ) = h₂ * γ * Equiv.swap 2 3 * Equiv.swap 0 1 by rw [hγ]; decide, hl, hr,
      neg_neg]
  have a₄ : Φ h₄ = Φ (γ * γ) := by
    rw [show h₄ = γ * γ * Equiv.swap 2 3 * Equiv.swap 0 1 by rw [hγ]; decide, hl, hr, neg_neg]
  have b₄ : Φ (h₄ * γ) = Φ s := congrArg Φ (by rw [hγ]; decide)
  have c₄ : Φ (h₄ * (γ * γ)) = -Φ (h₂ * (γ * γ)) := by
    rw [← hr]
    exact congrArg Φ (by rw [hγ]; decide)
  rw [a₂] at II
  rw [a₃, b₃, c₃] at III
  rw [a₄, b₄, c₄] at IV
  have two : (2 : R) • Φ s = (2 : R) • Φ 1 := by
    have expand : (2 : R) • Φ 1 - (2 : R) • Φ s =
        (Φ 1 + Φ γ + Φ (γ * γ)) - (-Φ 1 + Φ (h₂ * γ) + Φ (h₂ * (γ * γ))) +
          (-Φ γ + -Φ s + Φ (h₂ * γ)) - (Φ (γ * γ) + Φ s + -Φ (h₂ * (γ * γ))) := by
      module
    rw [I, II, III, IV] at expand
    exact (sub_eq_zero.1 (expand.trans (by simp))).symm
  have := congrArg (fun z ↦ (⅟(2 : R)) • z) two
  simp only [smul_smul, invOf_mul_self, one_smul] at this
  exact this

/-- An antisymmetric element inserted at either end of an edge gives the same bracket. -/
theorem mapLegsCls_exchangeLegs [Invertible (2 : R)] (u : LeggedSpace R (Fin 3))
    (hu : IsAntisymmetric u) : mapLegsCls R exchangeLegs (bracket R u) = bracket R u := by
  set Φ : Equiv.Perm (Fin 4) → LeggedSpace R (Fin 4) := fun h ↦ mapLegsCls R h (bracket R u)
  set γ : Equiv.Perm (Fin 4) := extendPerm (finRotate 3) with hγ
  have hγγ : extendPerm (finRotate 3 * finRotate 3) = γ * γ := by rw [hγ]; decide
  have hcomp : ∀ a b : Equiv.Perm (Fin 4), Φ (a * b) =
      mapLegsCls R a (mapLegsCls R b (bracket R u)) := fun a b ↦ by
    rw [mapLegsCls_trans]
    rfl
  have hl : ∀ h, Φ (h * Equiv.swap 0 1) = -Φ h := fun h ↦ by
    rw [hcomp, bracket_antisymm_left u hu, map_neg]
  have hr : ∀ h, Φ (h * Equiv.swap 2 3) = -Φ h := fun h ↦ by
    rw [hcomp, bracket_antisymm_right u, map_neg]
  have hc : ∀ h, Φ h + Φ (h * γ) + Φ (h * (γ * γ)) = 0 := fun h ↦ by
    rw [hcomp h γ, hcomp h (γ * γ), ← hγγ]
    simp only [Φ, ← map_add]
    rw [bracket_cyclic u hu, map_zero]
  exact (exchange_of_relations (R := R) Φ hl hr hc).trans (mapLegsCls_refl _)

end Bracket

end Canon.FiniteType.LeggedGraph
