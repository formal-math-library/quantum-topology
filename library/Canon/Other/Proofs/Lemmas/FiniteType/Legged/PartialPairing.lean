import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Pairing
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Sum
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Union

/-!
# Pairing some of the legs

A legged graph is paired with one on some of its legs, the others staying. Pairing with a disjoint
union is pairing with one factor and then with the other.
-/

noncomputable section

namespace Canon.FiniteType

/-- Further arcs with unglued ends form no circles. -/
theorem numCircles_sum {α β : Type*} (ι g : Equiv.Perm α) (κ : Equiv.Perm β) :
    numCircles (ι.sumCongr κ) (g.sumCongr (Equiv.refl β)) = numCircles ι g := by
  set r := ArcStep (ι.sumCongr κ) (g.sumCongr (Equiv.refl β))
  have hl : ∀ x y, ArcStep ι g x y → r (.inl x) (.inl y) := by
    rintro x y (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  let f : Quot r → Option (ArcComponent ι g) :=
    Quot.lift (Sum.elim (fun x => some (Quot.mk _ x)) fun _ => none) (by
      rintro (x | x) y (rfl | rfl) <;> simp [mk_arc, mk_glue])
  have hf : ∀ c, f (Quot.map Sum.inl hl c) = some c := fun c => Quot.inductionOn c fun _ => rfl
  let F : ClosedComponent ι g → ClosedComponent (ι.sumCongr κ) (g.sumCongr (Equiv.refl β)) :=
    fun c => ⟨Quot.map Sum.inl hl c.1, by
      rintro (x | x) hx
      · simpa using c.2 x (Option.some_injective _ (by simpa [hf, f] using congrArg f hx))
      · exact absurd ((congrArg f hx).trans (hf c.1)) (by simp [f])⟩
  refine (Nat.card_eq_of_bijective F ⟨fun c d h => ?_, fun c => ?_⟩).symm
  · exact Subtype.ext (Option.some_injective _ (by
      rw [← hf, ← hf]; exact congrArg (fun c => f c.1) h))
  · obtain ⟨⟨x | x⟩, hc⟩ := c
    · exact ⟨⟨Quot.mk _ x, fun y hy hgy => hc (.inl y) (congrArg (Quot.map Sum.inl hl) hy)
        (by simp [hgy])⟩, rfl⟩
    · exact absurd rfl (hc (.inr x) rfl)

namespace LeggedGraph

variable {R : Type} [CommRing R] {A B J L V W : Type} [Fintype A] [Fintype B] [Fintype J]
  [Fintype L]

section Union

variable [Fintype V] [Fintype W] {σ : Equiv.Perm J} (hσ : Function.Involutive σ)
  (hne : ∀ j, σ j ≠ j)

/-- Joining legs of one of two disjoint graphs leaves the other. -/
theorem joinLegs_union (G : LeggedGraph V (J ⊕ L)) (Q : LeggedGraph W B) :
    joinLegs ((G.union Q).mapLegs (Equiv.sumAssoc J L B)) σ hσ hne =
        (joinLegs G σ hσ hne).union Q ∧
      numJoinCircles ((G.union Q).mapLegs (Equiv.sumAssoc J L B)) σ = numJoinCircles G σ := by
  classical
  set G' := (G.union Q).mapLegs (Equiv.sumAssoc J L B)
  set a : LeggedPort V (J ⊕ L) ⊕ LeggedPort W B ≃ LeggedPort (V ⊕ W) (J ⊕ (L ⊕ B)) :=
    unionPorts.trans ((Equiv.refl _).sumCongr (Equiv.sumAssoc J L B))
  have hm : ∀ x, a (G.mate.sumCongr Q.mate x) = G'.mate (a x) := fun x => by
    refine Eq.trans ?_ (map_mate _ _ _).symm
    rcases x with x | x
    · exact congrArg ((Equiv.refl _).sumCongr (Equiv.sumAssoc J L B))
        (union_mate_inl G Q x).symm
    · exact congrArg ((Equiv.refl _).sumCongr (Equiv.sumAssoc J L B))
        (union_mate_inr G Q x).symm
  have hg : ∀ x, a ((legGluing σ).sumCongr (Equiv.refl _) x) = legGluing σ (a x) := by
    rintro ((x | j | l) | (x | b)) <;> rfl
  refine ⟨eq_of_mate fun p => ?_, (numCircles_congr a hm hg).symm.trans (numCircles_sum _ _ _)⟩
  obtain ⟨p | q, rfl⟩ := unionPorts.surjective p
  · have hp : ∀ x, freePort (unionPorts (.inl x : LeggedPort V L ⊕ LeggedPort W B)) =
        a (.inl (freePort x)) := by
      rintro (x | l) <;> rfl
    rw [union_mate_inl]
    refine joinLegs_mate_eq _ _ _ _ ?_ ((unionPorts.injective.comp Sum.inl_injective).ne
      ((joinLegs G σ hσ hne).mate_ne p))
    rw [hp, hp]
    exact congrArg (Quot.map (fun x => a (.inl x)) fun x y h => by
      rcases h with rfl | rfl
      · exact Or.inl (hm (.inl x))
      · exact Or.inr (hg (.inl x))) (mk_joinLegs_mate G σ hσ hne p)
  · have hp : ∀ x, freePort (unionPorts (.inr x : LeggedPort V L ⊕ LeggedPort W B)) =
        a (.inr x) := by
      rintro (x | l) <;> rfl
    rw [union_mate_inr]
    refine joinLegs_mate_of_mate _ _ _ _ ?_
    rw [hp, hp]
    exact (hm (.inr q)).symm

variable (c : R)

omit [Fintype V] [Fintype W] in
/-- Joining legs of one of two disjoint classes leaves the other. -/
theorem unionCls_joinLegsCls (u : LeggedSpace R (J ⊕ L)) (v : LeggedSpace R B) :
    unionCls R (joinLegsCls R c hσ hne u) v =
      joinLegsCls R c hσ hne (mapLegsCls R (Equiv.sumAssoc J L B) (unionCls R u v)) := by
  refine LinearMap.congr_fun₂ (f := (unionCls R).comp (joinLegsCls R c hσ hne))
    (g := ((unionCls R).compr₂ (mapLegsCls R (Equiv.sumAssoc J L B))).compr₂
      (joinLegsCls R c hσ hne))
    (hom_ext fun n G => hom_ext fun m Q => ?_) u v
  simp only [LinearMap.comp_apply, LinearMap.compr₂_apply, joinLegsCls_cls, joinValue, map_smul,
    LinearMap.smul_apply, unionCls_cls, mapLegsCls_cls]
  obtain ⟨h₁, h₂⟩ := joinLegs_union hσ hne G Q
  rw [h₁, h₂]

end Union

/-- A class on the legs `A` paired with the legs `A` of another, whose other legs stay, each circle
being worth `c`. -/
def partialPairCls (c : R) :
    LeggedSpace R A →ₗ[R] LeggedSpace R (A ⊕ L) →ₗ[R] LeggedSpace R L :=
  ((unionCls R).compr₂ (mapLegsCls R (Equiv.sumAssoc A A L).symm)).compr₂
    (joinLegsCls R c sumComm_involutive sumComm_ne)

/-- Pairing with a disjoint union is pairing with one factor and then with the other. -/
theorem pairCls_unionCls (c : R) (u : LeggedSpace R (A ⊕ B)) (x : LeggedSpace R A)
    (y : LeggedSpace R B) :
    pairCls c u (unionCls R x y) = pairCls c (partialPairCls c x u) y := by
  simp only [pairCls, partialPairCls, LinearMap.compr₂_apply]
  rw [unionCls_joinLegsCls, unionCls_mapLegsCls_left, mapLegsCls_trans,
    ← joinLegsCls_mapLegsCls c sumComm_involutive sumComm_ne sumComm_involutive sumComm_ne
      (Equiv.refl (A ⊕ A)) (Equiv.sumEmpty (B ⊕ B) Empty).symm (fun _ => rfl),
    joinLegsCls_compose, mapLegsCls_trans, mapLegsCls_trans]
  set π : (A ⊕ A) ⊕ (B ⊕ B) ≃ (A ⊕ B) ⊕ (A ⊕ B) :=
    ((Equiv.sumComm A A).sumCongr (Equiv.refl (B ⊕ B))).trans (Equiv.sumSumSumComm A A B B)
  refine Eq.trans ?_ ((joinLegsCls_mapLegsCls c (sumCongr_involutive.2
    ⟨sumComm_involutive, sumComm_involutive⟩) (sumCongr_ne sumComm_ne sumComm_ne)
    sumComm_involutive sumComm_ne π (Equiv.refl Empty) (by
      rintro ((a | a) | (b | b)) <;> rfl) _).trans (mapLegsCls_refl _))
  rw [mapLegsCls_trans, unionCls_assoc u x y, unionCls_comm x u, unionCls_mapLegsCls_left,
    mapLegsCls_trans, mapLegsCls_trans]
  refine congrArg _ (LinearMap.congr_fun (congrArg (mapLegsCls R) (Equiv.ext ?_)) _)
  rintro ((a | a | b) | b) <;> rfl

/-- Exchanging two legs is an involution. -/
theorem swap_two_involutive : Function.Involutive (Equiv.swap (0 : Fin 2) 1) :=
  Equiv.swap_apply_self _ _

/-- Exchanging two legs moves both. -/
theorem swap_two_ne : ∀ j : Fin 2, Equiv.swap (0 : Fin 2) 1 j ≠ j := by decide

/-- Pairing two legs with an edge joins them. -/
theorem partialPairCls_strut (c : R) (u : LeggedSpace R (Fin 2 ⊕ L)) :
    partialPairCls c (cls R strut) u =
      joinLegsCls R c swap_two_involutive swap_two_ne u := by
  classical
  refine LinearMap.congr_fun (f := partialPairCls c (cls R strut))
    (g := joinLegsCls R c swap_two_involutive swap_two_ne)
    (hom_ext fun n G => ?_) u
  simp only [partialPairCls, LinearMap.compr₂_apply, unionCls_cls, mapLegsCls_cls, joinLegsCls_cls,
    joinValue]
  set σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  set H := (strut.union G).mapLegs (Equiv.sumAssoc (Fin 2) (Fin 2) L).symm
  set a : LeggedPort Empty (Fin 2) ⊕ LeggedPort (Fin n) (Fin 2 ⊕ L) ≃
      LeggedPort (Empty ⊕ Fin n) ((Fin 2 ⊕ Fin 2) ⊕ L) :=
    unionPorts.trans ((Equiv.refl _).sumCongr (Equiv.sumAssoc (Fin 2) (Fin 2) L).symm)
  have hm : ∀ x, H.mate (a x) = a (x.map strut.mate G.mate) := fun x => by
    refine (map_mate _ _ _).trans ?_
    rcases x with x | x
    · exact congrArg ((Equiv.refl _).sumCongr (Equiv.sumAssoc (Fin 2) (Fin 2) L).symm)
        (union_mate_inl strut G x)
    · exact congrArg ((Equiv.refl _).sumCongr (Equiv.sumAssoc (Fin 2) (Fin 2) L).symm)
        (union_mate_inr strut G x)
  set F : LeggedPort (Empty ⊕ Fin n) ((Fin 2 ⊕ Fin 2) ⊕ L) →
      LeggedPort (Fin n) (Fin 2 ⊕ L) :=
    Sum.elim (fun x => x.1.elim Empty.elim fun v => .inl (v, x.2))
      (Sum.elim (fun j => .inr (.inl (j.elim id id))) fun l => .inr (.inr l))
  set back : LeggedPort (Fin n) (Fin 2 ⊕ L) → LeggedPort (Empty ⊕ Fin n) ((Fin 2 ⊕ Fin 2) ⊕ L) :=
    fun q => a (.inr q)
  have hFa : ∀ q, F (a (.inr q)) = q := by
    rintro (x | j | l) <;> rfl
  have hstrut : ∀ j : Fin 2, strut.mate (.inr j) = .inr (σ j) := by decide
  have hmk : ∀ j : Fin 2,
      Quot.mk (ArcStep G.mate (legGluing σ)) (Sum.inr (Sum.inl (σ j))) =
        Quot.mk _ (Sum.inr (Sum.inl j)) := fun j => mk_glue (Sum.inr (Sum.inl j))
  have hF : ∀ x y, ArcStep H.mate (legGluing (Equiv.sumComm (Fin 2) (Fin 2))) x y →
      Quot.mk (ArcStep G.mate (legGluing σ)) (F x) = Quot.mk _ (F y) := by
    rintro x y (rfl | rfl)
    · obtain ⟨(⟨v, _⟩ | j) | q, rfl⟩ := a.surjective x
      · exact v.elim
      · rw [hm, Sum.map_inl, hstrut]
        exact (hmk j).symm
      · rw [hm, Sum.map_inr, hFa, hFa, mk_arc]
    · rcases x with x | ((j | j) | l) <;> rfl
  have hcopy : ∀ j : Fin 2, Quot.mk (ArcStep H.mate (legGluing (Equiv.sumComm (Fin 2) (Fin 2))))
      (a (.inl (.inr j))) = Quot.mk _ (back (.inr (.inl j))) := fun j =>
    (mk_glue (a (.inl (.inr j)))).symm
  have hB : ∀ x y, ArcStep G.mate (legGluing σ) x y →
      Quot.mk (ArcStep H.mate (legGluing (Equiv.sumComm (Fin 2) (Fin 2)))) (back x) =
        Quot.mk _ (back y) := by
    rintro x y (rfl | rfl)
    · exact ((congrArg _ (hm (.inr x))).symm.trans (mk_arc _)).symm
    · rcases x with x | j | l
      · rfl
      · have hedge := (congrArg a (congrArg Sum.inl (hstrut j))).symm.trans
            (hm (.inl (.inr j))).symm
        exact ((hcopy (σ j)).symm.trans ((congrArg _ hedge).trans
          ((mk_arc _).trans (hcopy j)))).symm
      · rfl
  have hcirc : numJoinCircles H (Equiv.sumComm (Fin 2) (Fin 2)) = numJoinCircles G σ := by
    refine numCircles_eq_of_maps F back hF hB ?_ (fun y => congrArg _ (hFa y)) ?_ ?_
    · intro x
      obtain ⟨(⟨v, _⟩ | j) | q, rfl⟩ := a.surjective x
      · exact v.elim
      · exact (hcopy j).symm
      · rw [hFa]
    · rintro (x | (j | j) | l) hx
      · rcases x with ⟨v | v, i⟩
        · exact v.elim
        · rfl
      · simp [legGluing] at hx
      · simp [legGluing] at hx
      · rfl
    · rintro (x | j | l) hy
      · rfl
      · exact absurd (Sum.inl.inj (Sum.inr.inj hy)) (swap_two_ne j)
      · rfl
  have hgraph : joinLegs H (Equiv.sumComm (Fin 2) (Fin 2)) sumComm_involutive sumComm_ne =
      (joinLegs G σ swap_two_involutive swap_two_ne).mapVertices
        (Equiv.emptySum Empty (Fin n)).symm := by
    refine eq_of_mate fun p => ?_
    set e := ((Equiv.emptySum Empty (Fin n)).symm.prodCongr (Equiv.refl (Fin 3))).sumCongr
      (Equiv.refl L)
    obtain ⟨q, rfl⟩ := e.surjective p
    rw [mapVertices, rewire, map_mate]
    refine joinLegs_mate_eq _ _ _ _ ?_
      (e.injective.ne ((joinLegs G σ swap_two_involutive swap_two_ne).mate_ne q))
    have hfree : ∀ r, freePort (e r) = back (freePort r) := by
      rintro (x | l) <;> rfl
    rw [hfree, hfree]
    exact congrArg (Quot.lift (fun x => Quot.mk _ (back x)) hB)
      (mk_joinLegs_mate G σ swap_two_involutive swap_two_ne q)
  rw [hcirc, hgraph]
  exact congrArg _ (cls_mapVertices _ _)

end LeggedGraph

end Canon.FiniteType
