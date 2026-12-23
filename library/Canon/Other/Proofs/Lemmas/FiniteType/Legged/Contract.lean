import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Insertion

/-!
# Joining two legs of a legged graph

Two chosen legs are removed and the edges at them are joined into one. This respects the relations
of the spaces of legged graphs.
-/

namespace Canon.FiniteType.LeggedGraph

variable {V W L L' : Type}

/-- A port which is not one of the two legs to be joined. -/
def keptPort : LeggedPort V L → LeggedPort V (L ⊕ Fin 2) :=
  Sum.map id Sum.inl

/-- The port after joining; the two legs have none. -/
def joinedPort : LeggedPort V (L ⊕ Fin 2) → LeggedPort V L ⊕ Fin 2 :=
  (Equiv.sumAssoc _ _ _).symm

/-- A kept port is itself after joining. -/
lemma joinedPort_keptPort (p : LeggedPort V L) : joinedPort (keptPort p) = .inl p := by
  rcases p with p | l <;> rfl

/-- A port that is left after joining is a kept port. -/
lemma keptPort_of_joinedPort {x : LeggedPort V (L ⊕ Fin 2)} {p : LeggedPort V L}
    (h : joinedPort x = .inl p) : x = keptPort p := by
  rw [← joinedPort_keptPort] at h
  exact (Equiv.sumAssoc _ _ _).symm.injective h

/-- The edges after joining. -/
def contractMate (G : LeggedGraph V (L ⊕ Fin 2)) (p : LeggedPort V L) : LeggedPort V L :=
  (joinedPort (G.mate (keptPort p))).elim id fun k ↦
    (joinedPort (G.mate (.inr (.inr k.rev)))).elim id fun _ ↦ p

/-- If a kept port leads to a leg to be joined, so does another to the other leg. -/
lemma exists_mate_rev (G : LeggedGraph V (L ⊕ Fin 2)) {p : LeggedPort V L} {k : Fin 2}
    (h : G.mate (keptPort p) = .inr (.inr k)) :
    ∃ q, q ≠ p ∧ G.mate (.inr (.inr k.rev)) = keptPort q := by
  rcases hj : joinedPort (G.mate (.inr (.inr k.rev))) with q | l
  · refine ⟨q, fun e ↦ ?_, keptPort_of_joinedPort hj⟩
    have hq := keptPort_of_joinedPort hj
    rw [e] at hq
    have := congrArg G.mate hq
    rw [G.mate_mate, h] at this
    have key : ∀ k : Fin 2, k.rev ≠ k := by decide
    exact key k (Sum.inr.inj (Sum.inr.inj this))
  · exfalso
    have hl : G.mate (.inr (.inr k.rev)) = .inr (.inr l) :=
      (Equiv.sumAssoc _ _ _).symm.injective hj
    have key : ∀ k l : Fin 2, l ≠ k.rev → l = k := by decide
    obtain rfl := key k l fun e ↦ G.mate_ne _ (by rw [hl, e])
    rw [← h, EmbeddingLike.apply_eq_iff_eq] at hl
    rcases p with p | p <;> simp [keptPort] at hl

/-- The legged graph with the edges at the two last legs joined into one; if these legs are joined
to each other, the circle is forgotten. -/
def contract (G : LeggedGraph V (L ⊕ Fin 2)) : LeggedGraph V L :=
  have h : ∀ p, contractMate G (contractMate G p) = p ∧ contractMate G p ≠ p := by
    intro p
    rcases hp : joinedPort (G.mate (keptPort p)) with q | k
    · have h₁ : contractMate G p = q := by simp [contractMate, hp]
      have h₂ : G.mate (keptPort q) = keptPort p := by
        rw [← keptPort_of_joinedPort hp, G.mate_mate]
      refine ⟨?_, fun e ↦ ?_⟩
      · rw [h₁]
        simp [contractMate, h₂, joinedPort_keptPort]
      · exact G.mate_ne _ ((keptPort_of_joinedPort hp).trans (by rw [← h₁, e]))
    · have hk : G.mate (keptPort p) = .inr (.inr k) := (Equiv.sumAssoc _ _ _).symm.injective hp
      obtain ⟨q, hne, hq⟩ := exists_mate_rev G hk
      have h₁ : contractMate G p = q := by simp [contractMate, hp, hq, joinedPort_keptPort]
      have h₂ : G.mate (keptPort q) = .inr (.inr k.rev) := by rw [← hq, G.mate_mate]
      have h₃ : G.mate (.inr (.inr k)) = keptPort p := by rw [← hk, G.mate_mate]
      refine ⟨?_, h₁.trans_ne hne⟩
      rw [h₁]
      simp [contractMate, h₂, show joinedPort (.inr (.inr k.rev) : LeggedPort V (L ⊕ Fin 2)) =
        .inr k.rev from rfl, Fin.rev_rev, h₃, joinedPort_keptPort]
  { mate := Function.Involutive.toPerm _ fun p ↦ (h p).1
    mate_mate := fun p ↦ (h p).1
    mate_ne := fun p ↦ (h p).2 }

/-- An edge between kept ports stays. -/
lemma contract_mate_keptPort {G : LeggedGraph V (L ⊕ Fin 2)} {p q : LeggedPort V L}
    (h : G.mate (keptPort p) = keptPort q) : (contract G).mate p = q := by
  change contractMate G p = q
  simp [contractMate, h, joinedPort_keptPort]

/-- The edges at the two legs become one edge. -/
lemma contract_mate_joined {G : LeggedGraph V (L ⊕ Fin 2)} {p q : LeggedPort V L} {k : Fin 2}
    (h : G.mate (keptPort p) = .inr (.inr k)) (h' : G.mate (.inr (.inr k.rev)) = keptPort q) :
    (contract G).mate p = q := by
  change contractMate G p = q
  rw [contractMate, h, show joinedPort (.inr (.inr k) : LeggedPort V (L ⊕ Fin 2)) = .inr k from rfl]
  simp [h', joinedPort_keptPort]

/-- Joining commutes with transport. -/
lemma contract_map (e : V × Fin 3 ≃ W × Fin 3) (π : L ≃ L') (G : LeggedGraph V (L ⊕ Fin 2)) :
    contract (G.map (e.sumCongr (π.sumCongr (Equiv.refl (Fin 2))))) =
      (contract G).map (e.sumCongr π) := by
  set g := e.sumCongr (π.sumCongr (Equiv.refl (Fin 2)))
  have hg : ∀ p, g (keptPort p) = keptPort (e.sumCongr π p) := by
    rintro (p | l) <;> rfl
  refine eq_of_mate fun p ↦ ?_
  obtain ⟨p, rfl⟩ := (e.sumCongr π).surjective p
  rw [map_mate]
  rcases hp : joinedPort (G.mate (keptPort p)) with q | k
  · have hq := keptPort_of_joinedPort hp
    rw [contract_mate_keptPort hq]
    refine contract_mate_keptPort ?_
    rw [← hg, map_mate, hq, hg]
  · have hk : G.mate (keptPort p) = .inr (.inr k) := (Equiv.sumAssoc _ _ _).symm.injective hp
    obtain ⟨q, -, hq⟩ := exists_mate_rev G hk
    rw [contract_mate_joined hk hq]
    refine contract_mate_joined (k := k) ?_ ?_
    · rw [← hg, map_mate, hk]
      rfl
    · rw [show (.inr (.inr k.rev) : LeggedPort W (L' ⊕ Fin 2)) = g (.inr (.inr k.rev)) from rfl,
        map_mate, hq, hg]

/-- Joining commutes with transport of the internal ends. -/
lemma contract_rewire (e : V × Fin 3 ≃ W × Fin 3) (G : LeggedGraph V (L ⊕ Fin 2)) :
    contract (G.rewire e) = (contract G).rewire e := by
  rw [rewire, rewire, ← contract_map, Equiv.sumCongr_refl]

variable {R : Type*} [CommRing R] [Fintype L] [Fintype L'] [Fintype V]

variable (R) in
/-- Joining the two last legs, on classes. -/
noncomputable def contractCls : LeggedSpace R (L ⊕ Fin 2) →ₗ[R] LeggedSpace R L :=
  liftSpace R (fun _ G ↦ cls R (contract G))
    (fun _ _ G σ ↦ by rw [mapVertices, contract_rewire]; exact cls_mapVertices _ σ)
    (fun _ G v s ↦ by rw [contract_rewire, cls_atVertex])
    (fun _ G v w hne he ↦ by
      rw [contract_rewire, contract_rewire, contract_rewire]
      refine cls_ihx _ _ _ hne ?_
      exact contract_mate_keptPort (p := .inl (v, 2)) (q := .inl (w, 0)) he)

/-- Joining on classes is joining. -/
lemma contractCls_cls (G : LeggedGraph V (L ⊕ Fin 2)) :
    contractCls R (cls R G) = cls R (contract G) := by
  rw [contractCls, liftSpace_cls _ _ _ _ G (Fintype.equivFin V), mapVertices, contract_rewire]
  exact cls_mapVertices _ _

/-- Joining commutes with relabelling the other legs. -/
lemma contractCls_mapLegsCls (π : L ≃ L') (u : LeggedSpace R (L ⊕ Fin 2)) :
    contractCls R (mapLegsCls R (π.sumCongr (Equiv.refl (Fin 2))) u) =
      mapLegsCls R π (contractCls R u) := by
  refine LinearMap.congr_fun (f := contractCls R ∘ₗ mapLegsCls R (π.sumCongr (Equiv.refl (Fin 2))))
    (g := mapLegsCls R π ∘ₗ contractCls R) (hom_ext fun n G ↦ ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapLegsCls_cls, contractCls_cls, contractCls_cls,
    mapLegsCls_cls, mapLegs, mapLegs, contract_map]

end Canon.FiniteType.LeggedGraph
